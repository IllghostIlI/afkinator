// AFKinator 2 - keeps Roblox from kicking you for being idle.
// Every few minutes it flips to the Roblox window for a moment, plays your preset's
// key presses and clicks, and flips back to whatever you were doing.
//
// The window layout is in MainWindow.xaml. Build with build.ps1, which uses the
// C# compiler that ships with Windows (C# 5, .NET Framework 4).

using System;
using System.Collections.Generic;
using System.Collections.ObjectModel;
using System.ComponentModel;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Net;
using System.Net.Http;
using System.Runtime.InteropServices;
using System.Runtime.Serialization;
using System.Runtime.Serialization.Json;
using System.Text;
using System.Text.RegularExpressions;
using System.Threading;
using System.Threading.Tasks;
using System.Windows;
using System.Windows.Controls;
using System.Windows.Input;
using System.Windows.Interop;
using System.Windows.Markup;
using System.Windows.Media;
using System.Windows.Media.Imaging;
using System.Windows.Shapes;
using System.Windows.Threading;
using IOPath = System.IO.Path;

[assembly: System.Reflection.AssemblyTitle("AFKinator")]
[assembly: System.Reflection.AssemblyProduct("AFKinator")]
[assembly: System.Reflection.AssemblyDescription("Prevents the Roblox 20-minute idle kick")]
[assembly: System.Reflection.AssemblyVersion("2.1.0.0")]
[assembly: System.Reflection.AssemblyFileVersion("2.1.0.0")]
[assembly: System.Runtime.Versioning.TargetFramework(".NETFramework,Version=v4.6.2")]

namespace AFKinator
{
    // =====================================================================
    //  Windows API
    // =====================================================================

    static class Native
    {
        [DllImport("user32.dll")] public static extern IntPtr GetForegroundWindow();
        [DllImport("user32.dll")] static extern bool SetForegroundWindow(IntPtr h);
        [DllImport("user32.dll")] static extern bool BringWindowToTop(IntPtr h);
        [DllImport("user32.dll")] public static extern bool ShowWindow(IntPtr h, int cmd);
        [DllImport("user32.dll")] public static extern bool IsIconic(IntPtr h);
        [DllImport("user32.dll")] static extern bool IsWindow(IntPtr h);
        [DllImport("user32.dll")] static extern uint GetWindowThreadProcessId(IntPtr h, IntPtr pid);
        [DllImport("user32.dll")] static extern bool AttachThreadInput(uint a, uint b, bool attach);
        [DllImport("kernel32.dll")] static extern uint GetCurrentThreadId();
        [DllImport("user32.dll")] static extern uint SendInput(uint n, INPUT[] inputs, int size);
        [DllImport("user32.dll")] static extern bool GetLastInputInfo(ref LASTINPUTINFO lii);
        [DllImport("kernel32.dll")] static extern uint SetThreadExecutionState(uint flags);
        [DllImport("user32.dll")] public static extern bool RegisterHotKey(IntPtr h, int id, uint mods, uint vk);
        [DllImport("user32.dll")] public static extern bool UnregisterHotKey(IntPtr h, int id);
        [DllImport("user32.dll")] public static extern uint MapVirtualKey(uint code, uint mapType);
        [DllImport("user32.dll")] public static extern bool GetCursorPos(out POINT p);
        [DllImport("user32.dll")] public static extern bool SetCursorPos(int x, int y);
        [DllImport("user32.dll")] static extern bool GetClientRect(IntPtr h, out RECT r);
        [DllImport("user32.dll")] static extern bool ClientToScreen(IntPtr h, ref POINT p);
        [DllImport("user32.dll")] static extern IntPtr WindowFromPoint(POINT p);
        [DllImport("user32.dll")] static extern IntPtr GetAncestor(IntPtr h, uint flags);
        [DllImport("user32.dll")] public static extern bool SetWindowPos(IntPtr h, IntPtr after, int x, int y, int w, int ht, uint flags);

        [StructLayout(LayoutKind.Sequential)] public struct POINT { public int X, Y; }
        [StructLayout(LayoutKind.Sequential)] public struct RECT { public int Left, Top, Right, Bottom; }
        [StructLayout(LayoutKind.Sequential)] struct LASTINPUTINFO { public uint cbSize, dwTime; }
        [StructLayout(LayoutKind.Sequential)] struct MOUSEINPUT { public int dx, dy; public uint mouseData, dwFlags, time; public IntPtr extra; }
        [StructLayout(LayoutKind.Sequential)] struct KEYBDINPUT { public ushort wVk, wScan; public uint dwFlags, time; public IntPtr extra; }
        [StructLayout(LayoutKind.Explicit)] struct InputUnion { [FieldOffset(0)] public MOUSEINPUT mi; [FieldOffset(0)] public KEYBDINPUT ki; }
        [StructLayout(LayoutKind.Sequential)] struct INPUT { public uint type; public InputUnion u; }

        public const int SW_MINIMIZE = 6, SW_RESTORE = 9;

        public static uint UserIdleMs()
        {
            LASTINPUTINFO lii = new LASTINPUTINFO();
            lii.cbSize = (uint)Marshal.SizeOf(typeof(LASTINPUTINFO));
            GetLastInputInfo(ref lii);
            return unchecked((uint)Environment.TickCount - lii.dwTime);
        }

        // Keeps the PC awake. Applies to the calling thread, so always call it from the UI thread.
        public static void KeepAwake(bool on)
        {
            SetThreadExecutionState(on ? 0x80000001u : 0x80000000u);
        }

        // The part of the window the game draws in, in screen coordinates.
        public static bool GetClientArea(IntPtr h, out RECT area)
        {
            area = new RECT();
            RECT r;
            POINT origin = new POINT();
            if (!GetClientRect(h, out r) || !ClientToScreen(h, ref origin)) return false;
            area.Left = origin.X; area.Top = origin.Y;
            area.Right = origin.X + r.Right; area.Bottom = origin.Y + r.Bottom;
            return r.Right > 0 && r.Bottom > 0;
        }

        public static bool WindowIsAt(IntPtr h, int x, int y)
        {
            POINT p = new POINT(); p.X = x; p.Y = y;
            return GetAncestor(WindowFromPoint(p), 2 /*GA_ROOT*/) == h;
        }

        public static bool Focus(IntPtr h)
        {
            if (h == IntPtr.Zero || !IsWindow(h)) return false;
            for (int attempt = 0; attempt < 5; attempt++)
            {
                IntPtr fg = GetForegroundWindow();
                if (fg == h) return true;

                // Windows only lets the program that got the last input change the active window.
                // Tapping a key code that isn't assigned to anything meets that rule harmlessly.
                if (attempt > 0) { SendKey(0xE8, 0, 0); SendKey(0xE8, 0, 2); }

                uint fgThread = GetWindowThreadProcessId(fg, IntPtr.Zero);
                uint me = GetCurrentThreadId();
                bool attached = fgThread != 0 && fgThread != me && AttachThreadInput(me, fgThread, true);
                BringWindowToTop(h);
                SetForegroundWindow(h);
                if (attached) AttachThreadInput(me, fgThread, false);
                Thread.Sleep(60);
            }
            return GetForegroundWindow() == h;
        }

        static void SendKey(ushort vk, ushort scan, uint flags)
        {
            INPUT[] i = new INPUT[1];
            i[0].type = 1;
            i[0].u.ki.wVk = vk; i[0].u.ki.wScan = scan; i[0].u.ki.dwFlags = flags;
            SendInput(1, i, Marshal.SizeOf(typeof(INPUT)));
        }

        static void SendMouse(int dx, int dy, uint flags)
        {
            INPUT[] i = new INPUT[1];
            i[0].type = 0;
            i[0].u.mi.dx = dx; i[0].u.mi.dy = dy; i[0].u.mi.dwFlags = flags;
            SendInput(1, i, Marshal.SizeOf(typeof(INPUT)));
        }

        // Games read hardware scan codes more reliably than virtual keys.
        public static void TapKey(int vk)
        {
            uint code = MapVirtualKey((uint)vk, 4 /*VK_TO_VSC_EX*/);
            uint flags = 0x8; // SCANCODE
            // Arrows, Home/End etc. share scan codes with the numpad; EXTENDEDKEY tells them apart.
            // Windows doesn't reliably report it for those keys, so they're listed here.
            if ((code & 0xFF00) != 0 || (vk >= 0x21 && vk <= 0x28) || vk == 0x2D || vk == 0x2E || vk == 0x5D ||
                vk == 0x6F || vk == 0x90 || vk == 0xA3 || vk == 0xA5) flags |= 0x1;
            SendKey(0, (ushort)(code & 0xFF), flags);
            Thread.Sleep(90);
            SendKey(0, (ushort)(code & 0xFF), flags | 0x2);
        }

        public static void Click(int x, int y, bool right)
        {
            SetCursorPos(x, y);
            // A tiny wiggle, so the game notices the mouse has arrived before the click.
            SendMouse(1, 0, 0x1); Thread.Sleep(30);
            SendMouse(-1, 0, 0x1); Thread.Sleep(30);
            SetCursorPos(x, y); Thread.Sleep(40);
            SendMouse(0, 0, right ? 0x8u : 0x2u);
            Thread.Sleep(80);
            SendMouse(0, 0, right ? 0x10u : 0x4u);
        }
    }

    static class KeyNames
    {
        static readonly Dictionary<int, string> Names = new Dictionary<int, string> {
            {0x08,"Backspace"},{0x09,"Tab"},{0x0D,"Enter"},{0x10,"Shift"},{0x11,"Ctrl"},{0x12,"Alt"},{0x13,"Pause"},
            {0x14,"Caps Lock"},{0x1B,"Esc"},{0x20,"Space"},{0x21,"Page Up"},{0x22,"Page Down"},{0x23,"End"},{0x24,"Home"},
            {0x25,"Left arrow"},{0x26,"Up arrow"},{0x27,"Right arrow"},{0x28,"Down arrow"},{0x2D,"Insert"},{0x2E,"Delete"},
            {0x6A,"Numpad *"},{0x6B,"Numpad +"},{0x6D,"Numpad -"},{0x6E,"Numpad ."},{0x6F,"Numpad /"},
            {0x90,"Num Lock"},{0x91,"Scroll Lock"},{0xA0,"Left Shift"},{0xA1,"Right Shift"},{0xA2,"Left Ctrl"},
            {0xA3,"Right Ctrl"},{0xA4,"Left Alt"},{0xA5,"Right Alt"}
        };

        public static string Of(int vk)
        {
            string s;
            if (Names.TryGetValue(vk, out s)) return s;
            if (vk >= 0x60 && vk <= 0x69) return "Numpad " + (vk - 0x60);
            if (vk >= 0x70 && vk <= 0x87) return "F" + (vk - 0x6F);
            uint c = Native.MapVirtualKey((uint)vk, 2 /*VK_TO_CHAR*/) & 0x7FFF;
            return c > 32 ? ((char)c).ToString().ToUpper() : "Key " + vk;
        }
    }

    // Two quiet, rounded notes: rising for start, falling for stop.
    static class Chime
    {
        const int Rate = 44100;
        const double Volume = 0.09; // of full scale

        public static void Play(bool start)
        {
            Task.Run(() =>
            {
                try
                {
                    using (MemoryStream wav = Make(start))
                    using (System.Media.SoundPlayer player = new System.Media.SoundPlayer(wav)) player.PlaySync();
                }
                catch (InvalidOperationException) { } // no sound device: carry on silently
            });
        }

        public static MemoryStream Make(bool start)
        {
            double[] notes = start ? new[] { 523.25, 783.99 } : new[] { 659.25, 440.0 };
            const double gap = 0.11, length = 0.55;
            int count = (int)(Rate * length);
            MemoryStream stream = new MemoryStream();
            BinaryWriter w = new BinaryWriter(stream);
            w.Write(Encoding.ASCII.GetBytes("RIFF")); w.Write(36 + count * 2);
            w.Write(Encoding.ASCII.GetBytes("WAVEfmt ")); w.Write(16);
            w.Write((short)1); w.Write((short)1); w.Write(Rate); w.Write(Rate * 2); w.Write((short)2); w.Write((short)16);
            w.Write(Encoding.ASCII.GetBytes("data")); w.Write(count * 2);
            for (int i = 0; i < count; i++)
            {
                double t = (double)i / Rate, sum = 0;
                for (int n = 0; n < notes.Length; n++)
                {
                    double age = t - n * gap;
                    if (age < 0) continue;
                    // Eases in over 15 ms and fades away, so there's no click or harsh edge.
                    sum += Math.Sin(2 * Math.PI * notes[n] * age) * Math.Min(1, age / 0.015) * Math.Exp(-age * 9);
                }
                double fadeOut = Math.Min(1, (length - t) / 0.05);
                w.Write((short)(sum * fadeOut * Volume * short.MaxValue));
            }
            w.Flush();
            stream.Position = 0;
            return stream;
        }
    }

    // =====================================================================
    //  Saved data
    // =====================================================================

    [DataContract]
    class GameAction
    {
        [DataMember] public bool IsClick { get; set; }
        [DataMember] public int Vk { get; set; }            // key presses
        [DataMember] public bool RightButton { get; set; }  // clicks
        [DataMember] public double X { get; set; }          // clicks: 0-1 across the game window,
        [DataMember] public double Y { get; set; }          // so they still fit if it's moved or resized

        public int Number { get; set; }
        public bool IsKey { get { return !IsClick; } }
        public bool CanMoveUp { get { return Number > 1; } }
        public string ButtonText { get { return RightButton ? "Right" : "Left"; } }
        public string Title
        {
            get { return IsClick ? (RightButton ? "Right click" : "Left click") : "Press " + KeyNames.Of(Vk); }
        }
        public string Detail
        {
            get
            {
                return IsClick ? string.Format("{0:0}% across, {1:0}% down the game window", X * 100, Y * 100) : "Tapped once";
            }
        }
        public GameAction Copy() { return (GameAction)MemberwiseClone(); }
    }

    [DataContract]
    class Preset : INotifyPropertyChanged
    {
        string name = "";
        [DataMember] public string Name { get { return name; } set { name = value; Changed("Name"); Changed("Initial"); } }
        [DataMember] public string GameName { get; set; }
        [DataMember] public long PlaceId { get; set; }
        [DataMember] public long UniverseId { get; set; }
        [DataMember] public int Minutes { get; set; }
        [DataMember] public List<GameAction> Actions { get; set; }

        public ImageSource Icon { get; set; }
        public ImageSource Cover { get; set; }
        public string Subtitle { get { return string.IsNullOrEmpty(GameName) ? "Any game" : GameName; } }
        public string Link { get { return PlaceId > 0 ? "https://www.roblox.com/games/" + PlaceId : ""; } }
        public string Initial
        {
            get
            {
                foreach (char c in name ?? "") if (char.IsLetterOrDigit(c)) return char.ToUpper(c).ToString();
                return "?";
            }
        }

        public event PropertyChangedEventHandler PropertyChanged;
        void Changed(string p) { if (PropertyChanged != null) PropertyChanged(this, new PropertyChangedEventArgs(p)); }
        public void GameChanged() { Changed("Subtitle"); Changed("Icon"); Changed("Cover"); }

        public static Preset Create(string name, int vk)
        {
            Preset p = new Preset { Name = name, Minutes = 10, Actions = new List<GameAction>() };
            p.Actions.Add(new GameAction { Vk = vk });
            return p;
        }
    }

    [DataContract]
    class AppData
    {
        [DataMember] public List<Preset> Presets { get; set; }
        [DataMember] public int Selected { get; set; }
        [DataMember] public int HotkeyVk { get; set; }
        [DataMember] public int HotkeyMods { get; set; }   // 1 = Alt, 2 = Ctrl, 4 = Shift
        [DataMember] public bool Beep { get; set; }
    }

    class Store
    {
        public readonly string Folder, ArtFolder;
        readonly string file;

        public Store(string folder)
        {
            Folder = folder;
            ArtFolder = IOPath.Combine(folder, "art");
            file = IOPath.Combine(folder, "presets.json");
            Directory.CreateDirectory(ArtFolder);
        }

        public AppData Load()
        {
            AppData data = null;
            if (File.Exists(file))
            {
                try { data = Json.Read<AppData>(File.ReadAllBytes(file)); }
                catch (Exception)
                {
                    // Unreadable: keep a copy rather than saving over the user's presets.
                    try { File.Copy(file, file + ".broken", true); } catch (IOException) { }
                }
            }
            if (data == null) data = FromVersion1();
            if (data.Presets == null) data.Presets = new List<Preset>();
            data.Presets.RemoveAll(p => p == null);
            foreach (Preset p in data.Presets)
            {
                if (p.Actions == null) p.Actions = new List<GameAction>();
                p.Actions.RemoveAll(a => a == null);
                p.Minutes = Math.Max(1, Math.Min(19, p.Minutes));
                LoadArt(p);
            }
            if (data.HotkeyVk == 0) data.HotkeyVk = 0x77; // F8
            return data;
        }

        // Carries over the settings from AFKinator 1 (settings.ini).
        AppData FromVersion1()
        {
            AppData data = new AppData { Presets = new List<Preset>(), HotkeyVk = 0x77, Beep = true };
            Preset p = Preset.Create("My preset", 0x20);
            data.Presets.Add(p);
            try
            {
                string ini = IOPath.Combine(Folder, "settings.ini");
                if (!File.Exists(ini)) return data;
                foreach (string line in File.ReadAllLines(ini))
                {
                    int eq = line.IndexOf('=');
                    if (eq < 0) continue;
                    string k = line.Substring(0, eq).Trim(), v = line.Substring(eq + 1).Trim();
                    int n;
                    if (k == "interval" && int.TryParse(v, out n)) p.Minutes = n;
                    else if (k == "key" && v.Length == 1) p.Actions[0].Vk = v[0];
                    else if (k == "beep") data.Beep = v != "0";
                    else if (k == "hotkey" && int.TryParse(v, out n) && (n & 0xFFFF) != 0)
                    {
                        data.HotkeyVk = n & 0xFFFF;
                        data.HotkeyMods = ((n & 0x40000) != 0 ? 1 : 0) | ((n & 0x20000) != 0 ? 2 : 0) | ((n & 0x10000) != 0 ? 4 : 0);
                    }
                }
            }
            catch (IOException) { }
            return data;
        }

        public void Save(AppData data)
        {
            // Write to a second file first, so a crash part-way can't lose the presets.
            string temp = file + ".tmp";
            File.WriteAllBytes(temp, Json.Write(data));
            if (File.Exists(file)) File.Replace(temp, file, null); else File.Move(temp, file);
        }

        public string IconPath(long universe) { return IOPath.Combine(ArtFolder, universe + "-icon.png"); }
        public string CoverPath(long universe) { return IOPath.Combine(ArtFolder, universe + "-cover.png"); }

        public void LoadArt(Preset p)
        {
            p.Icon = p.UniverseId > 0 ? LoadImage(IconPath(p.UniverseId), 96) : null;
            p.Cover = p.UniverseId > 0 ? LoadImage(CoverPath(p.UniverseId), 0) : null;
        }

        static ImageSource LoadImage(string path, int width)
        {
            if (!File.Exists(path)) return null;
            try
            {
                BitmapImage b = new BitmapImage();
                b.BeginInit();
                b.CacheOption = BitmapCacheOption.OnLoad;
                b.CreateOptions = BitmapCreateOptions.IgnoreImageCache;
                if (width > 0) b.DecodePixelWidth = width;
                b.UriSource = new Uri(path);
                b.EndInit();
                b.Freeze();
                return b;
            }
            catch (Exception) { return null; } // a damaged picture shouldn't stop the app
        }
    }

    static class Json
    {
        public static T Read<T>(byte[] bytes)
        {
            using (MemoryStream s = new MemoryStream(bytes))
                return (T)new DataContractJsonSerializer(typeof(T)).ReadObject(s);
        }
        public static byte[] Write<T>(T value)
        {
            using (MemoryStream s = new MemoryStream())
            {
                new DataContractJsonSerializer(typeof(T)).WriteObject(s, value);
                return s.ToArray();
            }
        }
    }

    // =====================================================================
    //  Roblox game lookup (public web API, no sign-in; only the game's ID is sent)
    // =====================================================================

    class GameInfo { public long PlaceId, UniverseId; public string Name; }

    class LookupException : Exception { public LookupException(string m) : base(m) { } }

    static class RobloxWeb
    {
        #pragma warning disable 649 // filled in by the JSON reader
        [DataContract] class UniverseReply { [DataMember(Name = "universeId")] public long? Id; }
        [DataContract] class Game { [DataMember(Name = "name")] public string Name; }
        [DataContract] class GamesReply { [DataMember(Name = "data")] public List<Game> Data; }
        [DataContract] class Thumb
        {
            [DataMember(Name = "state")] public string State;
            [DataMember(Name = "imageUrl")] public string Url;
        }
        [DataContract] class IconReply { [DataMember(Name = "data")] public List<Thumb> Data; }
        [DataContract] class GameThumbs { [DataMember(Name = "thumbnails")] public List<Thumb> Thumbs; }
        [DataContract] class CoverReply { [DataMember(Name = "data")] public List<GameThumbs> Data; }
        #pragma warning restore 649

        static readonly HttpClient http = new HttpClient { Timeout = TimeSpan.FromSeconds(12), MaxResponseContentBufferSize = 8 << 20 };

        public static long ParsePlaceId(string link)
        {
            link = (link ?? "").Trim();
            Match m = Regex.Match(link, @"^(\d{1,18})$");
            if (!m.Success) m = Regex.Match(link, @"roblox\.com/(?:[a-z]{2}(?:-[a-z]{2})?/)?(?:games|experiences)/(\d{1,18})", RegexOptions.IgnoreCase);
            if (!m.Success) m = Regex.Match(link, @"roblox.*[?&/]placeId=(\d{1,18})", RegexOptions.IgnoreCase);
            if (m.Success) return long.Parse(m.Groups[1].Value);
            if (Regex.IsMatch(link, @"roblox\.com/share|ro\.blox\.com", RegexOptions.IgnoreCase))
                throw new LookupException("Share links don't include the game's ID. Open the game's page in your browser and copy the address from there.");
            throw new LookupException("That doesn't look like a Roblox game link. It should look like roblox.com/games/123456/...");
        }

        static async Task<T> Get<T>(string url)
        {
            return Json.Read<T>(await http.GetByteArrayAsync(url));
        }

        public static async Task<GameInfo> Lookup(string link, Store store)
        {
            long place = ParsePlaceId(link);
            try
            {
                UniverseReply u = await Get<UniverseReply>("https://apis.roblox.com/universes/v1/places/" + place + "/universe");
                if (u.Id == null) throw new LookupException("Roblox doesn't have a game with that ID.");
                long id = u.Id.Value;

                GamesReply g = await Get<GamesReply>("https://games.roblox.com/v1/games?universeIds=" + id);
                if (g.Data == null || g.Data.Count == 0) throw new LookupException("Roblox didn't return any details for that game.");

                await SaveArt("https://thumbnails.roblox.com/v1/games/icons?universeIds=" + id + "&size=256x256&format=Png&isCircular=false",
                    b => { IconReply r = Json.Read<IconReply>(b); return r.Data == null ? null : r.Data.FirstOrDefault(); }, store.IconPath(id));
                await SaveArt("https://thumbnails.roblox.com/v1/games/multiget/thumbnails?universeIds=" + id + "&countPerUniverse=1&defaults=true&size=768x432&format=Png&isCircular=false",
                    b =>
                    {
                        CoverReply r = Json.Read<CoverReply>(b);
                        GameThumbs t = r.Data == null ? null : r.Data.FirstOrDefault();
                        return t == null || t.Thumbs == null ? null : t.Thumbs.FirstOrDefault();
                    }, store.CoverPath(id));

                return new GameInfo { PlaceId = place, UniverseId = id, Name = (g.Data[0].Name ?? "").Trim() };
            }
            catch (HttpRequestException) { throw new LookupException("Couldn't reach Roblox. Check your connection and try again."); }
            catch (TaskCanceledException) { throw new LookupException("Roblox took too long to answer. Try again in a moment."); }
            catch (SerializationException) { throw new LookupException("Roblox sent back something unexpected. Try again later."); }
        }

        // Art is a bonus: if it can't be fetched, the game's name is still filled in.
        static async Task SaveArt(string api, Func<byte[], Thumb> pick, string path)
        {
            try
            {
                for (int attempt = 0; attempt < 3; attempt++)
                {
                    Thumb t = pick(await http.GetByteArrayAsync(api));
                    if (t != null && t.State == "Completed" && t.Url != null)
                    {
                        Uri uri = new Uri(t.Url);
                        if (uri.Scheme != "https" || !uri.Host.EndsWith(".rbxcdn.com")) return;
                        File.WriteAllBytes(path, await http.GetByteArrayAsync(uri));
                        return;
                    }
                    if (t == null || t.State != "Pending") return;
                    await Task.Delay(700); // Roblox is still making the picture
                }
            }
            catch (HttpRequestException) { }
            catch (TaskCanceledException) { }
            catch (SerializationException) { }
            catch (IOException) { }
        }
    }

    // =====================================================================
    //  Playing a preset in the Roblox window
    // =====================================================================

    static class Player
    {
        public static string ProcessName = "RobloxPlayerBeta";
        public static volatile bool Cancel;

        public static List<IntPtr> Windows()
        {
            List<IntPtr> list = new List<IntPtr>();
            foreach (Process p in Process.GetProcessesByName(ProcessName))
                using (p) if (p.MainWindowHandle != IntPtr.Zero) list.Add(p.MainWindowHandle);
            return list;
        }

        // Returns null if everything was sent, otherwise what went wrong. "sent" is how many actions got through.
        // Runs on a background thread.
        public static string Play(IntPtr game, List<GameAction> actions, out int sent)
        {
            sent = 0;
            IntPtr previous = Native.GetForegroundWindow();
            Native.POINT cursor;
            bool haveCursor = Native.GetCursorPos(out cursor);
            bool wasMinimized = Native.IsIconic(game), clicked = false;
            string problem = null;

            if (wasMinimized) { Native.ShowWindow(game, Native.SW_RESTORE); Thread.Sleep(300); }
            if (!Native.Focus(game)) problem = "Couldn't switch to Roblox";
            else
            {
                Thread.Sleep(150);
                foreach (GameAction a in actions)
                {
                    if (Cancel) { problem = "Stopped"; break; }
                    // Never type or click into another program if you switch away part-way through.
                    if (Native.GetForegroundWindow() != game) { problem = "Interrupted because you switched windows"; break; }
                    if (a.IsClick)
                    {
                        Native.RECT r;
                        if (!Native.GetClientArea(game, out r)) { problem = "Couldn't find the game window"; break; }
                        int x = r.Left + (int)Math.Min(r.Right - r.Left - 1, a.X * (r.Right - r.Left));
                        int y = r.Top + (int)Math.Min(r.Bottom - r.Top - 1, a.Y * (r.Bottom - r.Top));
                        if (!Native.WindowIsAt(game, x, y)) { problem = "A click was skipped because another window covers that spot"; continue; }
                        Native.Click(x, y, a.RightButton);
                        clicked = true;
                    }
                    else Native.TapKey(a.Vk);
                    sent++;
                    Thread.Sleep(200);
                }
            }

            if (clicked && haveCursor) Native.SetCursorPos(cursor.X, cursor.Y);
            bool stillInGame = Native.GetForegroundWindow() == game;
            if (wasMinimized) Native.ShowWindow(game, Native.SW_MINIMIZE);
            if (previous != game && (stillInGame || wasMinimized)) Native.Focus(previous);
            return problem;
        }
    }

    // A see-through sheet over the Roblox window: click it to choose a spot.
    class SpotPicker : Window
    {
        readonly Native.RECT area;
        public bool Picked, RightButton;
        public double SpotX, SpotY;

        public SpotPicker(Native.RECT area, List<GameAction> existing)
        {
            this.area = area;
            Title = "AFKinator - choose a spot";
            WindowStyle = WindowStyle.None; ResizeMode = ResizeMode.NoResize; AllowsTransparency = true;
            ShowInTaskbar = false; Topmost = true; Cursor = Cursors.Cross;
            WindowStartupLocation = WindowStartupLocation.Manual;
            Left = Top = 0; Width = Height = 100;
            Background = new SolidColorBrush(Color.FromArgb(120, 8, 11, 24));

            Grid grid = new Grid();
            Canvas marks = new Canvas();
            grid.Children.Add(marks);
            Border tip = new Border
            {
                Background = new SolidColorBrush(Color.FromRgb(20, 26, 48)),
                BorderBrush = new LinearGradientBrush(Color.FromRgb(40, 200, 120), Color.FromRgb(91, 108, 255), 0),
                BorderThickness = new Thickness(1.5), CornerRadius = new CornerRadius(12), Padding = new Thickness(18, 10, 18, 11),
                HorizontalAlignment = HorizontalAlignment.Center, VerticalAlignment = VerticalAlignment.Top,
                Margin = new Thickness(10, 24, 10, 0), IsHitTestVisible = false,
                Child = new TextBlock
                {
                    Text = "Left-click or right-click the spot you want AFKinator to click. Esc to cancel.",
                    Foreground = Brushes.White, FontFamily = new FontFamily("Segoe UI"), FontSize = 14, TextWrapping = TextWrapping.Wrap
                }
            };
            grid.Children.Add(tip);
            Content = grid;

            marks.SizeChanged += delegate
            {
                marks.Children.Clear();
                foreach (GameAction a in existing.Where(e => e.IsClick))
                {
                    Border dot = new Border
                    {
                        Width = 26, Height = 26, CornerRadius = new CornerRadius(13), IsHitTestVisible = false,
                        Background = new SolidColorBrush(Color.FromArgb(220, 40, 170, 160)),
                        Child = new TextBlock
                        {
                            Text = a.Number.ToString(), Foreground = Brushes.White, FontWeight = FontWeights.Bold,
                            HorizontalAlignment = HorizontalAlignment.Center, VerticalAlignment = VerticalAlignment.Center
                        }
                    };
                    Canvas.SetLeft(dot, a.X * marks.ActualWidth - 13);
                    Canvas.SetTop(dot, a.Y * marks.ActualHeight - 13);
                    marks.Children.Add(dot);
                }
            };

            // Place it in real screen pixels, so it lines up whatever the display scaling is.
            SourceInitialized += delegate
            {
                Native.SetWindowPos(new WindowInteropHelper(this).Handle, new IntPtr(-1), area.Left, area.Top,
                    area.Right - area.Left, area.Bottom - area.Top, 0);
            };
            Loaded += delegate { Native.Focus(new WindowInteropHelper(this).Handle); };
            KeyDown += (s, e) => { if (e.Key == Key.Escape) Close(); };
            MouseUp += OnMouseUp;
        }

        void OnMouseUp(object sender, MouseButtonEventArgs e)
        {
            if (e.ChangedButton != MouseButton.Left && e.ChangedButton != MouseButton.Right) return;
            Native.POINT p;
            Native.GetCursorPos(out p);
            SpotX = Clamp((p.X - area.Left + 0.5) / (area.Right - area.Left));
            SpotY = Clamp((p.Y - area.Top + 0.5) / (area.Bottom - area.Top));
            RightButton = e.ChangedButton == MouseButton.Right;
            Picked = true;
            Close();
        }

        static double Clamp(double v) { return Math.Max(0, Math.Min(1, v)); }
    }

    // =====================================================================
    //  Main window
    // =====================================================================

    class MainController
    {
        const int HOTKEY_ID = 1, WM_HOTKEY = 0x0312;

        public readonly Window Window;
        readonly Store store;
        readonly AppData data;
        readonly ObservableCollection<Preset> presets;
        readonly DispatcherTimer tick, saveTimer;

        readonly ListBox presetList;
        readonly TextBox nameBox, linkBox;
        readonly TextBlock linkStatus, intervalText, statusText, detailText, overlayTitle, overlayText, noActions, hotkeyWarning;
        readonly Button startButton, testButton, fetchButton, hotkeyButton, overlayOk, overlayCancel;
        readonly Slider intervalSlider;
        readonly CheckBox beepBox;
        readonly ItemsControl actionList;
        readonly FrameworkElement overlay, hero;
        readonly Ellipse statusDot;

        IntPtr handle;
        bool loadingPreset, running, playing, picking;
        DateTime nextRun;
        string waitNote, lastResult = "Nothing sent yet";

        // What the "press a key" / "are you sure" panel does with its answer.
        Action<Key> onKeyCaptured;
        Action onConfirmed;

        T Find<T>(string name) where T : class { return (T)Window.FindName(name); }

        public MainController(Store store)
        {
            this.store = store;
            data = store.Load();
            if (data.Presets.Count == 0) data.Presets.Add(Preset.Create("My preset", 0x20));
            presets = new ObservableCollection<Preset>(data.Presets);

            using (Stream s = typeof(MainController).Assembly.GetManifestResourceStream("MainWindow.xaml"))
                Window = (Window)XamlReader.Load(s);

            presetList = Find<ListBox>("PresetList"); nameBox = Find<TextBox>("NameBox"); linkBox = Find<TextBox>("LinkBox");
            linkStatus = Find<TextBlock>("LinkStatus"); intervalText = Find<TextBlock>("IntervalText");
            statusText = Find<TextBlock>("StatusText"); detailText = Find<TextBlock>("DetailText");
            overlayTitle = Find<TextBlock>("OverlayTitle"); overlayText = Find<TextBlock>("OverlayText");
            noActions = Find<TextBlock>("NoActions"); hotkeyWarning = Find<TextBlock>("HotkeyWarning");
            startButton = Find<Button>("StartButton"); testButton = Find<Button>("TestButton"); fetchButton = Find<Button>("FetchButton");
            hotkeyButton = Find<Button>("HotkeyButton"); overlayOk = Find<Button>("OverlayOk"); overlayCancel = Find<Button>("OverlayCancel");
            intervalSlider = Find<Slider>("IntervalSlider"); beepBox = Find<CheckBox>("BeepBox");
            actionList = Find<ItemsControl>("ActionList"); overlay = Find<FrameworkElement>("Overlay"); hero = Find<FrameworkElement>("Hero");
            statusDot = Find<Ellipse>("StatusDot");

            try
            {
                Window.Icon = Imaging.CreateBitmapSourceFromHIcon(
                    System.Drawing.Icon.ExtractAssociatedIcon(System.Reflection.Assembly.GetExecutingAssembly().Location).Handle,
                    Int32Rect.Empty, BitmapSizeOptions.FromEmptyOptions());
            }
            catch (Exception) { } // only cosmetic
            Window.Height = Math.Min(Window.Height, SystemParameters.WorkArea.Height - 20);
            Window.Width = Math.Min(Window.Width, SystemParameters.WorkArea.Width - 20);

            saveTimer = new DispatcherTimer { Interval = TimeSpan.FromMilliseconds(500) };
            saveTimer.Tick += delegate { SaveNow(); };
            tick = new DispatcherTimer { Interval = TimeSpan.FromMilliseconds(250) };
            tick.Tick += delegate { OnTick(); };

            WireEvents();
            beepBox.IsChecked = data.Beep;
            presetList.ItemsSource = presets;
            presetList.SelectedIndex = Math.Max(0, Math.Min(presets.Count - 1, data.Selected));
            UpdateStatus();
            tick.Start();
        }

        Preset Current { get { return (Preset)presetList.SelectedItem; } }

        void WireEvents()
        {
            Find<Button>("MinimizeButton").Click += delegate { Window.WindowState = WindowState.Minimized; };
            Find<Button>("CloseButton").Click += delegate { Window.Close(); };
            Window.StateChanged += delegate
            {
                // Borderless windows hang slightly off the screen when maximized.
                Find<Grid>("Root").Margin = new Thickness(Window.WindowState == WindowState.Maximized ? 7 : 0);
            };

            presetList.SelectionChanged += delegate { ShowPreset(); };
            Find<Button>("NewButton").Click += delegate
            {
                AddPreset(Preset.Create(UniqueName("New preset"), 0x20));
                linkBox.Focus();
            };
            Find<Button>("DuplicateButton").Click += delegate { DuplicatePreset(); };
            Find<Button>("DeleteButton").Click += delegate
            {
                Preset p = Current;
                Confirm("Delete this preset?", "\"" + p.Name + "\" will be removed. This can't be undone.", "Delete", () => DeletePreset(p));
            };

            nameBox.TextChanged += delegate { if (!loadingPreset) { Current.Name = nameBox.Text; SaveSoon(); } };
            nameBox.LostKeyboardFocus += delegate { if (nameBox.Text.Trim() == "") nameBox.Text = UniqueName("New preset"); };
            nameBox.KeyDown += (s, e) => { if (e.Key == Key.Enter) Keyboard.ClearFocus(); };

            fetchButton.Click += async delegate { await FetchGame(); };
            linkBox.KeyDown += async (s, e) => { if (e.Key == Key.Enter) await FetchGame(); };
            DataObject.AddPastingHandler(linkBox, (s, e) =>
                Window.Dispatcher.BeginInvoke(new Action(async () => await FetchGame()), DispatcherPriority.Background));

            intervalSlider.ValueChanged += delegate
            {
                int m = (int)intervalSlider.Value;
                intervalText.Text = m == 1 ? "1 minute" : m + " minutes";
                if (loadingPreset) return;
                Current.Minutes = m;
                ClampNextRun();
                SaveSoon();
            };
            beepBox.Click += delegate { data.Beep = beepBox.IsChecked == true; SaveSoon(); };

            Find<Button>("AddKeyButton").Click += delegate { CaptureActionKey(null); };
            Find<Button>("AddClickButton").Click += delegate { PickSpot(null); };
            actionList.AddHandler(Button.ClickEvent, new RoutedEventHandler(OnActionButton));

            hotkeyButton.Click += delegate { CaptureHotkey(); };
            startButton.Click += delegate { SetRunning(!running); };
            testButton.Click += async delegate { await PlayNow(true); };

            overlayCancel.Click += delegate { CloseOverlay(); };
            overlayOk.Click += delegate { Action a = onConfirmed; CloseOverlay(); if (a != null) a(); };
            Window.PreviewKeyDown += OnPreviewKeyDown;
            Window.Deactivated += delegate { if (onKeyCaptured != null) CloseOverlay(); };

            Window.SourceInitialized += delegate
            {
                handle = new WindowInteropHelper(Window).Handle;
                HwndSource.FromHwnd(handle).AddHook(WndProc);
                RegisterHotkey();
            };
            Window.Closing += delegate
            {
                Player.Cancel = true;
                Native.UnregisterHotKey(handle, HOTKEY_ID);
                Native.KeepAwake(false);
                SaveNow();
            };
        }

        // ---------- Presets ----------

        void ShowPreset()
        {
            Preset p = Current;
            if (p == null) return;
            loadingPreset = true;
            hero.DataContext = p;
            nameBox.Text = p.Name;
            linkBox.Text = p.Link;
            SetLinkStatus("Fills in the game's name and cover art for you.", false);
            intervalSlider.Value = p.Minutes;
            loadingPreset = false;
            RefreshActions();
            ClampNextRun();
            SaveSoon();
        }

        void AddPreset(Preset p)
        {
            presets.Add(p);
            presetList.SelectedItem = p;
            presetList.ScrollIntoView(p);
            SaveSoon();
        }

        void DuplicatePreset()
        {
            Preset p = Current;
            AddPreset(new Preset
            {
                Name = UniqueName(p.Name), GameName = p.GameName, PlaceId = p.PlaceId, UniverseId = p.UniverseId,
                Minutes = p.Minutes, Actions = p.Actions.Select(a => a.Copy()).ToList(), Icon = p.Icon, Cover = p.Cover
            });
        }

        void DeletePreset(Preset p)
        {
            int i = presets.IndexOf(p);
            if (i < 0) return;
            if (running && p == Current) SetRunning(false);
            if (presets.Count == 1) presets.Add(Preset.Create("My preset", 0x20));
            presets.Remove(p);
            presetList.SelectedIndex = Math.Min(i, presets.Count - 1);
            SaveSoon();
        }

        // "Adopt Me!" -> "Adopt Me! (2)" when that name is taken, so each game can have several presets.
        string UniqueName(string wanted)
        {
            string root = Regex.Replace(wanted.Trim(), @" \(\d+\)$", ""), name = root;
            for (int n = 2; presets.Any(p => p.Name == name); n++) name = root + " (" + n + ")";
            return name;
        }

        async Task FetchGame()
        {
            Preset p = Current;
            if (!fetchButton.IsEnabled || p == null) return;
            fetchButton.IsEnabled = false;
            SetLinkStatus("Looking up the game...", false);
            try
            {
                GameInfo g = await RobloxWeb.Lookup(linkBox.Text, store);
                // Keep a name you typed yourself; replace one that was filled in automatically.
                string root = Regex.Replace(p.Name.Trim(), @" \(\d+\)$", "");
                bool autoNamed = root == "" || root == "New preset" || root == "My preset" || root == p.GameName;
                bool newGame = p.GameName != g.Name;
                p.GameName = g.Name; p.PlaceId = g.PlaceId; p.UniverseId = g.UniverseId;
                if (autoNamed && newGame && g.Name != "") p.Name = UniqueName(g.Name);
                store.LoadArt(p);
                p.GameChanged();
                if (p == Current)
                {
                    loadingPreset = true;
                    nameBox.Text = p.Name; linkBox.Text = p.Link;
                    loadingPreset = false;
                    SetLinkStatus("Found " + g.Name + (p.Cover == null ? " (no cover art available)" : ""), false);
                }
                SaveSoon();
            }
            catch (LookupException ex) { if (p == Current) SetLinkStatus(ex.Message, true); }
            finally { fetchButton.IsEnabled = true; }
        }

        void SetLinkStatus(string text, bool error)
        {
            linkStatus.Text = text;
            linkStatus.Foreground = (Brush)Window.Resources[error ? "Danger" : "Muted"];
        }

        void SaveSoon() { saveTimer.Stop(); saveTimer.Start(); }

        void SaveNow()
        {
            saveTimer.Stop();
            data.Presets = presets.ToList();
            data.Selected = Math.Max(0, presetList.SelectedIndex);
            try { store.Save(data); }
            catch (Exception ex)
            {
                if (!(ex is IOException) && !(ex is UnauthorizedAccessException)) throw;
                lastResult = "Couldn't save your presets: " + ex.Message;
            }
        }

        // ---------- Actions ----------

        void RefreshActions()
        {
            List<GameAction> list = Current.Actions;
            for (int i = 0; i < list.Count; i++) list[i].Number = i + 1;
            actionList.ItemsSource = null;
            actionList.ItemsSource = list;
            noActions.Visibility = list.Count == 0 ? Visibility.Visible : Visibility.Collapsed;
            if (running && list.Count == 0) SetRunning(false);
            UpdateStatus();
        }

        void ActionsChanged() { RefreshActions(); SaveSoon(); }

        void OnActionButton(object sender, RoutedEventArgs e)
        {
            Button b = e.OriginalSource as Button;
            GameAction a = b == null ? null : b.DataContext as GameAction;
            if (a == null) return;
            List<GameAction> list = Current.Actions;
            switch ((string)b.Tag)
            {
                case "remove": list.Remove(a); ActionsChanged(); break;
                case "button": a.RightButton = !a.RightButton; ActionsChanged(); break;
                case "key": CaptureActionKey(a); break;
                case "spot": PickSpot(a); break;
                case "up":
                    int i = list.IndexOf(a);
                    if (i > 0) { list.RemoveAt(i); list.Insert(i - 1, a); ActionsChanged(); }
                    break;
            }
        }

        void CaptureActionKey(GameAction existing)
        {
            Preset p = Current;
            CaptureKey("Press a key", "Any key works, including Shift, arrows and F-keys. Esc to cancel.", key =>
            {
                int vk = KeyInterop.VirtualKeyFromKey(key);
                if (key == Key.LWin || key == Key.RWin || key == Key.Pause || Native.MapVirtualKey((uint)vk, 4) == 0)
                { overlayText.Text = "That key can't be used. Try another one, or Esc to cancel."; return; }
                if (vk == data.HotkeyVk)
                { overlayText.Text = KeyNames.Of(vk) + " is your start/stop hotkey. Try another key, or Esc to cancel."; return; }
                CloseOverlay();
                if (existing == null) p.Actions.Add(new GameAction { Vk = vk }); else existing.Vk = vk;
                ActionsChanged();
            });
        }

        async void PickSpot(GameAction existing)
        {
            if (picking || playing) return;
            List<IntPtr> games = Player.Windows();
            if (games.Count == 0)
            {
                ShowOverlay("Open Roblox first", "To choose where to click, join your game, then try again. You'll click the spot right on top of it.", null, "OK");
                return;
            }
            picking = true;
            Preset p = Current;
            try
            {
                IntPtr game = games[0];
                Window.Hide();
                if (Native.IsIconic(game)) Native.ShowWindow(game, Native.SW_RESTORE);
                await Task.Run(() => Native.Focus(game));
                await Task.Delay(250);
                Native.RECT area;
                if (!Native.GetClientArea(game, out area)) return;

                SpotPicker picker = new SpotPicker(area, p.Actions);
                picker.ShowDialog();
                if (!picker.Picked) return;
                GameAction a = existing;
                if (a == null) { a = new GameAction { IsClick = true }; p.Actions.Add(a); }
                a.X = picker.SpotX; a.Y = picker.SpotY; a.RightButton = picker.RightButton;
                ActionsChanged();
            }
            finally
            {
                picking = false;
                Window.Show();
                Window.Activate();
            }
        }

        // ---------- Overlay panel ----------

        void ShowOverlay(string title, string text, string ok, string cancel)
        {
            overlayTitle.Text = title; overlayText.Text = text;
            overlayOk.Content = ok; overlayOk.Visibility = ok == null ? Visibility.Collapsed : Visibility.Visible;
            overlayCancel.Content = cancel;
            overlay.Visibility = Visibility.Visible;
            overlayCancel.Focus();
        }

        void Confirm(string title, string text, string ok, Action then) { ShowOverlay(title, text, ok, "Cancel"); onConfirmed = then; }

        void CaptureKey(string title, string text, Action<Key> then) { ShowOverlay(title, text, null, "Cancel"); onKeyCaptured = then; }

        void CloseOverlay()
        {
            bool wasCapturing = onKeyCaptured != null;
            onKeyCaptured = null; onConfirmed = null;
            overlay.Visibility = Visibility.Collapsed;
            if (wasCapturing) RegisterHotkey();
        }

        void OnPreviewKeyDown(object sender, KeyEventArgs e)
        {
            if (overlay.Visibility != Visibility.Visible) return;
            Key key = e.Key == Key.System ? e.SystemKey : e.Key == Key.ImeProcessed ? e.ImeProcessedKey : e.Key;
            if (key == Key.Escape) { CloseOverlay(); e.Handled = true; }
            else if (onKeyCaptured != null)
            {
                e.Handled = true;
                if (!e.IsRepeat) onKeyCaptured(key);
            }
        }

        // ---------- Hotkey ----------

        string HotkeyText()
        {
            return ((data.HotkeyMods & 2) != 0 ? "Ctrl+" : "") + ((data.HotkeyMods & 4) != 0 ? "Shift+" : "")
                + ((data.HotkeyMods & 1) != 0 ? "Alt+" : "") + KeyNames.Of(data.HotkeyVk);
        }

        bool RegisterHotkey()
        {
            Native.UnregisterHotKey(handle, HOTKEY_ID);
            bool ok = Native.RegisterHotKey(handle, HOTKEY_ID, 0x4000u | (uint)data.HotkeyMods, (uint)data.HotkeyVk);
            hotkeyButton.Content = HotkeyText();
            hotkeyWarning.Text = HotkeyText() + " is being used by another program. Pick a different hotkey.";
            hotkeyWarning.Visibility = ok ? Visibility.Collapsed : Visibility.Visible;
            UpdateStatus();
            return ok;
        }

        void CaptureHotkey()
        {
            Native.UnregisterHotKey(handle, HOTKEY_ID); // so the current one can be pressed again
            CaptureKey("Press your new hotkey", "One key or a combo like Ctrl+Shift+K. It starts and stops AFKinator from anywhere. Esc to cancel.", key =>
            {
                if (key == Key.LeftCtrl || key == Key.RightCtrl || key == Key.LeftShift || key == Key.RightShift ||
                    key == Key.LeftAlt || key == Key.RightAlt || key == Key.LWin || key == Key.RWin) return; // wait for the rest
                int vk = KeyInterop.VirtualKeyFromKey(key);
                if (vk == 0) return;
                if (presets.Any(p => p.Actions.Any(a => a.IsKey && a.Vk == vk)))
                { overlayText.Text = "One of your presets presses " + KeyNames.Of(vk) + ", so it can't be the hotkey too. Try another, or Esc to cancel."; return; }

                int oldVk = data.HotkeyVk, oldMods = data.HotkeyMods;
                ModifierKeys m = Keyboard.Modifiers;
                data.HotkeyVk = vk;
                data.HotkeyMods = ((m & ModifierKeys.Alt) != 0 ? 1 : 0) | ((m & ModifierKeys.Control) != 0 ? 2 : 0) | ((m & ModifierKeys.Shift) != 0 ? 4 : 0);
                if (!RegisterHotkey())
                {
                    overlayText.Text = HotkeyText() + " is already used by another program. Try another, or Esc to cancel.";
                    data.HotkeyVk = oldVk; data.HotkeyMods = oldMods;
                    return;
                }
                CloseOverlay();
                SaveSoon();
            });
        }

        IntPtr WndProc(IntPtr hwnd, int msg, IntPtr w, IntPtr l, ref bool handled)
        {
            if (msg == WM_HOTKEY && w.ToInt32() == HOTKEY_ID && !picking) { SetRunning(!running); handled = true; }
            return IntPtr.Zero;
        }

        // ---------- Running ----------

        void SetRunning(bool on)
        {
            if (on == running || (on && Current.Actions.Count == 0)) return;
            running = on;
            waitNote = null;
            Native.KeepAwake(on);
            if (on) nextRun = DateTime.Now.AddSeconds(3); else Player.Cancel = true;
            if (data.Beep) Chime.Play(on);
            UpdateStatus();
        }

        void ClampNextRun()
        {
            DateTime latest = DateTime.Now.AddMinutes(Current.Minutes);
            if (nextRun > latest) nextRun = latest;
        }

        async void OnTick()
        {
            if (running && !playing && !picking && DateTime.Now >= nextRun)
            {
                // Wait for a pause in your typing or mouse use (up to a minute), so nothing gets mixed up.
                if (Native.UserIdleMs() < 1500 && (DateTime.Now - nextRun).TotalSeconds < 60) waitNote = "Waiting for you to pause...";
                else await PlayNow(false);
            }
            UpdateStatus();
        }

        async Task PlayNow(bool test)
        {
            if (playing || picking || Current.Actions.Count == 0) return;
            string time = DateTime.Now.ToString("h:mm tt");
            List<IntPtr> games = Player.Windows();
            if (games.Count == 0)
            {
                lastResult = "Roblox wasn't open at " + time;
                waitNote = test ? null : "Waiting for Roblox to open...";
                if (!test) nextRun = DateTime.Now.AddSeconds(15);
                UpdateStatus();
                return;
            }

            playing = true;
            Player.Cancel = false;
            waitNote = null;
            UpdateStatus();
            List<GameAction> actions = Current.Actions.Select(a => a.Copy()).ToList();
            string problem = null;
            bool missedGame = false;
            try
            {
                foreach (IntPtr game in games)
                {
                    int sent = 0;
                    string p = await Task.Run(() => Player.Play(game, actions, out sent));
                    if (sent == 0) missedGame = true;
                    if (p != null) problem = p;
                    if (Player.Cancel) break;
                }
            }
            finally { playing = false; }

            lastResult = problem != null ? problem + " (" + time + ")"
                : "Last sent at " + time + (games.Count > 1 ? " to " + games.Count + " Roblox windows" : "");
            // If nothing reached a game, try again soon rather than risk the 20-minute kick.
            if (!missedGame) nextRun = DateTime.Now.AddMinutes(Current.Minutes);
            else if (!test) nextRun = DateTime.Now.AddSeconds(30);
            UpdateStatus();
        }

        void UpdateStatus()
        {
            if (Current == null) return;
            bool hasActions = Current.Actions.Count > 0;
            startButton.IsEnabled = running || hasActions;
            startButton.Content = (running ? "Stop" : "Start") + "  (" + HotkeyText() + ")";
            startButton.Tag = running ? "stop" : "start";
            testButton.IsEnabled = hasActions && !playing;
            statusDot.Fill = (Brush)Window.Resources[running ? "Good" : "Muted"];
            detailText.Text = lastResult;

            if (playing) statusText.Text = "Sending to Roblox...";
            else if (!running) statusText.Text = hasActions ? "Stopped" : "Add an action to get started";
            else if (waitNote != null) statusText.Text = waitNote;
            else
            {
                TimeSpan left = nextRun - DateTime.Now;
                if (left < TimeSpan.Zero) left = TimeSpan.Zero;
                statusText.Text = string.Format("Running - next in {0}:{1:00}", (int)left.TotalMinutes, left.Seconds);
            }
        }
    }

    static class Program
    {
        // Options: --data <folder>   keep presets in another folder (runs separately from the normal copy)
        //          --target <name>   use a program other than Roblox, for testing
        [STAThread]
        static void Main(string[] args)
        {
            string folder = IOPath.Combine(Environment.GetFolderPath(Environment.SpecialFolder.ApplicationData), "AFKinator");
            string mutexName = "AFKinator_SingleInstance";
            for (int i = 0; i + 1 < args.Length; i++)
            {
                if (args[i] == "--data") { folder = IOPath.GetFullPath(args[i + 1]); mutexName += "_" + (uint)folder.ToLowerInvariant().GetHashCode(); }
                if (args[i] == "--target") Player.ProcessName = args[i + 1];
            }

            bool isNew;
            using (Mutex mutex = new Mutex(true, mutexName, out isNew))
            {
                if (!isNew)
                {
                    MessageBox.Show("AFKinator is already running. Close that one first.", "AFKinator", MessageBoxButton.OK, MessageBoxImage.Information);
                    return;
                }
                ServicePointManager.SecurityProtocol |= SecurityProtocolType.Tls12;
                new Application().Run(new MainController(new Store(folder)).Window);
            }
        }
    }
}
