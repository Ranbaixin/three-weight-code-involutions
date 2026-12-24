module
public import Peer32NearData

/-! Reachable orbits after 4 steps, rows 228 to 303. -/
@[expose] public section
namespace ThreeWeight.General.Peer32.Layer
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192

theorem area4_228_247 : Area 4 stage4 228 247 3680 3957 2945 :=
  (scan_ok 4 stage4 19 228 3680 3957 2945 (by decide +kernel)).1

theorem area4_247_266 : Area 4 stage4 247 266 3957 5339 2945 :=
  (scan_ok 4 stage4 19 247 3957 5339 2945 (by decide +kernel)).1

theorem area4_228_266 : Area 4 stage4 228 266 3680 5339 5890 :=
  area4_228_247.join area4_247_266 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_266_285 : Area 4 stage4 266 285 5339 7220 2945 :=
  (scan_ok 4 stage4 19 266 5339 7220 2945 (by decide +kernel)).1

theorem area4_228_285 : Area 4 stage4 228 285 3680 7220 8835 :=
  area4_228_266.join area4_266_285 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_285_304 : Area 4 stage4 285 304 7220 32769 2791 :=
  (scan_ok 4 stage4 19 285 7220 32769 2791 (by decide +kernel)).1

theorem area4_228_304 : Area 4 stage4 228 304 3680 32769 11626 :=
  area4_228_285.join area4_285_304 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ThreeWeight.General.Peer32.Layer
