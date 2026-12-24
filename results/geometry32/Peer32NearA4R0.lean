module
public import Peer32NearData

/-! Reachable orbits after 4 steps, rows 0 to 75. -/
@[expose] public section
namespace ThreeWeight.General.Peer32.Layer
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192

theorem area4_0_19 : Area 4 stage4 0 19 0 176 2945 :=
  (scan_ok 4 stage4 19 0 0 176 2945 (by decide +kernel)).1

theorem area4_19_38 : Area 4 stage4 19 38 176 1000 2945 :=
  (scan_ok 4 stage4 19 19 176 1000 2945 (by decide +kernel)).1

theorem area4_0_38 : Area 4 stage4 0 38 0 1000 5890 :=
  area4_0_19.join area4_19_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_38_57 : Area 4 stage4 38 57 1000 1171 2945 :=
  (scan_ok 4 stage4 19 38 1000 1171 2945 (by decide +kernel)).1

theorem area4_0_57 : Area 4 stage4 0 57 0 1171 8835 :=
  area4_0_38.join area4_38_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_57_76 : Area 4 stage4 57 76 1171 1324 2945 :=
  (scan_ok 4 stage4 19 57 1171 1324 2945 (by decide +kernel)).1

theorem area4_0_76 : Area 4 stage4 0 76 0 1324 11780 :=
  area4_0_57.join area4_57_76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ThreeWeight.General.Peer32.Layer
