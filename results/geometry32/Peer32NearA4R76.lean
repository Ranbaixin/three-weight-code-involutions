module
public import Peer32NearData

/-! Reachable orbits after 4 steps, rows 76 to 151. -/
@[expose] public section
namespace ThreeWeight.General.Peer32.Layer
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192

theorem area4_76_95 : Area 4 stage4 76 95 1324 1419 2945 :=
  (scan_ok 4 stage4 19 76 1324 1419 2945 (by decide +kernel)).1

theorem area4_95_114 : Area 4 stage4 95 114 1419 1548 2945 :=
  (scan_ok 4 stage4 19 95 1419 1548 2945 (by decide +kernel)).1

theorem area4_76_114 : Area 4 stage4 76 114 1324 1548 5890 :=
  area4_76_95.join area4_95_114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_114_133 : Area 4 stage4 114 133 1548 1696 2945 :=
  (scan_ok 4 stage4 19 114 1548 1696 2945 (by decide +kernel)).1

theorem area4_76_133 : Area 4 stage4 76 133 1324 1696 8835 :=
  area4_76_114.join area4_114_133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_133_152 : Area 4 stage4 133 152 1696 1812 2945 :=
  (scan_ok 4 stage4 19 133 1696 1812 2945 (by decide +kernel)).1

theorem area4_76_152 : Area 4 stage4 76 152 1324 1812 11780 :=
  area4_76_133.join area4_133_152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ThreeWeight.General.Peer32.Layer
