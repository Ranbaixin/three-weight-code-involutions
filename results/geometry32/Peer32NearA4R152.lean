module
public import Peer32NearData

/-! Reachable orbits after 4 steps, rows 152 to 227. -/
@[expose] public section
namespace ThreeWeight.General.Peer32.Layer
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192

theorem area4_152_171 : Area 4 stage4 152 171 1812 1951 2945 :=
  (scan_ok 4 stage4 19 152 1812 1951 2945 (by decide +kernel)).1

theorem area4_171_190 : Area 4 stage4 171 190 1951 3127 2945 :=
  (scan_ok 4 stage4 19 171 1951 3127 2945 (by decide +kernel)).1

theorem area4_152_190 : Area 4 stage4 152 190 1812 3127 5890 :=
  area4_152_171.join area4_171_190 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_190_209 : Area 4 stage4 190 209 3127 3253 2821 :=
  (scan_ok 4 stage4 19 190 3127 3253 2821 (by decide +kernel)).1

theorem area4_152_209 : Area 4 stage4 152 209 1812 3253 8711 :=
  area4_152_190.join area4_190_209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area4_209_228 : Area 4 stage4 209 228 3253 3680 2945 :=
  (scan_ok 4 stage4 19 209 3253 3680 2945 (by decide +kernel)).1

theorem area4_152_228 : Area 4 stage4 152 228 1812 3680 11656 :=
  area4_152_209.join area4_209_228 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ThreeWeight.General.Peer32.Layer
