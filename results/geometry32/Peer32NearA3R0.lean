module
public import Peer32NearData

/-! Reachable orbits after 3 steps, rows 0 to 53. -/
@[expose] public section
namespace ThreeWeight.General.Peer32.Layer
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192

theorem area3_0_19 : Area 3 stage3 0 19 0 1639 2821 :=
  (scan_ok 3 stage3 19 0 0 1639 2821 (by decide +kernel)).1

theorem area3_19_38 : Area 3 stage3 19 38 1639 3343 2945 :=
  (scan_ok 3 stage3 19 19 1639 3343 2945 (by decide +kernel)).1

theorem area3_0_38 : Area 3 stage3 0 38 0 3343 5766 :=
  area3_0_19.join area3_19_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area3_38_54 : Area 3 stage3 38 54 3343 6132 2480 :=
  (scan_ok 3 stage3 16 38 3343 6132 2480 (by decide +kernel)).1

theorem area3_0_54 : Area 3 stage3 0 54 0 6132 8246 :=
  area3_0_38.join area3_38_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ThreeWeight.General.Peer32.Layer
