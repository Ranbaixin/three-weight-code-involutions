module
public import Peer32MetricBlock0
public import Peer32MetricBlock85
public import Peer32MetricBlock170
public import Peer32MetricBlock255
public import Peer32MetricBlock340

/-! The 64,511 non-exceptional positions are covered. -/
@[expose] public section
namespace ThreeWeight.General.Peer32.Metric
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem part0_170 : Segment 0 1600 25978 :=
  glue part0_85 part85_170 (by decide +kernel) (by decide +kernel)

theorem part0_255 : Segment 0 2044 39029 :=
  glue part0_170 part170_255 (by decide +kernel) (by decide +kernel)

theorem part0_340 : Segment 0 3924 52080 :=
  glue part0_255 part255_340 (by decide +kernel) (by decide +kernel)

theorem part0_425 : Segment 0 32000 64511 :=
  glue part0_340 part340_425 (by decide +kernel) (by decide +kernel)

end ThreeWeight.General.Peer32.Metric
