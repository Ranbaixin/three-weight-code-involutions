module
public import Certificate

/- Standalone comparison only. The proof side cannot import this module. -/
@[expose] public section
namespace ThreeWeight.Unrestricted.Four
open Bias Finset

def topFour (n : Fin 8) : Prop := n=0 ∨ n=1 ∨ n=4 ∨ n=5

end ThreeWeight.Unrestricted.Four
