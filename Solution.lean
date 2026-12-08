module
public import Defs
public import Chain
public import Split
public import Chunks
public import Arith
public import Assemble
@[expose] public section

namespace GJJ2401

/-- Problem 4.1 of Girão–Janzer–Janzer has a positive answer. -/
def answer : Bool := true

/-- Main target: `R_<(P_n^t, P_n^t) ≤ C(t, ε) n^{2+ε}` for every fixed `t ≥ 1` and `ε > 0`. -/
theorem main_target :
    if answer then PathPowerQuadraticProblem else ¬ PathPowerQuadraticProblem := by
  simp only [answer, ↓reduceIte]
  exact pathPowerQuadratic

end GJJ2401
