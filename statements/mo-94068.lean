import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Zeros of the integral of the Riemann zeta function from `s` to `1 - s`

Source: https://mathoverflow.net/questions/94068
Credit: @cfopuser

Agno asks whether all zeros in the open critical strip lie on its central line.
The straight segment between the endpoints stays in the strip, where the zeta
function is holomorphic. It gives the same integral as any piecewise smooth
path between the endpoints that stays in the strip.
-/

namespace OMA.S_mo_94068

/-- The segment has parametrization `s + t * (1 - s - s)` for real `t ∈ [0,1]`.
Its constant complex derivative supplies the factor outside the integral. -/
noncomputable def zetaSegment (s : ℂ) : ℂ :=
  (1 - s - s) * ∫ t in (0 : ℝ)..1, riemannZeta (s + (t : ℂ) * (1 - s - s))

theorem main : ∀ s : ℂ, 0 < s.re → s.re < 1 → zetaSegment s = 0 → s.re = 1 / 2 := by
  sorry

end OMA.S_mo_94068
