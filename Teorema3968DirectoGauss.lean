import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.Ring.Abs

namespace MILO.T4

/-- Teorema #3968 (`directoGauss`, `FORMAL_N3/Residual8569.lean`, L130--L163):
Exclusión de la fase directa gaussiana con potencias de la misma base (`P = K * N`, `K ≥ 25`)
certificando la no anulabilidad `w ≠ 0` y `|t| < K` para invocar `cierreDirecto` (#3965). -/
theorem directoGauss {P K N t w x u v : ℤ}
    (ep : P = K * N) (hk : 25 ≤ K) (hn : t ^ 2 + w ^ 2 = K ^ 2)
    (hx : x = t * u - w * v) (hcx : IsCoprime P x)
    (hCierre : |t| < K → w ≠ 0 → False) : False := by
  have hw : w ≠ 0 := by
    intro ez
    have et : t ^ 2 = K ^ 2 := by rw [ez] at hn; linarith
    obtain ⟨b, c, f⟩ := hcx
    rw [ep, hx, ez] at f
    have d : K ∣ 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp et with e | e
      · exact ⟨b * N + c * u, by rw [e] at f; linarith⟩
      · exact ⟨b * N - c * u, by rw [e] at f; linarith⟩
    have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) d
    omega
  have ht : |t| < K := by
    have hsq : t ^ 2 < K ^ 2 := by nlinarith [sq_pos_of_ne_zero hw]
    nlinarith [sq_abs t, abs_nonneg t]
  exact hCierre ht hw

end MILO.T4
