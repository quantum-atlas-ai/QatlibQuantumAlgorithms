module

public import QatlibQuantumAlgorithms.Papers.QuasiCheb24.Transport

/-!
# Fixed-point success for the phases in Theorem 1

Li, Feng and Li, arXiv:2403.02057v3, §§2 and 3.3.
Here w bounds an amplitude, so the marked mass p must satisfy w² ≤ p.
Lengths l count phase pairs and L = 2l+1 is the degree.
-/

@[expose] public section

namespace QatlibQuantumAlgorithms.Papers.QuasiCheb24

open Qatlib.Papers.FixedPtSearch14.FixedPoint
open Qatlib.Foundations.PureStateMath

noncomputable section

/-- Odd oracle angle with arccot t = π/2 − arctan t. The first index used is k = 1. -/
def oracle (l : ℕ) (w : ℝ) (k : ℕ) : ℝ :=
  2 * (Real.pi/2 - Real.arctan (w * Real.tan (((2*k-1 : ℕ) : ℝ) * Real.pi / (2*l+1))))

/-- Even source angle, including the negative sign in Theorem 1. -/
def source (l : ℕ) (w : ℝ) (k : ℕ) : ℝ :=
  -2 * (Real.pi/2 - Real.arctan (w * Real.tan (((2*k : ℕ) : ℝ) * Real.pi / (2*l+1))))

/-- Equation (21) in one-based order for both kinds of phase update. -/
theorem search_paired (l : ℕ) (w : ℝ) :
    paired (phases l w) (oracle l w) (source l w) l := by
  intro k _
  unfold phases oracle source
  rw [show 2*(k+1)-1 = 2*k+1 by omega, show 2*(k+1) = 2*k+2 by omega]
  constructor <;> ring

/-- The real Chebyshev quotient in equation (23) at marked mass p. -/
def quotient (l : ℕ) (w p : ℝ) : ℝ :=
  cheb (2*l+1) (Real.sqrt (1-p) / Real.sqrt (1-w^2)) /
    cheb (2*l+1) (1 / Real.sqrt (1-w^2))

/-- The magnitude of the failure amplitude at the specified phase schedule. -/
theorem failure_formula (l : ℕ) {w p : ℝ} (hw : 0 < w) (hw' : w < 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ‖run p (oracle l w) (source l w) l 0‖ = |quotient l w p| := by
  have hg : 0 < 1 - w^2 := by nlinarith
  have ht := quasi_chebyshev l (Real.sqrt (1-w^2)) (Real.sqrt (1-p))
    (Real.sqrt_pos.mpr hg) (Real.sqrt_le_one.mpr (by nlinarith))
  rw [Real.sq_sqrt hg.le, sub_sub_cancel, Real.sqrt_sq hw.le] at ht
  rw [failure_eq_sequence hp hp' (search_paired l w), ht, Complex.norm_real, Real.norm_eq_abs]
  rfl

/-- Equation (23) in squared form, for every initial mass including zero and one. -/
theorem success_mass (l : ℕ) {w p : ℝ} (hw : 0 < w) (hw' : w < 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ‖run p (oracle l w) (source l w) l 1‖^2 = 1 - quotient l w p ^ 2 := by
  have h := run_normalized hp hp' (oracle l w) (source l w) l
  rw [Normalized, Fin.sum_univ_two, failure_formula l hw hw' hp hp', sq_abs] at h
  exact eq_sub_of_add_eq' h

/-- Equation (23) in the paper's amplitude convention λ = √p. -/
theorem success_formula (l : ℕ) {w lam : ℝ} (hw : 0 < w) (hw' : w < 1)
    (hl : 0 ≤ lam) (hu : lam ≤ 1) :
    ‖run (lam^2) (oracle l w) (source l w) l 1‖ =
      Real.sqrt (1 - quotient l w (lam^2) ^ 2) := by
  rw [← success_mass l hw hw' (sq_nonneg lam) (by nlinarith), Real.sqrt_sq (norm_nonneg _)]

/-- The length condition in Theorem 1 controls the entire denominator in equation (23). -/
theorem denominator_bound {l : ℕ} {w δ : ℝ} (hw : 0 < w) (hw' : w < 1)
    (hd : 0 < δ) (hd' : δ < 1) (hl : Real.log (2/δ) / (2*w) ≤ (l : ℝ)) :
    1 / δ ≤ cheb (2*l+1) (1 / Real.sqrt (1-w^2)) := by
  have h := sqrt_le_arcosh_one_div_sqrt (show 0 < w^2 by positivity) (by nlinarith)
  rw [Real.sqrt_sq hw.le] at h
  have hδ : 1 ≤ 1 / δ := one_le_one_div_of_le hd hd'.le
  have hg : 1 ≤ 1 / Real.sqrt (1-w^2) :=
    one_le_one_div_of_le (Real.sqrt_pos.mpr (by nlinarith)) (Real.sqrt_le_one.mpr (by nlinarith))
  have hL : Real.arcosh (1/δ) ≤ ((2*l+1 : ℕ) : ℝ) * Real.arcosh (1 / Real.sqrt (1-w^2)) := by
    refine le_trans (arcosh_inv_delta_le_log hd hd') ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
    push_cast
    nlinarith [(div_le_iff₀ (by positivity : 0 < 2*w)).mp hl]
  calc
    1/δ = Real.cosh (Real.arcosh (1/δ)) := (Real.cosh_arcosh hδ).symm
    _ ≤ Real.cosh (((2*l+1 : ℕ) : ℝ) * Real.arcosh (1 / Real.sqrt (1-w^2))) := by
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_nonneg (Real.arcosh_nonneg hδ)]
      exact hL.trans (le_abs_self _)
    _ = _ := by rw [← cheb_one_div_cosh, Real.cosh_arcosh hg]

/-- At any mass above w², the absolute Chebyshev quotient is bounded by δ. -/
theorem quotient_bound {l : ℕ} {w p δ : ℝ} (hw : 0 < w) (hw' : w < 1)
    (hd : 0 < δ) (hd' : δ < 1) (hl : Real.log (2/δ) / (2*w) ≤ (l : ℝ))
    (hp : w^2 ≤ p) : |quotient l w p| ≤ δ := by
  have hg : 0 < Real.sqrt (1-w^2) := Real.sqrt_pos.mpr (by nlinarith)
  have hy : Real.sqrt (1-p) / Real.sqrt (1-w^2) ∈ Set.Icc (-1) 1 :=
    ⟨by exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (by positivity),
     (div_le_one hg).mpr (Real.sqrt_le_sqrt (by linarith))⟩
  have hb := denominator_bound hw hw' hd hd' hl
  have hpos := lt_of_lt_of_le (one_div_pos.mpr hd) hb
  rw [quotient, abs_div, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  exact (cheb_le_one hy).trans (by rw [mul_comm]; exact (div_le_iff₀ hd).mp hb)

/-- Theorem 1 on the target plane, with the exact stated lower bound on the iteration count. -/
theorem fixed_point_success {l : ℕ} {w p δ : ℝ} (hw : 0 < w) (hw' : w < 1)
    (hd : 0 < δ) (hd' : δ < 1) (hl : Real.log (2/δ) / (2*w) ≤ (l : ℝ))
    (hp : w^2 ≤ p) (hu : p ≤ 1) :
    Real.sqrt (1-δ^2) ≤ ‖run p (oracle l w) (source l w) l 1‖ := by
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
  rw [success_mass l hw hw' ((sq_nonneg w).trans hp) hu]
  exact sub_le_sub_left (sq_le_sq.mpr ((quotient_bound hw hw' hd hd' hl hp).trans (le_abs_self δ))) 1

end

end QatlibQuantumAlgorithms.Papers.QuasiCheb24
