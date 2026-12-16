module

public import QatlibQuantumAlgorithms.Papers.QuasiCheb24.Recurrence

/-!
# Polynomial form of the quasi-Chebyshev identity

Li, Feng and Li, arXiv:2403.02057v3, Lemmas 1 and 3. Equality on the
embedded real line determines the two polynomials over ℂ.
-/

@[expose] public section

namespace QatlibQuantumAlgorithms.Papers.QuasiCheb24

open Qatlib.Papers.FixedPtSearch14.FixedPoint
open Polynomial Polynomial.Chebyshev

noncomputable section

/-- The recurrence of equations (30)–(31) in the polynomial ring over ℂ. -/
def recPoly (φ : ℕ → ℝ) : ℕ → ℂ[X]
  | 0 => 1
  | 1 => X
  | n+2 => X * (1 + C (factor φ (n+1))) * recPoly φ (n+1) -
      C (factor φ (n+1)) * recPoly φ n

/-- Evaluating the recursive polynomial at a real point produces the sequence of Lemma 1. -/
theorem recPoly_eval (φ : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    (recPoly φ n).eval (x : ℂ) = sequence φ x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [recPoly, sequence]
  | one => simp [recPoly, sequence]
  | more n h₀ h₁ =>
    rw [recPoly, sequence]
    simp only [eval_sub, eval_mul, eval_X, eval_add, eval_one, eval_C, h₀, h₁]

/-- Lemma 3 as an equality of complex polynomials, including γ = 1. -/
theorem polynomial_identity (l : ℕ) {γ : ℝ} (hp : 0 < γ) (hu : γ ≤ 1) :
    recPoly (phases l (Real.sqrt (1-γ^2))) (2*l+1) =
      (T ℂ ((2*l+1 : ℕ) : ℤ)).comp (X * C (γ : ℂ)⁻¹) *
        C (cheb (2*l+1) (1/γ) : ℂ)⁻¹ := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
  rintro _ ⟨x, rfl⟩
  change Polynomial.eval (x : ℂ) _ = Polynomial.eval (x : ℂ) _
  rw [recPoly_eval, quasi_chebyshev l γ x hp hu, Complex.ofReal_div, cheb_complex,
    Complex.ofReal_div, eval_mul, eval_comp, eval_mul, eval_X, eval_C, eval_C,
    div_eq_mul_inv, div_eq_mul_inv]

/-- The denominator and scale do not vanish, so the terminal degree is exactly 2l+1. -/
theorem polynomial_degree (l : ℕ) {γ : ℝ} (hp : 0 < γ) (hu : γ ≤ 1) :
    (recPoly (phases l (Real.sqrt (1-γ^2))) (2*l+1)).natDegree = 2*l+1 := by
  have h₁ : (γ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h₂ : 0 < cheb (2*l+1) (1/γ) :=
    lt_of_lt_of_le zero_lt_one (cheb_one_le_of_one_le (one_le_one_div_of_le hp hu))
  have h₃ : (cheb (2*l+1) (1/γ) : ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
  rw [polynomial_identity l hp hu, natDegree_mul_C (inv_ne_zero h₃), natDegree_comp,
    natDegree_T, natDegree_mul_C (inv_ne_zero h₁), natDegree_X, mul_one]
  rfl

/-- The polynomial is odd on the full complex plane. -/
theorem polynomial_odd (l : ℕ) {γ : ℝ} (hp : 0 < γ) (hu : γ ≤ 1) (z : ℂ) :
    (recPoly (phases l (Real.sqrt (1-γ^2))) (2*l+1)).eval (-z) =
      -(recPoly (phases l (Real.sqrt (1-γ^2))) (2*l+1)).eval z := by
  have ho : Odd ((2*l+1 : ℕ) : ℤ) := by
    use (l : ℤ)
    push_cast
    ring
  rw [polynomial_identity l hp hu]
  simp only [eval_mul, eval_comp, eval_X, eval_C, neg_mul, T_eval_neg, Int.negOnePow_odd _ ho]
  simp

end

end QatlibQuantumAlgorithms.Papers.QuasiCheb24
