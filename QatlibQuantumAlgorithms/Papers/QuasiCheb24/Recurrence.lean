module

public import QatlibQuantumAlgorithms.Papers.FixedPtSearch14.FixedPoint.OptimalFixedPoint

/-!
# The quasi-Chebyshev recurrence

Li, Feng and Li, arXiv:2403.02057v3, §3.1, Lemma 1.
Equation (4) uses the angle at the previous index. The Qatlib weight is
indexed by the new index. Equation (5) takes μ = √(1 - γ²).
-/

@[expose] public section

namespace QatlibQuantumAlgorithms.Papers.QuasiCheb24

open Qatlib.Papers.FixedPtSearch14.FixedPoint

noncomputable section

/-- The multiplier in equation (4), with the minus sign in the exponent. -/
def factor (φ : ℕ → ℝ) (n : ℕ) : ℂ :=
  Complex.exp (-(Complex.I * (φ n : ℂ)))

/-- Equations (3) and (4) for arbitrary phases, in the indexing of Lemma 2. -/
def sequence (φ : ℕ → ℝ) (x : ℝ) : ℕ → ℂ
  | 0 => 1
  | 1 => (x : ℂ)
  | n + 2 => (x : ℂ) * (1 + factor φ (n+1)) * sequence φ x (n+1) -
      factor φ (n+1) * sequence φ x n

/-- Equation (5) for L = 2l + 1. The parameter μ is the width in the tangent argument. -/
def phases (l : ℕ) (μ : ℝ) (n : ℕ) : ℝ :=
  2 * Real.arctan (μ * Real.tan ((n : ℝ) * Real.pi / (2*l + 1)))

/-- The arctangent phase at n gives exactly Qatlib's weight at n+1. -/
theorem phase_weight (l n : ℕ) (μ : ℝ) :
    factor (phases l μ) n = ylcRecW (2*l+1) μ (n+1) := by
  let θ := (n : ℝ) * Real.pi / (2*l + 1)
  have he : factor (phases l μ) n =
      Complex.exp (-(2 * Complex.I * (Real.arctan (Real.tan θ * μ) : ℂ))) := by
    unfold factor phases θ
    rw [mul_comm μ]
    push_cast
    congr 1
    ring
  rw [he, PhaseCoefficients.exp_neg_two_I_arctan,
    PhaseCoefficients.tan_ratio_eq_cos_ratio θ μ
      (PhaseCoefficients.cos_nat_pi_div_odd_ne_zero l n)]
  simp only [ylcRecW, θ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]

/-- The two recurrences agree at every index and for every real argument. -/
theorem sequence_eq (l : ℕ) (μ x : ℝ) (n : ℕ) :
    sequence (phases l μ) x n = ylcRecA (2*l+1) μ x n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih₀ ih₁ =>
    rw [sequence, phase_weight, ih₀, ih₁]
    rfl

/-- At γ = 1 all angles vanish. The recurrence is then the usual Chebyshev recurrence. -/
theorem sequence_zero_width (l : ℕ) (x : ℝ) (n : ℕ) :
    sequence (phases l 0) x n = (cheb n x : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sequence, cheb_eq]
  | one => rw [sequence, cheb_one]
  | more n ih₀ ih₁ =>
    have hT : cheb (n+2) x = 2*x*cheb (n+1) x - cheb n x := by
      simp only [cheb_eq, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
        Polynomial.Chebyshev.T_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [sequence, ih₀, ih₁, hT]
    have hf : factor (phases l 0) (n+1) = 1 := by simp [factor, phases]
    rw [hf]
    push_cast
    ring

/-- Lemma 1, equation (6), including the length-one and γ = 1 endpoints. -/
theorem quasi_chebyshev (l : ℕ) (γ x : ℝ) (hp : 0 < γ) (hu : γ ≤ 1) :
    sequence (phases l (Real.sqrt (1 - γ^2))) x (2*l+1) =
      ((cheb (2*l+1) (x/γ) / cheb (2*l+1) (1/γ) : ℝ) : ℂ) := by
  rcases hu.eq_or_lt with h | h
  · subst γ
    simp [sequence_zero_width, cheb_eq, Polynomial.Chebyshev.T_eval_one]
  · have hpos : 0 < 1 - γ^2 := by nlinarith
    rw [sequence_eq]
    exact ylcRecA_chebyshev_of_width l _ γ x (Real.sqrt_pos.mpr hpos) hp.ne'
      (by rw [Real.sq_sqrt hpos.le, sub_add_cancel])

end

end QatlibQuantumAlgorithms.Papers.QuasiCheb24
