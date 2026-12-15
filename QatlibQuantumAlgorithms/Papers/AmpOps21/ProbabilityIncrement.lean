module

public import QatlibQuantumAlgorithms.Papers.AmpOps21.PhaseIteration
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The finite probability increment

Kwon and Bae, arXiv:2105.09559v3, §II.A, equations (5)–(9).
The relative phase difference δ is measured against the input state.
-/

@[expose] public section

namespace QatlibQuantumAlgorithms.Papers.AmpOps21

open Qatlib.Foundations.PureStateMath
open Real

noncomputable section

/-- The diagonal transfer probability from the complement to the target. -/
def diagonalTerm (a b β : ℝ) : ℝ := 2 * (1 - cos β) * a ^ 2 * b ^ 2

/-- The cross coefficient between the incoming target and complementary amplitudes. -/
def interference (a b β δ : ℝ) : ℝ :=
  a * b * (sin β * sin δ - (1 - cos β) * (1 - 2 * a ^ 2) * cos δ)

/-- Equation (8) with the initial polar angle θ₀. -/
def coeffA (θ₀ β : ℝ) : ℝ := sin (β / 2) ^ 2 * sin θ₀ ^ 2

/-- Equation (9) with the relative oracle angle δ. -/
def coeffB (θ₀ β δ : ℝ) : ℝ :=
  sin (β / 2) * sin θ₀ * (cos (β / 2) * sin δ - sin (β / 2) * cos δ * cos θ₀)

private theorem split_mass (u v : ℂ) (s c : ℝ) :
    Complex.normSq (u * s + v * c) =
      Complex.normSq u * s ^ 2 + Complex.normSq v * c ^ 2 +
        2 * (u.re * v.re + u.im * v.im) * (s * c) := by
  simp [Complex.normSq_apply]
  ring

private theorem neg_phase (x : ℝ) : phase (-x) = ⟨cos x, -sin x⟩ := by
  apply Complex.ext
  · exact (Complex.exp_ofReal_mul_I_re (-x)).trans (Real.cos_neg x)
  · exact (Complex.exp_ofReal_mul_I_im (-x)).trans (Real.sin_neg x)

private theorem first_norm (a b β δ : ℝ) (ha : a ^ 2 + b ^ 2 = 1) :
    Complex.normSq ((1 + (phase (-β) - 1) * (a : ℂ) ^ 2) * phase (-δ)) =
      1 - diagonalTerm a b β := by
  have h : Complex.normSq (phase (-δ)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, phase, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [map_mul, h, mul_one]
  simp [Complex.normSq_apply, neg_phase, pow_two, diagonalTerm]
  linear_combination a ^ 4 * Real.sin_sq_add_cos_sq β + 2 * (1 - cos β) * a ^ 2 * ha

private theorem second_norm (a b β : ℝ) :
    Complex.normSq ((phase (-β) - 1) * a * b) = diagonalTerm a b β := by
  simp [Complex.normSq_apply, neg_phase, diagonalTerm]
  linear_combination a ^ 2 * b ^ 2 * Real.sin_sq_add_cos_sq β

private theorem cross_term (a b β δ : ℝ) :
    let u := (1 + (phase (-β) - 1) * (a : ℂ) ^ 2) * phase (-δ)
    let v := (phase (-β) - 1) * a * b
    u.re * v.re + u.im * v.im = interference a b β δ := by
  simp [neg_phase, pow_two, interference]
  linear_combination a ^ 3 * b * cos δ * Real.sin_sq_add_cos_sq β

/-- Equations (5)–(9) for normalized real amplitude pairs, with signed product s c. -/
theorem increment_components (a b s c φ β γ : ℝ)
    (ha : a ^ 2 + b ^ 2 = 1) (hs : s ^ 2 + c ^ 2 = 1) :
    increment a b s c φ β γ =
      diagonalTerm a b β * (1 - 2 * s ^ 2) + 2 * interference a b β (γ - φ) * (s * c) := by
  rw [increment, target_mass, iteration_coordinates, BornProb, ← Complex.normSq_eq_norm_sq]
  simp only [Matrix.cons_val_zero]
  rw [split_mass, first_norm a b β (γ - φ) ha, second_norm, cross_term a b β (γ - φ)]
  linear_combination diagonalTerm a b β * hs

/-- The marked probability of the incoming polar state, equation (2). -/
def targetProbability (θ : ℝ) : ℝ := sin (θ / 2) ^ 2

/-- The iteration with the initial and incoming states in the article's angular coordinates. -/
def polarIncrement (θ₀ θ φ β γ : ℝ) : ℝ :=
  increment (sin (θ₀ / 2)) (cos (θ₀ / 2)) (sin (θ / 2)) (cos (θ / 2)) φ β γ

private theorem sin_double (x : ℝ) : sin x = 2 * sin (x / 2) * cos (x / 2) := by
  simpa only [show 2 * (x / 2) = x by ring] using Real.sin_two_mul (x / 2)

private theorem cos_double (x : ℝ) : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
  simpa only [show 2 * (x / 2) = x by ring] using Real.cos_two_mul_eq_one_sub (x / 2)

/-- The first coefficient is exactly the squared transition amplitude. -/
theorem coeffA_eq (θ₀ β : ℝ) :
    coeffA θ₀ β = diagonalTerm (sin (θ₀ / 2)) (cos (θ₀ / 2)) β := by
  rw [coeffA, diagonalTerm, sin_double θ₀, cos_double β]
  ring

/-- The second coefficient equals the real part of the interference term. -/
theorem coeffB_eq (θ₀ β δ : ℝ) :
    coeffB θ₀ β δ = interference (sin (θ₀ / 2)) (cos (θ₀ / 2)) β δ := by
  rw [coeffB, interference, sin_double θ₀, cos_double θ₀, sin_double β, cos_double β]
  ring

/-- Exact finite probability increment for the usual polar coordinate 0 ≤ θ ≤ π. -/
theorem probability_increment (θ₀ θ φ β γ : ℝ) (hθ : 0 ≤ θ) (hπ : θ ≤ π) :
    polarIncrement θ₀ θ φ β γ =
      coeffA θ₀ β * (1 - 2 * targetProbability θ) +
      2 * coeffB θ₀ β (γ - φ) * √(targetProbability θ - targetProbability θ ^ 2) := by
  have pos : 0 ≤ sin (θ / 2) * cos (θ / 2) := by
    rw [← show sin θ / 2 = sin (θ / 2) * cos (θ / 2) by rw [sin_double θ]; ring]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ hπ) (by norm_num)
  have identify : targetProbability θ - targetProbability θ ^ 2 =
      (sin (θ / 2) * cos (θ / 2)) ^ 2 := by
    unfold targetProbability
    linear_combination -sin (θ / 2) ^ 2 * Real.sin_sq_add_cos_sq (θ / 2)
  rw [polarIncrement, increment_components _ _ _ _ _ _ _ (Real.sin_sq_add_cos_sq _)
    (Real.sin_sq_add_cos_sq _), identify, Real.sqrt_sq pos, coeffA_eq, coeffB_eq]
  rfl

/-- Strict amplification at finite size is exactly the positivity of the complete increment. -/
theorem amplifies_iff (θ₀ θ φ β γ : ℝ) (hθ : 0 ≤ θ) (hπ : θ ≤ π) :
    0 < polarIncrement θ₀ θ φ β γ ↔
      coeffA θ₀ β * (2 * targetProbability θ - 1) <
        2 * coeffB θ₀ β (γ - φ) * √(targetProbability θ - targetProbability θ ^ 2) := by
  rw [probability_increment θ₀ θ φ β γ hθ hπ]
  constructor <;> intro h <;> linarith only [h]

end
end QatlibQuantumAlgorithms.Papers.AmpOps21
