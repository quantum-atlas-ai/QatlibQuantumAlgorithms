module

public import QatlibQuantumAlgorithms.Papers.AmpOps21.WindowMeasure
public import QatlibQuantumAlgorithms.Papers.QInspired25.MainResults.CommutingHadamards
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Source checks for the phase iteration

The idempotent exponential from a different Qatlib paper connects equation (4)
to the selective gates. The first Grover increment and boundary cases below
separate finite-register claims from the limiting event in Proposition 1.
-/

@[expose] public section

namespace QatlibQuantumAlgorithms.Papers.AmpOps21

open Real Filter
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AmplitudeCore.FixedPointAA

open scoped Matrix.Norms.Operator

noncomputable section

/-- A normalized ray realizes the negative-angle exponential of its projector. -/
theorem selective_exponential (ψ : QState (Fin 2)) (hψ : Normalized ψ) (x : ℝ) :
    selectivePhase (outerProduct ψ) (phase (-x)) =
      NormedSpace.exp ((((-x : ℝ) : ℂ) * Complex.I) • outerProduct ψ) :=
  (Qatlib.Papers.QInspired25.exp_smul_idempotent _ (isOrthogonalProjector_outerProduct hψ).1).symm

/-- Equation (4), including the signs and the right-to-left order of action. -/
theorem iteration_exponential (a b β γ : ℝ) (ha : a ^ 2 + b ^ 2 = 1) :
    iteration a b β γ =
      NormedSpace.exp ((((-β : ℝ) : ℂ) * Complex.I) • outerProduct (state a b 0)) *
      NormedSpace.exp ((((-γ : ℝ) : ℂ) * Complex.I) • outerProduct (Ket (0 : Fin 2))) := by
  rw [iteration, selective_exponential _ (state_normalized _ _ _ ha),
    selective_exponential _ (normalized_ket _)]

/-- First Grover increment in §II.B, using a uniform search space of size 2^n. -/
theorem first_grover_increment (n : ℕ) :
    increment (uniformAmplitude n) (rest (uniformAmplitude n))
      (uniformAmplitude n) (rest (uniformAmplitude n)) 0 π π =
        8 * ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n - 2) / ((2 : ℝ) ^ n) ^ 3 := by
  have step (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
      increment a b a b 0 π π = 8 * a ^ 2 * (1 - a ^ 2) * (1 - 2 * a ^ 2) := by
    rw [increment_components _ _ _ _ _ _ _ h h, diagonalTerm, interference, sub_zero,
      Real.cos_pi, Real.sin_pi]
    linear_combination 8 * a ^ 2 * (1 - 2 * a ^ 2) * h
  rw [step _ _ (uniform_pair n), uniformAmplitude, Real.sq_sqrt (by positivity)]
  field_simp

/-- A whole family of finite-register boundary cases. At β = π/2 and δ = π/4,
the limiting sine test is zero while the true cross coefficient is strictly positive. -/
theorem boundary_correction (a : ℝ) (ha : 0 < a) (hlt : a < 1) :
    window (π / 2) (π / 4) = 0 ∧
      0 < interference a (rest a) (π / 2) (π / 4) := by
  have h : window (π / 2) (π / 4) = 0 := by
    rw [window, show π / 4 - π / 2 / 2 = 0 by ring, Real.sin_zero, mul_zero]
  refine ⟨h, ?_⟩
  have hb : 0 < rest a := Real.sqrt_pos.mpr (by nlinarith only [ha, hlt])
  rw [interference_scaled, scaledB_identity, h, zero_add, show π / 2 / 2 = π / 4 by ring,
    Real.sin_pi_div_four, Real.cos_pi_div_four]
  positivity

/-- No positive increment is possible at a saturated target. The unrestricted
interpretation of the probability statement would therefore be false. -/
theorem saturated_probability_zero (φ : ℝ) : windowProbability 1 0 φ = 0 := by
  have empty (β γ : ℝ) : ¬eventualQAAO 1 0 φ β γ := by
    intro h
    obtain ⟨n, hn⟩ := h.1.exists
    exact (saturated_not_amplified n φ β γ).not_gt hn
  simp [windowProbability, indicator, empty]

end
end QatlibQuantumAlgorithms.Papers.AmpOps21
