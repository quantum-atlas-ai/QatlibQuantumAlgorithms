module

public import QatlibQuantumAlgorithms.Papers.AmpOps21.SourceChecks
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Checking the phase index at a reachable input

Kwon and Bae, arXiv:2105.09559v3, §II.A, equations (4)–(9).
Two Grover steps on eight basis elements cross the target ray. Coordinates
are chosen with positive complementary component, as in the polar chart.
-/

@[expose] public section

namespace QatlibQuantumAlgorithms.Papers.AmpOps21

open Qatlib.Foundations.PureStateMath
open Real

noncomputable section

private theorem real_pair (a b s c : ℝ) :
    ApplyGate (iteration a b π π) (state s c 0) =
      ![(((2 * a ^ 2 - 1) * s - 2 * a * b * c : ℝ) : ℂ),
        ((2 * a * b * s + (1 - 2 * b ^ 2) * c : ℝ) : ℂ)] := by
  have hm : phase (-π) = -1 := by
    rw [phase, Complex.ofReal_neg, neg_mul, Complex.exp_neg_pi_mul_I]
  rw [iteration_coordinates, sub_zero, hm]
  funext i
  fin_cases i <;> simp <;> ring

/-- A common sign changes neither Born mass in the probability difference. -/
theorem gain_neg_invariant (a b β γ : ℝ) (ψ : QState (Fin 2)) :
    BornProb (ApplyGate (iteration a b β γ) (-ψ)) 0 - BornProb (-ψ) 0 =
    BornProb (ApplyGate (iteration a b β γ) ψ) 0 - BornProb ψ 0 := by
  simp [ApplyGate, BornProb, Matrix.mulVec_neg]

/-- Equation (7) at the second Grover step, keeping the phase slot explicit.
In the positive chart the square root equals the product of the two amplitudes. -/
def secondPrediction (a b φ : ℝ) : ℝ :=
  diagonalTerm a b π * (1 - 2 * (5 * a / 2) ^ 2) +
    2 * interference a b π (π - φ) * (5 * a / 2 * (b / 2))

/-- Starting from the uniform three-qubit state, the incoming and outgoing
relative phases for the second step are respectively 0 and π. The first
minus sign is global and has no effect on Born probabilities. -/
theorem reachable_coordinates :
    let a := uniformAmplitude 3
    let b := rest a
    0 < a ∧ 0 < b ∧
      ApplyGate (iteration a b π π) (state a b 0) = -state (5 * a / 2) (b / 2) 0 ∧
      ApplyGate (iteration a b π π) (state (5 * a / 2) (b / 2) 0) =
        state (11 * a / 4) (b / 4) π := by
  let a := uniformAmplitude 3
  let b := rest a
  have ha : a ^ 2 = 1 / 8 := by
    rw [show a = uniformAmplitude 3 by rfl, uniformAmplitude, Real.sq_sqrt (by positivity)]
    norm_num
  have hb : b ^ 2 = 7 / 8 := by
    change rest a ^ 2 = 7 / 8
    rw [rest, ha, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨uniform_pos _, Real.sqrt_pos.mpr (by change 0 < 1 - a ^ 2; rw [ha]; norm_num), ?_, ?_⟩
  · have h₁ : (2 * a ^ 2 - 1) * a - 2 * a * b * b = -(5 * a / 2) := by
      linear_combination 2 * a * ha - 2 * a * hb
    have h₂ : 2 * a * b * a + (1 - 2 * b ^ 2) * b = -(b / 2) := by
      linear_combination 2 * b * ha - 2 * b * hb
    rw [real_pair, h₁, h₂]
    funext i
    fin_cases i <;> simp [state, phase] <;> rfl
  · have h₁ : (2 * a ^ 2 - 1) * (5 * a / 2) - 2 * a * b * (b / 2) = -(11 * a / 4) := by
      linear_combination 5 * a * ha - a * hb
    have h₂ : 2 * a * b * (5 * a / 2) + (1 - 2 * b ^ 2) * (b / 2) = b / 4 := by
      linear_combination 5 * b * ha - b * hb
    have hp : phase π = -1 := Complex.exp_pi_mul_I
    rw [real_pair, h₁, h₂]
    funext i
    fin_cases i <;> simp [state, hp] <;> rfl

/-- The increment from equation (4) agrees with the incoming phase in equation (9).
Substituting the outgoing phase instead gives a negative value for this step. -/
theorem second_phase_comparison :
    let a := uniformAmplitude 3
    let b := rest a
    increment a b (5 * a / 2) (b / 2) 0 π π = 21 / 128 ∧
      secondPrediction a b 0 = 21 / 128 ∧ secondPrediction a b π = -(21 / 32) := by
  let a := uniformAmplitude 3
  let b := rest a
  have ha : a ^ 2 = 1 / 8 := by
    rw [show a = uniformAmplitude 3 by rfl, uniformAmplitude, Real.sq_sqrt (by positivity)]
    norm_num
  have hb : b ^ 2 = 7 / 8 := by
    change rest a ^ 2 = 7 / 8
    rw [rest, ha, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [increment, reachable_coordinates.2.2.2, target_mass, target_mass]
    linear_combination 21 / 16 * ha
  · have h : secondPrediction a b 0 = a ^ 2 * b ^ 2 * (9 - 60 * a ^ 2) := by
      rw [secondPrediction, diagonalTerm, interference, sub_zero, sin_pi, cos_pi]
      ring
    rw [h, ha, hb]
    norm_num
  · have h : secondPrediction a b π = -(a ^ 2 * b ^ 2 * (1 + 40 * a ^ 2)) := by
      rw [secondPrediction, diagonalTerm, interference, sub_self, sin_pi, cos_pi,
        sin_zero, cos_zero]
      ring
    rw [h, ha, hb]
    norm_num

end
end QatlibQuantumAlgorithms.Papers.AmpOps21
