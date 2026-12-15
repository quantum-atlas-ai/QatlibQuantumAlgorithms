module

import QatlibQuantumAlgorithms.Papers.AmpOps21.ReachablePhase

open QatlibQuantumAlgorithms.Papers.AmpOps21
open Qatlib.Foundations.PureStateMath

-- Test both phases on two different normalized angle pairs.
example (β γ φ : ℝ) :
    Normalized (ApplyGate (iteration (Real.sin 1) (Real.cos 1) β γ)
      (state (Real.sin 2) (Real.cos 2) φ)) :=
  iteration_normalized _ _ _ _ _ _ _ (Real.sin_sq_add_cos_sq 1) (Real.sin_sq_add_cos_sq 2)

-- A target component equal to zero grows precisely by the first coefficient.
example (θ₀ φ β γ : ℝ) : polarIncrement θ₀ 0 φ β γ = coeffA θ₀ β := by
  rw [probability_increment _ _ _ _ _ le_rfl Real.pi_pos.le]
  simp [targetProbability]

-- A constant phase difference of π gives an eventual amplifier at β = π.
example (s c : ℝ) (hs : s ^ 2 + c ^ 2 = 1) (h : 0 < s * c) :
    eventualQAAO s c 0 Real.pi Real.pi := by
  rw [eventualQAAO_iff s c 0 _ _ hs h, window, sub_zero,
    show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

-- The balanced input is strictly inside the polar interval.
example (φ : ℝ) :
    windowProbability (Real.sin (Real.pi / 4)) (Real.cos (Real.pi / 4)) φ = 1 / 2 := by
  apply limiting_probability_half _ _ _ (Real.sin_sq_add_cos_sq _)
  rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  positivity

-- On four basis states one π-phase step increases the marked probability by 3/4.
example : increment (uniformAmplitude 2) (rest (uniformAmplitude 2))
    (uniformAmplitude 2) (rest (uniformAmplitude 2)) 0 Real.pi Real.pi = 3 / 4 := by
  rw [first_grover_increment]
  norm_num

example (φ : ℝ) : windowProbability 1 0 φ = 0 := saturated_probability_zero φ

example :
    secondPrediction (uniformAmplitude 3) (rest (uniformAmplitude 3)) Real.pi < 0 := by
  rw [second_phase_comparison.2.2]
  norm_num

-- A genuine uniform input at N = 4 has positive finite B on the limiting boundary.
example : 0 < interference (1 / 2) (rest (1 / 2)) (Real.pi / 2) (Real.pi / 4) :=
  (boundary_correction (1 / 2) (by norm_num) (by norm_num)).2

-- Check normalization on the prepared state through the gate's unitary certificate.
example (a b β γ : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    Normalized (ApplyGate (iteration a b β γ) (state a b 0)) :=
  normalized_applyGate (iteration_unitary a b β γ h) (state_normalized a b 0 h)

-- Audit the public declarations consumed by the paper's downstream checks.
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.uniform_eq_inv_sqrt
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.uniform_pos
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.uniform_pair
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.uniform_limit
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.scaledB_identity
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.interference_scaled
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.scaledB_limit
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.increment_scaled
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.scaledGain_limit
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.eventualQAAO_iff
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.saturated_not_amplified
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.target_mass
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.state_normalized
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.iteration_unitary
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.iteration_normalized
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.oracle_action
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.iteration_coordinates
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.increment_components
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.coeffA_eq
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.coeffB_eq
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.probability_increment
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.amplifies_iff
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.gain_neg_invariant
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.reachable_coordinates
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.second_phase_comparison
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.selective_exponential
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.iteration_exponential
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.first_grover_increment
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.boundary_correction
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.saturated_probability_zero
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.successful_slice
#print axioms QatlibQuantumAlgorithms.Papers.AmpOps21.limiting_probability_half
