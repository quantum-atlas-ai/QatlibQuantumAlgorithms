module

public import Qatlib.Concepts.Search.Amplitude.AmplitudeCore.FixedPointAA.CubicFixedPoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Two-dimensional phase iteration

Kwon and Bae, arXiv:2105.09559v3, §II, equations (1)–(9).
Coordinate 0 is the target and coordinate 1 is its normalized complement.
The phase of the incoming target coordinate is used before the oracle.
-/

@[expose] public section

namespace QatlibQuantumAlgorithms.Papers.AmpOps21

open Qatlib.Concepts.AmplitudeCore.FixedPointAA
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Matrix

noncomputable section

/-- A scalar phase with a real angle measured in radians. -/
def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

/-- The two coordinates of equation (1), allowing independent real amplitudes. -/
def state (s c φ : ℝ) : QState (Fin 2) := ![phase φ * s, (c : ℂ)]

/-- Equation (4) in projector form, acting first on the target and then on the initial state. -/
def iteration (a b β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  selectivePhase (outerProduct (state a b 0)) (phase (-β)) *
    selectivePhase (outerProduct (Ket 0)) (phase (-γ))

/-- The marked probability change in equations (5)–(6). -/
def increment (a b s c φ β γ : ℝ) : ℝ :=
  BornProb (ApplyGate (iteration a b β γ) (state s c φ)) 0 - BornProb (state s c φ) 0

/-- The target Born mass equals the square of its real amplitude. -/
theorem target_mass (s c φ : ℝ) : BornProb (state s c φ) 0 = s ^ 2 := by
  simp [BornProb, state, phase, Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs]

/-- A real unit pair remains normalized after inserting its relative phase. -/
theorem state_normalized (s c φ : ℝ) (h : s ^ 2 + c ^ 2 = 1) :
    Normalized (state s c φ) := by
  simp [Normalized, Fin.sum_univ_two, state, phase,
    Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs, h]

/-- Qatlib's selective-phase law certifies the composed gate for arbitrary real phases. -/
theorem iteration_unitary (a b β γ : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    iteration a b β γ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  exact (Matrix.unitaryGroup (Fin 2) ℂ).mul_mem
    (selective_phase_unitary (isOrthogonalProjector_outerProduct (state_normalized a b 0 h))
      (Complex.norm_exp_ofReal_mul_I (-β)))
    (selective_phase_unitary (isOrthogonalProjector_outerProduct (normalized_ket (0 : Fin 2)))
      (Complex.norm_exp_ofReal_mul_I (-γ)))

/-- The full update of a normalized input is normalized. -/
theorem iteration_normalized (a b s c φ β γ : ℝ)
    (ha : a ^ 2 + b ^ 2 = 1) (hs : s ^ 2 + c ^ 2 = 1) :
    Normalized (ApplyGate (iteration a b β γ) (state s c φ)) :=
  normalized_applyGate (iteration_unitary a b β γ ha) (state_normalized s c φ hs)

private theorem rank_one_action (u x : QState (Fin 2)) (z : ℂ) (i : Fin 2) :
    ApplyGate (selectivePhase (outerProduct u) z) x i =
      x i + (z - 1) * (Inner u x * u i) := by
  simp [ApplyGate, selectivePhase, Matrix.add_mulVec, Matrix.smul_mulVec, outerProduct_mulVec]

/-- The oracle changes only the relative phase. -/
theorem oracle_action (s c φ γ : ℝ) :
    ApplyGate (selectivePhase (outerProduct (Ket 0)) (phase (-γ))) (state s c φ) =
      state s c (-(γ - φ)) := by
  have e : phase (-(γ - φ)) = phase (-γ) * phase φ := by
    rw [show -(γ - φ) = -γ + φ by ring]
    simp [phase, add_mul, Complex.exp_add]
  funext i
  rw [rank_one_action]
  conv => rhs; unfold state; rw [e]
  fin_cases i <;> simp [state, Ket, Qatlib.Foundations.PureStateMath.Inner, dotProduct]
  ring

/-- Exact update of both coordinates. The offset is the oracle angle minus the incoming phase. -/
theorem iteration_coordinates (a b s c φ β γ : ℝ) :
    ApplyGate (iteration a b β γ) (state s c φ) =
      ![(1 + (phase (-β) - 1) * (a : ℂ) ^ 2) * phase (-(γ - φ)) * s +
          (phase (-β) - 1) * a * b * c,
        (phase (-β) - 1) * a * b * phase (-(γ - φ)) * s +
          (1 + (phase (-β) - 1) * (b : ℂ) ^ 2) * c] := by
  rw [iteration, applyGate_mul, oracle_action]
  have zero : phase 0 = 1 := by simp [phase]
  funext i
  rw [rank_one_action]
  fin_cases i <;> simp [state, Qatlib.Foundations.PureStateMath.Inner, dotProduct, Fin.sum_univ_two, zero] <;> ring

end
end QatlibQuantumAlgorithms.Papers.AmpOps21
