module

public import QatlibQuantumAlgorithms.Papers.QuasiCheb24.Recurrence

/-!
# Transport from the actual phase word to the scalar recurrence

Li, Feng and Li, arXiv:2403.02057v3, §§2 and 3.2. The input mass is p.
The target coordinate is 1 and the initial state is (√(1-p), √p).
The source phase β in equation (1) has sign opposite to Qatlib's argument.
-/

@[expose] public section

namespace QatlibQuantumAlgorithms.Papers.QuasiCheb24

open Qatlib.Papers.FixedPtSearch14.FixedPoint
open Qatlib.Papers.FixedPtSearch14.FixedPoint.PhysicalTransport
open Qatlib.Foundations.PureStateMath
open Matrix

noncomputable section

/-- Equation (1) in the invariant plane. The oracle acts before the source phase. -/
def iterate (p α β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  stateReflection p (-β) * targetReflection α

/-- Equation (2) with one-based phase indices. -/
def run (p : ℝ) (α β : ℕ → ℝ) : ℕ → QState (Fin 2)
  | 0 => ampState p
  | k+1 => iterate p (α (k+1)) (β (k+1)) *ᵥ run p α β k

/-- The actual state after any number of phase pairs remains a unit vector. -/
theorem run_normalized {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (α β : ℕ → ℝ) (l : ℕ) :
    Normalized (run p α β l) := by
  induction l with
  | zero => exact ampState_normalized hp hu
  | succ k ih =>
    rw [run, iterate]
    exact normalized_applyGate
      (mul_mem_unitary (stateReflection_unitary hp hu) (targetReflection_unitary _)) ih

/-- Lemma 2 orders the alternating phases by their occurrence in the recurrence. -/
def paired (φ α β : ℕ → ℝ) (l : ℕ) : Prop :=
  ∀ k < l, φ (2*k+1) = Real.pi - α (k+1) ∧ φ (2*k+2) = β (k+1) + Real.pi

private theorem factor_of_phase {φ : ℕ → ℝ} {n : ℕ} {θ : ℝ}
    (h : φ n = Real.pi - θ) :
    -Complex.exp (Complex.I * (θ : ℂ)) = factor φ n := by
  have he : -(Complex.I * (φ n : ℂ)) =
      (-(Real.pi : ℂ) * Complex.I) + Complex.I * (θ : ℂ) := by
    rw [h]
    push_cast
    ring
  rw [factor, he, Complex.exp_add, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

private def track (φ : ℕ → ℝ) (x s : ℝ) (n : ℕ) (v : QState (Fin 2)) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ v 0 = z * sequence φ x (n+1) ∧
    (x : ℂ) * v 0 + (s : ℂ) * v 1 = z * sequence φ x n

private theorem track_step {φ : ℕ → ℝ} {x s θ : ℝ} {n : ℕ} {v : QState (Fin 2)}
    (hxs : x^2 + s^2 = 1) (h : track φ x s n v) (hθ : φ (n+1) = Real.pi - θ) :
    track φ x s (n+1) (continuantStep x s (-Complex.exp (Complex.I * (θ : ℂ))) *ᵥ v) := by
  obtain ⟨z, hz, h₁, h₀⟩ := h
  rw [factor_of_phase hθ]
  refine ⟨z, hz, ?_, ?_⟩
  · rw [continuantStep_eliminate _ _ _ _ _ h₀, h₁]
    conv_rhs => rw [sequence]
    ring
  · have hx : (x : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast hxs
    rw [continuantStep_invariant _ _ _ hx, h₁]

private theorem track_smul {φ : ℕ → ℝ} {x s : ℝ} {n : ℕ} {v : QState (Fin 2)}
    {c : ℂ} (hc : ‖c‖ = 1) (h : track φ x s n v) : track φ x s n (c • v) := by
  obtain ⟨z, hz, h₁, h₀⟩ := h
  refine ⟨c*z, by rw [norm_mul, hc, hz, one_mul], ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, h₁, mul_assoc]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc c z, ← h₀]
    ring

private theorem run_track {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    {φ α β : ℕ → ℝ} {l : ℕ} (h : paired φ α β l) :
    track φ (Real.sqrt (1-p)) (Real.sqrt p) (2*l) (run p α β l) := by
  have hxs : Real.sqrt (1-p)^2 + Real.sqrt p^2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hu), Real.sq_sqrt hp, sub_add_cancel]
  induction l with
  | zero =>
    refine ⟨1, norm_one, ?_, ?_⟩
    · simp [run, ampState, sequence]
    · have hc : (Real.sqrt (1-p) : ℂ)^2 + (Real.sqrt p : ℂ)^2 = 1 := by exact_mod_cast hxs
      simpa [run, ampState, sequence, pow_two] using hc
  | succ k ih =>
    obtain ⟨hα, hβ⟩ := h k (Nat.lt_succ_self k)
    have prev := ih (fun j hj => h j (by omega))
    have odd := track_step hxs prev hα
    have even := track_step (θ := -β (k+1)) hxs odd
      (by rw [hβ]; ring)
    rw [run, iterate, stateReflection_factor _ _ hp hu, Matrix.smul_mul,
      Matrix.smul_mulVec, Matrix.mul_assoc,
      mirror_phase_eq_step _ _ _ rfl, mirror_phase_eq_step _ _ _ rfl, ← Matrix.mulVec_mulVec,
      Nat.mul_succ]
    exact track_smul (norm_exp_neg_I_mul _) even

/-- Lemma 2 for an arbitrary finite phase list, including saturated input states. -/
theorem failure_eq_sequence {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    {φ α β : ℕ → ℝ} {l : ℕ} (h : paired φ α β l) :
    ‖run p α β l 0‖ = ‖sequence φ (Real.sqrt (1-p)) (2*l+1)‖ := by
  obtain ⟨z, hz, he, _⟩ := run_track hp hu h
  rw [he, norm_mul, hz, one_mul]

end

end QatlibQuantumAlgorithms.Papers.QuasiCheb24
