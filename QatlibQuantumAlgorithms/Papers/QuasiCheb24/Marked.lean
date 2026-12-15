module

public import QatlibQuantumAlgorithms.Papers.QuasiCheb24.Search

/-!
# Fixed-point search on a finite marked subspace

The arbitrary-projector version of Li, Feng and Li, arXiv:2403.02057v3, §§2–3.
The proof uses common response polynomials to compare two executed words.
The source phase uses the original prepared vector at every step.
-/

@[expose] public section

namespace QatlibQuantumAlgorithms.Papers.QuasiCheb24

open Qatlib.Papers.FixedPtSearch14.FixedPoint hiding goodMass
open Qatlib.Papers.FixedPtSearch14.FixedPoint.MarkedSearch
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Matrix

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Equations (1) and (2) with a marked projector P and arbitrary prepared source s. -/
def markedRun (P : Matrix I I ℂ) (s : QState I) (α β : ℕ → ℝ) : ℕ → QState I
  | 0 => s
  | k+1 => (markedPhase (outerProduct s) (β (k+1)) * markedPhase P (α (k+1))) *ᵥ
      markedRun P s α β k

/-- The actual marked word remains normalized after every prefix. -/
theorem marked_normalized {P : Matrix I I ℂ} {s : QState I} (hP : IsOrthogonalProjector P)
    (hs : Normalized s) (α β : ℕ → ℝ) (l : ℕ) : Normalized (markedRun P s α β l) := by
  induction l with
  | zero => exact hs
  | succ k ih =>
    rw [markedRun]
    exact normalized_applyGate ((Matrix.unitaryGroup I ℂ).mul_mem
      (markedPhase_unitary _ (isOrthogonalProjector_outerProduct hs) _)
      (markedPhase_unitary _ hP _)) ih

private theorem shared_response {P : Matrix I I ℂ} {s : QState I}
    (hP : IsOrthogonalProjector P) (hs : Normalized s) (α β : ℕ → ℝ) (l : ℕ) :
    ∃ (z : ℂ) (r : Polynomial ℂ × Polynomial ℂ), ‖z‖ = 1 ∧
      markedRun P s α β l = z • polynomialFrame P s r ∧
      run (goodMass P s) α β l = z • polynomialState (goodMass P s) r := by
  obtain ⟨hp, hu⟩ := goodMass_bounds P s hP hs
  induction l with
  | zero =>
    refine ⟨1, (1, 1), norm_one, ?_, ?_⟩
    · simp [markedRun, polynomialFrame]
    · ext i
      fin_cases i <;> simp [run, ampState, polynomialState]
  | succ k ih =>
    obtain ⟨z, r, hz, h₁, h₂⟩ := ih
    let a := α (k+1)
    let b := β (k+1)
    have hsrc : markedPhase (outerProduct s) b = fullStateReflection s (-b) := by
      simp [markedPhase, fullStateReflection]
    refine ⟨-z, responseStep (-b) a r, by rw [norm_neg, hz], ?_, ?_⟩
    · rw [markedRun, h₁, Matrix.mulVec_smul, ← markedIterate_frame P s hP hs,
        markedIterate, ← hsrc, Matrix.neg_mulVec, neg_smul, smul_neg, neg_neg]
    · rw [run, h₂, Matrix.mulVec_smul, ← responseStep_realizes _ _ _ hp hu,
        groverIterate, Matrix.neg_mulVec, neg_smul, smul_neg, neg_neg]
      rfl

private theorem mass_smul {P : Matrix I I ℂ} {s : QState I} {z : ℂ} (hz : ‖z‖ = 1) :
    goodMass P (z • s) = goodMass P s := by
  change MeasureProb (P *ᵥ (z • s)) Finset.univ = _
  rw [Matrix.mulVec_smul, Qatlib.Foundations.BornMetrics.EventProbability.measureProb_smul,
    hz, one_pow, one_mul]
  rfl

/-- No division by the initial marked or unmarked amplitude is needed in this reduction. -/
theorem marked_mass_eq_plane {P : Matrix I I ℂ} {s : QState I}
    (hP : IsOrthogonalProjector P) (hs : Normalized s) (α β : ℕ → ℝ) (l : ℕ) :
    goodMass P (markedRun P s α β l) = ‖run (goodMass P s) α β l 1‖ ^ 2 := by
  obtain ⟨z, r, hz, h₁, h₂⟩ := shared_response hP hs α β l
  rw [h₁, h₂, mass_smul hz, goodMass, polynomialFrame, projector_frame_mass P s hP,
    Pi.smul_apply, smul_eq_mul, norm_mul, hz, one_mul]
  have hp := (goodMass_bounds P s hP hs).1
  simp only [polynomialState, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp]
  exact mul_comm _ _

/-- Lemma 2 on any finite marked subspace and any phase schedule meeting its pairing rule. -/
theorem marked_failure {P : Matrix I I ℂ} {s : QState I} (hP : IsOrthogonalProjector P)
    (hs : Normalized s) {α β φ : ℕ → ℝ} {l : ℕ} (h : paired φ α β l) :
    Real.sqrt (ProjectiveBranchMass P false (markedRun P s α β l)) =
      ‖sequence φ (Real.sqrt (1-goodMass P s)) (2*l+1)‖ := by
  obtain ⟨hp, hu⟩ := goodMass_bounds P s hP hs
  have h₁ := projectiveBranchMass_add hP (markedRun P s α β l)
  rw [measureProb_univ (marked_normalized hP hs α β l),
    ← goodMass, marked_mass_eq_plane hP hs] at h₁
  have h₂ := run_normalized hp hu α β l
  rw [Normalized, Fin.sum_univ_two] at h₂
  rw [← failure_eq_sequence hp hu h, add_right_cancel (h₁.trans h₂.symm),
    Real.sqrt_sq (norm_nonneg _)]

/-- Equation (23) as the probability of the marked projective measurement outcome. -/
theorem marked_response {P : Matrix I I ℂ} {s : QState I}
    (hP : IsOrthogonalProjector P) (hs : Normalized s) (l : ℕ)
    {w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    goodMass P (markedRun P s (oracle l w) (source l w) l) =
      1 - quotient l w (goodMass P s)^2 := by
  obtain ⟨hp, hu⟩ := goodMass_bounds P s hP hs
  rw [marked_mass_eq_plane hP hs, success_mass l hw hw' hp hu]

/-- Theorem 1 for the executed word on an arbitrary finite marked subspace.
Both input and output assumptions use the paper's projection lengths. -/
theorem marked_success {P : Matrix I I ℂ} {s : QState I}
    (hP : IsOrthogonalProjector P) (hs : Normalized s) {l : ℕ} {w δ : ℝ}
    (hw : 0 < w) (hw' : w < 1) (hd : 0 < δ) (hd' : δ < 1)
    (hl : Real.log (2/δ) / (2*w) ≤ (l : ℝ)) (hp : w ≤ Real.sqrt (goodMass P s)) :
    Real.sqrt (1-δ^2) ≤ Real.sqrt (goodMass P (markedRun P s (oracle l w) (source l w) l)) := by
  obtain ⟨hp₀, hu⟩ := goodMass_bounds P s hP hs
  rw [marked_mass_eq_plane hP hs, Real.sqrt_sq (norm_nonneg _)]
  exact fixed_point_success hw hw' hd hd' hl ((Real.le_sqrt hw.le hp₀).mp hp) hu

end

end QatlibQuantumAlgorithms.Papers.QuasiCheb24
