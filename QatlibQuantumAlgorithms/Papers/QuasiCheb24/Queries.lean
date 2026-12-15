module

public import QatlibQuantumAlgorithms.Papers.QuasiCheb24.Marked
public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.Oracle
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Execution and query counts for fixed-point search

Li, Feng and Li, arXiv:2403.02057v3, §2, equation (1).
Only the XOR oracle depends on the marked set. Source rotations count as
explicit matrix gates. No elementary-gate synthesis cost is assumed.
-/

@[expose] public section

namespace QatlibQuantumAlgorithms.Papers.QuasiCheb24

open Qatlib.Papers.FixedPtSearch14.FixedPoint.MarkedSearch
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Matrix

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Standard bit oracle on an address and one Boolean answer register. -/
def bitQuery (S : Finset I) : Matrix (I × Bool) (I × Bool) ℂ :=
  BitOracleOn fun i => decide (i ∈ S)

/-- The two queries enclosing a rotation on the answer bit. -/
def phaseCircuit (I : Type) [Fintype I] [DecidableEq I] (a : ℝ) : Circuit (I × Bool) :=
  [Step.query, Step.gate (markedPhase (Projector (Finset.univ ×ˢ {true})) a), Step.query]

private theorem coordinate_phase (S : Finset I) (a : ℝ) (v : QState I) (i : I) :
    ApplyGate (markedPhase (Projector S) a) v i =
      if i ∈ S then Complex.exp (Complex.I * (a : ℂ)) * v i else v i := by
  rw [ApplyGate, markedPhase, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change v i - _ * Collapse v S i = _
  rw [collapse_apply]
  split <;> ring

/-- Compute, phase, uncompute acts coherently on every input and returns the bit to zero. -/
theorem phaseCircuit_run (S : Finset I) (a : ℝ) (v : QState I) :
    Run (bitQuery S) (phaseCircuit I a) (TensorState v (Ket false)) =
      TensorState (ApplyGate (markedPhase (Projector S) a) v) (Ket false) := by
  funext ⟨i,b⟩
  simp only [phaseCircuit, bitQuery, run_query, run_gate, run_nil, applyGate_bitOracleOn,
    coordinate_phase, tensorState_apply]
  by_cases h : i ∈ S <;> cases b <;> simp [BitFlip, h, Ket]

/-- Execution order for k phase pairs. The program has no marked-set argument. -/
def searchCircuit (s : QState I) (α β : ℕ → ℝ) : ℕ → Circuit (I × Bool)
  | 0 => []
  | k+1 => searchCircuit s α β k ++
      (phaseCircuit I (α (k+1)) ++
        [Step.gate (LiftGate (markedPhase (outerProduct s) (β (k+1))))])

/-- Both the supplied XOR oracle and every explicit gate in the program are unitary. -/
theorem searchCircuit_unitary (S : Finset I) {s : QState I} (hs : Normalized s)
    (α β : ℕ → ℝ) (l : ℕ) :
    bitQuery S ∈ Matrix.unitaryGroup (I × Bool) ℂ ∧ IsUnitaryCircuit (searchCircuit s α β l) := by
  refine ⟨bitOracleOn_unitary _, ?_⟩
  induction l with
  | zero => exact isUnitaryCircuit_nil
  | succ k ih =>
    rw [searchCircuit, isUnitaryCircuit_append, isUnitaryCircuit_append]
    refine ⟨ih, ?_, ?_⟩
    · simp only [phaseCircuit, isUnitaryCircuit_query, isUnitaryCircuit_gate,
        isUnitaryCircuit_nil, and_true]
      exact markedPhase_unitary _ (projector_isOrthogonalProjector _) _
    · rw [isUnitaryCircuit_gate]
      exact ⟨liftGate_unitary (markedPhase_unitary _ (isOrthogonalProjector_outerProduct hs) _),
        isUnitaryCircuit_nil⟩

/-- Every executed prefix agrees with the marked word and has a clean answer register. -/
theorem searchCircuit_run (S : Finset I) (s : QState I) (α β : ℕ → ℝ) (l : ℕ) :
    Run (bitQuery S) (searchCircuit s α β l) (TensorState s (Ket false)) =
      TensorState (markedRun (Projector S) s α β l) (Ket false) := by
  induction l with
  | zero => rfl
  | succ k ih =>
    rw [searchCircuit, run_append, ih, run_append, phaseCircuit_run, run_gate,
      run_nil, applyGate_liftGate, markedRun, ← Matrix.mulVec_mulVec]
    rfl

/-- Counts on the executed word. A source rotation and an answer-bit rotation are matrix gates. -/
theorem searchCircuit_count (s : QState I) (α β : ℕ → ℝ) (l : ℕ) :
    QueryCount (searchCircuit s α β l) = 2*l ∧ GateCount (searchCircuit s α β l) = 2*l := by
  induction l with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [searchCircuit, queryCount_append, gateCount_append, ih.1, ih.2, Nat.mul_succ]
    exact ⟨rfl, rfl⟩

private theorem goodMass_projector (S : Finset I) (v : QState I) :
    goodMass (Projector S) v = MeasureProb v S :=
  sum_normSq_collapse v S

/-- Theorem 1 for an actual bit-query circuit, measured on its address register. -/
theorem searchCircuit_success (S : Finset I) {s : QState I} (hs : Normalized s)
    {l : ℕ} {w δ : ℝ} (hw : 0 < w) (hw' : w < 1) (hd : 0 < δ) (hd' : δ < 1)
    (hl : Real.log (2/δ) / (2*w) ≤ (l : ℝ)) (hp : w ≤ Real.sqrt (MeasureProb s S)) :
    Real.sqrt (1-δ^2) ≤ Real.sqrt (MeasureProb
      (Run (bitQuery S) (searchCircuit s (oracle l w) (source l w) l) (TensorState s (Ket false)))
      (S ×ˢ Finset.univ)) := by
  rw [searchCircuit_run, measureProb_tensorState_left (normalized_ket _), ← goodMass_projector]
  rw [← goodMass_projector] at hp
  exact marked_success (projector_isOrthogonalProjector S) hs hw hw' hd hd' hl hp

/-- The rounded schedule of Figure 2. -/
def rounds (w δ : ℝ) : ℕ := ⌈Real.log (2/δ) / (2*w)⌉₊

/-- Rounding the sufficient number of phase pairs adds less than two bit queries. -/
theorem query_budget (s : QState I) {w δ : ℝ} (hw : 0 < w) (hd : 0 < δ) (hd' : δ < 1) :
    let l := rounds w δ
    (QueryCount (searchCircuit s (oracle l w) (source l w) l) : ℝ) < Real.log (2/δ) / w + 2 := by
  have hlog : 0 ≤ Real.log (2/δ) := Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have hround : (rounds w δ : ℝ) < Real.log (2/δ) / (2*w) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  dsimp only
  rw [(searchCircuit_count _ _ _ _).1]
  push_cast
  rw [show Real.log (2/δ)/w = 2*(Real.log (2/δ)/(2*w)) by field_simp]
  linarith

/-- The full rounded program for a uniform register with a known lower bound on its marked fraction. -/
theorem uniform_search (S : Finset I) (hN : 0 < Fintype.card I)
    {w δ : ℝ} (hw : 0 < w) (hw' : w < 1) (hd : 0 < δ) (hd' : δ < 1)
    (hm : w^2 ≤ (S.card : ℝ) / Fintype.card I) :
    let l := rounds w δ
    let C := searchCircuit (Uniform I) (oracle l w) (source l w) l
    Real.sqrt (1-δ^2) ≤ Real.sqrt (MeasureProb
      (Run (bitQuery S) C (TensorState (Uniform I) (Ket false))) (S ×ˢ Finset.univ)) ∧
    (QueryCount C : ℝ) < Real.log (2/δ) / w + 2 := by
  refine ⟨searchCircuit_success S (normalized_uniform hN) hw hw' hd hd' (Nat.le_ceil _) ?_,
    query_budget _ hw hd hd'⟩
  rw [Qatlib.Foundations.BornMetrics.EventProbability.measureProb_uniform]
  exact Real.le_sqrt_of_sq_le hm

/-- A uniform finite query upper bound with constant 1 + 2/log(2). -/
theorem uniform_query_bound (s : QState I) {w δ : ℝ} (hw : 0 < w) (hw' : w < 1)
    (hd : 0 < δ) (hd' : δ < 1) :
    let l := rounds w δ
    (QueryCount (searchCircuit s (oracle l w) (source l w) l) : ℝ) ≤
      (1 + 2 / Real.log 2) * (Real.log (2/δ) / w) := by
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : Real.log 2 ≤ Real.log (2/δ) / w := by
    apply (le_div_iff₀ hw).mpr
    refine le_trans (mul_le_of_le_one_right ht.le hw'.le) ?_
    exact Real.log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith))
  refine le_trans (query_budget s hw hd hd').le ?_
  rw [add_mul, one_mul]
  exact add_le_add le_rfl (by
    have hh := mul_le_mul_of_nonneg_left ha (div_nonneg (by norm_num : (0:ℝ) ≤ 2) ht.le)
    rwa [div_mul_cancel₀ _ ht.ne'] at hh)

/-- Figure 2 uses twelve phase pairs. Both inequalities for the ceiling use exact real bounds. -/
theorem figure_two_rounds : rounds 0.08 0.3 = 12 := by
  have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [rounds, Nat.ceil_eq_iff (by decide)]
  constructor
  · apply (lt_div_iff₀ (by norm_num : 0 < (2:ℝ)*0.08)).mpr
    apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    norm_num
    have hl := Real.add_one_le_exp (0.24 : ℝ)
    have hmul := mul_le_mul_of_nonneg_left hl (Real.exp_pos (1.76 : ℝ)).le
    rw [← Real.exp_add, show (1.76 : ℝ) + 0.24 = 2 by norm_num, he] at hmul
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  · apply (div_le_iff₀ (by norm_num : 0 < (2:ℝ)*0.08)).mpr
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    norm_num
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-0.08)) (Real.exp_pos 2).le
    rw [← Real.exp_add, show (2:ℝ) + -0.08 = 1.92 by norm_num, he] at hmul
    nlinarith [Real.exp_one_gt_d9]

end

end QatlibQuantumAlgorithms.Papers.QuasiCheb24
