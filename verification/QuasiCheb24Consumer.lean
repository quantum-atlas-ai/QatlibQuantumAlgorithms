module

import QatlibQuantumAlgorithms.Papers.QuasiCheb24.Queries
import QatlibQuantumAlgorithms.Papers.QuasiCheb24.Polynomial

open QatlibQuantumAlgorithms.Papers.QuasiCheb24
open Qatlib.Papers.FixedPtSearch14.FixedPoint hiding goodMass

-- The endpoint gives the ordinary degree-five Chebyshev polynomial.
example (x : ℝ) : sequence (phases 2 0) x 5 = (cheb 5 x : ℂ) :=
  sequence_zero_width 2 x 5

-- The three-step recurrence with γ = 1/2 has a nontrivial tangent schedule.
example (x : ℝ) :
    sequence (phases 1 (Real.sqrt (1 - (1/2 : ℝ)^2))) x 3 =
      ((cheb 3 (x/(1/2)) / cheb 3 (1/(1/2)) : ℝ) : ℂ) :=
  quasi_chebyshev 1 (1/2) x (by norm_num) (by norm_num)

#print axioms phase_weight
#print axioms sequence_eq
#print axioms sequence_zero_width
#print axioms quasi_chebyshev

-- The experimentally relevant output of a two-iterate word is a degree-five value.
example (φ α β : ℕ → ℝ) (h : paired φ α β 2) :
    ‖run (1/4) α β 2 0‖ = ‖sequence φ (Real.sqrt (1-1/4)) 5‖ :=
  failure_eq_sequence (by norm_num) (by norm_num) h

#print axioms run_normalized
#print axioms failure_eq_sequence

-- One quarter marked mass satisfies the half-amplitude lower bound.
example {l : ℕ} (hl : Real.log 8 ≤ (l : ℝ)) :
    Real.sqrt (1 - (1/4 : ℝ)^2) ≤ ‖run (1/4) (oracle l (1/2)) (source l (1/2)) l 1‖ :=
  fixed_point_success (δ := 1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; exact hl) (by norm_num) (by norm_num)

#print axioms search_paired
#print axioms failure_formula
#print axioms success_mass
#print axioms success_formula
#print axioms denominator_bound
#print axioms quotient_bound
#print axioms fixed_point_success

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.FixedPtSearch14.FixedPoint.MarkedSearch

-- A concrete family of Boolean marking oracles, with no assumption on the dimension.
example {I : Type} [Fintype I] [DecidableEq I] (S : Finset I) (s : QState I)
    (hs : Normalized s) (hp : 1/4 ≤ goodMass (Projector S) s)
    {l : ℕ} (hl : Real.log 8 ≤ (l : ℝ)) :
    Real.sqrt (1-(1/4:ℝ)^2) ≤ Real.sqrt (goodMass (Projector S)
      (markedRun (Projector S) s (oracle l (1/2)) (source l (1/2)) l)) := by
  refine marked_success (w := 1/2) (δ := 1/4) (l := l) (projector_isOrthogonalProjector S) hs
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hl) ?_
  exact Real.le_sqrt_of_sq_le (by norm_num; exact hp)

#print axioms marked_normalized
#print axioms marked_mass_eq_plane
#print axioms marked_failure
#print axioms marked_response
#print axioms marked_success

-- Degree seven is attained even at the endpoint γ = 1.
example : (recPoly (phases 3 0) 7).natDegree = 7 := by
  simpa using polynomial_degree 3 (γ := 1) (by norm_num) le_rfl

#print axioms recPoly_eval
#print axioms polynomial_identity
#print axioms polynomial_degree
#print axioms polynomial_odd

open Qatlib.Foundations.QueryWordCore.Circuit

-- The rounded schedule in Figure 2 at w = 0.08, δ = 0.3.
example {I : Type} [Fintype I] [DecidableEq I] (S : Finset I) (s : QState I)
    (hs : Normalized s) (hp : 0.08 ≤ Real.sqrt (MeasureProb s S)) :
    let l := rounds 0.08 0.3
    let C := searchCircuit s (oracle l 0.08) (source l 0.08) l
    Real.sqrt (1-(0.3:ℝ)^2) ≤ Real.sqrt (MeasureProb
      (Run (bitQuery S) C (TensorState s (Ket false))) (S ×ˢ Finset.univ)) ∧
    (QueryCount C : ℝ) < Real.log (2/0.3) / 0.08 + 2 := by
  refine ⟨searchCircuit_success S hs (w := 0.08) (δ := 0.3) (l := rounds 0.08 0.3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Nat.le_ceil _) hp, ?_⟩
  exact query_budget s (w := 0.08) (δ := 0.3) (by norm_num) (by norm_num) (by norm_num)

#print axioms phaseCircuit_run
#print axioms searchCircuit_unitary
#print axioms searchCircuit_run
#print axioms searchCircuit_count
#print axioms searchCircuit_success
#print axioms query_budget

example {I : Type} [Fintype I] [DecidableEq I] (s : QState I) :
    let l := rounds 0.08 0.3
    QueryCount (searchCircuit s (oracle l 0.08) (source l 0.08) l) = 24 := by
  dsimp only
  rw [(searchCircuit_count _ _ _ _).1, figure_two_rounds]

#print axioms uniform_search
#print axioms uniform_query_bound
#print axioms figure_two_rounds
