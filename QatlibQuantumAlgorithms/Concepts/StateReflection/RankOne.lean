module

public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws

/-!
# StateReflection

A small consumer-facing lemma for amplitude methods, quantum query algorithms, and access models.
-/

@[expose] public section

namespace QatlibQuantumAlgorithms.Concepts.StateReflection

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection

/-- The rank-one reflection about a normalized state cancels under two applications. -/
theorem rank_one_reflection_square_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    {ψ : QState I} (hψ : Normalized ψ) :
    ReflectionAbout (outerProduct ψ) * ReflectionAbout (outerProduct ψ) = 1 :=
  reflectionAbout_mul_self (isOrthogonalProjector_outerProduct hψ)

end QatlibQuantumAlgorithms.Concepts.StateReflection
