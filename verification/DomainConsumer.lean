module

import QatlibQuantumAlgorithms.Concepts.StateReflection.RankOne

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open QatlibQuantumAlgorithms.Concepts.StateReflection

example (ψ : QState (Fin 2)) (hψ : Normalized ψ) :
    ReflectionAbout (outerProduct ψ) * ReflectionAbout (outerProduct ψ) = 1 :=
  rank_one_reflection_square_eq_one hψ
