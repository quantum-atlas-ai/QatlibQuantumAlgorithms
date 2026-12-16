module

public import QatlibQuantumAlgorithms.Papers.AmpOps21.LimitingRegion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniform angular measure of the limiting region

For fixed incoming amplitudes and phase, the indicator refers to the two
eventual conditions. The normalized iterated integral uses equation (16).
-/

@[expose] public section

namespace QatlibQuantumAlgorithms.Papers.AmpOps21

open Real MeasureTheory Filter
open scoped Classical

noncomputable section

/-- Indicator of the pointwise eventual event at a pair of independently sampled angles. -/
def indicator (s c φ β γ : ℝ) : ℝ := if eventualQAAO s c φ β γ then 1 else 0

/-- The probability in equation (16) for the limiting, fixed-state event. -/
def windowProbability (s c φ : ℝ) : ℝ :=
  (∫ β in -π..π, ∫ γ in -π..π, indicator s c φ β γ) / (4 * π ^ 2)

private theorem integrable_indicator (s c φ β l r : ℝ)
    (hs : s ^ 2 + c ^ 2 = 1) (hsc : 0 < s * c) :
    IntervalIntegrable (indicator s c φ β) volume l r := by
  have hmeas : MeasurableSet {γ | 0 < window β (γ - φ)} :=
    (isOpen_lt continuous_const (show Continuous (fun γ => window β (γ - φ)) by
      unfold window
      fun_prop)).measurableSet
  have heq : indicator s c φ β =
      Set.indicator {γ | 0 < window β (γ - φ)} (fun _ => (1 : ℝ)) := by
    funext γ
    simp [indicator, Set.indicator, eventualQAAO_iff s c φ β γ hs hsc]
  rw [heq]
  have hi : IntervalIntegrable (fun _ => (1 : ℝ)) volume l r := intervalIntegrable_const
  exact ⟨hi.1.indicator hmeas, hi.2.indicator hmeas⟩

private theorem complementary_angles (s c φ β : ℝ) (hs : s ^ 2 + c ^ 2 = 1)
    (hsc : 0 < s * c) (hb : sin (β / 2) ≠ 0) :
    ∀ᵐ γ : ℝ ∂volume, indicator s c φ β γ + indicator s c φ β (γ + π) = 1 := by
  filter_upwards [(Set.countable_range (fun k : ℤ => (k : ℝ) * π + φ + β / 2)).ae_notMem volume]
    with γ hγ
  have hsin : sin (γ - φ - β / 2) ≠ 0 := by
    intro hz
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hz
    exact hγ ⟨k, by linarith only [hk]⟩
  have off : window β (γ - φ) ≠ 0 := mul_ne_zero hb hsin
  have swap : window β (γ + π - φ) = -window β (γ - φ) := by
    rw [window, window, show γ + π - φ - β / 2 = γ - φ - β / 2 + π by ring,
      Real.sin_add_pi, mul_neg]
  simp only [indicator, eventualQAAO_iff s c φ β _ hs hsc, swap]
  rcases lt_or_gt_of_ne off with h | h
  · rw [ite_eq_right h.not_gt, ite_eq_left (neg_pos.mpr h), zero_add]
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr (neg_nonpos.mpr h.le)), add_zero]

/-- For each nonexceptional diffusion angle, successful oracle angles have length π. -/
theorem successful_slice (s c φ β : ℝ) (hs : s ^ 2 + c ^ 2 = 1)
    (hsc : 0 < s * c) (hb : sin (β / 2) ≠ 0) :
    (∫ γ in -π..π, indicator s c φ β γ) = π := by
  have h1 := integrable_indicator s c φ β (-π) 0 hs hsc
  have h2 := integrable_indicator s c φ β 0 π hs hsc
  have h3 : IntervalIntegrable (fun x => indicator s c φ β (x + π)) volume (-π) 0 := by
    simpa only [zero_sub, sub_self] using h2.comp_add_right π
  have shift : (∫ γ in -π..0, indicator s c φ β (γ + π)) =
      ∫ γ in 0..π, indicator s c φ β γ := by
    rw [intervalIntegral.integral_comp_add_right, neg_add_cancel, zero_add]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ← shift,
    ← intervalIntegral.integral_add h1 h3]
  calc
    _ = ∫ _γ in -π..0, (1 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [complementary_angles s c φ β hs hsc hb] with γ eq
      exact fun _ => eq
    _ = π := by simp

/-- Proposition 1 under the fixed-interior-state, pointwise eventual reading.
This measures the limiting event and does not assert a finite-size equality. -/
theorem limiting_probability_half (s c φ : ℝ) (hs : s ^ 2 + c ^ 2 = 1)
    (hsc : 0 < s * c) : windowProbability s c φ = 1 / 2 := by
  have mass : (∫ β in -π..π, ∫ γ in -π..π, indicator s c φ β γ) =
      ∫ _β in -π..π, π := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_range (fun k : ℤ => 2 * ((k : ℝ) * π))).ae_notMem volume]
      with β hβ
    intro _
    apply successful_slice s c φ β hs hsc
    intro hz
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hz
    exact hβ ⟨k, by linarith only [hk]⟩
  rw [windowProbability, mass, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

end
end QatlibQuantumAlgorithms.Papers.AmpOps21
