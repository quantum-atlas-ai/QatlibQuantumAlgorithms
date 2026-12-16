module

public import QatlibQuantumAlgorithms.Papers.AmpOps21.ProbabilityIncrement
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# The large-register condition in Proposition 1

The input amplitudes and both angles are fixed as the register size grows.
A positive lower bound refers to a constant independent of the register size.
The result concerns one step with a given input, not an evolving search schedule.
-/

@[expose] public section

namespace QatlibQuantumAlgorithms.Papers.AmpOps21

open Real Filter Topology

noncomputable section

/-- The amplitude of a single marked element of a uniform n-qubit register. -/
def uniformAmplitude (n : ℕ) : ℝ := √(((2 : ℝ) ^ n)⁻¹)

/-- The complementary coordinate for a nonnegative initial marked amplitude. -/
def rest (a : ℝ) : ℝ := √(1 - a ^ 2)

/-- The limiting half-plane test used in the proof of Proposition 1. -/
def window (β δ : ℝ) : ℝ := sin (β / 2) * sin (δ - β / 2)

/-- A fixed state and phase pair meet the two QAAO requirements for all sufficiently
large n, with a positive coefficient independent of n. -/
def eventualQAAO (s c φ β γ : ℝ) : Prop :=
  (∀ᶠ n : ℕ in atTop,
    0 < increment (uniformAmplitude n) (rest (uniformAmplitude n)) s c φ β γ) ∧
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
    d * uniformAmplitude n ≤ interference (uniformAmplitude n) (rest (uniformAmplitude n)) β (γ - φ)

/-- The positive amplitude is exactly the inverse square root of the search space. -/
theorem uniform_eq_inv_sqrt (n : ℕ) :
    uniformAmplitude n = (√((2 : ℝ) ^ n))⁻¹ := Real.sqrt_inv _

/-- The target coordinate is positive at every finite size. -/
theorem uniform_pos (n : ℕ) : 0 < uniformAmplitude n := by
  unfold uniformAmplitude
  positivity

/-- Equation (3) gives a real unit pair at every register size. -/
theorem uniform_pair (n : ℕ) :
    uniformAmplitude n ^ 2 + rest (uniformAmplitude n) ^ 2 = 1 := by
  have h : uniformAmplitude n ^ 2 = ((2 : ℝ) ^ n)⁻¹ := Real.sq_sqrt (by positivity)
  have hle : uniformAmplitude n ^ 2 ≤ 1 := by
    rw [h]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  rw [rest, Real.sq_sqrt (sub_nonneg.mpr hle)]
  ring

/-- The scale against which the cross term is compared tends to zero. -/
theorem uniform_limit : Tendsto uniformAmplitude atTop (𝓝 0) := by
  have hx := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  have hi : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hx
  change Tendsto (fun n : ℕ => √(((2 : ℝ) ^ n)⁻¹)) atTop (𝓝 0)
  simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hi

/-- The coefficient after factoring out the uniform marked amplitude. -/
def scaledB (a β δ : ℝ) : ℝ :=
  rest a * (sin β * sin δ - (1 - cos β) * (1 - 2 * a ^ 2) * cos δ)

/-- Exact finite correction to the sign expression in the proof of Proposition 1. -/
theorem scaledB_identity (a β δ : ℝ) :
    scaledB a β δ = 2 * rest a *
      (window β δ + 2 * a ^ 2 * sin (β / 2) ^ 2 * cos δ) := by
  have hc : cos β = 1 - 2 * sin (β / 2) ^ 2 := by
    simpa only [show 2 * (β / 2) = β by ring] using Real.cos_two_mul_eq_one_sub (β / 2)
  have hs : sin β = 2 * sin (β / 2) * cos (β / 2) := by
    simpa only [show 2 * (β / 2) = β by ring] using Real.sin_two_mul (β / 2)
  rw [scaledB, window, Real.sin_sub, hc, hs]
  ring

/-- Factoring the interference is valid even when the initial amplitude vanishes. -/
theorem interference_scaled (a β δ : ℝ) :
    interference a (rest a) β δ = a * scaledB a β δ := by
  rw [interference, scaledB]
  ring

/-- At fixed angles the coefficient scaled by √N tends to twice the window value. -/
theorem scaledB_limit (β δ : ℝ) :
    Tendsto (fun n => scaledB (uniformAmplitude n) β δ) atTop (𝓝 (2 * window β δ)) := by
  have h : Continuous (fun a => scaledB a β δ) := by unfold scaledB rest; fun_prop
  have h0 : scaledB 0 β δ = 2 * window β δ := by rw [scaledB_identity]; simp [rest]
  rw [← h0]
  exact (h.tendsto 0).comp uniform_limit

/-- The full gain after factoring out the marked amplitude. -/
def scaledGain (a s c β δ : ℝ) : ℝ :=
  2 * (1 - cos β) * a * rest a ^ 2 * (1 - 2 * s ^ 2) +
    2 * scaledB a β δ * (s * c)

/-- Factor the exact increment of a uniform register before taking a limit. -/
theorem increment_scaled (n : ℕ) (s c φ β γ : ℝ) (hs : s ^ 2 + c ^ 2 = 1) :
    increment (uniformAmplitude n) (rest (uniformAmplitude n)) s c φ β γ =
      uniformAmplitude n * scaledGain (uniformAmplitude n) s c β (γ - φ) := by
  rw [increment_components _ _ _ _ _ _ _ (uniform_pair n) hs, interference_scaled, scaledGain, diagonalTerm]
  ring

/-- Exact limiting gain for a fixed input state, after scaling by √N. -/
theorem scaledGain_limit (s c β δ : ℝ) :
    Tendsto (fun n => scaledGain (uniformAmplitude n) s c β δ) atTop
      (𝓝 (4 * window β δ * (s * c))) := by
  have h : Continuous (fun a => scaledGain a s c β δ) := by unfold scaledGain scaledB rest; fun_prop
  have h0 : scaledGain 0 s c β δ = 4 * window β δ * (s * c) := by
    rw [scaledGain, scaledB_identity, show rest 0 = 1 by simp [rest]]
    ring
  rw [← h0]
  exact (h.tendsto 0).comp uniform_limit

/-- For a fixed interior state with positive real amplitudes, the limiting window
exactly characterizes eventual amplification and a positive inverse-root lower bound. -/
theorem eventualQAAO_iff (s c φ β γ : ℝ) (hs : s ^ 2 + c ^ 2 = 1) (hsc : 0 < s * c) :
    eventualQAAO s c φ β γ ↔ 0 < window β (γ - φ) := by
  constructor
  · rintro ⟨_, d, hd, bound⟩
    have lower : d ≤ 2 * window β (γ - φ) := by
      apply ge_of_tendsto (scaledB_limit β (γ - φ))
      filter_upwards [bound] with n hn
      rw [interference_scaled, mul_comm d] at hn
      exact (mul_le_mul_iff_right₀ (uniform_pos n)).mp hn
    linarith only [lower, hd]
  · intro hw
    constructor
    · have pos : 0 < 4 * window β (γ - φ) * (s * c) := by positivity
      filter_upwards [(scaledGain_limit s c β (γ - φ)).eventually_const_lt pos] with n hn
      rw [increment_scaled n s c φ β γ hs]
      exact mul_pos (uniform_pos n) hn
    · refine ⟨window β (γ - φ), hw, ?_⟩
      have bigger : window β (γ - φ) < 2 * window β (γ - φ) := by linarith
      filter_upwards [(scaledB_limit β (γ - φ)).eventually_const_le bigger] with n hn
      rw [interference_scaled, mul_comm (window β (γ - φ))]
      exact mul_le_mul_of_nonneg_left hn (uniform_pos n).le

/-- At unit target probability one step can never give a strictly positive increment. -/
theorem saturated_not_amplified (n : ℕ) (φ β γ : ℝ) :
    increment (uniformAmplitude n) (rest (uniformAmplitude n)) 1 0 φ β γ ≤ 0 := by
  rw [increment_components _ _ _ _ _ _ _ (uniform_pair n) (by norm_num)]
  have h : 0 ≤ diagonalTerm (uniformAmplitude n) (rest (uniformAmplitude n)) β :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one β)))
      (sq_nonneg _)) (sq_nonneg _)
  nlinarith only [h]

end
end QatlibQuantumAlgorithms.Papers.AmpOps21
