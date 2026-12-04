module

public import Mathlib.Probability.Process.Stopping
public import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Volkonskii Sticky Time-Delay Clocks, Occupation Identity, and Atom Decomposition

This module develops the pathwise and measure-theoretic Volkonskii time-delay calculus for
one-dimensional diffusions with a sticky threshold:

1. **Pathwise sticky clock and continuous inverse**: given a stickiness parameter `ρ : ℝ≥0` and a
   path `ℓ : ℝ≥0 → ℝ` representing local time at a threshold,
   `PaperLib.ProbabilityTheory.stickyClock ρ ℓ` defines the delayed clock
   $A_\rho(u) = u + \rho \max(\ell(u), 0)$ and `PaperLib.ProbabilityTheory.stickyInvClock ρ ℓ`
   defines its right-inverse $\gamma_\rho(t) = \sup\{u \ge 0 : A_\rho(u) \le t\}$. When `ℓ 0 = 0`,
   `Monotone ℓ`, and `Continuous ℓ`, `stickyClock ρ ℓ` and `stickyInvClock ρ ℓ` are mutually
   inverse homeomorphisms of `ℝ≥0`, `stickyInvClock ρ ℓ` is $1$-Lipschitz and antitone in `ρ`, and
   positivity of local time is invariant under the delay (`0 < ℓ (stickyInvClock ρ ℓ T) ↔ 0 < ℓ T`).
2. **Filtration measurability and stopping-time property**: for any adapted continuous monotone
   process `L : ℝ≥0 → Ω → ℝ` starting at `0`, `ω ↦ (stickyInvClock ρ (L · ω) t : WithTop ℝ≥0)` is
   an `ℱ`-stopping time bounded above by `t` on any raw filtration `ℱ` (requiring neither
   completeness nor right-continuity).
3. **Pathwise occupation-time decomposition**: if `z : ℝ≥0 → ℝ` spends zero Lebesgue time at `ζ`
   on `(0, stickyInvClock ρ ℓ t]` and `ℓ` is flat on every closed interval where `z` avoids `ζ`,
   then the time-delayed path `s ↦ z (stickyInvClock ρ ℓ s)` spends Lebesgue time
   `stickyInvClock ρ ℓ t` away from `ζ` and Lebesgue time `ρ * ℓ (stickyInvClock ρ ℓ t)` at `ζ`
   over `(0, t]`.
4. **Volkonskii speed-measure atom decomposition**: decomposing a speed measure `m` on a measurable
   state set `J` at an atom `ζ ∈ J` with mass `m {ζ} = ENNReal.ofReal ρ` into its atomless-at-`ζ`
   part `m.restrict ({ζ}ᶜ)` expresses the full Volkonskii additive functional `AX` as
   `stickyClock ρ (fun v ↦ L ζ (γZ v)) (AZ u)` and factors the inverse clock as
   `γX t = γZ (stickyInvClock ρ (fun v ↦ L ζ (γZ v)) t)`.

## Main declarations

* `PaperLib.ProbabilityTheory.stickyClock`, `PaperLib.ProbabilityTheory.stickyInvClock`: pathwise
  sticky delay clock and its inverse.
* `PaperLib.ProbabilityTheory.stickyClock_stickyInvClock`,
  `PaperLib.ProbabilityTheory.stickyInvClock_stickyClock`,
  `PaperLib.ProbabilityTheory.stickyInvClock_le_iff`,
  `PaperLib.ProbabilityTheory.le_stickyInvClock_iff`: two-sided inverse and Galois correspondence
  laws.
* `PaperLib.ProbabilityTheory.lipschitzWith_stickyInvClock`,
  `PaperLib.ProbabilityTheory.continuous_stickyInvClock`,
  `PaperLib.ProbabilityTheory.stickyInvClock_anti_left`,
  `PaperLib.ProbabilityTheory.apply_stickyInvClock_pos_iff`: $1$-Lipschitz continuity, antitonicity
  in stickiness, and local-time positivity equivalence.
* `PaperLib.ProbabilityTheory.isStoppingTime_stickyInvClock`,
  `PaperLib.ProbabilityTheory.measurable_stickyInvClock_of_adapted`: stopping-time and
  `ℱ t`-measurability properties on raw filtrations.
* `PaperLib.ProbabilityTheory.setIntegral_Ioc_indicator_compl_stickyInvClock`,
  `PaperLib.ProbabilityTheory.setIntegral_Ioc_indicator_singleton_stickyInvClock`,
  `PaperLib.ProbabilityTheory.stickyInvClock_occupation_identities`: pathwise occupation-time
  identities.
* `PaperLib.ProbabilityTheory.speedClock`, `PaperLib.ProbabilityTheory.volkonskii_atom_clock_eq`,
  `PaperLib.ProbabilityTheory.volkonskii_atom_invClock_eq`,
  `PaperLib.ProbabilityTheory.volkonskii_atom_timeChange_eq`,
  `PaperLib.ProbabilityTheory.exists_continuous_inv_volkonskii_atom`: Volkonskii speed-measure
  atom decomposition.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Pathwise sticky clock and continuous inverse -/

section StickyClock

/-- Pathwise sticky delay clock $A_\rho(u) = u + \rho \max(\ell(u), 0)$ on `ℝ≥0` associated with
stickiness parameter `ρ : ℝ≥0` and local-time trajectory `ℓ : ℝ≥0 → ℝ`. -/
def stickyClock (ρ : ℝ≥0) (ℓ : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ≥0 :=
  ⟨(u : ℝ) + (ρ : ℝ) * max (ℓ u) 0, by positivity⟩

theorem stickyClock_def (ρ : ℝ≥0) (ℓ : ℝ≥0 → ℝ) (u : ℝ≥0) :
    stickyClock ρ ℓ u = ⟨(u : ℝ) + (ρ : ℝ) * max (ℓ u) 0, by positivity⟩ := by rfl

@[simp, grind =]
theorem coe_stickyClock (ρ : ℝ≥0) (ℓ : ℝ≥0 → ℝ) (u : ℝ≥0) :
    (stickyClock ρ ℓ u : ℝ) = (u : ℝ) + (ρ : ℝ) * max (ℓ u) 0 := by rfl

theorem stickyClock_apply (ρ : ℝ≥0) (ℓ : ℝ≥0 → ℝ) (u : ℝ≥0) :
    stickyClock ρ ℓ u = u + ρ * Real.toNNReal (ℓ u) := by
  ext
  simp [Real.coe_toNNReal']

theorem coe_stickyClock_of_nonneg (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ} {u : ℝ≥0} (h : 0 ≤ ℓ u) :
    (stickyClock ρ ℓ u : ℝ) = (u : ℝ) + (ρ : ℝ) * ℓ u := by
  rw [coe_stickyClock, max_eq_left h]

@[simp, grind =]
theorem stickyClock_zero_left (ℓ : ℝ≥0 → ℝ) (u : ℝ≥0) :
    stickyClock 0 ℓ u = u := by
  ext
  simp

theorem stickyClock_zero (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ} (h0 : ℓ 0 = 0) :
    stickyClock ρ ℓ 0 = 0 := by
  ext
  simp [h0]

/-- The sticky clock dominates real time: `u ≤ stickyClock ρ ℓ u`. -/
theorem le_stickyClock (ρ : ℝ≥0) (ℓ : ℝ≥0 → ℝ) (u : ℝ≥0) :
    u ≤ stickyClock ρ ℓ u := by
  rw [← NNReal.coe_le_coe, coe_stickyClock]
  have : 0 ≤ (ρ : ℝ) * max (ℓ u) 0 := by positivity
  linarith

/-- Monotonicity of `stickyClock` in the stickiness parameter `ρ`. -/
theorem stickyClock_mono_left {ρ₁ ρ₂ : ℝ≥0} (hρ : ρ₁ ≤ ρ₂) (ℓ : ℝ≥0 → ℝ) (u : ℝ≥0) :
    stickyClock ρ₁ ℓ u ≤ stickyClock ρ₂ ℓ u := by
  rw [← NNReal.coe_le_coe, coe_stickyClock, coe_stickyClock]
  gcongr

/-- For any nondecreasing trajectory `ℓ`, `stickyClock ρ ℓ` is strictly increasing on `ℝ≥0`. -/
theorem strictMono_stickyClock (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ} (hmono : Monotone ℓ) :
    StrictMono (stickyClock ρ ℓ) := fun u₁ u₂ hu ↦ by
  rw [← NNReal.coe_lt_coe, coe_stickyClock, coe_stickyClock]
  have hu' : (u₁ : ℝ) < (u₂ : ℝ) := hu
  have hm : max (ℓ u₁) 0 ≤ max (ℓ u₂) 0 := max_le_max_right 0 (hmono hu.le)
  have hρm : (ρ : ℝ) * max (ℓ u₁) 0 ≤ (ρ : ℝ) * max (ℓ u₂) 0 :=
    mul_le_mul_of_nonneg_left hm ρ.coe_nonneg
  linarith

theorem monotone_stickyClock (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ} (hmono : Monotone ℓ) :
    Monotone (stickyClock ρ ℓ) :=
  (strictMono_stickyClock ρ hmono).monotone

/-- Continuity of `ℓ` implies continuity of `stickyClock ρ ℓ`. -/
theorem continuous_stickyClock (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ} (hcont : Continuous ℓ) :
    Continuous (stickyClock ρ ℓ) := by
  refine Continuous.subtype_mk ?_ _
  exact NNReal.continuous_coe.add (continuous_const.mul (hcont.max continuous_const))

/-- Right-inverse clock $\gamma_\rho(t) = \sup\{u \ge 0 : A_\rho(u) \le t\}$ of
`PaperLib.ProbabilityTheory.stickyClock`. -/
noncomputable def stickyInvClock (ρ : ℝ≥0) (ℓ : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0 :=
  sSup {u : ℝ≥0 | stickyClock ρ ℓ u ≤ t}

theorem stickyInvClock_def (ρ : ℝ≥0) (ℓ : ℝ≥0 → ℝ) (t : ℝ≥0) :
    stickyInvClock ρ ℓ t = sSup {u : ℝ≥0 | stickyClock ρ ℓ u ≤ t} := by rfl

private lemma bddAbove_stickyClock_le (ρ : ℝ≥0) (ℓ : ℝ≥0 → ℝ) (t : ℝ≥0) :
    BddAbove {u : ℝ≥0 | stickyClock ρ ℓ u ≤ t} :=
  ⟨t, fun u hu ↦ (le_stickyClock ρ ℓ u).trans hu⟩

/-- The inverse sticky clock never exceeds physical time: `stickyInvClock ρ ℓ t ≤ t`. -/
theorem stickyInvClock_le (ρ : ℝ≥0) (ℓ : ℝ≥0 → ℝ) (t : ℝ≥0) :
    stickyInvClock ρ ℓ t ≤ t := by
  rw [stickyInvClock_def]
  rcases Set.eq_empty_or_nonempty {u : ℝ≥0 | stickyClock ρ ℓ u ≤ t} with hemp | hne
  · rw [hemp, csSup_empty]
    exact bot_le
  · exact csSup_le hne fun u hu ↦ (le_stickyClock ρ ℓ u).trans hu

@[simp, grind =]
theorem stickyInvClock_zero_right (ρ : ℝ≥0) (ℓ : ℝ≥0 → ℝ) :
    stickyInvClock ρ ℓ 0 = 0 :=
  nonpos_iff_eq_zero.mp (stickyInvClock_le ρ ℓ 0)

@[simp, grind =]
theorem stickyInvClock_zero_left (ℓ : ℝ≥0 → ℝ) (t : ℝ≥0) :
    stickyInvClock 0 ℓ t = t := by
  simp only [stickyInvClock_def, stickyClock_zero_left]
  exact csSup_Iic

/-- `stickyInvClock ρ ℓ` is monotone nondecreasing in `t` for any `ℓ : ℝ≥0 → ℝ`. -/
theorem monotone_stickyInvClock (ρ : ℝ≥0) (ℓ : ℝ≥0 → ℝ) :
    Monotone (stickyInvClock ρ ℓ) := fun t₁ t₂ ht ↦ by
  rw [stickyInvClock_def, stickyInvClock_def]
  rcases Set.eq_empty_or_nonempty {u : ℝ≥0 | stickyClock ρ ℓ u ≤ t₁} with hemp | hne
  · rw [hemp, csSup_empty]
    exact bot_le
  · exact csSup_le_csSup (bddAbove_stickyClock_le ρ ℓ t₂) hne fun u hu ↦ hu.trans ht

/-- Higher stickiness slows down the inverse clock: if `ρ₁ ≤ ρ₂`, then
`stickyInvClock ρ₂ ℓ t ≤ stickyInvClock ρ₁ ℓ t`. -/
theorem stickyInvClock_anti_left {ρ₁ ρ₂ : ℝ≥0} (hρ : ρ₁ ≤ ρ₂) (ℓ : ℝ≥0 → ℝ) (t : ℝ≥0) :
    stickyInvClock ρ₂ ℓ t ≤ stickyInvClock ρ₁ ℓ t := by
  rw [stickyInvClock_def, stickyInvClock_def]
  rcases Set.eq_empty_or_nonempty {u : ℝ≥0 | stickyClock ρ₂ ℓ u ≤ t} with hemp | hne
  · rw [hemp, csSup_empty]
    exact bot_le
  · exact csSup_le_csSup (bddAbove_stickyClock_le ρ₁ ℓ t) hne fun u hu ↦
      (stickyClock_mono_left hρ ℓ u).trans hu

/-- Left-inverse identity: when `ℓ` is monotone, `stickyInvClock ρ ℓ (stickyClock ρ ℓ u) = u`. -/
theorem stickyInvClock_stickyClock (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ} (hmono : Monotone ℓ) (u : ℝ≥0) :
    stickyInvClock ρ ℓ (stickyClock ρ ℓ u) = u := by
  rw [stickyInvClock_def]
  refine le_antisymm ?_ (le_csSup (bddAbove_stickyClock_le ρ ℓ _) le_rfl)
  exact csSup_le ⟨u, le_rfl⟩ fun v hv ↦ (strictMono_stickyClock ρ hmono).le_iff_le.mp hv

/-- Surjectivity of `stickyClock ρ ℓ` onto `ℝ≥0` when `ℓ 0 = 0` and `Continuous ℓ`. -/
theorem surjective_stickyClock (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ}
    (h0 : ℓ 0 = 0) (hcont : Continuous ℓ) :
    Function.Surjective (stickyClock ρ ℓ) := fun t ↦ by
  have hmem : t ∈ Icc (stickyClock ρ ℓ 0) (stickyClock ρ ℓ t) := by
    rw [stickyClock_zero ρ h0]
    exact ⟨bot_le, le_stickyClock ρ ℓ t⟩
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0) ≤ t)
    (continuous_stickyClock ρ hcont).continuousOn hmem
  exact ⟨u, hu⟩

/-- Right-inverse identity: for continuous monotone `ℓ` with `ℓ 0 = 0`,
`stickyClock ρ ℓ (stickyInvClock ρ ℓ t) = t`. -/
theorem stickyClock_stickyInvClock (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ}
    (h0 : ℓ 0 = 0) (hmono : Monotone ℓ) (hcont : Continuous ℓ) (t : ℝ≥0) :
    stickyClock ρ ℓ (stickyInvClock ρ ℓ t) = t := by
  obtain ⟨u, rfl⟩ := surjective_stickyClock ρ h0 hcont t
  rw [stickyInvClock_stickyClock ρ hmono u]

/-- Galois upper-bound equivalence: `stickyInvClock ρ ℓ t ≤ u ↔ t ≤ stickyClock ρ ℓ u`. -/
theorem stickyInvClock_le_iff (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ}
    (h0 : ℓ 0 = 0) (hmono : Monotone ℓ) (hcont : Continuous ℓ) (t u : ℝ≥0) :
    stickyInvClock ρ ℓ t ≤ u ↔ t ≤ stickyClock ρ ℓ u := by
  conv_lhs => rw [← (strictMono_stickyClock ρ hmono).le_iff_le]
  rw [stickyClock_stickyInvClock ρ h0 hmono hcont t]

/-- Galois lower-bound equivalence: `u ≤ stickyInvClock ρ ℓ t ↔ stickyClock ρ ℓ u ≤ t`. -/
theorem le_stickyInvClock_iff (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ}
    (h0 : ℓ 0 = 0) (hmono : Monotone ℓ) (hcont : Continuous ℓ) (u t : ℝ≥0) :
    u ≤ stickyInvClock ρ ℓ t ↔ stickyClock ρ ℓ u ≤ t := by
  conv_lhs => rw [← (strictMono_stickyClock ρ hmono).le_iff_le]
  rw [stickyClock_stickyInvClock ρ h0 hmono hcont t]

theorem lt_stickyInvClock_iff (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ}
    (h0 : ℓ 0 = 0) (hmono : Monotone ℓ) (hcont : Continuous ℓ) (u t : ℝ≥0) :
    u < stickyInvClock ρ ℓ t ↔ stickyClock ρ ℓ u < t := by
  rw [← not_le, ← not_le, stickyInvClock_le_iff ρ h0 hmono hcont]

theorem stickyInvClock_lt_iff (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ}
    (h0 : ℓ 0 = 0) (hmono : Monotone ℓ) (hcont : Continuous ℓ) (t u : ℝ≥0) :
    stickyInvClock ρ ℓ t < u ↔ t < stickyClock ρ ℓ u := by
  rw [← not_le, ← not_le, le_stickyInvClock_iff ρ h0 hmono hcont]

theorem stickyInvClock_pos_iff (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ}
    (h0 : ℓ 0 = 0) (hmono : Monotone ℓ) (hcont : Continuous ℓ) (t : ℝ≥0) :
    0 < stickyInvClock ρ ℓ t ↔ 0 < t := by
  rw [lt_stickyInvClock_iff ρ h0 hmono hcont, stickyClock_zero ρ h0]

/-- `stickyInvClock ρ ℓ` is $1$-Lipschitz (`LipschitzWith 1`) whenever `ℓ 0 = 0`, `Monotone ℓ`,
and `Continuous ℓ`. -/
theorem lipschitzWith_stickyInvClock (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ}
    (h0 : ℓ 0 = 0) (hmono : Monotone ℓ) (hcont : Continuous ℓ) :
    LipschitzWith 1 (stickyInvClock ρ ℓ) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [dist_comm, dist_comm t₁ t₂]
    exact this t₂ t₁ (le_of_not_ge hle)
  have hu : stickyInvClock ρ ℓ t₁ ≤ stickyInvClock ρ ℓ t₂ :=
    monotone_stickyInvClock ρ ℓ hle
  have ht₁ := stickyClock_stickyInvClock ρ h0 hmono hcont t₁
  have ht₂ := stickyClock_stickyInvClock ρ h0 hmono hcont t₂
  have hm : max (ℓ (stickyInvClock ρ ℓ t₁)) 0 ≤ max (ℓ (stickyInvClock ρ ℓ t₂)) 0 :=
    max_le_max_right 0 (hmono hu)
  have hρm : (ρ : ℝ) * max (ℓ (stickyInvClock ρ ℓ t₁)) 0 ≤
      (ρ : ℝ) * max (ℓ (stickyInvClock ρ ℓ t₂)) 0 :=
    mul_le_mul_of_nonneg_left hm ρ.coe_nonneg
  have hsub : (stickyInvClock ρ ℓ t₂ : ℝ) - (stickyInvClock ρ ℓ t₁ : ℝ) ≤ (t₂ : ℝ) - (t₁ : ℝ) := by
    have hc₁ : (t₁ : ℝ) = (stickyClock ρ ℓ (stickyInvClock ρ ℓ t₁) : ℝ) :=
      congrArg NNReal.toReal ht₁.symm
    have hc₂ : (t₂ : ℝ) = (stickyClock ρ ℓ (stickyInvClock ρ ℓ t₂) : ℝ) :=
      congrArg NNReal.toReal ht₂.symm
    rw [hc₁, hc₂, coe_stickyClock, coe_stickyClock]
    linarith
  rw [NNReal.coe_one, one_mul, NNReal.dist_eq, NNReal.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hu)),
    abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hle))]
  linarith

/-- Continuity of `stickyInvClock ρ ℓ` for continuous monotone `ℓ` with `ℓ 0 = 0`. -/
theorem continuous_stickyInvClock (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ}
    (h0 : ℓ 0 = 0) (hmono : Monotone ℓ) (hcont : Continuous ℓ) :
    Continuous (stickyInvClock ρ ℓ) :=
  (lipschitzWith_stickyInvClock ρ h0 hmono hcont).continuous

/-- Local-time positivity is preserved by the sticky inverse clock:
`0 < ℓ (stickyInvClock ρ ℓ T) ↔ 0 < ℓ T`. -/
theorem apply_stickyInvClock_pos_iff (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ}
    (h0 : ℓ 0 = 0) (hmono : Monotone ℓ) (hcont : Continuous ℓ) (T : ℝ≥0) :
    0 < ℓ (stickyInvClock ρ ℓ T) ↔ 0 < ℓ T := by
  refine ⟨fun h ↦ h.trans_le (hmono (stickyInvClock_le ρ ℓ T)), fun hT ↦ ?_⟩
  by_contra hle
  push Not at hle
  have h0_le : 0 ≤ ℓ (stickyInvClock ρ ℓ T) := by
    rw [← h0]
    exact hmono bot_le
  have heq0 : ℓ (stickyInvClock ρ ℓ T) = 0 := le_antisymm hle h0_le
  have hclk : stickyClock ρ ℓ (stickyInvClock ρ ℓ T) = stickyInvClock ρ ℓ T := by
    ext
    simp [heq0]
  have huT : stickyInvClock ρ ℓ T = T := by
    rw [← hclk, stickyClock_stickyInvClock ρ h0 hmono hcont T]
  rw [huT] at hle
  exact (not_lt_of_ge hle hT).elim

end StickyClock

/-! ### Section 2: Stopping-time property and filtration measurability -/

section StoppingTime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- For an `ℱ`-adapted continuous monotone process `L : ℝ≥0 → Ω → ℝ` starting at `0`, the random
time `ω ↦ (stickyInvClock ρ (L · ω) t : WithTop ℝ≥0)` is an `ℱ`-stopping time. -/
theorem isStoppingTime_stickyInvClock (ρ : ℝ≥0) {L : ℝ≥0 → Ω → ℝ}
    (hL : ∀ ω, L 0 ω = 0 ∧ Monotone (L · ω) ∧ Continuous (L · ω))
    (hadp : Adapted ℱ L) (t : ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ (stickyInvClock ρ (L · ω) t : WithTop ℝ≥0)) := fun u ↦ by
  have hset : {ω | (stickyInvClock ρ (L · ω) t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} =
      (fun ω ↦ (u : ℝ) + (ρ : ℝ) * max (L u ω) 0) ⁻¹' Ici (t : ℝ) := by
    ext ω
    rw [mem_ofPred_eq, WithTop.coe_le_coe,
      stickyInvClock_le_iff ρ (hL ω).1 (hL ω).2.1 (hL ω).2.2,
      ← NNReal.coe_le_coe, coe_stickyClock, mem_preimage, mem_Ici]
  rw [hset]
  exact (measurable_const.add
    (measurable_const.mul ((hadp u).max measurable_const))) measurableSet_Ici

/-- Under the hypotheses of `isStoppingTime_stickyInvClock`, `ω ↦ stickyInvClock ρ (L · ω) t` is
`ℱ t`-measurable. -/
theorem measurable_stickyInvClock_of_adapted (ρ : ℝ≥0) {L : ℝ≥0 → Ω → ℝ}
    (hL : ∀ ω, L 0 ω = 0 ∧ Monotone (L · ω) ∧ Continuous (L · ω))
    (hadp : Adapted ℱ L) (t : ℝ≥0) :
    Measurable[ℱ t] (fun ω ↦ stickyInvClock ρ (L · ω) t) := by
  refine measurable_of_Iic fun u ↦ ?_
  by_cases htu : t ≤ u
  · have huniv : (fun ω ↦ stickyInvClock ρ (L · ω) t) ⁻¹' Iic u = univ :=
      eq_univ_iff_forall.mpr fun ω ↦ (stickyInvClock_le ρ (L · ω) t).trans htu
    rw [huniv]
    exact @MeasurableSet.univ Ω (ℱ t)
  · have hut : u ≤ t := le_of_not_ge htu
    have hpre : (fun ω ↦ stickyInvClock ρ (L · ω) t) ⁻¹' Iic u =
        {ω | (stickyInvClock ρ (L · ω) t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} := by
      ext ω
      rw [mem_preimage, mem_Iic, mem_ofPred_eq, WithTop.coe_le_coe]
    rw [hpre]
    exact ℱ.mono hut _ (isStoppingTime_stickyInvClock ρ hL hadp t u)

/-- Combined stopping-time and horizon-bound statement for `stickyInvClock`. -/
theorem isStoppingTime_stickyInvClock_and_le (ρ : ℝ≥0) {L : ℝ≥0 → Ω → ℝ}
    (hL : ∀ ω, L 0 ω = 0 ∧ Monotone (L · ω) ∧ Continuous (L · ω))
    (hadp : Adapted ℱ L) (t : ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ (stickyInvClock ρ (L · ω) t : WithTop ℝ≥0)) ∧
      ∀ ω, (stickyInvClock ρ (L · ω) t : WithTop ℝ≥0) ≤ t :=
  ⟨isStoppingTime_stickyInvClock ρ hL hadp t,
    fun ω ↦ WithTop.coe_le_coe.mpr (stickyInvClock_le ρ (L · ω) t)⟩

end StoppingTime

/-! ### Section 3: Pathwise occupation-time decomposition -/

section OccupationTime

private noncomputable def stickyStieltjes (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ}
    (hmono : Monotone ℓ) (hcont : Continuous ℓ) : StieltjesFunction ℝ where
  toFun x := x + (ρ : ℝ) * ℓ x.toNNReal
  mono' _ _ hx := add_le_add hx
    (mul_le_mul_of_nonneg_left (hmono (Real.toNNReal_mono hx)) ρ.coe_nonneg)
  right_continuous' _ :=
    (continuous_id.add (continuous_const.mul (hcont.comp continuous_real_toNNReal))).continuousAt
      |>.continuousWithinAt

private noncomputable def localTimeStieltjes {ℓ : ℝ≥0 → ℝ}
    (hmono : Monotone ℓ) (hcont : Continuous ℓ) : StieltjesFunction ℝ where
  toFun x := ℓ x.toNNReal
  mono' _ _ hx := hmono (Real.toNNReal_mono hx)
  right_continuous' _ := (hcont.comp continuous_real_toNNReal).continuousAt.continuousWithinAt

private lemma map_coe_stickyInvClock_nnvolume_restrict_Ioc (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ}
    (h0 : ℓ 0 = 0) (hmono : Monotone ℓ) (hcont : Continuous ℓ) (t : ℝ≥0) :
    (nnvolume.restrict (Ioc 0 t)).map (fun s : ℝ≥0 ↦ (stickyInvClock ρ ℓ s : ℝ)) =
      (stickyStieltjes ρ hmono hcont).measure.restrict (Ioc 0 (stickyInvClock ρ ℓ t : ℝ)) := by
  let F := stickyStieltjes ρ hmono hcont
  let ut := stickyInvClock ρ ℓ t
  let φ : ℝ≥0 → ℝ := fun s ↦ (stickyInvClock ρ ℓ s : ℝ)
  have hφ_meas : Measurable φ :=
    NNReal.continuous_coe.measurable.comp (continuous_stickyInvClock ρ h0 hmono hcont).measurable
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have : IsFiniteMeasure ((nnvolume.restrict (Ioc 0 t)).map φ) :=
    Measure.isFiniteMeasure_map _ _
  have hF0 : F 0 = 0 := by change (0 : ℝ) + (ρ : ℝ) * ℓ (0 : ℝ).toNNReal = 0; simp [h0]
  have hF_coe : ∀ u : ℝ≥0, F (u : ℝ) = (stickyClock ρ ℓ u : ℝ) := fun u ↦ by
    change (u : ℝ) + (ρ : ℝ) * ℓ (u : ℝ).toNNReal = (stickyClock ρ ℓ u : ℝ)
    rw [Real.toNNReal_coe, coe_stickyClock_of_nonneg ρ (by rw [← h0]; exact hmono bot_le)]
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [Measure.map_apply hφ_meas measurableSet_Iic,
    Measure.restrict_apply (hφ_meas measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  by_cases ha0 : a ≤ 0
  · have hL : φ ⁻¹' Iic a ∩ Ioc 0 t = ∅ := eq_empty_iff_forall_notMem.mpr
      fun s ⟨hle, hs0, _⟩ ↦ by
        have hpos : 0 < stickyInvClock ρ ℓ s :=
          (stickyInvClock_pos_iff ρ h0 hmono hcont s).mpr hs0
        exact not_lt_of_ge (hle.trans ha0) (NNReal.coe_pos.mpr hpos)
    have hR : Iic a ∩ Ioc (0 : ℝ) (ut : ℝ) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x ⟨hle, hx0, _⟩ ↦ not_lt_of_ge (hle.trans ha0) hx0
    rw [hL, hR, measure_empty, measure_empty]
  · push Not at ha0
    by_cases haut : a ≤ (ut : ℝ)
    · let ann : ℝ≥0 := a.toNNReal
      have hann_coe : (ann : ℝ) = a := Real.coe_toNNReal a ha0.le
      have hann_le : ann ≤ ut := by rwa [← NNReal.coe_le_coe, hann_coe]
      have hclk_le : stickyClock ρ ℓ ann ≤ t :=
        (le_stickyInvClock_iff ρ h0 hmono hcont ann t).mp hann_le
      have hL : φ ⁻¹' Iic a ∩ Ioc 0 t = Ioc 0 (stickyClock ρ ℓ ann) := by
        ext s
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, φ]
        rw [← hann_coe, NNReal.coe_le_coe, stickyInvClock_le_iff ρ h0 hmono hcont]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hclk_le⟩⟩
      have hR : Iic a ∩ Ioc (0 : ℝ) (ut : ℝ) = Ioc 0 a := by
        ext x
        simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans haut⟩⟩
      rw [hL, hR, nnvolume_Ioc, tsub_zero, F.measure_Ioc, hF0, sub_zero, ← hann_coe, hF_coe,
        ENNReal.ofReal_coe_nnreal]
    · push Not at haut
      have hL : φ ⁻¹' Iic a ∩ Ioc 0 t = Ioc 0 t := inter_eq_right.mpr fun s hs ↦
        (NNReal.coe_le_coe.mpr (monotone_stickyInvClock ρ ℓ hs.2)).trans haut.le
      have hR : Iic a ∩ Ioc (0 : ℝ) (ut : ℝ) = Ioc 0 (ut : ℝ) :=
        inter_eq_right.mpr fun x hx ↦ hx.2.trans haut.le
      rw [hL, hR, nnvolume_Ioc, tsub_zero, F.measure_Ioc, hF0, sub_zero, hF_coe ut,
        stickyClock_stickyInvClock ρ h0 hmono hcont t, ENNReal.ofReal_coe_nnreal]

private lemma stickyStieltjes_measure_restrict_Ioc_eq (ρ : ℝ≥0) {ℓ : ℝ≥0 → ℝ}
    (h0 : ℓ 0 = 0) (hmono : Monotone ℓ) (hcont : Continuous ℓ) (u : ℝ≥0) :
    (stickyStieltjes ρ hmono hcont).measure.restrict (Ioc 0 (u : ℝ)) =
      volume.restrict (Ioc 0 (u : ℝ)) +
        (ρ : ℝ≥0∞) • (localTimeStieltjes hmono hcont).measure.restrict (Ioc 0 (u : ℝ)) := by
  let F := stickyStieltjes ρ hmono hcont
  let Fℓ := localTimeStieltjes hmono hcont
  have : IsFiniteMeasure (F.measure.restrict (Ioc 0 (u : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ, F.measure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Ioc 0 (u : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ((ρ : ℝ≥0∞) • Fℓ.measure.restrict (Ioc 0 (u : ℝ))) :=
    ⟨by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Fℓ.measure_Ioc]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top⟩
  have hF0 : F 0 = 0 := by change (0 : ℝ) + (ρ : ℝ) * ℓ (0 : ℝ).toNNReal = 0; simp [h0]
  have hFℓ0 : Fℓ 0 = 0 := by change ℓ (0 : ℝ).toNNReal = 0; simp [h0]
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [add_apply, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  by_cases ha0 : a ≤ 0
  · have hE : Iic a ∩ Ioc (0 : ℝ) (u : ℝ) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x ⟨hle, hx0, _⟩ ↦ not_lt_of_ge (hle.trans ha0) hx0
    simp [hE]
  · push Not at ha0
    let b : ℝ := min a (u : ℝ)
    have hb_pos : 0 ≤ b := le_min ha0.le u.coe_nonneg
    have hI : Iic a ∩ Ioc (0 : ℝ) (u : ℝ) = Ioc 0 b := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, b, le_min_iff]
      tauto
    have hℓb : 0 ≤ ℓ b.toNNReal := by rw [← h0]; exact hmono bot_le
    rw [hI, F.measure_Ioc, Real.volume_Ioc, Fℓ.measure_Ioc, hF0, hFℓ0, sub_zero, sub_zero, sub_zero]
    change ENNReal.ofReal (b + (ρ : ℝ) * ℓ b.toNNReal) =
      ENNReal.ofReal b + (ρ : ℝ≥0∞) * ENNReal.ofReal (ℓ b.toNNReal)
    rw [ENNReal.ofReal_add hb_pos (mul_nonneg ρ.coe_nonneg hℓb),
      ENNReal.ofReal_mul ρ.coe_nonneg, ENNReal.ofReal_coe_nnreal]

private lemma localTimeStieltjes_measure_compl_eq_zero {z : ℝ≥0 → ℝ} (hz : Continuous z)
    {ζ : ℝ} {ℓ : ℝ≥0 → ℝ} (hmono : Monotone ℓ) (hcont : Continuous ℓ)
    (hsupp : ∀ a b : ℝ≥0, a ≤ b → (∀ u ∈ Icc a b, z u ≠ ζ) → ℓ b = ℓ a) :
    (localTimeStieltjes hmono hcont).measure ({x : ℝ | z x.toNNReal ≠ ζ} ∩ Ioi 0) = 0 := by
  let Fℓ := localTimeStieltjes hmono hcont
  let s : Set ℝ := {x : ℝ | z x.toNNReal ≠ ζ} ∩ Ioi 0
  have hs_open : IsOpen s :=
    (isOpen_compl_singleton.preimage (hz.comp continuous_real_toNNReal)).inter isOpen_Ioi
  refine measure_null_of_locally_null s fun x hx ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hs_open x hx
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hr_lt : r < δ := half_lt_self hδ
  have hsub_s : Icc (x - r) (x + r) ⊆ s := fun y hy ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hxr_pos : 0 < x - r := (hsub_s ⟨le_rfl, by linarith⟩).2
  have hflat : Fℓ (x + r) = Fℓ (x - r) := by
    change ℓ (x + r).toNNReal = ℓ (x - r).toNNReal
    refine hsupp (x - r).toNNReal (x + r).toNNReal (Real.toNNReal_mono (by linarith)) fun u hu ↦ ?_
    have hu_mem : (u : ℝ) ∈ Icc (x - r) (x + r) :=
      ⟨(Real.coe_toNNReal (x - r) hxr_pos.le) ▸ NNReal.coe_le_coe.mpr hu.1,
        (Real.coe_toNNReal (x + r) (by linarith)) ▸ NNReal.coe_le_coe.mpr hu.2⟩
    simpa [Real.toNNReal_coe] using (hsub_s hu_mem).1
  have hmeas0 : Fℓ.measure (Ioo (x - r) (x + r)) = 0 :=
    measure_mono_null Ioo_subset_Ioc_self
      (by rw [Fℓ.measure_Ioc, hflat, sub_self, ENNReal.ofReal_zero])
  have hx1 : x - r < x := by linarith
  have hx2 : x < x + r := by linarith
  exact ⟨s ∩ Ioo (x - r) (x + r), inter_mem_nhdsWithin s (Ioo_mem_nhds hx1 hx2),
    measure_mono_null inter_subset_right hmeas0⟩

/-- **Pathwise occupation-time identity off the sticky threshold**: if `z` spends zero Lebesgue
time at `ζ` on `(0, stickyInvClock ρ ℓ t]` and `ℓ` is constant on excursions of `z` away from `ζ`,
then the Lebesgue occupation time of `s ↦ z (stickyInvClock ρ ℓ s)` away from `ζ` on `(0, t]`
equals `(stickyInvClock ρ ℓ t : ℝ)`. -/
theorem setIntegral_Ioc_indicator_compl_stickyInvClock
    {z : ℝ≥0 → ℝ} (hz : Continuous z) (ζ : ℝ) (ρ : ℝ≥0)
    {ℓ : ℝ≥0 → ℝ} (h0 : ℓ 0 = 0) (hmono : Monotone ℓ) (hcont : Continuous ℓ) (t : ℝ≥0)
    (hnull : (nnvolume.restrict (Ioc 0 (stickyInvClock ρ ℓ t))) {u | z u = ζ} = 0)
    (hsupp : ∀ a b : ℝ≥0, a ≤ b → (∀ u ∈ Icc a b, z u ≠ ζ) → ℓ b = ℓ a) :
    ∫ s in Ioc 0 t, ({ζ}ᶜ : Set ℝ).indicator (1 : ℝ → ℝ) (z (stickyInvClock ρ ℓ s)) ∂nnvolume =
      (stickyInvClock ρ ℓ t : ℝ) := by
  let ut := stickyInvClock ρ ℓ t
  let φ : ℝ≥0 → ℝ := fun s ↦ (stickyInvClock ρ ℓ s : ℝ)
  let W : Set ℝ := {x : ℝ | z x.toNNReal ≠ ζ}
  have hW_meas : MeasurableSet W :=
    measurableSet_singleton ζ |>.compl.preimage (hz.comp continuous_real_toNNReal).measurable
  have hφ_meas : Measurable φ :=
    NNReal.continuous_coe.measurable.comp (continuous_stickyInvClock ρ h0 hmono hcont).measurable
  have hind_eq : (fun s : ℝ≥0 ↦ ({ζ}ᶜ : Set ℝ).indicator (1 : ℝ → ℝ) (z (stickyInvClock ρ ℓ s))) =
      fun s ↦ W.indicator (1 : ℝ → ℝ) (φ s) := by
    ext s
    simp [W, φ, Set.indicator_apply, mem_compl_iff]
  have hmap_int : ∫ s in Ioc 0 t, W.indicator (1 : ℝ → ℝ) (φ s) ∂nnvolume =
      ∫ x, W.indicator (1 : ℝ → ℝ) x
        ∂((stickyStieltjes ρ hmono hcont).measure.restrict (Ioc 0 (ut : ℝ))) := by
    rw [← map_coe_stickyInvClock_nnvolume_restrict_Ioc ρ h0 hmono hcont t]
    exact (integral_map hφ_meas.aemeasurable
      (measurable_const.indicator hW_meas).aestronglyMeasurable).symm
  rw [hind_eq, hmap_int, stickyStieltjes_measure_restrict_Ioc_eq ρ h0 hmono hcont ut]
  have hFℓ_zero : ((localTimeStieltjes hmono hcont).measure.restrict (Ioc 0 (ut : ℝ))) W = 0 := by
    rw [Measure.restrict_apply hW_meas]
    have hsub_W : W ∩ Ioc 0 (ut : ℝ) ⊆ W ∩ Ioi 0 := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
    exact measure_mono_null hsub_W (localTimeStieltjes_measure_compl_eq_zero hz hmono hcont hsupp)
  have hvol_compl : (volume.restrict (Ioc 0 (ut : ℝ))) Wᶜ = 0 := by
    rw [Measure.restrict_apply hW_meas.compl]
    have himg : Wᶜ ∩ Ioc 0 (ut : ℝ) = ((↑) : ℝ≥0 → ℝ) '' ({u | z u = ζ} ∩ Ioc 0 ut) := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_not, mem_Ioc, mem_image, W]
      refine ⟨fun ⟨hzx, hx0, hxut⟩ ↦ ⟨x.toNNReal, ⟨hzx, Real.toNNReal_pos.mpr hx0,
        (Real.toNNReal_le_iff_le_coe).mpr hxut⟩, Real.coe_toNNReal x hx0.le⟩, ?_⟩
      rintro ⟨u, ⟨hzu, hu0, huut⟩, rfl⟩
      simpa [Real.toNNReal_coe] using ⟨hzu, hu0, huut⟩
    have hm_z : MeasurableSet {u : ℝ≥0 | z u = ζ} :=
      (measurableSet_singleton ζ).preimage hz.measurable
    rw [himg, ← nnvolume_apply, ← Measure.restrict_apply hm_z]
    exact hnull
  have hvol_W : (volume.restrict (Ioc 0 (ut : ℝ))) W = (ut : ℝ≥0∞) := by
    have huniv : (volume.restrict (Ioc 0 (ut : ℝ))) univ = (ut : ℝ≥0∞) := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal]
    have hadd := measure_add_measure_compl (μ := volume.restrict (Ioc 0 (ut : ℝ))) hW_meas
    rwa [hvol_compl, add_zero, huniv] at hadd
  rw [integral_indicator_one hW_meas, Measure.real, add_apply, smul_apply,
    smul_eq_mul, hvol_W, hFℓ_zero, mul_zero, add_zero, ENNReal.coe_toReal]

/-- **Pathwise occupation-time identity at the sticky threshold**: under the hypotheses of
`setIntegral_Ioc_indicator_compl_stickyInvClock`, the Lebesgue occupation time of
`s ↦ z (stickyInvClock ρ ℓ s)` at `ζ` on `(0, t]` equals `(ρ : ℝ) * ℓ (stickyInvClock ρ ℓ t)`. -/
theorem setIntegral_Ioc_indicator_singleton_stickyInvClock
    {z : ℝ≥0 → ℝ} (hz : Continuous z) (ζ : ℝ) (ρ : ℝ≥0)
    {ℓ : ℝ≥0 → ℝ} (h0 : ℓ 0 = 0) (hmono : Monotone ℓ) (hcont : Continuous ℓ) (t : ℝ≥0)
    (hnull : (nnvolume.restrict (Ioc 0 (stickyInvClock ρ ℓ t))) {u | z u = ζ} = 0)
    (hsupp : ∀ a b : ℝ≥0, a ≤ b → (∀ u ∈ Icc a b, z u ≠ ζ) → ℓ b = ℓ a) :
    ∫ s in Ioc 0 t, ({ζ} : Set ℝ).indicator (1 : ℝ → ℝ) (z (stickyInvClock ρ ℓ s)) ∂nnvolume =
      (ρ : ℝ) * ℓ (stickyInvClock ρ ℓ t) := by
  let f₁ : ℝ≥0 → ℝ := fun s ↦ ({ζ}ᶜ : Set ℝ).indicator (1 : ℝ → ℝ) (z (stickyInvClock ρ ℓ s))
  let f₂ : ℝ≥0 → ℝ := fun s ↦ ({ζ} : Set ℝ).indicator (1 : ℝ → ℝ) (z (stickyInvClock ρ ℓ s))
  have hz_meas : Measurable (fun s ↦ z (stickyInvClock ρ ℓ s)) :=
    hz.measurable.comp (continuous_stickyInvClock ρ h0 hmono hcont).measurable
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hf₁_int : IntegrableOn f₁ (Ioc 0 t) nnvolume :=
    Integrable.mono' (integrable_const (1 : ℝ))
      ((measurable_const.indicator (measurableSet_singleton ζ).compl).comp hz_meas
        |>.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by by_cases hs : z (stickyInvClock ρ ℓ s) = ζ <;> simp [f₁, hs])
  have hf₂_int : IntegrableOn f₂ (Ioc 0 t) nnvolume :=
    Integrable.mono' (integrable_const (1 : ℝ))
      ((measurable_const.indicator (measurableSet_singleton ζ)).comp hz_meas
        |>.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by by_cases hs : z (stickyInvClock ρ ℓ s) = ζ <;> simp [f₂, hs])
  have hsum_fn : f₁ + f₂ = fun _ ↦ (1 : ℝ) := by
    ext s; by_cases hs : z (stickyInvClock ρ ℓ s) = ζ <;> simp [f₁, f₂, hs]
  have htot : ∫ s in Ioc 0 t, (f₁ s + f₂ s) ∂nnvolume = (t : ℝ) := by
    change ∫ s in Ioc 0 t, (f₁ + f₂) s ∂nnvolume = (t : ℝ)
    rw [hsum_fn, setIntegral_const, smul_eq_mul, mul_one, Measure.real, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal]
  rw [integral_add hf₁_int hf₂_int] at htot
  have h1 := setIntegral_Ioc_indicator_compl_stickyInvClock hz ζ ρ h0 hmono hcont t hnull hsupp
  change ∫ s in Ioc 0 t, f₁ s ∂nnvolume = (stickyInvClock ρ ℓ t : ℝ) at h1
  have ht_eq : (t : ℝ) = (stickyInvClock ρ ℓ t : ℝ) + (ρ : ℝ) * ℓ (stickyInvClock ρ ℓ t) := by
    have hc := congrArg NNReal.toReal (stickyClock_stickyInvClock ρ h0 hmono hcont t).symm
    rwa [coe_stickyClock_of_nonneg ρ (by rw [← h0]; exact hmono bot_le)] at hc
  change ∫ s in Ioc 0 t, f₂ s ∂nnvolume = (ρ : ℝ) * ℓ (stickyInvClock ρ ℓ t)
  linarith

/-- Combined pathwise occupation-time decomposition away from and at the sticky threshold `ζ`. -/
theorem stickyInvClock_occupation_identities
    {z : ℝ≥0 → ℝ} (hz : Continuous z) (ζ : ℝ) (ρ : ℝ≥0)
    {ℓ : ℝ≥0 → ℝ} (h0 : ℓ 0 = 0) (hmono : Monotone ℓ) (hcont : Continuous ℓ) (t : ℝ≥0)
    (hnull : (nnvolume.restrict (Ioc 0 (stickyInvClock ρ ℓ t))) {u | z u = ζ} = 0)
    (hsupp : ∀ a b : ℝ≥0, a ≤ b → (∀ u ∈ Icc a b, z u ≠ ζ) → ℓ b = ℓ a) :
    ∫ s in Ioc 0 t, ({ζ}ᶜ : Set ℝ).indicator (1 : ℝ → ℝ) (z (stickyInvClock ρ ℓ s)) ∂nnvolume =
        (stickyInvClock ρ ℓ t : ℝ) ∧
      ∫ s in Ioc 0 t, ({ζ} : Set ℝ).indicator (1 : ℝ → ℝ) (z (stickyInvClock ρ ℓ s)) ∂nnvolume =
        (ρ : ℝ) * ℓ (stickyInvClock ρ ℓ t) :=
  ⟨setIntegral_Ioc_indicator_compl_stickyInvClock hz ζ ρ h0 hmono hcont t hnull hsupp,
    setIntegral_Ioc_indicator_singleton_stickyInvClock hz ζ ρ h0 hmono hcont t hnull hsupp⟩

end OccupationTime

/-! ### Section 4: Volkonskii speed-measure atom decomposition -/

section VolkonskiiAtom

/-- Volkonskii occupation-time clock `speedClock J m L u = (∫⁻ y in J, ofReal (L y u) ∂m).toNNReal`
associated with a state set `J`, speed measure `m`, and local-time kernel `L : ℝ → ℝ≥0 → ℝ`. -/
noncomputable def speedClock (J : Set ℝ) (m : Measure ℝ) (L : ℝ → ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ≥0 :=
  (∫⁻ y in J, ENNReal.ofReal (L y u) ∂m).toNNReal

theorem speedClock_def (J : Set ℝ) (m : Measure ℝ) (L : ℝ → ℝ≥0 → ℝ) (u : ℝ≥0) :
    speedClock J m L u = (∫⁻ y in J, ENNReal.ofReal (L y u) ∂m).toNNReal := by rfl

@[simp, grind =]
theorem speedClock_apply (J : Set ℝ) (m : Measure ℝ) (L : ℝ → ℝ≥0 → ℝ) (u : ℝ≥0) :
    (speedClock J m L u : ℝ) = (∫⁻ y in J, ENNReal.ofReal (L y u) ∂m).toReal := by rfl

theorem speedClock_zero (J : Set ℝ) (m : Measure ℝ) {L : ℝ → ℝ≥0 → ℝ} (hL0 : ∀ y, L y 0 = 0) :
    speedClock J m L 0 = 0 := by
  simp [speedClock_def, hL0]

/-- **Volkonskii additive-functional atom identity**: if `ζ ∈ J` is an atom of `m` of mass `ρ` and
`mZ = m.restrict ({ζ}ᶜ)`, then for any left-inverse `γZ` of `AZ`, the full Volkonskii clock `AX`
factors as `stickyClock ρ (fun v ↦ L ζ (γZ v)) (AZ u)`. -/
theorem volkonskii_atom_clock_eq
    {J : Set ℝ} (hJ : MeasurableSet J) {ζ : ℝ} (hζ : ζ ∈ J)
    {m : Measure ℝ} {ρ : ℝ≥0} (hmζ : m {ζ} = ENNReal.ofReal (ρ : ℝ))
    {L : ℝ → ℝ≥0 → ℝ} (hL0 : ∀ y, L y 0 = 0) (hL_mono : ∀ y, Monotone (L y))
    (hfin : ∀ u, ∫⁻ y in J, ENNReal.ofReal (L y u) ∂m < ⊤)
    {γZ : ℝ≥0 → ℝ≥0}
    (hγZ_left : ∀ u,
      γZ ((∫⁻ y in J, ENNReal.ofReal (L y u) ∂(m.restrict ({ζ}ᶜ))).toNNReal) = u)
    (u : ℝ≥0) :
    (∫⁻ y in J, ENNReal.ofReal (L y u) ∂m).toNNReal =
      stickyClock ρ (fun v ↦ L ζ (γZ v))
        ((∫⁻ y in J, ENNReal.ofReal (L y u) ∂(m.restrict ({ζ}ᶜ))).toNNReal) := by
  let f : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (L y u)
  have hsplit : ∫⁻ y in J, f y ∂m =
      ∫⁻ y in J, f y ∂(m.restrict ({ζ}ᶜ)) + ∫⁻ y in {ζ}, f y ∂(m.restrict J) := by
    have hadd := (lintegral_add_compl (μ := m.restrict J) f (measurableSet_singleton ζ)).symm
    rwa [add_comm, Measure.restrict_restrict (measurableSet_singleton ζ).compl,
      inter_comm, ← Measure.restrict_restrict hJ] at hadd
  have hsing : ∫⁻ y in {ζ}, f y ∂(m.restrict J) = ENNReal.ofReal ((ρ : ℝ) * L ζ u) := by
    have hinter : {ζ} ∩ J = {ζ} := inter_eq_left.mpr (singleton_subset_iff.mpr hζ)
    rw [Measure.restrict_restrict (measurableSet_singleton ζ), hinter, lintegral_singleton, hmζ,
      mul_comm, ← ENNReal.ofReal_mul ρ.coe_nonneg]
  have hLζ_nn : 0 ≤ L ζ u := by rw [← hL0 ζ]; exact hL_mono ζ bot_le
  have hZ_lt : ∫⁻ y in J, f y ∂(m.restrict ({ζ}ᶜ)) < ⊤ :=
    lt_of_le_of_lt (by rw [hsplit]; exact le_self_add) (hfin u)
  ext
  rw [coe_stickyClock, hγZ_left u, max_eq_left hLζ_nn]
  change (∫⁻ y in J, f y ∂m).toReal =
    (∫⁻ y in J, f y ∂(m.restrict ({ζ}ᶜ))).toReal + (ρ : ℝ) * L ζ u
  rw [hsplit, hsing, ENNReal.toReal_add hZ_lt.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg ρ.coe_nonneg hLζ_nn)]

/-- **Volkonskii inverse-clock factorization**: under the hypotheses of `volkonskii_atom_clock_eq`,
if `AX` and `AZ` are strictly increasing with continuous two-sided inverses `γX` and `γZ`, then
`γX t = γZ (stickyInvClock ρ (fun v ↦ L ζ (γZ v)) t)` for all `t : ℝ≥0`. -/
theorem volkonskii_atom_invClock_eq
    {J : Set ℝ} (hJ : MeasurableSet J) {ζ : ℝ} (hζ : ζ ∈ J)
    {m : Measure ℝ} {ρ : ℝ≥0} (hmζ : m {ζ} = ENNReal.ofReal (ρ : ℝ))
    {L : ℝ → ℝ≥0 → ℝ} (hL0 : ∀ y, L y 0 = 0) (hL_mono : ∀ y, Monotone (L y))
    (hL_cont : Continuous (L ζ)) (hfin : ∀ u, ∫⁻ y in J, ENNReal.ofReal (L y u) ∂m < ⊤)
    (hAX_mono : StrictMono (fun u ↦ (∫⁻ y in J, ENNReal.ofReal (L y u) ∂m).toNNReal))
    (hAZ_mono : StrictMono
      (fun u ↦ (∫⁻ y in J, ENNReal.ofReal (L y u) ∂(m.restrict ({ζ}ᶜ))).toNNReal))
    {γX γZ : ℝ≥0 → ℝ≥0}
    (hγX_right : ∀ t, (∫⁻ y in J, ENNReal.ofReal (L y (γX t)) ∂m).toNNReal = t)
    (hγZ_left : ∀ u,
      γZ ((∫⁻ y in J, ENNReal.ofReal (L y u) ∂(m.restrict ({ζ}ᶜ))).toNNReal) = u)
    (hγZ_right : ∀ t,
      (∫⁻ y in J, ENNReal.ofReal (L y (γZ t)) ∂(m.restrict ({ζ}ᶜ))).toNNReal = t)
    (hγZ_cont : Continuous γZ) (t : ℝ≥0) :
    γX t = γZ (stickyInvClock ρ (fun v ↦ L ζ (γZ v)) t) := by
  let ℓZ : ℝ≥0 → ℝ := fun v ↦ L ζ (γZ v)
  have hAZ0 : (∫⁻ y in J, ENNReal.ofReal (L y 0) ∂(m.restrict ({ζ}ᶜ))).toNNReal = 0 := by
    simp [hL0]
  have hγZ0 : γZ 0 = 0 := by simpa only [hAZ0] using hγZ_left 0
  have hℓZ0 : ℓZ 0 = 0 := by simp [ℓZ, hγZ0, hL0]
  have hγZ_mono : Monotone γZ := fun v₁ v₂ hv ↦ by
    rw [← hAZ_mono.le_iff_le, hγZ_right v₁, hγZ_right v₂]; exact hv
  refine hAX_mono.injective ?_
  rw [hγX_right t,
    volkonskii_atom_clock_eq hJ hζ hmζ hL0 hL_mono hfin hγZ_left (γZ (stickyInvClock ρ ℓZ t)),
    hγZ_right (stickyInvClock ρ ℓZ t),
    stickyClock_stickyInvClock ρ hℓZ0 ((hL_mono ζ).comp hγZ_mono) (hL_cont.comp hγZ_cont) t]

/-- **Volkonskii speed-measure atom time-change theorem**: given any trajectory `w : ℝ≥0 → ℝ` and
strictly increasing Volkonskii clocks `AX` and `AZ` on `ℝ≥0` with continuous inverses `γX` and `γZ`,
`AX u = stickyClock ρ (fun v ↦ L ζ (γZ v)) (AZ u)` and
`w (γX t) = w (γZ (stickyInvClock ρ (fun v ↦ L ζ (γZ v)) t))` for all `u, t : ℝ≥0`. -/
theorem volkonskii_atom_timeChange_eq
    (w : ℝ≥0 → ℝ) {J : Set ℝ} (hJ : MeasurableSet J) {ζ : ℝ} (hζ : ζ ∈ J)
    {m : Measure ℝ} {ρ : ℝ≥0} (hmζ : m {ζ} = ENNReal.ofReal (ρ : ℝ))
    {L : ℝ → ℝ≥0 → ℝ} (hL0 : ∀ y, L y 0 = 0) (hL_mono : ∀ y, Monotone (L y))
    (hL_cont : Continuous (L ζ)) (hfin : ∀ u, ∫⁻ y in J, ENNReal.ofReal (L y u) ∂m < ⊤)
    (hAX_mono : StrictMono (fun u ↦ (∫⁻ y in J, ENNReal.ofReal (L y u) ∂m).toNNReal))
    (hAZ_mono : StrictMono
      (fun u ↦ (∫⁻ y in J, ENNReal.ofReal (L y u) ∂(m.restrict ({ζ}ᶜ))).toNNReal))
    {γX γZ : ℝ≥0 → ℝ≥0}
    (hγX_right : ∀ t, (∫⁻ y in J, ENNReal.ofReal (L y (γX t)) ∂m).toNNReal = t)
    (hγZ_left : ∀ u,
      γZ ((∫⁻ y in J, ENNReal.ofReal (L y u) ∂(m.restrict ({ζ}ᶜ))).toNNReal) = u)
    (hγZ_right : ∀ t,
      (∫⁻ y in J, ENNReal.ofReal (L y (γZ t)) ∂(m.restrict ({ζ}ᶜ))).toNNReal = t)
    (hγZ_cont : Continuous γZ) :
    (∀ u, (∫⁻ y in J, ENNReal.ofReal (L y u) ∂m).toNNReal =
      stickyClock ρ (fun v ↦ L ζ (γZ v))
        ((∫⁻ y in J, ENNReal.ofReal (L y u) ∂(m.restrict ({ζ}ᶜ))).toNNReal)) ∧
    ∀ t, w (γX t) = w (γZ (stickyInvClock ρ (fun v ↦ L ζ (γZ v)) t)) :=
  ⟨volkonskii_atom_clock_eq hJ hζ hmζ hL0 hL_mono hfin hγZ_left, fun t ↦
    congrArg w (volkonskii_atom_invClock_eq hJ hζ hmζ hL0 hL_mono hL_cont hfin
      hAX_mono hAZ_mono hγX_right hγZ_left hγZ_right hγZ_cont t)⟩

private lemma surjective_of_zero_of_tendsto_atTop {A : ℝ≥0 → ℝ≥0}
    (h0 : A 0 = 0) (hcont : Continuous A) (htop : Tendsto A atTop atTop) :
    Function.Surjective A := fun t ↦ by
  obtain ⟨M, hM⟩ := (htop.eventually_ge_atTop t).exists
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (zero_le : 0 ≤ M) hcont.continuousOn
    ⟨by rw [h0]; exact zero_le, hM⟩
  exact ⟨u, hu⟩

/-- Automatic existence of continuous two-sided inverses `γX, γZ : ℝ≥0 → ℝ≥0` from continuity,
strict monotonicity, and unboundedness (`Tendsto · atTop atTop`) of `speedClock J m L` and
`speedClock J (m.restrict ({ζ}ᶜ)) L`. -/
theorem exists_continuous_inv_volkonskii_atom
    (w : ℝ≥0 → ℝ) {J : Set ℝ} (hJ : MeasurableSet J) {ζ : ℝ} (hζ : ζ ∈ J)
    {m : Measure ℝ} {ρ : ℝ≥0} (hmζ : m {ζ} = ENNReal.ofReal (ρ : ℝ))
    {L : ℝ → ℝ≥0 → ℝ} (hL0 : ∀ y, L y 0 = 0) (hL_mono : ∀ y, Monotone (L y))
    (hL_cont : Continuous (L ζ)) (hfin : ∀ u, ∫⁻ y in J, ENNReal.ofReal (L y u) ∂m < ⊤)
    (hAX_cont : Continuous (speedClock J m L))
    (hAX_mono : StrictMono (speedClock J m L))
    (hAX_top : Tendsto (speedClock J m L) atTop atTop)
    (hAZ_cont : Continuous (speedClock J (m.restrict ({ζ}ᶜ)) L))
    (hAZ_mono : StrictMono (speedClock J (m.restrict ({ζ}ᶜ)) L))
    (hAZ_top : Tendsto (speedClock J (m.restrict ({ζ}ᶜ)) L) atTop atTop) :
    ∃ γX γZ : ℝ≥0 → ℝ≥0,
      Continuous γX ∧ Continuous γZ ∧
      Function.LeftInverse γX (speedClock J m L) ∧
      Function.RightInverse γX (speedClock J m L) ∧
      Function.LeftInverse γZ (speedClock J (m.restrict ({ζ}ᶜ)) L) ∧
      Function.RightInverse γZ (speedClock J (m.restrict ({ζ}ᶜ)) L) ∧
      (∀ u, speedClock J m L u =
        stickyClock ρ (fun v ↦ L ζ (γZ v)) (speedClock J (m.restrict ({ζ}ᶜ)) L u)) ∧
      ∀ t, w (γX t) = w (γZ (stickyInvClock ρ (fun v ↦ L ζ (γZ v)) t)) := by
  let eX := hAX_mono.orderIsoOfSurjective (speedClock J m L)
    (surjective_of_zero_of_tendsto_atTop (speedClock_zero J m hL0) hAX_cont hAX_top)
  let eZ := hAZ_mono.orderIsoOfSurjective (speedClock J (m.restrict ({ζ}ᶜ)) L)
    (surjective_of_zero_of_tendsto_atTop (speedClock_zero J _ hL0) hAZ_cont hAZ_top)
  refine ⟨eX.symm, eZ.symm, eX.symm.continuous, eZ.symm.continuous,
    eX.left_inv, eX.right_inv, eZ.left_inv, eZ.right_inv, ?_⟩
  exact volkonskii_atom_timeChange_eq w hJ hζ hmζ hL0 hL_mono hL_cont hfin
    hAX_mono hAZ_mono eX.right_inv eZ.left_inv eZ.right_inv eZ.symm.continuous

end VolkonskiiAtom

end PaperLib.ProbabilityTheory
