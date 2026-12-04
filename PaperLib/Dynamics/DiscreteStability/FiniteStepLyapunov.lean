module

public import PaperLib.Analysis.ODE.IssLyapunov
public import PaperLib.Dynamics.DiscreteStability.InputStateStability

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Step Lyapunov Functions, Control Lyapunov Functions, and Comparison Helpers

Reusable discrete-time finite-step stability theory on real normed spaces, supporting both
autonomous and controlled discrete-time nonlinear systems:

1. **Comparison-function lattice, linear interpolation, weak-triangle splitting, and uniform
   continuity moduli (`namespace ODE`)**: finite maxima and sums of class $\mathcal{K}$ /
   $\mathcal{K}_\infty$ functions, contraction iteration to `0`, piecewise-linear continuous-time
   interpolation `ODE.linearInterpKL` yielding `ODE.IsClassKL` estimates from discrete contraction
   iterates, weak-triangle $\mathcal{K}_\infty$ splitting `ODE.exists_weakTriangle_classKInf`, and
   the integral continuity modulus `ODE.compactModulus` on compact sets.
2. **Block feedback rollouts, finite-step CLFs, and stability (`namespace Dynamics`)**:
   $\mathcal{K}$-boundedness (`Dynamics.IsKBounded`), $M$-step block feedback trajectories
   (`Dynamics.blockFeedbackAnchor`, `Dynamics.blockFeedbackInput`, `Dynamics.blockFeedbackState`),
   finite-step feedback admissibility (`Dynamics.IsFiniteStepFeedbackAdmissible`), asymptotic
   stabilization (`Dynamics.IsFiniteStepStabilizing`), finite-step control Lyapunov functions
   (`Dynamics.IsFiniteStepControlLyapunov`) implying stabilization, and the constructive converse
   finite-step Lyapunov theorem (`Dynamics.converse_finiteStepLyapunov`).
3. **Non-vacuity and sharpness witnesses**: a planar linear oscillator contracting in two steps
   ($A^2 = 0.94 I_2$) whose one-step Lyapunov difference expands along a coordinate axis.

## Main declarations

- `ODE.IsClassK.max`, `ODE.IsClassKInf.max`, `ODE.IsClassKInf.max_isClassK`,
  `ODE.IsClassK.sum_finset`, `ODE.IsClassKInf.sum_finset`, `ODE.IsClassK.comp_isClassKInf`,
  `ODE.IsClassK.tendsto_iterate_zero`, `ODE.linearInterpKL`, `ODE.isClassKL_linearInterpKL`,
  `ODE.isClassKL_linearInterp_iterate`, `ODE.exists_weakTriangle_classKInf`,
  `ODE.compactModulus`, `ODE.isClassKInf_compactModulus`, `ODE.abs_sub_le_compactModulus`.
- `Dynamics.IsKBounded`, `Dynamics.blockFeedbackAnchor`, `Dynamics.blockFeedbackInput`,
  `Dynamics.blockFeedbackState`, `Dynamics.IsFiniteStepFeedbackAdmissible`,
  `Dynamics.IsFiniteStepStabilizing`, `Dynamics.IsFiniteStepControlLyapunov`,
  `Dynamics.isFiniteStepStabilizing_of_isFiniteStepControlLyapunov`,
  `Dynamics.IsFiniteStepLyapunov`, `Dynamics.converse_finiteStepLyapunov`.
- `Dynamics.exists_twoStepContraction_oneStepExpansion_witness`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology

/-! ## 1. Comparison-Function Lattice, Linear Interpolation, and Continuity Moduli -/

namespace ODE

section ComparisonLattice

/-- Class $\mathcal{K}$ is closed under pointwise maximum. -/
theorem IsClassK.max {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsClassK γ₁) (h₂ : IsClassK γ₂) :
    IsClassK (fun r ↦ Max.max (γ₁ r) (γ₂ r)) :=
  ⟨h₁.continuousOn.sup h₂.continuousOn,
    by simp [h₁.map_zero, h₂.map_zero],
    fun _ ha _ hb hab ↦ max_lt_max (h₁.strictMonoOn ha hb hab) (h₂.strictMonoOn ha hb hab)⟩

/-- The pointwise maximum of a class-$\mathcal{K}_\infty$ function and a class-$\mathcal{K}$
function belongs to class $\mathcal{K}_\infty$. -/
theorem IsClassKInf.max_isClassK {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsClassKInf γ₁) (h₂ : IsClassK γ₂) :
    IsClassKInf (fun r ↦ Max.max (γ₁ r) (γ₂ r)) :=
  ⟨h₁.isClassK.max h₂, Filter.tendsto_atTop.mpr fun b ↦ by
    filter_upwards [h₁.tendsto_atTop.eventually_ge_atTop b] with r hr
    exact hr.trans (le_max_left _ _)⟩

/-- Class $\mathcal{K}_\infty$ is closed under pointwise maximum. -/
theorem IsClassKInf.max {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsClassKInf γ₁) (h₂ : IsClassKInf γ₂) :
    IsClassKInf (fun r ↦ Max.max (γ₁ r) (γ₂ r)) :=
  h₁.max_isClassK h₂.isClassK

/-- Every finite sum over a nonempty finset of class-$\mathcal{K}$ functions belongs to class
$\mathcal{K}$. -/
theorem IsClassK.sum_finset {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IsClassK (f i)) :
    IsClassK (fun r ↦ ∑ i ∈ s, f i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
      rcases Finset.eq_empty_or_nonempty s with rfl | hne
      · simpa using hf a (Finset.mem_singleton_self a)
      · have hhead := hf a (Finset.mem_insert_self a s)
        have htail := ih hne (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        simpa [Finset.sum_insert ha] using hhead.add htail

/-- A finite sum of class-$\mathcal{K}$ functions over a finset containing at least one
class-$\mathcal{K}_\infty$ summand belongs to class $\mathcal{K}_\infty$. -/
theorem IsClassKInf.sum_finset {ι : Type*} {s : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ s)
    {f : ι → ℝ → ℝ} (h₀ : IsClassKInf (f i₀)) (hf : ∀ i ∈ s, IsClassK (f i)) :
    IsClassKInf (fun r ↦ ∑ i ∈ s, f i r) := by
  refine ⟨IsClassK.sum_finset ⟨i₀, hi₀⟩ hf, ?_⟩
  refine tendsto_atTop_mono' atTop ?_ h₀.tendsto_atTop
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  exact Finset.single_le_sum (fun i hi ↦ (hf i hi).nonneg hr) hi₀

/-- Class $\mathcal{K}$ is closed under composition with a class-$\mathcal{K}_\infty$ function on
the right. -/
theorem IsClassK.comp_isClassKInf {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsClassK γ₁) (h₂ : IsClassKInf γ₂) :
    IsClassK (γ₁ ∘ γ₂) := h₁.comp h₂.isClassK

/-- If `α` is in class $\mathcal{K}$ and `α s < s` for all `s > 0`, then its iterates belong to
class $\mathcal{K}$, decrease pointwise on `[0, ∞)`, and converge to `0`. -/
theorem IsClassK.tendsto_iterate_zero {α : ℝ → ℝ} (hα : IsClassK α)
    (hlt : ∀ s > (0 : ℝ), α s < s) :
    (∀ k : ℕ, IsClassK (fun s ↦ α^[k] s)) ∧
      (∀ s, 0 ≤ s → ∀ k : ℕ, α^[k + 1] s ≤ α^[k] s) ∧
      (∀ s, 0 ≤ s → Tendsto (fun k : ℕ ↦ α^[k] s) atTop (𝓝 0)) := by
  have hle : ∀ u, 0 ≤ u → α u ≤ u := fun u hu ↦ by
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp [hα.map_zero]
    · exact (hlt u hu_pos).le
  have hK : ∀ k : ℕ, IsClassK (fun s ↦ α^[k] s) := fun k ↦ by
    induction k with
    | zero =>
        have h0 : (fun s ↦ α^[0] s) = id := by ext s; simp
        rw [h0]
        exact isClassK_id
    | succ k ih =>
        have hsuc : (fun s ↦ α^[k + 1] s) = α ∘ (fun s ↦ α^[k] s) := by
          ext s; rw [Function.iterate_succ_apply', Function.comp_apply]
        rw [hsuc]
        exact hα.comp ih
  have hdec : ∀ s, 0 ≤ s → ∀ k : ℕ, α^[k + 1] s ≤ α^[k] s := fun s hs k ↦ by
    rw [Function.iterate_succ_apply']
    exact hle _ ((hK k).nonneg hs)
  refine ⟨hK, hdec, fun s hs ↦ ?_⟩
  have hant : Antitone (fun k : ℕ ↦ α^[k] s) := antitone_nat_of_succ_le (hdec s hs)
  have hbdd : BddBelow (Set.range fun k : ℕ ↦ α^[k] s) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (hK k).nonneg hs⟩
  have hL := tendsto_atTop_ciInf hant hbdd
  have hL_nn : 0 ≤ ⨅ k : ℕ, α^[k] s := le_ciInf fun k ↦ (hK k).nonneg hs
  have hcont : ContinuousWithinAt α (Ici 0) (⨅ k : ℕ, α^[k] s) := hα.continuousOn _ hL_nn
  have hL_lim : Tendsto (fun k : ℕ ↦ α (α^[k] s)) atTop (𝓝 (α (⨅ k : ℕ, α^[k] s))) :=
    hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hL
      (Eventually.of_forall fun k ↦ (hK k).nonneg hs))
  have hshift : Tendsto (fun k : ℕ ↦ α (α^[k] s)) atTop (𝓝 (⨅ k : ℕ, α^[k] s)) := by
    have heq : (fun k : ℕ ↦ α (α^[k] s)) = (fun k : ℕ ↦ α^[k] s) ∘ (· + 1) := by
      ext k; simp [Function.iterate_succ_apply']
    rw [heq]
    exact hL.comp (tendsto_add_atTop_nat 1)
  have hαL : α (⨅ k : ℕ, α^[k] s) = ⨅ k : ℕ, α^[k] s := tendsto_nhds_unique hL_lim hshift
  rcases eq_or_lt_of_le hL_nn with hzero | hL_pos
  · exact hzero ▸ hL
  · exact absurd hαL (ne_of_lt (hlt _ hL_pos))

/-- Piecewise-linear continuous-time interpolation of a sequence `f : ℕ → ℝ → ℝ` along `t ≥ 0`:
`linearInterpKL f r t` linearly interpolates between `f ⌊t⌋₊ r` and `f (⌊t⌋₊ + 1) r` for `t ≥ 0`,
and equals `f 0 r` for `t ≤ 0`. -/
noncomputable def linearInterpKL (f : ℕ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  if 0 ≤ t then
    let k := Nat.floor t
    let θ := t - (k : ℝ)
    (1 - θ) * f k r + θ * f (k + 1) r
  else f 0 r

theorem linearInterpKL_def (f : ℕ → ℝ → ℝ) (r t : ℝ) :
    linearInterpKL f r t =
      if 0 ≤ t then
        let k := Nat.floor t
        let θ := t - (k : ℝ)
        (1 - θ) * f k r + θ * f (k + 1) r
      else f 0 r := by rfl

@[simp]
theorem linearInterpKL_natCast (f : ℕ → ℝ → ℝ) (r : ℝ) (k : ℕ) :
    linearInterpKL f r (k : ℝ) = f k r := by
  simp [linearInterpKL, Nat.cast_nonneg]

/-- If `f k` is class $\mathcal{K}$ for every `k : ℕ`, antitone in `k`, and tends to `0` as
`k → ∞`, then its piecewise-linear interpolation `ODE.linearInterpKL f` belongs to class
$\mathcal{KL}$. -/
theorem isClassKL_linearInterpKL {f : ℕ → ℝ → ℝ}
    (hfK : ∀ k : ℕ, IsClassK (f k))
    (hf_ant : ∀ k : ℕ, ∀ r, 0 ≤ r → f (k + 1) r ≤ f k r)
    (hf_tend : ∀ r, 0 ≤ r → Tendsto (fun k : ℕ ↦ f k r) atTop (𝓝 0)) :
    IsClassKL (linearInterpKL f) := by
  have hmono : ∀ r, 0 ≤ r → Antitone (fun k : ℕ ↦ f k r) :=
    fun r hr ↦ antitone_nat_of_succ_le fun k ↦ hf_ant k r hr
  refine ⟨fun t ht ↦ ?_, fun r hr ↦ ⟨?_, ?_⟩⟩
  · let k := Nat.floor t
    let θ := t - (k : ℝ)
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le ht)
    have hθ1 : θ < 1 := by
      have := Nat.lt_floor_add_one t
      dsimp only [θ, k]
      linarith
    have hfn : (fun r ↦ linearInterpKL f r t) =
        fun r ↦ (1 - θ) * f k r + θ * f (k + 1) r := by
      ext r; simp [linearInterpKL, ht, k, θ]
    rw [hfn]
    refine ⟨((continuousOn_const.mul (hfK k).continuousOn).add
      (continuousOn_const.mul (hfK (k + 1)).continuousOn)),
      by simp [(hfK k).map_zero, (hfK (k + 1)).map_zero], fun a ha b hb hab ↦ ?_⟩
    have h1 : (1 - θ) * f k a < (1 - θ) * f k b :=
      mul_lt_mul_of_pos_left ((hfK k).strictMonoOn ha hb hab) (sub_pos.mpr hθ1)
    have h2 : θ * f (k + 1) a ≤ θ * f (k + 1) b :=
      mul_le_mul_of_nonneg_left ((hfK (k + 1)).monotoneOn ha hb hab.le) hθ0
    linarith
  · intro t₁ ht₁ t₂ ht₂ hle
    change linearInterpKL f r t₂ ≤ linearInterpKL f r t₁
    have hseg : ∀ (k : ℕ) {x : ℝ}, (k : ℝ) ≤ x → x ≤ (k : ℝ) + 1 →
        linearInterpKL f r x = (1 - (x - k)) * f k r + (x - k) * f (k + 1) r := by
      intro k x hkx hxk1
      rcases eq_or_lt_of_le hxk1 with hEq | hLt
      · subst hEq
        have hk1 : linearInterpKL f r ((k : ℝ) + 1) = f (k + 1) r := by
          have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [← this, linearInterpKL_natCast]
        rw [hk1, show (k : ℝ) + 1 - (k : ℝ) = 1 by ring]
        ring
      · have hfl : Nat.floor x = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hkx)).mpr
          ⟨hkx, by simpa using hLt⟩
        simp [linearInterpKL, le_trans (Nat.cast_nonneg k) hkx, hfl]
    have hunit : ∀ (k : ℕ) {x y : ℝ}, (k : ℝ) ≤ x → x ≤ y → y ≤ (k : ℝ) + 1 →
        linearInterpKL f r y ≤ linearInterpKL f r x := by
      intro k x y hkx hxy hyk
      rw [hseg k hkx (hxy.trans hyk), hseg k (hkx.trans hxy) hyk]
      have hdiff : f (k + 1) r ≤ f k r := hf_ant k r hr
      nlinarith
    let k₁ := Nat.floor t₁
    let k₂ := Nat.floor t₂
    have hk₁_le : (k₁ : ℝ) ≤ t₁ := Nat.floor_le ht₁
    have ht₁_lt : t₁ ≤ (k₁ : ℝ) + 1 := (Nat.lt_floor_add_one t₁).le
    have hk₂_le : (k₂ : ℝ) ≤ t₂ := Nat.floor_le ht₂
    have ht₂_lt : t₂ ≤ (k₂ : ℝ) + 1 := (Nat.lt_floor_add_one t₂).le
    rcases Nat.lt_trichotomy k₁ k₂ with hk_lt | hk_eq | hk_gt
    · have hk1_le : k₁ + 1 ≤ k₂ := hk_lt
      calc linearInterpKL f r t₂
          ≤ linearInterpKL f r (k₂ : ℝ) := hunit k₂ le_rfl hk₂_le ht₂_lt
        _ = f k₂ r := linearInterpKL_natCast f r k₂
        _ ≤ f (k₁ + 1) r := hmono r hr hk1_le
        _ = linearInterpKL f r ((k₁ : ℝ) + 1) := by
            have : ((k₁ + 1 : ℕ) : ℝ) = (k₁ : ℝ) + 1 := by push_cast; ring
            rw [← this, linearInterpKL_natCast]
        _ ≤ linearInterpKL f r t₁ := hunit k₁ hk₁_le ht₁_lt le_rfl
    · have hk₂' : (k₁ : ℝ) ≤ t₂ ∧ t₂ ≤ (k₁ : ℝ) + 1 := by
        rw [hk_eq]; exact ⟨hk₂_le, ht₂_lt⟩
      exact hunit k₁ hk₁_le hle hk₂'.2
    · have : t₂ < t₁ := calc
        t₂ < (k₂ : ℝ) + 1 := Nat.lt_floor_add_one t₂
        _ ≤ (k₁ : ℝ) := by exact_mod_cast hk_gt
        _ ≤ t₁ := hk₁_le
      linarith
  · have hbound : ∀ t ≥ (0 : ℝ), linearInterpKL f r t ≤ f (Nat.floor t) r := fun t ht ↦ by
      simp only [linearInterpKL, ht, ↓reduceIte]
      have hθ0 : 0 ≤ t - (Nat.floor t : ℝ) := sub_nonneg.mpr (Nat.floor_le ht)
      have hθ1 : t - (Nat.floor t : ℝ) < 1 := by linarith [Nat.lt_floor_add_one t]
      nlinarith [hf_ant (Nat.floor t) r hr]
    have hnn : ∀ t ≥ (0 : ℝ), 0 ≤ linearInterpKL f r t := fun t ht ↦ by
      simp only [linearInterpKL, ht, ↓reduceIte]
      have hθ0 : 0 ≤ t - (Nat.floor t : ℝ) := sub_nonneg.mpr (Nat.floor_le ht)
      have hθ1 : t - (Nat.floor t : ℝ) < 1 := by linarith [Nat.lt_floor_add_one t]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1.le) ((hfK (Nat.floor t)).nonneg hr))
        (mul_nonneg hθ0 ((hfK (Nat.floor t + 1)).nonneg hr))
    have hfloor_tend : Tendsto (fun t : ℝ ↦ Nat.floor t) atTop atTop :=
      Filter.tendsto_atTop.mpr fun N ↦ by
        filter_upwards [eventually_ge_atTop (N : ℝ)] with t ht
        exact Nat.le_floor ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hf_tend r hr).comp hfloor_tend)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hnn t ht)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hbound t ht)

/-- Linear interpolation of the iterates `k ↦ α^[k] (φ r)` belongs to class $\mathcal{KL}$
whenever `α, φ` are class $\mathcal{K}$ and `α s < s` for `s > 0`. -/
theorem isClassKL_linearInterp_iterate {α φ : ℝ → ℝ} (hα : IsClassK α) (hφ : IsClassK φ)
    (hlt : ∀ s > (0 : ℝ), α s < s) :
    IsClassKL (linearInterpKL fun k r ↦ α^[k] (φ r)) := by
  have hit := hα.tendsto_iterate_zero hlt
  refine isClassKL_linearInterpKL (fun k ↦ (hit.1 k).comp hφ)
    (fun k r hr ↦ hit.2.1 (φ r) (hφ.nonneg hr) k)
    (fun r hr ↦ hit.2.2 (φ r) (hφ.nonneg hr))

/-- Weak-triangle splitting lemma on `[0, B]`: given `α ∈ K_∞` with `α s < s` for all `s > 0`
and `0 < B`, there exists `ϱ ∈ K_∞` such that `(id + ϱ) ∘ α < id` on `(0, B]`, and extending
linearly past `B` yields `αhat ∈ K_∞` with `αhat < id` on `(0, ∞)` satisfying
`α a + b ≤ max (αhat a) (b + classKInfInv ϱ b)` whenever `0 ≤ a ≤ B` and `0 ≤ b`. -/
theorem exists_weakTriangle_classKInf {α : ℝ → ℝ} (hα : IsClassKInf α)
    (hlt : ∀ s > (0 : ℝ), α s < s) {B : ℝ} (hB : 0 < B) :
    ∃ ϱ αhat : ℝ → ℝ, IsClassKInf ϱ ∧ IsClassKInf αhat ∧ (∀ s > (0 : ℝ), αhat s < s) ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ B → 0 ≤ b →
        α a + b ≤ max (αhat a) (b + classKInfInv ϱ b) := by
  let αinv := classKInfInv α
  have hαinv : IsClassKInf αinv := isClassKInf_classKInfInv hα
  let M : ℝ := α B
  have hM : 0 < M := hα.isClassK.pos hB
  let d : ℝ → ℝ := fun t ↦ αinv t - t
  have hd_cont : ContinuousOn d (Icc 0 M) :=
    (hαinv.isClassK.continuousOn.mono Icc_subset_Ici_self).sub continuousOn_id
  have hd_pos : ∀ t, 0 < t → 0 < d t := fun t ht ↦ by
    have hpt : 0 < αinv t := hαinv.isClassK.pos ht
    have hlt_inv := hlt (αinv t) hpt
    rw [apply_classKInfInv hα ht.le] at hlt_inv
    exact sub_pos.mpr hlt_inv
  let m : ℝ → ℝ := fun y ↦ if y ≤ 0 then 0 else sInf (d '' Icc y M)
  have hm_eq : ∀ y ∈ Ioo 0 M, ∃ t ∈ Icc y M, m y = d t := fun y hy ↦ by
    have hcomp : IsCompact (d '' Icc y M) := isCompact_Icc.image_of_continuousOn
      (hd_cont.mono (Icc_subset_Icc_left hy.1.le))
    have hne : (d '' Icc y M).Nonempty := ⟨d y, y, ⟨le_rfl, hy.2.le⟩, rfl⟩
    obtain ⟨t, ht, hdt⟩ := hcomp.sInf_mem hne
    refine ⟨t, ht, ?_⟩
    simp [m, not_le.mpr hy.1, hdt]
  have hm_pos : ∀ y ∈ Ioc 0 M, 0 < m y := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.2 with rfl | hyM
    · simp only [m, not_le.mpr hy.1, ↓reduceIte, Icc_self, image_singleton, csInf_singleton]
      exact hd_pos M hy.1
    · obtain ⟨t, ht, hmt⟩ := hm_eq y ⟨hy.1, hyM⟩
      rw [hmt]
      exact hd_pos t (lt_of_lt_of_le hy.1 ht.1)
  have hm_le : ∀ y ∈ Icc 0 M, m y ≤ d y := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · simp [m, d, hαinv.isClassK.map_zero]
    · simp only [m, not_le.mpr hy0, ↓reduceIte]
      have hbdd : BddBelow (d '' Icc y M) := (isCompact_Icc.image_of_continuousOn
        (hd_cont.mono (Icc_subset_Icc_left hy.1))).bddBelow
      exact csInf_le hbdd ⟨y, ⟨le_rfl, hy.2⟩, rfl⟩
  have hm_mono : MonotoneOn m (Icc 0 M) := fun y₁ hy₁ y₂ hy₂ hy12 ↦ by
    rcases eq_or_lt_of_le hy₁.1 with rfl | hy₁_pos
    · rcases eq_or_lt_of_le hy₂.1 with rfl | hy₂_pos
      · exact le_rfl
      · simp only [m, le_rfl, ↓reduceIte]
        exact (hm_pos y₂ ⟨hy₂_pos, hy₂.2⟩).le
    · have hy₂_pos : 0 < y₂ := lt_of_lt_of_le hy₁_pos hy12
      simp only [m, not_le.mpr hy₁_pos, not_le.mpr hy₂_pos, ↓reduceIte]
      have hbdd : BddBelow (d '' Icc y₁ M) := (isCompact_Icc.image_of_continuousOn
        (hd_cont.mono (Icc_subset_Icc_left hy₁.1))).bddBelow
      have hne : (d '' Icc y₂ M).Nonempty := ⟨d M, M, ⟨hy₂.2, le_rfl⟩, rfl⟩
      exact csInf_le_csInf hbdd hne (image_mono (Icc_subset_Icc_left hy12))
  have hm_cont : ContinuousOn m (Icc 0 M) := by
    have hunif : UniformContinuousOn d (Icc 0 M) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hd_cont
    rw [Metric.continuousOn_iff]
    intro y₀ hy₀ ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
    have hm_lip : ∀ u ∈ Icc 0 M, ∀ v ∈ Icc 0 M, dist u v < δ → m v - m u ≤ ε / 2 := by
      intro u hu v hv huv
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · have hm0 : m 0 = 0 := by simp [m]
        rw [hm0, sub_zero]
        have hd_bound : d v ≤ ε / 2 := by
          have := hδ 0 ⟨le_rfl, hM.le⟩ v hv huv
          rw [Real.dist_eq] at this
          have hd0 : d 0 = 0 := by simp [d, hαinv.isClassK.map_zero]
          rw [hd0, zero_sub, abs_neg] at this
          exact (abs_le.mp this.le).2
        exact (hm_le v hv).trans hd_bound
      · have hne_u : (d '' Icc u M).Nonempty := ⟨d u, u, ⟨le_rfl, hu.2⟩, rfl⟩
        have hcomp_u : IsCompact (d '' Icc u M) :=
          isCompact_Icc.image_of_continuousOn (hd_cont.mono (Icc_subset_Icc_left hu.1))
        obtain ⟨tu, htu, hmtu⟩ := hcomp_u.sInf_mem hne_u
        have hm_u : m u = d tu := by simp [m, not_le.mpr hu_pos, hmtu]
        let tv := max v tu
        have htv_mem : tv ∈ Icc v M := ⟨le_max_left _ _, max_le hv.2 htu.2⟩
        have hmv_le : m v ≤ d tv := by
          rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
          · have : m 0 = 0 := by simp [m]
            rw [this]
            have htv0 : 0 ≤ tv := le_max_left 0 tu
            rcases eq_or_lt_of_le htv0 with h0 | hpos
            · simp [← h0, d, hαinv.isClassK.map_zero]
            · exact (hd_pos tv hpos).le
          · simp only [m, not_le.mpr hv_pos, ↓reduceIte]
            exact csInf_le (isCompact_Icc.image_of_continuousOn
              (hd_cont.mono (Icc_subset_Icc_left hv.1))).bddBelow ⟨tv, htv_mem, rfl⟩
        have htv_dist : dist tu tv < δ := by
          rw [Real.dist_eq] at huv ⊢
          rcases le_total v tu with hle | hle
          · simp only [tv, max_eq_right hle, sub_self, abs_zero]; exact hδ_pos
          · simp only [tv, max_eq_left hle]
            have h1 : 0 ≤ v - tu := sub_nonneg.mpr hle
            have h2 : v - tu ≤ |v - u| := by linarith [htu.1, le_abs_self (v - u)]
            rw [abs_sub_comm, abs_of_nonneg h1]
            exact lt_of_le_of_lt h2 (by rw [abs_sub_comm]; exact huv)
        have hd_diff := hδ tu ⟨hu.1.trans htu.1, htu.2⟩ tv
          ⟨hv.1.trans htv_mem.1, htv_mem.2⟩ htv_dist
        rw [Real.dist_eq] at hd_diff
        have hdiff_lt := (abs_lt.mp hd_diff).1
        linarith
    rw [Real.dist_eq]
    have h1 := hm_lip y₀ hy₀ y hy (by rwa [dist_comm])
    have h2 := hm_lip y hy y₀ hy₀ hdist
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  let ϱ : ℝ → ℝ := fun y ↦ (min y M / (2 * M)) * m (min y M) + max (y - M) 0
  have hϱ_cont : ContinuousOn ϱ (Ici 0) := by
    have hmin_maps : MapsTo (fun y : ℝ ↦ min y M) (Ici 0) (Icc 0 M) :=
      fun y hy ↦ ⟨le_min hy hM.le, min_le_right y M⟩
    have hmin_cont : ContinuousOn (fun y : ℝ ↦ min y M) (Ici 0) :=
      (continuous_id.min continuous_const).continuousOn
    exact ((hmin_cont.div_const (2 * M)).mul (hm_cont.comp hmin_cont hmin_maps)).add
      ((continuous_id.sub continuous_const).max continuous_const).continuousOn
  have hϱ_zero : ϱ 0 = 0 := by
    simp [ϱ, hM.le]
  have hϱ_strict : StrictMonoOn ϱ (Ici 0) := by
    intro a ha b hb hab
    rcases le_total b M with hbM | hMb
    · have haM : a ≤ M := hab.le.trans hbM
      have hmb_pos : 0 < m b := hm_pos b ⟨lt_of_le_of_lt ha hab, hbM⟩
      have hmin_a : min a M = a := min_eq_left haM
      have hmin_b : min b M = b := min_eq_left hbM
      have hmax_a : max (a - M) 0 = 0 := max_eq_right (sub_nonpos.mpr haM)
      have hmax_b : max (b - M) 0 = 0 := max_eq_right (sub_nonpos.mpr hbM)
      dsimp only [ϱ]
      rw [hmin_a, hmin_b, hmax_a, hmax_b, add_zero, add_zero]
      have hratio : a / (2 * M) < b / (2 * M) := div_lt_div_of_pos_right hab (by positivity)
      calc (a / (2 * M)) * m a
          ≤ (a / (2 * M)) * m b :=
              mul_le_mul_of_nonneg_left (hm_mono ⟨ha, haM⟩ ⟨hb, hbM⟩ hab.le)
                (div_nonneg ha (by positivity))
        _ < (b / (2 * M)) * m b := mul_lt_mul_of_pos_right hratio hmb_pos
    · rcases le_total a M with haM | hMa
      · rcases eq_or_lt_of_le haM with rfl | haM_lt
        · dsimp only [ϱ]
          rw [min_self, min_eq_right hMb, sub_self, max_self, max_eq_left (sub_nonneg.mpr hMb)]
          linarith
        · have h1 : ϱ a < ϱ M := by
            have hmin_a : min a M = a := min_eq_left haM
            have hmax_a : max (a - M) 0 = 0 := max_eq_right (sub_nonpos.mpr haM)
            dsimp only [ϱ]
            rw [hmin_a, min_self, hmax_a, sub_self, max_self, add_zero, add_zero]
            have hratio : a / (2 * M) < M / (2 * M) :=
              div_lt_div_of_pos_right haM_lt (by positivity)
            calc (a / (2 * M)) * m a
                ≤ (a / (2 * M)) * m M :=
                    mul_le_mul_of_nonneg_left (hm_mono ⟨ha, haM⟩ ⟨hM.le, le_rfl⟩ haM)
                      (div_nonneg ha (by positivity))
              _ < (M / (2 * M)) * m M := mul_lt_mul_of_pos_right hratio (hm_pos M ⟨hM, le_rfl⟩)
          rcases eq_or_lt_of_le hMb with rfl | hMb_lt
          · exact h1
          · have h2 : ϱ M < ϱ b := by
              dsimp only [ϱ]
              rw [min_self, min_eq_right hMb, sub_self, max_self,
                max_eq_left (sub_nonneg.mpr hMb)]
              linarith
            exact h1.trans h2
      · dsimp only [ϱ]
        rw [min_eq_right hMa, min_eq_right hMb,
          max_eq_left (sub_nonneg.mpr hMa), max_eq_left (sub_nonneg.mpr hMb)]
        linarith
  have hϱ_top : Tendsto ϱ atTop atTop := by
    have hsub_tend : Tendsto (fun y : ℝ ↦ y - M) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + M, fun y hy ↦ by linarith⟩
    refine tendsto_atTop_mono' atTop ?_ hsub_tend
    filter_upwards [eventually_ge_atTop M] with y hy
    dsimp only [ϱ]
    rw [min_eq_right hy, max_eq_left (sub_nonneg.mpr hy)]
    have : 0 ≤ (M / (2 * M)) * m M :=
      mul_nonneg (div_nonneg hM.le (by positivity)) (hm_pos M ⟨hM, le_rfl⟩).le
    linarith
  have hϱ_KInf : IsClassKInf ϱ := ⟨⟨hϱ_cont, hϱ_zero, hϱ_strict⟩, hϱ_top⟩
  have hϱ_lt : ∀ y ∈ Ioc 0 M, y + ϱ y < αinv y := fun y hy ↦ by
    have hmin_y : min y M = y := min_eq_left hy.2
    have hmax_y : max (y - M) 0 = 0 := max_eq_right (sub_nonpos.mpr hy.2)
    have hϱ_y : ϱ y = (y / (2 * M)) * m y := by simp [ϱ, hmin_y, hmax_y]
    have hratio : y / (2 * M) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith [hy.2]
    have hm_y_pos : 0 < m y := hm_pos y hy
    have hlt_m : ϱ y < m y := by
      rw [hϱ_y]
      calc (y / (2 * M)) * m y ≤ (1 / 2) * m y := mul_le_mul_of_nonneg_right hratio hm_y_pos.le
        _ < m y := by linarith
    have hm_le_d := hm_le y ⟨hy.1.le, hy.2⟩
    dsimp only [d] at hm_le_d
    linarith
  let αhat : ℝ → ℝ := fun s ↦ α (min s B) + ϱ (α (min s B)) + (1 / 2) * max (s - B) 0
  have hαhat_cont : ContinuousOn αhat (Ici 0) := by
    have hmin_maps : MapsTo (fun s : ℝ ↦ min s B) (Ici 0) (Ici 0) :=
      fun s hs ↦ le_min hs hB.le
    have hmin_cont : ContinuousOn (fun s : ℝ ↦ min s B) (Ici 0) :=
      (continuous_id.min continuous_const).continuousOn
    have hcomp : ContinuousOn (fun s ↦ α (min s B)) (Ici 0) :=
      hα.isClassK.continuousOn.comp hmin_cont hmin_maps
    have hcomp_maps : MapsTo (fun s ↦ α (min s B)) (Ici 0) (Ici 0) :=
      fun s hs ↦ hα.isClassK.nonneg (le_min hs hB.le)
    exact (hcomp.add (hϱ_KInf.isClassK.continuousOn.comp hcomp hcomp_maps)).add
      ((continuous_const.mul
        ((continuous_id.sub continuous_const).max continuous_const)).continuousOn)
  have hαhat_zero : αhat 0 = 0 := by
    simp [αhat, hα.isClassK.map_zero, hϱ_zero, hB.le]
  have hαhat_strict : StrictMonoOn αhat (Ici 0) := by
    intro a ha b hb hab
    have hid_plus : IsClassKInf (fun u ↦ u + ϱ u) := isClassKInf_id.add hϱ_KInf
    rcases le_total b B with hbB | hBb
    · have haB : a ≤ B := hab.le.trans hbB
      have hα_lt : α a < α b := hα.isClassK.strictMonoOn ha hb hab
      have hαa_nn : 0 ≤ α a := hα.isClassK.nonneg ha
      have hαb_nn : 0 ≤ α b := hα.isClassK.nonneg hb
      dsimp only [αhat]
      rw [min_eq_left haB, min_eq_left hbB,
        max_eq_right (sub_nonpos.mpr haB), max_eq_right (sub_nonpos.mpr hbB)]
      simpa using hid_plus.isClassK.strictMonoOn hαa_nn hαb_nn hα_lt
    · rcases le_total a B with haB | hBa
      · rcases eq_or_lt_of_le haB with rfl | haB_lt
        · dsimp only [αhat]
          rw [min_self, min_eq_right hBb, sub_self, max_self, max_eq_left (sub_nonneg.mpr hBb)]
          linarith
        · have h1 : αhat a < αhat B := by
            dsimp only [αhat]
            rw [min_eq_left haB, min_self, max_eq_right (sub_nonpos.mpr haB), sub_self, max_self]
            have hα_lt : α a < α B := hα.isClassK.strictMonoOn ha hB.le haB_lt
            simpa using hid_plus.isClassK.strictMonoOn (hα.isClassK.nonneg ha) hM.le hα_lt
          rcases eq_or_lt_of_le hBb with rfl | hBb_lt
          · exact h1
          · have h2 : αhat B < αhat b := by
              dsimp only [αhat]
              rw [min_self, min_eq_right hBb, sub_self, max_self,
                max_eq_left (sub_nonneg.mpr hBb)]
              linarith
            exact h1.trans h2
      · dsimp only [αhat]
        rw [min_eq_right hBa, min_eq_right hBb,
          max_eq_left (sub_nonneg.mpr hBa), max_eq_left (sub_nonneg.mpr hBb)]
        linarith
  have hαhat_top : Tendsto αhat atTop atTop := by
    have hlin : Tendsto (fun s : ℝ ↦ (1 / 2) * (s - B)) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b ↦
        eventually_atTop.mpr ⟨2 * b + B, fun s hs ↦ by linarith⟩
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop B] with s hs
    dsimp only [αhat]
    rw [min_eq_right hs, max_eq_left (sub_nonneg.mpr hs)]
    have h1 : 0 ≤ α B := hM.le
    have h2 : 0 ≤ ϱ (α B) := hϱ_KInf.isClassK.nonneg h1
    linarith
  have hαhat_KInf : IsClassKInf αhat := ⟨⟨hαhat_cont, hαhat_zero, hαhat_strict⟩, hαhat_top⟩
  have hαhat_lt : ∀ s > (0 : ℝ), αhat s < s := fun s hs ↦ by
    rcases le_total s B with hsB | hBs
    · dsimp only [αhat]
      rw [min_eq_left hsB, max_eq_right (sub_nonpos.mpr hsB), mul_zero, add_zero]
      have hαs_mem : α s ∈ Ioc 0 M :=
        ⟨hα.isClassK.pos hs, hα.isClassK.monotoneOn hs.le hB.le hsB⟩
      have hlt_inv := hϱ_lt (α s) hαs_mem
      have hinv_eq : αinv (α s) = s := classKInfInv_apply hα hs.le
      linarith
    · have hB_lt : α B + ϱ (α B) < B := by
        have hlt_inv := hϱ_lt (α B) ⟨hM, le_rfl⟩
        have hinv_eq : αinv (α B) = B := classKInfInv_apply hα hB.le
        linarith
      dsimp only [αhat]
      rw [min_eq_right hBs, max_eq_left (sub_nonneg.mpr hBs)]
      linarith
  refine ⟨ϱ, αhat, hϱ_KInf, hαhat_KInf, hαhat_lt, fun a b ha haB hb ↦ ?_⟩
  have hαhat_a : αhat a = α a + ϱ (α a) := by
    simp [αhat, min_eq_left haB, sub_nonpos.mpr haB]
  rcases le_total b (ϱ (α a)) with hle | hlt_b
  · rw [hαhat_a]
    linarith [le_max_left (α a + ϱ (α a)) (b + classKInfInv ϱ b)]
  · have hα_lt : α a ≤ classKInfInv ϱ b :=
      (le_classKInfInv_iff hϱ_KInf (hα.isClassK.nonneg ha) hb).mpr hlt_b
    linarith [le_max_right (αhat a) (b + classKInfInv ϱ b)]

/-- Raw uniform-continuity oscillation function of `V` on `Z`:
`sup { |V z - V z'| : z, z' ∈ Z, dist z z' ≤ u }` (which equals `0` when `Z = ∅`). -/
noncomputable def rawCompactModulus {E : Type*} [PseudoMetricSpace E]
    (V : E → ℝ) (Z : Set E) (u : ℝ) : ℝ :=
  sSup ((fun p : E × E ↦ |V p.1 - V p.2|) '' {p ∈ Z ×ˢ Z | dist p.1 p.2 ≤ u})

/-- Integral uniform-continuity modulus `ω_V(s) := s + ∫ τ in 1..2, rawCompactModulus V Z (τ * s)`
on a compact set `Z`. -/
noncomputable def compactModulus {E : Type*} [PseudoMetricSpace E]
    (V : E → ℝ) (Z : Set E) (s : ℝ) : ℝ :=
  s + ∫ τ in (1 : ℝ)..2, rawCompactModulus V Z (τ * s)

theorem compactModulus_def {E : Type*} [PseudoMetricSpace E]
    (V : E → ℝ) (Z : Set E) (s : ℝ) :
    compactModulus V Z s = s + ∫ τ in (1 : ℝ)..2, rawCompactModulus V Z (τ * s) := by rfl

private lemma rawCompactModulus_bddAbove {E : Type*} [PseudoMetricSpace E]
    {V : E → ℝ} {Z : Set E} (hZ : IsCompact Z) (hV : ContinuousOn V Z) (u : ℝ) :
    BddAbove ((fun p : E × E ↦ |V p.1 - V p.2|) '' {p ∈ Z ×ˢ Z | dist p.1 p.2 ≤ u}) := by
  have hcomp_prod : IsCompact (Z ×ˢ Z) := hZ.prod hZ
  have hcont_fn : ContinuousOn (fun p : E × E ↦ |V p.1 - V p.2|) (Z ×ˢ Z) :=
    ((hV.comp continuous_fst.continuousOn (fun p (hp : p ∈ Z ×ˢ Z) ↦ hp.1)).sub
      (hV.comp continuous_snd.continuousOn (fun p (hp : p ∈ Z ×ˢ Z) ↦ hp.2))).abs
  obtain ⟨C, hC⟩ := (hcomp_prod.image_of_continuousOn hcont_fn).bddAbove
  refine ⟨C, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hC ⟨p, hp.1, rfl⟩

private lemma rawCompactModulus_nonneg {E : Type*} [PseudoMetricSpace E]
    {V : E → ℝ} {Z : Set E} (hZ : IsCompact Z) (hV : ContinuousOn V Z) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ rawCompactModulus V Z u := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp [rawCompactModulus]
  · refine le_csSup (rawCompactModulus_bddAbove hZ hV u) ⟨(z₀, z₀), ⟨⟨hz₀, hz₀⟩, ?_⟩, ?_⟩
    · simpa using hu
    · simp

private lemma rawCompactModulus_zero {E : Type*} [PseudoMetricSpace E]
    {V : E → ℝ} {Z : Set E} (hZ : IsCompact Z) (hV : ContinuousOn V Z) :
    rawCompactModulus V Z 0 = 0 := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp [rawCompactModulus]
  · refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, ⟨(z₀, z₀), ⟨⟨hz₀, hz₀⟩, by simp⟩, by simp⟩⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      have hdist0 : dist p.1 p.2 = 0 := le_antisymm hp.2 dist_nonneg
      have heq : V p.1 = V p.2 := by
        refine eq_of_forall_dist_le fun ε hε ↦ ?_
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hV p.1 hp.1.1 ε hε
        have hlt : dist p.2 p.1 < δ := by simpa [dist_comm, hdist0] using hδ_pos
        rw [dist_comm]
        exact (hδ p.2 hp.1.2 hlt).le
      simp [heq]
    · exact le_csSup (rawCompactModulus_bddAbove hZ hV 0) ⟨(z₀, z₀), ⟨⟨hz₀, hz₀⟩, by simp⟩, by simp⟩

private lemma rawCompactModulus_mono_real {E : Type*} [PseudoMetricSpace E]
    {V : E → ℝ} {Z : Set E} (hZ : IsCompact Z) (hV : ContinuousOn V Z) :
    Monotone (rawCompactModulus V Z) := by
  intro u₁ u₂ hu12
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp [rawCompactModulus]
  · rw [rawCompactModulus, rawCompactModulus]
    rcases lt_or_ge u₁ 0 with hu₁ | hu₁
    · have hem₁ : {p ∈ Z ×ˢ Z | dist p.1 p.2 ≤ u₁} = ∅ := by
        ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro _; linarith [dist_nonneg (x := p.1) (y := p.2)]
      rw [hem₁, image_empty, Real.sSup_empty]
      rcases lt_or_ge u₂ 0 with hu₂ | hu₂
      · have hem₂ : {p ∈ Z ×ˢ Z | dist p.1 p.2 ≤ u₂} = ∅ := by
          ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro _; linarith [dist_nonneg (x := p.1) (y := p.2)]
        rw [hem₂, image_empty, Real.sSup_empty]
      · exact le_csSup (rawCompactModulus_bddAbove hZ hV u₂)
          ⟨(z₀, z₀), ⟨⟨hz₀, hz₀⟩, by simpa using hu₂⟩, by simp⟩
    · refine csSup_le_csSup (rawCompactModulus_bddAbove hZ hV u₂)
        ⟨0, ⟨(z₀, z₀), ⟨⟨hz₀, hz₀⟩, by simpa using hu₁⟩, by simp⟩⟩ ?_
      exact image_mono fun p hp ↦ ⟨hp.1, hp.2.trans hu12⟩

private lemma rawCompactModulus_tendsto_zero {E : Type*} [PseudoMetricSpace E]
    {V : E → ℝ} {Z : Set E} (hZ : IsCompact Z) (hV : ContinuousOn V Z) :
    Tendsto (rawCompactModulus V Z) (𝓝[Ici 0] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hZ.uniformContinuousOn_of_continuous hV) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun u hu hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (rawCompactModulus_nonneg hZ hV hu)]
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simpa [rawCompactModulus] using hε
  · have hsup_le : sSup ((fun p : E × E ↦ |V p.1 - V p.2|) ''
        {p ∈ Z ×ˢ Z | dist p.1 p.2 ≤ u}) ≤ ε / 2 := by
      refine csSup_le ⟨0, ⟨(z₀, z₀), ⟨⟨hz₀, hz₀⟩, by simpa using hu⟩, by simp⟩⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      have hlt_δ : dist p.1 p.2 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu] at hdist
        exact hp.2.trans_lt hdist
      exact (hδ p.1 hp.1.1 p.2 hp.1.2 hlt_δ).le
    change rawCompactModulus V Z u < ε
    rw [rawCompactModulus]
    linarith

/-- On a compact set `Z`, `ODE.compactModulus V Z` belongs to class $\mathcal{K}_\infty$
whenever `V` is continuous on `Z`. -/
theorem isClassKInf_compactModulus {E : Type*} [PseudoMetricSpace E]
    {V : E → ℝ} {Z : Set E} (hZ : IsCompact Z) (hV : ContinuousOn V Z) :
    IsClassKInf (compactModulus V Z) := by
  have hmono_real : Monotone (rawCompactModulus V Z) := rawCompactModulus_mono_real hZ hV
  have hint_fn : ∀ s ≥ (0 : ℝ), IntervalIntegrable (fun τ ↦ rawCompactModulus V Z (τ * s))
      volume 1 2 := fun s hs ↦
    Monotone.intervalIntegrable fun _ _ hτ ↦ hmono_real (mul_le_mul_of_nonneg_right hτ hs)
  have hzero : compactModulus V Z 0 = 0 := by
    simp [compactModulus, rawCompactModulus_zero hZ hV]
  have hstrict : StrictMonoOn (compactModulus V Z) (Ici 0) := by
    intro a ha b hb hab
    have hle : ∫ τ in (1 : ℝ)..2, rawCompactModulus V Z (τ * a) ≤
        ∫ τ in (1 : ℝ)..2, rawCompactModulus V Z (τ * b) := by
      refine intervalIntegral.integral_mono_on one_le_two (hint_fn a ha) (hint_fn b hb)
        fun τ hτ ↦ ?_
      exact hmono_real (mul_le_mul_of_nonneg_left hab.le (by linarith [hτ.1]))
    dsimp only [compactModulus]
    linarith
  have hcont : ContinuousOn (compactModulus V Z) (Ici 0) := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
      have hlim := rawCompactModulus_tendsto_zero hZ hV
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hlim (ε / 2) (half_pos hε)
      refine ⟨min (δ₁ / 2) (ε / 2), lt_min (half_pos hδ₁_pos) (half_pos hε), fun t ht hdist ↦ ?_⟩
      rw [Real.dist_eq, hzero, sub_zero]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht] at hdist
      have ht_le : 2 * t < δ₁ := by linarith [lt_of_lt_of_le hdist (min_le_left _ _)]
      have h2t_nn : 0 ≤ 2 * t := mul_nonneg zero_le_two ht
      have hraw_le : rawCompactModulus V Z (2 * t) < ε / 2 := by
        have h2t_dist : dist (2 * t) 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg h2t_nn]; exact ht_le
        have hres := hδ₁ h2t_nn h2t_dist
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (rawCompactModulus_nonneg hZ hV h2t_nn)] at hres
      have hint_le : ∫ τ in (1 : ℝ)..2, rawCompactModulus V Z (τ * t) ≤
          rawCompactModulus V Z (2 * t) := by
        have hconst : ∫ _ in (1 : ℝ)..2, rawCompactModulus V Z (2 * t) =
            rawCompactModulus V Z (2 * t) := by
          simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hconst]
        refine intervalIntegral.integral_mono_on one_le_two (hint_fn t ht)
          intervalIntegrable_const fun τ hτ ↦ ?_
        exact hmono_real (mul_le_mul_of_nonneg_right hτ.2 ht)
      have hint_nn : 0 ≤ ∫ τ in (1 : ℝ)..2, rawCompactModulus V Z (τ * t) := by
        refine intervalIntegral.integral_nonneg one_le_two fun τ hτ ↦ ?_
        exact rawCompactModulus_nonneg hZ hV (mul_nonneg (by linarith [hτ.1]) ht)
      have hpos_val : 0 ≤ compactModulus V Z t := add_nonneg ht hint_nn
      rw [abs_of_nonneg hpos_val]
      have : t < ε / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
      dsimp only [compactModulus]
      linarith
    · let G : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, rawCompactModulus V Z u
      have hG_cont : Continuous G :=
        intervalIntegral.continuous_primitive (fun a b ↦ hmono_real.intervalIntegrable) 0
      have hformula : ∀ t ∈ Ioo (s / 2) (2 * s),
          compactModulus V Z t = t + t⁻¹ * (G (2 * t) - G t) := fun t ht ↦ by
        have ht_pos : 0 < t := lt_trans (half_pos hs_pos) ht.1
        have hcov : ∫ τ in (1 : ℝ)..2, rawCompactModulus V Z (τ * t) =
            t⁻¹ * ∫ u in t..(2 * t), rawCompactModulus V Z u := by
          have := intervalIntegral.integral_comp_mul_right (fun u ↦ rawCompactModulus V Z u)
            (a := (1 : ℝ)) (b := 2) ht_pos.ne'
          simpa [one_mul, smul_eq_mul] using this
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (a := (0 : ℝ)) (b := t) (c := 2 * t)
          (hmono_real.intervalIntegrable (μ := volume))
          (hmono_real.intervalIntegrable (μ := volume))
        have hsub : ∫ u in t..(2 * t), rawCompactModulus V Z u = G (2 * t) - G t := by
          dsimp only [G]
          linarith
        dsimp only [compactModulus]
        rw [hcov, hsub]
      have hG_at_s : ContinuousWithinAt (fun t : ℝ ↦ t + t⁻¹ * (G (2 * t) - G t)) (Ici 0) s := by
        have hG2 : ContinuousAt (fun t : ℝ ↦ G (2 * t)) s :=
          (hG_cont.comp (continuous_const.mul continuous_id)).continuousAt
        have hG1 : ContinuousAt G s := hG_cont.continuousAt
        exact (continuousAt_id.add
          ((continuousAt_id.inv₀ hs_pos.ne').mul (hG2.sub hG1))).continuousWithinAt
      refine hG_at_s.congr_of_eventuallyEq ?_
        (hformula s ⟨half_lt_self hs_pos, lt_two_mul_self hs_pos⟩)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Ioo_mem_nhds (half_lt_self hs_pos) (lt_two_mul_self hs_pos))] with t ht
      exact hformula t ht
  have htop : Tendsto (compactModulus V Z) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have hint_nn : 0 ≤ ∫ τ in (1 : ℝ)..2, rawCompactModulus V Z (τ * s) :=
      intervalIntegral.integral_nonneg one_le_two fun τ hτ ↦
        rawCompactModulus_nonneg hZ hV (mul_nonneg (by linarith [hτ.1]) hs)
    change s ≤ compactModulus V Z s
    dsimp only [compactModulus]
    linarith
  exact ⟨⟨hcont, hzero, hstrict⟩, htop⟩

/-- `ODE.compactModulus V Z` dominates `|V z - V z'|` for all pairs `z, z' ∈ Z`. -/
theorem abs_sub_le_compactModulus {E : Type*} [PseudoMetricSpace E]
    {V : E → ℝ} {Z : Set E} (hZ : IsCompact Z) (hV : ContinuousOn V Z)
    {z z' : E} (hz : z ∈ Z) (hz' : z' ∈ Z) :
    |V z - V z'| ≤ compactModulus V Z (dist z z') := by
  have hmono_real : Monotone (rawCompactModulus V Z) := rawCompactModulus_mono_real hZ hV
  have hd_nn : 0 ≤ dist z z' := dist_nonneg
  have hraw : |V z - V z'| ≤ rawCompactModulus V Z (dist z z') :=
    le_csSup (rawCompactModulus_bddAbove hZ hV (dist z z'))
      ⟨(z, z'), ⟨⟨hz, hz'⟩, le_rfl⟩, rfl⟩
  have hint_fn : IntervalIntegrable (fun τ ↦ rawCompactModulus V Z (τ * dist z z')) volume 1 2 :=
    Monotone.intervalIntegrable fun _ _ hτ ↦ hmono_real (mul_le_mul_of_nonneg_right hτ hd_nn)
  have hint_le : rawCompactModulus V Z (dist z z') ≤
      ∫ τ in (1 : ℝ)..2, rawCompactModulus V Z (τ * dist z z') := by
    have hconst : ∫ _ in (1 : ℝ)..2, rawCompactModulus V Z (dist z z') =
        rawCompactModulus V Z (dist z z') := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    nth_rewrite 1 [← hconst]
    refine intervalIntegral.integral_mono_on one_le_two intervalIntegrable_const hint_fn
      fun τ hτ ↦ ?_
    exact hmono_real (le_mul_of_one_le_left hd_nn hτ.1)
  dsimp only [compactModulus]
  linarith

end ComparisonLattice

end ODE

/-! ## 2. Block Feedback Rollouts, Finite-Step CLFs, and Converse Theorem -/

namespace Dynamics

open PaperLib.Dynamics (stateRollout stateRollout_succ stateRollout_add stateRollout_congr)

section FiniteStepControl

/-- $\mathcal{K}$-boundedness of a discrete-time map `g : E → F → E` on `(𝕏, 𝕌)`:
`∃ κ₁ κ₂ ∈ K, ∀ ξ ∈ 𝕏, ∀ μ ∈ 𝕌, ‖g ξ μ‖ ≤ κ₁ ‖ξ‖ + κ₂ ‖μ‖`. -/
def IsKBounded {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (g : E → F → E) (𝕏 : Set E) (𝕌 : Set F) : Prop :=
  ∃ κ₁ κ₂ : ℝ → ℝ, ODE.IsClassK κ₁ ∧ ODE.IsClassK κ₂ ∧
    ∀ ξ ∈ 𝕏, ∀ μ ∈ 𝕌, ‖g ξ μ‖ ≤ κ₁ ‖ξ‖ + κ₂ ‖μ‖

theorem isKBounded_def {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (g : E → F → E) (𝕏 : Set E) (𝕌 : Set F) :
    IsKBounded g 𝕏 𝕌 =
      (∃ κ₁ κ₂ : ℝ → ℝ, ODE.IsClassK κ₁ ∧ ODE.IsClassK κ₂ ∧
        ∀ ξ ∈ 𝕏, ∀ μ ∈ 𝕌, ‖g ξ μ‖ ≤ κ₁ ‖ξ‖ + κ₂ ‖μ‖) := by rfl

theorem isKBounded_iff {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {g : E → F → E} {𝕏 : Set E} {𝕌 : Set F} :
    IsKBounded g 𝕏 𝕌 ↔
      ∃ κ₁ κ₂ : ℝ → ℝ, ODE.IsClassK κ₁ ∧ ODE.IsClassK κ₂ ∧
        ∀ ξ ∈ 𝕏, ∀ μ ∈ 𝕌, ‖g ξ μ‖ ≤ κ₁ ‖ξ‖ + κ₂ ‖μ‖ := Iff.rfl

/-- Sequence of block-boundary states `x_q(k * M)` generated by repeatedly evaluating a length-`M`
feedback `q : E → Fin M → F` every `M` steps. -/
def blockFeedbackAnchor {E F : Type*} (g : E → F → E) (M : ℕ) (hM : 0 < M)
    (q : E → Fin M → F) (ξ : E) : ℕ → E :=
  Nat.rec ξ fun _ xk ↦
    stateRollout (fun _ ↦ g) xk (fun j ↦ q xk ⟨j % M, Nat.mod_lt j hM⟩) M

/-- Periodic length-`M` feedback input sequence `u_q(k * M + l) = q^{[l]}(x_q(k * M))`. -/
def blockFeedbackInput {E F : Type*} (g : E → F → E) (M : ℕ) (hM : 0 < M)
    (q : E → Fin M → F) (ξ : E) (t : ℕ) : F :=
  q (blockFeedbackAnchor g M hM q ξ (t / M)) ⟨t % M, Nat.mod_lt t hM⟩

/-- Closed-loop state trajectory `x_q(t)` induced by a length-`M` block feedback `q`. -/
def blockFeedbackState {E F : Type*} (g : E → F → E) (M : ℕ) (hM : 0 < M)
    (q : E → Fin M → F) (ξ : E) : ℕ → E :=
  stateRollout (fun _ ↦ g) ξ (blockFeedbackInput g M hM q ξ)

@[simp]
theorem blockFeedbackAnchor_zero {E F : Type*} (g : E → F → E) (M : ℕ) (hM : 0 < M)
    (q : E → Fin M → F) (ξ : E) :
    blockFeedbackAnchor g M hM q ξ 0 = ξ := by rfl

theorem blockFeedbackAnchor_succ {E F : Type*} (g : E → F → E) (M : ℕ) (hM : 0 < M)
    (q : E → Fin M → F) (ξ : E) (k : ℕ) :
    blockFeedbackAnchor g M hM q ξ (k + 1) =
      stateRollout (fun _ ↦ g) (blockFeedbackAnchor g M hM q ξ k)
        (fun j ↦ q (blockFeedbackAnchor g M hM q ξ k) ⟨j % M, Nat.mod_lt j hM⟩) M := by rfl

@[simp]
theorem blockFeedbackState_zero {E F : Type*} (g : E → F → E) (M : ℕ) (hM : 0 < M)
    (q : E → Fin M → F) (ξ : E) :
    blockFeedbackState g M hM q ξ 0 = ξ := by rfl

theorem blockFeedbackState_succ {E F : Type*} (g : E → F → E) (M : ℕ) (hM : 0 < M)
    (q : E → Fin M → F) (ξ : E) (t : ℕ) :
    blockFeedbackState g M hM q ξ (t + 1) =
      g (blockFeedbackState g M hM q ξ t) (blockFeedbackInput g M hM q ξ t) :=
  stateRollout_succ (fun _ ↦ g) ξ (blockFeedbackInput g M hM q ξ) t

/-- Block-boundary states `blockFeedbackState ... (k * M)` coincide with
`blockFeedbackAnchor ... k`. -/
theorem blockFeedbackState_mul {E F : Type*} (g : E → F → E) (M : ℕ) (hM : 0 < M)
    (q : E → Fin M → F) (ξ : E) (k : ℕ) :
    blockFeedbackState g M hM q ξ (k * M) = blockFeedbackAnchor g M hM q ξ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.succ_mul, blockFeedbackState, stateRollout_add, ← blockFeedbackState, ih,
        blockFeedbackAnchor_succ]
      refine stateRollout_congr (fun _ _ ↦ rfl) fun j hj ↦ ?_
      dsimp only [blockFeedbackInput]
      have hdiv : (k * M + j) / M = k := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hj, zero_add]
      have hmod : (k * M + j) % M = j % M := by
        rw [Nat.mul_comm k M, Nat.mul_add_mod]
      simp [hdiv, hmod]

/-- Within each block `[k * M, (k + 1) * M]`, `blockFeedbackState` equals a single `M`-step
rollout from `blockFeedbackState ... (k * M)` using `q (blockFeedbackState ... (k * M))`. -/
theorem blockFeedbackState_mul_add {E F : Type*} (g : E → F → E) (M : ℕ) (hM : 0 < M)
    (q : E → Fin M → F) (ξ : E) (k l : ℕ) (hl : l ≤ M) :
    blockFeedbackState g M hM q ξ (k * M + l) =
      stateRollout (fun _ ↦ g) (blockFeedbackState g M hM q ξ (k * M))
        (fun j ↦ q (blockFeedbackState g M hM q ξ (k * M)) ⟨j % M, Nat.mod_lt j hM⟩) l := by
  rw [blockFeedbackState, stateRollout_add, ← blockFeedbackState]
  refine stateRollout_congr (fun _ _ ↦ rfl) fun j hj ↦ ?_
  have hjM : j < M := hj.trans_le hl
  dsimp only [blockFeedbackInput]
  have hdiv : (k * M + j) / M = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hjM, zero_add]
  have hmod : (k * M + j) % M = j % M := by
    rw [Nat.mul_comm k M, Nat.mul_add_mod]
  rw [blockFeedbackState_mul]
  simp [hdiv, hmod]

/-- In particular, at `k = 0`, `blockFeedbackState` up to `M` agrees with the single-block
rollout from `ξ` under `q ξ`. -/
theorem blockFeedbackState_eq_rollout {E F : Type*} (g : E → F → E) (M : ℕ) (hM : 0 < M)
    (q : E → Fin M → F) (ξ : E) {l : ℕ} (hl : l ≤ M) :
    blockFeedbackState g M hM q ξ l =
      stateRollout (fun _ ↦ g) ξ (fun j ↦ q ξ ⟨j % M, Nat.mod_lt j hM⟩) l := by
  simpa using blockFeedbackState_mul_add g M hM q ξ 0 l hl

/-- Admissibility of a finite-step block feedback control law `q : E → Fin M → F` on `(𝕏, 𝕌)`:
inputs lie in `𝕌`, intermediate and terminal states for `1 ≤ l ≤ M` stay in `𝕏`, and each
intermediate state norm is bounded by a class-$\mathcal{K}$ function of `‖ξ‖`. -/
def IsFiniteStepFeedbackAdmissible {E F : Type*} [NormedAddCommGroup E]
    (g : E → F → E) (𝕏 : Set E) (𝕌 : Set F) (M : ℕ) (hM : 0 < M) (q : E → Fin M → F) : Prop :=
  (∀ ξ ∈ 𝕏, ∀ l : Fin M, q ξ l ∈ 𝕌) ∧
  (∀ ξ ∈ 𝕏, ∀ l : Fin (M + 1), l ≠ 0 →
    stateRollout (fun _ ↦ g) ξ (fun j ↦ q ξ ⟨j % M, Nat.mod_lt j hM⟩) l.1 ∈ 𝕏) ∧
  (∀ l : Fin (M + 1), l ≠ 0 → ∃ κ : ℝ → ℝ, ODE.IsClassK κ ∧
    ∀ ξ ∈ 𝕏, ‖stateRollout (fun _ ↦ g) ξ (fun j ↦ q ξ ⟨j % M, Nat.mod_lt j hM⟩) l.1‖ ≤ κ ‖ξ‖)

theorem isFiniteStepFeedbackAdmissible_def {E F : Type*} [NormedAddCommGroup E]
    (g : E → F → E) (𝕏 : Set E) (𝕌 : Set F) (M : ℕ) (hM : 0 < M) (q : E → Fin M → F) :
    IsFiniteStepFeedbackAdmissible g 𝕏 𝕌 M hM q =
      ((∀ ξ ∈ 𝕏, ∀ l : Fin M, q ξ l ∈ 𝕌) ∧
      (∀ ξ ∈ 𝕏, ∀ l : Fin (M + 1), l ≠ 0 →
        stateRollout (fun _ ↦ g) ξ (fun j ↦ q ξ ⟨j % M, Nat.mod_lt j hM⟩) l.1 ∈ 𝕏) ∧
      (∀ l : Fin (M + 1), l ≠ 0 → ∃ κ : ℝ → ℝ, ODE.IsClassK κ ∧
        ∀ ξ ∈ 𝕏, ‖stateRollout (fun _ ↦ g) ξ
          (fun j ↦ q ξ ⟨j % M, Nat.mod_lt j hM⟩) l.1‖ ≤ κ ‖ξ‖)) := by rfl

theorem IsFiniteStepFeedbackAdmissible.block_mem {E F : Type*} [NormedAddCommGroup E]
    {g : E → F → E} {𝕏 : Set E} {𝕌 : Set F} {M : ℕ} {hM : 0 < M} {q : E → Fin M → F}
    (hq : IsFiniteStepFeedbackAdmissible g 𝕏 𝕌 M hM q) {ξ : E} (hξ : ξ ∈ 𝕏) (k : ℕ) :
    blockFeedbackState g M hM q ξ (k * M) ∈ 𝕏 := by
  induction k with
  | zero => simpa using hξ
  | succ k ih =>
      rw [Nat.succ_mul, blockFeedbackState_mul_add g M hM q ξ k M le_rfl]
      exact hq.2.1 _ ih ⟨M, Nat.lt_succ_self M⟩ (Fin.ext_iff.not.mpr hM.ne')

theorem IsFiniteStepFeedbackAdmissible.state_mem {E F : Type*} [NormedAddCommGroup E]
    {g : E → F → E} {𝕏 : Set E} {𝕌 : Set F} {M : ℕ} {hM : 0 < M} {q : E → Fin M → F}
    (hq : IsFiniteStepFeedbackAdmissible g 𝕏 𝕌 M hM q) {ξ : E} (hξ : ξ ∈ 𝕏) (t : ℕ) :
    blockFeedbackState g M hM q ξ t ∈ 𝕏 := by
  have hdecomp : (t / M) * M + t % M = t := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod t M
  rw [← hdecomp, blockFeedbackState_mul_add g M hM q ξ (t / M) (t % M) (Nat.mod_lt t hM).le]
  rcases eq_or_ne (t % M) 0 with h0 | hne
  · simpa [h0] using hq.block_mem hξ (t / M)
  · exact hq.2.1 _ (hq.block_mem hξ (t / M)) ⟨t % M, (Nat.mod_lt t hM).trans (Nat.lt_succ_self M)⟩
      (Fin.ext_iff.not.mpr hne)

theorem IsFiniteStepFeedbackAdmissible.input_mem {E F : Type*} [NormedAddCommGroup E]
    {g : E → F → E} {𝕏 : Set E} {𝕌 : Set F} {M : ℕ} {hM : 0 < M} {q : E → Fin M → F}
    (hq : IsFiniteStepFeedbackAdmissible g 𝕏 𝕌 M hM q) {ξ : E} (hξ : ξ ∈ 𝕏) (t : ℕ) :
    blockFeedbackInput g M hM q ξ t ∈ 𝕌 := by
  rw [blockFeedbackInput, ← blockFeedbackState_mul]
  exact hq.1 _ (hq.block_mem hξ (t / M)) _

/-- Asymptotic stabilization in `𝕏` by a finite-step feedback law `q : E → Fin M → F`. -/
def IsFiniteStepStabilizing {E F : Type*} [NormedAddCommGroup E]
    (g : E → F → E) (𝕏 : Set E) (M : ℕ) (hM : 0 < M) (q : E → Fin M → F) : Prop :=
  ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
    ∀ ξ ∈ 𝕏, ∀ t : ℕ, ‖blockFeedbackState g M hM q ξ t‖ ≤ β ‖ξ‖ t

theorem isFiniteStepStabilizing_def {E F : Type*} [NormedAddCommGroup E]
    (g : E → F → E) (𝕏 : Set E) (M : ℕ) (hM : 0 < M) (q : E → Fin M → F) :
    IsFiniteStepStabilizing g 𝕏 M hM q =
      (∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
        ∀ ξ ∈ 𝕏, ∀ t : ℕ, ‖blockFeedbackState g M hM q ξ t‖ ≤ β ‖ξ‖ t) := by rfl

/-- Finite-step control Lyapunov function (`fs-CLF`) with admissible length-`M` feedback `q`
and contraction rate `α ∈ K` satisfying `α s < s` for `s > 0`. -/
def IsFiniteStepControlLyapunov {E F : Type*} [NormedAddCommGroup E]
    (g : E → F → E) (𝕏 : Set E) (𝕌 : Set F) (M : ℕ) (hM : 0 < M)
    (V : E → ℝ) (q : E → Fin M → F) : Prop :=
  Continuous V ∧
  IsFiniteStepFeedbackAdmissible g 𝕏 𝕌 M hM q ∧
  ∃ α_lo α_hi α : ℝ → ℝ, ODE.IsClassKInf α_lo ∧ ODE.IsClassKInf α_hi ∧ ODE.IsClassK α ∧
    (∀ s > (0 : ℝ), α s < s) ∧
    (∀ ξ, α_lo ‖ξ‖ ≤ V ξ ∧ V ξ ≤ α_hi ‖ξ‖) ∧
    (∀ ξ ∈ 𝕏, V (blockFeedbackState g M hM q ξ M) ≤ α (V ξ))

theorem isFiniteStepControlLyapunov_def {E F : Type*} [NormedAddCommGroup E]
    (g : E → F → E) (𝕏 : Set E) (𝕌 : Set F) (M : ℕ) (hM : 0 < M)
    (V : E → ℝ) (q : E → Fin M → F) :
    IsFiniteStepControlLyapunov g 𝕏 𝕌 M hM V q =
      (Continuous V ∧ IsFiniteStepFeedbackAdmissible g 𝕏 𝕌 M hM q ∧
        ∃ α_lo α_hi α : ℝ → ℝ, ODE.IsClassKInf α_lo ∧ ODE.IsClassKInf α_hi ∧ ODE.IsClassK α ∧
          (∀ s > (0 : ℝ), α s < s) ∧
          (∀ ξ, α_lo ‖ξ‖ ≤ V ξ ∧ V ξ ≤ α_hi ‖ξ‖) ∧
          (∀ ξ ∈ 𝕏, V (blockFeedbackState g M hM q ξ M) ≤ α (V ξ))) := by rfl

/-- **Finite-step CLF implies asymptotic stabilization** (Noroozi 2020, Proposition 13): if `V` is
an `fs-CLF` with associated admissible finite-step feedback `q`, then `q` asymptotically
stabilizes the controlled system in `𝕏`. -/
theorem isFiniteStepStabilizing_of_isFiniteStepControlLyapunov {E F : Type*} [NormedAddCommGroup E]
    {g : E → F → E} {𝕏 : Set E} {𝕌 : Set F} {M : ℕ} {hM : 0 < M}
    {V : E → ℝ} {q : E → Fin M → F} (hV : IsFiniteStepControlLyapunov g 𝕏 𝕌 M hM V q) :
    IsFiniteStepStabilizing g 𝕏 M hM q := by
  classical
  rcases hV with ⟨_, hq, α_lo, α_hi, α, hα_lo, hα_hi, hα, hα_lt, hbounds, hdecay⟩
  let κ_raw : Fin M → ℝ → ℝ := fun l ↦
    if hl : l.1 = 0 then id else
      (hq.2.2 ⟨l.1, l.2.trans (Nat.lt_succ_self M)⟩ (Fin.ext_iff.not.mpr hl)).choose
  have hκ_raw : ∀ l : Fin M, ODE.IsClassK (κ_raw l) := fun ⟨l, hl⟩ ↦ by
    dsimp only [κ_raw]
    split_ifs with h0
    · exact ODE.isClassK_id
    · exact (hq.2.2 ⟨l, hl.trans (Nat.lt_succ_self M)⟩ (Fin.ext_iff.not.mpr h0)).choose_spec.1
  have hκ_bound : ∀ (l : Fin M) (ξ : E), ξ ∈ 𝕏 →
      ‖stateRollout (fun _ ↦ g) ξ (fun j ↦ q ξ ⟨j % M, Nat.mod_lt j hM⟩) l.1‖ ≤
        κ_raw l ‖ξ‖ := by
    intro ⟨l, hl⟩ ξ hξ
    dsimp only [κ_raw]
    split_ifs with h0
    · simp [h0]
    · exact (hq.2.2 ⟨l, hl.trans (Nat.lt_succ_self M)⟩
        (Fin.ext_iff.not.mpr h0)).choose_spec.2 ξ hξ
  let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let κ_max : ℝ → ℝ := fun s ↦ Finset.univ.sup' hne (fun l ↦ κ_raw l s)
  have hκ_max : ODE.IsClassK κ_max := by
    refine ⟨?_, ?_, ?_⟩
    · have hcont_fin : ∀ s' : Finset (Fin M), ∀ hs' : s'.Nonempty,
          ContinuousOn (fun x ↦ s'.sup' hs' (fun l ↦ κ_raw l x)) (Ici 0) := by
        intro s' hs'
        induction s' using Finset.induction_on with
        | empty => exact absurd hs' Finset.not_nonempty_empty
        | insert a s' ha ih =>
            rcases Finset.eq_empty_or_nonempty s' with rfl | hne'
            · simpa using (hκ_raw a).continuousOn
            · have heq : (fun x ↦ (insert a s').sup' hs' (fun l ↦ κ_raw l x)) =
                  fun x ↦ κ_raw a x ⊔ s'.sup' hne' (fun l ↦ κ_raw l x) := by
                ext x; exact Finset.sup'_insert hne' _
              rw [heq]
              exact (hκ_raw a).continuousOn.sup (ih hne')
      exact hcont_fin Finset.univ hne
    · simp only [κ_max, fun l ↦ (hκ_raw l).map_zero]
      exact Finset.sup'_const hne (0 : ℝ)
    · intro a ha b hb hab
      change Finset.univ.sup' hne (fun l ↦ κ_raw l a) <
        Finset.univ.sup' hne (fun l ↦ κ_raw l b)
      rw [Finset.sup'_lt_iff]
      intro l _
      exact lt_of_lt_of_le ((hκ_raw l).strictMonoOn ha hb hab)
        (Finset.le_sup' (fun j ↦ κ_raw j b) (Finset.mem_univ l))
  have hblock_decay : ∀ ξ ∈ 𝕏, ∀ k : ℕ,
      V (blockFeedbackState g M hM q ξ (k * M)) ≤ α^[k] (V ξ) := by
    intro ξ hξ k
    induction k with
    | zero => simp
    | succ k ih =>
        have hx_mem : blockFeedbackState g M hM q ξ (k * M) ∈ 𝕏 := hq.block_mem hξ k
        have hstep : blockFeedbackState g M hM q ξ ((k + 1) * M) =
            blockFeedbackState g M hM q (blockFeedbackState g M hM q ξ (k * M)) M := by
          rw [Nat.succ_mul, blockFeedbackState_mul_add g M hM q ξ k M le_rfl,
            blockFeedbackState_eq_rollout g M hM q _ le_rfl]
        rw [hstep, Function.iterate_succ_apply']
        refine (hdecay _ hx_mem).trans ?_
        have hV_nn : 0 ≤ V (blockFeedbackState g M hM q ξ (k * M)) :=
          (hα_lo.isClassK.nonneg (norm_nonneg _)).trans (hbounds _).1
        exact hα.monotoneOn hV_nn ((ODE.IsClassK.tendsto_iterate_zero hα hα_lt).1 k |>.nonneg
          ((hα_lo.isClassK.nonneg (norm_nonneg _)).trans (hbounds _).1)) ih
  let ζ : ℝ → ℝ → ℝ := ODE.linearInterpKL fun k r ↦ α^[k] (α_hi r)
  have hζ_KL : ODE.IsClassKL ζ :=
    ODE.isClassKL_linearInterp_iterate hα hα_hi.isClassK hα_lt
  let β_base : ℝ → ℝ → ℝ := fun r τ ↦ κ_max (ODE.classKInfInv α_lo (ζ r τ))
  have hβ_base_KL : ODE.IsClassKL β_base :=
    (hζ_KL.comp_outer (ODE.isClassKInf_classKInfInv hα_lo).isClassK).comp_outer hκ_max
  let β : ℝ → ℝ → ℝ := fun r t ↦ β_base r (max (t / (M : ℝ) - 1) 0)
  have hβ_KL : ODE.IsClassKL β := by
    refine ⟨fun t _ ↦ hβ_base_KL.isClassK_left (le_max_right _ _), fun r hr ↦ ⟨?_, ?_⟩⟩
    · intro t₁ _ t₂ _ hle
      exact hβ_base_KL.antitoneOn_right hr (le_max_right _ _) (le_max_right _ _)
        (max_le_max_right 0 (sub_le_sub_right (div_le_div_of_nonneg_right hle (by positivity)) 1))
    · have htend : Tendsto (fun t : ℝ ↦ max (t / (M : ℝ) - 1) 0) atTop atTop := by
        refine Filter.tendsto_atTop.mpr fun b ↦ ?_
        have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
        refine eventually_atTop.mpr ⟨(b + 1) * M, fun t ht ↦ ?_⟩
        refine le_trans ?_ (le_max_left _ _)
        rw [le_sub_iff_add_le, le_div_iff₀ hM_pos]
        exact ht
      exact (hβ_base_KL.tendsto_right hr).comp htend
  refine ⟨β, hβ_KL, fun ξ hξ t ↦ ?_⟩
  let k := t / M
  let l := t % M
  have hl : l < M := Nat.mod_lt t hM
  have hdecomp : k * M + l = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t M
  have hx_mem : blockFeedbackState g M hM q ξ (k * M) ∈ 𝕏 := hq.block_mem hξ k
  have hstep_norm : ‖blockFeedbackState g M hM q ξ t‖ ≤
      κ_max ‖blockFeedbackState g M hM q ξ (k * M)‖ := by
    rw [← hdecomp, blockFeedbackState_mul_add g M hM q ξ k l hl.le]
    exact (hκ_bound ⟨l, hl⟩ _ hx_mem).trans
      (Finset.le_sup' (fun j ↦ κ_raw j _) (Finset.mem_univ ⟨l, hl⟩))
  have hV_le : V (blockFeedbackState g M hM q ξ (k * M)) ≤ α^[k] (α_hi ‖ξ‖) := by
    refine (hblock_decay ξ hξ k).trans ?_
    exact ((ODE.IsClassK.tendsto_iterate_zero hα hα_lt).1 k).monotoneOn
      ((hα_lo.isClassK.nonneg (norm_nonneg _)).trans (hbounds ξ).1)
      (hα_hi.isClassK.nonneg (norm_nonneg _)) (hbounds ξ).2
  have hnorm_anchor : ‖blockFeedbackState g M hM q ξ (k * M)‖ ≤
      ODE.classKInfInv α_lo (α^[k] (α_hi ‖ξ‖)) := by
    rw [ODE.le_classKInfInv_iff hα_lo (norm_nonneg _)
      (((ODE.IsClassK.tendsto_iterate_zero hα hα_lt).1 k).nonneg
        (hα_hi.isClassK.nonneg (norm_nonneg _)))]
    exact (hbounds _).1.trans hV_le
  have hk_bound : max ((t : ℝ) / (M : ℝ) - 1) 0 ≤ (k : ℝ) := by
    refine max_le ?_ (Nat.cast_nonneg k)
    have hk_lt : (t : ℝ) < ((k + 1 : ℕ) : ℝ) * (M : ℝ) := by
      have : t < (k + 1) * M := by
        calc t = k * M + l := hdecomp.symm
          _ < k * M + M := Nat.add_lt_add_left hl (k * M)
          _ = (k + 1) * M := by rw [Nat.add_mul, Nat.one_mul]
      exact_mod_cast this
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    rw [div_sub_one hM_pos.ne', div_le_iff₀ hM_pos]
    push_cast at hk_lt
    linarith
  have hζ_mono : α^[k] (α_hi ‖ξ‖) ≤ ζ ‖ξ‖ (max ((t : ℝ) / (M : ℝ) - 1) 0) := by
    have hnat : ζ ‖ξ‖ (k : ℝ) = α^[k] (α_hi ‖ξ‖) := ODE.linearInterpKL_natCast _ _ k
    rw [← hnat]
    exact hζ_KL.antitoneOn_right (norm_nonneg ξ) (le_max_right _ _) (Nat.cast_nonneg k) hk_bound
  have hinv_mono : ODE.classKInfInv α_lo (α^[k] (α_hi ‖ξ‖)) ≤
      ODE.classKInfInv α_lo (ζ ‖ξ‖ (max ((t : ℝ) / (M : ℝ) - 1) 0)) :=
    (ODE.isClassKInf_classKInfInv hα_lo).isClassK.monotoneOn
      (((ODE.IsClassK.tendsto_iterate_zero hα hα_lt).1 k).nonneg
        (hα_hi.isClassK.nonneg (norm_nonneg _)))
      (hζ_KL.nonneg (norm_nonneg ξ) (le_max_right _ _)) hζ_mono
  exact hstep_norm.trans (hκ_max.monotoneOn (norm_nonneg _)
    (ODE.classKInfInv_nonneg hα_lo _) (hnorm_anchor.trans hinv_mono))

/-- Autonomous finite-step Lyapunov function (`fs-LF`) for `x(t + 1) = g_aut(x(t))`. -/
def IsFiniteStepLyapunov {E : Type*} [NormedAddCommGroup E]
    (g_aut : E → E) (M : ℕ) (V : E → ℝ) : Prop :=
  0 < M ∧ Continuous V ∧
  ∃ α_lo α_hi α : ℝ → ℝ, ODE.IsClassKInf α_lo ∧ ODE.IsClassKInf α_hi ∧ ODE.IsClassK α ∧
    (∀ s > (0 : ℝ), α s < s) ∧
    (∀ ξ, α_lo ‖ξ‖ ≤ V ξ ∧ V ξ ≤ α_hi ‖ξ‖) ∧
    (∀ ξ, V (g_aut^[M] ξ) ≤ α (V ξ))

theorem isFiniteStepLyapunov_def {E : Type*} [NormedAddCommGroup E]
    (g_aut : E → E) (M : ℕ) (V : E → ℝ) :
    IsFiniteStepLyapunov g_aut M V =
      (0 < M ∧ Continuous V ∧
        ∃ α_lo α_hi α : ℝ → ℝ, ODE.IsClassKInf α_lo ∧ ODE.IsClassKInf α_hi ∧ ODE.IsClassK α ∧
          (∀ s > (0 : ℝ), α s < s) ∧
          (∀ ξ, α_lo ‖ξ‖ ≤ V ξ ∧ V ξ ≤ α_hi ‖ξ‖) ∧
          (∀ ξ, V (g_aut^[M] ξ) ≤ α (V ξ))) := by rfl

/-- **Constructive converse finite-step Lyapunov theorem** (Geiselhart 2014c, Theorem 13):
if an autonomous system `x(t + 1) = g_aut(x(t))` satisfies a $\mathcal{KL}$ decay estimate
`‖g_aut^[t] ξ‖ ≤ β ‖ξ‖ t` with `β r M < r` for all `r > 0`, then for every `η ∈ K_∞`,
`V ξ := η ‖ξ‖` is a finite-step Lyapunov function with comparison bounds `η, η` and decay rate
`α := fun s ↦ η (β (ODE.classKInfInv η s) M)`. -/
theorem converse_finiteStepLyapunov {E : Type*} [NormedAddCommGroup E]
    {g_aut : E → E} {M : ℕ} (hM : 0 < M) {β : ℝ → ℝ → ℝ} (hβ : ODE.IsClassKL β)
    (hsol : ∀ ξ : E, ∀ t : ℕ, ‖g_aut^[t] ξ‖ ≤ β ‖ξ‖ t)
    (hβ_lt : ∀ r > (0 : ℝ), β r M < r)
    {η : ℝ → ℝ} (hη : ODE.IsClassKInf η) :
    let V : E → ℝ := fun ξ ↦ η ‖ξ‖
    let α : ℝ → ℝ := fun s ↦ η (β (ODE.classKInfInv η s) M)
    IsFiniteStepLyapunov g_aut M V ∧
      ODE.IsClassK α ∧ (∀ s > (0 : ℝ), α s < s) ∧
      (∀ ξ, V (g_aut^[M] ξ) ≤ α (V ξ)) := by
  intro V α
  have hη_cont : Continuous V :=
    hη.isClassK.continuousOn.comp_continuous continuous_norm fun x ↦ norm_nonneg x
  have hα_K : ODE.IsClassK α :=
    (hη.isClassK.comp (hβ.isClassK_left (Nat.cast_nonneg M))).comp
      (ODE.isClassKInf_classKInfInv hη).isClassK
  have hα_lt : ∀ s > (0 : ℝ), α s < s := fun s hs ↦ by
    have hr_pos : 0 < ODE.classKInfInv η s := (ODE.isClassKInf_classKInfInv hη).isClassK.pos hs
    have hlt := hβ_lt (ODE.classKInfInv η s) hr_pos
    have hη_lt := hη.isClassK.strictMonoOn
      (hβ.nonneg hr_pos.le (Nat.cast_nonneg M)) hr_pos.le hlt
    rwa [ODE.apply_classKInfInv hη hs.le] at hη_lt
  have hdec : ∀ ξ : E, V (g_aut^[M] ξ) ≤ α (V ξ) := fun ξ ↦ by
    have hbound : ‖g_aut^[M] ξ‖ ≤ β (ODE.classKInfInv η (η ‖ξ‖)) M := by
      simpa [ODE.classKInfInv_apply hη (norm_nonneg ξ)] using hsol ξ M
    exact hη.isClassK.monotoneOn (norm_nonneg _)
      (hβ.nonneg (ODE.classKInfInv_nonneg hη _) (Nat.cast_nonneg M)) hbound
  refine ⟨⟨hM, hη_cont, η, η, α, hη, hη, hα_K, hα_lt, fun ξ ↦ ⟨le_rfl, le_rfl⟩, hdec⟩,
    hα_K, hα_lt, hdec⟩

end FiniteStepControl

/-! ## 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open scoped Matrix

private noncomputable def twoStepLinearMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 6 / 5
    | 0, 1 => -10
    | 1, 0 => 1 / 20
    | 1, 1 => -6 / 5

private lemma twoStepLinearMat_sq :
    twoStepLinearMat * twoStepLinearMat = (47 / 50 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoStepLinearMat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **Non-vacuity and horizon-sharpness witness**: for the planar linear system
`x⁺ = A x` with `A = [[1.2, -10], [0.05, -1.2]]`, `A² = 0.94 I₂`, so `V(x) = ‖x‖²` is a valid
two-step finite-step Lyapunov function (`IsFiniteStepLyapunov g 2 V` with decay `(47/50)^2 < 1`),
whereas `V(A e₀) > V(e₀)` shows `V` is not a one-step Lyapunov function. -/
theorem exists_twoStepContraction_oneStepExpansion_witness :
    ∃ (g_aut : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (V : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsFiniteStepLyapunov g_aut 2 V ∧
      ∃ x₀ : EuclideanSpace ℝ (Fin 2), V x₀ < V (g_aut x₀) := by
  let g_aut : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 (twoStepLinearMat *ᵥ x.ofLp)
  let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hg_two : ∀ x : EuclideanSpace ℝ (Fin 2), g_aut (g_aut x) = (47 / 50 : ℝ) • x := fun x ↦ by
    apply WithLp.ofLp_injective 2
    change twoStepLinearMat *ᵥ (twoStepLinearMat *ᵥ x.ofLp) = (47 / 50 : ℝ) • x.ofLp
    rw [Matrix.mulVec_mulVec, twoStepLinearMat_sq, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hα_lo : ODE.IsClassKInf (fun r : ℝ ↦ r ^ 2) := ODE.isClassKInf_pow two_ne_zero
  have hα : ODE.IsClassK (fun s : ℝ ↦ (47 / 50 : ℝ) ^ 2 * s) :=
    ODE.isClassK_mul_left (by norm_num)
  refine ⟨g_aut, V, ⟨by decide, continuous_norm.pow 2, _, _, _, hα_lo, hα_lo, hα,
    fun s hs ↦ by nlinarith, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun x ↦ ?_⟩,
    EuclideanSpace.single 0 1, ?_⟩
  · change ‖g_aut (g_aut x)‖ ^ 2 ≤ (47 / 50 : ℝ) ^ 2 * ‖x‖ ^ 2
    rw [hg_two, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
  · have hnorm_x₀ : V (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
      have h1norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = ‖(1 : ℝ)‖ :=
        PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) 0 1
      dsimp only [V]
      rw [h1norm]
      norm_num
    have hnorm_gx₀ : (1 : ℝ) < V (g_aut (EuclideanSpace.single 0 1)) := by
      have hsq : ‖g_aut (EuclideanSpace.single 0 (1 : ℝ))‖ ^ 2 =
          ∑ i : Fin 2, ‖(twoStepLinearMat *ᵥ (EuclideanSpace.single 0 (1 : ℝ)).ofLp) i‖ ^ 2 := by
        simpa [g_aut] using EuclideanSpace.norm_sq_eq (g_aut (EuclideanSpace.single 0 1))
      have h0 : (twoStepLinearMat *ᵥ (EuclideanSpace.single 0 (1 : ℝ)).ofLp) 0 = 6 / 5 := by
        simp [twoStepLinearMat, Matrix.mulVec, dotProduct]
      have h1 : (twoStepLinearMat *ᵥ (EuclideanSpace.single 0 (1 : ℝ)).ofLp) 1 = 1 / 20 := by
        simp [twoStepLinearMat, Matrix.mulVec, dotProduct]
      dsimp only [V]
      rw [hsq, Fin.sum_univ_two, h0, h1]
      norm_num
    linarith

end Witnesses

end Dynamics
