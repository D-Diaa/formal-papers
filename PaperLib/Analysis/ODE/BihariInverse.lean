module

public import PaperLib.Analysis.ODE.BihariOsgood
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Inverse Bihari Primitive and Measurable--$L^1$ Bihari--Osgood Integral Inequality

This module develops the inverse Bihari transform $\Theta^{-1}$ associated with an Osgood modulus
`ω : ℝ → ℝ` (`ODE.IsOsgoodModulus ω`) and reference point `r₀ > 0`, and establishes the general
measurable-function, $L^1$-weight Bihari--Osgood integral inequality for arbitrary initial bounds
`a ≥ 0` (including the degenerate regime `a = 0` where $\Theta(0^+) = -\infty$ and
$\Theta^{-1}(-\infty) = 0$).

## Main declarations

* `ODE.bihariUpperLimit`: the upper asymptotic limit $\Theta(+\infty) \in (-\infty, +\infty]$ of
  `ODE.bihariPrimitive ω r₀` on `(0, ∞)`.
* `ODE.bihariInverse`, `ODE.bihariInverseEReal`: the inverse Bihari transform $\Theta^{-1}$ on
  `ℝ` (for $z < \Theta(+\infty)$) and on `EReal` (sending $\bot = -\infty$ to `0`).
* `ODE.bihariPrimitive_bihariInverse`, `ODE.bihariInverse_bihariPrimitive`,
  `ODE.strictMonoOn_bihariInverse`, `ODE.continuousOn_bihariInverse`,
  `ODE.hasDerivAt_bihariInverse`, `ODE.tendsto_bihariInverse_atBot`:
  two-sided inversion, strict monotonicity, continuity, derivative formula
  $(\Theta^{-1})'(z) = \omega(\Theta^{-1}(z))$, and limit $\lim_{z \to -\infty} \Theta^{-1}(z) = 0$.
* `ODE.le_bihariInverse_of_le_add_integral`:
  the measurable-$u$, $L^1$-$\beta$, $a \ge 0$ Bihari--Osgood inequality
  $u(s) \le \Theta^{-1}(\Theta(a) + \int_t^s \beta(r)\,dr)$.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

section BihariInverseDefs

/-- The upper asymptotic value `⨆ y > 0, (bihariPrimitive ω r₀ y : EReal)` of the Bihari
reciprocal primitive `ODE.bihariPrimitive ω r₀` on `(0, ∞)`. -/
@[expose] noncomputable def bihariUpperLimit (ω : ℝ → ℝ) (r₀ : ℝ) : EReal :=
  ⨆ (y : ℝ) (_ : 0 < y), (bihariPrimitive ω r₀ y : EReal)

/-- Definitional unfolding of `ODE.bihariUpperLimit`. -/
theorem bihariUpperLimit_def (ω : ℝ → ℝ) (r₀ : ℝ) :
    bihariUpperLimit ω r₀ = ⨆ (y : ℝ) (_ : 0 < y), (bihariPrimitive ω r₀ y : EReal) := rfl

/-- The **inverse Bihari transform** `Θ⁻¹(z) = sSup {y > 0 | bihariPrimitive ω r₀ y ≤ z}`. -/
@[expose] noncomputable def bihariInverse (ω : ℝ → ℝ) (r₀ z : ℝ) : ℝ :=
  sSup {y : ℝ | 0 < y ∧ bihariPrimitive ω r₀ y ≤ z}

/-- Definitional unfolding of `ODE.bihariInverse`. -/
theorem bihariInverse_def (ω : ℝ → ℝ) (r₀ z : ℝ) :
    bihariInverse ω r₀ z = sSup {y : ℝ | 0 < y ∧ bihariPrimitive ω r₀ y ≤ z} := rfl

/-- Extended inverse Bihari transform on `EReal`, mapping `-∞` (`⊥`) to `0` and finite `z : ℝ`
to `ODE.bihariInverse ω r₀ z`. -/
@[expose] noncomputable def bihariInverseEReal (ω : ℝ → ℝ) (r₀ : ℝ) (z : EReal) : ℝ :=
  match z with
  | ⊥ => 0
  | ⊤ => 0
  | (r : ℝ) => bihariInverse ω r₀ r

/-- Evaluation of `ODE.bihariInverseEReal` at `-∞` (`⊥`). -/
@[simp, grind =]
theorem bihariInverseEReal_bot (ω : ℝ → ℝ) (r₀ : ℝ) : bihariInverseEReal ω r₀ ⊥ = 0 := rfl

/-- Evaluation of `ODE.bihariInverseEReal` at a finite real value `(r : EReal)`. -/
@[simp, grind =]
theorem bihariInverseEReal_coe (ω : ℝ → ℝ) (r₀ r : ℝ) :
    bihariInverseEReal ω r₀ (r : EReal) = bihariInverse ω r₀ r := rfl

end BihariInverseDefs

section BihariInverseAPI

private lemma isOsgoodModulus_continuousOn_Ioi {ω : ℝ → ℝ} (hω : IsOsgoodModulus ω) :
    ContinuousOn ω (Ioi (0 : ℝ)) :=
  (isOsgoodModulus_iff.mp hω).1.mono Ioi_subset_Ici_self

private lemma isOsgoodModulus_pos {ω : ℝ → ℝ} (hω : IsOsgoodModulus ω) {r : ℝ} (hr : 0 < r) :
    0 < ω r :=
  (isOsgoodModulus_iff.mp hω).2.2.2.1 r hr

/-- For any positive `y > 0`, `(bihariPrimitive ω r₀ y : EReal) < bihariUpperLimit ω r₀`. -/
theorem coe_bihariPrimitive_lt_bihariUpperLimit {ω : ℝ → ℝ} (hω : IsOsgoodModulus ω)
    {r₀ y : ℝ} (hr₀ : 0 < r₀) (hy : 0 < y) :
    (bihariPrimitive ω r₀ y : EReal) < bihariUpperLimit ω r₀ := by
  have hy1 : 0 < y + 1 := by linarith
  have hlt : bihariPrimitive ω r₀ y < bihariPrimitive ω r₀ (y + 1) :=
    strictMonoOn_bihariPrimitive hr₀ (isOsgoodModulus_continuousOn_Ioi hω)
      (fun _ hr ↦ isOsgoodModulus_pos hω hr) hy hy1 (by linarith)
  have hle : (bihariPrimitive ω r₀ (y + 1) : EReal) ≤ bihariUpperLimit ω r₀ :=
    le_iSup₂_of_le (y + 1) hy1 le_rfl
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt) hle

private lemma tendsto_bihariPrimitive_nhdsGT_zero {ω : ℝ → ℝ} (hω : IsOsgoodModulus ω)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Tendsto (bihariPrimitive ω r₀) (𝓝[>] (0 : ℝ)) atBot := by
  have hdiv := (isOsgoodModulus_iff.mp hω).2.2.2.2 r₀ hr₀
  have hneg : Tendsto (fun ε ↦ -(∫ r in ε..r₀, (ω r)⁻¹)) (𝓝[>] (0 : ℝ)) atBot :=
    tendsto_neg_atTop_atBot.comp hdiv
  refine hneg.congr fun ε ↦ ?_
  rw [bihariPrimitive_def, intervalIntegral.integral_symm]
  ring

private lemma exists_bihariPrimitive_eq {ω : ℝ → ℝ} (hω : IsOsgoodModulus ω)
    {r₀ z : ℝ} (hr₀ : 0 < r₀) (hz : (z : EReal) < bihariUpperLimit ω r₀) :
    ∃ y : ℝ, 0 < y ∧ bihariPrimitive ω r₀ y = z := by
  obtain ⟨y₂, hy₂_pos, hy₂_gt⟩ : ∃ y₂ : ℝ, 0 < y₂ ∧ z < bihariPrimitive ω r₀ y₂ := by
    by_contra! hall
    have hle : bihariUpperLimit ω r₀ ≤ (z : EReal) :=
      iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr (hall y hy)
    exact not_lt_of_ge hle hz
  have hbot := tendsto_bihariPrimitive_nhdsGT_zero hω hr₀
  have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), bihariPrimitive ω r₀ y < z :=
    hbot.eventually (eventually_lt_atBot z)
  obtain ⟨y₁, hy₁_lt, hy₁_mem⟩ := (hev.and self_mem_nhdsWithin).exists
  have hy₁_pos : 0 < y₁ := hy₁_mem
  have hy₁_le_y₂ : y₁ ≤ y₂ := by
    by_contra! hy₂_lt_y₁
    have hmono := strictMonoOn_bihariPrimitive hr₀ (isOsgoodModulus_continuousOn_Ioi hω)
      (fun _ hr ↦ isOsgoodModulus_pos hω hr) hy₂_pos hy₁_pos hy₂_lt_y₁
    linarith
  have hcont : ContinuousOn (bihariPrimitive ω r₀) (Icc y₁ y₂) := by
    intro y hy
    exact (hasDerivAt_bihariPrimitive hr₀ (hy₁_pos.trans_le hy.1)
      (isOsgoodModulus_continuousOn_Ioi hω)
      (fun _ hr ↦ isOsgoodModulus_pos hω hr)).continuousAt.continuousWithinAt
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hy₁_le_y₂ hcont ⟨hy₁_lt.le, hy₂_gt.le⟩
  exact ⟨y, hy₁_pos.trans_le hy_mem.1, hy_eq⟩

/-- Right-inverse identity `bihariPrimitive ω r₀ (bihariInverse ω r₀ z) = z` and positivity
`0 < bihariInverse ω r₀ z` for every `z` below `bihariUpperLimit ω r₀`. -/
theorem bihariPrimitive_bihariInverse {ω : ℝ → ℝ} (hω : IsOsgoodModulus ω)
    {r₀ z : ℝ} (hr₀ : 0 < r₀) (hz : (z : EReal) < bihariUpperLimit ω r₀) :
    0 < bihariInverse ω r₀ z ∧ bihariPrimitive ω r₀ (bihariInverse ω r₀ z) = z := by
  obtain ⟨y₀, hy₀_pos, hy₀_eq⟩ := exists_bihariPrimitive_eq hω hr₀ hz
  have hstrict := strictMonoOn_bihariPrimitive hr₀ (isOsgoodModulus_continuousOn_Ioi hω)
    (fun _ hr ↦ isOsgoodModulus_pos hω hr)
  have hset_eq : {y : ℝ | 0 < y ∧ bihariPrimitive ω r₀ y ≤ z} = Ioc (0 : ℝ) y₀ := by
    ext y
    simp only [mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨hy_pos, hy_le⟩
      refine ⟨hy_pos, ?_⟩
      by_contra! hy₀_lt_y
      have := hstrict hy₀_pos hy_pos hy₀_lt_y
      linarith
    · rintro ⟨hy_pos, hy_le_y₀⟩
      refine ⟨hy_pos, ?_⟩
      calc bihariPrimitive ω r₀ y ≤ bihariPrimitive ω r₀ y₀ :=
            hstrict.monotoneOn hy_pos hy₀_pos hy_le_y₀
        _ = z := hy₀_eq
  rw [bihariInverse_def, hset_eq, csSup_Ioc hy₀_pos]
  exact ⟨hy₀_pos, hy₀_eq⟩

/-- Left-inverse identity `bihariInverse ω r₀ (bihariPrimitive ω r₀ y) = y` for every `y > 0`. -/
theorem bihariInverse_bihariPrimitive {ω : ℝ → ℝ} (hω : IsOsgoodModulus ω)
    {r₀ y : ℝ} (hr₀ : 0 < r₀) (hy : 0 < y) :
    bihariInverse ω r₀ (bihariPrimitive ω r₀ y) = y := by
  have hz := coe_bihariPrimitive_lt_bihariUpperLimit hω hr₀ hy
  obtain ⟨hpos, heq⟩ := bihariPrimitive_bihariInverse hω hr₀ hz
  exact (strictMonoOn_bihariPrimitive hr₀ (isOsgoodModulus_continuousOn_Ioi hω)
    (fun _ hr ↦ isOsgoodModulus_pos hω hr)).injOn hpos hy heq

/-- Strict monotonicity of `ODE.bihariInverse ω r₀` on `{z | (z : EReal) < bihariUpperLimit ω r₀}`.
-/
theorem strictMonoOn_bihariInverse {ω : ℝ → ℝ} (hω : IsOsgoodModulus ω)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    StrictMonoOn (bihariInverse ω r₀) {z : ℝ | (z : EReal) < bihariUpperLimit ω r₀} := by
  intro z₁ hz₁ z₂ hz₂ hz₁₂
  obtain ⟨hy₁_pos, hy₁_eq⟩ := bihariPrimitive_bihariInverse hω hr₀ hz₁
  obtain ⟨hy₂_pos, hy₂_eq⟩ := bihariPrimitive_bihariInverse hω hr₀ hz₂
  by_contra! hle
  have hmono := (strictMonoOn_bihariPrimitive hr₀ (isOsgoodModulus_continuousOn_Ioi hω)
    (fun _ hr ↦ isOsgoodModulus_pos hω hr)).monotoneOn hy₂_pos hy₁_pos hle
  linarith

/-- Monotonicity of `ODE.bihariInverse ω r₀` on `{z | (z : EReal) < bihariUpperLimit ω r₀}`. -/
theorem monotoneOn_bihariInverse {ω : ℝ → ℝ} (hω : IsOsgoodModulus ω) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    MonotoneOn (bihariInverse ω r₀) {z : ℝ | (z : EReal) < bihariUpperLimit ω r₀} :=
  (strictMonoOn_bihariInverse hω hr₀).monotoneOn

/-- Derivative law `(bihariInverse ω r₀)'(z) = ω (bihariInverse ω r₀ z)` for every `z` below
`bihariUpperLimit ω r₀`. -/
theorem hasDerivAt_bihariInverse {ω : ℝ → ℝ} (hω : IsOsgoodModulus ω)
    {r₀ z : ℝ} (hr₀ : 0 < r₀) (hz : (z : EReal) < bihariUpperLimit ω r₀) :
    HasDerivAt (bihariInverse ω r₀) (ω (bihariInverse ω r₀ z)) z := by
  obtain ⟨hy_pos, hy_eq⟩ := bihariPrimitive_bihariInverse hω hr₀ hz
  have hωy_pos : 0 < ω (bihariInverse ω r₀ z) := isOsgoodModulus_pos hω hy_pos
  have hderiv_prim : HasDerivAt (bihariPrimitive ω r₀) (ω (bihariInverse ω r₀ z))⁻¹
      (bihariInverse ω r₀ z) :=
    hasDerivAt_bihariPrimitive hr₀ hy_pos (isOsgoodModulus_continuousOn_Ioi hω)
      (fun _ hr ↦ isOsgoodModulus_pos hω hr)
  have h_open : {w : ℝ | (w : EReal) < bihariUpperLimit ω r₀} ∈ 𝓝 z :=
    (isOpen_lt continuous_coe_real_ereal continuous_const).mem_nhds hz
  have hcont_inv : ContinuousAt (bihariInverse ω r₀) z := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let y := bihariInverse ω r₀ z
    let y₁ := max (y / 2) (y - ε / 2)
    let y₂ := y + ε / 2
    have hy₁_pos : 0 < y₁ := lt_max_of_lt_left (half_pos hy_pos)
    have hy₁_lt : y₁ < y := max_lt (half_lt_self hy_pos) (by linarith)
    have hy₂_gt : y < y₂ := by dsimp [y₂]; linarith
    have hstrict := strictMonoOn_bihariPrimitive hr₀ (isOsgoodModulus_continuousOn_Ioi hω)
      (fun _ hr ↦ isOsgoodModulus_pos hω hr)
    let z₁ := bihariPrimitive ω r₀ y₁
    let z₂ := bihariPrimitive ω r₀ y₂
    have hz₁_lt : z₁ < z := hy_eq ▸ hstrict hy₁_pos hy_pos hy₁_lt
    have hz₂_gt : z < z₂ := hy_eq ▸ hstrict hy_pos (hy_pos.trans hy₂_gt) hy₂_gt
    have hz₂_lim : (z₂ : EReal) < bihariUpperLimit ω r₀ :=
      coe_bihariPrimitive_lt_bihariUpperLimit hω hr₀ (hy_pos.trans hy₂_gt)
    refine ⟨min (z - z₁) (z₂ - z), lt_min (sub_pos.mpr hz₁_lt) (sub_pos.mpr hz₂_gt), ?_⟩
    intro w hw
    rw [Real.dist_eq] at hw ⊢
    have hw_gt : z₁ < w := by linarith [(abs_lt.mp hw).1, min_le_left (z - z₁) (z₂ - z)]
    have hw_lt : w < z₂ := by linarith [(abs_lt.mp hw).2, min_le_right (z - z₁) (z₂ - z)]
    have hw_lim : (w : EReal) < bihariUpperLimit ω r₀ :=
      lt_trans (EReal.coe_lt_coe_iff.mpr hw_lt) hz₂_lim
    have hmono := monotoneOn_bihariInverse hω hr₀
    have hinv_le : bihariInverse ω r₀ w ≤ y₂ := by
      have := hmono hw_lim hz₂_lim hw_lt.le
      rwa [bihariInverse_bihariPrimitive hω hr₀ (hy_pos.trans hy₂_gt)] at this
    have hz₁_lim : (z₁ : EReal) < bihariUpperLimit ω r₀ :=
      coe_bihariPrimitive_lt_bihariUpperLimit hω hr₀ hy₁_pos
    have hinv_ge : y₁ ≤ bihariInverse ω r₀ w := by
      have := hmono hz₁_lim hw_lim hw_gt.le
      rwa [bihariInverse_bihariPrimitive hω hr₀ hy₁_pos] at this
    have hy₁_ge : y - ε / 2 ≤ y₁ := le_max_right _ _
    have hy_eq_def : bihariInverse ω r₀ z = y := rfl
    rw [hy_eq_def]
    exact abs_lt.mpr ⟨by linarith, by dsimp [y₂] at hinv_le; linarith⟩
  have hleft : ∀ᶠ w in 𝓝 z, bihariPrimitive ω r₀ (bihariInverse ω r₀ w) = w :=
    Filter.eventually_of_mem h_open fun w hw ↦ (bihariPrimitive_bihariInverse hω hr₀ hw).2
  have hres := HasDerivAt.of_local_left_inverse hcont_inv hderiv_prim
    (inv_ne_zero hωy_pos.ne') hleft
  simpa using hres

/-- Continuity of `ODE.bihariInverse ω r₀` on `{z | (z : EReal) < bihariUpperLimit ω r₀}`. -/
theorem continuousOn_bihariInverse {ω : ℝ → ℝ} (hω : IsOsgoodModulus ω) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContinuousOn (bihariInverse ω r₀) {z : ℝ | (z : EReal) < bihariUpperLimit ω r₀} :=
  fun _ hz ↦ (hasDerivAt_bihariInverse hω hr₀ hz).continuousAt.continuousWithinAt

/-- Limit `Tendsto (bihariInverse ω r₀) atBot (𝓝 0)` as `z → -∞`. -/
theorem tendsto_bihariInverse_atBot {ω : ℝ → ℝ} (hω : IsOsgoodModulus ω) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Tendsto (bihariInverse ω r₀) atBot (𝓝 (0 : ℝ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let y₀ := min (ε / 2) r₀
  have hy₀_pos : 0 < y₀ := lt_min (half_pos hε) hr₀
  let z₀ := bihariPrimitive ω r₀ y₀
  have hz₀_lim : (z₀ : EReal) < bihariUpperLimit ω r₀ :=
    coe_bihariPrimitive_lt_bihariUpperLimit hω hr₀ hy₀_pos
  filter_upwards [eventually_le_atBot z₀] with z hz
  have hz_lim : (z : EReal) < bihariUpperLimit ω r₀ :=
    lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hz) hz₀_lim
  obtain ⟨hy_pos, _⟩ := bihariPrimitive_bihariInverse hω hr₀ hz_lim
  have hle_y₀ : bihariInverse ω r₀ z ≤ y₀ := by
    have := monotoneOn_bihariInverse hω hr₀ hz_lim hz₀_lim hz
    rwa [bihariInverse_bihariPrimitive hω hr₀ hy₀_pos] at this
  rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]
  exact lt_of_le_of_lt (hle_y₀.trans (min_le_left _ _)) (half_lt_self hε)

end BihariInverseAPI

section MeasurableBihariOsgood

private lemma bihari_eps_envelope_bound {u β ω : ℝ → ℝ} {t T a r₀ ε : ℝ}
    (htT : t < T) (ha : 0 ≤ a)
    (hu₀ : ∀ s ∈ Icc t T, 0 ≤ u s)
    (hβ_int : IntervalIntegrable β volume t T)
    (hβ₀ : ∀ r ∈ Icc t T, 0 ≤ β r)
    (hω : IsOsgoodModulus ω)
    (hf_int : IntervalIntegrable (fun r ↦ β r * ω (u r)) volume t T)
    (hle : ∀ s ∈ Icc t T, u s ≤ a + ∫ r in t..s, β r * ω (u r))
    (hε : 0 < ε) :
    ∀ s ∈ Icc t T,
      bihariPrimitive (fun r ↦ ω (max r 0) + ε) r₀ (a + ∫ r in t..s, β r * ω (u r)) ≤
        bihariPrimitive (fun r ↦ ω (max r 0) + ε) r₀ a + ∫ r in t..s, β r := by
  obtain ⟨hωc, hωm, hω0, _, _⟩ := isOsgoodModulus_iff.mp hω
  let ωε : ℝ → ℝ := fun r ↦ ω (max r 0) + ε
  have hωε_cont : Continuous ωε :=
    (hωc.comp_continuous (continuous_id.max continuous_const) fun _ ↦
      Set.mem_Ici.mpr (le_max_right _ _)).add continuous_const
  have hωε_pos : ∀ r : ℝ, 0 < ωε r := fun r ↦ by
    have hnonneg : 0 ≤ ω (max r 0) :=
      calc (0 : ℝ) = ω 0 := hω0.symm
        _ ≤ ω (max r 0) :=
          hωm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_max_right r 0)) (le_max_right r 0)
    dsimp [ωε]; linarith
  have hprim_deriv : ∀ y : ℝ, HasDerivAt (bihariPrimitive ωε r₀) (ωε y)⁻¹ y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hωε_cont.inv₀ fun r ↦ (hωε_pos r).ne').intervalIntegrable r₀ y)
      ((hωε_cont.inv₀ fun r ↦ (hωε_pos r).ne').stronglyMeasurableAtFilter volume (𝓝 y))
      ((hωε_cont.inv₀ fun r ↦ (hωε_pos r).ne').continuousAt)
  have hprim_mono : Monotone (bihariPrimitive ωε r₀) :=
    monotone_of_deriv_nonneg (fun y ↦ (hprim_deriv y).differentiableAt) fun y ↦ by
      rw [(hprim_deriv y).deriv]
      exact inv_nonneg.mpr (hωε_pos y).le
  let f : ℝ → ℝ := fun r ↦ β r * ω (u r)
  have hf₀ : ∀ r ∈ Icc t T, 0 ≤ f r := fun r hr ↦ by
    have hωu : 0 ≤ ω (u r) := by
      rw [← hω0]
      exact hωm (Set.mem_Ici.mpr le_rfl) (hu₀ r hr) (hu₀ r hr)
    exact mul_nonneg (hβ₀ r hr) hωu
  let U : ℝ → ℝ := fun s ↦ a + ∫ r in t..s, f r
  intro s hs
  have h_delta : ∀ δ > 0,
      bihariPrimitive ωε r₀ (U s) ≤
        bihariPrimitive ωε r₀ (a + δ) + (∫ r in t..s, β r) + δ / ε := by
    intro δ hδ
    have hf_on : IntegrableOn f (Icc t T) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htT.le).mp hf_int
    obtain ⟨g₀, _, hg₀_dist, hg₀_cont, _⟩ :=
      hf_on.exists_hasCompactSupport_integral_sub_le hδ
    let g : ℝ → ℝ := fun r ↦ max (g₀ r) 0
    have hg_cont : Continuous g := hg₀_cont.max continuous_const
    have hg_nonneg : ∀ r, 0 ≤ g r := fun r ↦ le_max_right _ _
    have hg_dist : ∫ r in Icc t T, |f r - g r| ≤ δ := by
      refine (MeasureTheory.setIntegral_mono_on
        (hf_on.sub hg_cont.integrableOn_Icc).norm
        (hf_on.sub hg₀_cont.integrableOn_Icc).norm
        measurableSet_Icc fun r hr ↦ ?_).trans hg₀_dist
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp [g]
      rcases le_total 0 (g₀ r) with hge | hle0
      · rw [max_eq_left hge]
      · rw [max_eq_right hle0, sub_zero, abs_of_nonneg (hf₀ r hr)]
        linarith [le_abs_self (f r - g₀ r)]
    let Uδ : ℝ → ℝ := fun r ↦ a + δ + ∫ τ in t..r, g τ
    have hUδ_ge : ∀ r ∈ Icc t T, U r ≤ Uδ r := by
      intro r hr
      have hint_sub : ∫ τ in t..r, (f τ - g τ) ≤ δ := by
        calc ∫ τ in t..r, (f τ - g τ)
          _ ≤ ∫ τ in t..r, |f τ - g τ| :=
            intervalIntegral.integral_mono_on hr.1
              ((hf_int.sub (hg_cont.intervalIntegrable t T)).mono_set
                (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hr.1 hr.2)))
              ((hf_int.sub (hg_cont.intervalIntegrable t T)).abs.mono_set
                (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hr.1 hr.2)))
              fun τ _ ↦ le_abs_self _
          _ = ∫ τ in Ioc t r, |f τ - g τ| :=
            intervalIntegral.integral_of_le hr.1
          _ ≤ ∫ τ in Icc t T, |f τ - g τ| :=
            MeasureTheory.setIntegral_mono_set
              (hf_on.sub hg_cont.integrableOn_Icc).norm
              (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2)).eventuallySubset
          _ ≤ δ := hg_dist
      have hsub_eq : (∫ τ in t..r, f τ) - (∫ τ in t..r, g τ) = ∫ τ in t..r, (f τ - g τ) :=
        (intervalIntegral.integral_sub
          (hf_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hr.1 hr.2)))
          (hg_cont.intervalIntegrable t r)).symm
      dsimp [U, Uδ]; linarith
    have hUδ_pos : ∀ r ∈ Icc t T, 0 < Uδ r := fun r hr ↦ by
      have : 0 ≤ ∫ τ in t..r, g τ :=
        intervalIntegral.integral_nonneg hr.1 fun τ _ ↦ hg_nonneg τ
      dsimp [Uδ]; linarith
    have hUδ_deriv : ∀ r : ℝ, HasDerivAt Uδ (g r) r := fun r ↦
      (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable t r)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hg_cont.continuousAt).const_add (a + δ)
    have hcomp_deriv : ∀ r : ℝ,
        HasDerivAt (fun τ ↦ bihariPrimitive ωε r₀ (Uδ τ)) ((ωε (Uδ r))⁻¹ * g r) r := fun r ↦
      (hprim_deriv (Uδ r)).comp r (hUδ_deriv r)
    have hcomp_cont : Continuous (fun r ↦ (ωε (Uδ r))⁻¹ * g r) :=
      ((hωε_cont.inv₀ fun r ↦ (hωε_pos r).ne').comp
        (continuous_iff_continuousAt.mpr fun r ↦ (hUδ_deriv r).continuousAt)).mul hg_cont
    have hftc : ∫ r in t..s, (ωε (Uδ r))⁻¹ * g r =
        bihariPrimitive ωε r₀ (Uδ s) - bihariPrimitive ωε r₀ (a + δ) := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hcomp_deriv r) (hcomp_cont.intervalIntegrable t s)
      have hUt : Uδ t = a + δ := by simp [Uδ]
      rwa [hUt] at h1
    have h_int_bound : ∫ r in t..s, (ωε (Uδ r))⁻¹ * g r ≤
        (∫ r in t..s, β r) + δ / ε := by
      have h_rhs_int : IntervalIntegrable (fun r ↦ β r + ε⁻¹ * |f r - g r|) volume t s :=
        (hβ_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2))).add
          (((hf_int.sub (hg_cont.intervalIntegrable t T)).abs.mono_set
            (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2))).const_mul ε⁻¹)
      have h_mono_int := intervalIntegral.integral_mono_on hs.1
        (hcomp_cont.intervalIntegrable t s) h_rhs_int
        (fun r hr ↦ by
          have hrT : r ∈ Icc t T := ⟨hr.1, hr.2.trans hs.2⟩
          have hu_le_Uδ : u r ≤ Uδ r := (hle r hrT).trans (hUδ_ge r hrT)
          have hmax_Uδ : max (Uδ r) 0 = Uδ r := max_eq_left (hUδ_pos r hrT).le
          have hω_le : ω (u r) ≤ ωε (Uδ r) := by
            have h1 := hωm (hu₀ r hrT) (Set.mem_Ici.mpr (hUδ_pos r hrT).le) hu_le_Uδ
            dsimp [ωε]; rw [hmax_Uδ]; linarith
          have hf_le : f r ≤ β r * ωε (Uδ r) :=
            mul_le_mul_of_nonneg_left hω_le (hβ₀ r hrT)
          have hg_le : g r ≤ β r * ωε (Uδ r) + |f r - g r| := by
            have h1 := le_abs_self (g r - f r)
            rw [abs_sub_comm] at h1
            linarith
          have hinv_pos : 0 < (ωε (Uδ r))⁻¹ := inv_pos.mpr (hωε_pos (Uδ r))
          have hinv_le : (ωε (Uδ r))⁻¹ ≤ ε⁻¹ := by
            refine inv_anti₀ hε ?_
            have hnonneg : 0 ≤ ω (max (Uδ r) 0) :=
              calc (0 : ℝ) = ω 0 := hω0.symm
                _ ≤ ω (max (Uδ r) 0) :=
                  hωm (Set.mem_Ici.mpr le_rfl)
                    (Set.mem_Ici.mpr (le_max_right (Uδ r) (0 : ℝ)))
                    (le_max_right (Uδ r) (0 : ℝ))
            dsimp [ωε]; linarith
          have hmul_inv : (ωε (Uδ r))⁻¹ * (β r * ωε (Uδ r)) = β r := by
            field_simp [(hωε_pos (Uδ r)).ne']
          calc (ωε (Uδ r))⁻¹ * g r
            _ ≤ (ωε (Uδ r))⁻¹ * (β r * ωε (Uδ r) + |f r - g r|) :=
              mul_le_mul_of_nonneg_left hg_le hinv_pos.le
            _ = (ωε (Uδ r))⁻¹ * (β r * ωε (Uδ r)) + (ωε (Uδ r))⁻¹ * |f r - g r| := by ring
            _ = β r + (ωε (Uδ r))⁻¹ * |f r - g r| := by rw [hmul_inv]
            _ ≤ β r + ε⁻¹ * |f r - g r| := by gcongr)
      have h_split : ∫ r in t..s, (β r + ε⁻¹ * |f r - g r|) =
          (∫ r in t..s, β r) + ε⁻¹ * (∫ r in t..s, |f r - g r|) := by
        rw [intervalIntegral.integral_add
          (hβ_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)))
          (((hf_int.sub (hg_cont.intervalIntegrable t T)).abs.mono_set
            (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2))).const_mul ε⁻¹),
          intervalIntegral.integral_const_mul]
      have h_err : ∫ r in t..s, |f r - g r| ≤ δ := by
        calc ∫ r in t..s, |f r - g r|
          _ = ∫ r in Ioc t s, |f r - g r| := intervalIntegral.integral_of_le hs.1
          _ ≤ ∫ r in Icc t T, |f r - g r| :=
            MeasureTheory.setIntegral_mono_set
              (hf_on.sub hg_cont.integrableOn_Icc).norm
              (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)).eventuallySubset
          _ ≤ δ := hg_dist
      have h_mul : ε⁻¹ * (∫ r in t..s, |f r - g r|) ≤ δ / ε := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left h_err (inv_nonneg.mpr hε.le)
      linarith
    have h_prim_le : bihariPrimitive ωε r₀ (U s) ≤ bihariPrimitive ωε r₀ (Uδ s) :=
      hprim_mono (hUδ_ge s hs)
    linarith
  have htend_rhs : Tendsto
      (fun δ : ℝ ↦ bihariPrimitive ωε r₀ (a + δ) + (∫ r in t..s, β r) + δ / ε)
      (𝓝[>] (0 : ℝ))
      (𝓝 (bihariPrimitive ωε r₀ a + (∫ r in t..s, β r))) := by
    have h_add : Tendsto (fun δ : ℝ ↦ a + δ) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
    have h1 : Tendsto (fun δ : ℝ ↦ bihariPrimitive ωε r₀ (a + δ))
        (𝓝[>] (0 : ℝ)) (𝓝 (bihariPrimitive ωε r₀ a)) :=
      ((hprim_deriv a).continuousAt).tendsto.comp h_add
    have h2 : Tendsto (fun δ : ℝ ↦ δ / ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using
        ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds).div_const ε
    simpa using (h1.add tendsto_const_nhds).add h2
  exact ge_of_tendsto htend_rhs (eventually_nhdsWithin_of_forall h_delta)

private lemma tendsto_bihariPrimitive_eps_of_pos {ω : ℝ → ℝ} (hω : IsOsgoodModulus ω)
    {r₀ y : ℝ} (hr₀ : 0 < r₀) (hy : 0 < y) :
    Tendsto (fun ε : ℝ ↦ bihariPrimitive (fun r ↦ ω (max r 0) + ε) r₀ y)
      (𝓝[>] (0 : ℝ)) (𝓝 (bihariPrimitive ω r₀ y)) := by
  obtain ⟨hωc, hωm, hω0, hωp, _⟩ := isOsgoodModulus_iff.mp hω
  let m := min r₀ y
  have hm : 0 < m := lt_min hr₀ hy
  have hωm_pos : 0 < ω m := hωp m hm
  have hsub : uIcc r₀ y ⊆ Ioi (0 : ℝ) := fun r hr ↦ hm.trans_le hr.1
  have hdom_int : IntervalIntegrable (fun _ : ℝ ↦ (ω m)⁻¹) volume r₀ y :=
    intervalIntegrable_const
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ ↦ (ω m)⁻¹)
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
    hdom_int
    (ae_of_all _ fun r hr ↦ ?_)
  · have hcont : Continuous (fun r ↦ (ω (max r 0) + ε)⁻¹) := by
      refine ((hωc.comp_continuous (continuous_id.max continuous_const)
        fun _ ↦ Set.mem_Ici.mpr (le_max_right _ _)).add continuous_const).inv₀ fun r ↦ ?_
      have hr0 : 0 ≤ ω (max r 0) :=
        calc (0 : ℝ) = ω 0 := hω0.symm
          _ ≤ ω (max r 0) :=
            hωm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_max_right r 0)) (le_max_right r 0)
      change ω (max r 0) + ε ≠ 0
      linarith
    exact hcont.aestronglyMeasurable
  · refine ae_of_all _ fun r hr ↦ ?_
    have hr_pos : 0 < r := hsub (uIoc_subset_uIcc hr)
    have hmax : max r 0 = r := max_eq_left hr_pos.le
    dsimp only
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by rw [hmax]; linarith [hωp r hr_pos]))]
    refine inv_anti₀ hωm_pos ?_
    have hle : ω m ≤ ω r := hωm (Set.mem_Ici.mpr hm.le) (Set.mem_Ici.mpr hr_pos.le)
      (uIoc_subset_uIcc hr).1
    rw [hmax]; linarith
  · have hr_pos : 0 < r := hsub (uIoc_subset_uIcc hr)
    have hmax : max r 0 = r := max_eq_left hr_pos.le
    have hlim : Tendsto (fun ε : ℝ ↦ ω (max r 0) + ε) (𝓝[>] (0 : ℝ)) (𝓝 (ω r)) := by
      have : Tendsto (fun ε : ℝ ↦ ω r + ε) (𝓝[>] (0 : ℝ)) (𝓝 (ω r)) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds)
      exact this.congr fun _ ↦ by rw [hmax]
    exact hlim.inv₀ (hωp r hr_pos).ne'

/-- **Measurable--$L^1$ Bihari--Osgood integral inequality (including `a = 0`).**
Let `t < T`, `0 ≤ a`, `u : ℝ → ℝ` be nonnegative on `[t, T]`, `β : ℝ → ℝ` be nonnegative and
interval-integrable on `[t, T]`, and `ω : ℝ → ℝ` be an Osgood modulus (`ODE.IsOsgoodModulus ω`).
Suppose `r ↦ β r * ω (u r)` is interval-integrable on `[t, T]` and
`u s ≤ a + ∫ r in t..s, β r * ω (u r)` for all `s ∈ [t, T]`. Then:
1. if `a = 0`, `u s = 0` for all `s ∈ [t, T]`; and
2. if `0 < a` and `(bihariPrimitive ω r₀ a + ∫ r in t..s, β r : EReal) < bihariUpperLimit ω r₀`,
   then `u s ≤ bihariInverse ω r₀ (bihariPrimitive ω r₀ a + ∫ r in t..s, β r)`. -/
theorem le_bihariInverse_of_le_add_integral {u β ω : ℝ → ℝ} {t T a r₀ : ℝ}
    (htT : t < T) (ha : 0 ≤ a) (hr₀ : 0 < r₀)
    (hu₀ : ∀ s ∈ Icc t T, 0 ≤ u s)
    (hβ_int : IntervalIntegrable β volume t T)
    (hβ₀ : ∀ r ∈ Icc t T, 0 ≤ β r)
    (hω : IsOsgoodModulus ω)
    (hf_int : IntervalIntegrable (fun r ↦ β r * ω (u r)) volume t T)
    (hle : ∀ s ∈ Icc t T, u s ≤ a + ∫ r in t..s, β r * ω (u r)) :
    ∀ s ∈ Icc t T,
      (a = 0 → u s = 0) ∧
        (0 < a →
          ((bihariPrimitive ω r₀ a + ∫ r in t..s, β r : ℝ) : EReal) < bihariUpperLimit ω r₀ →
          u s ≤ bihariInverse ω r₀ (bihariPrimitive ω r₀ a + ∫ r in t..s, β r)) := by
  obtain ⟨hωc, hωm, hω0, hωp, hωdiv⟩ := isOsgoodModulus_iff.mp hω
  let U : ℝ → ℝ := fun s ↦ a + ∫ r in t..s, β r * ω (u r)
  have hU_ge_a : ∀ s ∈ Icc t T, a ≤ U s := fun s hs ↦
    le_add_of_nonneg_right <| intervalIntegral.integral_nonneg hs.1 fun r hr ↦ by
      have hωu : 0 ≤ ω (u r) :=
        calc (0 : ℝ) = ω 0 := hω0.symm
          _ ≤ ω (u r) := hωm (Set.mem_Ici.mpr le_rfl) (hu₀ r ⟨hr.1, hr.2.trans hs.2⟩)
            (hu₀ r ⟨hr.1, hr.2.trans hs.2⟩)
      exact mul_nonneg (hβ₀ r ⟨hr.1, hr.2.trans hs.2⟩) hωu
  have h_eps : ∀ {ε : ℝ}, 0 < ε → ∀ s ∈ Icc t T,
      bihariPrimitive (fun r ↦ ω (max r 0) + ε) r₀ (a + ∫ r in t..s, β r * ω (u r)) ≤
        bihariPrimitive (fun r ↦ ω (max r 0) + ε) r₀ a + ∫ r in t..s, β r :=
    fun hε ↦ bihari_eps_envelope_bound htT ha hu₀ hβ_int hβ₀ hω hf_int hle hε
  intro s hs
  refine ⟨?_, ?_⟩
  · rintro rfl
    suffices hU0 : U s = 0 by
      exact le_antisymm ((hle s hs).trans_eq hU0) (hu₀ s hs)
    by_contra! hne
    have hUs_pos : 0 < U s := lt_of_le_of_ne (hU_ge_a s hs) (Ne.symm hne)
    let M : ℝ := |bihariPrimitive ω r₀ (U s)| + |∫ r in t..s, β r| + 3
    have hev_eta : ∀ᶠ η in 𝓝[>] (0 : ℝ), M < ∫ r in η..r₀, (ω r)⁻¹ :=
      (hωdiv r₀ hr₀).eventually (eventually_gt_atTop M)
    obtain ⟨η, ⟨hη_gt, hη_lt_r₀⟩, hη_pos⟩ :=
      ((hev_eta.and (nhdsWithin_le_nhds (Iio_mem_nhds hr₀))).and self_mem_nhdsWithin).exists
    have h_lim_Us := tendsto_bihariPrimitive_eps_of_pos hω hr₀ hUs_pos
    have h_lim_eta := tendsto_bihariPrimitive_eps_of_pos hω hr₀ hη_pos
    have h_ev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        bihariPrimitive ω r₀ (U s) - 1 <
          bihariPrimitive (fun r ↦ ω (max r 0) + ε) r₀ (U s) :=
      h_lim_Us.eventually (eventually_gt_nhds (by linarith))
    have h_ev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        bihariPrimitive (fun r ↦ ω (max r 0) + ε) r₀ η < bihariPrimitive ω r₀ η + 1 :=
      h_lim_eta.eventually (eventually_lt_nhds (by linarith))
    obtain ⟨ε, ⟨h1, h2⟩, hε_pos⟩ := ((h_ev1.and h_ev2).and self_mem_nhdsWithin).exists
    have hprim_0_le_eta : bihariPrimitive (fun r ↦ ω (max r 0) + ε) r₀ 0 ≤
        bihariPrimitive (fun r ↦ ω (max r 0) + ε) r₀ η := by
      have hωε_pos : ∀ r : ℝ, 0 < ω (max r 0) + ε := fun r ↦ by
        have : 0 ≤ ω (max r 0) :=
          calc (0 : ℝ) = ω 0 := hω0.symm
            _ ≤ ω (max r 0) :=
              hωm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_max_right _ 0))
                (le_max_right _ 0)
        linarith [show (0 : ℝ) < ε from hε_pos]
      have hderiv : ∀ y : ℝ, HasDerivAt (bihariPrimitive (fun r ↦ ω (max r 0) + ε) r₀)
          (ω (max y 0) + ε)⁻¹ y := fun y ↦
        intervalIntegral.integral_hasDerivAt_right
          (((hωc.comp_continuous (continuous_id.max continuous_const) fun _ ↦
            Set.mem_Ici.mpr (le_max_right _ _)).add continuous_const).inv₀
            (fun r ↦ (hωε_pos r).ne') |>.intervalIntegrable r₀ y)
          (((hωc.comp_continuous (continuous_id.max continuous_const) fun _ ↦
            Set.mem_Ici.mpr (le_max_right _ _)).add continuous_const).inv₀
            (fun r ↦ (hωε_pos r).ne') |>.stronglyMeasurableAtFilter volume (𝓝 y))
          (((hωc.comp_continuous (continuous_id.max continuous_const) fun _ ↦
            Set.mem_Ici.mpr (le_max_right _ _)).add continuous_const).inv₀
            (fun r ↦ (hωε_pos r).ne') |>.continuousAt)
      exact (monotone_of_deriv_nonneg (fun y ↦ (hderiv y).differentiableAt) fun y ↦ by
        rw [(hderiv y).deriv]; exact inv_nonneg.mpr (hωε_pos y).le) hη_pos.le
    have hprim_eta_eq : bihariPrimitive ω r₀ η = -(∫ r in η..r₀, (ω r)⁻¹) := by
      rw [bihariPrimitive_def, intervalIntegral.integral_symm]
    have h_env : bihariPrimitive (fun r ↦ ω (max r 0) + ε) r₀ (U s) ≤
        bihariPrimitive (fun r ↦ ω (max r 0) + ε) r₀ 0 + ∫ r in t..s, β r :=
      h_eps hε_pos s hs
    have habs1 : -|bihariPrimitive ω r₀ (U s)| ≤ bihariPrimitive ω r₀ (U s) := neg_abs_le _
    have habs2 : ∫ r in t..s, β r ≤ |∫ r in t..s, β r| := le_abs_self _
    dsimp [M] at hη_gt
    linarith
  · intro ha_pos hlim
    have hUs_pos : 0 < U s := ha_pos.trans_le (hU_ge_a s hs)
    have h_lhs := tendsto_bihariPrimitive_eps_of_pos hω hr₀ hUs_pos
    have h_rhs := (tendsto_bihariPrimitive_eps_of_pos hω hr₀ ha_pos).add
      (tendsto_const_nhds (x := ∫ r in t..s, β r))
    have h_prim_bound : bihariPrimitive ω r₀ (U s) ≤ bihariPrimitive ω r₀ a + ∫ r in t..s, β r :=
      le_of_tendsto_of_tendsto h_lhs h_rhs
        (eventually_nhdsWithin_of_forall fun ε hε ↦ h_eps hε s hs)
    have hUs_lim : (bihariPrimitive ω r₀ (U s) : EReal) < bihariUpperLimit ω r₀ :=
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr h_prim_bound) hlim
    calc u s ≤ U s := hle s hs
      _ = bihariInverse ω r₀ (bihariPrimitive ω r₀ (U s)) :=
        (bihariInverse_bihariPrimitive hω hr₀ hUs_pos).symm
      _ ≤ bihariInverse ω r₀ (bihariPrimitive ω r₀ a + ∫ r in t..s, β r) :=
        monotoneOn_bihariInverse hω hr₀ hUs_lim hlim h_prim_bound

end MeasurableBihariOsgood

end ODE
