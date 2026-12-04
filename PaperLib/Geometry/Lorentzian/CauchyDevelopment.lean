module

public import PaperLib.Geometry.Lorentzian.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Future, Past, and Total Cauchy Developments in Lorentzian Geometry

This module develops the intrinsic causal theory of future, past, and total Cauchy developments
(domains of dependence) on time-oriented smooth manifolds under standard Lean axioms, together
with exact benchmarks on two-dimensional Minkowski space:

* **Future, past, and total Cauchy developments**: `Lorentzian.futureCauchyDevelopment`,
  `Lorentzian.pastCauchyDevelopment`, and `Lorentzian.cauchyDevelopment`, defined via intersection
  with all inextendible future-pointing causal curves
  (`TauCeti.Manifold.IsInextendibleFutureCausalCurve`).
* **Single-curve characterization and closure properties**: origin-parameter characterizations
  (`mem_futureCauchyDevelopment_iff_zero`, `mem_pastCauchyDevelopment_iff_zero`), equivalence of
  membership in $D(B) = D^+(B) \cup D^-(B)$ with meeting every inextendible future-pointing causal
  curve at some parameter (`mem_cauchyDevelopment_iff_exists`), extensivity (`B ⊆ D^±(B)`),
  monotonicity, idempotence (`D^+(D^+(B)) = D^+(B)`, `D^-(D^-(B)) = D^-(B)`, `D(D(B)) = D(B)`),
  vanishing on `∅`, and global predictability `D(S) = univ` and `D^+(S) ∩ D^-(S) = S` for any
  Cauchy surface `S`.
* **Two-dimensional Minkowski benchmarks (`minkowskiMetric2`, `minkowskiTimeOrientation2`)**:
  Cauchy-surface property and half-plane developments of constant-time slices `univ ×ˢ {t₀}`, the
  causal-diamond law `D([-R, R] ×ˢ {0}) = {p : ℝ × ℝ | |p.1| + |p.2| ≤ R}`, and collapse of the
  Cauchy development of any timelike worldline segment `{x₀} ×ˢ [a, b]` to itself.

## Main declarations

* `Lorentzian.futureCauchyDevelopment`, `Lorentzian.pastCauchyDevelopment`,
  `Lorentzian.cauchyDevelopment`
* `Lorentzian.mem_futureCauchyDevelopment_iff`, `Lorentzian.mem_pastCauchyDevelopment_iff`,
  `Lorentzian.mem_cauchyDevelopment_iff`, `Lorentzian.mem_cauchyDevelopment_iff_exists`
* `Lorentzian.subset_futureCauchyDevelopment`, `Lorentzian.subset_pastCauchyDevelopment`,
  `Lorentzian.subset_cauchyDevelopment`
* `Lorentzian.futureCauchyDevelopment_mono`, `Lorentzian.pastCauchyDevelopment_mono`,
  `Lorentzian.cauchyDevelopment_mono`
* `Lorentzian.futureCauchyDevelopment_idem`, `Lorentzian.pastCauchyDevelopment_idem`,
  `Lorentzian.cauchyDevelopment_idem`
* `Lorentzian.cauchyDevelopment_eq_univ_of_isCauchySurface`,
  `Lorentzian.futureCauchyDevelopment_inter_pastCauchyDevelopment_of_isCauchySurface`
* `Lorentzian.futureCauchyDevelopment_empty_of_exists_inextendible`,
  `Lorentzian.pastCauchyDevelopment_empty_of_exists_inextendible`,
  `Lorentzian.cauchyDevelopment_empty_of_exists_inextendible`
* `Lorentzian.isCauchySurface_minkowski2_timeSlice`,
  `Lorentzian.futureCauchyDevelopment_minkowski2_timeSlice`,
  `Lorentzian.pastCauchyDevelopment_minkowski2_timeSlice`
* `Lorentzian.futureCauchyDevelopment_minkowski2_spatialIcc`,
  `Lorentzian.pastCauchyDevelopment_minkowski2_spatialIcc`,
  `Lorentzian.cauchyDevelopment_minkowski2_spatialIcc`,
  `Lorentzian.mem_cauchyDevelopment_minkowski2_spatialIcc_iff`,
  `Lorentzian.notMem_cauchyDevelopment_minkowski2_spatialIcc_of_lt`
* `Lorentzian.cauchyDevelopment_minkowski2_timelikeIcc`
-/

public section

namespace Lorentzian

open Filter Set Topology TauCeti.Manifold
open scoped ContDiff Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-! ### 1. Future, Past, and Total Cauchy Developments -/

/-- The **future Cauchy development** (future domain of dependence) $D^+(B)$ of `B : Set X` with
respect to `τ`: points `p : X` such that every inextendible future-pointing causal curve `γ`
passing through `p` at parameter `t₀` meets `B` at some parameter `t ≤ t₀`. -/
def futureCauchyDevelopment (τ : TimeOrientation g) (B : Set X) : Set X :=
  {p : X | ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ →
    ∀ t₀ : ℝ, γ t₀ = p → ∃ t : ℝ, t ≤ t₀ ∧ γ t ∈ B}

/-- The **past Cauchy development** (past domain of dependence) $D^-(B)$ of `B : Set X` with
respect to `τ`: points `p : X` such that every inextendible future-pointing causal curve `γ`
passing through `p` at parameter `t₀` meets `B` at some parameter `t` with `t₀ ≤ t`. -/
def pastCauchyDevelopment (τ : TimeOrientation g) (B : Set X) : Set X :=
  {p : X | ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ →
    ∀ t₀ : ℝ, γ t₀ = p → ∃ t : ℝ, t₀ ≤ t ∧ γ t ∈ B}

/-- The **total Cauchy development** (domain of dependence) $D(B) = D^+(B) \cup D^-(B)$ of
`B : Set X` with respect to `τ`. -/
def cauchyDevelopment (τ : TimeOrientation g) (B : Set X) : Set X :=
  futureCauchyDevelopment τ B ∪ pastCauchyDevelopment τ B

theorem futureCauchyDevelopment_def (τ : TimeOrientation g) (B : Set X) :
    futureCauchyDevelopment τ B = {p : X | ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ →
      ∀ t₀ : ℝ, γ t₀ = p → ∃ t : ℝ, t ≤ t₀ ∧ γ t ∈ B} := by rfl

theorem pastCauchyDevelopment_def (τ : TimeOrientation g) (B : Set X) :
    pastCauchyDevelopment τ B = {p : X | ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ →
      ∀ t₀ : ℝ, γ t₀ = p → ∃ t : ℝ, t₀ ≤ t ∧ γ t ∈ B} := by rfl

theorem cauchyDevelopment_def (τ : TimeOrientation g) (B : Set X) :
    cauchyDevelopment τ B = futureCauchyDevelopment τ B ∪ pastCauchyDevelopment τ B := by rfl

theorem mem_futureCauchyDevelopment_iff (τ : TimeOrientation g) (B : Set X) (p : X) :
    p ∈ futureCauchyDevelopment τ B ↔ ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ →
      ∀ t₀ : ℝ, γ t₀ = p → ∃ t : ℝ, t ≤ t₀ ∧ γ t ∈ B := by rfl

theorem mem_pastCauchyDevelopment_iff (τ : TimeOrientation g) (B : Set X) (p : X) :
    p ∈ pastCauchyDevelopment τ B ↔ ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ →
      ∀ t₀ : ℝ, γ t₀ = p → ∃ t : ℝ, t₀ ≤ t ∧ γ t ∈ B := by rfl

@[simp, grind =]
theorem mem_cauchyDevelopment_iff (τ : TimeOrientation g) (B : Set X) (p : X) :
    p ∈ cauchyDevelopment τ B ↔
      p ∈ futureCauchyDevelopment τ B ∨ p ∈ pastCauchyDevelopment τ B := by rfl

/-- The future Cauchy development is contained in the total Cauchy development. -/
theorem futureCauchyDevelopment_subset_cauchyDevelopment (τ : TimeOrientation g) (B : Set X) :
    futureCauchyDevelopment τ B ⊆ cauchyDevelopment τ B := by exact subset_union_left

/-- The past Cauchy development is contained in the total Cauchy development. -/
theorem pastCauchyDevelopment_subset_cauchyDevelopment (τ : TimeOrientation g) (B : Set X) :
    pastCauchyDevelopment τ B ⊆ cauchyDevelopment τ B := by exact subset_union_right

/-! ### 2. Reparametrization, Curve Gluing, and Single-Curve Characterization -/

private theorem isInextendibleFutureCausalCurve_comp_add_const {τ : TimeOrientation g}
    {γ : ℝ → X} (hγ : IsInextendibleFutureCausalCurve τ γ) (c : ℝ) :
    IsInextendibleFutureCausalCurve τ (fun t ↦ γ (t + c)) := by
  rw [isInextendibleFutureCausalCurve_iff] at hγ ⊢
  refine ⟨fun a b hab ↦ ?_, fun ⟨q, hq⟩ ↦ hγ.2.1 ⟨q, ?_⟩, fun ⟨q, hq⟩ ↦ hγ.2.2 ⟨q, ?_⟩⟩
  · have h := (hγ.1 (a + c) (b + c) (by linarith)).comp_add_const (c := c)
    rwa [add_sub_cancel_right, add_sub_cancel_right] at h
  · exact (hq.comp (tendsto_atTop_add_const_right atTop (-c) tendsto_id)).congr fun _ ↦ by
      dsimp; ring_nf
  · exact (hq.comp (tendsto_atBot_add_const_right atBot (-c) tendsto_id)).congr fun _ ↦ by
      dsimp; ring_nf

private theorem isInextendibleFutureCausalCurve_piecewise {τ : TimeOrientation g}
    {γ₁ γ₂ : ℝ → X} {t₀ s₀ : ℝ}
    (hγ₁ : IsInextendibleFutureCausalCurve τ γ₁) (hγ₂ : IsInextendibleFutureCausalCurve τ γ₂)
    (hjoin : γ₁ t₀ = γ₂ s₀) :
    IsInextendibleFutureCausalCurve τ (fun t ↦ if t ≤ t₀ then γ₁ t else γ₂ (t + (s₀ - t₀))) := by
  classical
  set δ : ℝ → X := fun t ↦ if t ≤ t₀ then γ₁ t else γ₂ (t + (s₀ - t₀))
  set γ₂' : ℝ → X := fun t ↦ γ₂ (t + (s₀ - t₀))
  have hγ₂' := isInextendibleFutureCausalCurve_comp_add_const hγ₂ (s₀ - t₀)
  rw [isInextendibleFutureCausalCurve_iff] at hγ₁ hγ₂' ⊢
  have hleft : ∀ {a b : ℝ}, b ≤ t₀ → EqOn δ γ₁ (Icc a b) := fun hb t ht ↦
    ite_eq_left_iff.mpr fun hnot ↦ (hnot (ht.2.trans hb)).elim
  have hright : ∀ {a b : ℝ}, t₀ ≤ a → EqOn δ γ₂' (Icc a b) := fun ha t ht ↦
    (ha.trans ht.1).eq_or_lt.elim
      (fun heq ↦ by
        subst heq; simp only [δ, le_rfl, ↓reduceIte, γ₂', add_sub_cancel]; exact hjoin)
      fun hlt ↦ ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hlt hle).elim
  refine ⟨fun a b hab ↦ ?_, fun ⟨q, hq⟩ ↦ hγ₂'.2.1 ⟨q, hq.congr' ?_⟩,
    fun ⟨q, hq⟩ ↦ hγ₁.2.2 ⟨q, hq.congr' ?_⟩⟩
  · rcases le_or_gt b t₀ with hbt | htb
    · exact (hγ₁.1 a b hab).congr (hleft hbt)
    rcases le_or_gt t₀ a with hat | hta
    · exact (hγ₂'.1 a b hab).congr (hright hat)
    · exact ((hγ₁.1 a t₀ hta).congr (hleft le_rfl)).trans
        ((hγ₂'.1 t₀ b htb).congr (hright le_rfl))
  · filter_upwards [Filter.eventually_gt_atTop t₀] with t ht
    exact ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr ht hle).elim
  · filter_upwards [Filter.eventually_le_atBot t₀] with t ht
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ht).elim

/-- Origin-parameter characterization of `futureCauchyDevelopment`: it suffices to check
inextendible future-pointing causal curves passing through `p` at parameter `0`. -/
theorem mem_futureCauchyDevelopment_iff_zero (τ : TimeOrientation g) (B : Set X) (p : X) :
    p ∈ futureCauchyDevelopment τ B ↔
      ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ → γ 0 = p → ∃ t ≤ 0, γ t ∈ B := by
  refine ⟨fun hp γ hγ h0 ↦ hp γ hγ 0 h0, fun hp γ hγ t₀ ht₀ ↦ ?_⟩
  obtain ⟨s, hs0, hsB⟩ := hp (fun s ↦ γ (s + t₀))
    (isInextendibleFutureCausalCurve_comp_add_const hγ t₀) (by simpa only [zero_add] using ht₀)
  exact ⟨s + t₀, by linarith, hsB⟩

/-- Origin-parameter characterization of `pastCauchyDevelopment`: it suffices to check
inextendible future-pointing causal curves passing through `p` at parameter `0`. -/
theorem mem_pastCauchyDevelopment_iff_zero (τ : TimeOrientation g) (B : Set X) (p : X) :
    p ∈ pastCauchyDevelopment τ B ↔
      ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ → γ 0 = p → ∃ t ≥ 0, γ t ∈ B := by
  refine ⟨fun hp γ hγ h0 ↦ hp γ hγ 0 h0, fun hp γ hγ t₀ ht₀ ↦ ?_⟩
  obtain ⟨s, hs0, hsB⟩ := hp (fun s ↦ γ (s + t₀))
    (isInextendibleFutureCausalCurve_comp_add_const hγ t₀) (by simpa only [zero_add] using ht₀)
  exact ⟨s + t₀, by linarith, hsB⟩

/-- **Single-curve characterization of the total Cauchy development.** A point `p` belongs to
`cauchyDevelopment τ B` if and only if every inextendible future-pointing causal curve through `p`
meets `B` at some parameter value. -/
theorem mem_cauchyDevelopment_iff_exists (τ : TimeOrientation g) (B : Set X) (p : X) :
    p ∈ cauchyDevelopment τ B ↔ ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ →
      ∀ t₀ : ℝ, γ t₀ = p → ∃ t : ℝ, γ t ∈ B := by
  constructor
  · rintro (hp | hp) γ hγ t₀ ht₀ <;> obtain ⟨t, -, htB⟩ := hp γ hγ t₀ ht₀ <;> exact ⟨t, htB⟩
  · intro hall
    classical
    by_contra hnot
    rw [mem_cauchyDevelopment_iff, not_or, mem_futureCauchyDevelopment_iff,
      mem_pastCauchyDevelopment_iff] at hnot
    rcases hnot with ⟨hnot_fut, hnot_past⟩
    push Not at hnot_fut hnot_past
    obtain ⟨γ₁, hγ₁, t₀, ht₀, hmiss₁⟩ := hnot_fut
    obtain ⟨γ₂, hγ₂, s₀, hs₀, hmiss₂⟩ := hnot_past
    let δ : ℝ → X := fun t ↦ if t ≤ t₀ then γ₁ t else γ₂ (t + (s₀ - t₀))
    have hδ := isInextendibleFutureCausalCurve_piecewise hγ₁ hγ₂ (ht₀.trans hs₀.symm)
    obtain ⟨t, htB⟩ := hall δ hδ t₀ (by simp [δ, ht₀])
    by_cases hle : t ≤ t₀
    · simp only [δ, hle, ↓reduceIte] at htB; exact hmiss₁ t hle htB
    · simp only [δ, hle, ↓reduceIte] at htB; exact hmiss₂ (t + (s₀ - t₀)) (by linarith) htB

/-! ### 3. Extensivity, Monotonicity, Idempotence, Empty Set, and Cauchy Surfaces -/

/-- Every subset `B` is contained in `futureCauchyDevelopment τ B`. -/
theorem subset_futureCauchyDevelopment (τ : TimeOrientation g) (B : Set X) :
    B ⊆ futureCauchyDevelopment τ B := by
  intro _ hp _ _ t₀ ht₀; exact ⟨t₀, le_rfl, ht₀ ▸ hp⟩

/-- Every subset `B` is contained in `pastCauchyDevelopment τ B`. -/
theorem subset_pastCauchyDevelopment (τ : TimeOrientation g) (B : Set X) :
    B ⊆ pastCauchyDevelopment τ B := by
  intro _ hp _ _ t₀ ht₀; exact ⟨t₀, le_rfl, ht₀ ▸ hp⟩

/-- Every subset `B` is contained in `cauchyDevelopment τ B`. -/
theorem subset_cauchyDevelopment (τ : TimeOrientation g) (B : Set X) :
    B ⊆ cauchyDevelopment τ B :=
  (subset_futureCauchyDevelopment τ B).trans
    (futureCauchyDevelopment_subset_cauchyDevelopment τ B)

@[simp]
theorem futureCauchyDevelopment_univ (τ : TimeOrientation g) :
    futureCauchyDevelopment τ univ = univ :=
  eq_univ_of_univ_subset (subset_futureCauchyDevelopment τ univ)

@[simp]
theorem pastCauchyDevelopment_univ (τ : TimeOrientation g) :
    pastCauchyDevelopment τ univ = univ :=
  eq_univ_of_univ_subset (subset_pastCauchyDevelopment τ univ)

@[simp]
theorem cauchyDevelopment_univ (τ : TimeOrientation g) : cauchyDevelopment τ univ = univ :=
  eq_univ_of_univ_subset (subset_cauchyDevelopment τ univ)

/-- Monotonicity of `futureCauchyDevelopment` with respect to set inclusion. -/
theorem futureCauchyDevelopment_mono {τ : TimeOrientation g} {B₁ B₂ : Set X} (h : B₁ ⊆ B₂) :
    futureCauchyDevelopment τ B₁ ⊆ futureCauchyDevelopment τ B₂ := by
  intro _ hp γ hγ t₀ ht₀; obtain ⟨t, hle, htB⟩ := hp γ hγ t₀ ht₀; exact ⟨t, hle, h htB⟩

/-- Monotonicity of `pastCauchyDevelopment` with respect to set inclusion. -/
theorem pastCauchyDevelopment_mono {τ : TimeOrientation g} {B₁ B₂ : Set X} (h : B₁ ⊆ B₂) :
    pastCauchyDevelopment τ B₁ ⊆ pastCauchyDevelopment τ B₂ := by
  intro _ hp γ hγ t₀ ht₀; obtain ⟨t, hle, htB⟩ := hp γ hγ t₀ ht₀; exact ⟨t, hle, h htB⟩

/-- Monotonicity of `cauchyDevelopment` with respect to set inclusion. -/
theorem cauchyDevelopment_mono {τ : TimeOrientation g} {B₁ B₂ : Set X} (h : B₁ ⊆ B₂) :
    cauchyDevelopment τ B₁ ⊆ cauchyDevelopment τ B₂ := by
  rw [cauchyDevelopment_def, cauchyDevelopment_def]
  exact union_subset_union (futureCauchyDevelopment_mono h) (pastCauchyDevelopment_mono h)

/-- Idempotence of the future Cauchy development: $D^+(D^+(B)) = D^+(B)$. -/
@[simp]
theorem futureCauchyDevelopment_idem (τ : TimeOrientation g) (B : Set X) :
    futureCauchyDevelopment τ (futureCauchyDevelopment τ B) = futureCauchyDevelopment τ B := by
  refine Subset.antisymm (fun _ hp γ hγ t₀ ht₀ ↦ ?_)
    (futureCauchyDevelopment_mono (subset_futureCauchyDevelopment τ B))
  obtain ⟨t₁, ht₁₀, ht₁⟩ := hp γ hγ t₀ ht₀
  obtain ⟨t₂, ht₂₁, ht₂B⟩ := ht₁ γ hγ t₁ rfl
  exact ⟨t₂, ht₂₁.trans ht₁₀, ht₂B⟩

/-- Idempotence of the past Cauchy development: $D^-(D^-(B)) = D^-(B)$. -/
@[simp]
theorem pastCauchyDevelopment_idem (τ : TimeOrientation g) (B : Set X) :
    pastCauchyDevelopment τ (pastCauchyDevelopment τ B) = pastCauchyDevelopment τ B := by
  refine Subset.antisymm (fun _ hp γ hγ t₀ ht₀ ↦ ?_)
    (pastCauchyDevelopment_mono (subset_pastCauchyDevelopment τ B))
  obtain ⟨t₁, ht₀₁, ht₁⟩ := hp γ hγ t₀ ht₀
  obtain ⟨t₂, ht₁₂, ht₂B⟩ := ht₁ γ hγ t₁ rfl
  exact ⟨t₂, ht₀₁.trans ht₁₂, ht₂B⟩

/-- Idempotence of the total Cauchy development: $D(D(B)) = D(B)$. -/
@[simp]
theorem cauchyDevelopment_idem (τ : TimeOrientation g) (B : Set X) :
    cauchyDevelopment τ (cauchyDevelopment τ B) = cauchyDevelopment τ B := by
  refine Subset.antisymm (fun p hp ↦ ?_)
    (cauchyDevelopment_mono (subset_cauchyDevelopment τ B))
  rw [mem_cauchyDevelopment_iff_exists] at hp ⊢
  intro γ hγ t₀ ht₀; obtain ⟨t₁, ht₁⟩ := hp γ hγ t₀ ht₀
  exact (mem_cauchyDevelopment_iff_exists τ B (γ t₁)).mp ht₁ γ hγ t₁ rfl

/-- If through every point of `X` there passes an inextendible future-pointing causal curve, then
`futureCauchyDevelopment τ ∅ = ∅`. -/
theorem futureCauchyDevelopment_empty_of_exists_inextendible {τ : TimeOrientation g}
    (hex : ∀ p : X, ∃ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ ∧ p ∈ range γ) :
    futureCauchyDevelopment τ ∅ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  obtain ⟨γ, hγ, t₀, rfl⟩ := hex p; obtain ⟨_, -, ht⟩ := hp γ hγ t₀ rfl; exact ht

/-- If through every point of `X` there passes an inextendible future-pointing causal curve, then
`pastCauchyDevelopment τ ∅ = ∅`. -/
theorem pastCauchyDevelopment_empty_of_exists_inextendible {τ : TimeOrientation g}
    (hex : ∀ p : X, ∃ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ ∧ p ∈ range γ) :
    pastCauchyDevelopment τ ∅ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  obtain ⟨γ, hγ, t₀, rfl⟩ := hex p; obtain ⟨_, -, ht⟩ := hp γ hγ t₀ rfl; exact ht

/-- If through every point of `X` there passes an inextendible future-pointing causal curve, then
`cauchyDevelopment τ ∅ = ∅`. -/
theorem cauchyDevelopment_empty_of_exists_inextendible {τ : TimeOrientation g}
    (hex : ∀ p : X, ∃ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ ∧ p ∈ range γ) :
    cauchyDevelopment τ ∅ = ∅ := by
  rw [cauchyDevelopment_def, futureCauchyDevelopment_empty_of_exists_inextendible hex,
    pastCauchyDevelopment_empty_of_exists_inextendible hex, union_self]

/-- **Total Cauchy development of a Cauchy surface.** If `S` is a Cauchy surface with respect to
`τ`, then `cauchyDevelopment τ S = univ`. -/
theorem cauchyDevelopment_eq_univ_of_isCauchySurface {τ : TimeOrientation g}
    {S : Set X} (hS : IsCauchySurface τ S) : cauchyDevelopment τ S = univ := by
  rw [isCauchySurface_iff] at hS
  exact eq_univ_iff_forall.mpr fun p ↦
    (mem_cauchyDevelopment_iff_exists τ S p).mpr fun γ hγ _ _ ↦ (hS γ hγ).exists

/-- For a Cauchy surface `S` in a spacetime where every point lies on an inextendible
future-pointing causal curve, $D^+(S) \cap D^-(S) = S$. -/
theorem futureCauchyDevelopment_inter_pastCauchyDevelopment_of_isCauchySurface
    {τ : TimeOrientation g} {S : Set X} (hS : IsCauchySurface τ S)
    (hex : ∀ p : X, ∃ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ ∧ p ∈ range γ) :
    futureCauchyDevelopment τ S ∩ pastCauchyDevelopment τ S = S := by
  rw [isCauchySurface_iff] at hS
  refine Subset.antisymm (fun p ⟨hfut, hpast⟩ ↦ ?_)
    (subset_inter (subset_futureCauchyDevelopment τ S) (subset_pastCauchyDevelopment τ S))
  obtain ⟨γ, hγ, t₀, rfl⟩ := hex p
  obtain ⟨t₁, ht₁₀, ht₁S⟩ := hfut γ hγ t₀ rfl
  obtain ⟨t₂, ht₀₂, ht₂S⟩ := hpast γ hγ t₀ rfl
  obtain ⟨_, -, huniq⟩ := hS γ hγ
  have heq : t₁ = t₂ := (huniq t₁ ht₁S).trans (huniq t₂ ht₂S).symm
  exact (le_antisymm ht₁₀ (heq ▸ ht₀₂)) ▸ ht₁S

end General

/-! ### 4. Concrete Two-Dimensional Minkowski Benchmarks -/

section Minkowski2

private theorem clm_comp_le_of_deriv_nonneg {γ : ℝ → ℝ × ℝ} {u v : ℝ} (huv : u < v)
    (hdiff : DifferentiableOn ℝ γ (Icc u v)) (L : ℝ × ℝ →L[ℝ] ℝ)
    (hnonneg : ∀ t ∈ Ioo u v, 0 ≤ L (deriv γ t)) : L (γ u) ≤ L (γ v) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc u v)
    (L.continuous.comp_continuousOn hdiff.continuousOn)
    ((L.differentiable.comp_differentiableOn hdiff).mono interior_subset) (fun t ht ↦ ?_)
    (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv.le
  rw [interior_Icc] at ht
  have hd := (hdiff t (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  rw [(L.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv]
  exact hnonneg t ht

private theorem minkowski2_time_lt_and_abs_fst_sub_le {γ : ℝ → ℝ × ℝ} {a b : ℝ}
    (hγ : IsFutureCausalCurveOn minkowskiTimeOrientation2 γ a b) :
    (γ a).2 < (γ b).2 ∧ |(γ b).1 - (γ a).1| ≤ (γ b).2 - (γ a).2 := by
  refine hγ.induction_on
    (P := fun u v ↦ (γ u).2 < (γ v).2 ∧ |(γ v).1 - (γ u).1| ≤ (γ v).2 - (γ u).2) ?_
    (fun u v w _ _ ih₁ ih₂ ↦ ⟨ih₁.1.trans ih₂.1, by
      calc |(γ w).1 - (γ u).1|
          = |((γ w).1 - (γ v).1) + ((γ v).1 - (γ u).1)| := by ring_nf
        _ ≤ |(γ w).1 - (γ v).1| + |(γ v).1 - (γ u).1| := abs_add_le _ _
        _ ≤ ((γ w).2 - (γ v).2) + ((γ v).2 - (γ u).2) := add_le_add ih₂.2 ih₁.2
        _ = (γ w).2 - (γ u).2 := by ring⟩)
  intro u v huv hsm hvel
  have hdiff : DifferentiableOn ℝ γ (Icc u v) :=
    (contMDiffOn_iff_contDiffOn.mp hsm).differentiableOn (by simp)
  let L₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hpt : ∀ t ∈ Ioo u v, 0 < (deriv γ t).2 ∧ |(deriv γ t).1| ≤ (deriv γ t).2 := fun t ht ↦ by
    have hfc := hvel t (Ioo_subset_Icc_self ht)
    rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
      minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin,
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at hfc
    exact ⟨by linarith [hfc.2], abs_le.mpr ⟨by nlinarith [hfc.1], by nlinarith [hfc.1]⟩⟩
  have hstrict : (γ u).2 < (γ v).2 := by
    refine strictMonoOn_of_deriv_pos (convex_Icc u v)
      (L₂.continuous.comp_continuousOn hdiff.continuousOn) (fun t ht ↦ ?_)
      (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
    rw [interior_Icc] at ht
    have hd := (hdiff t (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
    rw [(L₂.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv]; exact (hpt t ht).1
  have hplus := clm_comp_le_of_deriv_nonneg huv hdiff
    (ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ) fun t ht ↦ by
      change 0 ≤ (deriv γ t).2 + (deriv γ t).1; linarith [(abs_le.mp (hpt t ht).2).1]
  have hminus := clm_comp_le_of_deriv_nonneg huv hdiff
    (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) fun t ht ↦ by
      change 0 ≤ (deriv γ t).2 - (deriv γ t).1; linarith [(abs_le.mp (hpt t ht).2).2]
  change (γ u).2 + (γ u).1 ≤ (γ v).2 + (γ v).1 at hplus
  change (γ u).2 - (γ u).1 ≤ (γ v).2 - (γ v).1 at hminus
  exact ⟨hstrict, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem isInextendibleFutureCausalCurve_minkowski2_line (p : ℝ × ℝ) {v₁ : ℝ}
    (hv₁ : |v₁| ≤ 1) :
    IsInextendibleFutureCausalCurve minkowskiTimeOrientation2
      (fun s ↦ (p.1 + v₁ * s, p.2 + s)) := by
  rw [isInextendibleFutureCausalCurve_iff]
  set γ : ℝ → ℝ × ℝ := fun s ↦ (p.1 + v₁ * s, p.2 + s)
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ γ :=
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk
      (contDiff_const.add contDiff_id)).contMDiff
  refine ⟨fun a b hab ↦ .of_contMDiffOn hab hsm.contMDiffOn fun s hs ↦ ?_, ?_, ?_⟩
  · let L : ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (v₁, (1 : ℝ))
    have hγL : γ = (fun _ : ℝ ↦ p) + ⇑L := by ext r <;> simp [γ, L, mul_comm]
    have h0 := ((hasDerivAt_const s p).add (L.hasDerivAt (x := s))).hasDerivWithinAt
      (s := Icc a b)
    have hderiv : derivWithin γ (Icc a b) s = (v₁, 1) := by
      rw [hγL, h0.derivWithin (uniqueDiffOn_Icc hab s hs)]; simp [L]
    rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
      minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin, hderiv]
    exact ⟨by nlinarith [abs_le.mp hv₁], by norm_num⟩
  · rintro ⟨q, hq⟩
    have hq2 : Tendsto (fun s : ℝ ↦ p.2 + s) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hq2.eventually (Iio_mem_nhds (lt_add_one q.2)))
    linarith [hN (max N (q.2 + 1 - p.2)) (le_max_left _ _), le_max_right N (q.2 + 1 - p.2)]
  · rintro ⟨q, hq⟩
    have hq2 : Tendsto (fun s : ℝ ↦ p.2 + s) atBot (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
    obtain ⟨N, hN⟩ := Filter.eventually_atBot.mp
      (hq2.eventually (Ioi_mem_nhds (sub_lt_self q.2 zero_lt_one)))
    linarith [hN (min N (q.2 - 1 - p.2)) (min_le_left _ _), min_le_right N (q.2 - 1 - p.2)]

/-- Through every point `p : ℝ × ℝ` of `2`-dimensional Minkowski space passes an inextendible
future-pointing causal curve. -/
theorem exists_inextendibleFutureCausalCurve_minkowski2 (p : ℝ × ℝ) :
    ∃ γ : ℝ → ℝ × ℝ, IsInextendibleFutureCausalCurve minkowskiTimeOrientation2 γ ∧ p ∈ range γ :=
  ⟨fun s ↦ (p.1 + 0 * s, p.2 + s),
    isInextendibleFutureCausalCurve_minkowski2_line p (by norm_num), 0, by simp⟩

private theorem bddAbove_of_monotone_add_le {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g)
    {C : ℝ} (hsum : ∀ s : ℝ, f s + g s ≤ C) : BddAbove (range f) :=
  ⟨max (f 0) (C - g 0), by
    rintro _ ⟨s, rfl⟩
    exact (le_total s 0).elim (fun hs ↦ (hf hs).trans (le_max_left _ _)) fun hs ↦
      (by linarith [hg hs, hsum s] : f s ≤ C - g 0).trans (le_max_right _ _)⟩

private theorem bddBelow_of_monotone_add_ge {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g)
    {c : ℝ} (hsum : ∀ s : ℝ, c ≤ f s + g s) : BddBelow (range f) :=
  ⟨min (f 0) (c - g 0), by
    rintro _ ⟨s, rfl⟩
    exact (le_total 0 s).elim (fun hs ↦ (min_le_left _ _).trans (hf hs)) fun hs ↦
      (min_le_right _ _).trans (by linarith [hg hs, hsum s])⟩

private theorem minkowski2_inextendible_time_properties {γ : ℝ → ℝ × ℝ}
    (hγ : IsInextendibleFutureCausalCurve minkowskiTimeOrientation2 γ) :
    Continuous γ ∧ StrictMono (fun s ↦ (γ s).2) ∧
      (∀ M : ℝ, ∃ s : ℝ, M < (γ s).2) ∧ (∀ m : ℝ, ∃ s : ℝ, (γ s).2 < m) := by
  rw [isInextendibleFutureCausalCurve_iff] at hγ
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦
    (hγ.1 (s - 1) (s + 1) (by linarith)).continuousOn.continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have hstrict : StrictMono (fun s ↦ (γ s).2) := fun a b hab ↦
    (minkowski2_time_lt_and_abs_fst_sub_le (hγ.1 a b hab)).1
  set u : ℝ → ℝ := fun s ↦ (γ s).2 + (γ s).1
  set v : ℝ → ℝ := fun s ↦ (γ s).2 - (γ s).1
  have hu_mono : Monotone u := fun a b hab ↦ hab.eq_or_lt.elim (· ▸ le_rfl) fun hlt ↦ by
    linarith [(abs_le.mp (minkowski2_time_lt_and_abs_fst_sub_le (hγ.1 a b hlt)).2).1]
  have hv_mono : Monotone v := fun a b hab ↦ hab.eq_or_lt.elim (· ▸ le_rfl) fun hlt ↦ by
    linarith [(abs_le.mp (minkowski2_time_lt_and_abs_fst_sub_le (hγ.1 a b hlt)).2).2]
  have hγ_eq : ∀ s : ℝ, γ s = ((u s - v s) / 2, (u s + v s) / 2) := fun s ↦ by
    ext <;> dsimp only [u, v] <;> ring
  refine ⟨hcont, hstrict, fun M ↦ ?_, fun m ↦ ?_⟩
  · by_contra hle; push Not at hle
    have hsum : ∀ s : ℝ, u s + v s ≤ 2 * M := fun s ↦ by dsimp only [u, v]; linarith [hle s]
    have hu_lim := tendsto_atTop_ciSup hu_mono (bddAbove_of_monotone_add_le hu_mono hv_mono hsum)
    have hv_lim := tendsto_atTop_ciSup hv_mono (bddAbove_of_monotone_add_le hv_mono hu_mono
      fun s ↦ (add_comm (v s) (u s)).trans_le (hsum s))
    refine hγ.2.1 ⟨(((⨆ s, u s) - ⨆ s, v s) / 2, ((⨆ s, u s) + ⨆ s, v s) / 2), ?_⟩
    exact (((hu_lim.sub hv_lim).div_const 2).prodMk_nhds
      ((hu_lim.add hv_lim).div_const 2)).congr fun s ↦ (hγ_eq s).symm
  · by_contra hge; push Not at hge
    have hsum : ∀ s : ℝ, 2 * m ≤ u s + v s := fun s ↦ by dsimp only [u, v]; linarith [hge s]
    have hu_lim := tendsto_atBot_ciInf hu_mono (bddBelow_of_monotone_add_ge hu_mono hv_mono hsum)
    have hv_lim := tendsto_atBot_ciInf hv_mono (bddBelow_of_monotone_add_ge hv_mono hu_mono
      fun s ↦ (hsum s).trans_eq (add_comm (u s) (v s)))
    refine hγ.2.2 ⟨(((⨅ s, u s) - ⨅ s, v s) / 2, ((⨅ s, u s) + ⨅ s, v s) / 2), ?_⟩
    exact (((hu_lim.sub hv_lim).div_const 2).prodMk_nhds
      ((hu_lim.add hv_lim).div_const 2)).congr fun s ↦ (hγ_eq s).symm

/-- Every constant-time slice `univ ×ˢ {t₀}` (`t = t₀`) in `2`-dimensional Minkowski space
`(ℝ × ℝ, dx² - dt², ∂_t)` is a Cauchy surface. -/
theorem isCauchySurface_minkowski2_timeSlice (t₀ : ℝ) :
    IsCauchySurface minkowskiTimeOrientation2 (univ ×ˢ ({t₀} : Set ℝ)) := by
  rw [isCauchySurface_iff]; intro γ hγ
  obtain ⟨hcont, hstrict, htop, hbot⟩ := minkowski2_inextendible_time_properties hγ
  obtain ⟨s₁, hs₁⟩ := hbot t₀; obtain ⟨s₂, hs₂⟩ := htop t₀
  have hs₁₂ : s₁ ≤ s₂ := le_of_lt (hstrict.lt_iff_lt.mp (hs₁.trans hs₂))
  obtain ⟨s, -, hs_eq⟩ := intermediate_value_Icc hs₁₂ hcont.snd.continuousOn ⟨hs₁.le, hs₂.le⟩
  exact ⟨s, ⟨trivial, hs_eq⟩, fun s' hs' ↦ hstrict.injective (hs'.2.trans hs_eq.symm)⟩

/-- The future Cauchy development of the constant-time Cauchy surface `univ ×ˢ {t₀}` in
`2`-dimensional Minkowski space is the upper causal half-plane `{p : ℝ × ℝ | t₀ ≤ p.2}`. -/
theorem futureCauchyDevelopment_minkowski2_timeSlice (t₀ : ℝ) :
    futureCauchyDevelopment minkowskiTimeOrientation2 (univ ×ˢ ({t₀} : Set ℝ)) =
      {p : ℝ × ℝ | t₀ ≤ p.2} := by
  ext p; simp only [mem_futureCauchyDevelopment_iff, mem_ofPred_eq]; constructor
  · intro hp
    have hline := isInextendibleFutureCausalCurve_minkowski2_line p (v₁ := 0) (by norm_num)
    obtain ⟨s, hs0, -, hs_eq⟩ := hp _ hline 0 (by simp)
    simp only [mem_singleton_iff] at hs_eq; linarith
  · intro hp γ hγ s₀ hs₀
    obtain ⟨_, hstrict, -, -⟩ := minkowski2_inextendible_time_properties hγ
    obtain ⟨s₁, hs₁, -⟩ := (isCauchySurface_iff _ _).mp
      (isCauchySurface_minkowski2_timeSlice t₀) γ hγ
    exact ⟨s₁, hstrict.le_iff_le.mp (by change (γ s₁).2 ≤ (γ s₀).2; rw [hs₀, hs₁.2]; exact hp),
      hs₁⟩

/-- The past Cauchy development of the constant-time Cauchy surface `univ ×ˢ {t₀}` in
`2`-dimensional Minkowski space is the lower causal half-plane `{p : ℝ × ℝ | p.2 ≤ t₀}`. -/
theorem pastCauchyDevelopment_minkowski2_timeSlice (t₀ : ℝ) :
    pastCauchyDevelopment minkowskiTimeOrientation2 (univ ×ˢ ({t₀} : Set ℝ)) =
      {p : ℝ × ℝ | p.2 ≤ t₀} := by
  ext p; simp only [mem_pastCauchyDevelopment_iff, mem_ofPred_eq]; constructor
  · intro hp
    have hline := isInextendibleFutureCausalCurve_minkowski2_line p (v₁ := 0) (by norm_num)
    obtain ⟨s, hs0, -, hs_eq⟩ := hp _ hline 0 (by simp)
    simp only [mem_singleton_iff] at hs_eq; linarith
  · intro hp γ hγ s₀ hs₀
    obtain ⟨_, hstrict, -, -⟩ := minkowski2_inextendible_time_properties hγ
    obtain ⟨s₁, hs₁, -⟩ := (isCauchySurface_iff _ _).mp
      (isCauchySurface_minkowski2_timeSlice t₀) γ hγ
    exact ⟨s₁, hstrict.le_iff_le.mp (by change (γ s₀).2 ≤ (γ s₁).2; rw [hs₀, hs₁.2]; exact hp),
      hs₁⟩

/-- **Future Cauchy development of a spatial interval in `2`-dimensional Minkowski space.**
For `Icc (-R) R ×ˢ {0}` on `t = 0` in `(ℝ × ℝ, dx² - dt², ∂_t)`, `futureCauchyDevelopment` is
the future causal triangle `{p : ℝ × ℝ | 0 ≤ p.2 ∧ |p.1| + p.2 ≤ R}`. -/
theorem futureCauchyDevelopment_minkowski2_spatialIcc (R : ℝ) :
    futureCauchyDevelopment minkowskiTimeOrientation2 (Icc (-R) R ×ˢ ({0} : Set ℝ)) =
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ |p.1| + p.2 ≤ R} := by
  ext p; simp only [mem_futureCauchyDevelopment_iff, mem_ofPred_eq]; constructor
  · intro hp
    have hplus := isInextendibleFutureCausalCurve_minkowski2_line p (v₁ := 1) (by norm_num)
    have hminus := isInextendibleFutureCausalCurve_minkowski2_line p (v₁ := -1) (by norm_num)
    obtain ⟨s₁, hs₁0, hs₁x, hs₁t⟩ := hp _ hplus 0 (by simp)
    obtain ⟨s₂, -, hs₂x, hs₂t⟩ := hp _ hminus 0 (by simp)
    simp only [mem_singleton_iff, one_mul, neg_one_mul] at hs₁t hs₂t hs₁x hs₂x
    refine ⟨by linarith, ?_⟩
    rcases le_total 0 p.1 with hp1 | hp1
    · rw [abs_of_nonneg hp1]; linarith [hs₂x.2, hs₂t]
    · rw [abs_of_nonpos hp1]; linarith [hs₁x.1, hs₁t]
  · rintro ⟨hp2, hdiam⟩ γ hγ s₀ hs₀
    obtain ⟨_, hstrict, -, -⟩ := minkowski2_inextendible_time_properties hγ
    have hγ' := (isInextendibleFutureCausalCurve_iff _ _).mp hγ
    obtain ⟨s₁, ⟨-, hs₁t⟩, -⟩ := (isCauchySurface_iff _ _).mp
      (isCauchySurface_minkowski2_timeSlice 0) γ hγ
    simp only [mem_singleton_iff] at hs₁t
    have hs₁₀ : s₁ ≤ s₀ := hstrict.le_iff_le.mp
      (by change (γ s₁).2 ≤ (γ s₀).2; rw [hs₀, hs₁t]; exact hp2)
    refine ⟨s₁, hs₁₀, ⟨?_, hs₁t⟩⟩
    rcases hs₁₀.eq_or_lt with rfl | hlt
    · rw [hs₀]; have hp20 : p.2 = 0 := hs₀ ▸ hs₁t; exact abs_le.mp (by linarith)
    · have hlip := (minkowski2_time_lt_and_abs_fst_sub_le (hγ'.1 s₁ s₀ hlt)).2
      rw [hs₀, hs₁t, sub_zero] at hlip
      exact ⟨by linarith [neg_le_abs p.1, (abs_le.mp hlip).2],
        by linarith [le_abs_self p.1, (abs_le.mp hlip).1]⟩

/-- **Past Cauchy development of a spatial interval in `2`-dimensional Minkowski space.**
For `Icc (-R) R ×ˢ {0}` on `t = 0` in `(ℝ × ℝ, dx² - dt², ∂_t)`, `pastCauchyDevelopment` is
the past causal triangle `{p : ℝ × ℝ | p.2 ≤ 0 ∧ |p.1| - p.2 ≤ R}`. -/
theorem pastCauchyDevelopment_minkowski2_spatialIcc (R : ℝ) :
    pastCauchyDevelopment minkowskiTimeOrientation2 (Icc (-R) R ×ˢ ({0} : Set ℝ)) =
      {p : ℝ × ℝ | p.2 ≤ 0 ∧ |p.1| - p.2 ≤ R} := by
  ext p; simp only [mem_pastCauchyDevelopment_iff, mem_ofPred_eq]; constructor
  · intro hp
    have hplus := isInextendibleFutureCausalCurve_minkowski2_line p (v₁ := 1) (by norm_num)
    have hminus := isInextendibleFutureCausalCurve_minkowski2_line p (v₁ := -1) (by norm_num)
    obtain ⟨s₁, hs₁0, hs₁x, hs₁t⟩ := hp _ hplus 0 (by simp)
    obtain ⟨s₂, -, hs₂x, hs₂t⟩ := hp _ hminus 0 (by simp)
    simp only [mem_singleton_iff, one_mul, neg_one_mul] at hs₁t hs₂t hs₁x hs₂x
    refine ⟨by linarith, ?_⟩
    rcases le_total 0 p.1 with hp1 | hp1
    · rw [abs_of_nonneg hp1]; linarith [hs₁x.2, hs₁t]
    · rw [abs_of_nonpos hp1]; linarith [hs₂x.1, hs₂t]
  · rintro ⟨hp2, hdiam⟩ γ hγ s₀ hs₀
    obtain ⟨_, hstrict, -, -⟩ := minkowski2_inextendible_time_properties hγ
    have hγ' := (isInextendibleFutureCausalCurve_iff _ _).mp hγ
    obtain ⟨s₁, ⟨-, hs₁t⟩, -⟩ := (isCauchySurface_iff _ _).mp
      (isCauchySurface_minkowski2_timeSlice 0) γ hγ
    simp only [mem_singleton_iff] at hs₁t
    have hs₀₁ : s₀ ≤ s₁ := hstrict.le_iff_le.mp
      (by change (γ s₀).2 ≤ (γ s₁).2; rw [hs₀, hs₁t]; exact hp2)
    refine ⟨s₁, hs₀₁, ⟨?_, hs₁t⟩⟩
    rcases hs₀₁.eq_or_lt with rfl | hlt
    · rw [hs₀]; have hp20 : p.2 = 0 := hs₀ ▸ hs₁t; exact abs_le.mp (by linarith)
    · have hlip := (minkowski2_time_lt_and_abs_fst_sub_le (hγ'.1 s₀ s₁ hlt)).2
      rw [hs₀, hs₁t, zero_sub] at hlip
      exact ⟨by linarith [neg_le_abs p.1, (abs_le.mp hlip).1],
        by linarith [le_abs_self p.1, (abs_le.mp hlip).2]⟩

/-- **Causal-diamond theorem for `2`-dimensional Minkowski space.**
The total Cauchy development of the spatial interval `Icc (-R) R ×ˢ {0}` on `t = 0` in
`(ℝ × ℝ, dx² - dt², ∂_t)` is the closed causal diamond `{p : ℝ × ℝ | |p.1| + |p.2| ≤ R}`. -/
theorem cauchyDevelopment_minkowski2_spatialIcc (R : ℝ) :
    cauchyDevelopment minkowskiTimeOrientation2 (Icc (-R) R ×ˢ ({0} : Set ℝ)) =
      {p : ℝ × ℝ | |p.1| + |p.2| ≤ R} := by
  rw [cauchyDevelopment_def, futureCauchyDevelopment_minkowski2_spatialIcc,
    pastCauchyDevelopment_minkowski2_spatialIcc]
  ext p; simp only [mem_union, mem_ofPred_eq]
  rcases le_total 0 p.2 with hp2 | hp2
  · rw [abs_of_nonneg hp2]
    exact ⟨fun h ↦ h.elim And.right fun ⟨_, hle⟩ ↦ by linarith, fun h ↦ Or.inl ⟨hp2, h⟩⟩
  · rw [abs_of_nonpos hp2]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hle⟩ ↦ by linarith) fun ⟨_, hle⟩ ↦ by linarith,
      fun h ↦ Or.inr ⟨hp2, by linarith⟩⟩

/-- Pointwise membership criterion for the total Cauchy development of `Icc (-R) R ×ˢ {0}` in
`2`-dimensional Minkowski space. -/
theorem mem_cauchyDevelopment_minkowski2_spatialIcc_iff (R : ℝ) (p : ℝ × ℝ) :
    p ∈ cauchyDevelopment minkowskiTimeOrientation2 (Icc (-R) R ×ˢ ({0} : Set ℝ)) ↔
      |p.1| + |p.2| ≤ R := by
  rw [cauchyDevelopment_minkowski2_spatialIcc, mem_ofPred_eq]

/-- Every point outside the closed causal diamond (`R < |p.1| + |p.2|`) lies outside the total
Cauchy development of `Icc (-R) R ×ˢ {0}` in `2`-dimensional Minkowski space. -/
theorem notMem_cauchyDevelopment_minkowski2_spatialIcc_of_lt (R : ℝ) {p : ℝ × ℝ}
    (hp : R < |p.1| + |p.2|) :
    p ∉ cauchyDevelopment minkowskiTimeOrientation2 (Icc (-R) R ×ˢ ({0} : Set ℝ)) := by
  rw [mem_cauchyDevelopment_minkowski2_spatialIcc_iff]; exact not_le.mpr hp

/-- **Timelike worldline contrast.** For any timelike segment `{x₀} ×ˢ Icc a b` along `x = x₀` in
`2`-dimensional Minkowski space, the total Cauchy development collapses to `{x₀} ×ˢ Icc a b`. -/
theorem cauchyDevelopment_minkowski2_timelikeIcc (x₀ a b : ℝ) :
    cauchyDevelopment minkowskiTimeOrientation2 (({x₀} : Set ℝ) ×ˢ Icc a b) =
      ({x₀} : Set ℝ) ×ˢ Icc a b := by
  refine Subset.antisymm (fun p hp ↦ ?_)
    (subset_cauchyDevelopment minkowskiTimeOrientation2 _)
  rw [mem_cauchyDevelopment_iff_exists] at hp
  have hvert := isInextendibleFutureCausalCurve_minkowski2_line p (v₁ := 0) (by norm_num)
  obtain ⟨_, hpx, -⟩ := hp _ hvert 0 (by simp)
  simp only [zero_mul, add_zero, mem_singleton_iff] at hpx
  have hnull := isInextendibleFutureCausalCurve_minkowski2_line p (v₁ := 1) (by norm_num)
  obtain ⟨s, hsx, hst⟩ := hp _ hnull 0 (by simp)
  simp only [one_mul, mem_singleton_iff, hpx] at hsx
  have hs0 : s = 0 := by linarith
  rw [hs0, add_zero] at hst; exact ⟨hpx, hst⟩

/-- The future Cauchy development of `{x₀} ×ˢ Icc a b` in `2`-dimensional Minkowski space equals
`{x₀} ×ˢ Icc a b`. -/
theorem futureCauchyDevelopment_minkowski2_timelikeIcc (x₀ a b : ℝ) :
    futureCauchyDevelopment minkowskiTimeOrientation2 (({x₀} : Set ℝ) ×ˢ Icc a b) =
      ({x₀} : Set ℝ) ×ˢ Icc a b :=
  Subset.antisymm ((futureCauchyDevelopment_subset_cauchyDevelopment _ _).trans_eq
    (cauchyDevelopment_minkowski2_timelikeIcc x₀ a b)) (subset_futureCauchyDevelopment _ _)

/-- The past Cauchy development of `{x₀} ×ˢ Icc a b` in `2`-dimensional Minkowski space equals
`{x₀} ×ˢ Icc a b`. -/
theorem pastCauchyDevelopment_minkowski2_timelikeIcc (x₀ a b : ℝ) :
    pastCauchyDevelopment minkowskiTimeOrientation2 (({x₀} : Set ℝ) ×ˢ Icc a b) =
      ({x₀} : Set ℝ) ×ˢ Icc a b :=
  Subset.antisymm ((pastCauchyDevelopment_subset_cauchyDevelopment _ _).trans_eq
    (cauchyDevelopment_minkowski2_timelikeIcc x₀ a b)) (subset_pastCauchyDevelopment _ _)

end Minkowski2

end Lorentzian
