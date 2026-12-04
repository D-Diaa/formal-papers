module

public import PaperLib.Dynamics.Surface.PlanarFoliation
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Measured Foliations, Pushforward Functoriality, and Minimal Kronecker Foliations

This module develops measured foliations `(F, μ)` on topological spaces, positive scaling and
functorial homeomorphism pushforward of measured foliations, the standard horizontal and vertical
planar measured foliations on `ℝ × ℝ` via truncated real metric diameters, leaf saturations and
minimal singular foliations (`Dynamics.SingularFoliation.IsMinimal`), open-set and clopen
leaf-saturation minimality criteria, and the linear Kronecker foliation `K_α` of slope `α ∈ ℝ` on
the two-torus `UnitAddCircle × UnitAddCircle`, proving regular `2`-separatrix local plaques for all
slopes and minimality with proper distinct leaves for irrational slopes.

## Main declarations

- `Dynamics.MeasuredFoliation`: bundled measured foliation `(F, μ)` on a topological space `S` with
  non-negativity, empty/singleton vanishing, transverse-arc positivity, interior arc-splitting
  additivity, and leaf-isotopy invariance.
- `Dynamics.MeasuredFoliation.scale`, `Dynamics.MeasuredFoliation.map`: positive scalar
  multiplication and functorial homeomorphism pushforward `(e_* μ)(J) = μ(e⁻¹(J))` of measured
  foliations.
- `Dynamics.planarHorizontalMeasuredFoliation`, `Dynamics.planarVerticalMeasuredFoliation`:
  standard horizontal and vertical measured foliations on `ℝ × ℝ` with truncated coordinate-diameter
  transverse measures and explicit segment evaluations.
- `Dynamics.SingularFoliation.leafSaturation`, `Dynamics.SingularFoliation.IsMinimal`: leaf
  saturation `⋃ y ∈ A, L_y` and minimality (`∀ x, Dense L_x`) of singular foliations, with
  pushforward invariance and clopen leaf-saturation characterizations on connected spaces.
- `Dynamics.kroneckerFoliation`: linear Kronecker foliation `K_α` of slope `α ∈ ℝ` on
  `UnitAddCircle × UnitAddCircle`, together with local `2`-separatrix plaque realization for every
  `α ∈ ℝ`, minimality and proper distinct leaves for `Irrational α`, and non-minimality at `α = 0`.
-/

@[expose] public section

namespace Dynamics

section MeasuredFoliationCore

/-- A measured foliation `(F, μ)` on a topological space `S` equips a singular foliation `F` on `S`
with a transverse measure functional `μ : Set S → ℝ` that is non-negative, vanishes on `∅` and
singletons, is strictly positive on every transverse arc image `γ([0, 1])`, is additive under
splitting any transverse arc at `t ∈ (0, 1)`, and is invariant under leaf isotopy. -/
@[ext]
structure MeasuredFoliation (S : Type*) [TopologicalSpace S] where
  /-- The underlying singular foliation `F` on `S`. -/
  toSingularFoliation : SingularFoliation S
  /-- The transverse measure functional `μ : Set S → ℝ`. -/
  measure : Set S → ℝ
  /-- Non-negativity `0 ≤ μ(J)` on every subset `J ⊆ S`. -/
  measure_nonneg : ∀ J : Set S, 0 ≤ measure J
  /-- Empty-set normalization `μ(∅) = 0`. -/
  measure_empty : measure ∅ = 0
  /-- Non-atomicity `μ({x}) = 0` on every singleton `{x}`. -/
  measure_singleton : ∀ x : S, measure {x} = 0
  /-- Strict positivity `0 < μ(γ([0, 1]))` on every transverse arc `γ` of `F`. -/
  measure_transverse_pos :
    ∀ {γ : ℝ → S}, toSingularFoliation.IsTransverseArc γ → 0 < measure (γ '' Set.Icc 0 1)
  /-- Additivity `μ(γ([0, 1])) = μ(γ_{≤ t}([0, 1])) + μ(γ_{≥ t}([0, 1]))` at `t ∈ (0, 1)`. -/
  measure_splitArc :
    ∀ {γ : ℝ → S} {t : ℝ}, toSingularFoliation.IsTransverseArc γ → t ∈ Set.Ioo (0 : ℝ) 1 →
      measure (γ '' Set.Icc 0 1) =
        measure (splitArcLeft t γ '' Set.Icc 0 1) + measure (splitArcRight t γ '' Set.Icc 0 1)
  /-- Leaf-isotopy invariance `μ(α([0, 1])) = μ(β([0, 1]))` for leaf-isotopic arcs `α, β`. -/
  measure_leafIsotopic :
    ∀ {α β : ℝ → S}, toSingularFoliation.AreLeafIsotopic α β →
      measure (α '' Set.Icc 0 1) = measure (β '' Set.Icc 0 1)

attribute [simp, grind =] MeasuredFoliation.measure_empty MeasuredFoliation.measure_singleton

namespace MeasuredFoliation

section Basic

variable {S : Type*} [TopologicalSpace S] (M : MeasuredFoliation S)

/-- Every subsingleton subset `J ⊆ S` has transverse measure `0`. -/
theorem measure_subsingleton {J : Set S} (hJ : J.Subsingleton) : M.measure J = 0 := by
  rcases hJ.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · exact M.measure_empty
  · exact M.measure_singleton x

/-- Rescaling the transverse measure of `M` by a positive real scalar `c > 0`. -/
def scale (M : MeasuredFoliation S) (c : ℝ) (hc : 0 < c) : MeasuredFoliation S where
  toSingularFoliation := M.toSingularFoliation
  measure J := c * M.measure J
  measure_nonneg J := mul_nonneg hc.le (M.measure_nonneg J)
  measure_empty := by simp
  measure_singleton x := by simp
  measure_transverse_pos hγ := mul_pos hc (M.measure_transverse_pos hγ)
  measure_splitArc hγ ht := by rw [M.measure_splitArc hγ ht, mul_add]
  measure_leafIsotopic hαβ := congr_arg (c * ·) (M.measure_leafIsotopic hαβ)

/-- Rescaling leaves the underlying singular foliation unchanged. -/
@[simp, grind =]
theorem scale_toSingularFoliation (c : ℝ) (hc : 0 < c) :
    (M.scale c hc).toSingularFoliation = M.toSingularFoliation := rfl

/-- Rescaling multiplies the transverse measure of every subset by `c`. -/
@[simp, grind =]
theorem scale_measure (c : ℝ) (hc : 0 < c) (J : Set S) :
    (M.scale c hc).measure J = c * M.measure J := rfl

/-- Rescaling a measured foliation by `1` leaves it unchanged. -/
@[simp, grind =]
theorem scale_one : M.scale 1 zero_lt_one = M := by ext <;> simp

/-- Iterated positive scaling multiplies the scaling factors. -/
theorem scale_scale (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (M.scale c₁ hc₁).scale c₂ hc₂ = M.scale (c₂ * c₁) (mul_pos hc₂ hc₁) := by
  ext <;> simp [mul_assoc]

end Basic

section Pushforward

variable {S S' S'' : Type*} [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace S'']

private lemma preimage_image_homeomorph (e : S ≃ₜ S') (δ : ℝ → S') :
    e ⁻¹' (δ '' Set.Icc 0 1) = (e.symm ∘ δ) '' Set.Icc 0 1 := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image, Function.comp_apply]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by rw [h, e.symm_apply_apply]⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by rw [← h, e.apply_symm_apply]⟩⟩

private lemma isTransverseArc_symm_comp {F : SingularFoliation S} (e : S ≃ₜ S') {γ : ℝ → S'}
    (hγ : (F.map e).IsTransverseArc γ) : F.IsTransverseArc (e.symm ∘ γ) := by
  have h := hγ.map e.symm
  rwa [SingularFoliation.map_symm_map] at h

private lemma areLeafIsotopic_symm_comp {F : SingularFoliation S} (e : S ≃ₜ S') {α β : ℝ → S'}
    (h : (F.map e).AreLeafIsotopic α β) : F.AreLeafIsotopic (e.symm ∘ α) (e.symm ∘ β) := by
  have hm := h.map e.symm
  rwa [SingularFoliation.map_symm_map] at hm

/-- Functorial pushforward `e_*(F, μ) = (e_* F, J ↦ μ(e⁻¹(J)))` of a measured foliation along a
homeomorphism `e : S ≃ₜ S'`. -/
def map (M : MeasuredFoliation S) (e : S ≃ₜ S') : MeasuredFoliation S' where
  toSingularFoliation := M.toSingularFoliation.map e
  measure J := M.measure (e ⁻¹' J)
  measure_nonneg J := M.measure_nonneg (e ⁻¹' J)
  measure_empty := by simp
  measure_singleton y := by
    have hpre : (e ⁻¹' ({y} : Set S')) = {e.symm y} :=
      Set.ext fun x ↦ by simp [e.eq_symm_apply]
    rw [hpre, M.measure_singleton]
  measure_transverse_pos hγ := by
    rw [preimage_image_homeomorph]
    exact M.measure_transverse_pos (isTransverseArc_symm_comp e hγ)
  measure_splitArc hγ ht := by
    simp only [preimage_image_homeomorph, comp_splitArcLeft, comp_splitArcRight]
    exact M.measure_splitArc (isTransverseArc_symm_comp e hγ) ht
  measure_leafIsotopic hαβ := by
    simp only [preimage_image_homeomorph]
    exact M.measure_leafIsotopic (areLeafIsotopic_symm_comp e hαβ)

/-- The underlying singular foliation of `M.map e` is `M.toSingularFoliation.map e`. -/
@[simp, grind =]
theorem map_toSingularFoliation (M : MeasuredFoliation S) (e : S ≃ₜ S') :
    (M.map e).toSingularFoliation = M.toSingularFoliation.map e := rfl

/-- The transverse measure of `M.map e` evaluates on `J` as `M.measure (e ⁻¹' J)`. -/
@[simp, grind =]
theorem map_measure (M : MeasuredFoliation S) (e : S ≃ₜ S') (J : Set S') :
    (M.map e).measure J = M.measure (e ⁻¹' J) := rfl

/-- Equivalent image expression `(M.map e).measure J = M.measure (e.symm '' J)`. -/
theorem map_measure_eq_image_symm (M : MeasuredFoliation S) (e : S ≃ₜ S') (J : Set S') :
    (M.map e).measure J = M.measure (e.symm '' J) := by
  rw [map_measure, Homeomorph.image_symm]

/-- Pushing a measured foliation forward along the identity homeomorphism leaves it unchanged. -/
@[simp, grind =]
theorem map_refl (M : MeasuredFoliation S) : M.map (Homeomorph.refl S) = M := by ext <;> simp

/-- Pushforward of measured foliations respects composition of homeomorphisms. -/
@[simp, grind =]
theorem map_trans (M : MeasuredFoliation S) (e₁ : S ≃ₜ S') (e₂ : S' ≃ₜ S'') :
    M.map (e₁.trans e₂) = (M.map e₁).map e₂ :=
  MeasuredFoliation.ext (SingularFoliation.map_trans M.toSingularFoliation e₁ e₂)
    (funext fun _ ↦ rfl)

/-- Pushing forward along `e` and then `e.symm` recovers `M`. -/
@[simp, grind =]
theorem map_symm_map (M : MeasuredFoliation S) (e : S ≃ₜ S') :
    (M.map e).map e.symm = M := by rw [← map_trans, Homeomorph.self_trans_symm, map_refl]

/-- Pushing forward along `e.symm` and then `e` recovers `M`. -/
@[simp, grind =]
theorem map_map_symm (M : MeasuredFoliation S') (e : S ≃ₜ S') :
    (M.map e.symm).map e = M := by rw [← map_trans, Homeomorph.symm_trans_self, map_refl]

/-- Homeomorphism pushforward commutes with positive scalar multiplication. -/
theorem map_scale (M : MeasuredFoliation S) (e : S ≃ₜ S') (c : ℝ) (hc : 0 < c) :
    (M.scale c hc).map e = (M.map e).scale c hc := by ext <;> simp

end Pushforward

end MeasuredFoliation

end MeasuredFoliationCore

section PlanarMeasuredFoliations

private lemma real_diam_uIcc (a b : ℝ) : Metric.diam (Set.uIcc a b) = |b - a| := by
  rw [← Set.Icc_min_max, Real.diam_Icc min_le_max, max_sub_min_eq_abs, abs_sub_comm]

private lemma abs_sub_eq_add_of_mem_uIcc {a b c : ℝ} (hc : c ∈ Set.uIcc a b) :
    |b - a| = |c - a| + |b - c| := by
  rcases Set.mem_uIcc.mp hc with ⟨hac, hcb⟩ | ⟨hbc, hca⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (hac.trans hcb)), abs_of_nonneg (sub_nonneg.mpr hac),
      abs_of_nonneg (sub_nonneg.mpr hcb)]; ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (hbc.trans hca)), abs_of_nonpos (sub_nonpos.mpr hca),
      abs_of_nonpos (sub_nonpos.mpr hbc)]; ring

private lemma image_affine_Icc_eq_uIcc (a b : ℝ) :
    (fun t : ℝ ↦ a + t * (b - a)) '' Set.Icc 0 1 = Set.uIcc a b := by
  have hu : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  refine Set.Subset.antisymm (fun y ⟨t, ⟨ht0, ht1⟩, hty⟩ ↦ hty ▸ ?_) ?_
  · rcases le_total a b with h | h
    · exact Set.uIcc_of_le h ▸ ⟨by nlinarith, by nlinarith⟩
    · exact Set.uIcc_of_ge h ▸ ⟨by nlinarith, by nlinarith⟩
  · have hcont : ContinuousOn (fun t : ℝ ↦ a + t * (b - a)) (Set.uIcc 0 1) :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
    simpa [hu] using intermediate_value_uIcc hcont

private lemma injOn_snd_of_isTransverseArc_planarHorizontalFoliation {γ : ℝ → ℝ × ℝ}
    (hγ : planarHorizontalFoliation.IsTransverseArc γ) :
    Set.InjOn (Prod.snd ∘ γ) (Set.Icc 0 1) := by
  refine injOn_Icc_of_locally_injOn (continuous_snd.comp_continuousOn hγ.continuousOn)
    fun t ht ↦ ?_
  obtain ⟨U, hU, δ, hδ, hsub, hinj⟩ := hγ.local_plaque_injOn ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (γ t)
    (hsub ⟨t, ⟨ht, ⟨by linarith, by linarith⟩⟩, rfl⟩)
  obtain ⟨δ', hδ', hmap⟩ := Metric.continuousWithinAt_iff.mp (hγ.continuousOn t ht) ε hε
  refine ⟨min δ δ', lt_min hδ hδ', fun s₁ hs₁ s₂ hs₂ heq ↦ hinj
    ⟨hs₁.1, ⟨by linarith [hs₁.2.1, min_le_left δ δ'], by linarith [hs₁.2.2, min_le_left δ δ']⟩⟩
    ⟨hs₂.1, ⟨by linarith [hs₂.2.1, min_le_left δ δ'], by linarith [hs₂.2.2, min_le_left δ δ']⟩⟩
    ?_⟩
  have hb₁ : γ s₁ ∈ Set.Ioo ((γ t).1 - ε) ((γ t).1 + ε) ×ˢ
      Set.Ioo ((γ t).2 - ε) ((γ t).2 + ε) := by
    have hd : dist (γ s₁) (γ t) < ε := hmap hs₁.1 <| by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs₁.2.1, min_le_right δ δ'], by linarith [hs₁.2.2, min_le_right δ δ']⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hd
    exact ⟨⟨by linarith [hd.1.1], by linarith [hd.1.2]⟩,
      ⟨by linarith [hd.2.1], by linarith [hd.2.2]⟩⟩
  have hb₂ : γ s₂ ∈ Set.Ioo ((γ t).1 - ε) ((γ t).1 + ε) ×ˢ
      Set.Ioo ((γ t).2 - ε) ((γ t).2 + ε) := by
    have hd : dist (γ s₂) (γ t) < ε := hmap hs₂.1 <| by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs₂.2.1, min_le_right δ δ'], by linarith [hs₂.2.2, min_le_right δ δ']⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hd
    exact ⟨⟨by linarith [hd.1.1], by linarith [hd.1.2]⟩,
      ⟨by linarith [hd.2.1], by linarith [hd.2.2]⟩⟩
  have hbox_sub : Set.Ioo ((γ t).1 - ε) ((γ t).1 + ε) ×ˢ
      Set.Ioo ((γ t).2 - ε) ((γ t).2 + ε) ⊆ U := fun p ⟨hp1, hp2⟩ ↦ hball <| by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hp1.1], by linarith [hp1.2]⟩, ⟨by linarith [hp2.1], by linarith [hp2.2]⟩⟩
  have hlf : planarHorizontalFoliation.leaf (γ s₁) = planarHorizontalFoliation.leaf (γ s₂) := by
    ext q
    simp only [Function.comp_apply, planarHorizontalFoliation_leaf, Set.mem_ofPred_eq] at heq ⊢
    rw [heq]
  have hconv : Convex ℝ (planarHorizontalFoliation.leaf (γ s₂) ∩
      (Set.Ioo ((γ t).1 - ε) ((γ t).1 + ε) ×ˢ Set.Ioo ((γ t).2 - ε) ((γ t).2 + ε))) :=
    (convex_iff_forall_pos.mpr fun p hp q hq a b _ _ hab ↦ by
      change a * p.2 + b * q.2 = (γ s₂).2
      have hp2 : p.2 = (γ s₂).2 := hp
      have hq2 : q.2 = (γ s₂).2 := hq
      rw [hp2, hq2, ← add_mul, hab, one_mul]).inter
        ((convex_Ioo _ _).prod (convex_Ioo _ _))
  have hmem : γ s₁ ∈ planarHorizontalFoliation.plaqueComponent U (γ s₂) := by
    rw [planarHorizontalFoliation.plaqueComponent_def]
    exact hconv.isPreconnected.subset_connectedComponentIn
      ⟨planarHorizontalFoliation.mem_leaf_self _, hb₂⟩
      (Set.inter_subset_inter_right _ hbox_sub)
      ⟨hlf ▸ planarHorizontalFoliation.mem_leaf_self _, hb₁⟩
  simp only [planarHorizontalFoliation.plaqueComponent_def, hlf] at hmem ⊢
  exact (connectedComponentIn_eq hmem).symm

private lemma injOn_fst_of_isTransverseArc_planarVerticalFoliation {γ : ℝ → ℝ × ℝ}
    (hγ : planarVerticalFoliation.IsTransverseArc γ) :
    Set.InjOn (Prod.fst ∘ γ) (Set.Icc 0 1) := by
  have hswap : planarHorizontalFoliation.IsTransverseArc (Prod.swap ∘ γ) := by
    have hm := hγ.map (Homeomorph.prodComm ℝ ℝ).symm
    have heq : planarVerticalFoliation.map (Homeomorph.prodComm ℝ ℝ).symm =
        planarHorizontalFoliation := by
      rw [← map_prodComm_planarHorizontalFoliation, SingularFoliation.map_symm_map]
    rwa [heq] at hm
  exact injOn_snd_of_isTransverseArc_planarHorizontalFoliation hswap

/-- For every transverse arc `γ` of `planarHorizontalFoliation`, the second-coordinate projection of
`γ([0, 1])` is `uIcc (γ 0).2 (γ 1).2`. -/
theorem snd_image_of_isTransverseArc_planarHorizontalFoliation {γ : ℝ → ℝ × ℝ}
    (hγ : planarHorizontalFoliation.IsTransverseArc γ) :
    Prod.snd '' (γ '' Set.Icc 0 1) = Set.uIcc (γ 0).2 (γ 1).2 :=
  hγ.image_eq_uIcc_of_locally_injOn continuous_snd fun _ _ ↦
    ⟨1, zero_lt_one, (injOn_snd_of_isTransverseArc_planarHorizontalFoliation hγ).mono
      Set.inter_subset_left⟩

/-- For every transverse arc `γ` of `planarVerticalFoliation`, the first-coordinate projection of
`γ([0, 1])` is `uIcc (γ 0).1 (γ 1).1`. -/
theorem fst_image_of_isTransverseArc_planarVerticalFoliation {γ : ℝ → ℝ × ℝ}
    (hγ : planarVerticalFoliation.IsTransverseArc γ) :
    Prod.fst '' (γ '' Set.Icc 0 1) = Set.uIcc (γ 0).1 (γ 1).1 :=
  hγ.image_eq_uIcc_of_locally_injOn continuous_fst fun _ _ ↦
    ⟨1, zero_lt_one, (injOn_fst_of_isTransverseArc_planarVerticalFoliation hγ).mono
      Set.inter_subset_left⟩

/-- Standard horizontal measured foliation on `ℝ × ℝ` over `planarHorizontalFoliation` with
transverse measure `μ(J) = Metric.diam (Prod.snd '' J)`. -/
noncomputable def planarHorizontalMeasuredFoliation : MeasuredFoliation (ℝ × ℝ) where
  toSingularFoliation := planarHorizontalFoliation
  measure J := Metric.diam (Prod.snd '' J)
  measure_nonneg _ := Metric.diam_nonneg
  measure_empty := by simp
  measure_singleton _ := by simp
  measure_transverse_pos {γ} hγ := by
    rw [snd_image_of_isTransverseArc_planarHorizontalFoliation hγ, real_diam_uIcc, abs_pos,
      sub_ne_zero]
    exact fun heq ↦ one_ne_zero (injOn_snd_of_isTransverseArc_planarHorizontalFoliation hγ
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ heq)
  measure_splitArc {γ t} hγ ht := by
    have hL := hγ.splitArcLeft ht
    have hR := hγ.splitArcRight ht
    have himg := snd_image_of_isTransverseArc_planarHorizontalFoliation hγ
    have hmem : (γ t).2 ∈ Set.uIcc (γ 0).2 (γ 1).2 :=
      himg ▸ ⟨γ t, ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, rfl⟩
    simp only [himg, snd_image_of_isTransverseArc_planarHorizontalFoliation hL,
      snd_image_of_isTransverseArc_planarHorizontalFoliation hR,
      splitArcLeft_apply, splitArcRight_apply, mul_zero, mul_one, add_zero, add_sub_cancel,
      real_diam_uIcc]
    exact abs_sub_eq_add_of_mem_uIcc hmem
  measure_leafIsotopic {α β} hαβ := by
    have himgα := snd_image_of_isTransverseArc_planarHorizontalFoliation hαβ.isTransverseArc_left
    have himgβ := snd_image_of_isTransverseArc_planarHorizontalFoliation hαβ.isTransverseArc_right
    have h0 : (β 0).2 = (α 0).2 := by simpa using hαβ.apply_zero_mem_leaf
    have h1 : (β 1).2 = (α 1).2 := by simpa using hαβ.apply_one_mem_leaf
    rw [himgα, himgβ, real_diam_uIcc, real_diam_uIcc, h0, h1]

/-- The underlying singular foliation of `planarHorizontalMeasuredFoliation` is
`planarHorizontalFoliation`. -/
@[simp, grind =]
theorem planarHorizontalMeasuredFoliation_toSingularFoliation :
    planarHorizontalMeasuredFoliation.toSingularFoliation = planarHorizontalFoliation := rfl

/-- The transverse measure of `planarHorizontalMeasuredFoliation` on `J` is
`Metric.diam (Prod.snd '' J)`. -/
@[simp, grind =]
theorem planarHorizontalMeasuredFoliation_measure (J : Set (ℝ × ℝ)) :
    planarHorizontalMeasuredFoliation.measure J = Metric.diam (Prod.snd '' J) := rfl

/-- When `Prod.snd '' J` is bounded below and bounded above, `planarHorizontalMeasuredFoliation`
evaluates to `sSup (Prod.snd '' J) - sInf (Prod.snd '' J)`. -/
theorem planarHorizontalMeasuredFoliation_measure_of_bdd {J : Set (ℝ × ℝ)}
    (hbelow : BddBelow (Prod.snd '' J)) (habove : BddAbove (Prod.snd '' J)) :
    planarHorizontalMeasuredFoliation.measure J = sSup (Prod.snd '' J) - sInf (Prod.snd '' J) :=
  Real.diam_eq (Metric.isBounded_of_bddAbove_of_bddBelow habove hbelow)

/-- When `Prod.snd '' J` is unbounded, `planarHorizontalMeasuredFoliation` truncates to `0`. -/
theorem planarHorizontalMeasuredFoliation_measure_of_not_bdd {J : Set (ℝ × ℝ)}
    (h : ¬ (BddBelow (Prod.snd '' J) ∧ BddAbove (Prod.snd '' J))) :
    planarHorizontalMeasuredFoliation.measure J = 0 :=
  Metric.diam_eq_zero_of_unbounded fun hbdd ↦ h ⟨hbdd.bddBelow, hbdd.bddAbove⟩

/-- Evaluation of `planarHorizontalMeasuredFoliation` on any vertical affine segment
`t ↦ (x₀, y₀ + t * (y₁ - y₀))` equals `|y₁ - y₀|`. -/
theorem measure_planarHorizontalMeasuredFoliation_verticalSeg (x₀ y₀ y₁ : ℝ) :
    planarHorizontalMeasuredFoliation.measure
      ((fun t : ℝ ↦ (x₀, y₀ + t * (y₁ - y₀))) '' Set.Icc 0 1) = |y₁ - y₀| := by
  rw [planarHorizontalMeasuredFoliation_measure, ← Set.image_comp]
  change Metric.diam ((fun t : ℝ ↦ y₀ + t * (y₁ - y₀)) '' Set.Icc 0 1) = |y₁ - y₀|
  rw [image_affine_Icc_eq_uIcc, real_diam_uIcc]

private lemma snd_preimage_prodComm_eq_fst_image (J : Set (ℝ × ℝ)) :
    Prod.snd '' ((Homeomorph.prodComm ℝ ℝ) ⁻¹' J) = Prod.fst '' J := by
  ext x
  simp only [Set.mem_image, Set.mem_preimage, Homeomorph.coe_prodComm, Prod.exists]
  exact ⟨fun ⟨a, b, h, hbx⟩ ↦ ⟨b, a, h, hbx⟩, fun ⟨a, b, h, hax⟩ ↦ ⟨b, a, h, hax⟩⟩

/-- Standard vertical measured foliation on `ℝ × ℝ` over `planarVerticalFoliation` with transverse
measure `μ(J) = Metric.diam (Prod.fst '' J)`. -/
noncomputable def planarVerticalMeasuredFoliation : MeasuredFoliation (ℝ × ℝ) where
  toSingularFoliation := planarVerticalFoliation
  measure J := Metric.diam (Prod.fst '' J)
  measure_nonneg _ := Metric.diam_nonneg
  measure_empty := by simp
  measure_singleton _ := by simp
  measure_transverse_pos {γ} hγ := by
    rw [fst_image_of_isTransverseArc_planarVerticalFoliation hγ, real_diam_uIcc, abs_pos,
      sub_ne_zero]
    exact fun heq ↦ one_ne_zero (injOn_fst_of_isTransverseArc_planarVerticalFoliation hγ
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ heq)
  measure_splitArc {γ t} hγ ht := by
    have hL := hγ.splitArcLeft ht
    have hR := hγ.splitArcRight ht
    have himg := fst_image_of_isTransverseArc_planarVerticalFoliation hγ
    have hmem : (γ t).1 ∈ Set.uIcc (γ 0).1 (γ 1).1 :=
      himg ▸ ⟨γ t, ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, rfl⟩
    simp only [himg, fst_image_of_isTransverseArc_planarVerticalFoliation hL,
      fst_image_of_isTransverseArc_planarVerticalFoliation hR,
      splitArcLeft_apply, splitArcRight_apply, mul_zero, mul_one, add_zero, add_sub_cancel,
      real_diam_uIcc]
    exact abs_sub_eq_add_of_mem_uIcc hmem
  measure_leafIsotopic {α β} hαβ := by
    have himgα := fst_image_of_isTransverseArc_planarVerticalFoliation hαβ.isTransverseArc_left
    have himgβ := fst_image_of_isTransverseArc_planarVerticalFoliation hαβ.isTransverseArc_right
    have h0 : (β 0).1 = (α 0).1 := by simpa using hαβ.apply_zero_mem_leaf
    have h1 : (β 1).1 = (α 1).1 := by simpa using hαβ.apply_one_mem_leaf
    rw [himgα, himgβ, real_diam_uIcc, real_diam_uIcc, h0, h1]

/-- The underlying singular foliation of `planarVerticalMeasuredFoliation` is
`planarVerticalFoliation`. -/
@[simp, grind =]
theorem planarVerticalMeasuredFoliation_toSingularFoliation :
    planarVerticalMeasuredFoliation.toSingularFoliation = planarVerticalFoliation := rfl

/-- The transverse measure of `planarVerticalMeasuredFoliation` on `J` is
`Metric.diam (Prod.fst '' J)`. -/
@[simp, grind =]
theorem planarVerticalMeasuredFoliation_measure (J : Set (ℝ × ℝ)) :
    planarVerticalMeasuredFoliation.measure J = Metric.diam (Prod.fst '' J) := rfl

/-- Coordinate swap `(x, y) ↦ (y, x)` pushes `planarHorizontalMeasuredFoliation` forward to
`planarVerticalMeasuredFoliation`. -/
theorem map_prodComm_planarHorizontalMeasuredFoliation :
    planarHorizontalMeasuredFoliation.map (Homeomorph.prodComm ℝ ℝ) =
      planarVerticalMeasuredFoliation :=
  MeasuredFoliation.ext map_prodComm_planarHorizontalFoliation <| funext fun J ↦ by
    change Metric.diam (Prod.snd '' ((Homeomorph.prodComm ℝ ℝ) ⁻¹' J)) = Metric.diam (Prod.fst '' J)
    rw [snd_preimage_prodComm_eq_fst_image]

/-- Evaluation of `planarVerticalMeasuredFoliation` on any horizontal affine segment
`t ↦ (x₀ + t * (x₁ - x₀), y₀)` equals `|x₁ - x₀|`. -/
theorem measure_planarVerticalMeasuredFoliation_horizontalSeg (x₀ x₁ y₀ : ℝ) :
    planarVerticalMeasuredFoliation.measure
      ((fun t : ℝ ↦ (x₀ + t * (x₁ - x₀), y₀)) '' Set.Icc 0 1) = |x₁ - x₀| := by
  rw [planarVerticalMeasuredFoliation_measure, ← Set.image_comp]
  change Metric.diam ((fun t : ℝ ↦ x₀ + t * (x₁ - x₀)) '' Set.Icc 0 1) = |x₁ - x₀|
  rw [image_affine_Icc_eq_uIcc, real_diam_uIcc]

/-- `MeasuredFoliation (ℝ × ℝ)` is nontrivial because `planarHorizontalMeasuredFoliation` and
`planarVerticalMeasuredFoliation` assign transverse measures `1` and `0` to `{0} × [0, 1]`. -/
scoped instance instNontrivialMeasuredFoliationRealProd :
    Nontrivial (MeasuredFoliation (ℝ × ℝ)) := by
  refine ⟨planarHorizontalMeasuredFoliation, planarVerticalMeasuredFoliation, fun h ↦ ?_⟩
  have hm := congr_fun (congr_arg MeasuredFoliation.measure h)
    ((fun t : ℝ ↦ ((0 : ℝ), 0 + t * (1 - 0))) '' Set.Icc 0 1)
  have h1 : planarHorizontalMeasuredFoliation.measure
      ((fun t : ℝ ↦ ((0 : ℝ), 0 + t * (1 - 0))) '' Set.Icc 0 1) = 1 := by
    simpa using measure_planarHorizontalMeasuredFoliation_verticalSeg 0 0 1
  have h0 : planarVerticalMeasuredFoliation.measure
      ((fun t : ℝ ↦ ((0 : ℝ), 0 + t * (1 - 0))) '' Set.Icc 0 1) = 0 := by
    rw [planarVerticalMeasuredFoliation_measure, ← Set.image_comp]
    have hsub : ((Prod.fst ∘ fun t : ℝ ↦ ((0 : ℝ), 0 + t * (1 - 0))) '' Set.Icc 0 1).Subsingleton :=
      fun _ ⟨_, _, ha⟩ _ ⟨_, _, hb⟩ ↦ ha.symm.trans hb
    exact Metric.diam_subsingleton hsub
  linarith

end PlanarMeasuredFoliations

section MinimalFoliations

namespace SingularFoliation

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- The leaf saturation `Sat_F(A) := ⋃ y ∈ A, L_y` of a subset `A ⊆ S` under a singular foliation
`F`. -/
def leafSaturation (F : SingularFoliation S) (A : Set S) : Set S :=
  ⋃ y ∈ A, F.leaf y

/-- Definitional equation for `SingularFoliation.leafSaturation`. -/
theorem leafSaturation_def (F : SingularFoliation S) (A : Set S) :
    F.leafSaturation A = ⋃ y ∈ A, F.leaf y := rfl

/-- Membership characterization for `SingularFoliation.leafSaturation`. -/
@[simp, grind =]
theorem mem_leafSaturation_iff {F : SingularFoliation S} {A : Set S} {x : S} :
    x ∈ F.leafSaturation A ↔ ∃ y ∈ A, x ∈ F.leaf y := by
  simp [leafSaturation_def]

/-- Membership in `F.leafSaturation A` is equivalent to `(F.leaf x ∩ A).Nonempty`. -/
theorem mem_leafSaturation_iff_inter_nonempty (F : SingularFoliation S) (A : Set S) (x : S) :
    x ∈ F.leafSaturation A ↔ (F.leaf x ∩ A).Nonempty := by
  rw [mem_leafSaturation_iff]
  exact ⟨fun ⟨y, hyA, hxL⟩ ↦ ⟨y, F.mem_leaf_comm.mp hxL, hyA⟩,
    fun ⟨y, hyL, hyA⟩ ↦ ⟨y, hyA, F.mem_leaf_comm.mp hyL⟩⟩

/-- Every leaf `L_y` with `y ∈ A` is contained in `F.leafSaturation A`. -/
theorem leaf_subset_leafSaturation (F : SingularFoliation S) {A : Set S} {y : S} (hy : y ∈ A) :
    F.leaf y ⊆ F.leafSaturation A :=
  Set.subset_biUnion_of_mem hy

/-- Every subset `A ⊆ S` is contained in its leaf saturation `F.leafSaturation A`. -/
theorem subset_leafSaturation (F : SingularFoliation S) (A : Set S) :
    A ⊆ F.leafSaturation A :=
  fun y hy ↦ F.leaf_subset_leafSaturation hy (F.mem_leaf_self y)

/-- The leaf saturation of the empty set is empty. -/
@[simp, grind =]
theorem leafSaturation_empty (F : SingularFoliation S) : F.leafSaturation ∅ = ∅ := by
  simp [leafSaturation_def]

/-- The leaf saturation of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem leafSaturation_univ (F : SingularFoliation S) : F.leafSaturation Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (F.subset_leafSaturation Set.univ)

/-- Idempotence of leaf saturation: `Sat_F(Sat_F(A)) = Sat_F(A)`. -/
@[simp, grind =]
theorem leafSaturation_leafSaturation (F : SingularFoliation S) (A : Set S) :
    F.leafSaturation (F.leafSaturation A) = F.leafSaturation A := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (F.subset_leafSaturation _)
  rcases mem_leafSaturation_iff.mp hx with ⟨z, hz, hxz⟩
  rcases mem_leafSaturation_iff.mp hz with ⟨y, hyA, hzy⟩
  exact mem_leafSaturation_iff.mpr ⟨y, hyA, F.leaf_eq_of_mem hzy ▸ hxz⟩

/-- A singular foliation `F` on `S` is minimal if every leaf `L_x` is dense in `S`. -/
def IsMinimal (F : SingularFoliation S) : Prop :=
  ∀ x : S, Dense (F.leaf x)

/-- Definitional equation for `SingularFoliation.IsMinimal`. -/
theorem isMinimal_def (F : SingularFoliation S) :
    F.IsMinimal = ∀ x : S, Dense (F.leaf x) := rfl

/-- Characterization of `SingularFoliation.IsMinimal` as density of every leaf. -/
@[grind =]
theorem isMinimal_iff {F : SingularFoliation S} :
    F.IsMinimal ↔ ∀ x : S, Dense (F.leaf x) := Iff.rfl

/-- Open-set intersection characterization of `IsMinimal`: `F` is minimal if and only if every
nonempty open subset `U ⊆ S` meets every leaf `L_x`. -/
theorem isMinimal_iff_forall_open_inter_nonempty (F : SingularFoliation S) :
    F.IsMinimal ↔ ∀ U : Set S, IsOpen U → U.Nonempty → ∀ x : S, (F.leaf x ∩ U).Nonempty := by
  simp only [isMinimal_iff, dense_iff_inter_open]
  exact ⟨fun h U hU hne x ↦ Set.inter_comm U (F.leaf x) ▸ h x U hU hne,
    fun h x U hU hne ↦ Set.inter_comm (F.leaf x) U ▸ h U hU hne x⟩

/-- Open-set saturation characterization of `IsMinimal`: `F` is minimal if and only if every
nonempty open subset `U ⊆ S` has full leaf saturation `F.leafSaturation U = Set.univ`. -/
theorem isMinimal_iff_forall_open_leafSaturation_eq_univ (F : SingularFoliation S) :
    F.IsMinimal ↔ ∀ U : Set S, IsOpen U → U.Nonempty → F.leafSaturation U = Set.univ := by
  rw [isMinimal_iff_forall_open_inter_nonempty]
  refine ⟨fun h U hU hne ↦ Set.eq_univ_iff_forall.mpr fun x ↦
      (F.mem_leafSaturation_iff_inter_nonempty U x).mpr (h U hU hne x),
    fun h U hU hne x ↦ (F.mem_leafSaturation_iff_inter_nonempty U x).mp
      (h U hU hne ▸ Set.mem_univ x)⟩

/-- If `F` is minimal, any nonempty closed leaf-saturated subset `A ⊆ S` (`F.leafSaturation A = A`)
equals `Set.univ`. -/
theorem IsMinimal.eq_univ_of_isClosed_of_leafSaturation_eq {F : SingularFoliation S}
    (hF : F.IsMinimal) {A : Set S} (hclosed : IsClosed A) (hne : A.Nonempty)
    (hsat : F.leafSaturation A = A) : A = Set.univ := by
  rcases hne with ⟨x, hxA⟩
  have hsub : F.leaf x ⊆ A := hsat ▸ F.leaf_subset_leafSaturation hxA
  exact Set.eq_univ_of_univ_subset
    (hclosed.closure_eq ▸ (hF x).closure_eq ▸ closure_mono hsub)

/-- Minimality criterion from spanning leaf saturations inside open sets. -/
theorem isMinimal_of_leafSaturation_eq_univ {F : SingularFoliation S}
    (hsat : ∀ U : Set S, IsOpen U → U.Nonempty → ∃ J ⊆ U, F.leafSaturation J = Set.univ) :
    F.IsMinimal := by
  rw [isMinimal_iff_forall_open_inter_nonempty]
  intro U hU hne x
  obtain ⟨J, hJU, hJ⟩ := hsat U hU hne
  obtain ⟨y, hyL, hyJ⟩ :=
    (F.mem_leafSaturation_iff_inter_nonempty J x).mp (hJ ▸ Set.mem_univ x)
  exact ⟨y, hyL, hJU hyJ⟩

/-- Clopen leaf-saturation criterion on connected spaces: if `S` is connected and every nonempty
open set `U ⊆ S` contains a nonempty `J ⊆ U` with clopen leaf saturation, then `F` is minimal. -/
theorem isMinimal_of_isClopen_leafSaturation [ConnectedSpace S] {F : SingularFoliation S}
    (hclopen : ∀ U : Set S, IsOpen U → U.Nonempty →
      ∃ J ⊆ U, J.Nonempty ∧ IsClopen (F.leafSaturation J)) :
    F.IsMinimal :=
  isMinimal_of_leafSaturation_eq_univ fun U hU hne ↦
    let ⟨J, hJU, hJne, hJcl⟩ := hclopen U hU hne
    ⟨J, hJU, hJcl.eq_univ (hJne.mono (F.subset_leafSaturation J))⟩

/-- Clopen leaf-saturation characterization on connected spaces: `F` is minimal if and only if
every nonempty open set `U ⊆ S` contains a nonempty `J ⊆ U` with clopen leaf saturation. -/
theorem isMinimal_iff_forall_open_exists_isClopen_leafSaturation [ConnectedSpace S]
    (F : SingularFoliation S) :
    F.IsMinimal ↔ ∀ U : Set S, IsOpen U → U.Nonempty →
      ∃ J ⊆ U, J.Nonempty ∧ IsClopen (F.leafSaturation J) :=
  ⟨fun h U hU hne ↦ ⟨U, Set.Subset.rfl, hne,
      (F.isMinimal_iff_forall_open_leafSaturation_eq_univ.mp h U hU hne) ▸ isClopen_univ⟩,
    isMinimal_of_isClopen_leafSaturation⟩

/-- Pushing a minimal singular foliation forward along a homeomorphism preserves minimality. -/
theorem IsMinimal.map {F : SingularFoliation S} (hF : F.IsMinimal) (e : S ≃ₜ S') :
    (F.map e).IsMinimal :=
  fun y ↦ e.surjective.denseRange.dense_image e.continuous (hF (e.symm y))

/-- Homeomorphism invariance of `SingularFoliation.IsMinimal`. -/
@[simp, grind =]
theorem isMinimal_map_iff (F : SingularFoliation S) (e : S ≃ₜ S') :
    (F.map e).IsMinimal ↔ F.IsMinimal :=
  ⟨fun h ↦ F.map_symm_map e ▸ h.map e.symm, fun h ↦ h.map e⟩

end SingularFoliation

/-- `planarHorizontalFoliation` on `ℝ × ℝ` is not minimal because `ℝ × {0}` misses the open upper
half-plane `{q | 0 < q.2}`. -/
theorem not_isMinimal_planarHorizontalFoliation : ¬ planarHorizontalFoliation.IsMinimal := by
  rw [planarHorizontalFoliation.isMinimal_iff_forall_open_inter_nonempty]
  intro h
  obtain ⟨q, hqL, hqU⟩ := h {q : ℝ × ℝ | (0 : ℝ) < q.2}
    (isOpen_lt continuous_const continuous_snd) ⟨(0, 1), by simp⟩ (0, 0)
  have hq0 : q.2 = 0 := hqL
  have hqpos : 0 < q.2 := hqU
  linarith

end MinimalFoliations

section KroneckerFoliation

private lemma unitAddCircle_coe_eq_zero_iff (x : ℝ) :
    ((x : UnitAddCircle) = 0) ↔ ∃ k : ℤ, (k : ℝ) = x := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  simp

private noncomputable def unitAddCircleTentCoord : UnitAddCircle → ℝ :=
  @AddCircle.liftIco ℝ ℝ _ (1 : ℝ) _ _ ⟨zero_lt_one⟩ (-1 / 2) _
    (fun t ↦ min (max t (-1 / 2 - t)) (1 / 2 - t))

private lemma continuous_unitAddCircleTentCoord : Continuous unitAddCircleTentCoord :=
  AddCircle.liftIco_continuous (by norm_num) (((continuous_id.max
    (continuous_const.sub continuous_id)).min (continuous_const.sub continuous_id)).continuousOn)

private lemma unitAddCircleTentCoord_coe {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4)) :
    unitAddCircleTentCoord (t : UnitAddCircle) = t := by
  dsimp only [unitAddCircleTentCoord]
  rw [AddCircle.liftIco_coe_apply ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    max_eq_left (by linarith [ht.1]), min_eq_left (by linarith [ht.2])]

private lemma unitAddCircleTentCoord_zero : unitAddCircleTentCoord 0 = 0 := by
  simpa using unitAddCircleTentCoord_coe (t := 0) ⟨by norm_num, by norm_num⟩

private def unitAddCircleTentChart (c : UnitAddCircle) : Set UnitAddCircle :=
  {x | x - c ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (-1 / 4 : ℝ) (1 / 4)}

private lemma isOpen_unitAddCircleTentChart (c : UnitAddCircle) :
    IsOpen (unitAddCircleTentChart c) :=
  (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage (continuous_id.sub continuous_const)

private lemma self_mem_unitAddCircleTentChart (c : UnitAddCircle) :
    c ∈ unitAddCircleTentChart c :=
  ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩

private lemma unitAddCircleTentCoord_sub_mem_Ioo {c x : UnitAddCircle}
    (hx : x ∈ unitAddCircleTentChart c) :
    unitAddCircleTentCoord (x - c) ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) := by
  rcases hx with ⟨s, hs, hxs⟩
  rwa [← hxs, unitAddCircleTentCoord_coe hs]

private lemma eq_add_coe_unitAddCircleTentCoord_sub {c x : UnitAddCircle}
    (hx : x ∈ unitAddCircleTentChart c) :
    x = c + (unitAddCircleTentCoord (x - c) : UnitAddCircle) := by
  rcases hx with ⟨s, hs, hxs⟩
  rw [← hxs, unitAddCircleTentCoord_coe hs, hxs, add_sub_cancel]

private lemma exists_int_sub_unitAddCircleTentCoord {c x : UnitAddCircle} {s : ℝ}
    (hx : x ∈ unitAddCircleTentChart c) (heq : c + (s : UnitAddCircle) = x) :
    ∃ k : ℤ, (k : ℝ) = s - unitAddCircleTentCoord (x - c) := by
  refine (unitAddCircle_coe_eq_zero_iff _).mp ?_
  rw [QuotientAddGroup.mk_sub, sub_eq_zero]
  exact add_left_cancel (heq.trans (eq_add_coe_unitAddCircleTentCoord_sub hx))

private lemma continuous_kroneckerFlow (α : ℝ) (p : UnitAddCircle × UnitAddCircle) :
    Continuous (fun t : ℝ ↦ (p.1 + (t : UnitAddCircle), p.2 + ((α * t : ℝ) : UnitAddCircle))) :=
  (continuous_const.add (AddCircle.continuous_mk' 1)).prodMk
    (continuous_const.add ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)))

/-- Linear Kronecker foliation `K_α` of slope `α ∈ ℝ` on the two-torus
`UnitAddCircle × UnitAddCircle` with empty singular set, constant prong multiplicity `2`, and
leaves `L_{(p₁, p₂)}(K_α) = {(p₁ + [t], p₂ + [α t]) | t ∈ ℝ}`. -/
def kroneckerFoliation (α : ℝ) : SingularFoliation (UnitAddCircle × UnitAddCircle) where
  leaf p := {q | ∃ t : ℝ, q = (p.1 + (t : UnitAddCircle), p.2 + ((α * t : ℝ) : UnitAddCircle))}
  singularities := ∅
  prongs _ := 2
  mem_leaf_self p := ⟨0, by simp⟩
  leaf_eq_of_mem {p q} hq := by
    rcases hq with ⟨t₀, rfl⟩
    ext r
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t₀ + t, by
        rw [ht, mul_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, add_assoc, add_assoc]⟩,
      fun ⟨t, ht⟩ ↦ ⟨t - t₀, by
        rw [ht, mul_sub, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub]
        simp⟩⟩
  isPathConnected_leaf p := by
    have hrng : Set.range (fun t : ℝ ↦
        (p.1 + (t : UnitAddCircle), p.2 + ((α * t : ℝ) : UnitAddCircle))) =
        {q | ∃ t : ℝ, q = (p.1 + (t : UnitAddCircle), p.2 + ((α * t : ℝ) : UnitAddCircle))} :=
      Set.ext fun _ ↦ ⟨fun ⟨t, h⟩ ↦ ⟨t, h.symm⟩, fun ⟨t, h⟩ ↦ ⟨t, h.symm⟩⟩
    exact hrng ▸ isPathConnected_range (continuous_kroneckerFlow α p)
  finite_singularities := Set.finite_empty
  prongs_of_notMem _ := rfl
  prongs_of_mem hs := False.elim hs

/-- The leaf of `kroneckerFoliation α` through `p`. -/
@[simp, grind =]
theorem kroneckerFoliation_leaf (α : ℝ) (p : UnitAddCircle × UnitAddCircle) :
    (kroneckerFoliation α).leaf p =
      {q | ∃ t : ℝ, q = (p.1 + (t : UnitAddCircle), p.2 + ((α * t : ℝ) : UnitAddCircle))} := rfl

/-- Membership characterization for leaves of `kroneckerFoliation α`. -/
@[simp, grind =]
theorem mem_kroneckerFoliation_leaf_iff {α : ℝ} {p q : UnitAddCircle × UnitAddCircle} :
    q ∈ (kroneckerFoliation α).leaf p ↔
      ∃ t : ℝ, q = (p.1 + (t : UnitAddCircle), p.2 + ((α * t : ℝ) : UnitAddCircle)) := Iff.rfl

/-- `kroneckerFoliation α` has empty singular set. -/
@[simp, grind =]
theorem kroneckerFoliation_singularities (α : ℝ) :
    (kroneckerFoliation α).singularities = ∅ := rfl

/-- Every point of `UnitAddCircle × UnitAddCircle` has prong multiplicity `2` in
`kroneckerFoliation α`. -/
@[simp, grind =]
theorem kroneckerFoliation_prongs (α : ℝ) (p : UnitAddCircle × UnitAddCircle) :
    (kroneckerFoliation α).prongs p = 2 := rfl

/-- The Euler–Poincaré singular index sum of `kroneckerFoliation α` is `0`. -/
@[simp, grind =]
theorem eulerPoincareSum_kroneckerFoliation (α : ℝ) :
    (kroneckerFoliation α).eulerPoincareSum = 0 :=
  (kroneckerFoliation α).eulerPoincareSum_of_singularities_eq_empty rfl

private lemma mul_tentCoord_sub_eq_of_mem_plaqueComponent (α : ℝ)
    (p : UnitAddCircle × UnitAddCircle) {q : UnitAddCircle × UnitAddCircle}
    (hq : q ∈ (kroneckerFoliation α).plaqueComponent
      (unitAddCircleTentChart p.1 ×ˢ unitAddCircleTentChart p.2) p) :
    α * unitAddCircleTentCoord (q.1 - p.1) = unitAddCircleTentCoord (q.2 - p.2) := by
  rw [SingularFoliation.plaqueComponent_def] at hq
  let Φ : UnitAddCircle × UnitAddCircle → ℝ := fun r ↦
    unitAddCircleTentCoord (r.2 - p.2) - α * unitAddCircleTentCoord (r.1 - p.1)
  let P := connectedComponentIn ((kroneckerFoliation α).leaf p ∩
    (unitAddCircleTentChart p.1 ×ˢ unitAddCircleTentChart p.2)) p
  have hpP : p ∈ P := mem_connectedComponentIn
    ⟨(kroneckerFoliation α).mem_leaf_self p,
      self_mem_unitAddCircleTentChart p.1, self_mem_unitAddCircleTentChart p.2⟩
  have hsub : Φ '' P ⊆ Set.range (fun km : ℤ × ℤ ↦ α * (km.1 : ℝ) - (km.2 : ℝ)) := by
    rintro _ ⟨r, hrP, rfl⟩
    rcases connectedComponentIn_subset _ p hrP with ⟨⟨t, hrt⟩, hr₁, hr₂⟩
    obtain ⟨k, hk⟩ := exists_int_sub_unitAddCircleTentCoord hr₁ (congr_arg Prod.fst hrt).symm
    obtain ⟨m, hm⟩ := exists_int_sub_unitAddCircleTentCoord hr₂ (congr_arg Prod.snd hrt).symm
    exact ⟨(k, m), by have := congr_arg (α * ·) hk; dsimp [Φ] at *; linarith⟩
  have hcont : Continuous Φ :=
    (continuous_unitAddCircleTentCoord.comp (continuous_snd.sub continuous_const)).sub
      (continuous_const.mul
        (continuous_unitAddCircleTentCoord.comp (continuous_fst.sub continuous_const)))
  have h0 : Φ q = Φ p := (Set.countable_range _).isTotallyDisconnected _ hsub
    (isPreconnected_connectedComponentIn.image Φ hcont.continuousOn) ⟨q, hq, rfl⟩ ⟨p, hpP, rfl⟩
  dsimp [Φ] at h0
  simp only [sub_self, unitAddCircleTentCoord_zero, mul_zero] at h0
  linarith

/-- For every slope `α ∈ ℝ` and every point `p ∈ UnitAddCircle × UnitAddCircle`, there exists an
open neighborhood `U` of `p` in which `kroneckerFoliation α` has `2` local plaque separatrices. -/
theorem exists_open_ncard_plaqueSeparatrices_kroneckerFoliation (α : ℝ)
    (p : UnitAddCircle × UnitAddCircle) :
    ∃ U : Set (UnitAddCircle × UnitAddCircle),
      IsOpen U ∧ p ∈ U ∧ ((kroneckerFoliation α).plaqueSeparatrices U p).ncard = 2 := by
  let U := unitAddCircleTentChart p.1 ×ˢ unitAddCircleTentChart p.2
  refine ⟨U, (isOpen_unitAddCircleTentChart p.1).prod (isOpen_unitAddCircleTentChart p.2),
    ⟨self_mem_unitAddCircleTentChart p.1, self_mem_unitAddCircleTentChart p.2⟩, ?_⟩
  rw [(kroneckerFoliation α).plaqueSeparatrices_def]
  let π₁ : UnitAddCircle × UnitAddCircle → ℝ := fun q ↦ unitAddCircleTentCoord (q.1 - p.1)
  have hπ₁ : Continuous π₁ :=
    continuous_unitAddCircleTentCoord.comp (continuous_fst.sub continuous_const)
  set P := (kroneckerFoliation α).plaqueComponent U p with hP_def
  have hpP : p ∈ P := by
    rw [hP_def, SingularFoliation.plaqueComponent_def]
    exact mem_connectedComponentIn ⟨(kroneckerFoliation α).mem_leaf_self p,
      self_mem_unitAddCircleTentChart p.1, self_mem_unitAddCircleTentChart p.2⟩
  have hP_sub (q : UnitAddCircle × UnitAddCircle) (hqP : q ∈ P) :
      q ∈ (kroneckerFoliation α).leaf p ∧ q ∈ U := by
    rw [hP_def, SingularFoliation.plaqueComponent_def] at hqP
    exact connectedComponentIn_subset _ p hqP
  let I : Set ℝ := {s | s ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) ∧ α * s ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4)}
  let ι : ℝ → UnitAddCircle × UnitAddCircle :=
    fun s ↦ (p.1 + (s : UnitAddCircle), p.2 + ((α * s : ℝ) : UnitAddCircle))
  have hIc : Convex ℝ I := fun x hx y hy a b ha hb hab ↦ ⟨convex_Ioo _ _ hx.1 hy.1 ha hb hab,
    by simpa [mul_add, mul_left_comm] using convex_Ioo _ _ hx.2 hy.2 ha hb hab⟩
  have h0I : (0 : ℝ) ∈ I := ⟨⟨by norm_num, by norm_num⟩, by simp; norm_num⟩
  have hιP (s : ℝ) (hs : s ∈ I) : ι s ∈ P := by
    rw [hP_def, SingularFoliation.plaqueComponent_def]
    exact (hIc.isPreconnected.image ι
      (continuous_kroneckerFlow α p).continuousOn).subset_connectedComponentIn
      ⟨0, h0I, by simp [ι]⟩
      (by rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
          exact ⟨⟨u, rfl⟩, ⟨u, hu1, by simp [ι]⟩, ⟨α * u, hu2, by simp [ι]⟩⟩) ⟨s, hs, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_Ioo.inter (isOpen_Ioo.preimage (continuous_const.mul continuous_id)) : IsOpen I) 0 h0I
  have hb : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]; linarith
  have hπ0 : π₁ p = 0 := by simp [π₁, unitAddCircleTentCoord_zero]
  exact ncard_punctured_eq_two_of_retraction (P := P) (I := I) hπ₁
    (continuous_kroneckerFlow α p).continuousOn hιP
    (fun q hqP ↦ ⟨unitAddCircleTentCoord_sub_mem_Ioo (hP_sub q hqP).2.1,
      (mul_tentCoord_sub_eq_of_mem_plaqueComponent α p hqP).symm ▸
        unitAddCircleTentCoord_sub_mem_Ioo (hP_sub q hqP).2.2⟩)
    (fun s hs ↦ by dsimp [π₁, ι]; rw [add_sub_cancel_left, unitAddCircleTentCoord_coe hs.1])
    (fun q hqP ↦ Prod.ext (eq_add_coe_unitAddCircleTentCoord_sub (hP_sub q hqP).2.1).symm
      (by dsimp [ι]; rw [mul_tentCoord_sub_eq_of_mem_plaqueComponent α p hqP,
        ← eq_add_coe_unitAddCircleTentCoord_sub (hP_sub q hqP).2.2]))
    (hIc.inter (convex_Iio _)).isPreconnected (hIc.inter (convex_Ioi _)).isPreconnected
    ⟨-(δ / 2), hball (by simpa [Metric.mem_ball] using hb),
      Set.mem_Iio.mpr (by rw [hπ0]; linarith)⟩
    ⟨δ / 2, hball hb, Set.mem_Ioi.mpr (by rw [hπ0]; linarith)⟩ hpP

/-- For every irrational slope `α ∈ ℝ \ ℚ`, `kroneckerFoliation α` is minimal on
`UnitAddCircle × UnitAddCircle`. -/
theorem isMinimal_kroneckerFoliation {α : ℝ} (hα : Irrational α) :
    (kroneckerFoliation α).IsMinimal := by
  have hd : DenseRange (fun n : ℤ ↦ n • (α : UnitAddCircle)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hα)
  intro p
  rw [dense_iff_inter_open]
  rintro W hW ⟨q, hqW⟩
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (q.1 - p.1)
  have ht1 : p.1 + (t : UnitAddCircle) = q.1 := by
    change p.1 + QuotientAddGroup.mk t = q.1
    rw [ht, add_sub_cancel]
  let g : UnitAddCircle → UnitAddCircle × UnitAddCircle :=
    fun y ↦ (q.1, p.2 + ((α * t : ℝ) : UnitAddCircle) + y)
  obtain ⟨_, hyW, ⟨n, rfl⟩⟩ := hd.inter_open_nonempty (g ⁻¹' W)
    (hW.preimage (continuous_const.prodMk (continuous_const.add continuous_id)))
    ⟨q.2 - (p.2 + ((α * t : ℝ) : UnitAddCircle)), by dsimp [g]; simp [hqW]⟩
  refine ⟨g (n • (α : UnitAddCircle)), hyW, ⟨t + n, ?_⟩⟩
  have hn0 : ((n : ℝ) : UnitAddCircle) = 0 := (unitAddCircle_coe_eq_zero_iff n).mpr ⟨n, rfl⟩
  have hnα : ((α * n : ℝ) : UnitAddCircle) = n • (α : UnitAddCircle) := by
    change QuotientAddGroup.mk (α * n) = n • QuotientAddGroup.mk α
    rw [mul_comm, ← zsmul_eq_mul, QuotientAddGroup.mk_zsmul]
  dsimp [g]
  rw [mul_add, QuotientAddGroup.mk_add, hn0, add_zero, ht1, hnα, add_assoc]

/-- When `α` is irrational, `(p.1, p.2 + [1/2])` does not lie in the Kronecker leaf of `p`. -/
theorem notMem_leaf_kroneckerFoliation_add_half {α : ℝ} (hα : Irrational α)
    (p : UnitAddCircle × UnitAddCircle) :
    (p.1, p.2 + ((1 / 2 : ℝ) : UnitAddCircle)) ∉ (kroneckerFoliation α).leaf p := by
  rintro ⟨t, heq⟩
  obtain ⟨k, hk⟩ := (unitAddCircle_coe_eq_zero_iff t).mp
    (add_left_cancel ((congr_arg Prod.fst heq).symm.trans (add_zero p.1).symm))
  obtain ⟨m, hm⟩ := (unitAddCircle_coe_eq_zero_iff (α * t - 1 / 2)).mp (by
    rw [QuotientAddGroup.mk_sub, sub_eq_zero]
    exact add_left_cancel (congr_arg Prod.snd heq).symm)
  rw [← hk] at hm
  rcases eq_or_ne k 0 with rfl | hk0
  · exact absurd (Int.cast_eq_zero.mp (by push_cast; linarith : ((2 * m + 1 : ℤ) : ℝ) = 0))
      (by omega)
  · refine hα.ne_rat ((2 * m + 1 : ℚ) / (2 * k : ℚ)) ?_
    push_cast
    field_simp
    linarith

/-- When `α` is irrational, every leaf of `kroneckerFoliation α` is a proper subset of
`UnitAddCircle × UnitAddCircle`. -/
theorem leaf_kroneckerFoliation_ne_univ {α : ℝ} (hα : Irrational α)
    (p : UnitAddCircle × UnitAddCircle) :
    (kroneckerFoliation α).leaf p ≠ Set.univ :=
  fun heq ↦ notMem_leaf_kroneckerFoliation_add_half hα p (heq ▸ Set.mem_univ _)

/-- When `α` is irrational, every leaf of `kroneckerFoliation α` is distinct from the leaf through
`(p.1, p.2 + [1/2])`. -/
theorem exists_leaf_ne_kroneckerFoliation {α : ℝ} (hα : Irrational α)
    (p : UnitAddCircle × UnitAddCircle) :
    ∃ q : UnitAddCircle × UnitAddCircle,
      (kroneckerFoliation α).leaf p ≠ (kroneckerFoliation α).leaf q :=
  ⟨(p.1, p.2 + ((1 / 2 : ℝ) : UnitAddCircle)), fun heq ↦
    notMem_leaf_kroneckerFoliation_add_half hα p
      (heq ▸ (kroneckerFoliation α).mem_leaf_self _)⟩

/-- Horizontal Kronecker foliation `kroneckerFoliation 0` on `UnitAddCircle × UnitAddCircle` is not
minimal because its leaves are closed horizontal circles missing `(0, [1/2])`. -/
theorem not_isMinimal_kroneckerFoliation_zero : ¬ (kroneckerFoliation 0).IsMinimal := by
  intro hmin
  have hleaf : (kroneckerFoliation 0).leaf (0, 0) = {q | q.2 = 0} := by
    ext ⟨a, b⟩
    simp only [mem_kroneckerFoliation_leaf_iff, zero_add, zero_mul, QuotientAddGroup.mk_zero,
      Prod.mk.injEq, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hb⟩ ↦ hb, fun hb ↦
      let ⟨t, ht⟩ := QuotientAddGroup.mk_surjective a; ⟨t, ht.symm, hb⟩⟩
  have hclosed : IsClosed ((kroneckerFoliation 0).leaf (0, 0)) := by
    rw [hleaf]
    exact isClosed_singleton.preimage continuous_snd
  have huniv : (kroneckerFoliation 0).leaf (0, 0) = Set.univ := by
    rw [← hclosed.closure_eq]
    exact (hmin (0, 0)).closure_eq
  have hmem : ((0 : UnitAddCircle), ((1 / 2 : ℝ) : UnitAddCircle)) ∈
      (kroneckerFoliation 0).leaf (0, 0) := huniv ▸ Set.mem_univ _
  rw [hleaf] at hmem
  obtain ⟨k, hk⟩ := (unitAddCircle_coe_eq_zero_iff (1 / 2)).mp hmem
  exact absurd (Int.cast_eq_zero.mp (by push_cast; linarith : ((2 * k - 1 : ℤ) : ℝ) = 0))
    (by omega)

/-- Concrete minimal Kronecker foliation witness at irrational slope `√2`. -/
theorem isMinimal_kroneckerFoliation_sqrt_two :
    (kroneckerFoliation (Real.sqrt 2)).IsMinimal :=
  isMinimal_kroneckerFoliation irrational_sqrt_two

end KroneckerFoliation

end Dynamics
