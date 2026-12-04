module

public import PaperLib.Analysis.Variational.DirectMethod
public import PaperLib.Topology.FixedPoint.FanGlicksberg

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Reflexive Product Spaces, Weak Angelicity, and the Kakutani–Ky Fan Fixed-Point Theorem

This module develops reflexivity for binary products of normed spaces, product homeomorphisms and
convergence characterizations in the weak topology, weak angelicity (converting weak sequential
closure inside a weakly compact ambient set into weak topological closure and compactness),
sequentially weakly closed correspondence graphs, and the Kakutani–Ky Fan fixed-point theorem in
reflexive real normed spaces (and their binary products) deduced from Fan–Glicksberg.

## Main declarations

* `FixedPoint.surjective_inclusionInDoubleDual_prod`,
  `FixedPoint.surjective_inclusionInDoubleDual_prod_iff`: reflexivity of binary products of normed
  spaces.
* `FixedPoint.weakSpaceProdEquiv`, `FixedPoint.weakSpaceProdEquiv_def`,
  `FixedPoint.weakSpaceProdEquiv_apply`, `FixedPoint.weakSpaceProdEquiv_symm_apply`,
  `FixedPoint.tendsto_toWeakSpace_prod_iff`, `FixedPoint.isCompact_toWeakSpace_prod`: canonical
  homeomorphism between `WeakSpace 𝕜 (E × F)` and `WeakSpace 𝕜 E × WeakSpace 𝕜 F`, componentwise
  weak convergence, and weak compactness of product sets.
* `FixedPoint.isClosed_toWeakSpace_of_isWeakSeqClosed_subset`,
  `FixedPoint.isCompact_toWeakSpace_of_isWeakSeqClosed_subset`,
  `FixedPoint.isClosed_toWeakSpace_of_isWeakSeqClosed_of_isBounded`,
  `FixedPoint.isCompact_toWeakSpace_of_isWeakSeqClosed_of_isBounded`: weak angelicity inside weakly
  compact sets and weak compactness of bounded sequentially weakly closed sets in reflexive spaces.
* `FixedPoint.IsWeakSeqClosedGraphOn`, `FixedPoint.isWeakSeqClosedGraphOn_def`,
  `FixedPoint.isWeakSeqClosedGraphOn_iff`,
  `FixedPoint.isWeakSeqClosedGraphOn_iff_of_isWeakSeqClosed`,
  `FixedPoint.isWeakSeqClosed_correspondenceGraphOn`,
  `FixedPoint.hasClosedGraphOn_toWeakSpace_iff_isWeakSeqClosedGraphOn`,
  `FixedPoint.hasClosedGraphOn_toWeakSpace_of_isWeakSeqClosedGraphOn`: sequentially weakly closed
  correspondence graphs and conversion to topological `HasClosedGraphOn` on `WeakSpace ℝ Y`.
* `FixedPoint.exists_isKakutaniFixedPtOn_of_isCompact_toWeakSpace`,
  `FixedPoint.exists_isKakutaniFixedPtOn_of_reflexive`,
  `FixedPoint.exists_isKakutaniFixedPtOn_of_reflexive_prod`: the Kakutani–Ky Fan fixed-point theorem
  in reflexive real normed spaces and binary products thereof.
* `FixedPoint.exists_isKakutaniFixedPtOn_prod_lp_two_witness`,
  `FixedPoint.kakutani_shift_counterexample_lp_two`,
  `FixedPoint.sqrt_nat_lp_single_two_isWeakSeqClosed_not_isClosed`,
  `FixedPoint.not_exists_isKakutaniFixedPtOn_Icc_nonconvex_values`: infinite-dimensional non-vacuity
  and sharpness witnesses on `ℓ²(ℕ)`, `ℓ²(ℕ) × ℓ²(ℕ)`, and `[-1, 1]`.
-/

@[expose] public section

open Bornology Filter Function Metric Set TauCeti Topology

namespace FixedPoint

/-! ### Reflexivity of binary products -/

section ProductReflexivity

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If `E` and `F` are reflexive seminormed spaces over `𝕜` (with surjective canonical evaluation
maps into their continuous biduals), then their binary product `E × F` is also reflexive. -/
theorem surjective_inclusionInDoubleDual_prod
    (hE : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (hF : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 F)) :
    Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (E × F)) := by
  intro Φ
  obtain ⟨x, hx⟩ := hE (Φ.comp ((ContinuousLinearMap.fst 𝕜 E F).precomp 𝕜))
  obtain ⟨y, hy⟩ := hF (Φ.comp ((ContinuousLinearMap.snd 𝕜 E F).precomp 𝕜))
  refine ⟨(x, y), ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hf : f = (f.comp (ContinuousLinearMap.inl 𝕜 E F)).comp (ContinuousLinearMap.fst 𝕜 E F) +
      (f.comp (ContinuousLinearMap.inr 𝕜 E F)).comp (ContinuousLinearMap.snd 𝕜 E F) :=
    ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [← map_add]
  have h1 := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inl 𝕜 E F))) hx
  have h2 := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inr 𝕜 E F))) hy
  simp only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply] at h1 h2
  rw [NormedSpace.dual_def]
  conv_rhs => rw [hf]
  rw [map_add, ← h1, ← h2, ← map_add]
  simp

private lemma surjective_inclusionInDoubleDual_fst_of_prod
    (hEF : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (E × F))) :
    Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E) := by
  intro Φ
  obtain ⟨⟨x, y⟩, hxy⟩ := hEF (Φ.comp ((ContinuousLinearMap.inl 𝕜 E F).precomp 𝕜))
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have h := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.fst 𝕜 E F))) hxy
  simp only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply] at h
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.fst_comp_inl,
    ContinuousLinearMap.comp_id] at h
  simpa [NormedSpace.dual_def] using h

private lemma surjective_inclusionInDoubleDual_snd_of_prod
    (hEF : Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (E × F))) :
    Surjective (NormedSpace.inclusionInDoubleDual 𝕜 F) := by
  intro Φ
  obtain ⟨⟨x, y⟩, hxy⟩ := hEF (Φ.comp ((ContinuousLinearMap.inr 𝕜 E F).precomp 𝕜))
  refine ⟨y, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have h := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.snd 𝕜 E F))) hxy
  simp only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply] at h
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.snd_comp_inr,
    ContinuousLinearMap.comp_id] at h
  simpa [NormedSpace.dual_def] using h

/-- A binary product `E × F` of seminormed spaces is reflexive if and only if both factors `E` and
`F` are reflexive. -/
theorem surjective_inclusionInDoubleDual_prod_iff :
    Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (E × F)) ↔
      Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E) ∧
        Surjective (NormedSpace.inclusionInDoubleDual 𝕜 F) :=
  ⟨fun h ↦ ⟨surjective_inclusionInDoubleDual_fst_of_prod h,
      surjective_inclusionInDoubleDual_snd_of_prod h⟩,
    fun ⟨hE, hF⟩ ↦ surjective_inclusionInDoubleDual_prod hE hF⟩

end ProductReflexivity

/-! ### Weak product homeomorphism and convergence -/

section WeakProduct

variable {𝕜 E F : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
  [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]

/-- The canonical homeomorphism `WeakSpace 𝕜 (E × F) ≃ₜ WeakSpace 𝕜 E × WeakSpace 𝕜 F` identifying
the weak topology on a binary product with the product of the weak topologies on the factors. -/
noncomputable def weakSpaceProdEquiv :
    WeakSpace 𝕜 (E × F) ≃ₜ WeakSpace 𝕜 E × WeakSpace 𝕜 F where
  toFun w :=
    (toWeakSpace 𝕜 E ((toWeakSpace 𝕜 (E × F)).symm w).1,
      toWeakSpace 𝕜 F ((toWeakSpace 𝕜 (E × F)).symm w).2)
  invFun p :=
    toWeakSpace 𝕜 (E × F) ((toWeakSpace 𝕜 E).symm p.1, (toWeakSpace 𝕜 F).symm p.2)
  left_inv w := by simp
  right_inv p := by simp
  continuous_toFun :=
    (WeakSpace.map (ContinuousLinearMap.fst 𝕜 E F)).continuous.prodMk
      (WeakSpace.map (ContinuousLinearMap.snd 𝕜 E F)).continuous
  continuous_invFun := by
    have hfun :
        (fun p : WeakSpace 𝕜 E × WeakSpace 𝕜 F ↦
          toWeakSpace 𝕜 (E × F) ((toWeakSpace 𝕜 E).symm p.1, (toWeakSpace 𝕜 F).symm p.2)) =
        fun p ↦ WeakSpace.map (ContinuousLinearMap.inl 𝕜 E F) p.1 +
          WeakSpace.map (ContinuousLinearMap.inr 𝕜 E F) p.2 := by
      funext p
      apply (toWeakSpace 𝕜 (E × F)).symm.injective
      rw [map_add]
      change ((toWeakSpace 𝕜 E).symm p.1, (toWeakSpace 𝕜 F).symm p.2) =
        ((toWeakSpace 𝕜 E).symm p.1, (0 : F)) + ((0 : E), (toWeakSpace 𝕜 F).symm p.2)
      simp
    rw [hfun]
    exact ((WeakSpace.map (ContinuousLinearMap.inl 𝕜 E F)).continuous.comp continuous_fst).add
      ((WeakSpace.map (ContinuousLinearMap.inr 𝕜 E F)).continuous.comp continuous_snd)

/-- Definitional characterization of `weakSpaceProdEquiv`. -/
lemma weakSpaceProdEquiv_def :
    ⇑(weakSpaceProdEquiv (𝕜 := 𝕜) (E := E) (F := F)) = fun w ↦
      (toWeakSpace 𝕜 E ((toWeakSpace 𝕜 (E × F)).symm w).1,
        toWeakSpace 𝕜 F ((toWeakSpace 𝕜 (E × F)).symm w).2) :=
  rfl

/-- Evaluation formula for `weakSpaceProdEquiv`. -/
@[simp, grind =]
lemma weakSpaceProdEquiv_apply (w : WeakSpace 𝕜 (E × F)) :
    weakSpaceProdEquiv w =
      (toWeakSpace 𝕜 E ((toWeakSpace 𝕜 (E × F)).symm w).1,
        toWeakSpace 𝕜 F ((toWeakSpace 𝕜 (E × F)).symm w).2) :=
  rfl

/-- Evaluation formula for `weakSpaceProdEquiv.symm`. -/
@[simp, grind =]
lemma weakSpaceProdEquiv_symm_apply (p : WeakSpace 𝕜 E × WeakSpace 𝕜 F) :
    weakSpaceProdEquiv.symm p =
      toWeakSpace 𝕜 (E × F) ((toWeakSpace 𝕜 E).symm p.1, (toWeakSpace 𝕜 F).symm p.2) :=
  rfl

/-- A family `u : α → E × F` converges weakly to `x : E × F` along a filter `l` if and only if
both coordinate projections `(u ·).1` and `(u ·).2` converge weakly to `x.1` and `x.2`. -/
theorem tendsto_toWeakSpace_prod_iff {α : Type*} {l : Filter α} {u : α → E × F} {x : E × F} :
    Tendsto (fun n ↦ toWeakSpace 𝕜 (E × F) (u n)) l (𝓝 (toWeakSpace 𝕜 (E × F) x)) ↔
      Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n).1) l (𝓝 (toWeakSpace 𝕜 E x.1)) ∧
        Tendsto (fun n ↦ toWeakSpace 𝕜 F (u n).2) l (𝓝 (toWeakSpace 𝕜 F x.2)) := by
  rw [(weakSpaceProdEquiv (𝕜 := 𝕜) (E := E) (F := F)).isInducing.tendsto_nhds_iff]
  simp [Function.comp_def, nhds_prod_eq, tendsto_prod_iff']

/-- Image of a product set under `toWeakSpace 𝕜 (E × F)` and `weakSpaceProdEquiv`. -/
lemma image_weakSpaceProdEquiv_image_prod (S : Set E) (T : Set F) :
    weakSpaceProdEquiv '' (toWeakSpace 𝕜 (E × F) '' (S ×ˢ T)) =
      (toWeakSpace 𝕜 E '' S) ×ˢ (toWeakSpace 𝕜 F '' T) := by
  ext ⟨u, v⟩
  simp only [mem_image, mem_prod, Prod.exists]
  constructor
  · rintro ⟨_, ⟨x, y, ⟨hxS, hyT⟩, rfl⟩, h⟩
    rw [weakSpaceProdEquiv_apply, LinearEquiv.symm_apply_apply] at h
    injection h with h1 h2
    exact ⟨⟨x, hxS, h1⟩, ⟨y, hyT, h2⟩⟩
  · rintro ⟨⟨x, hxS, rfl⟩, ⟨y, hyT, rfl⟩⟩
    exact ⟨toWeakSpace 𝕜 (E × F) (x, y), ⟨x, y, ⟨hxS, hyT⟩, rfl⟩, by simp⟩

/-- Preimage/inverse image of a weak product set under `weakSpaceProdEquiv.symm`. -/
lemma image_weakSpaceProdEquiv_symm_prod (S : Set E) (T : Set F) :
    weakSpaceProdEquiv.symm '' ((toWeakSpace 𝕜 E '' S) ×ˢ (toWeakSpace 𝕜 F '' T)) =
      toWeakSpace 𝕜 (E × F) '' (S ×ˢ T) := by
  rw [← image_weakSpaceProdEquiv_image_prod, image_image]
  simp

/-- The Cartesian product of two weakly compact sets is weakly compact. -/
theorem isCompact_toWeakSpace_prod {S : Set E} {T : Set F}
    (hS : IsCompact (toWeakSpace 𝕜 E '' S)) (hT : IsCompact (toWeakSpace 𝕜 F '' T)) :
    IsCompact (toWeakSpace 𝕜 (E × F) '' (S ×ˢ T)) := by
  rw [← image_weakSpaceProdEquiv_symm_prod]
  exact (hS.prod hT).image weakSpaceProdEquiv.symm.continuous

end WeakProduct

/-! ### Weak angelicity on weakly compact subsets -/

section WeakAngelicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Weak angelicity (weak topological closure).** If `S ⊆ E` is weakly compact
(`IsCompact (toWeakSpace ℝ E '' S)`) and `A ⊆ S` is sequentially weakly closed, then
`toWeakSpace ℝ E '' A` is closed in `WeakSpace ℝ E`. -/
theorem isClosed_toWeakSpace_of_isWeakSeqClosed_subset {S A : Set E}
    (hS : IsCompact (toWeakSpace ℝ E '' S)) (hAS : A ⊆ S) (hA : IsWeakSeqClosed A) :
    IsClosed (toWeakSpace ℝ E '' A) := by
  apply isClosed_of_closure_subset
  intro z hz
  have hφ := mem_closure_image
    (NormedSpace.inclusionInDoubleDualWeak ℝ E).continuous.continuousAt hz
  obtain ⟨u, huA, huniq⟩ := exists_seq_inclusionInDoubleDualWeak_eq_of_mem_closure hφ
  obtain ⟨_, ⟨x, -, rfl⟩, σ, hσ, hlim⟩ :=
    isSeqCompact_toWeakSpace_of_isCompact hS fun n ↦ mem_image_of_mem _ (hAS (huA n))
  have hxA : x ∈ A := (isWeakSeqClosed_iff.mp hA) (fun k ↦ huA (σ k)) hlim
  have hxz : toWeakSpace ℝ E x = z :=
    (NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ E).injective (huniq x σ hσ hlim)
  exact hxz ▸ mem_image_of_mem (toWeakSpace ℝ E) hxA

/-- **Weak angelicity (weak compactness).** Every sequentially weakly closed subset `A` of a
weakly compact set `S ⊆ E` has weakly compact image `toWeakSpace ℝ E '' A`. -/
theorem isCompact_toWeakSpace_of_isWeakSeqClosed_subset {S A : Set E}
    (hS : IsCompact (toWeakSpace ℝ E '' S)) (hAS : A ⊆ S) (hA : IsWeakSeqClosed A) :
    IsCompact (toWeakSpace ℝ E '' A) :=
  hS.of_isClosed_subset (isClosed_toWeakSpace_of_isWeakSeqClosed_subset hS hAS hA)
    (image_mono hAS)

/-- In a reflexive real normed space, every norm-bounded sequentially weakly closed set is weakly
closed. -/
theorem isClosed_toWeakSpace_of_isWeakSeqClosed_of_isBounded
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) {A : Set E}
    (hA_bdd : IsBounded A) (hA : IsWeakSeqClosed A) :
    IsClosed (toWeakSpace ℝ E '' A) := by
  let S : Set E := (toWeakSpace ℝ E).symm '' closure (toWeakSpace ℝ E '' A)
  have hS_img : toWeakSpace ℝ E '' S = closure (toWeakSpace ℝ E '' A) :=
    (toWeakSpace ℝ E).image_symm_image _
  have hS_cpt : IsCompact (toWeakSpace ℝ E '' S) :=
    hS_img ▸ isCompact_closure_toWeakSpace_of_isBounded hE hA_bdd
  have hAS : A ⊆ S := by
    intro a ha
    have hmem : toWeakSpace ℝ E a ∈ toWeakSpace ℝ E '' S :=
      hS_img.symm ▸ subset_closure (mem_image_of_mem _ ha)
    exact (toWeakSpace ℝ E).injective.mem_set_image.mp hmem
  exact isClosed_toWeakSpace_of_isWeakSeqClosed_subset hS_cpt hAS hA

/-- In a reflexive real normed space, every norm-bounded sequentially weakly closed set is weakly
compact. -/
theorem isCompact_toWeakSpace_of_isWeakSeqClosed_of_isBounded
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) {A : Set E}
    (hA_bdd : IsBounded A) (hA : IsWeakSeqClosed A) :
    IsCompact (toWeakSpace ℝ E '' A) := by
  have hclosed := isClosed_toWeakSpace_of_isWeakSeqClosed_of_isBounded hE hA_bdd hA
  simpa only [hclosed.closure_eq] using isCompact_closure_toWeakSpace_of_isBounded hE hA_bdd

end WeakAngelicity

/-! ### Sequentially weakly closed correspondence graphs -/

section WeakSeqClosedGraph

/-- A set-valued correspondence `Φ : Y → Set Y` has a sequentially weakly closed graph on `D ⊆ Y`
if whenever `xseq n, yseq n ∈ D` converge weakly to `x, y ∈ D` with `yseq n ∈ Φ (xseq n)` for
all `n`, one has `y ∈ Φ x`. -/
def IsWeakSeqClosedGraphOn {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Set Y) (Φ : Y → Set Y) : Prop :=
  ∀ ⦃xseq yseq : ℕ → Y⦄ ⦃x y : Y⦄, x ∈ D → y ∈ D →
    (∀ n, xseq n ∈ D) → (∀ n, yseq n ∈ D) → (∀ n, yseq n ∈ Φ (xseq n)) →
    Tendsto (fun n ↦ toWeakSpace ℝ Y (xseq n)) atTop (𝓝 (toWeakSpace ℝ Y x)) →
    Tendsto (fun n ↦ toWeakSpace ℝ Y (yseq n)) atTop (𝓝 (toWeakSpace ℝ Y y)) →
    y ∈ Φ x

/-- Definitional unfolding of `IsWeakSeqClosedGraphOn`. -/
theorem isWeakSeqClosedGraphOn_def {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Set Y) (Φ : Y → Set Y) :
    IsWeakSeqClosedGraphOn D Φ ↔
      ∀ ⦃xseq yseq : ℕ → Y⦄ ⦃x y : Y⦄, x ∈ D → y ∈ D →
        (∀ n, xseq n ∈ D) → (∀ n, yseq n ∈ D) → (∀ n, yseq n ∈ Φ (xseq n)) →
        Tendsto (fun n ↦ toWeakSpace ℝ Y (xseq n)) atTop (𝓝 (toWeakSpace ℝ Y x)) →
        Tendsto (fun n ↦ toWeakSpace ℝ Y (yseq n)) atTop (𝓝 (toWeakSpace ℝ Y y)) →
        y ∈ Φ x :=
  Iff.rfl

/-- Simp characterization of `IsWeakSeqClosedGraphOn`. -/
@[simp, grind =]
theorem isWeakSeqClosedGraphOn_iff {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : Set Y} {Φ : Y → Set Y} :
    IsWeakSeqClosedGraphOn D Φ ↔
      ∀ ⦃xseq yseq : ℕ → Y⦄ ⦃x y : Y⦄, x ∈ D → y ∈ D →
        (∀ n, xseq n ∈ D) → (∀ n, yseq n ∈ D) → (∀ n, yseq n ∈ Φ (xseq n)) →
        Tendsto (fun n ↦ toWeakSpace ℝ Y (xseq n)) atTop (𝓝 (toWeakSpace ℝ Y x)) →
        Tendsto (fun n ↦ toWeakSpace ℝ Y (yseq n)) atTop (𝓝 (toWeakSpace ℝ Y y)) →
        y ∈ Φ x :=
  Iff.rfl

/-- When `D` is sequentially weakly closed and `Φ` maps `D` into subsets of `D`,
`IsWeakSeqClosedGraphOn D Φ` holds iff weak limits `xseq ⇀ x` and `yseq ⇀ y` with `xseq n ∈ D`
and `yseq n ∈ Φ (xseq n)` satisfy `y ∈ Φ x`. -/
theorem isWeakSeqClosedGraphOn_iff_of_isWeakSeqClosed {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Set Y} {Φ : Y → Set Y}
    (hD : IsWeakSeqClosed D) (hΦ_sub : ∀ y ∈ D, Φ y ⊆ D) :
    IsWeakSeqClosedGraphOn D Φ ↔
      ∀ ⦃xseq yseq : ℕ → Y⦄ ⦃x y : Y⦄,
        (∀ n, xseq n ∈ D) → (∀ n, yseq n ∈ Φ (xseq n)) →
        Tendsto (fun n ↦ toWeakSpace ℝ Y (xseq n)) atTop (𝓝 (toWeakSpace ℝ Y x)) →
        Tendsto (fun n ↦ toWeakSpace ℝ Y (yseq n)) atTop (𝓝 (toWeakSpace ℝ Y y)) →
        y ∈ Φ x := by
  refine ⟨fun h xseq yseq {x y} hxseq hmem htx hty ↦ ?_,
    fun h xseq yseq {x y} _ _ hxseq _ hmem htx hty ↦ h hxseq hmem htx hty⟩
  have hyseq : ∀ n, yseq n ∈ D := fun n ↦ hΦ_sub (xseq n) (hxseq n) (hmem n)
  exact h ((isWeakSeqClosed_iff.mp hD) hxseq htx) ((isWeakSeqClosed_iff.mp hD) hyseq hty)
    hxseq hyseq hmem htx hty

/-- If `D` is sequentially weakly closed and `Φ` has a sequentially weakly closed graph on `D`,
then the ambient graph `correspondenceGraphOn D Φ` is sequentially weakly closed in `Y × Y`. -/
theorem isWeakSeqClosed_correspondenceGraphOn {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Set Y} {Φ : Y → Set Y}
    (hD : IsWeakSeqClosed D) (hΦ : IsWeakSeqClosedGraphOn D Φ) :
    IsWeakSeqClosed (correspondenceGraphOn D Φ) := by
  rw [isWeakSeqClosed_iff]
  intro pseq p hp hlim
  rw [tendsto_toWeakSpace_prod_iff] at hlim
  have hxseq : ∀ n, (pseq n).1 ∈ D := fun n ↦ (mem_correspondenceGraphOn_iff.mp (hp n)).1
  have hyseq : ∀ n, (pseq n).2 ∈ D := fun n ↦ (mem_correspondenceGraphOn_iff.mp (hp n)).2.1
  have hmem : ∀ n, (pseq n).2 ∈ Φ (pseq n).1 :=
    fun n ↦ (mem_correspondenceGraphOn_iff.mp (hp n)).2.2
  have hx : p.1 ∈ D := (isWeakSeqClosed_iff.mp hD) hxseq hlim.1
  have hy : p.2 ∈ D := (isWeakSeqClosed_iff.mp hD) hyseq hlim.2
  exact mem_correspondenceGraphOn_iff.mpr
    ⟨hx, hy, (isWeakSeqClosedGraphOn_iff.mp hΦ) hx hy hxseq hyseq hmem hlim.1 hlim.2⟩

private lemma image_weakSpaceProdEquiv_correspondenceGraphOn {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (D : Set Y) (Φ : Y → Set Y) :
    weakSpaceProdEquiv '' (toWeakSpace ℝ (Y × Y) '' correspondenceGraphOn D Φ) =
      correspondenceGraphOn (toWeakSpace ℝ Y '' D)
        (fun w ↦ toWeakSpace ℝ Y '' Φ ((toWeakSpace ℝ Y).symm w)) := by
  ext ⟨w₁, w₂⟩
  rw [mem_image, mem_correspondenceGraphOn_iff]
  constructor
  · rintro ⟨_, ⟨⟨x, y⟩, hxy, rfl⟩, h⟩
    rw [weakSpaceProdEquiv_apply, LinearEquiv.symm_apply_apply] at h
    injection h with hw₁ hw₂
    subst hw₁ hw₂
    rw [mem_correspondenceGraphOn_iff] at hxy
    refine ⟨mem_image_of_mem _ hxy.1, mem_image_of_mem _ hxy.2.1, ?_⟩
    simpa only [LinearEquiv.symm_apply_apply] using mem_image_of_mem (toWeakSpace ℝ Y) hxy.2.2
  · rintro ⟨⟨x, hxD, rfl⟩, ⟨y, hyD, rfl⟩, hyΦ⟩
    simp only [LinearEquiv.symm_apply_apply, mem_image,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right] at hyΦ
    refine ⟨toWeakSpace ℝ (Y × Y) (x, y),
      mem_image_of_mem _ (mem_correspondenceGraphOn_iff.mpr ⟨hxD, hyD, hyΦ⟩), ?_⟩
    simp

/-- On any weakly compact subset `D` of a real normed space `Y`, sequential weak closedness of the
graph of `Φ` on `D` is equivalent to `HasClosedGraphOn` for the induced correspondence on
`toWeakSpace ℝ Y '' D`. -/
theorem hasClosedGraphOn_toWeakSpace_iff_isWeakSeqClosedGraphOn {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Set Y}
    (hD_compact : IsCompact (toWeakSpace ℝ Y '' D)) {Φ : Y → Set Y} :
    HasClosedGraphOn (toWeakSpace ℝ Y '' D)
        (fun w ↦ toWeakSpace ℝ Y '' Φ ((toWeakSpace ℝ Y).symm w)) ↔
      IsWeakSeqClosedGraphOn D Φ := by
  let K' : Set (WeakSpace ℝ Y) := toWeakSpace ℝ Y '' D
  let Φ' : WeakSpace ℝ Y → Set (WeakSpace ℝ Y) :=
    fun w ↦ toWeakSpace ℝ Y '' Φ ((toWeakSpace ℝ Y).symm w)
  have hK'_closed : IsClosed K' := hD_compact.isClosed
  refine ⟨fun hcg ↦ ?_, fun hseq ↦ ?_⟩
  · rw [isWeakSeqClosedGraphOn_iff]
    intro xseq yseq x y hx hy hxseq hyseq hmem htx hty
    have hmem' : ∀ n, toWeakSpace ℝ Y (yseq n) ∈ Φ' (toWeakSpace ℝ Y (xseq n)) := fun n ↦ by
      simpa only [Φ', LinearEquiv.symm_apply_apply] using mem_image_of_mem _ (hmem n)
    have hres := hcg.mem_of_tendsto (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      (fun n ↦ mem_image_of_mem _ (hxseq n)) (fun n ↦ mem_image_of_mem _ (hyseq n))
      hmem' htx hty
    simpa only [Φ', LinearEquiv.symm_apply_apply, mem_image,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right] using hres
  · have hD_wseq : IsWeakSeqClosed D := by
      rw [isWeakSeqClosed_iff]
      intro u x hu hlim
      have hxK' : toWeakSpace ℝ Y x ∈ K' :=
        hK'_closed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ mem_image_of_mem _ (hu n))
      exact (toWeakSpace ℝ Y).injective.mem_set_image.mp hxK'
    have hG_wseq : IsWeakSeqClosed (correspondenceGraphOn D Φ) :=
      isWeakSeqClosed_correspondenceGraphOn hD_wseq hseq
    have hG_sub : correspondenceGraphOn D Φ ⊆ D ×ˢ D := fun p hp ↦
      ⟨(mem_correspondenceGraphOn_iff.mp hp).1, (mem_correspondenceGraphOn_iff.mp hp).2.1⟩
    have hDD_cpt : IsCompact (toWeakSpace ℝ (Y × Y) '' (D ×ˢ D)) :=
      isCompact_toWeakSpace_prod hD_compact hD_compact
    have hG_closed : IsClosed (toWeakSpace ℝ (Y × Y) '' correspondenceGraphOn D Φ) :=
      isClosed_toWeakSpace_of_isWeakSeqClosed_subset hDD_cpt hG_sub hG_wseq
    have hG'_closed : IsClosed (correspondenceGraphOn K' Φ') := by
      rw [← image_weakSpaceProdEquiv_correspondenceGraphOn]
      exact (weakSpaceProdEquiv.isClosed_image).mpr hG_closed
    exact (hasClosedGraphOn_iff_isClosed_correspondenceGraphOn hK'_closed).mpr hG'_closed

/-- If `D ⊆ Y` is closed, convex, and bounded in a reflexive real normed space `Y` and
`Φ : Y → Set Y` satisfies `IsWeakSeqClosedGraphOn D Φ`, then the induced correspondence
`w ↦ toWeakSpace ℝ Y '' Φ ((toWeakSpace ℝ Y).symm w)` has a closed graph on `toWeakSpace ℝ Y '' D`
in the weak topology. -/
theorem hasClosedGraphOn_toWeakSpace_of_isWeakSeqClosedGraphOn {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {D : Set Y} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (hD_bdd : IsBounded D)
    {Φ : Y → Set Y} (hΦ_graph : IsWeakSeqClosedGraphOn D Φ) :
    HasClosedGraphOn (toWeakSpace ℝ Y '' D)
      (fun w ↦ toWeakSpace ℝ Y '' Φ ((toWeakSpace ℝ Y).symm w)) :=
  (hasClosedGraphOn_toWeakSpace_iff_isWeakSeqClosedGraphOn
    (isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hY hD_closed hD_conv hD_bdd)).mpr
      hΦ_graph

end WeakSeqClosedGraph

/-! ### The Kakutani–Ky Fan fixed-point theorem in reflexive normed spaces -/

section ReflexiveKakutani

private lemma exists_isKakutaniFixedPtOn_of_hasClosedGraphOn_toWeakSpace {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Set Y} (hD_ne : D.Nonempty)
    (hD_compact : IsCompact (toWeakSpace ℝ Y '' D)) (hD_conv : Convex ℝ D) {Φ : Y → Set Y}
    (hΦ_closed : HasClosedGraphOn (toWeakSpace ℝ Y '' D)
      (fun w ↦ toWeakSpace ℝ Y '' Φ ((toWeakSpace ℝ Y).symm w)))
    (hΦ : ∀ y ∈ D, (Φ y).Nonempty ∧ Convex ℝ (Φ y) ∧ Φ y ⊆ D) :
    ∃ yStar : Y, IsKakutaniFixedPtOn D Φ yStar := by
  let K' : Set (WeakSpace ℝ Y) := toWeakSpace ℝ Y '' D
  let Φ' : WeakSpace ℝ Y → Set (WeakSpace ℝ Y) :=
    fun w ↦ toWeakSpace ℝ Y '' Φ ((toWeakSpace ℝ Y).symm w)
  have hK'_ne : K'.Nonempty := hD_ne.image (toWeakSpace ℝ Y)
  have hK'_conv : Convex ℝ K' := hD_conv.linear_image (toWeakSpace ℝ Y).toLinearMap
  have hΦ'_ne : ∀ w ∈ K', (Φ' w).Nonempty := by
    rintro _ ⟨y, hy, rfl⟩
    simpa only [Φ', LinearEquiv.symm_apply_apply] using (hΦ y hy).1.image (toWeakSpace ℝ Y)
  have hΦ'_conv : ∀ w ∈ K', Convex ℝ (Φ' w) := by
    rintro _ ⟨y, hy, rfl⟩
    dsimp only [Φ']
    rw [LinearEquiv.symm_apply_apply]
    convert (hΦ y hy).2.1.linear_image (toWeakSpace ℝ Y).toLinearMap
  have hΦ'_sub : ∀ w ∈ K', Φ' w ⊆ K' := by
    rintro _ ⟨y, hy, rfl⟩
    simpa only [Φ', LinearEquiv.symm_apply_apply] using image_mono (hΦ y hy).2.2
  have : LocallyConvexSpace ℝ (WeakSpace ℝ Y) :=
    inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ Y).flip))
  obtain ⟨wStar, hwStar⟩ := exists_isKakutaniFixedPtOn_of_locallyConvexSpace
    hK'_ne hD_compact hK'_conv hΦ_closed hΦ'_ne hΦ'_conv hΦ'_sub
  rw [isKakutaniFixedPtOn_iff] at hwStar
  rcases hwStar.1 with ⟨yStar, hyStarD, rfl⟩
  have hyStar_mem : toWeakSpace ℝ Y yStar ∈ Φ' (toWeakSpace ℝ Y yStar) := hwStar.2
  simp only [Φ', LinearEquiv.symm_apply_apply, mem_image,
    EmbeddingLike.apply_eq_iff_eq, exists_eq_right] at hyStar_mem
  exact ⟨yStar, isKakutaniFixedPtOn_iff.mpr ⟨hyStarD, hyStar_mem⟩⟩

/-- Weak-compactness form of the Kakutani–Ky Fan fixed-point theorem: on any nonempty convex
weakly compact subset `D` of a real normed space `Y`, a correspondence `Φ : Y → Set Y` with
nonempty convex values contained in `D` and sequentially weakly closed graph on `D` admits a
Kakutani fixed point in `D`. -/
theorem exists_isKakutaniFixedPtOn_of_isCompact_toWeakSpace {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D : Set Y} (hD_ne : D.Nonempty)
    (hD_compact : IsCompact (toWeakSpace ℝ Y '' D)) (hD_conv : Convex ℝ D) {Φ : Y → Set Y}
    (hΦ : ∀ y ∈ D, (Φ y).Nonempty ∧ Convex ℝ (Φ y) ∧ Φ y ⊆ D)
    (hΦ_graph : IsWeakSeqClosedGraphOn D Φ) :
    ∃ yStar : Y, IsKakutaniFixedPtOn D Φ yStar :=
  exists_isKakutaniFixedPtOn_of_hasClosedGraphOn_toWeakSpace hD_ne hD_compact hD_conv
    ((hasClosedGraphOn_toWeakSpace_iff_isWeakSeqClosedGraphOn hD_compact).mpr hΦ_graph) hΦ

/-- **Kakutani–Ky Fan fixed-point theorem in reflexive Banach / normed spaces.** Let `Y` be a
reflexive real normed space (`Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)`), let
`D ⊆ Y` be nonempty, norm-bounded, norm-closed, and convex, and let `Φ : Y → Set Y` satisfy
`Φ y ⊆ D` with `(Φ y).Nonempty`, `IsClosed (Φ y)`, and `Convex ℝ (Φ y)` for all `y ∈ D`, and
`IsWeakSeqClosedGraphOn D Φ`. Then there exists `yStar : Y` such that `yStar ∈ D` and
`yStar ∈ Φ yStar`. -/
theorem exists_isKakutaniFixedPtOn_of_reflexive {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hY : Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {D : Set Y} (hD_ne : D.Nonempty) (hD_bdd : IsBounded D)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {Φ : Y → Set Y}
    (hΦ : ∀ y ∈ D, (Φ y).Nonempty ∧ IsClosed (Φ y) ∧ Convex ℝ (Φ y) ∧ Φ y ⊆ D)
    (hΦ_graph : IsWeakSeqClosedGraphOn D Φ) :
    ∃ yStar : Y, IsKakutaniFixedPtOn D Φ yStar :=
  exists_isKakutaniFixedPtOn_of_hasClosedGraphOn_toWeakSpace hD_ne
    (isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hY hD_closed hD_conv hD_bdd)
    hD_conv
    (hasClosedGraphOn_toWeakSpace_of_isWeakSeqClosedGraphOn hY hD_closed hD_conv hD_bdd hΦ_graph)
    fun y hy ↦ ⟨(hΦ y hy).1, (hΦ y hy).2.2.1, (hΦ y hy).2.2.2⟩

/-- Product specialization of the Kakutani–Ky Fan fixed-point theorem
(`exists_isKakutaniFixedPtOn_of_reflexive`) for a correspondence `Φ : E × F → Set (E × F)` on a
nonempty bounded closed convex subset `D ⊆ E × F` of a product of two reflexive real normed
spaces `E` and `F`. -/
theorem exists_isKakutaniFixedPtOn_of_reflexive_prod {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (hF : Surjective (NormedSpace.inclusionInDoubleDual ℝ F))
    {D : Set (E × F)} (hD_ne : D.Nonempty) (hD_bdd : IsBounded D)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {Φ : E × F → Set (E × F)}
    (hΦ : ∀ p ∈ D, (Φ p).Nonempty ∧ IsClosed (Φ p) ∧ Convex ℝ (Φ p) ∧ Φ p ⊆ D)
    (hΦ_graph : IsWeakSeqClosedGraphOn D Φ) :
    ∃ pStar : E × F, IsKakutaniFixedPtOn D Φ pStar :=
  exists_isKakutaniFixedPtOn_of_reflexive (surjective_inclusionInDoubleDual_prod hE hF)
    hD_ne hD_bdd hD_closed hD_conv hΦ hΦ_graph

end ReflexiveKakutani

/-! ### Infinite-dimensional non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def lpTwoRightShift :
    lp (fun _ : ℕ ↦ ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun x := ⟨fun n ↦ match n with | 0 => 0 | k + 1 => x k, by
    have hx : Summable (fun k ↦ ‖x k‖ ^ (2 : ℝ)) :=
      (lp.memℓp x).summable (by norm_num)
    have hshift : Summable (fun n ↦ ‖(match n with | 0 => (0 : ℝ) | k + 1 => x k)‖ ^ (2 : ℝ)) :=
      (summable_nat_add_iff 1).mp (by simpa using hx)
    exact memℓp_gen hshift⟩
  map_add' x y := by
    ext n
    cases n with
    | zero => exact (add_zero 0).symm
    | succ k => rfl
  map_smul' c x := by
    ext n
    cases n with
    | zero => exact (smul_zero c).symm
    | succ k => rfl
  norm_map' x := by
    have hx : Summable (fun k ↦ ‖x k‖ ^ (2 : ℝ)) :=
      (lp.memℓp x).summable (by norm_num)
    have hshift : Summable (fun n ↦ ‖(match n with | 0 => (0 : ℝ) | k + 1 => x k)‖ ^ (2 : ℝ)) :=
      (summable_nat_add_iff 1).mp (by simpa using hx)
    have htsum : (∑' n, ‖(match n with | 0 => (0 : ℝ) | k + 1 => x k)‖ ^ (2 : ℝ)) =
        ∑' k, ‖x k‖ ^ (2 : ℝ) := by
      rw [hshift.tsum_eq_zero_add]
      simp
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    exact congrArg (· ^ (2 : ℝ)⁻¹) (by simpa [Real.norm_eq_abs, sq_abs] using htsum)

private lemma lpTwoRightShift_apply_zero (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lpTwoRightShift x 0 = 0 :=
  rfl

private lemma lpTwoRightShift_apply_succ (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    lpTwoRightShift x (k + 1) = x k :=
  rfl

private lemma summable_sq_apply_lp_single_two (f : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :
    Summable (fun n : ℕ ↦ (f (lp.single 2 n (1 : ℝ))) ^ 2) := by
  let g : ℕ → ℝ := fun n ↦ f (lp.single 2 n (1 : ℝ))
  refine summable_of_sum_le (c := ‖f‖ ^ 2) (fun _ ↦ sq_nonneg _) fun s ↦ ?_
  let z : lp (fun _ : ℕ ↦ ℝ) 2 := ∑ n ∈ s, lp.single 2 n (g n)
  have hnorm : ‖z‖ ^ 2 = ∑ n ∈ s, g n ^ 2 := by
    have hr : ‖z‖ ^ (2 : ℝ) = ∑ n ∈ s, |g n| ^ (2 : ℝ) := by
      simpa [z, ENNReal.toReal_ofNat] using
        lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) g s
    rw [← Real.rpow_two, hr]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.rpow_two, sq_abs]
  have hfz : ∑ n ∈ s, g n ^ 2 = f z := by
    simp only [z, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [sq, ← smul_eq_mul, ← f.map_smul, ← lp.single_smul, smul_eq_mul, mul_one]
  have hle : ∑ n ∈ s, g n ^ 2 ≤ ‖f‖ * ‖z‖ :=
    hfz.trans_le ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using f.le_opNorm z))
  nlinarith [sq_nonneg (‖f‖ - ‖z‖), norm_nonneg f, norm_nonneg z]

/-- **Infinite-dimensional product non-vacuity witness.** On the reflexive Hilbert product
`ℓ²(ℕ) × ℓ²(ℕ)` (`H = lp (fun _ : ℕ ↦ ℝ) 2`), the box `D = closedBall 0 1 ×ˢ closedBall 0 1`
and the non-singleton correspondence
`Φ (v, w) = closedBall ((1 / 2) • e₀ + (1 / 4) • w) (1 / 8) ×ˢ closedBall ((1 / 2) • e₀) (1 / 4)`
satisfy every hypothesis of `exists_isKakutaniFixedPtOn_of_reflexive_prod`, yielding a nonzero
fixed point `pStar ∈ D` with `pStar ∈ Φ pStar`. -/
theorem exists_isKakutaniFixedPtOn_prod_lp_two_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let e₀ : H := lp.single 2 0 (1 : ℝ)
    let D : Set (H × H) := closedBall (0 : H) 1 ×ˢ closedBall (0 : H) 1
    let Φ : H × H → Set (H × H) := fun p ↦
      closedBall ((1 / 2 : ℝ) • e₀ + (1 / 4 : ℝ) • p.2) (1 / 8) ×ˢ
        closedBall ((1 / 2 : ℝ) • e₀) (1 / 4)
    ∃ pStar : H × H, pStar ≠ 0 ∧ IsKakutaniFixedPtOn D Φ pStar := by
  intro H e₀ D Φ
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    surjective_inclusionInDoubleDual_of_innerProductSpace
  have he₀ : ‖e₀‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1
    rw [lp.norm_single two_pos, norm_one]
  have hD_ne : D.Nonempty :=
    ⟨(0, 0), mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩
  have hD_bdd : IsBounded D := isBounded_closedBall.prod isBounded_closedBall
  have hD_closed : IsClosed D := isClosed_closedBall.prod isClosed_closedBall
  have hD_conv : Convex ℝ D := (convex_closedBall (0 : H) 1).prod (convex_closedBall (0 : H) 1)
  have hΦ : ∀ p ∈ D, (Φ p).Nonempty ∧ IsClosed (Φ p) ∧ Convex ℝ (Φ p) ∧ Φ p ⊆ D := by
    rintro ⟨v, w⟩ ⟨hv, hw⟩
    rw [mem_closedBall_zero_iff] at hv hw
    refine ⟨⟨((1 / 2 : ℝ) • e₀ + (1 / 4 : ℝ) • w, (1 / 2 : ℝ) • e₀),
        mem_closedBall_self (by norm_num), mem_closedBall_self (by norm_num)⟩,
      isClosed_closedBall.prod isClosed_closedBall,
      (convex_closedBall _ _).prod (convex_closedBall _ _), ?_⟩
    rintro ⟨q₁, q₂⟩ ⟨hq₁, hq₂⟩
    rw [mem_closedBall_iff_norm] at hq₁ hq₂
    refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
    · have hcenter : ‖(1 / 2 : ℝ) • e₀ + (1 / 4 : ℝ) • w‖ ≤ 3 / 4 := by
        calc ‖(1 / 2 : ℝ) • e₀ + (1 / 4 : ℝ) • w‖
            ≤ ‖(1 / 2 : ℝ) • e₀‖ + ‖(1 / 4 : ℝ) • w‖ := norm_add_le _ _
          _ = 1 / 2 * ‖e₀‖ + 1 / 4 * ‖w‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
                Real.norm_of_nonneg (by positivity)]
          _ ≤ 1 / 2 * 1 + 1 / 4 * 1 := by rw [he₀]; linarith
          _ = 3 / 4 := by norm_num
      calc ‖q₁‖ = ‖(q₁ - ((1 / 2 : ℝ) • e₀ + (1 / 4 : ℝ) • w)) +
            ((1 / 2 : ℝ) • e₀ + (1 / 4 : ℝ) • w)‖ := by rw [sub_add_cancel]
        _ ≤ ‖q₁ - ((1 / 2 : ℝ) • e₀ + (1 / 4 : ℝ) • w)‖ +
            ‖(1 / 2 : ℝ) • e₀ + (1 / 4 : ℝ) • w‖ := norm_add_le _ _
        _ ≤ 1 / 8 + 3 / 4 := add_le_add hq₁ hcenter
        _ ≤ 1 := by norm_num
    · calc ‖q₂‖ = ‖(q₂ - (1 / 2 : ℝ) • e₀) + (1 / 2 : ℝ) • e₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖q₂ - (1 / 2 : ℝ) • e₀‖ + ‖(1 / 2 : ℝ) • e₀‖ := norm_add_le _ _
        _ = ‖q₂ - (1 / 2 : ℝ) • e₀‖ + 1 / 2 * ‖e₀‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ 1 / 4 + 1 / 2 * 1 := by rw [he₀]; linarith
        _ ≤ 1 := by norm_num
  have hΦ_graph : IsWeakSeqClosedGraphOn D Φ := by
    rw [isWeakSeqClosedGraphOn_iff]
    rintro pseq qseq ⟨v, w⟩ ⟨q₁, q₂⟩ _ _ _ _ hmem htp htq
    rw [tendsto_toWeakSpace_prod_iff] at htp htq
    have hdiff_lim : Tendsto (fun n ↦ toWeakSpace ℝ H
        ((qseq n).1 - ((1 / 2 : ℝ) • e₀ + (1 / 4 : ℝ) • (pseq n).2)))
        atTop (𝓝 (toWeakSpace ℝ H (q₁ - ((1 / 2 : ℝ) • e₀ + (1 / 4 : ℝ) • w)))) := by
      have hsub := htq.1.sub
        ((tendsto_const_nhds (x := toWeakSpace ℝ H ((1 / 2 : ℝ) • e₀))).add
          ((continuous_const_smul (1 / 4 : ℝ)).continuousAt.tendsto.comp htp.2))
      simpa only [Function.comp_def, map_sub, map_add, map_smul] using hsub
    have hnorm₁ : ‖q₁ - ((1 / 2 : ℝ) • e₀ + (1 / 4 : ℝ) • w)‖ ≤ 1 / 8 := by
      refine (norm_le_liminf_of_tendsto_toWeakSpace hdiff_lim).trans ?_
      refine liminf_le_of_le ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ norm_nonneg _)⟩
        fun b hb ↦ ?_
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (mem_closedBall_iff_norm.mp (hmem n).1)
    have hnorm₂ : ‖q₂ - (1 / 2 : ℝ) • e₀‖ ≤ 1 / 4 := by
      have hsub₂ : Tendsto (fun n ↦ toWeakSpace ℝ H ((qseq n).2 - (1 / 2 : ℝ) • e₀))
          atTop (𝓝 (toWeakSpace ℝ H (q₂ - (1 / 2 : ℝ) • e₀))) := by
        simpa only [map_sub, map_smul] using htq.2.sub tendsto_const_nhds
      refine (norm_le_liminf_of_tendsto_toWeakSpace hsub₂).trans ?_
      refine liminf_le_of_le ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ norm_nonneg _)⟩
        fun b hb ↦ ?_
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (mem_closedBall_iff_norm.mp (hmem n).2)
    exact ⟨mem_closedBall_iff_norm.mpr hnorm₁, mem_closedBall_iff_norm.mpr hnorm₂⟩
  obtain ⟨pStar, hpStar⟩ := exists_isKakutaniFixedPtOn_of_reflexive_prod hrefl hrefl
    hD_ne hD_bdd hD_closed hD_conv hΦ hΦ_graph
  refine ⟨pStar, fun hp0 ↦ ?_, hpStar⟩
  have hmem₂ := (hpStar.mem_apply).2
  rw [hp0, Prod.snd_zero, mem_closedBall_iff_norm, zero_sub, norm_neg, norm_smul,
    Real.norm_of_nonneg (by positivity), he₀] at hmem₂
  linarith

/-- **Sharpness of `IsWeakSeqClosedGraphOn` vs norm-`HasClosedGraphOn` (Kakutani's shift
counterexample on `ℓ²(ℕ)`).** On `D = closedBall 0 1` in `H = lp (fun _ : ℕ ↦ ℝ) 2`, there
exists a norm-continuous self-map `f : H → H` such that the singleton correspondence `x ↦ {f x}`
has nonempty closed convex values contained in `D` and norm-closed graph `HasClosedGraphOn D`, yet
admits no fixed point on `D` and fails `IsWeakSeqClosedGraphOn D`. -/
theorem kakutani_shift_counterexample_lp_two :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let D : Set H := closedBall 0 1
    Surjective (NormedSpace.inclusionInDoubleDual ℝ H) ∧
      D.Nonempty ∧ IsBounded D ∧ IsClosed D ∧ Convex ℝ D ∧
      ∃ f : H → H, Continuous f ∧
        (∀ x ∈ D, ({f x} : Set H).Nonempty ∧ IsClosed ({f x} : Set H) ∧
          Convex ℝ ({f x} : Set H) ∧ ({f x} : Set H) ⊆ D) ∧
        HasClosedGraphOn D (fun x ↦ {f x}) ∧
        ¬ IsWeakSeqClosedGraphOn D (fun x ↦ {f x}) ∧
        ¬ ∃ xStar : H, IsKakutaniFixedPtOn D (fun x ↦ {f x}) xStar := by
  intro H D
  let e₀ : H := lp.single 2 0 (1 : ℝ)
  let f : H → H := fun x ↦ (1 - ‖x‖) • e₀ + lpTwoRightShift x
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    surjective_inclusionInDoubleDual_of_innerProductSpace
  have he₀ : ‖e₀‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1
    rw [lp.norm_single two_pos, norm_one]
  have hf_cont : Continuous f :=
    ((continuous_const.sub continuous_norm).smul continuous_const).add lpTwoRightShift.continuous
  have hf_maps : ∀ x ∈ D, f x ∈ D := fun x hx ↦ by
    rw [mem_closedBall_zero_iff] at hx ⊢
    have hnonneg : 0 ≤ 1 - ‖x‖ := sub_nonneg.mpr hx
    calc ‖f x‖ ≤ ‖(1 - ‖x‖) • e₀‖ + ‖lpTwoRightShift x‖ := norm_add_le _ _
      _ = (1 - ‖x‖) * ‖e₀‖ + ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg hnonneg, lpTwoRightShift.norm_map]
      _ = 1 := by rw [he₀]; ring
  have hΦ : ∀ x ∈ D, ({f x} : Set H).Nonempty ∧ IsClosed ({f x} : Set H) ∧
      Convex ℝ ({f x} : Set H) ∧ ({f x} : Set H) ⊆ D := fun x hx ↦
    ⟨singleton_nonempty _, isClosed_singleton, convex_singleton _,
      singleton_subset_iff.mpr (hf_maps x hx)⟩
  have hno_fix : ¬ ∃ xStar : H, IsKakutaniFixedPtOn D (fun x ↦ {f x}) xStar := by
    rintro ⟨x, hx⟩
    rw [isKakutaniFixedPtOn_singleton_iff] at hx
    have hfx : f x = x := hx.2
    have h0 : x 0 = 1 - ‖x‖ := by
      have hev : (1 - ‖x‖) * e₀ 0 + lpTwoRightShift x 0 = x 0 :=
        congrArg (fun z : H ↦ z 0) hfx
      have he0_zero : e₀ 0 = 1 := by
        change lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) 0 = 1
        simp [lp.single_apply]
      simpa [he0_zero, lpTwoRightShift_apply_zero] using hev.symm
    have hstep : ∀ n : ℕ, x (n + 1) = x n := fun n ↦ by
      have hev : (1 - ‖x‖) * e₀ (n + 1) + lpTwoRightShift x (n + 1) = x (n + 1) :=
        congrArg (fun z : H ↦ z (n + 1)) hfx
      have he0_succ : e₀ (n + 1) = 0 := by
        change lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) (n + 1) = 0
        simp [lp.single_apply]
      simpa [he0_succ, lpTwoRightShift_apply_succ] using hev.symm
    have hconst : ∀ n : ℕ, x n = x 0 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ k ih => exact (hstep k).trans ih
    have hx_sum : Summable (fun n ↦ ‖x n‖ ^ (2 : ℝ)) :=
      (lp.memℓp x).summable (by norm_num)
    have hlim0 : Tendsto (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) atTop (𝓝 0) := hx_sum.tendsto_atTop_zero
    have hconst_lim : Tendsto (fun _ : ℕ ↦ ‖x 0‖ ^ (2 : ℝ)) atTop (𝓝 (‖x 0‖ ^ (2 : ℝ))) :=
      tendsto_const_nhds
    have heq_fun : (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ)) = fun _ ↦ ‖x 0‖ ^ (2 : ℝ) :=
      funext fun n ↦ by rw [hconst n]
    rw [heq_fun] at hlim0
    have hpow0 : (‖x 0‖ ^ (2 : ℝ) : ℝ) = 0 := tendsto_nhds_unique hconst_lim hlim0
    rw [Real.rpow_two, sq_eq_zero_iff, norm_eq_zero] at hpow0
    have hx_zero : x = 0 := by
      ext n
      rw [hconst n, hpow0]
      rfl
    rw [hx_zero, norm_zero, sub_zero] at h0
    simp at h0
  have hnot_graph : ¬ IsWeakSeqClosedGraphOn D (fun x ↦ {f x}) := fun hgraph ↦
    hno_fix (exists_isKakutaniFixedPtOn_of_reflexive hrefl ⟨0, mem_closedBall_self zero_le_one⟩
      isBounded_closedBall isClosed_closedBall (convex_closedBall 0 1) hΦ hgraph)
  exact ⟨hrefl, ⟨0, mem_closedBall_self zero_le_one⟩, isBounded_closedBall, isClosed_closedBall,
    convex_closedBall 0 1, f, hf_cont, hΦ,
    hasClosedGraphOn_singleton_of_continuousOn hf_cont.continuousOn, hnot_graph, hno_fix⟩

/-- **Sharpness of weak compactness in weak angelicity (`ℓ²(ℕ)`).** The set
`A = range (fun n ↦ Real.sqrt (n + 1) • lp.single 2 n 1)` in `H = lp (fun _ : ℕ ↦ ℝ) 2` is
sequentially weakly closed (`IsWeakSeqClosed A`), yet `0 ∈ closure (toWeakSpace ℝ H '' A)` while
`0 ∉ toWeakSpace ℝ H '' A`, so `toWeakSpace ℝ H '' A` is neither weakly closed nor weakly compact.
Thus the ambient weak-compactness hypothesis on `S` in
`isClosed_toWeakSpace_of_isWeakSeqClosed_subset` cannot be dropped. -/
theorem sqrt_nat_lp_single_two_isWeakSeqClosed_not_isClosed :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let A : Set H := range fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1) • lp.single 2 n (1 : ℝ)
    IsWeakSeqClosed A ∧
      toWeakSpace ℝ H 0 ∈ closure (toWeakSpace ℝ H '' A) ∧
      toWeakSpace ℝ H 0 ∉ toWeakSpace ℝ H '' A ∧
      ¬ IsClosed (toWeakSpace ℝ H '' A) ∧
      ¬ IsCompact (toWeakSpace ℝ H '' A) := by
  intro H A
  let a : ℕ → H := fun n ↦ Real.sqrt ((n : ℝ) + 1) • lp.single 2 n (1 : ℝ)
  have ha_norm (n : ℕ) : ‖a n‖ = Real.sqrt ((n : ℝ) + 1) := by
    have hs : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ = 1 := by
      rw [lp.norm_single two_pos, norm_one]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hs, mul_one]
  have hA_wseq : IsWeakSeqClosed A := by
    rw [isWeakSeqClosed_iff]
    intro u x hu hlim
    choose n hn using hu
    have hn' : ∀ k, u k = a (n k) := fun k ↦ (hn k).symm
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hlim.isBounded_range_of_toWeakSpace
    obtain ⟨N, hN⟩ := exists_nat_gt (max R 0 ^ 2)
    have hn_lt : ∀ k : ℕ, n k < N := fun k ↦ by
      have hle : Real.sqrt ((n k : ℝ) + 1) ≤ max R 0 := by
        rw [← ha_norm (n k), ← hn' k]
        exact (hR (u k) (mem_range_self k)).trans (le_max_left R 0)
      have hsq : ((n k : ℝ) + 1) ≤ max R 0 ^ 2 := by
        have h1 : 0 ≤ Real.sqrt ((n k : ℝ) + 1) := Real.sqrt_nonneg _
        calc (n k : ℝ) + 1 = Real.sqrt ((n k : ℝ) + 1) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ ≤ max R 0 ^ 2 := pow_le_pow_left₀ h1 hle 2
      exact Nat.cast_lt (α := ℝ) |>.mp (by linarith)
    have hN_pos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le (n 0)) (hn_lt 0)
    have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
    obtain ⟨m, hm⟩ := Finite.exists_infinite_fiber (fun k : ℕ ↦ (⟨n k, hn_lt k⟩ : Fin N))
    have hm_inf : Set.Infinite {k : ℕ | n k = m.1} := by
      refine Set.Infinite.mono ?_ (Set.infinite_coe_iff.mp hm)
      intro k hk
      simpa using congrArg Fin.val hk
    obtain ⟨φ, hφ_mono, hφ_mem⟩ := Nat.exists_strictMono_subsequence fun M ↦ by
      obtain ⟨k, hk_mem, hk_gt⟩ := hm_inf.exists_gt M
      exact ⟨k, hk_gt, hk_mem⟩
    have hconst : ∀ j : ℕ, u (φ j) = a m.1 := fun j ↦ by
      rw [hn' (φ j), hφ_mem j]
    have hlim_sub : Tendsto (fun j ↦ toWeakSpace ℝ H (u (φ j))) atTop (𝓝 (toWeakSpace ℝ H x)) :=
      hlim.comp hφ_mono.tendsto_atTop
    have hlim_const : Tendsto (fun j ↦ toWeakSpace ℝ H (u (φ j))) atTop
        (𝓝 (toWeakSpace ℝ H (a m.1))) := by
      simp only [hconst]
      exact tendsto_const_nhds
    have hxeq : toWeakSpace ℝ H x = toWeakSpace ℝ H (a m.1) :=
      tendsto_nhds_unique hlim_sub hlim_const
    exact ⟨m.1, ((toWeakSpace ℝ H).injective hxeq).symm⟩
  have h0_not_mem : toWeakSpace ℝ H 0 ∉ toWeakSpace ℝ H '' A := by
    rintro ⟨y, ⟨n, rfl⟩, h0⟩
    have ha0 : a n = 0 := (toWeakSpace ℝ H).injective h0
    have hpos : 0 < ‖a n‖ := by
      rw [ha_norm]
      exact Real.sqrt_pos.mpr (by positivity)
    rw [ha0, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  have h0_clos : toWeakSpace ℝ H 0 ∈ closure (toWeakSpace ℝ H '' A) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    have hind : Topology.IsInducing
        (fun (w : WeakSpace ℝ H) (f : StrongDual ℝ H) ↦ f ((toWeakSpace ℝ H).symm w)) :=
      ⟨rfl⟩
    rw [hind.nhds_eq_comap, map_zero, Filter.mem_comap] at hU
    rcases hU with ⟨V, hV, hVU⟩
    have h0fun : (fun f : StrongDual ℝ H ↦ f ((toWeakSpace ℝ H).symm (0 : WeakSpace ℝ H))) = 0 := by
      ext f
      simp
    rw [h0fun, nhds_pi, Filter.mem_pi'] at hV
    rcases hV with ⟨t', t, ht_nhds, ht_sub⟩
    classical
    have hball : ∀ f : StrongDual ℝ H, ∃ δ > 0, f ∈ t' → Metric.ball (0 : ℝ) δ ⊆ t f := by
      intro f
      by_cases hf : f ∈ t'
      · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (ht_nhds f)
        exact ⟨δ, hδ, fun _ ↦ hsub⟩
      · exact ⟨1, zero_lt_one, fun h ↦ False.elim (hf h)⟩
    choose δ hδ_pos hδ_sub using hball
    let ε : ℝ := if hne : t'.Nonempty then (t'.image δ).min' (hne.image δ) else 1
    have hε_pos : 0 < ε := by
      by_cases hne : t'.Nonempty
      · simp only [ε, hne, ↓reduceDIte, Finset.lt_min'_iff, Finset.mem_image]
        rintro _ ⟨f, _, rfl⟩
        exact hδ_pos f
      · simp [ε, hne]
    have hsum : Summable (fun n : ℕ ↦ ∑ f ∈ t', (f (lp.single 2 n (1 : ℝ))) ^ 2) :=
      summable_sum fun f _ ↦ summable_sq_apply_lp_single_two f
    have hex : ∃ n : ℕ, ∀ f ∈ t', |f (a n)| < ε := by
      by_contra! hall
      have hdiv : ¬ Summable (fun n : ℕ ↦ ε ^ 2 / ((n : ℝ) + 1)) := by
        intro h_s
        have h_s1 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
          have hmul := h_s.mul_left (1 / ε ^ 2)
          refine hmul.congr fun n ↦ ?_
          field_simp [hε_pos.ne']
        exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using h_s1))
      refine hdiv (hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_)
      obtain ⟨f₀, hf₀t', hf₀⟩ := hall n
      have hf_sq : ε ^ 2 ≤ (f₀ (a n)) ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_pos hε_pos] using hf₀)
      have ha_eq : (f₀ (a n)) ^ 2 = ((n : ℝ) + 1) * (f₀ (lp.single 2 n (1 : ℝ))) ^ 2 := by
        simp only [a, map_smul, smul_eq_mul, mul_pow]
        rw [Real.sq_sqrt (by positivity)]
      have hterm : (f₀ (lp.single 2 n (1 : ℝ))) ^ 2 ≤
          ∑ f ∈ t', (f (lp.single 2 n (1 : ℝ))) ^ 2 :=
        Finset.single_le_sum (f := fun f : StrongDual ℝ H ↦ (f (lp.single 2 n (1 : ℝ))) ^ 2)
          (fun f _ ↦ sq_nonneg _) hf₀t'
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hterm (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]
    obtain ⟨n, hn⟩ := hex
    refine ⟨toWeakSpace ℝ H (a n), hVU (ht_sub ?_), mem_image_of_mem _ ⟨n, rfl⟩⟩
    intro f hft'
    rw [Finset.mem_coe] at hft'
    apply hδ_sub f hft'
    rw [Metric.mem_ball, Real.dist_0_eq_abs]
    have hε_le : ε ≤ δ f := by
      have hne : t'.Nonempty := ⟨f, hft'⟩
      simp only [ε, hne, ↓reduceDIte]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem δ hft')
    exact (hn f hft').trans_le hε_le
  have hnot_closed : ¬ IsClosed (toWeakSpace ℝ H '' A) := fun hclosed ↦
    h0_not_mem (hclosed.closure_eq ▸ h0_clos)
  exact ⟨hA_wseq, h0_clos, h0_not_mem, hnot_closed, fun hcpt ↦ hnot_closed hcpt.isClosed⟩

/-- **Sharpness of convex values in Kakutani–Ky Fan.** On the nonempty bounded closed convex
interval `D = Icc (-1 : ℝ) 1`, the correspondence `Φ y = {z ∈ D | 1 / 2 ≤ |z - y|}` has nonempty
closed values in `D` and sequentially weakly closed graph on `D`, yet fails convexity at `y = 0`
and admits no fixed point on `D`. -/
theorem not_exists_isKakutaniFixedPtOn_Icc_nonconvex_values :
    let D : Set ℝ := Icc (-1 : ℝ) 1
    let Φ : ℝ → Set ℝ := fun y ↦ {z ∈ D | (1 / 2 : ℝ) ≤ |z - y|}
    D.Nonempty ∧ IsBounded D ∧ IsClosed D ∧ Convex ℝ D ∧
      (∀ y ∈ D, (Φ y).Nonempty ∧ IsClosed (Φ y) ∧ Φ y ⊆ D) ∧
      IsWeakSeqClosedGraphOn D Φ ∧
      (∃ y ∈ D, ¬ Convex ℝ (Φ y)) ∧
      ¬ ∃ yStar : ℝ, IsKakutaniFixedPtOn D Φ yStar := by
  intro D Φ
  have hD_ne : D.Nonempty := ⟨0, mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
  have hD_bdd : IsBounded D := isBounded_Icc (-1) 1
  have hD_closed : IsClosed D := isClosed_Icc
  have hD_conv : Convex ℝ D := convex_Icc (-1) 1
  have hΦ : ∀ y ∈ D, (Φ y).Nonempty ∧ IsClosed (Φ y) ∧ Φ y ⊆ D := by
    intro y hy
    refine ⟨?_, ?_, fun _ hz ↦ hz.1⟩
    · rcases le_or_gt y 0 with hy0 | hy0
      · exact ⟨1, ⟨mem_Icc.mpr ⟨by norm_num, by norm_num⟩,
          by rw [abs_of_nonneg (by linarith)]; linarith⟩⟩
      · exact ⟨-1, ⟨mem_Icc.mpr ⟨by norm_num, by norm_num⟩,
          by rw [abs_of_nonpos (by linarith)]; linarith⟩⟩
    · exact isClosed_Icc.inter
        (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs))
  have hΦ_graph : IsWeakSeqClosedGraphOn D Φ := by
    rw [isWeakSeqClosedGraphOn_iff]
    intro xseq yseq x y _ hy hxseq _ hmem htx hty
    have hx_lim : Tendsto xseq atTop (𝓝 x) :=
      TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact isCompact_Icc
        (Eventually.of_forall hxseq) htx
    have hy_lim : Tendsto yseq atTop (𝓝 y) :=
      TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact isCompact_Icc
        (Eventually.of_forall fun n ↦ (hmem n).1) hty
    refine ⟨hy, le_of_tendsto_of_tendsto' tendsto_const_nhds (hy_lim.sub hx_lim).abs fun n ↦
      (hmem n).2⟩
  have hnot_conv : ∃ y ∈ D, ¬ Convex ℝ (Φ y) := by
    refine ⟨0, ⟨by norm_num, by norm_num⟩, fun hconv ↦ ?_⟩
    have hm1 : (-1 : ℝ) ∈ Φ 0 := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    have hp1 : (1 : ℝ) ∈ Φ 0 := ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    have hmid := hconv hm1 hp1 (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have h0_mem : (0 : ℝ) ∈ Φ 0 := by simpa using hmid
    norm_num [Φ] at h0_mem
  have hno_fix : ¬ ∃ yStar : ℝ, IsKakutaniFixedPtOn D Φ yStar := by
    rintro ⟨y, hy⟩
    have hmem := (isKakutaniFixedPtOn_iff.mp hy).2
    norm_num [Φ] at hmem
  exact ⟨hD_ne, hD_bdd, hD_closed, hD_conv, hΦ, hΦ_graph, hnot_conv, hno_fix⟩

end Witnesses

end FixedPoint
