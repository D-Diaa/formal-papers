module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P3.StrongDualConvergence
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import TauCeti.Analysis.Distribution.TestFunction.Frechet

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Fréchet, Barrelled, and Semi-Montel Properties of `𝓓_{K}(E, F)` and Finite Products

Proves that every fixed-compact smooth test-function space `𝓓_{K}(E, F)` between
finite-dimensional real normed spaces is semi-Montel over any `RCLike 𝕜`, that `monoCLM` is a
topological embedding when `K₁ ≤ K₂`, and that finite products of barrelled or semi-Montel spaces
remain barrelled or semi-Montel.

## Main declarations

* `NumberTheory.HeckeAnalytic.instSemiMontelSpace_contDiffMapSupportedIn`: semi-Montel property of
  `𝓓_{K}(E, F)`.
* `NumberTheory.HeckeAnalytic.instIsScalarTower_contDiffMapSupportedIn`: scalar tower instance for
  `ContDiffMapSupportedIn`.
* `NumberTheory.HeckeAnalytic.instBarrelledSpace_pi_finite`: finite products of barrelled spaces
  are barrelled.
* `NumberTheory.HeckeAnalytic.instSemiMontelSpace_pi`: arbitrary products of semi-Montel spaces are
  semi-Montel.
* `NumberTheory.HeckeAnalytic.isEmbedding_monoCLM`: `ContDiffMapSupportedIn.monoCLM` is a
  topological embedding for `n₁ = n₂` and `K₁ ≤ K₂`.
-/

public section
noncomputable section

open Bornology TopologicalSpace Set
open scoped ContDiff Distributions BoundedContinuousFunction

namespace NumberTheory.HeckeAnalytic

private lemma finiteDimensional_continuousMultilinearMap
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∀ k : ℕ, FiniteDimensional ℝ (E [×k]→L[ℝ] F)
  | 0 => Module.Finite.equiv (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearEquiv
  | k + 1 => by
    have _ : FiniteDimensional ℝ (E [×k]→L[ℝ] F) :=
      finiteDimensional_continuousMultilinearMap E F k
    have _ : FiniteDimensional ℝ (E →L[ℝ] (E [×k]→L[ℝ] F)) :=
      Module.Finite.of_injective (ContinuousLinearMap.coeLM ℝ) ContinuousLinearMap.coe_injective
    exact Module.Finite.equiv
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F).symm.toLinearEquiv

private lemma structureMapCLM_top_zero_on_compl
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Compacts E} (f : 𝓓_{K}(E, F)) (k : ℕ) {x : E} (hx : x ∈ (K : Set E)ᶜ) :
    ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k f x = 0 := by
  have h1 : (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k f : E → E [×k]→L[ℝ] F) =
      iteratedFDeriv ℝ k f := ContDiffMapSupportedIn.structureMapCLM_top_apply ℝ f
  rw [congrFun h1 x]
  exact f.iteratedFDeriv_zero_on_compl hx

private lemma isCompact_closure_structureMapCLM
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Compacts E} {B : Set 𝓓_{K}(E, F)} (hB : IsVonNBounded ℝ B) (k : ℕ) :
    IsCompact (closure (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k '' B)) := by
  let Ek := E [×k]→L[ℝ] F
  let Ek1 := E [×k + 1]→L[ℝ] F
  have _ : FiniteDimensional ℝ Ek := finiteDimensional_continuousMultilinearMap E F k
  have _ : FiniteDimensional ℝ Ek1 := finiteDimensional_continuousMultilinearMap E F (k + 1)
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact
  have hbdd :=
    (ContDiffMapSupportedIn.withSeminorms ℝ E F ⊤ K).isVonNBounded_iff_seminorm_bddAbove.mp hB
  obtain ⟨M₀, hM₀⟩ := hbdd k
  obtain ⟨M₁, hM₁⟩ := hbdd (k + 1)
  let Mk := max M₀ 0
  let Mk1 := max M₁ 0
  let Zk : Set (E →ᵇ Ek) := {g : E →ᵇ Ek | EqOn g 0 (K : Set E)ᶜ}
  have hZk_closed : IsClosed Zk := by
    have hZk_eq : Zk = ⋂ x ∈ (K : Set E)ᶜ, (fun g : E →ᵇ Ek ↦ g x) ⁻¹' {0} := by
      ext g; simp [Zk, EqOn]
    rw [hZk_eq]
    exact isClosed_biInter fun x _ ↦
      isClosed_singleton.preimage (BoundedContinuousFunction.lipschitz_eval_const x).continuous
  let res : Zk → (K →ᵇ Ek) := fun g ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x ↦ g.1 x.1, (g.1 : E →ᵇ Ek).continuous.comp continuous_subtype_val⟩
  have hres_iso : Isometry res := by
    refine Isometry.of_dist_eq fun g₁ g₂ ↦ le_antisymm ?_ ?_
    · rw [BoundedContinuousFunction.dist_le dist_nonneg]
      rintro ⟨x, hx⟩
      exact BoundedContinuousFunction.dist_coe_le_dist x
    · change dist g₁.1 g₂.1 ≤ dist (res g₁) (res g₂)
      rw [BoundedContinuousFunction.dist_le dist_nonneg]
      intro x
      by_cases hx : x ∈ (K : Set E)
      · exact BoundedContinuousFunction.dist_coe_le_dist (f := res g₁) (g := res g₂) ⟨x, hx⟩
      · have hx1 : (g₁.1 : E → Ek) x = 0 := g₁.2 hx
        have hx2 : (g₂.1 : E → Ek) x = 0 := g₂.2 hx
        rw [hx1, hx2, dist_self]
        exact dist_nonneg
  have _ : CompleteSpace Zk := hZk_closed.completeSpace_coe
  have hres_emb : Topology.IsClosedEmbedding res := hres_iso.isClosedEmbedding
  let Ak : Set (K →ᵇ Ek) :=
    (fun f : 𝓓_{K}(E, F) ↦
      res ⟨ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k f,
        fun _ hx ↦ structureMapCLM_top_zero_on_compl f k hx⟩) '' B
  have hAk_compact : IsCompact (closure Ak) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : Ek) Mk)
      (isCompact_closedBall 0 Mk) Ak ?_ ?_
    · rintro h ⟨x, hxK⟩ ⟨f, hfB, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k f : E → Ek) =
          iteratedFDeriv ℝ k f := ContDiffMapSupportedIn.structureMapCLM_top_apply ℝ f
      change ‖ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k f x‖ ≤ Mk
      rw [congrFun h1 x]
      have hle : N[ℝ]_{K, k} f ≤ M₀ := hM₀ ⟨f, hfB, rfl⟩
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
        (hle.trans (le_max_left _ _))
    · have htend : Filter.Tendsto (fun r : ℝ ↦ Mk1 * r) (nhds 0) (nhds 0) := by
        simpa [mul_zero] using
          (tendsto_const_nhds (x := Mk1)).mul (Filter.tendsto_id (x := nhds (0 : ℝ)))
      refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ Mk1 * r) htend _ ?_
      rintro ⟨x, hxK⟩ ⟨y, hyK⟩ ⟨h, f, hfB, rfl⟩
      have h1 : (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k f : E → Ek) =
          iteratedFDeriv ℝ k f := ContDiffMapSupportedIn.structureMapCLM_top_apply ℝ f
      change dist (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k f x)
        (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k f y) ≤ Mk1 * dist x y
      rw [congrFun h1 x, congrFun h1 y, dist_eq_norm, dist_eq_norm]
      have hdiff : ∀ z ∈ (Set.univ : Set E), DifferentiableAt ℝ (iteratedFDeriv ℝ k f) z :=
        fun z _ ↦ (f.contDiff.differentiable_iteratedFDeriv (mod_cast WithTop.coe_lt_top k)) z
      have hbound : ∀ z ∈ (Set.univ : Set E), ‖fderiv ℝ (iteratedFDeriv ℝ k f) z‖ ≤ Mk1 := by
        intro z _
        rw [norm_fderiv_iteratedFDeriv]
        have hle : N[ℝ]_{K, k + 1} f ≤ M₁ := hM₁ ⟨f, hfB, rfl⟩
        exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
          (hle.trans (le_max_left _ _))
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbound trivial trivial
  set Ck : Set (E →ᵇ Ek) := closure (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k '' B)
  have hB_sub : ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k '' B ⊆ Zk := by
    rintro _ ⟨f, _, rfl⟩ _ hx
    exact structureMapCLM_top_zero_on_compl f k hx
  have hCk_sub : Ck ⊆ Zk := closure_minimal hB_sub hZk_closed
  let CkZ : Set Zk := Subtype.val ⁻¹' Ck
  have hCkZ_closed : IsClosed CkZ := isClosed_closure.preimage continuous_subtype_val
  have himg_closed : IsClosed (res '' CkZ) := hres_emb.isClosedMap _ hCkZ_closed
  have himg_sub : res '' CkZ ⊆ closure Ak := by
    rintro _ ⟨g, hg, rfl⟩
    have hB_img : (Subtype.val : Zk → E →ᵇ Ek) ''
        ((Subtype.val : Zk → E →ᵇ Ek) ⁻¹'
          (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k '' B)) =
        ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k '' B :=
      Set.image_preimage_eq_iff.2 (hB_sub.trans (by simp))
    have hg_img : (g : E →ᵇ Ek) ∈ closure ((Subtype.val : Zk → E →ᵇ Ek) ''
        ((Subtype.val : Zk → E →ᵇ Ek) ⁻¹'
          (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k '' B))) := by
      rw [hB_img]; exact hg
    have hg_cl : g ∈ closure ((Subtype.val : Zk → E →ᵇ Ek) ⁻¹'
        (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k '' B)) := by
      rwa [(Topology.IsClosedEmbedding.subtypeVal
        hZk_closed).isEmbedding.closure_eq_preimage_closure_image]
    have himg_sub' : res g ∈ closure (res '' ((Subtype.val : Zk → E →ᵇ Ek) ⁻¹'
        (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k '' B))) :=
      image_closure_subset_closure_image hres_iso.continuous ⟨g, hg_cl, rfl⟩
    refine closure_mono ?_ himg_sub'
    rintro _ ⟨u, ⟨f, hfB, huf⟩, rfl⟩
    refine ⟨f, hfB, ?_⟩
    exact congrArg res (Subtype.ext huf)
  have hCkZ_compact : IsCompact CkZ :=
    hres_emb.isEmbedding.isCompact_iff.mpr (hAk_compact.of_isClosed_subset himg_closed himg_sub)
  have hCk_eq : Ck = Subtype.val '' CkZ :=
    (Set.image_preimage_eq_iff.2 (hCk_sub.trans (by simp))).symm
  rw [hCk_eq]
  exact hCkZ_compact.image continuous_subtype_val

/-- Every fixed-compact Fréchet test-function space `𝓓_{K}(E, F)` between finite-dimensional
real normed spaces is semi-Montel over any `RCLike` scalar field `𝕜`. -/
instance instSemiMontelSpace_contDiffMapSupportedIn
    {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    [FiniteDimensional ℝ F] {K : Compacts E} :
    SemiMontelSpace 𝕜 𝓓_{K}(E, F) := by
  let _ : SemiMontelSpace ℝ 𝓓_{K}(E, F) := ⟨fun {B} hB ↦ by
    let ι := ContinuousLinearMap.pi
      (ContDiffMapSupportedIn.structureMapCLM ℝ (⊤ : ℕ∞) (E := E) (F := F) (K := K))
    have hemb : Topology.IsClosedEmbedding ι :=
      (ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM ℝ).isClosedEmbedding
    have himg_closed : IsClosed (ι '' closure B) := hemb.isClosedMap _ isClosed_closure
    have himg_sub : ι '' closure B ⊆
        Set.pi Set.univ fun k ↦ closure (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k '' B) := by
      rintro _ ⟨f, hf, rfl⟩ k _
      exact image_closure_subset_closure_image
        (ContDiffMapSupportedIn.structureMapCLM ℝ (⊤ : ℕ∞) k).continuous ⟨f, hf, rfl⟩
    have hprod_comp : IsCompact (Set.pi Set.univ fun k ↦
        closure (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k '' B)) :=
      isCompact_univ_pi fun k ↦ isCompact_closure_structureMapCLM hB k
    exact hemb.isEmbedding.isCompact_iff.mpr
      (hprod_comp.of_isClosed_subset himg_closed himg_sub)⟩
  exact SemiMontelSpace.of_real

/-- Scalar tower `IsScalarTower R S 𝓓^{n}_{K}(E, F)` on `ContDiffMapSupportedIn`. -/
instance instIsScalarTower_contDiffMapSupportedIn
    {R S E F : Type*} [Semiring R] [Semiring S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Module R F] [Module S F]
    [SMulCommClass ℝ R F] [SMulCommClass ℝ S F] [ContinuousConstSMul R F]
    [ContinuousConstSMul S F] [SMul R S] [IsScalarTower R S F]
    {n : ℕ∞} {K : Compacts E} :
    IsScalarTower R S 𝓓^{n}_{K}(E, F) :=
  FunLike.isScalarTower

/-- A finite product of barrelled topological additive groups is barrelled. -/
instance (priority := 100) instBarrelledSpace_pi_finite
    {𝕜 ι : Type*} [NormedField 𝕜] [Finite ι] {X : ι → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module 𝕜 (X i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalAddGroup (X i)]
    [∀ i, BarrelledSpace 𝕜 (X i)] :
    BarrelledSpace 𝕜 (∀ i, X i) := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨fun q hq ↦ ?_⟩
  have hq_comp : ∀ i, Continuous (q.comp (LinearMap.single 𝕜 X i)) := fun i ↦
    Seminorm.continuous_of_lowerSemicontinuous _ (hq.comp (continuous_single i))
  let S : Seminorm 𝕜 (∀ i, X i) :=
    Finset.univ.sup fun i : ι ↦
      ((Fintype.card ι : _root_.NNReal) •
        (q.comp (LinearMap.single 𝕜 X i)).comp (LinearMap.proj i))
  have hS_cont : Continuous S :=
    Seminorm.continuous_finsetSup fun i _ ↦
      ((hq_comp i).comp (continuous_apply i)).const_smul (Fintype.card ι : _root_.NNReal)
  refine Seminorm.continuous_of_le hS_cont fun x ↦ ?_
  have hdecomp : x = ∑ i : ι, LinearMap.single 𝕜 X i (x i) := by ext j; simp
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      (Fintype.card ι : ℝ) * q (LinearMap.single 𝕜 X i (x i)) ≤ S x := fun i hi ↦ by
    simpa [S, NNReal.smul_def, smul_eq_mul] using (Seminorm.le_finset_sup_apply (s := Finset.univ)
      (p := fun j : ι ↦
        ((Fintype.card ι : _root_.NNReal) •
          (q.comp (LinearMap.single 𝕜 X j)).comp (LinearMap.proj j)))
      hi (x := x))
  have hsum_le : ∀ s : Finset ι,
      q (∑ i ∈ s, LinearMap.single 𝕜 X i (x i)) ≤ ∑ i ∈ s, q (LinearMap.single 𝕜 X i (x i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add q _ _).trans (add_le_add_right ih _)
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hmul : (Fintype.card ι : ℝ) * q x ≤ (Fintype.card ι : ℝ) * S x := by
      calc (Fintype.card ι : ℝ) * q x
          = (Fintype.card ι : ℝ) * q (∑ i : ι, LinearMap.single 𝕜 X i (x i)) := by
            rw [← hdecomp]
        _ ≤ (Fintype.card ι : ℝ) * ∑ i : ι, q (LinearMap.single 𝕜 X i (x i)) :=
            mul_le_mul_of_nonneg_left (hsum_le Finset.univ) hcard.le
        _ = ∑ i : ι, (Fintype.card ι : ℝ) * q (LinearMap.single 𝕜 X i (x i)) := by
            rw [Finset.mul_sum]
        _ ≤ ∑ _i : ι, S x := Finset.sum_le_sum hterm
        _ = (Fintype.card ι : ℝ) * S x := by simp
    exact le_of_mul_le_mul_left hmul hcard
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hx0 : x = 0 := by rw [hdecomp, hne, Finset.sum_empty]
    rw [hx0, map_zero, map_zero]

/-- Any product of semi-Montel spaces is semi-Montel. -/
instance (priority := 100) instSemiMontelSpace_pi
    {𝕜 ι : Type*} [NormedField 𝕜] {X : ι → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module 𝕜 (X i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, SemiMontelSpace 𝕜 (X i)] :
    SemiMontelSpace 𝕜 (∀ i, X i) where
  isCompact_closure_of_isVonNBounded {B} hB := by
    rw [Bornology.isVonNBounded_pi_iff] at hB
    have hprod : IsCompact (Set.pi Set.univ fun i ↦ closure (Function.eval i '' B)) :=
      isCompact_univ_pi fun i ↦ SemiMontelSpace.isCompact_closure_of_isVonNBounded (hB i)
    have hclosed : IsClosed (Set.pi Set.univ fun i ↦ closure (Function.eval i '' B)) :=
      isClosed_set_pi fun i _ ↦ isClosed_closure
    have hsub : closure B ⊆ Set.pi Set.univ fun i ↦ closure (Function.eval i '' B) :=
      closure_minimal (fun x hx i _ ↦ subset_closure ⟨x, hx, rfl⟩) hclosed
    exact hprod.of_isClosed_subset isClosed_closure hsub

/-- `ContDiffMapSupportedIn.monoCLM` is a topological embedding when `n₁ = n₂` and `K₁ ≤ K₂`. -/
theorem isEmbedding_monoCLM
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    {n₁ n₂ : ℕ∞} {K₁ K₂ : Compacts E} (hn : n₁ = n₂) (hK : K₁ ≤ K₂) :
    Topology.IsEmbedding
      (ContDiffMapSupportedIn.monoCLM 𝕜 (E := E) (F := F) (n₁ := n₁) (n₂ := n₂)
        (K₁ := K₁) (K₂ := K₂)) := by
  let g := ContDiffMapSupportedIn.monoCLM 𝕜 (E := E) (F := F) (n₁ := n₁) (n₂ := n₂)
    (K₁ := K₁) (K₂ := K₂)
  have hinj : Function.Injective g := fun f₁ f₂ h ↦ by
    ext x
    have hx := congrFun (congrArg (fun f : 𝓓^{n₂}_{K₂}(E, F) ↦ (f : E → F)) h) x
    simpa [g, ContDiffMapSupportedIn.monoCLM_apply, hn, hK] using hx
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 g.continuous) ?_⟩, hinj⟩
  rw [← @continuous_id_iff_le]
  have hwith : @WithSeminorms 𝕜 𝓓^{n₁}_{K₁}(E, F) ℕ _ _ _
      (fun i ↦ (ContDiffMapSupportedIn.seminorm 𝕜 E F n₂ K₂ i).comp g.toLinearMap)
      ((inferInstance : TopologicalSpace 𝓓^{n₂}_{K₂}(E, F)).induced g) :=
    LinearMap.withSeminorms_induced (ContDiffMapSupportedIn.withSeminorms 𝕜 E F n₂ K₂)
      g.toLinearMap
  exact WithSeminorms.continuous_of_isBounded hwith
    (ContDiffMapSupportedIn.withSeminorms 𝕜 E F n₁ K₁) LinearMap.id fun i ↦ ⟨{i}, 1, fun f ↦ by
      change N[𝕜]_{K₁, n₁, i} f ≤ 1 * (Finset.sup {i} fun j ↦
        (ContDiffMapSupportedIn.seminorm 𝕜 E F n₂ K₂ j).comp g.toLinearMap) f
      simp only [Finset.sup_singleton, Seminorm.comp_apply, one_mul]
      exact (ContDiffMapSupportedIn.seminorm_monoLM_eq 𝕜 hn hK f).ge⟩

end NumberTheory.HeckeAnalytic
