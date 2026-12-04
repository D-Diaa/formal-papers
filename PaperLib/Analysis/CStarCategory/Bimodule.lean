module

public import PaperLib.Analysis.CStarCategory.Compact

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

/-!
# Strong-$*$ Topology, Right Hilbert Bimodules, Idealizers, and Compact Multipliers

Develops the strong-$*$ topology on adjointable operators over a $C^*$-category `A`, its coincidence
on norm-bounded subsets with the `kHilbIdeal`-relative topology, right Hilbert bimodules and
non-degeneracy, unique extension from $C^*$-ideals, `A.multiplier ≃ᵤ idealizerSubcategory F hF`,
`A.kHilbCategory.multiplier ≃ᵤ A.hilbCategory`, and bimodule non-degeneracy disambiguation.

## Main declarations

* `AdjointableOp.strongTopology`, `AdjointableOp.TendstoStrong`,
  `AdjointableOp.tendstoStrong_iff_tendstoRelative_of_bdd`,
  `AdjointableOp.induced_strongTopology_eq_relativeTopology_of_isBounded`,
  `CStarFunctor.IsStrongContinuousOnBounded`
* `CStarCategory.RightHilbertBimodule`, `CStarFunctor.bimoduleActionSpan`,
  `CStarFunctor.IsNonDegenerateBimodule`, `CStarCategory.kHilbIncl_isNonDegenerateBimodule`,
  `CStarFunctor.isNonDegenerateBimodule_iff_tendsto_approxUnit`,
  `CStarFunctor.isNonDegenerateBimodule_iff_tendstoStrong_approxUnit`
* `CStarFunctor.extendFromIdealToHilb`, `CStarFunctor.extendFromIdealToHilb_unique`,
  `CStarFunctor.extendFromIdealToHilb_isFaithful`, `CStarCategory.idealizerSubcategory`,
  `CStarFunctor.multiplierEquivIdealizer`
* `CStarCategory.hilbToMultiplierKHilb`, `CStarCategory.multiplierKHilbToHilb`,
  `CStarCategory.multiplierKHilbEquiv`,
  `CStarFunctor.isNonDegenerateBimodule_iff_isNonDegenerate_multiplierKHilb`
* Witnesses: `isStrongContinuousOnBounded_id_complex`,
  `not_isStrongContinuousOnBounded_yoneda_zeroAtInfty_nat`,
  `kHilbIncl_isNonDegenerateBimodule_complex`, `not_isNonDegenerateBimodule_zeroFunctor_complex`
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃

open Filter Topology

/-! ### Strong-$*$ topology and coincidence with the compact-relative topology -/

namespace CStarCategory
namespace AdjointableOp

section StrongTopology
variable {A : CStarCategory.{u, v}} {E F : RightHilbertModule A}

/-- The strong-$*$ topology on `AdjointableOp E F`, induced by pointwise evaluation of both
`T ↦ T.app x e` and `T ↦ T.adj x f` (`\label{strongtopdefn}`,
`\label{lem:csc-strong-star-topology}`). -/
@[instance_reducible]
noncomputable def strongTopology (E F : RightHilbertModule A) :
    TopologicalSpace (AdjointableOp E F) :=
  (⨅ (x : A.Obj) (e : E.carrier x),
    TopologicalSpace.induced (fun T : AdjointableOp E F ↦ T.app x e) inferInstance) ⊓
  (⨅ (x : A.Obj) (f : F.carrier x),
    TopologicalSpace.induced (fun T : AdjointableOp E F ↦ T.adj x f) inferInstance)
lemma strongTopology_def (E F : RightHilbertModule A) : strongTopology E F =
    (⨅ (x : A.Obj) (e : E.carrier x),
      TopologicalSpace.induced (fun T : AdjointableOp E F ↦ T.app x e) inferInstance) ⊓
    (⨅ (x : A.Obj) (f : F.carrier x),
      TopologicalSpace.induced (fun T : AdjointableOp E F ↦ T.adj x f) inferInstance) := rfl

/-- Strong-$*$ convergence of a net/filter of adjointable operators (`\label{strongtopdefn}`). -/
def TendstoStrong {ι : Type*} (T : ι → AdjointableOp E F) (l : Filter ι)
    (T₀ : AdjointableOp E F) : Prop :=
  (∀ (x : A.Obj) (e : E.carrier x), Tendsto (fun i ↦ (T i).app x e) l (𝓝 (T₀.app x e))) ∧
  (∀ (x : A.Obj) (f : F.carrier x), Tendsto (fun i ↦ (T i).adj x f) l (𝓝 (T₀.adj x f)))
lemma tendstoStrong_def {ι : Type*} (T : ι → AdjointableOp E F) (l : Filter ι)
    (T₀ : AdjointableOp E F) : TendstoStrong T l T₀ =
    ((∀ x (e : E.carrier x), Tendsto (fun i ↦ (T i).app x e) l (𝓝 (T₀.app x e))) ∧
     (∀ x (f : F.carrier x), Tendsto (fun i ↦ (T i).adj x f) l (𝓝 (T₀.adj x f)))) := rfl
@[simp, grind =] lemma tendstoStrong_iff {ι : Type*} (T : ι → AdjointableOp E F) (l : Filter ι)
    (T₀ : AdjointableOp E F) : TendstoStrong T l T₀ ↔
    (∀ x (e : E.carrier x), Tendsto (fun i ↦ (T i).app x e) l (𝓝 (T₀.app x e))) ∧
    (∀ x (f : F.carrier x), Tendsto (fun i ↦ (T i).adj x f) l (𝓝 (T₀.adj x f))) := Iff.rfl

/-- Convergence in `strongTopology E F` is equivalent to `TendstoStrong`. -/
theorem tendsto_strongTopology_iff {ι : Type*} {T : ι → AdjointableOp E F} {l : Filter ι}
    {T₀ : AdjointableOp E F} :
    Tendsto T l (@nhds _ (strongTopology E F) T₀) ↔ TendstoStrong T l T₀ := by
  let t₁ : TopologicalSpace (AdjointableOp E F) :=
    ⨅ (x : A.Obj) (e : E.carrier x),
      TopologicalSpace.induced (fun T : AdjointableOp E F ↦ T.app x e) inferInstance
  let t₂ : TopologicalSpace (AdjointableOp E F) :=
    ⨅ (x : A.Obj) (f : F.carrier x),
      TopologicalSpace.induced (fun T : AdjointableOp E F ↦ T.adj x f) inferInstance
  change Tendsto T l (@nhds _ (t₁ ⊓ t₂) T₀) ↔ TendstoStrong T l T₀
  rw [nhds_inf (t₁ := t₁) (t₂ := t₂), Filter.tendsto_inf]
  simp only [t₁, t₂, nhds_iInf, nhds_induced, Filter.tendsto_iInf, Filter.tendsto_comap_iff,
    Function.comp_def, tendstoStrong_iff]

/-- The operator-norm topology on `AdjointableOp E F` is finer than `strongTopology E F`. -/
theorem norm_le_strongTopology (E F : RightHilbertModule A) :
    (inferInstance : TopologicalSpace (AdjointableOp E F)) ≤ strongTopology E F := by
  have hcont : ∀ (D₁ D₂ : RightHilbertModule A) (x : A.Obj) (d : D₁.carrier x),
      Continuous (fun T : AdjointableOp D₁ D₂ ↦ T.app x d) := fun D₁ D₂ x d ↦
    (LinearMap.mkContinuous
      ({ toFun := fun T : AdjointableOp D₁ D₂ ↦ T.app x d
         map_add' := fun S T ↦ by rw [AdjointableOp.add_app]; rfl
         map_smul' := fun c T ↦ by rw [AdjointableOp.smul_app]; rfl } :
        AdjointableOp D₁ D₂ →ₗ[ℂ] D₂.carrier x) ‖d‖ fun T ↦ by
          change ‖T.app x d‖ ≤ ‖d‖ * ‖T‖
          exact (T.le_opNorm d).trans_eq (mul_comm _ _)).continuous
  have hsymm : Continuous (AdjointableOp.symm : AdjointableOp E F → AdjointableOp F E) :=
    (Isometry.of_dist_eq fun S T ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      change ‖A.hilbCategory.starHom S - A.hilbCategory.starHom T‖ = ‖S - T‖
      rw [← A.hilbCategory.starHom_sub, A.hilbCategory.norm_starHom]).continuous
  exact le_inf (le_iInf fun x ↦ le_iInf fun e ↦ (hcont E F x e).le_induced)
    (le_iInf fun x ↦ le_iInf fun f ↦
      (((hcont F E x f).comp hsymm).congr fun T ↦ by simp).le_induced)
theorem tendstoStrong_of_norm {ι : Type*} {T : ι → AdjointableOp E F} {l : Filter ι}
    {T₀ : AdjointableOp E F} (h : Tendsto T l (𝓝 T₀)) : TendstoStrong T l T₀ :=
  tendsto_strongTopology_iff.mp (h.mono_right (nhds_mono (norm_le_strongTopology E F)))
theorem tendstoStrong_symm_iff {ι : Type*} {T : ι → AdjointableOp E F} {l : Filter ι}
    {T₀ : AdjointableOp E F} :
    TendstoStrong (fun i ↦ (T i).symm) l T₀.symm ↔ TendstoStrong T l T₀ := by
  simp only [tendstoStrong_iff, symm_app, symm_adj, and_comm]

/-- Any approximate unit in `A.kHilbCategory.Hom E E` converges to `AdjointableOp.id E` in the
strong-$*$ topology (`\label{lem:csc-strong-star-topology}`(i)). -/
theorem tendstoStrong_of_approxUnit_compact {l : Filter (A.kHilbCategory.Hom E E)}
    (hl : l.IsApproximateUnit) :
    TendstoStrong (fun U : A.kHilbCategory.Hom E E ↦ U.1) l (AdjointableOp.id E) :=
  ⟨fun x e ↦ by simpa using tendsto_app_of_approxUnit_compact hl x e,
   fun x e ↦ by simpa using tendsto_adj_of_approxUnit_compact hl x e⟩
private lemma tendsto_comp_compact_of_tendstoStrong_zero {ι : Type*} {l : Filter ι}
    {S : ι → AdjointableOp E F} (hbdd : ∃ K : ℝ, ∀ᶠ i in l, ‖S i‖ ≤ K)
    (hstrong : ∀ (x : A.Obj) (e : E.carrier x), Tendsto (fun i ↦ (S i).app x e) l (𝓝 0))
    (D : RightHilbertModule A) (K : AdjointableOp D E) (hK : K.IsCompact) :
    Tendsto (fun i ↦ (S i).comp K) l (𝓝 0) := by
  let L : ι → (↥(compactSubmodule D E) →L[ℂ] AdjointableOp D F) := fun i ↦
    LinearMap.mkContinuous
      { toFun := fun T : compactSubmodule D E ↦ (S i).comp T.1
        map_add' := fun T₁ T₂ ↦ A.hilbCategory.comp_add (S i) T₁.1 T₂.1
        map_smul' := fun c T ↦ A.hilbCategory.comp_smul c (S i) T.1 }
      ‖S i‖ fun T ↦ A.hilbCategory.norm_comp_le (S i) T.1
  obtain ⟨M, hM⟩ := hbdd
  refine CStarCategory.tendsto_zero_of_dense_of_bdd
    (dense_finiteRankSubmodule_in_compactSubmodule D E) L ⟨max M 0, hM.mono fun i hi ↦
      (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans (hi.trans (le_max_left M 0))⟩
    ?_ ⟨K, hK⟩
  rintro _ ⟨⟨T, hT⟩, rfl⟩; change Tendsto (fun i ↦ (S i).comp T) l (𝓝 0)
  refine Submodule.span_induction ?_
    (tendsto_const_nhds.congr fun i ↦ by simp [← hilbCategory_comp])
    (fun U V _ _ hU hV ↦ by
      simpa only [add_zero, ← hilbCategory_comp] using
        (hU.add hV).congr fun i ↦ (A.hilbCategory.comp_add (S i) U V).symm)
    (fun c U _ hU ↦ by
      simpa only [smul_zero, ← hilbCategory_comp] using
        (hU.const_smul c).congr fun i ↦ (A.hilbCategory.comp_smul c (S i) U).symm) hT
  rintro _ ⟨x, e, d, rfl⟩; rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (by simpa only [norm_zero, zero_mul] using ((hstrong x e).norm.mul_const ‖d‖))
  rw [comp_rankOne]; exact norm_rankOne_le ((S i).app x e) d
private lemma tendsto_app_of_tendstoRelative_zero {ι : Type*} {l : Filter ι}
    {S : ι → AdjointableOp E F} (hbdd : ∃ K : ℝ, ∀ᶠ i in l, ‖S i‖ ≤ K)
    (hrel : ∀ K : AdjointableOp E E, K.IsCompact → Tendsto (fun i ↦ (S i).comp K) l (𝓝 0))
    (x : A.Obj) (e : E.carrier x) : Tendsto (fun i ↦ (S i).app x e) l (𝓝 0) := by
  let L := fun i ↦ (S i).app x; obtain ⟨M, hM⟩ := hbdd
  let D : Submodule ℂ (E.carrier x) := Submodule.span ℂ
    { z : E.carrier x | ∃ e₁ e₂ e₃ : E.carrier x, z = E.act e₁ (E.inner e₂ e₃) }
  have hdense : Dense (D : Set (E.carrier x)) := fun v ↦ by
    change v ∈ (D.topologicalClosure : Set (E.carrier x))
    rw [E.toLargeRightHilbertModule.dense_span_act_inner x]; trivial
  refine CStarCategory.tendsto_zero_of_dense_of_bdd hdense L
    ⟨M, hM.mono fun i hi ↦ ((S i).norm_app_le x).trans hi⟩ (fun d hd ↦ ?_) e
  refine Submodule.span_induction ?_ (tendsto_const_nhds.congr fun i ↦ (map_zero (L i)).symm)
    (fun a b _ _ ha hb ↦ by simpa [map_add] using ha.add hb)
    (fun c a _ ha ↦ by simpa [map_smul] using ha.const_smul c) hd
  rintro _ ⟨e₁, e₂, e₃, rfl⟩; rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (by simpa only [zero_mul] using ((tendsto_zero_iff_norm_tendsto_zero.mp
      (hrel (rankOne e₁ e₂) (rankOne_mem_compactSubmodule e₁ e₂))).mul_const ‖e₃‖))
  simpa only [comp_app, rankOne_app] using ((S i).comp (rankOne e₁ e₂)).le_opNorm e₃

/-- On eventually norm-bounded nets, strong-$*$ convergence coincides with convergence in the
`A.kHilbIdeal`-relative topology (`\label{2topologies}`,
`\label{lem:csc-strong-star-topology}`(ii)). -/
theorem tendstoStrong_iff_tendstoRelative_of_bdd {ι : Type*} {T : ι → AdjointableOp E F}
    {l : Filter ι} {T₀ : AdjointableOp E F}
    (hbdd : ∃ K : ℝ, ∀ᶠ i in l, ‖T i‖ ≤ K) :
    TendstoStrong T l T₀ ↔ Tendsto T l (@nhds _ (A.kHilbIdeal.relativeTopology E F) T₀) := by
  let S : ι → AdjointableOp E F := fun i ↦ T i - T₀; obtain ⟨K, hK⟩ := hbdd
  have hSbdd : ∃ M : ℝ, ∀ᶠ i in l, ‖S i‖ ≤ M :=
    ⟨K + ‖T₀‖, hK.mono fun i hi ↦ (norm_sub_le (T i) T₀).trans (add_le_add hi le_rfl)⟩
  have hSbdd_s : ∃ M : ℝ, ∀ᶠ i in l, ‖(S i).symm‖ ≤ M :=
    let ⟨M, hM⟩ := hSbdd; ⟨M, hM.mono fun _ hi ↦ by simpa using hi⟩
  have hnorm_adj : ∀ {D₁ D₂ D₃ : RightHilbertModule A} (U : AdjointableOp D₂ D₃)
      (V : AdjointableOp D₁ D₂), ‖U.comp V‖ = ‖V.symm.comp U.symm‖ := fun U V ↦ by
    rw [← norm_symm (U.comp V)]; exact congrArg norm (A.hilbCategory.starHom_comp U V)
  rw [A.kHilbIdeal.tendsto_relativeTopology_iff, tendstoStrong_iff]; constructor
  · rintro ⟨happ, hadj⟩; refine ⟨fun D K ↦ ?_, fun G K ↦ ?_⟩
    · rw [← tendsto_sub_nhds_zero_iff]
      exact (tendsto_comp_compact_of_tendstoStrong_zero hSbdd (fun x e ↦ by
        simpa [S, tendsto_sub_nhds_zero_iff] using happ x e) D K.1 K.2).congr
        fun i ↦ A.hilbCategory.sub_comp (T i) T₀ K.1
    · rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
      exact (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_comp_compact_of_tendstoStrong_zero
        hSbdd_s (fun x f ↦ by simpa [S, tendsto_sub_nhds_zero_iff] using hadj x f) G K.1.symm
        (IsCompact.symm K.2))).congr fun i ↦ (hnorm_adj K.1 (S i)).symm.trans
          (congrArg norm (A.hilbCategory.comp_sub K.1 (T i) T₀))
  · rintro ⟨hright, hleft⟩; refine ⟨fun x e ↦ ?_, fun x f ↦ ?_⟩
    · rw [← tendsto_sub_nhds_zero_iff]
      exact (tendsto_app_of_tendstoRelative_zero hSbdd (fun K hK ↦
        (tendsto_sub_nhds_zero_iff.mpr (hright E ⟨K, hK⟩)).congr fun i ↦
          (A.hilbCategory.sub_comp (T i) T₀ K).symm) x e).congr fun i ↦ by simp [S]
    · rw [← tendsto_sub_nhds_zero_iff]
      exact (tendsto_app_of_tendstoRelative_zero hSbdd_s (fun K hK ↦
        tendsto_zero_iff_norm_tendsto_zero.mpr <| (tendsto_zero_iff_norm_tendsto_zero.mp
          (tendsto_sub_nhds_zero_iff.mpr
            (hleft F ⟨K.symm, IsCompact.symm hK⟩))).congr fun i ↦ by
          rw [show A.hilbCategory.comp K.symm (T i) - A.hilbCategory.comp K.symm T₀ =
            K.symm.comp (S i) from (A.hilbCategory.comp_sub K.symm (T i) T₀).symm,
            hnorm_adj K.symm (S i), AdjointableOp.symm_symm]) x f).congr fun i ↦ by simp [S]

/-- On any norm-bounded subset `s ⊆ AdjointableOp E F`, the subspace topology induced by
`strongTopology E F` equals that induced by `A.kHilbIdeal.relativeTopology E F`
(`\label{2topologies}`). -/
theorem induced_strongTopology_eq_relativeTopology_of_isBounded
    (E F : RightHilbertModule A) {s : Set (AdjointableOp E F)} (hs : Bornology.IsBounded s) :
    TopologicalSpace.induced ((↑) : s → AdjointableOp E F) (strongTopology E F) =
      TopologicalSpace.induced ((↑) : s → AdjointableOp E F)
        (A.kHilbIdeal.relativeTopology E F) := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall (0 : AdjointableOp E F)
  refine TopologicalSpace.ext_nhds fun T ↦ Filter.ext fun U ↦ ?_
  rw [@nhds_induced _ _ (strongTopology E F),
    @nhds_induced _ _ (A.kHilbIdeal.relativeTopology E F)]
  have hbdd (l : Filter s) : ∃ K : ℝ, ∀ᶠ x : s in l, ‖(x : AdjointableOp E F)‖ ≤ K :=
    ⟨R, Eventually.of_forall fun x ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR x.2⟩
  exact ⟨fun hU ↦ (tendsto_iff_comap.mp (tendsto_strongTopology_iff.mpr
      ((tendstoStrong_iff_tendstoRelative_of_bdd (hbdd _)).mpr tendsto_comap))) hU,
    fun hU ↦ (tendsto_iff_comap.mp ((tendstoStrong_iff_tendstoRelative_of_bdd (hbdd _)).mp
      (tendsto_strongTopology_iff.mp tendsto_comap))) hU⟩

end StrongTopology
end AdjointableOp
end CStarCategory

/-! ### Strong-$*$ continuity on bounded subsets for $C^*$-functors between `Hilb` categories -/

namespace CStarFunctor
open CStarCategory
section StrongContinuity
variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}
variable {C : CStarCategory.{u₃, v₃}}

/-- A $C^*$-functor `G : A.hilbCategory → B.hilbCategory` is strongly continuous on norm-bounded
subsets if on every closed ball `Metric.closedBall 0 R`, `G.map` is continuous for `strongTopology`.
-/
def IsStrongContinuousOnBounded (G : CStarFunctor A.hilbCategory B.hilbCategory) : Prop :=
  ∀ (E F : RightHilbertModule A) (R : ℝ),
    @ContinuousOn (AdjointableOp E F) (AdjointableOp (G.obj E) (G.obj F))
      (AdjointableOp.strongTopology E F) (AdjointableOp.strongTopology (G.obj E) (G.obj F))
      (@G.map E F) (Metric.closedBall 0 R)
lemma isStrongContinuousOnBounded_def (G : CStarFunctor A.hilbCategory B.hilbCategory) :
    G.IsStrongContinuousOnBounded = ∀ (E F : RightHilbertModule A) (R : ℝ),
      @ContinuousOn (AdjointableOp E F) (AdjointableOp (G.obj E) (G.obj F))
        (AdjointableOp.strongTopology E F) (AdjointableOp.strongTopology (G.obj E) (G.obj F))
        (@G.map E F) (Metric.closedBall 0 R) := rfl
@[simp, grind =] lemma isStrongContinuousOnBounded_iff
    (G : CStarFunctor A.hilbCategory B.hilbCategory) : G.IsStrongContinuousOnBounded ↔
      ∀ (E F : RightHilbertModule A) (R : ℝ),
        @ContinuousOn (AdjointableOp E F) (AdjointableOp (G.obj E) (G.obj F))
          (AdjointableOp.strongTopology E F) (AdjointableOp.strongTopology (G.obj E) (G.obj F))
          (@G.map E F) (Metric.closedBall 0 R) := Iff.rfl
theorem isStrongContinuousOnBounded_id (A : CStarCategory.{u, v}) :
    (CStarFunctor.id A.hilbCategory).IsStrongContinuousOnBounded :=
  fun _ _ _ ↦ @continuousOn_id _ (AdjointableOp.strongTopology _ _) _
theorem IsStrongContinuousOnBounded.tendstoStrong
    {G : CStarFunctor A.hilbCategory B.hilbCategory} (hG : G.IsStrongContinuousOnBounded)
    {E F : RightHilbertModule A} {ι : Type*} {T : ι → AdjointableOp E F} {l : Filter ι}
    {T₀ : AdjointableOp E F} (hbdd : ∃ K : ℝ, ∀ᶠ i in l, ‖T i‖ ≤ K)
    (hT : AdjointableOp.TendstoStrong T l T₀) :
    AdjointableOp.TendstoStrong (fun i ↦ G.map (T i)) l (G.map T₀) := by
  obtain ⟨K, hK⟩ := hbdd
  refine AdjointableOp.tendsto_strongTopology_iff.mp <| Filter.Tendsto.comp
    (hG E F (max K ‖T₀‖) T₀ (by simp [Metric.mem_closedBall, dist_zero_right]))
    (tendsto_inf.mpr ⟨AdjointableOp.tendsto_strongTopology_iff.mpr hT, tendsto_principal.mpr <|
      hK.mono fun i hi ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hi.trans (le_max_left K ‖T₀‖)⟩)
theorem isStrongContinuousOnBounded_iff_tendstoStrong
    (G : CStarFunctor A.hilbCategory B.hilbCategory) : G.IsStrongContinuousOnBounded ↔
      ∀ (E F : RightHilbertModule A) (T : AdjointableOp E F → AdjointableOp E F)
        (l : Filter (AdjointableOp E F)) (T₀ : AdjointableOp E F),
        (∃ K : ℝ, ∀ᶠ i in l, ‖T i‖ ≤ K) → AdjointableOp.TendstoStrong T l T₀ →
        AdjointableOp.TendstoStrong (fun i ↦ G.map (T i)) l (G.map T₀) :=
  ⟨fun hG _ _ _ _ _ hbdd hT ↦ hG.tendstoStrong hbdd hT, fun h E F R T₀ _ ↦
    AdjointableOp.tendsto_strongTopology_iff.mpr (h E F _root_.id _ T₀ ⟨R,
      Filter.mem_inf_of_right (Filter.mem_principal.mpr fun S hS ↦
        show ‖S‖ ≤ R by simpa [Metric.mem_closedBall, dist_zero_right] using hS)⟩
      (AdjointableOp.tendsto_strongTopology_iff.mp (Filter.tendsto_inf_left tendsto_id)))⟩
theorem IsStrongContinuousOnBounded.comp {G : CStarFunctor B.hilbCategory C.hilbCategory}
    {F : CStarFunctor A.hilbCategory B.hilbCategory}
    (hG : G.IsStrongContinuousOnBounded) (hF : F.IsStrongContinuousOnBounded) :
    (G.comp F).IsStrongContinuousOnBounded :=
  (isStrongContinuousOnBounded_iff_tendstoStrong _).mpr fun _ _ _ _ _ ⟨K, hK⟩ hT ↦
    hG.tendstoStrong ⟨K, hK.mono fun _ hi ↦ (F.norm_map_le _).trans hi⟩
      (hF.tendstoStrong ⟨K, hK⟩ hT)

end StrongContinuity
end CStarFunctor

/-! ### Right Hilbert bimodules and non-degeneracy -/

namespace CStarCategory
/-- A right Hilbert `A`--`B` bimodule is a $C^*$-functor `A → B.hilbCategory`
(`\label{nondegenbimoddefn}`, `\label{def:csc-hilbert-bimodule}`). -/
abbrev RightHilbertBimodule (A : CStarCategory.{u₁, v₁}) (B : CStarCategory.{u₂, v₂}) :=
  CStarFunctor A B.hilbCategory
end CStarCategory

namespace CStarFunctor
open CStarCategory
section BimoduleNonDegeneracy
variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}

/-- The linear span of `⋃ y, { (F.map a).app z e | a : A.Hom y x, e : (F.obj y).carrier z }`
inside `(F.obj x).carrier z` (`\label{nondegenbimoddefn}`). -/
noncomputable def bimoduleActionSpan (F : CStarFunctor A B.hilbCategory)
    (x : A.Obj) (z : B.Obj) : Submodule ℂ ((F.obj x).carrier z) := Submodule.span ℂ
  { v : (F.obj x).carrier z | ∃ (y : A.Obj) (a : A.Hom y x) (e : (F.obj y).carrier z),
      (F.map a).app z e = v }
lemma bimoduleActionSpan_def (F : CStarFunctor A B.hilbCategory) (x : A.Obj) (z : B.Obj) :
    F.bimoduleActionSpan x z = Submodule.span ℂ
      { v : (F.obj x).carrier z | ∃ (y : A.Obj) (a : A.Hom y x) (e : (F.obj y).carrier z),
          (F.map a).app z e = v } := rfl
lemma app_mem_bimoduleActionSpan (F : CStarFunctor A B.hilbCategory) {y x : A.Obj}
    (a : A.Hom y x) (z : B.Obj) (e : (F.obj y).carrier z) :
    (F.map a).app z e ∈ F.bimoduleActionSpan x z := Submodule.subset_span ⟨y, a, e, rfl⟩

/-- A right Hilbert bimodule `F : CStarFunctor A B.hilbCategory` is non-degenerate if
`F.bimoduleActionSpan x z` is dense in `(F.obj x).carrier z` for all `x, z`
(`\label{nondegenbimoddefn}`, `\label{def:csc-hilbert-bimodule}`). -/
def IsNonDegenerateBimodule (F : CStarFunctor A B.hilbCategory) : Prop :=
  ∀ (x : A.Obj) (z : B.Obj), (F.bimoduleActionSpan x z).topologicalClosure = ⊤
lemma isNonDegenerateBimodule_def (F : CStarFunctor A B.hilbCategory) : F.IsNonDegenerateBimodule =
    ∀ (x : A.Obj) (z : B.Obj), (F.bimoduleActionSpan x z).topologicalClosure = ⊤ := rfl
@[simp, grind =] lemma isNonDegenerateBimodule_iff (F : CStarFunctor A B.hilbCategory) :
    F.IsNonDegenerateBimodule ↔
      ∀ (x : A.Obj) (z : B.Obj), (F.bimoduleActionSpan x z).topologicalClosure = ⊤ := Iff.rfl
lemma dense_bimoduleActionSpan_of_isNonDegenerateBimodule {F : CStarFunctor A B.hilbCategory}
    (hF : F.IsNonDegenerateBimodule) (x : A.Obj) (z : B.Obj) :
    Dense (F.bimoduleActionSpan x z : Set ((F.obj x).carrier z)) := fun v ↦ by
  change v ∈ ((F.bimoduleActionSpan x z).topologicalClosure : Set ((F.obj x).carrier z))
  rw [hF x z]; trivial
lemma eq_of_eq_on_bimoduleActionSpan {F : CStarFunctor A B.hilbCategory}
    (hF : F.IsNonDegenerateBimodule) {W : Type*} [NormedAddCommGroup W]
    {x : A.Obj} {z : B.Obj} {f g : (F.obj x).carrier z → W} (hf : Continuous f)
    (hg : Continuous g)
    (hadd : ∀ u₁ u₂,
      f u₁ = g u₁ → f u₂ = g u₂ → f (u₁ + u₂) = g (u₁ + u₂))
    (hsmul : ∀ (r : ℂ) u, f u = g u → f (r • u) = g (r • u)) (hzero : f 0 = g 0)
    (hgen : ∀ (y : A.Obj) (a : A.Hom y x) (e : (F.obj y).carrier z),
      f ((F.map a).app z e) = g ((F.map a).app z e)) (v : (F.obj x).carrier z) : f v = g v :=
  congrFun (hf.ext_on (dense_bimoduleActionSpan_of_isNonDegenerateBimodule hF x z) hg fun _ hd ↦
    Submodule.span_induction (by rintro _ ⟨y, a, e, rfl⟩; exact hgen y a e)
      hzero (fun u₁ u₂ _ _ ↦ hadd u₁ u₂) (fun r u _ ↦ hsmul r u) hd) v

/-- A right Hilbert bimodule `F : A → B.hilbCategory` is non-degenerate if and only if for every
object `x : A.Obj` and bounded approximate unit `l` of `A.Hom x x`, `F(u) e → e`
(`\label{strongnondegenchar}`). -/
theorem isNonDegenerateBimodule_iff_tendsto_approxUnit (F : CStarFunctor A B.hilbCategory) :
    F.IsNonDegenerateBimodule ↔ ∀ (x : A.Obj) (l : Filter (A.Hom x x)),
      l.IsApproximateUnit → (∃ K : ℝ, ∀ᶠ u in l, ‖u‖ ≤ K) →
      ∀ (z : B.Obj) (e : (F.obj x).carrier z),
        Tendsto (fun u : A.Hom x x ↦ (F.map u).app z e) l (𝓝 e) := by
  constructor
  · intro hF x l hl ⟨K, hK⟩ z e
    let U := fun u : A.Hom x x ↦ (F.map u).app z
    refine tendsto_id_of_dense_of_bdd (dense_bimoduleActionSpan_of_isNonDegenerateBimodule hF x z)
      U ⟨K, hK.mono fun u hu ↦ ((F.map u).norm_app_le z).trans ((F.norm_map_le u).trans hu)⟩
      (fun d hd ↦ Submodule.span_induction ?_
        (tendsto_const_nhds.congr fun u ↦ (_root_.map_zero (U u)).symm)
        (fun _ _ _ _ ha hb ↦ by simpa [_root_.map_add] using ha.add hb)
        (fun c _ _ ha ↦ by simpa [_root_.map_smul] using ha.const_smul c) hd) e
    rintro _ ⟨y, a, e₀, rfl⟩
    let ev : A.Hom y x →L[ℂ] (F.obj x).carrier z := LinearMap.mkContinuous
      ({ toFun := fun b : A.Hom y x ↦ (F.map b).app z e₀,
         map_add' := fun b₁ b₂ ↦ by rw [F.map_add, AdjointableOp.add_app]; rfl,
         map_smul' := fun c b ↦ by
           change (F.map (c • b)).app z e₀ = c • (F.map b).app z e₀
           rw [F.map_smul, AdjointableOp.smul_app]; rfl } :
        A.Hom y x →ₗ[ℂ] (F.obj x).carrier z)
      ‖e₀‖ fun b ↦ ((F.map b).le_opNorm e₀).trans
        ((mul_le_mul_of_nonneg_right (F.norm_map_le b) (norm_nonneg _)).trans_eq (mul_comm _ _))
    exact ((ev.continuous.tendsto a).comp (A.tendsto_comp_approxUnit_left a hl)).congr fun u ↦ by
      change (F.map (A.comp u a)).app z e₀ = (F.map u).app z ((F.map a).app z e₀)
      rw [F.map_comp]; exact AdjointableOp.comp_app (F.map u) (F.map a) z e₀
  · intro h x z; refine Submodule.eq_top_iff'.mpr fun e ↦ ?_
    have hl := CStarAlgebra.increasingApproximateUnit (A.Hom x x)
    exact mem_closure_of_tendsto (h x _ hl.toIsApproximateUnit ⟨1, hl.eventually_norm⟩ z e)
      (Eventually.of_forall fun u ↦ F.app_mem_bimoduleActionSpan u z e)

/-- Strong-$*$ characterization of bimodule non-degeneracy (`\label{strongnondegenchar}`). -/
theorem isNonDegenerateBimodule_iff_tendstoStrong_approxUnit (F : CStarFunctor A B.hilbCategory) :
    F.IsNonDegenerateBimodule ↔ ∀ (x : A.Obj) (l : Filter (A.Hom x x)),
      l.IsApproximateUnit → (∃ K : ℝ, ∀ᶠ u in l, ‖u‖ ≤ K) →
      AdjointableOp.TendstoStrong
        (fun u : A.Hom x x ↦ F.map u) l (AdjointableOp.id (F.obj x)) := by
  rw [isNonDegenerateBimodule_iff_tendsto_approxUnit]
  refine ⟨fun h x l hl ⟨K, hK⟩ ↦ ⟨fun z e ↦ by simpa using h x l hl ⟨K, hK⟩ z e,
      fun z f ↦ ?_⟩, fun h x l hl hbdd z e ↦ by simpa using (h x l hl hbdd).1 z e⟩
  have hl_star : (l.map (star : A.Hom x x → A.Hom x x)).IsApproximateUnit :=
    { neBot := hl.neBot.map _,
      tendsto_mul_left := fun a ↦ Filter.tendsto_map'_iff.mpr <| by
        simpa [Function.comp_def, star_mul] using
          (continuous_star.tendsto (star a)).comp (hl.tendsto_mul_right _)
      tendsto_mul_right := fun a ↦ Filter.tendsto_map'_iff.mpr <| by
        simpa [Function.comp_def, star_mul] using
          (continuous_star.tendsto (star a)).comp (hl.tendsto_mul_left _) }
  simpa using (Filter.tendsto_map'_iff.mp (h x _ hl_star ⟨K, Filter.eventually_map.mpr
    (hK.mono fun u hu ↦ by simpa using hu)⟩ z f)).congr fun u ↦ by
      change (F.map (A.starHom u)).app z f = (F.map u).adj z f
      rw [F.map_starHom]; exact AdjointableOp.symm_app (F.map u) z f

end BimoduleNonDegeneracy
end CStarFunctor

namespace CStarCategory

/-- The inclusion `A.kHilbIncl : A.kHilbCategory → A.hilbCategory` is a non-degenerate right
Hilbert bimodule (Lemma line 1257, `\label{prop:csc-multiplier-compact-hilb}`(iii)). -/
theorem kHilbIncl_isNonDegenerateBimodule (A : CStarCategory.{u, v}) :
    A.kHilbIncl.IsNonDegenerateBimodule := fun (E : RightHilbertModule A) x ↦
  le_antisymm le_top <| (E.toLargeRightHilbertModule.dense_span_act_inner x).symm.le.trans <|
    Submodule.topologicalClosure_mono <| Submodule.span_le.mpr <| by
      rintro _ ⟨e₁, e₂, e₃, rfl⟩
      have hmem := A.kHilbIncl.app_mem_bimoduleActionSpan (y := E) (x := E)
        ⟨AdjointableOp.rankOne e₁ e₂, AdjointableOp.rankOne_mem_compactSubmodule _ _⟩ x e₃
      change (AdjointableOp.rankOne e₁ e₂).app x e₃ ∈ _ at hmem
      rwa [AdjointableOp.rankOne_app] at hmem

end CStarCategory

/-! ### Unique extension from $C^*$-ideals -/

namespace CStarFunctor
open CStarCategory

section IdealExtension
variable {C : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}
private lemma exists_tendsto_of_dense_of_bdd {M N : Type*}
    [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedAddCommGroup N] [NormedSpace ℂ N]
    [CompleteSpace N] {ι : Type*} {l : Filter ι} [l.NeBot] {D : Set M} (hD : Dense D)
    (T : ι → (M →L[ℂ] N)) {K : ℝ} (hK : ∀ᶠ i in l, ‖T i‖ ≤ K)
    (hconv : ∀ d ∈ D, ∃ w : N, Tendsto (fun i ↦ T i d) l (𝓝 w)) (v : M) :
    ∃ w : N, Tendsto (fun i ↦ T i v) l (𝓝 w) := by
  refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩)
  set M₀ : ℝ := max K 0 + 1; have hM₀ : 0 < M₀ := by positivity
  obtain ⟨d, hdv, hdD⟩ := Metric.dense_iff.mp hD v (ε / (4 * M₀)) (by positivity)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hdv; obtain ⟨w, hw⟩ := hconv d hdD
  refine ⟨(fun i ↦ T i v) '' { i | ‖T i‖ ≤ K ∧ dist (T i d) w < ε / 4 },
    Filter.image_mem_map (hK.and (Metric.tendsto_nhds.mp hw (ε / 4) (by positivity))), ?_⟩
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
  have hbd : ∀ k, ‖T k‖ ≤ K → ‖T k (v - d)‖ ≤ ε / 4 := fun k hk ↦
    ((T k).le_opNorm _).trans <| (mul_le_mul (hk.trans (by linarith [le_max_left K 0]))
      hdv.le (norm_nonneg _) hM₀.le).trans_eq (by field_simp)
  rw [dist_eq_norm, show T i v - T j v = T i (v - d) + (T i d - w) + (w - T j d) - T j (v - d)
    by simp only [ContinuousLinearMap.map_sub]; abel]
  grw [norm_sub_le, norm_add_le, norm_add_le, hbd i hi.1, hbd j hj.1]
  linarith [show ‖T i d - w‖ < ε / 4 by simpa [dist_eq_norm] using hi.2,
    show ‖w - T j d‖ < ε / 4 by simpa [dist_eq_norm, norm_sub_rev] using hj.2]

/-- Left multiplication of an ambient morphism `c : C.Hom x x'` on an ideal morphism `a`. -/
noncomputable def idealLeftMul (I : CStarIdeal C) {y x x' : I.toCStarCategory.Obj}
    (c : C.Hom (x : C.Obj) (x' : C.Obj)) (a : I.toCStarCategory.Hom y x) :
    I.toCStarCategory.Hom y x' := ⟨C.comp c a.1, I.comp_mem_left c a.2⟩
lemma norm_idealLeftMul_le {I : CStarIdeal C} {y x x' : I.toCStarCategory.Obj}
    (c : C.Hom (x : C.Obj) (x' : C.Obj)) (a : I.toCStarCategory.Hom y x) :
    ‖idealLeftMul I c a‖ ≤ @norm (C.Hom (x : C.Obj) (x' : C.Obj))
      (C.instNormedAddCommGroup _ _).toNorm c * ‖a‖ :=
  let xC : C.Obj := x; let x'C : C.Obj := x'; let cC : C.Hom xC x'C := c; C.norm_comp_le cC a.1
private lemma tendsto_extendFromIdeal_gen {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory)
    {x x' y : I.toCStarCategory.Obj} (c : C.Hom (x : C.Obj) (x' : C.Obj)) (z : B.Obj)
    (a : I.toCStarCategory.Hom y x) (e : (F.obj y).carrier z) :
    Tendsto (fun u : I.toCStarCategory.Hom x x ↦
        (F.map (idealLeftMul I c u)).app z ((F.map a).app z e))
      (CStarAlgebra.approximateUnit (I.toCStarCategory.Hom x x))
      (𝓝 ((F.map (idealLeftMul I c a)).app z e)) := by
  let xC : C.Obj := x; let x'C : C.Obj := x'; let cC : C.Hom xC x'C := c
  have hl :=
    (CStarAlgebra.increasingApproximateUnit (I.toCStarCategory.Hom x x)).toIsApproximateUnit
  let ev : I.toCStarCategory.Hom y x →L[ℂ] (F.obj x').carrier z := LinearMap.mkContinuous
    ({ toFun := fun b ↦ (F.map (idealLeftMul I c b)).app z e,
       map_add' := fun b₁ b₂ ↦ by
         rw [show idealLeftMul I c (b₁ + b₂) =
           idealLeftMul I c b₁ + idealLeftMul I c b₂ from
           Subtype.ext (C.comp_add cC b₁.1 b₂.1), F.map_add, AdjointableOp.add_app]; rfl,
       map_smul' := fun r b ↦ by
         rw [show idealLeftMul I c (r • b) = r • idealLeftMul I c b from
           Subtype.ext (C.comp_smul r cC b.1), F.map_smul, AdjointableOp.smul_app]; rfl } :
      I.toCStarCategory.Hom y x →ₗ[ℂ] (F.obj x').carrier z)
    (‖cC‖ * ‖e‖) fun b ↦ ((F.map _).le_opNorm e).trans <|
      (mul_le_mul_of_nonneg_right ((F.norm_map_le _).trans (norm_idealLeftMul_le c b))
        (norm_nonneg _)).trans_eq (by ring)
  refine ((ev.continuous.tendsto a).comp
    (I.toCStarCategory.tendsto_comp_approxUnit_left a hl)).congr fun u ↦ ?_
  change (F.map _).app z e = (F.map (idealLeftMul I c u)).app z ((F.map a).app z e)
  rw [show idealLeftMul I c (I.toCStarCategory.comp u a) =
    I.toCStarCategory.comp (idealLeftMul I c u) a from Subtype.ext (C.comp_assoc cC u.1 a.1).symm,
    F.map_comp]; exact AdjointableOp.comp_app _ _ z e
lemma exists_tendsto_extendFromIdeal {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule)
    {x x' : I.toCStarCategory.Obj} (c : C.Hom (x : C.Obj) (x' : C.Obj)) (z : B.Obj)
    (v : (F.obj x).carrier z) :
    ∃ w : (F.obj x').carrier z,
      Tendsto (fun u : I.toCStarCategory.Hom x x ↦ (F.map (idealLeftMul I c u)).app z v)
        (CStarAlgebra.approximateUnit (I.toCStarCategory.Hom x x)) (𝓝 w) := by
  let xC : C.Obj := x; let x'C : C.Obj := x'; let cC : C.Hom xC x'C := c
  have hl := CStarAlgebra.increasingApproximateUnit (I.toCStarCategory.Hom x x)
  have := hl.toIsApproximateUnit.neBot
  refine exists_tendsto_of_dense_of_bdd (dense_bimoduleActionSpan_of_isNonDegenerateBimodule hF x z)
    (fun u ↦ (F.map (idealLeftMul I c u)).app z)
    (K := ‖cC‖) (hl.eventually_norm.mono fun u hu ↦ ((F.map _).norm_app_le z).trans
      ((F.norm_map_le _).trans ((norm_idealLeftMul_le c u).trans
        ((mul_le_mul_of_nonneg_left hu (norm_nonneg cC)).trans_eq (mul_one _)))))
    (fun d hd ↦ Submodule.span_induction (by rintro _ ⟨y, a, e, rfl⟩; exact
      ⟨_, tendsto_extendFromIdeal_gen F c z a e⟩) ⟨0, by simp⟩
      (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦
        ⟨a + b, by simpa [_root_.map_add] using ha.add hb⟩)
      (fun r _ _ ⟨a, ha⟩ ↦
        ⟨r • a, by simpa [_root_.map_smul] using ha.const_smul r⟩) hd) v

/-- Component bounded linear map `(F.obj x).carrier z →L[ℂ] (F.obj x').carrier z` for the ideal
extension of `F`. -/
noncomputable def extendFromIdealApp {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule)
    {x x' : C.Obj} (c : C.Hom x x') (z : B.Obj) :
    (F.obj x).carrier z →L[ℂ] (F.obj x').carrier z :=
  let xI : I.toCStarCategory.Obj := x; let x'I : I.toCStarCategory.Obj := x'
  let hspec v := (exists_tendsto_extendFromIdeal F hF (x := xI) (x' := x'I) c z v).choose_spec
  have hinc := CStarAlgebra.increasingApproximateUnit (I.toCStarCategory.Hom xI xI)
  have := hinc.toIsApproximateUnit.neBot
  LinearMap.mkContinuous
    ({ toFun := fun v ↦ (exists_tendsto_extendFromIdeal F hF (x := xI) (x' := x'I) c z v).choose
       map_add' := fun v₁ v₂ ↦ tendsto_nhds_unique (hspec (v₁ + v₂)) (((hspec v₁).add
         (hspec v₂)).congr fun _ ↦ (ContinuousLinearMap.map_add _ v₁ v₂).symm)
       map_smul' := fun r v ↦ tendsto_nhds_unique (hspec (r • v))
         (((hspec v).const_smul r).congr fun _ ↦ (ContinuousLinearMap.map_smul _ r v).symm) } :
      (F.obj xI).carrier z →ₗ[ℂ] (F.obj x'I).carrier z)
    ‖c‖ fun v ↦ le_of_tendsto (hspec v).norm (hinc.eventually_norm.mono fun u hu ↦
      ((F.map _).le_opNorm v).trans <| mul_le_mul_of_nonneg_right ((F.norm_map_le _).trans
        ((norm_idealLeftMul_le (x := xI) (x' := x'I) c u).trans
          ((mul_le_mul_of_nonneg_left hu (norm_nonneg c)).trans_eq (mul_one _)))) (norm_nonneg v))
lemma extendFromIdealApp_gen {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule)
    {x x' y : I.toCStarCategory.Obj} (c : C.Hom (x : C.Obj) (x' : C.Obj)) (z : B.Obj)
    (a : I.toCStarCategory.Hom y x) (e : (F.obj y).carrier z) :
    extendFromIdealApp F hF c z ((F.map a).app z e) = (F.map (idealLeftMul I c a)).app z e :=
  have :=
    (CStarAlgebra.increasingApproximateUnit (I.toCStarCategory.Hom x x)).toIsApproximateUnit.neBot
  tendsto_nhds_unique
    (exists_tendsto_extendFromIdeal F hF c z ((F.map a).app z e)).choose_spec
    (tendsto_extendFromIdeal_gen F c z a e)
lemma extendFromIdealApp_isAdjoint {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule)
    {x x' : I.toCStarCategory.Obj} (c : C.Hom (x : C.Obj) (x' : C.Obj)) {w z : B.Obj}
    (e : (F.obj x).carrier z) (f : (F.obj x').carrier w) :
    (F.obj x').inner (extendFromIdealApp F hF c z e) f =
      (F.obj x).inner e (extendFromIdealApp F hF (C.starHom c) w f) := by
  let xC : C.Obj := x; let x'C : C.Obj := x'; let cC : C.Hom xC x'C := c
  have h_adj : ∀ {u₁ u₂ u₃ : I.toCStarCategory.Obj} (u : I.toCStarCategory.Hom u₁ u₃)
      (v : I.toCStarCategory.Hom u₂ u₃) (f₀ : (F.obj u₂).carrier w),
      (F.map u).adj w ((F.map v).app w f₀) = (F.map
        (I.toCStarCategory.comp (I.toCStarCategory.starHom u) v)).app w f₀ := fun u v _ ↦ by
    rw [F.map_comp, F.map_starHom, hilbCategory_comp, hilbCategory_starHom,
      ← AdjointableOp.symm_app]
    exact (AdjointableOp.comp_app (F.map u).symm (F.map v) w _).symm
  have h1 : ∀ (y₂ : I.toCStarCategory.Obj) (b : I.toCStarCategory.Hom y₂ x')
      (f₀ : (F.obj y₂).carrier w) (v : (F.obj x).carrier z),
      (F.obj x').inner (extendFromIdealApp F hF cC z v) ((F.map b).app w f₀) =
        (F.obj x).inner v (extendFromIdealApp F hF (C.starHom cC) w ((F.map b).app w f₀)) :=
    fun y₂ b f₀ ↦ eq_of_eq_on_bimoduleActionSpan hF
      ((F.obj x').toLargeRightHilbertModule.continuous_inner.comp
        ((extendFromIdealApp F hF cC z).continuous.prodMk continuous_const))
      ((F.obj x).toLargeRightHilbertModule.continuous_inner.comp
        (continuous_id.prodMk continuous_const))
      (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ h₁ ↦ by simp [h₁]) (by simp)
      fun y₁ a e₀ ↦ by
        rw [extendFromIdealApp_gen (x := x) (x' := x'),
          extendFromIdealApp_gen (x := x') (x' := x),
          (F.map (idealLeftMul I cC a)).isAdjoint, (F.map a).isAdjoint]
        congr 1
        rw [h_adj (idealLeftMul I cC a) b f₀, h_adj a (idealLeftMul I (C.starHom cC) b) f₀]
        exact congrArg (fun u ↦ (F.map u).app w f₀) (Subtype.ext <| (congrArg
          (fun u ↦ C.comp u b.1) (C.starHom_comp cC a.1)).trans
          (C.comp_assoc (C.starHom a.1) (C.starHom cC) b.1))
  exact eq_of_eq_on_bimoduleActionSpan hF
    ((F.obj x').toLargeRightHilbertModule.continuous_inner.comp
      (continuous_const.prodMk continuous_id))
    ((F.obj x).toLargeRightHilbertModule.continuous_inner.comp
      (continuous_const.prodMk (extendFromIdealApp F hF (C.starHom cC) w).continuous))
    (fun _ _ h₁ h₂ ↦ by dsimp at h₁ h₂ ⊢; simp [h₁, h₂])
    (fun _ _ h₁ ↦ by dsimp at h₁ ⊢; simp [h₁]) (by simp)
    (fun y₂ b f₀ ↦ h1 y₂ b f₀ e) f
lemma adjointableOp_eq_of_eq_on_gen {I : CStarIdeal C}
    {F : CStarFunctor I.toCStarCategory B.hilbCategory} (hF : F.IsNonDegenerateBimodule)
    {x x' : I.toCStarCategory.Obj} {S T : AdjointableOp (F.obj x) (F.obj x')}
    (h : ∀ (z : B.Obj) (y : I.toCStarCategory.Obj) (a : I.toCStarCategory.Hom y x)
      (e : (F.obj y).carrier z), S.app z ((F.map a).app z e) = T.app z ((F.map a).app z e)) :
    S = T :=
  AdjointableOp.ext fun z ↦ eq_of_eq_on_bimoduleActionSpan hF (S.app z).continuous
    (T.app z).continuous (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    (fun _ _ h₁ ↦ by simp [h₁]) (by simp) (h z)
lemma norm_extendFromIdealApp_le {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule)
    {x x' : C.Obj} (c : C.Hom x x') (z : B.Obj) :
    ‖extendFromIdealApp F hF c z‖ ≤ ‖c‖ := by
  unfold extendFromIdealApp; exact LinearMap.mkContinuous_norm_le _ (norm_nonneg c) _
/-- Extended adjointable operator `extendFromIdealMap F hF c` on `C.Hom x x'`. -/
noncomputable def extendFromIdealMap {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule)
    {x x' : C.Obj} (c : C.Hom x x') : AdjointableOp (F.obj x) (F.obj x') :=
  AdjointableOp.ofAdjoint (extendFromIdealApp F hF c) (extendFromIdealApp F hF (C.starHom c))
    (fun e f ↦ extendFromIdealApp_isAdjoint F hF c e f)
    ⟨‖c‖, fun z ↦ norm_extendFromIdealApp_le F hF c z⟩
lemma extendFromIdealMap_app {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule)
    {x x' : C.Obj} (c : C.Hom x x') (z : B.Obj) :
    (extendFromIdealMap F hF c).app z = extendFromIdealApp F hF c z := AdjointableOp.ofAdjoint_app z
lemma extendFromIdealMap_adj {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule)
    {x x' : C.Obj} (c : C.Hom x x') (z : B.Obj) :
    (extendFromIdealMap F hF c).adj z = extendFromIdealApp F hF (C.starHom c) z :=
  AdjointableOp.ofAdjoint_adj z
lemma extendFromIdealMap_app_gen {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule)
    {x x' y : I.toCStarCategory.Obj} (c : C.Hom (x : C.Obj) (x' : C.Obj)) (z : B.Obj)
    (a : I.toCStarCategory.Hom y x) (e : (F.obj y).carrier z) :
    (extendFromIdealMap F hF c).app z ((F.map a).app z e) =
      (F.map (idealLeftMul I c a)).app z e :=
  (congrArg (fun f : (F.obj x).carrier z →L[ℂ] (F.obj x').carrier z ↦ f ((F.map a).app z e))
    (extendFromIdealMap_app F hF c z)).trans (extendFromIdealApp_gen F hF c z a e)
lemma extendFromIdealMap_add {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule)
    {x x' : C.Obj} (c₁ c₂ : C.Hom x x') : extendFromIdealMap F hF (c₁ + c₂) =
      extendFromIdealMap F hF c₁ + extendFromIdealMap F hF c₂ :=
  let xI : I.toCStarCategory.Obj := x; let x'I : I.toCStarCategory.Obj := x'
  adjointableOp_eq_of_eq_on_gen (x := xI) (x' := x'I) hF fun _ y a _ ↦ by
    simp only [AdjointableOp.add_app, add_apply,
      extendFromIdealMap_app_gen F hF (x := xI) (x' := x'I)]
    rw [show idealLeftMul I (x := xI) (x' := x'I) (c₁ + c₂) a =
      idealLeftMul I (y := y) (x := xI) (x' := x'I) c₁ a +
        idealLeftMul I (y := y) (x := xI) (x' := x'I) c₂ a
      from Subtype.ext (C.add_comp c₁ c₂ a.1), F.map_add, AdjointableOp.add_app, add_apply]
lemma extendFromIdealMap_smul {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule)
    {x x' : C.Obj} (r : ℂ) (c : C.Hom x x') :
    extendFromIdealMap F hF (r • c) = r • extendFromIdealMap F hF c :=
  let xI : I.toCStarCategory.Obj := x; let x'I : I.toCStarCategory.Obj := x'
  adjointableOp_eq_of_eq_on_gen (x := xI) (x' := x'I) hF fun _ y a _ ↦ by
    simp only [AdjointableOp.smul_app, smul_apply,
      extendFromIdealMap_app_gen F hF (x := xI) (x' := x'I)]
    rw [show idealLeftMul I (x := xI) (x' := x'I) (r • c) a =
      r • idealLeftMul I (y := y) (x := xI) (x' := x'I) c a
      from Subtype.ext (C.smul_comp r c a.1), F.map_smul, AdjointableOp.smul_app, smul_apply]
lemma extendFromIdealMap_comp {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule)
    {x x' x'' : C.Obj} (c₂ : C.Hom x' x'') (c₁ : C.Hom x x') :
    extendFromIdealMap F hF (C.comp c₂ c₁) =
      B.hilbCategory.comp (extendFromIdealMap F hF c₂) (extendFromIdealMap F hF c₁) :=
  let xI : I.toCStarCategory.Obj := x; let x'I : I.toCStarCategory.Obj := x'
  let x''I : I.toCStarCategory.Obj := x''
  adjointableOp_eq_of_eq_on_gen (x := xI) (x' := x''I) hF fun _ y a _ ↦ by
    rw [hilbCategory_comp, AdjointableOp.comp_app,
      extendFromIdealMap_app_gen F hF (x := xI) (x' := x''I),
      extendFromIdealMap_app_gen F hF (x := xI) (x' := x'I),
      extendFromIdealMap_app_gen F hF (x := x'I) (x' := x''I),
      show idealLeftMul I (y := y) (x := xI) (x' := x''I) (C.comp c₂ c₁) a =
        idealLeftMul I (y := y) (x := x'I) (x' := x''I) c₂
          (idealLeftMul I (y := y) (x := xI) (x' := x'I) c₁ a) from
        Subtype.ext (C.comp_assoc c₂ c₁ a.1)]

/-- Unique extension of a non-degenerate bimodule `F : I.toCStarCategory → B.hilbCategory`
from a $C^*$-ideal `I : CStarIdeal C` to all of `C` (`\label{extensionlemma}`,
`\label{prop:csc-multiplier-compact-hilb}`(i)). -/
noncomputable def extendFromIdealToHilb {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule) :
    CStarFunctor C B.hilbCategory where
  obj x := F.obj x; map c := extendFromIdealMap F hF c
  map_add c₁ c₂ := extendFromIdealMap_add F hF c₁ c₂
  map_smul r c := extendFromIdealMap_smul F hF r c
  map_comp c₂ c₁ := extendFromIdealMap_comp F hF c₂ c₁
  map_starHom c := AdjointableOp.ext fun _ _ ↦ by
    rw [hilbCategory_starHom, AdjointableOp.symm_app, extendFromIdealMap_app,
      extendFromIdealMap_adj]
@[simp, grind =] lemma extendFromIdealToHilb_obj {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule)
    (x : C.Obj) : (F.extendFromIdealToHilb hF).obj x = F.obj x := rfl
@[simp, grind =] theorem extendFromIdealToHilb_map_app_gen {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule)
    {x x' y : I.toCStarCategory.Obj} (c : C.Hom (x : C.Obj) (x' : C.Obj)) (z : B.Obj)
    (a : I.toCStarCategory.Hom y x) (e : (F.obj y).carrier z) :
    ((F.extendFromIdealToHilb hF).map c).app z ((F.map a).app z e) =
      (F.map (idealLeftMul I c a)).app z e := extendFromIdealMap_app_gen F hF c z a e
@[simp, grind =] theorem extendFromIdealToHilb_comp_incl {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule) :
    (F.extendFromIdealToHilb hF).comp I.incl = F :=
  CStarFunctor.ext rfl <| heq_of_eq <| funext fun x ↦ funext fun x' ↦ funext fun b ↦
    adjointableOp_eq_of_eq_on_gen hF fun z _ a e ↦
      (extendFromIdealToHilb_map_app_gen F hF (x := x) (x' := x') b.1 z a e).trans
        ((congrArg (fun T : AdjointableOp _ (F.obj x') ↦ T.app z e)
          (F.map_comp b a)).trans (AdjointableOp.comp_app (F.map b) (F.map a) z e))
theorem extendFromIdealToHilb_unique {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule)
    (G : CStarFunctor C B.hilbCategory) (hG : G.comp I.incl = F) :
    G = F.extendFromIdealToHilb hF := by
  have hobj : G.obj = F.obj := funext fun x ↦ congr_fun (congrArg CStarFunctor.obj hG) x
  cases G with | mk obj map map_add map_smul map_comp map_starHom =>
  dsimp only at hobj; subst hobj
  have hmap_i : ∀ {u v : I.toCStarCategory.Obj} (a : I.toCStarCategory.Hom u v),
      map a.1 = F.map a := fun a ↦
    congr_fun (congr_fun (congr_fun (eq_of_heq (CStarFunctor.ext_iff.mp hG).2) _) _) a
  refine CStarFunctor.ext rfl <| heq_of_eq <| funext fun x ↦ funext fun x' ↦ funext fun c ↦ ?_
  let xI : I.toCStarCategory.Obj := x; let x'I : I.toCStarCategory.Obj := x'
  refine adjointableOp_eq_of_eq_on_gen (x := xI) (x' := x'I) hF fun z _ a e ↦ ?_
  exact ((congrArg (fun T : AdjointableOp _ (F.obj xI) ↦ (map c).app z (T.app z e))
    (hmap_i a).symm).trans <| (AdjointableOp.comp_app (map c) (map a.1) z e).symm.trans <|
      (congrArg (fun T : AdjointableOp _ (F.obj x'I) ↦ T.app z e) (map_comp c a.1).symm).trans
        (congrArg (fun T : AdjointableOp _ (F.obj x'I) ↦ T.app z e)
          (hmap_i (idealLeftMul I (x := xI) (x' := x'I) c a)))).trans
    (extendFromIdealToHilb_map_app_gen F hF (x := xI) (x' := x'I) c z a e).symm
theorem extendFromIdealToHilb_isFaithful {I : CStarIdeal C}
    (F : CStarFunctor I.toCStarCategory B.hilbCategory) (hF : F.IsNonDegenerateBimodule)
    (hF_faith : F.IsFaithful) (hI : I.IsEssential) :
    (F.extendFromIdealToHilb hF).IsFaithful := fun x x' c₁ c₂ hc ↦ sub_eq_zero.mp <|
  hI (c₁ - c₂) fun y b hb ↦ by
    let xI : I.toCStarCategory.Obj := x; let x'I : I.toCStarCategory.Obj := x'
    let yI : I.toCStarCategory.Obj := y; let bI : I.toCStarCategory.Hom yI xI := ⟨b, hb⟩
    refine congrArg Subtype.val (hF_faith (show F.map (idealLeftMul I (y := yI) (x := xI)
        (x' := x'I) (c₁ - c₂) bI) = F.map (0 : I.toCStarCategory.Hom yI x'I) by
      rw [F.map_zero]; refine AdjointableOp.ext fun z e ↦ ?_
      rw [← extendFromIdealToHilb_map_app_gen F hF (x := xI) (x' := x'I) (c₁ - c₂) z bI e,
        (F.extendFromIdealToHilb hF).map_sub, hc, sub_self, AdjointableOp.zero_app,
        AdjointableOp.zero_app]; rfl))

end IdealExtension
end CStarFunctor

/-! ### Idealizer $C^*$-subcategory and equivalence with the multiplier category -/

namespace CStarCategory

section Idealizer
variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}

/-- The idealizer morphism subspace at `(x, y)` of a bimodule `F : A → B.hilbCategory`
(`\label{idealizerlemma}`). -/
noncomputable def idealizerHom (F : CStarFunctor A B.hilbCategory) (x y : A.Obj) :
    Submodule ℂ (AdjointableOp (F.obj x) (F.obj y)) where
  carrier :=
    { d | (∀ (z : A.Obj) (a : A.Hom z x), ∃ a' : A.Hom z y, d.comp (F.map a) = F.map a') ∧
          (∀ (z : A.Obj) (b : A.Hom y z), ∃ b' : A.Hom x z, (F.map b).comp d = F.map b') }
  zero_mem' := ⟨fun _ a ↦ ⟨0, by rw [F.map_zero]; exact B.hilbCategory.zero_comp _⟩,
    fun _ b ↦ ⟨0, by rw [F.map_zero]; exact B.hilbCategory.comp_zero _⟩⟩
  add_mem' {d₁ d₂} hd₁ hd₂ :=
    ⟨fun z a ↦ let ⟨a₁, ha₁⟩ := hd₁.1 z a; let ⟨a₂, ha₂⟩ := hd₂.1 z a
      ⟨a₁ + a₂, (B.hilbCategory.add_comp d₁ d₂ (F.map a)).trans <|
        (congrArg₂ (· + ·) ha₁ ha₂).trans (F.map_add a₁ a₂).symm⟩,
     fun z b ↦ let ⟨b₁, hb₁⟩ := hd₁.2 z b; let ⟨b₂, hb₂⟩ := hd₂.2 z b
      ⟨b₁ + b₂, (B.hilbCategory.comp_add (F.map b) d₁ d₂).trans <|
        (congrArg₂ (· + ·) hb₁ hb₂).trans (F.map_add b₁ b₂).symm⟩⟩
  smul_mem' c {d} hd :=
    ⟨fun z a ↦ let ⟨a', ha'⟩ := hd.1 z a
      ⟨c • a', (B.hilbCategory.smul_comp c d (F.map a)).trans <|
        (congrArg (c • ·) ha').trans (F.map_smul c a').symm⟩,
     fun z b ↦ let ⟨b', hb'⟩ := hd.2 z b
      ⟨c • b', (B.hilbCategory.comp_smul c (F.map b) d).trans <|
        (congrArg (c • ·) hb').trans (F.map_smul c b').symm⟩⟩
@[simp, grind =] lemma mem_idealizerHom_iff (F : CStarFunctor A B.hilbCategory) {x y : A.Obj}
    (d : AdjointableOp (F.obj x) (F.obj y)) : d ∈ idealizerHom F x y ↔
      (∀ (z : A.Obj) (a : A.Hom z x), ∃ a' : A.Hom z y, d.comp (F.map a) = F.map a') ∧
      (∀ (z : A.Obj) (b : A.Hom y z), ∃ b' : A.Hom x z, (F.map b).comp d = F.map b') := Iff.rfl
theorem isClosed_idealizerHom {F : CStarFunctor A B.hilbCategory} (hF : F.IsFaithful)
    (x y : A.Obj) : IsClosed (idealizerHom F x y : Set (AdjointableOp (F.obj x) (F.obj y))) := by
  have hcl : ∀ u v : A.Obj, IsClosed (Set.range (@F.map u v)) := fun u v ↦
    (F.isometry_map_of_faithful hF u v).isUniformInducing.isComplete_range.isClosed
  rw [show (idealizerHom F x y : Set (AdjointableOp (F.obj x) (F.obj y))) =
      (⋂ z, ⋂ a : A.Hom z x, (·.comp (F.map a)) ⁻¹' Set.range (@F.map z y)) ∩
      (⋂ z, ⋂ b : A.Hom y z, ((F.map b).comp ·) ⁻¹' Set.range (@F.map x z)) from
    Set.ext fun d ↦ by simp [mem_idealizerHom_iff, eq_comm]]
  exact (isClosed_iInter fun z ↦ isClosed_iInter fun a ↦ (hcl z y).preimage
    (((B.hilbCategory.compCLM (x := F.obj z) (y := F.obj x) (z := F.obj y)).flip
      (F.map a)).continuous)).inter (isClosed_iInter fun z ↦ isClosed_iInter fun b ↦
    (hcl x z).preimage ((B.hilbCategory.compCLM (x := F.obj x) (F.map b)).continuous))
lemma comp_mem_idealizerHom (F : CStarFunctor A B.hilbCategory) {x y z : A.Obj}
    {d₂ : AdjointableOp (F.obj y) (F.obj z)} {d₁ : AdjointableOp (F.obj x) (F.obj y)}
    (hd₂ : d₂ ∈ idealizerHom F y z) (hd₁ : d₁ ∈ idealizerHom F x y) :
    d₂.comp d₁ ∈ idealizerHom F x z :=
  ⟨fun w a ↦ let ⟨a₁, ha₁⟩ := hd₁.1 w a; let ⟨a₂, ha₂⟩ := hd₂.1 w a₁
    ⟨a₂,
      (B.hilbCategory.comp_assoc d₂ d₁ (F.map a)).trans
        ((congrArg d₂.comp ha₁).trans ha₂)⟩,
   fun w b ↦ let ⟨b₂, hb₂⟩ := hd₂.2 w b; let ⟨b₁, hb₁⟩ := hd₁.2 w b₂
    ⟨b₁, (B.hilbCategory.comp_assoc (F.map b) d₂ d₁).symm.trans
      ((congrArg (·.comp d₁) hb₂).trans hb₁)⟩⟩
lemma symm_mem_idealizerHom (F : CStarFunctor A B.hilbCategory) {x y : A.Obj}
    {d : AdjointableOp (F.obj x) (F.obj y)} (hd : d ∈ idealizerHom F x y) :
    d.symm ∈ idealizerHom F y x :=
  ⟨fun z a ↦ let ⟨b, hb⟩ := hd.2 z (A.starHom a)
    ⟨A.starHom b,
      by rw [F.map_starHom, ← hb]; exact AdjointableOp.toLarge_injective (by simp)⟩,
   fun z b ↦ let ⟨a, ha⟩ := hd.1 z (A.starHom b)
    ⟨A.starHom a,
      by rw [F.map_starHom, ← ha]; exact AdjointableOp.toLarge_injective (by simp)⟩⟩
lemma id_mem_idealizerHom (F : CStarFunctor A B.hilbCategory) (x : A.Obj) :
    AdjointableOp.id (F.obj x) ∈ idealizerHom F x x :=
  ⟨fun _ a ↦ ⟨a, B.hilbCategory.idObj_comp (F.map a)⟩,
   fun _ b ↦ ⟨b, B.hilbCategory.comp_idObj (F.map b)⟩⟩
lemma map_mem_idealizerHom (F : CStarFunctor A B.hilbCategory) {x y : A.Obj} (a : A.Hom x y) :
    F.map a ∈ idealizerHom F x y :=
  ⟨fun _ u ↦ ⟨A.comp a u, (F.map_comp a u).symm⟩,
   fun _ v ↦ ⟨A.comp v a, (F.map_comp v a).symm⟩⟩
lemma exists_star_comp_self_idealizer {F : CStarFunctor A B.hilbCategory}
    (hF : F.IsFaithful) {x y : A.Obj} (d : idealizerHom F x y) :
    ∃ c : idealizerHom F x x, d.1.symm.comp d.1 = c.1.symm.comp c.1 := by
  let E : NonUnitalStarSubalgebra ℂ (B.hilbCategory.Hom (F.obj x) (F.obj x)) :=
    { carrier := idealizerHom F x x, add_mem' := (idealizerHom F x x).add_mem',
      zero_mem' := (idealizerHom F x x).zero_mem', smul_mem' := (idealizerHom F x x).smul_mem',
      mul_mem' := comp_mem_idealizerHom F, star_mem' := symm_mem_idealizerHom F }
  have : IsClosed (E : Set (B.hilbCategory.Hom (F.obj x) (F.obj x))) :=
    isClosed_idealizerHom hF x x
  let s : B.hilbCategory.Hom (F.obj x) (F.obj x) := d.1.symm.comp d.1
  have hs_nonneg : 0 ≤ s := B.hilbCategory.star_comp_self_nonneg d.1
  refine ⟨⟨cfcₙ Real.sqrt s, cfcₙ_mem (s := E) Real.sqrt
    (comp_mem_idealizerHom F (symm_mem_idealizerHom F d.2) d.2)⟩, ?_⟩
  rw [show (cfcₙ Real.sqrt s).symm = cfcₙ Real.sqrt s from by
    change star (cfcₙ Real.sqrt s) = _; rw [← cfcₙ_star]; rfl]
  change s = cfcₙ Real.sqrt s * cfcₙ Real.sqrt s; rw [← cfcₙ_mul Real.sqrt Real.sqrt s]
  exact (cfcₙ_id' ℝ s hs_nonneg.isSelfAdjoint).symm.trans (cfcₙ_congr fun t ht ↦
    (Real.mul_self_sqrt (quasispectrum_nonneg_of_nonneg s hs_nonneg t ht)).symm)

/-- The idealizer $C^*$-subcategory of a faithful bimodule `F : A → B.hilbCategory`
(`\label{idealizerlemma}`, `\label{prop:csc-multiplier-compact-hilb}`(ii)). -/
@[instance_reducible]
noncomputable def idealizerSubcategory (F : CStarFunctor A B.hilbCategory) (hF : F.IsFaithful) :
    CStarCategory.{u₁, v₂} where
  Obj := A.Obj; Hom x y := ↥(idealizerHom F x y)
  instNormedAddCommGroup _ _ := inferInstance; instNormedSpace _ _ := inferInstance
  instCompleteSpace x y := (isClosed_idealizerHom hF x y).completeSpace_coe
  comp d₂ d₁ := ⟨d₂.1.comp d₁.1, comp_mem_idealizerHom F d₂.2 d₁.2⟩
  comp_assoc _ _ _ := Subtype.ext (B.hilbCategory.comp_assoc _ _ _)
  add_comp _ _ _ := Subtype.ext (B.hilbCategory.add_comp _ _ _)
  comp_add _ _ _ := Subtype.ext (B.hilbCategory.comp_add _ _ _)
  smul_comp _ _ _ := Subtype.ext (B.hilbCategory.smul_comp _ _ _)
  comp_smul _ _ _ := Subtype.ext (B.hilbCategory.comp_smul _ _ _)
  norm_comp_le d₁ d₂ := B.hilbCategory.norm_comp_le d₁.1 d₂.1
  starHom d := ⟨d.1.symm, symm_mem_idealizerHom F d.2⟩
  starHom_involutive _ := Subtype.ext (B.hilbCategory.starHom_involutive _)
  starHom_add _ _ := Subtype.ext (B.hilbCategory.starHom_add _ _)
  starHom_smul _ _ := Subtype.ext (B.hilbCategory.starHom_smul _ _)
  starHom_comp _ _ := Subtype.ext (B.hilbCategory.starHom_comp _ _)
  norm_star_comp_self d := B.hilbCategory.norm_star_comp_self d.1
  exists_star_comp_self d :=
    let ⟨c, hc⟩ := exists_star_comp_self_idealizer hF d; ⟨c, Subtype.ext hc⟩
noncomputable instance instHasIdentitiesIdealizerSubcategory (F : CStarFunctor A B.hilbCategory)
    (hF : F.IsFaithful) : (idealizerSubcategory F hF).HasIdentities where
  idObj x := ⟨AdjointableOp.id (F.obj x), id_mem_idealizerHom F x⟩
  idObj_comp d := Subtype.ext (B.hilbCategory.idObj_comp d.1)
  comp_idObj d := Subtype.ext (B.hilbCategory.comp_idObj d.1)

/-- Canonical faithful forgetful $C^*$-functor `idealizerSubcategory F hF → B.hilbCategory`. -/
noncomputable def idealizerIncl (F : CStarFunctor A B.hilbCategory) (hF : F.IsFaithful) :
    CStarFunctor (idealizerSubcategory F hF) B.hilbCategory where
  obj x := F.obj x; map d := d.1
  map_add _ _ := rfl; map_smul _ _ := rfl; map_comp _ _ := rfl; map_starHom _ := rfl
theorem idealizerIncl_isFaithful (F : CStarFunctor A B.hilbCategory) (hF : F.IsFaithful) :
    (idealizerIncl F hF).IsFaithful := fun _ _ _ _ h ↦ Subtype.ext h

/-- Canonical factorization of a faithful bimodule `F : A → B.hilbCategory` through its idealizer.
-/
noncomputable def idealizerFactor (F : CStarFunctor A B.hilbCategory) (hF : F.IsFaithful) :
    CStarFunctor A (idealizerSubcategory F hF) where
  obj x := x; map a := ⟨F.map a, map_mem_idealizerHom F a⟩
  map_add a b := Subtype.ext (F.map_add a b); map_smul c a := Subtype.ext (F.map_smul c a)
  map_comp a b := Subtype.ext (F.map_comp a b); map_starHom a := Subtype.ext (F.map_starHom a)
@[simp, grind =] theorem idealizerIncl_comp_idealizerFactor (F : CStarFunctor A B.hilbCategory)
    (hF : F.IsFaithful) : (idealizerIncl F hF).comp (idealizerFactor F hF) = F :=
  CStarFunctor.ext rfl (heq_of_eq rfl)

end Idealizer
end CStarCategory

namespace CStarFunctor
open CStarCategory
section IdealizerEquivalence
variable {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}

/-- Unique preimage in `A.Hom x y` of a morphism in `A.kappaIdeal.hom x y`. -/
noncomputable def kappaPreimage (A : CStarCategory.{u₁, v₁}) {x y : A.Obj}
    (k : (kappaIdeal A).hom x y) : A.Hom x y :=
  Classical.choose ((mem_kappaIdeal_iff A k.1).mp k.2)
lemma kappa_kappaPreimage (A : CStarCategory.{u₁, v₁}) {x y : A.Obj}
    (k : (kappaIdeal A).hom x y) : (kappa A).map (kappaPreimage A k) = k.1 :=
  Classical.choose_spec ((mem_kappaIdeal_iff A k.1).mp k.2)
lemma kappaPreimage_eq (A : CStarCategory.{u₁, v₁}) {x y : A.Obj}
    (k : (kappaIdeal A).hom x y) {a : A.Hom x y} (h : k.1 = (kappa A).map a) :
    kappaPreimage A k = a := kappa_isFaithful A ((kappa_kappaPreimage A k).trans h)

/-- Transport a bimodule `F : A → B.hilbCategory` to the canonical ideal `kappaIdeal A`. -/
noncomputable def bimoduleOnKappaIdeal (F : CStarFunctor A B.hilbCategory) :
    CStarFunctor (kappaIdeal A).toCStarCategory B.hilbCategory where
  obj x := F.obj x
  map {x y} k := F.map (kappaPreimage A (x := (x : A.Obj)) (y := (y : A.Obj)) k)
  map_add {x y} k₁ k₂ :=
    let k₁' : (kappaIdeal A).hom x y := k₁; let k₂' : (kappaIdeal A).hom x y := k₂
    (congrArg F.map <| kappaPreimage_eq A (k₁' + k₂') <| ((kappa A).map_add _ _ ▸
      congrArg₂ (· + ·) (kappa_kappaPreimage A k₁') (kappa_kappaPreimage A k₂')).symm).trans
      (F.map_add _ _)
  map_smul {x y} c k := let k' : (kappaIdeal A).hom x y := k
    (congrArg F.map <| kappaPreimage_eq A (c • k') <| ((kappa A).map_smul c _ ▸
      congrArg (c • ·) (kappa_kappaPreimage A k')).symm).trans (F.map_smul c _)
  map_comp {x y z} k₂ k₁ :=
    let k₂' : (kappaIdeal A).hom y z := k₂; let k₁' : (kappaIdeal A).hom x y := k₁
    (congrArg F.map <| kappaPreimage_eq A ⟨A.multiplier.comp k₂'.1 k₁'.1,
      (kappaIdeal A).comp_mem_left k₂'.1 k₁'.2⟩ <| ((kappa A).map_comp _ _ ▸ congrArg₂
      A.multiplier.comp (kappa_kappaPreimage A k₂') (kappa_kappaPreimage A k₁')).symm).trans
      (F.map_comp _ _)
  map_starHom {x y} k := let k' : (kappaIdeal A).hom x y := k
    (congrArg F.map <| kappaPreimage_eq A ⟨A.multiplier.starHom k'.1,
      (kappaIdeal A).starHom_mem k'.2⟩ <| ((kappa A).map_starHom _ ▸
      congrArg A.multiplier.starHom (kappa_kappaPreimage A k')).symm).trans (F.map_starHom _)
lemma bimoduleOnKappaIdeal_map_kappa (F : CStarFunctor A B.hilbCategory) {x y : A.Obj}
    (a : A.Hom x y) : (bimoduleOnKappaIdeal F).map (⟨(kappa A).map a,
      (mem_kappaIdeal_iff A _).mpr ⟨a, rfl⟩⟩ : (kappaIdeal A).toCStarCategory.Hom x y) =
      F.map a := congrArg F.map (kappa_isFaithful A (kappa_kappaPreimage A _))
lemma bimoduleOnKappaIdeal_isNonDegenerate (F : CStarFunctor A B.hilbCategory)
    (hF : F.IsNonDegenerateBimodule) : (bimoduleOnKappaIdeal F).IsNonDegenerateBimodule := by
  intro (x : A.Obj) z; refine le_antisymm le_top ?_
  refine (hF x z).symm.le.trans (Submodule.topologicalClosure_mono <| Submodule.span_le.mpr ?_)
  rintro _ ⟨y, a, e, rfl⟩; rw [← bimoduleOnKappaIdeal_map_kappa F a]
  exact (bimoduleOnKappaIdeal F).app_mem_bimoduleActionSpan
    (⟨(kappa A).map a, (mem_kappaIdeal_iff A _).mpr ⟨a, rfl⟩⟩ :
      (kappaIdeal A).toCStarCategory.Hom y x) z e

/-- Canonical extension of a non-degenerate bimodule `F : A → B.hilbCategory` to `A.multiplier`.
-/
noncomputable def extendToMultiplierHilb (F : CStarFunctor A B.hilbCategory)
    (hF : F.IsNonDegenerateBimodule) : CStarFunctor A.multiplier B.hilbCategory :=
  (bimoduleOnKappaIdeal F).extendFromIdealToHilb (bimoduleOnKappaIdeal_isNonDegenerate F hF)
@[simp, grind =] theorem extendToMultiplierHilb_comp_kappa (F : CStarFunctor A B.hilbCategory)
    (hF : F.IsNonDegenerateBimodule) : (F.extendToMultiplierHilb hF).comp (kappa A) = F :=
  CStarFunctor.ext rfl <| heq_of_eq <| funext fun x ↦ funext fun y ↦ funext fun a ↦
    (congr_fun (congr_fun (congr_fun (eq_of_heq (CStarFunctor.ext_iff.mp
      ((bimoduleOnKappaIdeal F).extendFromIdealToHilb_comp_incl
        (bimoduleOnKappaIdeal_isNonDegenerate F hF))).2) x) y)
      ⟨(kappa A).map a, (mem_kappaIdeal_iff A _).mpr ⟨a, rfl⟩⟩).trans
      (bimoduleOnKappaIdeal_map_kappa F a)
lemma extendToMultiplierHilb_map_kappa (F : CStarFunctor A B.hilbCategory)
    (hF : F.IsNonDegenerateBimodule) {u v : A.Obj} (a : A.Hom u v) :
    (F.extendToMultiplierHilb hF).map ((kappa A).map a) = F.map a :=
  congr_fun (congr_fun (congr_fun (eq_of_heq (CStarFunctor.ext_iff.mp
    (extendToMultiplierHilb_comp_kappa F hF)).2) u) v) a
private lemma extendToMultiplierHilb_map_comp_kappa (F : CStarFunctor A B.hilbCategory)
    (hF : F.IsNonDegenerateBimodule) {u x y : A.Obj} (m : A.multiplier.Hom x y) (a : A.Hom u x) :
    ((F.extendToMultiplierHilb hF).map m).comp (F.map a) = F.map (m.actLeft a) :=
  (congrArg (((F.extendToMultiplierHilb hF).map m).comp ·)
      (extendToMultiplierHilb_map_kappa F hF a).symm).trans <|
    ((F.extendToMultiplierHilb hF).map_comp m ((kappa A).map a)).symm.trans <|
      (congrArg (F.extendToMultiplierHilb hF).map (comp_kappa_map A m a)).trans
        (extendToMultiplierHilb_map_kappa F hF (m.actLeft a))
private lemma kappa_comp_extendToMultiplierHilb_map (F : CStarFunctor A B.hilbCategory)
    (hF : F.IsNonDegenerateBimodule) {x y u : A.Obj} (b : A.Hom y u) (m : A.multiplier.Hom x y) :
    (F.map b).comp ((F.extendToMultiplierHilb hF).map m) = F.map (m.actRight b) :=
  (congrArg (·.comp ((F.extendToMultiplierHilb hF).map m))
      (extendToMultiplierHilb_map_kappa F hF b).symm).trans <|
    ((F.extendToMultiplierHilb hF).map_comp ((kappa A).map b) m).symm.trans <|
      (congrArg (F.extendToMultiplierHilb hF).map (kappa_map_comp A b m)).trans
        (extendToMultiplierHilb_map_kappa F hF (m.actRight b))
lemma extendToMultiplierHilb_map_mem_idealizer (F : CStarFunctor A B.hilbCategory)
    (hF : F.IsNonDegenerateBimodule) {x y : A.Obj} (m : A.multiplier.Hom x y) :
    (F.extendToMultiplierHilb hF).map m ∈ idealizerHom F x y :=
  ⟨fun _ a ↦ ⟨m.actLeft a, extendToMultiplierHilb_map_comp_kappa F hF m a⟩,
   fun _ b ↦ ⟨m.actRight b, kappa_comp_extendToMultiplierHilb_map F hF b m⟩⟩

/-- Forward functor `A.multiplier → idealizerSubcategory F hF_faith`. -/
noncomputable def multiplierToIdealizer (F : CStarFunctor A B.hilbCategory)
    (hF_faith : F.IsFaithful) (hF_nd : F.IsNonDegenerateBimodule) :
    CStarFunctor A.multiplier (idealizerSubcategory F hF_faith) where
  obj x := x
  map m :=
    ⟨(F.extendToMultiplierHilb hF_nd).map m, extendToMultiplierHilb_map_mem_idealizer F hF_nd m⟩
  map_add m₁ m₂ := Subtype.ext ((F.extendToMultiplierHilb hF_nd).map_add m₁ m₂)
  map_smul c m := Subtype.ext ((F.extendToMultiplierHilb hF_nd).map_smul c m)
  map_comp m₂ m₁ := Subtype.ext ((F.extendToMultiplierHilb hF_nd).map_comp m₂ m₁)
  map_starHom m := Subtype.ext ((F.extendToMultiplierHilb hF_nd).map_starHom m)

/-- Left multiplier CLM extracted from an idealizer morphism. -/
noncomputable def idealizerLeftCLM (F : CStarFunctor A B.hilbCategory) (hF_faith : F.IsFaithful)
    {x y : A.Obj} (d : (idealizerSubcategory F hF_faith).Hom x y) : A.Hom x x →L[ℂ] A.Hom x y :=
  LinearMap.mkContinuous
    ({ toFun := fun a ↦ Classical.choose (d.2.1 x a)
       map_add' := fun a₁ a₂ ↦ hF_faith <|
         (Classical.choose_spec (d.2.1 x (a₁ + a₂))).symm.trans <|
           (congrArg d.1.comp (F.map_add a₁ a₂)).trans <|
             (B.hilbCategory.comp_add d.1 _ _).trans <|
               (congrArg₂ (· + ·) (Classical.choose_spec (d.2.1 x a₁))
                 (Classical.choose_spec (d.2.1 x a₂))).trans (F.map_add _ _).symm
       map_smul' := fun c a ↦ hF_faith <|
         (Classical.choose_spec (d.2.1 x (c • a))).symm.trans <|
           (congrArg d.1.comp (F.map_smul c a)).trans <| (B.hilbCategory.comp_smul c d.1 _).trans <|
             (congrArg (c • ·) (Classical.choose_spec (d.2.1 x a))).trans (F.map_smul c _).symm } :
      A.Hom x x →ₗ[ℂ] A.Hom x y)
    ‖d.1‖ fun a ↦ (F.norm_map_eq_of_faithful hF_faith _).symm.le.trans <|
      ((congrArg norm (Classical.choose_spec (d.2.1 x a)).symm).le.trans
        (B.hilbCategory.norm_comp_le d.1 (F.map a))).trans_eq
        (congrArg (‖d.1‖ * ·) (F.norm_map_eq_of_faithful hF_faith a))

/-- Right multiplier CLM extracted from an idealizer morphism. -/
noncomputable def idealizerRightCLM (F : CStarFunctor A B.hilbCategory) (hF_faith : F.IsFaithful)
    {x y : A.Obj} (d : (idealizerSubcategory F hF_faith).Hom x y) : A.Hom y y →L[ℂ] A.Hom x y :=
  LinearMap.mkContinuous
    ({ toFun := fun b ↦ Classical.choose (d.2.2 y b)
       map_add' := fun b₁ b₂ ↦ hF_faith <|
         (Classical.choose_spec (d.2.2 y (b₁ + b₂))).symm.trans <|
           (congrArg (·.comp d.1) (F.map_add b₁ b₂)).trans <|
             (B.hilbCategory.add_comp _ _ d.1).trans <| (congrArg₂ (· + ·)
               (Classical.choose_spec (d.2.2 y b₁))
               (Classical.choose_spec (d.2.2 y b₂))).trans (F.map_add _ _).symm
       map_smul' := fun c b ↦ hF_faith <|
         (Classical.choose_spec (d.2.2 y (c • b))).symm.trans <|
           (congrArg (·.comp d.1) (F.map_smul c b)).trans <|
             (B.hilbCategory.smul_comp c _ d.1).trans <|
               (congrArg (c • ·) (Classical.choose_spec (d.2.2 y b))).trans
                 (F.map_smul c _).symm }
      : A.Hom y y →ₗ[ℂ] A.Hom x y)
    ‖d.1‖ fun b ↦ (F.norm_map_eq_of_faithful hF_faith _).symm.le.trans <|
      ((congrArg norm (Classical.choose_spec (d.2.2 y b)).symm).le.trans
        (B.hilbCategory.norm_comp_le (F.map b) d.1)).trans_eq
        ((mul_comm _ _).trans (congrArg (‖d.1‖ * ·) (F.norm_map_eq_of_faithful hF_faith b)))
lemma idealizer_compat (F : CStarFunctor A B.hilbCategory) (hF_faith : F.IsFaithful)
    {x y : A.Obj} (d : (idealizerSubcategory F hF_faith).Hom x y) (a : A.Hom x x)
    (b : A.Hom y y) :
    A.comp (idealizerRightCLM F hF_faith d b) a = A.comp b (idealizerLeftCLM F hF_faith d a) :=
  hF_faith <| (F.map_comp _ a).trans <|
    (congrArg (·.comp (F.map a)) (Classical.choose_spec (d.2.2 y b)).symm).trans <|
      (B.hilbCategory.comp_assoc (F.map b) d.1 (F.map a)).trans <|
        (congrArg (F.map b).comp (Classical.choose_spec (d.2.1 x a))).trans (F.map_comp b _).symm

/-- Inverse functor `idealizerSubcategory F hF_faith → A.multiplier`. -/
noncomputable def idealizerToMultiplier (F : CStarFunctor A B.hilbCategory)
    (hF_faith : F.IsFaithful) : CStarFunctor (idealizerSubcategory F hF_faith) A.multiplier where
  obj x := x
  map d := ⟨idealizerLeftCLM F hF_faith d, idealizerRightCLM F hF_faith d,
    idealizer_compat F hF_faith d⟩
  map_add d₁ d₂ := MultiplierHom.ext_left <| ContinuousLinearMap.ext fun a ↦ hF_faith <|
    (Classical.choose_spec ((d₁ + d₂).2.1 _ a)).symm.trans <|
      (B.hilbCategory.add_comp d₁.1 d₂.1 (F.map a)).trans <|
        (congrArg₂ (· + ·) (Classical.choose_spec (d₁.2.1 _ a))
          (Classical.choose_spec (d₂.2.1 _ a))).trans (F.map_add _ _).symm
  map_smul c d := MultiplierHom.ext_left <| ContinuousLinearMap.ext fun a ↦ hF_faith <|
    (Classical.choose_spec ((c • d).2.1 _ a)).symm.trans <|
      (B.hilbCategory.smul_comp c d.1 (F.map a)).trans <|
        (congrArg (c • ·) (Classical.choose_spec (d.2.1 _ a))).trans (F.map_smul c _).symm
  map_comp {x y z} d₂ d₁ := MultiplierHom.ext_left <| ContinuousLinearMap.ext fun a ↦
    hF_faith <| by
      let m₂ : MultiplierHom A y z := ⟨idealizerLeftCLM F hF_faith d₂,
        idealizerRightCLM F hF_faith d₂, idealizer_compat F hF_faith d₂⟩
      let m₁ : MultiplierHom A x y := ⟨idealizerLeftCLM F hF_faith d₁,
        idealizerRightCLM F hF_faith d₁, idealizer_compat F hF_faith d₁⟩
      obtain ⟨s, t, -, -, hst, -⟩ := A.exists_comp_left_eq (m₁.left a)
      have hact : m₂.actLeft (m₁.left a) = A.comp (m₂.left s) t :=
        (congrArg m₂.actLeft hst).trans <| (m₂.actLeft_comp s t).trans
          (congrArg (A.comp · t) (m₂.actLeft_eq_left s))
      exact (Classical.choose_spec
        (((idealizerSubcategory F hF_faith).comp d₂ d₁).2.1 x a)).symm.trans <|
        (B.hilbCategory.comp_assoc d₂.1 d₁.1 (F.map a)).trans <|
          (congrArg d₂.1.comp ((Classical.choose_spec (d₁.2.1 x a)).trans
            (congrArg F.map hst))).trans <| (congrArg d₂.1.comp (F.map_comp s t)).trans <|
              (B.hilbCategory.comp_assoc d₂.1 (F.map s) (F.map t)).symm.trans <|
                (congrArg (·.comp (F.map t)) (Classical.choose_spec (d₂.2.1 y s))).trans <|
                  (F.map_comp (m₂.left s) t).symm.trans (congrArg F.map hact.symm)
  map_starHom {_ y} d := MultiplierHom.ext_left <| ContinuousLinearMap.ext fun a ↦ hF_faith <|
    (Classical.choose_spec (((idealizerSubcategory F hF_faith).starHom d).2.1 y a)).symm.trans <|
      (congrArg d.1.symm.comp ((congrArg B.hilbCategory.starHom (F.map_starHom a)).trans
        (B.hilbCategory.starHom_involutive (F.map a))).symm).trans <|
        (B.hilbCategory.starHom_comp (F.map (A.starHom a)) d.1).symm.trans <|
          (congrArg B.hilbCategory.starHom (Classical.choose_spec (d.2.2 y (A.starHom a)))).trans
            (F.map_starHom _).symm
lemma idealizerToMultiplier_comp_multiplierToIdealizer_map (F : CStarFunctor A B.hilbCategory)
    (hF_faith : F.IsFaithful) (hF_nd : F.IsNonDegenerateBimodule) {x y : A.Obj}
    (m : A.multiplier.Hom x y) :
    (F.idealizerToMultiplier hF_faith).map ((F.multiplierToIdealizer hF_faith hF_nd).map m) = m :=
  MultiplierHom.ext_left <| ContinuousLinearMap.ext fun a ↦ hF_faith <|
    (Classical.choose_spec (((F.multiplierToIdealizer hF_faith hF_nd).map m).2.1 x a)).symm.trans
      <| (extendToMultiplierHilb_map_comp_kappa F hF_nd m a).trans
        (congrArg F.map (m.actLeft_eq_left a))
lemma multiplierToIdealizer_comp_idealizerToMultiplier_map (F : CStarFunctor A B.hilbCategory)
    (hF_faith : F.IsFaithful) (hF_nd : F.IsNonDegenerateBimodule) {x y : A.Obj}
    (d : (idealizerSubcategory F hF_faith).Hom x y) :
    (F.multiplierToIdealizer hF_faith hF_nd).map ((F.idealizerToMultiplier hF_faith).map d) = d :=
  Subtype.ext <| AdjointableOp.ext fun z ↦ eq_of_eq_on_bimoduleActionSpan hF_nd
    (((F.multiplierToIdealizer hF_faith hF_nd).map
      ((F.idealizerToMultiplier hF_faith).map d)).1.app z).continuous (d.1.app z).continuous
    (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ h₁ ↦ by simp [h₁]) (by simp)
    fun _ a e ↦ by
      let m : A.multiplier.Hom x y := (F.idealizerToMultiplier hF_faith).map d
      obtain ⟨s, t, -, -, hst, -⟩ := A.exists_comp_left_eq a
      have h3 : ((F.extendToMultiplierHilb hF_nd).map m).comp (F.map a) = d.1.comp (F.map a) :=
        ((extendToMultiplierHilb_map_comp_kappa F hF_nd m a).trans
          (congrArg F.map ((congrArg m.actLeft hst).trans ((m.actLeft_comp s t).trans
            (congrArg (A.comp · t) (m.actLeft_eq_left s)))))).trans <|
          (F.map_comp (m.left s) t).trans <| (congrArg (·.comp (F.map t))
            (Classical.choose_spec (d.2.1 x s)).symm).trans <|
            (B.hilbCategory.comp_assoc d.1 (F.map s) (F.map t)).trans
              ((congrArg d.1.comp (F.map_comp s t).symm).trans
                (congrArg (d.1.comp ∘ F.map) hst.symm))
      exact (AdjointableOp.comp_app _ (F.map a) z e).symm.trans <|
        (congrArg (fun T : AdjointableOp _ (F.obj y) ↦ T.app z e) h3).trans
          (AdjointableOp.comp_app d.1 (F.map a) z e)

/-- For a faithful non-degenerate right Hilbert bimodule `F : A → B.hilbCategory`, `A.multiplier`
is unitarily equivalent (and strictly isomorphic on objects) to `idealizerSubcategory F hF_faith`,
extending `F` (`\label{idealizerlemma}`, `\label{prop:csc-multiplier-compact-hilb}`(ii)). -/
noncomputable def multiplierEquivIdealizer (F : CStarFunctor A B.hilbCategory)
    (hF_faith : F.IsFaithful) (hF_nd : F.IsNonDegenerateBimodule) :
    A.multiplier.UnitaryEquivalence (idealizerSubcategory F hF_faith) :=
  have hΨ_u : (F.idealizerToMultiplier hF_faith).IsUnitalFunctor := fun x ↦
    MultiplierHom.ext_left <| ContinuousLinearMap.ext fun a ↦ hF_faith <|
      (Classical.choose_spec ((id_mem_idealizerHom F x).1 x a)).symm.trans
        (B.hilbCategory.idObj_comp (F.map a))
  { functor := F.multiplierToIdealizer hF_faith hF_nd, inverse := F.idealizerToMultiplier hF_faith
    isUnital_functor := fun x ↦
      (congrArg (F.multiplierToIdealizer hF_faith hF_nd).map (hΨ_u x).symm).trans
        (multiplierToIdealizer_comp_idealizerToMultiplier_map F hF_faith hF_nd _)
    isUnital_inverse := hΨ_u, unitIso := fun x ↦ UnitaryIso.refl A.multiplier x
    unitIso_naturality := fun m ↦ (A.multiplier.idObj_comp m).trans
      ((A.multiplier.comp_idObj _).trans
        (idealizerToMultiplier_comp_multiplierToIdealizer_map F hF_faith hF_nd m)).symm
    counitIso := fun x ↦ UnitaryIso.refl (idealizerSubcategory F hF_faith) x
    counitIso_naturality := fun d ↦ (((idealizerSubcategory F hF_faith).idObj_comp _).trans
      (multiplierToIdealizer_comp_idealizerToMultiplier_map F hF_faith hF_nd d)).trans
      ((idealizerSubcategory F hF_faith).comp_idObj d).symm }
@[simp, grind =] theorem multiplierEquivIdealizer_functor_comp_kappa
    (F : CStarFunctor A B.hilbCategory) (hF_faith : F.IsFaithful)
    (hF_nd : F.IsNonDegenerateBimodule) :
    (F.multiplierEquivIdealizer hF_faith hF_nd).functor.comp (kappa A) =
      idealizerFactor F hF_faith :=
  CStarFunctor.ext rfl <| heq_of_eq <| funext fun _ ↦ funext fun _ ↦
    funext fun a ↦ Subtype.ext (extendToMultiplierHilb_map_kappa F hF_nd a)
theorem multiplierEquivIdealizer_inverse_comp_functor (F : CStarFunctor A B.hilbCategory)
    (hF_faith : F.IsFaithful) (hF_nd : F.IsNonDegenerateBimodule) :
    (F.multiplierEquivIdealizer hF_faith hF_nd).inverse.comp
        (F.multiplierEquivIdealizer hF_faith hF_nd).functor = CStarFunctor.id A.multiplier :=
  CStarFunctor.ext rfl <| heq_of_eq <| funext fun _ ↦ funext fun _ ↦
    funext fun m ↦ idealizerToMultiplier_comp_multiplierToIdealizer_map F hF_faith hF_nd m
theorem multiplierEquivIdealizer_functor_comp_inverse (F : CStarFunctor A B.hilbCategory)
    (hF_faith : F.IsFaithful) (hF_nd : F.IsNonDegenerateBimodule) :
    (F.multiplierEquivIdealizer hF_faith hF_nd).functor.comp
        (F.multiplierEquivIdealizer hF_faith hF_nd).inverse =
      CStarFunctor.id (idealizerSubcategory F hF_faith) :=
  CStarFunctor.ext rfl <| heq_of_eq <| funext fun _ ↦ funext fun _ ↦
    funext fun d ↦ multiplierToIdealizer_comp_idealizerToMultiplier_map F hF_faith hF_nd d
theorem multiplierEquivIdealizer_functor_unique (F : CStarFunctor A B.hilbCategory)
    (hF_faith : F.IsFaithful) (hF_nd : F.IsNonDegenerateBimodule)
    (G : CStarFunctor A.multiplier (idealizerSubcategory F hF_faith))
    (hG : G.comp (kappa A) = idealizerFactor F hF_faith) :
    G = (F.multiplierEquivIdealizer hF_faith hF_nd).functor := by
  have hobj : G.obj = fun x ↦ x := funext fun x ↦ congr_fun (congrArg CStarFunctor.obj hG) x
  cases G with | mk obj map map_add map_smul map_comp map_starHom =>
  dsimp only at hobj; subst hobj
  let G' : CStarFunctor A.multiplier (idealizerSubcategory F hF_faith) :=
    ⟨fun x ↦ x, map, map_add, map_smul, map_comp, map_starHom⟩
  have hF_ext : ((idealizerIncl F hF_faith).comp G').comp (kappa A) = F := by
    change (idealizerIncl F hF_faith).comp (G'.comp (kappa A)) = F
    rw [hG, idealizerIncl_comp_idealizerFactor]
  have hincl : (idealizerIncl F hF_faith).comp G' = F.extendToMultiplierHilb hF_nd := by
    refine (bimoduleOnKappaIdeal F).extendFromIdealToHilb_unique
      (bimoduleOnKappaIdeal_isNonDegenerate F hF_nd) _
      (CStarFunctor.ext rfl (heq_of_eq (funext fun x ↦ funext fun y ↦ funext fun k ↦ ?_)))
    obtain ⟨a, ha⟩ := (mem_kappaIdeal_iff A k.1).mp k.2
    rw [show k = ⟨(kappa A).map a, (mem_kappaIdeal_iff A _).mpr ⟨a, rfl⟩⟩ from
      Subtype.ext ha.symm]
    exact (congr_fun (congr_fun (congr_fun (eq_of_heq
      (CStarFunctor.ext_iff.mp hF_ext).2) x) y) a).trans (bimoduleOnKappaIdeal_map_kappa F a).symm
  exact CStarFunctor.ext rfl <| heq_of_eq <| funext fun u ↦ funext fun v ↦ funext fun m ↦
    Subtype.ext (congr_fun (congr_fun (congr_fun (eq_of_heq
      (CStarFunctor.ext_iff.mp hincl).2) u) v) m)

end IdealizerEquivalence
end CStarFunctor

/-! ### Multiplier category of compact operators and disambiguation of non-degeneracy -/

namespace CStarCategory
section MultiplierKHilb
variable (A : CStarCategory.{u, v})

/-- Left-multiplication CLM `K ↦ T ∘ K` on compact hom-spaces induced by
`T : AdjointableOp E F`. -/
noncomputable def hilbLeftCLM {E F : RightHilbertModule A} (T : AdjointableOp E F) :
    A.kHilbCategory.Hom E E →L[ℂ] A.kHilbCategory.Hom E F := LinearMap.mkContinuous
  ({ toFun := fun K ↦ ⟨T.comp K.1, AdjointableOp.IsCompact.comp_left T K.2⟩
     map_add' := fun K₁ K₂ ↦ Subtype.ext (A.hilbCategory.comp_add T K₁.1 K₂.1)
     map_smul' := fun c K ↦ Subtype.ext (A.hilbCategory.comp_smul c T K.1) } :
    A.kHilbCategory.Hom E E →ₗ[ℂ] A.kHilbCategory.Hom E F)
  ‖T‖ fun K ↦ A.hilbCategory.norm_comp_le T K.1
/-- Right-multiplication CLM `K ↦ K ∘ T` on compact hom-spaces induced by
`T : AdjointableOp E F`. -/
noncomputable def hilbRightCLM {E F : RightHilbertModule A} (T : AdjointableOp E F) :
    A.kHilbCategory.Hom F F →L[ℂ] A.kHilbCategory.Hom E F := LinearMap.mkContinuous
  ({ toFun := fun K ↦ ⟨K.1.comp T, AdjointableOp.IsCompact.comp_right K.2 T⟩
     map_add' := fun K₁ K₂ ↦ Subtype.ext (A.hilbCategory.add_comp K₁.1 K₂.1 T)
     map_smul' := fun c K ↦ Subtype.ext (A.hilbCategory.smul_comp c K.1 T) } :
    A.kHilbCategory.Hom F F →ₗ[ℂ] A.kHilbCategory.Hom E F)
  ‖T‖ fun K ↦ (A.hilbCategory.norm_comp_le K.1 T).trans_eq (mul_comm _ _)

/-- Canonical $C^*$-functor `A.hilbCategory → A.kHilbCategory.multiplier` sending an adjointable
operator `T : AdjointableOp E F` to the double centralizer `(K ↦ T ∘ K, K ↦ K ∘ T)`
(`\label{MKA}`, `\label{prop:csc-multiplier-compact-hilb}`(iii)). -/
noncomputable def hilbToMultiplierKHilb :
    CStarFunctor A.hilbCategory A.kHilbCategory.multiplier where
  obj E := E
  map T := ⟨hilbLeftCLM A T, hilbRightCLM A T,
    fun K₁ K₂ ↦ Subtype.ext (A.hilbCategory.comp_assoc K₂.1 T K₁.1)⟩
  map_add _ _ := MultiplierHom.ext_left <| ContinuousLinearMap.ext fun K ↦
    Subtype.ext (A.hilbCategory.add_comp _ _ K.1)
  map_smul _ _ := MultiplierHom.ext_left <| ContinuousLinearMap.ext fun K ↦
    Subtype.ext (A.hilbCategory.smul_comp _ _ K.1)
  map_comp {E F G} S T := MultiplierHom.ext_left <| ContinuousLinearMap.ext fun K ↦ Subtype.ext <|
    by
      obtain ⟨U, V, -, -, hUV, -⟩ := A.kHilbCategory.exists_comp_left_eq (hilbLeftCLM A T K)
      let mS : MultiplierHom A.kHilbCategory F G := ⟨hilbLeftCLM A S, hilbRightCLM A S,
        fun L₁ L₂ ↦ Subtype.ext (A.hilbCategory.comp_assoc L₂.1 S L₁.1)⟩
      have h1 : A.hilbCategory.comp (A.hilbCategory.comp S T) K.1 =
          A.hilbCategory.comp (A.hilbCategory.comp S U.1) V.1 :=
        (A.hilbCategory.comp_assoc S T K.1).trans <| (congrArg (A.hilbCategory.comp S)
          (congrArg Subtype.val hUV)).trans (A.hilbCategory.comp_assoc S U.1 V.1).symm
      exact h1.trans (congrArg Subtype.val <| ((congrArg mS.actLeft hUV).trans <|
        (mS.actLeft_comp U V).trans (congrArg (A.kHilbCategory.comp · V)
          (mS.actLeft_eq_left U))).symm)
  map_starHom T := MultiplierHom.ext_left <| ContinuousLinearMap.ext fun K ↦ Subtype.ext <|
    AdjointableOp.toLarge_injective (by
      change (T.symm.comp K.1).toLarge = (K.1.symm.comp T).symm.toLarge; simp)
@[simp, grind =] lemma hilbToMultiplierKHilb_obj (E : RightHilbertModule A) :
    (hilbToMultiplierKHilb A).obj E = E := rfl
@[simp, grind =] lemma actLeft_hilbToMultiplierKHilb {D E F : RightHilbertModule A}
    (T : AdjointableOp E F) (K : A.kHilbCategory.Hom D E) :
    MultiplierHom.actLeft ((hilbToMultiplierKHilb A).map T : MultiplierHom A.kHilbCategory E F) K =
      ⟨T.comp K.1, AdjointableOp.IsCompact.comp_left T K.2⟩ := by
  let m : MultiplierHom A.kHilbCategory E F := (hilbToMultiplierKHilb A).map T
  obtain ⟨U, V, -, -, hUV, -⟩ := A.kHilbCategory.exists_comp_left_eq K
  exact Subtype.ext <| (congrArg (Subtype.val ∘ m.actLeft) hUV).trans <|
    (congrArg Subtype.val ((m.actLeft_comp U V).trans (congrArg (A.kHilbCategory.comp · V)
      (m.actLeft_eq_left U)))).trans <| (A.hilbCategory.comp_assoc T U.1 V.1).trans
        (congrArg (A.hilbCategory.comp T) (congrArg Subtype.val hUV.symm))

@[simp, grind =] lemma actRight_hilbToMultiplierKHilb {E F G : RightHilbertModule A}
    (T : AdjointableOp E F) (K : A.kHilbCategory.Hom F G) :
    MultiplierHom.actRight ((hilbToMultiplierKHilb A).map T : MultiplierHom A.kHilbCategory E F) K =
      ⟨K.1.comp T, AdjointableOp.IsCompact.comp_right K.2 T⟩ := by
  let m : MultiplierHom A.kHilbCategory E F := (hilbToMultiplierKHilb A).map T
  obtain ⟨U, V, -, -, hUV, -⟩ := A.kHilbCategory.exists_comp_right_eq K
  exact Subtype.ext <| (congrArg (Subtype.val ∘ m.actRight) hUV).trans <|
    (congrArg Subtype.val ((m.actRight_comp U V).trans (congrArg (A.kHilbCategory.comp U ·)
      (m.actRight_eq_right V)))).trans <| (A.hilbCategory.comp_assoc U.1 V.1 T).symm.trans
        (congrArg (fun X ↦ A.hilbCategory.comp X T) (congrArg Subtype.val hUV.symm))

@[simp, grind =] theorem hilbToMultiplierKHilb_comp_kHilbIncl :
    (hilbToMultiplierKHilb A).comp A.kHilbIncl = kappa A.kHilbCategory :=
  CStarFunctor.ext rfl <| heq_of_eq <| funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
    MultiplierHom.ext_left <| ContinuousLinearMap.ext fun _ ↦ Subtype.ext rfl

theorem hilbToMultiplierKHilb_isUnital : (hilbToMultiplierKHilb A).IsUnitalFunctor := fun _ ↦
  MultiplierHom.ext_left <| ContinuousLinearMap.ext fun K ↦
    Subtype.ext (A.hilbCategory.idObj_comp K.1)

/-- Canonical $C^*$-functor `A.kHilbCategory.multiplier → A.hilbCategory` extending `A.kHilbIncl`
along `kappa A.kHilbCategory` (`\label{MKA}`, `\label{prop:csc-multiplier-compact-hilb}`(iii)). -/
noncomputable def multiplierKHilbToHilb : CStarFunctor A.kHilbCategory.multiplier A.hilbCategory :=
  A.kHilbIncl.extendToMultiplierHilb A.kHilbIncl_isNonDegenerateBimodule

@[simp, grind =] lemma multiplierKHilbToHilb_obj (E : RightHilbertModule A) :
    (multiplierKHilbToHilb A).obj E = E := rfl

@[simp, grind =] theorem multiplierKHilbToHilb_comp_kappa :
    (multiplierKHilbToHilb A).comp (kappa A.kHilbCategory) = A.kHilbIncl :=
  A.kHilbIncl.extendToMultiplierHilb_comp_kappa A.kHilbIncl_isNonDegenerateBimodule

lemma multiplierKHilbToHilb_map_hilbToMultiplierKHilb {E F : RightHilbertModule A}
    (T : AdjointableOp E F) : (multiplierKHilbToHilb A).map ((hilbToMultiplierKHilb A).map T) = T :=
  sub_eq_zero.mp <| A.kHilbIdeal_isEssential _ fun _ K hK ↦
    (A.hilbCategory.sub_comp _ T K).trans <| sub_eq_zero.mpr <|
      (CStarFunctor.extendToMultiplierHilb_map_comp_kappa A.kHilbIncl
        A.kHilbIncl_isNonDegenerateBimodule ((hilbToMultiplierKHilb A).map T) ⟨K, hK⟩).trans
        (congrArg Subtype.val (actLeft_hilbToMultiplierKHilb A T ⟨K, hK⟩))

lemma hilbToMultiplierKHilb_map_multiplierKHilbToHilb {E F : RightHilbertModule A}
    (m : A.kHilbCategory.multiplier.Hom E F) :
    (hilbToMultiplierKHilb A).map ((multiplierKHilbToHilb A).map m) = m :=
  MultiplierHom.ext_left <| ContinuousLinearMap.ext fun K ↦ Subtype.ext <|
    (CStarFunctor.extendToMultiplierHilb_map_comp_kappa A.kHilbIncl
      A.kHilbIncl_isNonDegenerateBimodule m K).trans (congrArg Subtype.val (m.actLeft_eq_left K))

@[simp, grind =] theorem multiplierKHilbToHilb_comp_hilbToMultiplierKHilb :
    (multiplierKHilbToHilb A).comp (hilbToMultiplierKHilb A) = CStarFunctor.id A.hilbCategory :=
  CStarFunctor.ext rfl <| heq_of_eq <| funext fun _ ↦ funext fun _ ↦ funext fun T ↦
    multiplierKHilbToHilb_map_hilbToMultiplierKHilb A T

@[simp, grind =] theorem hilbToMultiplierKHilb_comp_multiplierKHilbToHilb :
    (hilbToMultiplierKHilb A).comp (multiplierKHilbToHilb A) =
      CStarFunctor.id A.kHilbCategory.multiplier :=
  CStarFunctor.ext rfl <| heq_of_eq <| funext fun _ ↦ funext fun _ ↦ funext fun m ↦
    hilbToMultiplierKHilb_map_multiplierKHilbToHilb A m

theorem multiplierKHilbToHilb_isUnital : (multiplierKHilbToHilb A).IsUnitalFunctor := fun E ↦
  (congrArg (multiplierKHilbToHilb A).map (hilbToMultiplierKHilb_isUnital A E).symm).trans
    (multiplierKHilbToHilb_map_hilbToMultiplierKHilb A (AdjointableOp.id E))

/-- Canonical unitary equivalence `A.kHilbCategory.multiplier ≃ᵤ A.hilbCategory`
(`\label{MKA}`, `\label{prop:csc-multiplier-compact-hilb}`(iii)). -/
noncomputable def multiplierKHilbEquiv :
    A.kHilbCategory.multiplier.UnitaryEquivalence A.hilbCategory where
  functor := multiplierKHilbToHilb A; inverse := hilbToMultiplierKHilb A
  isUnital_functor := multiplierKHilbToHilb_isUnital A
  isUnital_inverse := hilbToMultiplierKHilb_isUnital A
  unitIso := fun E ↦ UnitaryIso.refl A.kHilbCategory.multiplier E
  unitIso_naturality := fun m ↦ (A.kHilbCategory.multiplier.idObj_comp m).trans
    ((A.kHilbCategory.multiplier.comp_idObj _).trans
      (hilbToMultiplierKHilb_map_multiplierKHilbToHilb A m)).symm
  counitIso := fun E ↦ UnitaryIso.refl A.hilbCategory E
  counitIso_naturality := fun T ↦ ((A.hilbCategory.idObj_comp _).trans
    (multiplierKHilbToHilb_map_hilbToMultiplierKHilb A T)).trans (A.hilbCategory.comp_idObj T).symm

end MultiplierKHilb
end CStarCategory

namespace CStarFunctor
open CStarCategory

private lemma tendsto_actLeft_hilbToMultiplierKHilb_iff {B : CStarCategory.{u, v}}
    {D E : RightHilbertModule B} {ι : Type*} {T : ι → AdjointableOp E E} {l : Filter ι}
    (K : B.kHilbCategory.Hom D E) :
    Tendsto (fun i ↦ B.hilbCategory.comp (T i) K.1) l
        (𝓝 (B.hilbCategory.comp (AdjointableOp.id E) K.1)) ↔
      Tendsto (fun i ↦ MultiplierHom.actLeft ((B.hilbToMultiplierKHilb).map (T i)) K) l
        (𝓝 ((B.kHilbCategory.multiplier.idObj E).actLeft K)) := by
  have heq : (fun i ↦ MultiplierHom.actLeft ((B.hilbToMultiplierKHilb).map (T i) :
        MultiplierHom B.kHilbCategory E E) K) =
      fun i ↦ (⟨(T i).comp K.1, AdjointableOp.IsCompact.comp_left (T i) K.2⟩ :
        B.kHilbCategory.Hom D E) := funext fun i ↦ actLeft_hilbToMultiplierKHilb B (T i) K
  have hid : B.hilbCategory.comp (AdjointableOp.id E) K.1 = K.1 :=
    AdjointableOp.ext fun _ _ ↦ by simp
  have hid2 : MultiplierHom.actLeft (B.kHilbCategory.multiplier.idObj E) K = K :=
    MultiplierHom.actLeft_id (A := B.kHilbCategory) K
  rw [hid, hid2]
  change Tendsto (fun i ↦ (T i).comp K.1) l (𝓝 K.1) ↔ _
  rw [show (fun i ↦ MultiplierHom.actLeft (B.hilbToMultiplierKHilb.map (T i)) K) =
    fun i ↦ (⟨(T i).comp K.1, AdjointableOp.IsCompact.comp_left (T i) K.2⟩ :
      B.kHilbCategory.Hom D E) from heq]
  exact (tendsto_subtype_rng (X := AdjointableOp D E) (p := (·.IsCompact))
    (f := fun i ↦ (⟨(T i).comp K.1, AdjointableOp.IsCompact.comp_left (T i) K.2⟩ :
      B.kHilbCategory.Hom D E)) (l := l) (x := K)).symm

private lemma tendsto_actRight_hilbToMultiplierKHilb_iff {B : CStarCategory.{u, v}}
    {E G : RightHilbertModule B} {ι : Type*} {T : ι → AdjointableOp E E} {l : Filter ι}
    (K : B.kHilbCategory.Hom E G) :
    Tendsto (fun i ↦ B.hilbCategory.comp K.1 (T i)) l
        (𝓝 (B.hilbCategory.comp K.1 (AdjointableOp.id E))) ↔
      Tendsto (fun i ↦ MultiplierHom.actRight ((B.hilbToMultiplierKHilb).map (T i)) K) l
        (𝓝 ((B.kHilbCategory.multiplier.idObj E).actRight K)) := by
  have heq : (fun i ↦ MultiplierHom.actRight ((B.hilbToMultiplierKHilb).map (T i) :
        MultiplierHom B.kHilbCategory E E) K) =
      fun i ↦ (⟨K.1.comp (T i), AdjointableOp.IsCompact.comp_right K.2 (T i)⟩ :
        B.kHilbCategory.Hom E G) := funext fun i ↦ actRight_hilbToMultiplierKHilb B (T i) K
  have hid : B.hilbCategory.comp K.1 (AdjointableOp.id E) = K.1 :=
    AdjointableOp.ext fun _ _ ↦ by simp
  have hid2 : MultiplierHom.actRight (B.kHilbCategory.multiplier.idObj E) K = K :=
    MultiplierHom.actRight_id (A := B.kHilbCategory) K
  rw [hid, hid2]
  change Tendsto (fun i ↦ K.1.comp (T i)) l (𝓝 K.1) ↔ _
  rw [show (fun i ↦ MultiplierHom.actRight (B.hilbToMultiplierKHilb.map (T i)) K) =
    fun i ↦ (⟨K.1.comp (T i), AdjointableOp.IsCompact.comp_right K.2 (T i)⟩ :
      B.kHilbCategory.Hom E G) from heq]
  exact (tendsto_subtype_rng (X := AdjointableOp E G) (p := (·.IsCompact))
    (f := fun i ↦ (⟨K.1.comp (T i), AdjointableOp.IsCompact.comp_right K.2 (T i)⟩ :
      B.kHilbCategory.Hom E G)) (l := l) (x := K)).symm

/-- Disambiguation of non-degeneracy (Corollary lines 1312–1317): a right Hilbert bimodule
`F : CStarFunctor A B.hilbCategory` is non-degenerate in the bimodule sense if and only if
`B.hilbToMultiplierKHilb.comp F : CStarFunctor A B.kHilbCategory.multiplier` is non-degenerate in
the multiplier-category sense. -/
theorem isNonDegenerateBimodule_iff_isNonDegenerate_multiplierKHilb
    {A : CStarCategory.{u₁, v₁}} {B : CStarCategory.{u₂, v₂}}
    (F : CStarFunctor A B.hilbCategory) :
    F.IsNonDegenerateBimodule ↔ ((B.hilbToMultiplierKHilb).comp F).IsNonDegenerate := by
  rw [F.isNonDegenerateBimodule_iff_tendstoStrong_approxUnit,
    isNonDegenerate_iff_tendsto_ultrastrong]
  refine forall_congr' fun x ↦ forall_congr' fun l ↦ forall_congr' fun _ ↦
    forall_congr' fun ⟨K₀, hK₀⟩ ↦ ?_
  rw [AdjointableOp.tendstoStrong_iff_tendstoRelative_of_bdd
      ⟨K₀, hK₀.mono fun u hu ↦ (F.norm_map_le u).trans hu⟩,
    B.kHilbIdeal.tendsto_relativeTopology_iff, B.kHilbCategory.tendsto_ultrastrong_iff]
  exact and_congr
    (forall_congr' fun _ ↦ forall_congr' fun K ↦ tendsto_actLeft_hilbToMultiplierKHilb_iff K)
    (forall_congr' fun _ ↦ forall_congr' fun K ↦ tendsto_actRight_hilbToMultiplierKHilb_iff K)

end CStarFunctor

/-! ### Non-vacuity and sharpness witnesses -/

namespace CStarCategory
section Witnesses
open scoped ZeroAtInfty

/-- Positive `[Nontrivial]` witness for `IsStrongContinuousOnBounded`: the identity functor on
`(ofCStarAlgebra ℂ).hilbCategory` is strongly continuous on bounded subsets. -/
theorem isStrongContinuousOnBounded_id_complex :
    let A := ofCStarAlgebra.{0, 0} ℂ
    Nontrivial ((A.repModule PUnit.unit).carrier PUnit.unit) ∧
      (CStarFunctor.id A.hilbCategory).IsStrongContinuousOnBounded :=
  ⟨inferInstanceAs (Nontrivial ℂ), CStarFunctor.isStrongContinuousOnBounded_id _⟩

private lemma yoneda_rep_eq_self {A : CStarCategory.{u, v}} (E : RightHilbertModule A)
    (T : A.hilbCategory.Hom E E) :
    (A.hilbCategory.yonedaFunctor.map T).app E (A.hilbCategory.idObj E) = T :=
  (yonedaFunctor_map_app A.hilbCategory T E (A.hilbCategory.idObj E)).trans
    (A.hilbCategory.comp_idObj T)

/-- Negative `[Nontrivial]` witness for `IsStrongContinuousOnBounded`: on
`A := ofCStarAlgebra C₀(ℕ, ℂ)`, `A.hilbCategory.yonedaFunctor` fails strong continuity on
norm-bounded subsets. -/
theorem not_isStrongContinuousOnBounded_yoneda_zeroAtInfty_nat :
    let A := ofCStarAlgebra.{0, 0} C₀(ℕ, ℂ)
    Nontrivial ((A.repModule PUnit.unit).carrier PUnit.unit) ∧
      ¬ A.hilbCategory.yonedaFunctor.IsStrongContinuousOnBounded := by
  intro A; obtain ⟨hnt, hnotcomp, -⟩ := not_isCompact_id_repModule_zeroAtInfty_nat
  refine ⟨hnt, fun hcont ↦ hnotcomp ?_⟩
  let E : RightHilbertModule A := A.repModule PUnit.unit
  let idE : A.hilbCategory.Hom E E := AdjointableOp.id E
  have hl := CStarAlgebra.increasingApproximateUnit (A.kHilbCategory.Hom E E)
  have h1 := (hcont.tendstoStrong ⟨1, hl.eventually_norm⟩
    (AdjointableOp.tendstoStrong_of_approxUnit_compact hl.toIsApproximateUnit)).1 E idE
  have h1' : Tendsto (fun U : A.kHilbCategory.Hom E E ↦
        (A.hilbCategory.yonedaFunctor.map U.1).app E (A.hilbCategory.idObj E))
      (CStarAlgebra.approximateUnit (A.kHilbCategory.Hom E E))
      (𝓝 ((A.hilbCategory.yonedaFunctor.map idE).app E (A.hilbCategory.idObj E))) := h1
  rw [yoneda_rep_eq_self E idE] at h1'
  have h2 : Tendsto (fun U : A.kHilbCategory.Hom E E ↦ U.1)
      (CStarAlgebra.approximateUnit (A.kHilbCategory.Hom E E)) (𝓝 idE) :=
    h1'.congr fun U ↦ yoneda_rep_eq_self E U.1
  exact (AdjointableOp.isClosed_compactSubmodule E E).mem_of_tendsto h2
    (Eventually.of_forall fun U ↦ U.2)

/-- Positive `[Nontrivial]` witness for `IsNonDegenerateBimodule`: `kHilbIncl` on
`ofCStarAlgebra ℂ` is non-degenerate. -/
theorem kHilbIncl_isNonDegenerateBimodule_complex :
    let A := ofCStarAlgebra.{0, 0} ℂ
    Nontrivial ((A.repModule PUnit.unit).carrier PUnit.unit) ∧
      A.kHilbIncl.IsNonDegenerateBimodule :=
  ⟨inferInstanceAs (Nontrivial ℂ), kHilbIncl_isNonDegenerateBimodule _⟩

/-- Negative `[Nontrivial]` witness for `IsNonDegenerateBimodule`: the zero functor
`ofCStarAlgebra ℂ → (ofCStarAlgebra ℂ).hilbCategory` fails `IsNonDegenerateBimodule`. -/
theorem not_isNonDegenerateBimodule_zeroFunctor_complex :
    let A := ofCStarAlgebra.{0, 0} ℂ
    Nontrivial ((A.repModule PUnit.unit).carrier PUnit.unit) ∧
      ∃ F : CStarFunctor A A.hilbCategory, ¬ F.IsNonDegenerateBimodule := by
  intro A; let x0 : A.Obj := PUnit.unit; let E : RightHilbertModule A := A.repModule x0
  let Z : CStarFunctor A A.hilbCategory :=
    { obj := fun _ ↦ E, map := fun _ ↦ 0, map_add := fun _ _ ↦ by simp,
      map_smul := fun _ _ ↦ by simp,
      map_comp := fun _ _ ↦ (A.hilbCategory.zero_comp (0 : AdjointableOp E E)).symm,
      map_starHom := fun _ ↦ (A.hilbCategory.starHom_zero (x := E) (y := E)).symm }
  refine ⟨inferInstanceAs (Nontrivial ℂ), Z, fun hZ ↦ ?_⟩
  have hsub : Z.bimoduleActionSpan x0 x0 ≤ (⊥ : Submodule ℂ (E.carrier x0)) :=
    Submodule.span_le.mpr (by rintro _ ⟨_, _, _, rfl⟩; simp [Z])
  have htop : (⊥ : Submodule ℂ (E.carrier x0)).topologicalClosure = ⊤ :=
    eq_top_iff.mpr ((hZ x0 x0).symm.le.trans (Submodule.topologicalClosure_mono hsub))
  have h1 : ((1 : ℂ) : E.carrier x0) ∈ closure ({(0 : E.carrier x0)} : Set (E.carrier x0)) :=
    (SetLike.ext_iff.mp htop (1 : ℂ)).mpr trivial
  rw [isClosed_singleton.closure_eq] at h1; exact one_ne_zero (show (1 : ℂ) = 0 from h1)

end Witnesses
end CStarCategory
