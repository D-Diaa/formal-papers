/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroupDeformation
public import PaperLib.NumberTheory.GaloisDeformation.SelmerCondition
public import PaperLib.NumberTheory.GaloisDeformation.SmoothCrystLocal
public import PaperLib.NumberTheory.GaloisDeformation.UnitaryCrystallineSelmer
public import PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.CrystallineTangentDim
public import PaperLib.RingTheory.RegularLocalRing.PowerSeries

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.GaloisDeformation.TruncatedPolynomial
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Fontaine–Laffaille Crystalline Local Framed Lifting Rings and Tangent Comparisons

Develops formal smoothness, relative dimension $n^2 + d_v \frac{n(n-1)}{2}$, and Galois tangent
comparisons with $H^1_f(G_{E_v}, \mathrm{ad}\,\bar{r})$ for Fontaine–Laffaille crystalline local
framed lifting rings $R_v^{\square,\mathrm{cris}}$ at places $v \mid \ell$ with regular Hodge–Tate
weights, building on `PolarizedGroupDeformation`, `SelmerCondition`, `SmoothCrystLocal`,
`UnitaryCrystallineSelmer`, `FontaineLaffaille.CrystallineTangentDim`, and
`RegularLocalRing.PowerSeries`.

## Main definitions
* `IsFormallySmoothFunctor`, `formalPowerSeriesFunctor`, `crystallinePowerSeriesRing`.
* `CrystFLH0`, `CrystFLH1`, `FramedFLTangent`, `framedFLTangentSplitEquiv`,
  `framedFLTangentCoordEquiv`.
* `framedConditionSubfunctor`, `localH1Submodule`, `localZ1Submodule`, `adjointH0Submodule`,
  `polarizedFramedConditionSubfunctor`, `polarizedLocalH1Submodule`, `polarizedAdjointH0Submodule`.
* `multiPlaceFormalPowerSeriesFunctor`, `multiPlaceFormalPowerSeriesIso`.

## Main results
* `isFormallySmoothFunctor_formalPowerSeriesFunctor`, `formalPowerSeriesTangentEquiv`,
  `eq_of_formalPowerSeriesFunctor_iso`, `crystallinePowerSeriesRing_regular_krullDim_ufd`,
  `crystallinePowerSeriesRing_dvr_krullDim`.
* `flH0ToFraming_injective`, `ker_framingToFramedFLTangent_eq_range`,
  `ker_framedFLTangentToH1_eq_range`, `framedFLTangentToH1_surjective`,
  `finrank_framedFLTangent_regular`, `finrank_fontaineLaffaille_framed_balance`.
* `framedCondition_tangent_exact`, `finrank_framedConditionTangent_add_finrank_H0`,
  `crystalline_framed_tangent_comparison`, `crystalline_framed_relDim_rigidity`,
  `polarizedFramedCondition_tangent_exact`, `splitPlace_polarizedFramed_smooth_and_dim`,
  `rankThree_flRange_crystalline_local_ring`.
* `thorne_localCrystalline_patching_dimension`, `not_isFormallySmoothFunctor_corep_dualNumbers`.

## References
* L. Clozel, M. Harris, and R. Taylor, Publ. Math. IHÉS **108** (2008), 1–181.
* J.-M. Fontaine and G. Laffaille, Ann. Sci. ÉNS **15** (1982), 547–608.
* M. Kisin, J. Amer. Math. Soc. **21** (2008), 513–546.
* M. Schlessinger, Trans. Amer. Math. Soc. **130** (1968), 208–222.
* J. Thorne, J. Inst. Math. Jussieu **11** (2012), 855–920.
-/

public section
open CategoryTheory IsLocalRing Matrix Module TauCeti.Deformation DualNumber TrivSqZeroExt
open _root_.GaloisDeformation
open NumberTheory.GaloisDeformation.SmoothCrystLocal
open PaperLib.GaloisDeformation
namespace PaperLib.NumberTheory.GaloisDeformation.ThornePatching
/-! ### Section 1: Formal Smoothness and Smooth Formal Power Series Lifting Rings -/
section FormalPowerSeriesLifting
universe u v w

/-- A covariant functor $F : \mathcal{C}_\Lambda \to \mathsf{Set}$ is *formally smooth* over
$\Lambda$ if $F(f) : F(A') \to F(A)$ is surjective for every surjective morphism $f : A' \to A$
in `ArtinLocalAlg Λ k`. -/
@[expose] def IsFormallySmoothFunctor {Λ : Type u} [CommRing Λ] {k : Type v} [Field k]
    [Algebra Λ k] (F : ArtinLocalAlg Λ k ⥤ Type w) : Prop :=
  ∀ {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A),
    Function.Surjective f.hom.left.hom → Function.Surjective (F.map f)

/-- `IsFormallySmoothFunctor` is invariant under natural isomorphism. -/
theorem isFormallySmoothFunctor_iff_of_iso {Λ : Type u} [CommRing Λ] {k : Type v} [Field k]
    [Algebra Λ k] {F G : ArtinLocalAlg Λ k ⥤ Type w} (e : F ≅ G) :
    IsFormallySmoothFunctor F ↔ IsFormallySmoothFunctor G := by
  have hdir : ∀ {F₁ F₂ : ArtinLocalAlg Λ k ⥤ Type w}, (F₁ ≅ F₂) →
      IsFormallySmoothFunctor F₁ → IsFormallySmoothFunctor F₂ :=
    fun {F₁ F₂} iso hF₁ {_ _} f hf y ↦ by
      obtain ⟨x', hx'⟩ := hF₁ f hf (iso.inv.app _ y)
      refine ⟨iso.hom.app _ x', ?_⟩
      have hnat := congrArg (fun g ↦ g x') (iso.hom.naturality f)
      have hinv := congrArg (fun g ↦ g y) (iso.inv_hom_id_app _)
      exact hnat.symm.trans ((congrArg (iso.hom.app _) hx').trans hinv)
  exact ⟨hdir e, hdir e.symm⟩
/-- Every formally smooth functor lifts points across small extensions in `ArtinLocalAlg`. -/
theorem IsFormallySmoothFunctor.surjective_of_isSmallExtension {Λ : Type u} [CommRing Λ]
    {k : Type v} [Field k] [Algebra Λ k] {F : ArtinLocalAlg Λ k ⥤ Type w}
    (hF : IsFormallySmoothFunctor F) {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A)
    (hf : ArtinLocalAlg.IsSmallExtension f) : Function.Surjective (F.map f) := hF f hf.surjective
/-- Smooth formal power series functor $\mathrm{Spf}(\mathcal{O}\llbracket X_1, \dots, X_d
\rrbracket) : \mathcal{C}_{\mathcal{O}} \to \mathsf{Set}$, sending $A \mapsto \mathfrak{m}_A^d$. -/
@[expose] def formalPowerSeriesFunctor (𝒪 : Type u) [CommRing 𝒪] (k : Type v) [Field k]
    [Algebra 𝒪 k] (d : ℕ) : ArtinLocalAlg 𝒪 k ⥤ Type v where
  obj A := Fin d → maximalIdeal A.obj.left
  map f := TypeCat.ofHom fun x i ↦ maximalIdealFunctor.map f (x i)
  map_id _ := by ext x i; rfl
  map_comp _ _ := by ext x i; rfl
/-- Evaluation of `formalPowerSeriesFunctor` on morphisms. -/
@[simp] theorem formalPowerSeriesFunctor_map_apply {𝒪 : Type u} [CommRing 𝒪] {k : Type v}
    [Field k] [Algebra 𝒪 k] {d : ℕ} {A B : ArtinLocalAlg 𝒪 k} (f : A ⟶ B)
    (x : (formalPowerSeriesFunctor 𝒪 k d).obj A) (i : Fin d) :
    ((formalPowerSeriesFunctor 𝒪 k d).map f x i : B.obj.left) =
      f.hom.left.hom (x i : A.obj.left) := rfl
/-- `formalPowerSeriesFunctor 𝒪 k d` satisfies Schlessinger's Condition $(H_0)$. -/
instance instIsPredeformationFunctorFormalPowerSeriesFunctor (𝒪 : Type u) [CommRing 𝒪]
    (k : Type v) [Field k] [Algebra 𝒪 k] (d : ℕ) :
    IsPredeformationFunctor (formalPowerSeriesFunctor 𝒪 k d) where
  nonempty_residue := ⟨fun _ ↦ 0⟩
  subsingleton_residue :=
    ⟨fun x y ↦ funext fun i ↦
      @Subsingleton.elim _
        (inferInstance :
          IsPredeformationFunctor (maximalIdealFunctor (Λ := 𝒪) (k := k))).subsingleton_residue
        (x i) (y i)⟩
/-- `formalPowerSeriesFunctor 𝒪 k d` preserves surjective pullbacks ($(H_1)$, $(H_2)$, $(H_4)$). -/
instance instPreservesSurjectivePullbacksFormalPowerSeriesFunctor (𝒪 : Type u) [CommRing 𝒪]
    (k : Type v) [Field k] [Algebra 𝒪 k] (d : ℕ) :
    PreservesSurjectivePullbacks (formalPowerSeriesFunctor 𝒪 k d) where
  bijective_pullbackComparison {A' A'' A} f g hg := by
    refine ⟨fun x₁ x₂ h ↦ funext fun i ↦ Subtype.ext (Subtype.ext (Prod.ext ?_ ?_)), ?_⟩
    · simpa using congrArg Subtype.val (congrFun (congrArg (fun p ↦ p.1.1) h) i)
    · simpa using congrArg Subtype.val (congrFun (congrArg (fun p ↦ p.1.2) h) i)
    · rintro ⟨⟨x', x''⟩, hx⟩
      refine ⟨fun i ↦ ⟨⟨((x' i).1, (x'' i).1), congrArg Subtype.val (congrFun hx i)⟩,
        (ArtinLocalAlg.mem_maximalIdeal_pullback_iff hg).mpr (x' i).2⟩,
        FiberProductSet.ext
          (funext fun _ ↦ Subtype.ext (ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg _))
          (funext fun _ ↦ Subtype.ext (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg _))⟩
/-- **Formal smoothness of $\mathrm{Spf}(\mathcal{O}\llbracket X_1, \dots, X_d \rrbracket)$**. -/
theorem isFormallySmoothFunctor_formalPowerSeriesFunctor (𝒪 : Type u) [CommRing 𝒪]
    (k : Type v) [Field k] [Algebra 𝒪 k] (d : ℕ) :
    IsFormallySmoothFunctor (formalPowerSeriesFunctor 𝒪 k d) := fun f hf x ↦ by
  choose y hy using fun i : Fin d ↦ maximalIdeal_map_surjective_of_surjective f hf (x i).1 (x i).2
  exact ⟨fun i ↦ ⟨y i, (hy i).1⟩, funext fun i ↦ Subtype.ext (hy i).2⟩
/-- Coordinate projection `formalPowerSeriesFunctor 𝒪 k d ⟶ maximalIdealFunctor`. -/
@[expose] def formalPowerSeriesCoordNatTrans (𝒪 : Type u) [CommRing 𝒪] (k : Type v) [Field k]
    [Algebra 𝒪 k] (d : ℕ) (i : Fin d) :
    formalPowerSeriesFunctor 𝒪 k d ⟶ maximalIdealFunctor (Λ := 𝒪) (k := k) where
  app _ := TypeCat.ofHom fun x ↦ x i
/-- Canonical $k$-linear isomorphism `TangentSpace (formalPowerSeriesFunctor 𝒪 k d) ≃ₗ[k] k^d`. -/
@[expose] noncomputable def formalPowerSeriesTangentEquiv (𝒪 : Type u) [CommRing 𝒪]
    (k : Type v) [Field k] [Algebra 𝒪 k] (d : ℕ) :
    TangentSpace (formalPowerSeriesFunctor 𝒪 k d) ≃ₗ[k] (Fin d → k) :=
  let toL : TangentSpace (formalPowerSeriesFunctor 𝒪 k d) →ₗ[k] (Fin d → k) :=
    LinearMap.pi fun i ↦ (maximalIdealTangentLinearEquiv (Λ := 𝒪) (k := k)).toLinearMap.comp
      (tangentLinearMap (formalPowerSeriesCoordNatTrans 𝒪 k d i))
  LinearEquiv.ofBijective toL ⟨fun v₁ v₂ h ↦ TangentSpace.ext <| funext fun i ↦
      Subtype.ext <| TrivSqZeroExt.ext
        ((ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mp (v₁.val i).2).trans
          (ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mp (v₂.val i).2).symm)
        (congrFun h i),
    fun c ↦ ⟨⟨fun i ↦ ⟨inr (c i),
      ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mpr (fst_inr k (c i))⟩⟩, rfl⟩⟩
/-- Evaluation of `formalPowerSeriesTangentEquiv` on tangent vectors via dual-number `snd`. -/
@[simp] theorem formalPowerSeriesTangentEquiv_apply {𝒪 : Type u} [CommRing 𝒪] {k : Type v}
    [Field k] [Algebra 𝒪 k] {d : ℕ}
    (v : TangentSpace (formalPowerSeriesFunctor 𝒪 k d)) (i : Fin d) :
    formalPowerSeriesTangentEquiv 𝒪 k d v i = ((v.val i).1 : k[ε]).snd := rfl
/-- `formalPowerSeriesFunctor 𝒪 k d` satisfies Schlessinger's Condition $(H_3)$. -/
instance instSatisfiesH3FormalPowerSeriesFunctor (𝒪 : Type u) [CommRing 𝒪] (k : Type v)
    [Field k] [Algebra 𝒪 k] (d : ℕ) : SatisfiesH3 (formalPowerSeriesFunctor 𝒪 k d) where
  finite_tangentSpace := Module.Finite.equiv (formalPowerSeriesTangentEquiv 𝒪 k d).symm
/-- The $k$-dimension of `TangentSpace (formalPowerSeriesFunctor 𝒪 k d)` equals $d$. -/
@[simp] theorem finrank_tangentSpace_formalPowerSeriesFunctor (𝒪 : Type u) [CommRing 𝒪]
    (k : Type v) [Field k] [Algebra 𝒪 k] (d : ℕ) :
    finrank k (TangentSpace (formalPowerSeriesFunctor 𝒪 k d)) = d := by
  rw [(formalPowerSeriesTangentEquiv 𝒪 k d).finrank_eq, finrank_fin_fun]
/-- Tangent-space linear equivalence induced by a natural isomorphism under $(H_0) + (H_2)$. -/
@[expose] noncomputable def tangentEquivOfNatIso {Λ : Type u} [CommRing Λ] {k : Type v} [Field k]
    [Algebra Λ k] {F G : ArtinLocalAlg Λ k ⥤ Type w}
    [IsPredeformationFunctor F] [SatisfiesH2 F] [IsPredeformationFunctor G] [SatisfiesH2 G]
    (e : F ≅ G) : TangentSpace F ≃ₗ[k] TangentSpace G :=
  LinearEquiv.ofLinearMap (tangentLinearMap e.hom) (tangentLinearMap e.inv)
    (by rw [← tangentLinearMap_comp, e.inv_hom_id, tangentLinearMap_id])
    (by rw [← tangentLinearMap_comp, e.hom_inv_id, tangentLinearMap_id])
/-- **Uniqueness of relative dimension** for smooth formal power series functors. -/
theorem eq_of_formalPowerSeriesFunctor_iso {𝒪 : Type u} [CommRing 𝒪] {k : Type v} [Field k]
    [Algebra 𝒪 k] {d₁ d₂ : ℕ}
    (e : formalPowerSeriesFunctor 𝒪 k d₁ ≅ formalPowerSeriesFunctor 𝒪 k d₂) : d₁ = d₂ := by
  have hdim := (tangentEquivOfNatIso e).finrank_eq
  rwa [finrank_tangentSpace_formalPowerSeriesFunctor,
    finrank_tangentSpace_formalPowerSeriesFunctor] at hdim
/-- Injectivity of `artinMaxIdealEval` on coordinate tuples $\mathfrak{m}_A^d$. -/
theorem artinMaxIdealEval_injective_coords {𝒪 : Type u} [CommRing 𝒪] {k : Type v} [Field k]
    [Algebra 𝒪 k] {d : ℕ} (A : ArtinLocalAlg 𝒪 k) :
    Function.Injective (artinMaxIdealEval (O := 𝒪) (k := k) (d := d) A) := fun x y hxy ↦
  funext fun i ↦ Subtype.ext <| by
    have hx := (artinMaxIdealEval_smooth (O := 𝒪) (k := k) (d := d) (𝟙 A)
      Function.surjective_id x).1 i
    have hy := (artinMaxIdealEval_smooth (O := 𝒪) (k := k) (d := d) (𝟙 A)
      Function.surjective_id y).1 i
    rw [← hx, ← hy, hxy]

private theorem prod_pow_mem_maximalIdeal_pow {𝒪 : Type u} [CommRing 𝒪] {k : Type v} [Field k]
    [Algebra 𝒪 k] {d : ℕ} (C : ArtinLocalAlg 𝒪 k) (z : Fin d → maximalIdeal C.obj.left)
    (m : Fin d →₀ ℕ) :
    (∏ i ∈ m.support, (z i : C.obj.left) ^ m i) ∈ maximalIdeal C.obj.left ^ m.degree := by
  have hstep : ∀ s : Finset (Fin d),
      (∏ i ∈ s, (z i : C.obj.left) ^ m i) ∈ maximalIdeal C.obj.left ^ (∑ i ∈ s, m i) := fun s ↦
    Finset.induction_on s (by simp [Ideal.one_eq_top]) fun j t hjt ih ↦ by
      rw [Finset.prod_insert hjt, Finset.sum_insert hjt, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (z j).2 (m j)) ih
  exact hstep m.support

/-- Naturality of `artinMaxIdealEval` along morphisms $f : A \to B$ in `ArtinLocalAlg 𝒪 k`. -/
theorem artinMaxIdealEval_comp_map {𝒪 : Type u} [CommRing 𝒪] {k : Type v} [Field k]
    [Algebra 𝒪 k] {d : ℕ} {A B : ArtinLocalAlg 𝒪 k} (f : A ⟶ B)
    (x : (formalPowerSeriesFunctor 𝒪 k d).obj A) :
    f.hom.left.hom.comp (artinMaxIdealEval A x) =
      artinMaxIdealEval B ((formalPowerSeriesFunctor 𝒪 k d).map f x) := by
  have hnilA : IsNilpotent (maximalIdeal A.obj.left) :=
    IsLocalRing.ringJacobson_eq_maximalIdeal A.obj.left ▸
      IsArtinianRing.isNilpotent_jacobson A.obj.left
  have hnilB : IsNilpotent (maximalIdeal B.obj.left) :=
    IsLocalRing.ringJacobson_eq_maximalIdeal B.obj.left ▸
      IsArtinianRing.isNilpotent_jacobson B.obj.left
  let N₁ := hnilA.choose + 2; let N₂ := hnilB.choose + 2
  ext F
  change f.hom.left.hom (MvPolynomial.aeval (fun i ↦ (x i : A.obj.left)) (F.truncTotal N₁)) =
    MvPolynomial.aeval (fun i ↦ ((formalPowerSeriesFunctor 𝒪 k d).map f x i : B.obj.left))
      (F.truncTotal N₂)
  rw [MvPolynomial.comp_aeval_apply,
    show (fun i ↦ f.hom.left.hom (x i : A.obj.left)) =
      fun i ↦ ((formalPowerSeriesFunctor 𝒪 k d).map f x i : B.obj.left) from rfl,
    ← sub_eq_zero, ← map_sub, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  by_cases hlt : m.degree < min N₁ N₂
  · exfalso
    apply MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_sub,
      MvPowerSeries.coeff_truncTotal F (lt_of_lt_of_le hlt (min_le_left _ _)),
      MvPowerSeries.coeff_truncTotal F (lt_of_lt_of_le hlt (min_le_right _ _)), sub_self]
  · rcases le_total N₁ N₂ with h12 | h21
    · have hdegA : hnilA.choose ≤ m.degree := by
        have := le_trans (min_eq_left h12).symm.le (not_lt.mp hlt); omega
      have h0A : (∏ i ∈ m.support, (x i : A.obj.left) ^ m i) = 0 := by
        have hmem := Ideal.pow_le_pow_right hdegA (prod_pow_mem_maximalIdeal_pow A x m)
        rwa [hnilA.choose_spec, Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
      have hmap0 : (∏ i ∈ m.support,
          ((formalPowerSeriesFunctor 𝒪 k d).map f x i : B.obj.left) ^ m i) = 0 := by
        have hpr : (∏ i ∈ m.support, (f.hom.left.hom (x i : A.obj.left)) ^ m i) =
            f.hom.left.hom (∏ i ∈ m.support, (x i : A.obj.left) ^ m i) := by
          rw [map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ (map_pow _ _ _).symm
        simpa [formalPowerSeriesFunctor_map_apply, h0A] using hpr
      rw [hmap0, mul_zero]
    · have hdegB : hnilB.choose ≤ m.degree := by
        have := le_trans (min_eq_right h21).symm.le (not_lt.mp hlt); omega
      have h0B : (∏ i ∈ m.support,
          ((formalPowerSeriesFunctor 𝒪 k d).map f x i : B.obj.left) ^ m i) = 0 := by
        have hmem := Ideal.pow_le_pow_right hdegB
          (prod_pow_mem_maximalIdeal_pow B ((formalPowerSeriesFunctor 𝒪 k d).map f x) m)
        rwa [hnilB.choose_spec, Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
      rw [h0B, mul_zero]

/-- Explicit dual-number linearization of `artinMaxIdealEval`, pairing
`formalPowerSeriesTangentEquiv` directly against the degree-`1` power-series coefficients of
`augIdealCotangentEquiv`. -/
theorem artinMaxIdealEval_dualNumbers_apply {𝒪 : Type u} [CommRing 𝒪] {k : Type v} [Field k]
    [Algebra 𝒪 k] {d : ℕ}
    (x : (formalPowerSeriesFunctor 𝒪 k d).obj (ArtinLocalAlg.dualNumbers 𝒪 k))
    (F : MvPowerSeries (Fin d) 𝒪) :
    (artinMaxIdealEval (ArtinLocalAlg.dualNumbers 𝒪 k) x F : k[ε]) =
      inl (algebraMap 𝒪 k (MvPowerSeries.constantCoeff F)) +
        inr (∑ i : Fin d, algebraMap 𝒪 k (MvPowerSeries.coeff (Finsupp.single i 1) F) *
          ((x i).1 : k[ε]).snd) := by
  have hnil : IsNilpotent (maximalIdeal (ArtinLocalAlg.dualNumbers 𝒪 k).obj.left) :=
    IsLocalRing.ringJacobson_eq_maximalIdeal (ArtinLocalAlg.dualNumbers 𝒪 k).obj.left ▸
      IsArtinianRing.isNilpotent_jacobson (ArtinLocalAlg.dualNumbers 𝒪 k).obj.left
  let N := hnil.choose + 2
  let x' : Fin d → k[ε] := fun i ↦ (x i).1
  have hx_eq : ∀ i : Fin d, x' i = inr (x' i).snd := fun i ↦
    TrivSqZeroExt.ext
      (by simpa using ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mp (x i).2) rfl
  have halg : ∀ r : 𝒪,
      (algebraMap 𝒪 (ArtinLocalAlg.dualNumbers 𝒪 k).obj.left r : k[ε]) =
        inl (algebraMap 𝒪 k r) := fun r ↦
    ((ArtinLocalAlg.fromResidueDualNumbers 𝒪 k).hom.left.hom.commutes r).symm.trans
      (ArtinLocalAlg.fromResidueDualNumbers_hom_left_hom_apply (algebraMap 𝒪 k r))
  have hsq_bot : (maximalIdeal (ArtinLocalAlg.dualNumbers 𝒪 k).obj.left) ^ 2 = ⊥ := by
    rw [eq_bot_iff, sq]
    refine Submodule.mul_le.mpr fun a ha b hb ↦ Ideal.mem_bot.mpr ?_
    let a' : k[ε] := a; let b' : k[ε] := b
    have ha0 : a'.fst = 0 := ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mp ha
    have hb0 : b'.fst = 0 := ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mp hb
    change a' * b' = 0
    exact TrivSqZeroExt.ext (by simp [ha0]) (by simp [ha0, hb0])
  have hprod_ge2 : ∀ m : Fin d →₀ ℕ, 2 ≤ m.degree →
      (∏ i ∈ m.support, x' i ^ m i) = 0 := fun m hm ↦ by
    have hmem := Ideal.pow_le_pow_right hm (prod_pow_mem_maximalIdeal_pow _ x m)
    rwa [hsq_bot, Ideal.mem_bot] at hmem
  let S1 : Finset (Fin d →₀ ℕ) :=
    Finset.cons (0 : Fin d →₀ ℕ) (Finset.univ.image fun i : Fin d ↦ Finsupp.single i (1 : ℕ))
      (by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i hi; have h1 := congrArg (fun f : Fin d →₀ ℕ ↦ f i) hi; simp at h1)
  let term : (Fin d →₀ ℕ) → k[ε] := fun m ↦
    inl (algebraMap 𝒪 k ((F.truncTotal N).coeff m)) * ∏ i ∈ m.support, x' i ^ m i
  have hS1_mem : ∀ m : Fin d →₀ ℕ, m ∉ S1 → 2 ≤ m.degree := fun m hm ↦ by
    by_contra hlt
    have hle1 : m.degree ≤ 1 := by omega
    by_cases hm0 : m = 0
    · exact hm (hm0 ▸ Finset.mem_cons_self _ _)
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
      have hmi_pos : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hmi_le : m i ≤ m.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      have hmi1 : m i = 1 := by omega
      have hother : ∀ j : Fin d, j ≠ i → m j = 0 := fun j hji ↦ by
        by_contra hmj
        have hpair : m i + m j ≤ m.degree :=
          Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) hi (Finsupp.mem_support_iff.mpr hmj) hji.symm
        omega
      have hmeq : m = Finsupp.single i 1 := Finsupp.ext fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [hmi1]
        · simp [Finsupp.single_eq_of_ne hji, hother j hji]
      exact hm (Finset.mem_cons_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hmeq.symm⟩))
  have hsum_eq : (F.truncTotal N).support.sum term = S1.sum term :=
    (Finset.sum_subset Finset.subset_union_left fun m _ hnot ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, inl_zero, zero_mul]).trans
      (Finset.sum_subset Finset.subset_union_right fun m _ hnot ↦ by
        rw [hprod_ge2 m (hS1_mem m hnot), mul_zero]).symm
  have haeval : (artinMaxIdealEval (ArtinLocalAlg.dualNumbers 𝒪 k) x F : k[ε]) =
      (F.truncTotal N).support.sum term := by
    change (MvPolynomial.aeval (fun i ↦ (x i : (ArtinLocalAlg.dualNumbers 𝒪 k).obj.left))
      (F.truncTotal N) : k[ε]) = _
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    let cA : k[ε] :=
      algebraMap 𝒪 (ArtinLocalAlg.dualNumbers 𝒪 k).obj.left ((F.truncTotal N).coeff m)
    change cA * (∏ i ∈ m.support, x' i ^ m i) = term m
    exact congrArg (· * _) (halg _)
  rw [haeval, hsum_eq]; simp only [S1, Finset.sum_cons]
  rw [Finset.sum_image (fun i _ j _ hij ↦ by
    by_contra hne
    have h1 := congrArg (fun f : Fin d →₀ ℕ ↦ f i) hij
    simp [Finsupp.single_eq_of_ne hne] at h1)]
  have hterm0 : term 0 = inl (algebraMap 𝒪 k (MvPowerSeries.constantCoeff F)) := by
    have hdeg0 : (0 : Fin d →₀ ℕ).degree < N := by simp [Finsupp.degree, N]
    dsimp only [term]
    rw [Finsupp.support_zero, Finset.prod_empty, mul_one, MvPowerSeries.coeff_truncTotal F hdeg0,
      MvPowerSeries.coeff_zero_eq_constantCoeff]
  have hterm1 : ∀ i : Fin d, term (Finsupp.single i 1) =
      inr (algebraMap 𝒪 k (MvPowerSeries.coeff (Finsupp.single i 1) F) * (x' i).snd) := by
    intro i
    have hdeg1 : (Finsupp.single i (1 : ℕ)).degree = 1 := by
      change (Finsupp.single i (1 : ℕ)).sum (fun _ e ↦ e) = 1
      rw [Finsupp.sum_single_index rfl]
    dsimp only [term]
    rw [Finsupp.support_single i one_ne_zero, Finset.prod_singleton, Finsupp.single_eq_same,
      pow_one, MvPowerSeries.coeff_truncTotal F (by omega : (Finsupp.single i 1).degree < N),
      hx_eq i, inl_mul_inr, smul_eq_mul, snd_inr]
  rw [hterm0, Finset.sum_congr rfl fun i _ ↦ hterm1 i]
  exact congrArg (_ + ·) (map_sum (inrHom k k) _ _).symm

/-- The crystalline local framed lifting ring $R_v^{\square,\mathrm{cris}} =
\mathcal{O}\llbracket X_1, \dots, X_{n^2 + d_v n(n-1)/2} \rrbracket$ in `crystFramedRelDim d_v n`
variables over $\mathcal{O}$. -/
abbrev crystallinePowerSeriesRing (𝒪 : Type*) (d_v n : ℕ) : Type _ :=
  MvPowerSeries (Fin (crystFramedRelDim d_v n)) 𝒪

/-- Ring-theoretic regularity, Krull dimension, factoriality, and integrality of
`crystallinePowerSeriesRing 𝒪 d_v n` over any regular local ring $\mathcal{O}$. -/
theorem crystallinePowerSeriesRing_regular_krullDim_ufd (𝒪 : Type*) [CommRing 𝒪]
    [IsRegularLocalRing 𝒪] (d_v n : ℕ) :
    IsRegularLocalRing (crystallinePowerSeriesRing 𝒪 d_v n) ∧
      UniqueFactorizationMonoid (crystallinePowerSeriesRing 𝒪 d_v n) ∧
      IsDomain (crystallinePowerSeriesRing 𝒪 d_v n) ∧
      IsReduced (crystallinePowerSeriesRing 𝒪 d_v n) ∧
      ringKrullDim (crystallinePowerSeriesRing 𝒪 d_v n) =
        ringKrullDim 𝒪 + ((n ^ 2 + d_v * (n * (n - 1) / 2) : ℕ) : WithBot ℕ∞) ∧
      finrank 𝒪 (augIdealMvPowerSeries 𝒪 (crystFramedRelDim d_v n)).Cotangent =
        n ^ 2 + d_v * (n * (n - 1) / 2) := by
  have hreg : IsRegularLocalRing (crystallinePowerSeriesRing 𝒪 d_v n) :=
    MvPowerSeries.isRegularLocalRing_fin (crystFramedRelDim d_v n) 𝒪
  have hdom : IsDomain (crystallinePowerSeriesRing 𝒪 d_v n) :=
    @TauCeti.IsRegularLocalRing.isDomain _ _ hreg
  have hufd : UniqueFactorizationMonoid (crystallinePowerSeriesRing 𝒪 d_v n) :=
    MvPowerSeries.uniqueFactorizationMonoid 𝒪 (Fin (crystFramedRelDim d_v n))
  have hcot : finrank 𝒪 (augIdealMvPowerSeries 𝒪 (crystFramedRelDim d_v n)).Cotangent =
      n ^ 2 + d_v * (n * (n - 1) / 2) := by
    rw [LinearEquiv.finrank_eq (augIdealCotangentEquiv 𝒪 (crystFramedRelDim d_v n)),
      finrank_fin_fun]; rfl
  exact ⟨hreg, hufd, hdom, inferInstance,
    MvPowerSeries.ringKrullDim_fin_eq_add (crystFramedRelDim d_v n) 𝒪, hcot⟩
/-- Over any DVR $\mathcal{O}$, `crystallinePowerSeriesRing 𝒪 d_v n` has Krull dimension
$1 + n^2 + d_v \frac{n(n-1)}{2}$. -/
theorem crystallinePowerSeriesRing_dvr_krullDim (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] (d_v n : ℕ) :
    ringKrullDim (crystallinePowerSeriesRing 𝒪 d_v n) =
      ((1 + (n ^ 2 + d_v * (n * (n - 1) / 2)) : ℕ) : WithBot ℕ∞) := by
  rw [MvPowerSeries.ringKrullDim_fin_eq_add,
    IsPrincipalIdealRing.ringKrullDim_eq_one 𝒪 (IsDiscreteValuationRing.not_isField 𝒪)]
  push_cast; rfl
end FormalPowerSeriesLifting
/-! ### Section 2: Arbitrary-Rank Fontaine–Laffaille Framed Tangent Complex and Gauge Splitting -/
section FontaineLaffailleFramedComplex
variable {R : Type*} [CommRing R]

/-- $H^0_{\mathrm{FL}}(\mathrm{ad}\, M) = \ker(\delta_{\mathrm{FL}})$. -/
abbrev CrystFLH0 {d_v n : ℕ} (w : Fin d_v → Fin n → ℤ) (hfK : 1 ≤ d_v)
    (M : FilteredFrobMod R d_v n) : Type _ := LinearMap.ker (flDiff w hfK M)
/-- Finite Fontaine–Laffaille cohomology $H^1_f(\mathrm{ad}\, M)$. -/
abbrev CrystFLH1 {d_v n : ℕ} (w : Fin d_v → Fin n → ℤ) (hfK : 1 ≤ d_v)
    (M : FilteredFrobMod R d_v n) : Type _ :=
  (Fin d_v → Matrix (Fin n) (Fin n) R) ⧸ LinearMap.range (flDiff w hfK M)
/-- Framed Fontaine–Laffaille tangent module $t_v^{\square,\mathrm{cris}}(M)$. -/
abbrev FramedFLTangent {d_v n : ℕ} (w : Fin d_v → Fin n → ℤ) (hfK : 1 ≤ d_v)
    (M : FilteredFrobMod R d_v n) : Type _ :=
  ((Fin d_v → Matrix (Fin n) (Fin n) R) × Matrix (Fin n) (Fin n) R) ⧸
    LinearMap.range (framedFLDiff w hfK M)
/-- Base-embedding evaluation $H^0_{\mathrm{FL}}(\mathrm{ad}\, M) \to \mathfrak{gl}_n(R)$. -/
@[expose] def flH0ToFraming {d_v n : ℕ} (w : Fin d_v → Fin n → ℤ) (hfK : 1 ≤ d_v)
    (M : FilteredFrobMod R d_v n) : CrystFLH0 w hfK M →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun X := (X.1 ⟨0, hfK⟩).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Framing inclusion $\mathfrak{gl}_n(R) \to t_v^{\square,\mathrm{cris}}(M)$. -/
@[expose] def framingToFramedFLTangent {d_v n : ℕ} (w : Fin d_v → Fin n → ℤ)
    (hfK : 1 ≤ d_v) (M : FilteredFrobMod R d_v n) :
    Matrix (Fin n) (Fin n) R →ₗ[R] FramedFLTangent w hfK M :=
  (LinearMap.range (framedFLDiff w hfK M)).mkQ.comp (LinearMap.inr R _ _)
/-- Forget-framing projection $t_v^{\square,\mathrm{cris}}(M) \to H^1_f(\mathrm{ad}\, M)$. -/
@[expose] def framedFLTangentToH1 {d_v n : ℕ} (w : Fin d_v → Fin n → ℤ) (hfK : 1 ≤ d_v)
    (M : FilteredFrobMod R d_v n) : FramedFLTangent w hfK M →ₗ[R] CrystFLH1 w hfK M :=
  Submodule.liftQ _ ((LinearMap.range (flDiff w hfK M)).mkQ.comp (LinearMap.fst R _ _)) <| by
    rintro ⟨Z, Y⟩ ⟨X, hX⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.fst_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨X, congrArg Prod.fst hX⟩
/-- Exactness at $H^0_{\mathrm{FL}}$: `flH0ToFraming` is injective over any commutative ring. -/
theorem flH0ToFraming_injective {d_v n : ℕ} (w : Fin d_v → Fin n → ℤ) (hfK : 1 ≤ d_v)
    (M : FilteredFrobMod R d_v n) : Function.Injective (flH0ToFraming w hfK M) := fun X₁ X₂ h ↦
  Subtype.ext <| (framedFLDiff_injective w hfK M).1 <|
    Prod.ext ((LinearMap.mem_ker.mp X₁.2).trans (LinearMap.mem_ker.mp X₂.2).symm) h
/-- Exactness at $\mathfrak{gl}_n(R)$: $\ker(\text{framing}) = \mathrm{im}(H^0_{\mathrm{FL}})$. -/
theorem ker_framingToFramedFLTangent_eq_range {d_v n : ℕ} (w : Fin d_v → Fin n → ℤ)
    (hfK : 1 ≤ d_v) (M : FilteredFrobMod R d_v n) :
    LinearMap.ker (framingToFramedFLTangent w hfK M) =
      LinearMap.range (flH0ToFraming w hfK M) := by
  ext Y
  simp only [LinearMap.mem_ker, framingToFramedFLTangent, LinearMap.comp_apply, LinearMap.inr_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  exact ⟨fun ⟨X, hX⟩ ↦ ⟨⟨X, congrArg Prod.fst hX⟩, congrArg Prod.snd hX⟩,
    fun ⟨⟨X, hX0⟩, hXY⟩ ↦ ⟨X, Prod.ext hX0 hXY⟩⟩
/-- Exactness at $t_v^{\square,\mathrm{cris}}(M)$:
$\ker(\text{forget}) = \mathrm{im}(\text{framing})$. -/
theorem ker_framedFLTangentToH1_eq_range {d_v n : ℕ} (w : Fin d_v → Fin n → ℤ)
    (hfK : 1 ≤ d_v) (M : FilteredFrobMod R d_v n) :
    LinearMap.ker (framedFLTangentToH1 w hfK M) =
      LinearMap.range (framingToFramedFLTangent w hfK M) := by
  ext q
  obtain ⟨⟨Z, Y⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [LinearMap.mem_ker, framedFLTangentToH1, Submodule.liftQ_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range,
    framingToFramedFLTangent, LinearMap.inr_apply]
  constructor
  · rintro ⟨X, hXZ⟩
    refine ⟨Y - (X ⟨0, hfK⟩).1, (Submodule.Quotient.eq _).mpr ⟨-X, Prod.ext ?_ ?_⟩⟩
    · change flDiff w hfK M (-X) = (0 : Fin d_v → Matrix (Fin n) (Fin n) R) - Z
      rw [map_neg, hXZ, zero_sub]
    · change -(X ⟨0, hfK⟩).1 = (Y - (X ⟨0, hfK⟩).1) - Y; abel
  · rintro ⟨Y₀, hY₀⟩
    obtain ⟨X, hX⟩ := (Submodule.Quotient.eq _).mp hY₀
    have hfst : flDiff w hfK M X = (0 : Fin d_v → Matrix (Fin n) (Fin n) R) - Z :=
      congrArg Prod.fst hX
    exact ⟨-X, by rw [map_neg, hfst, zero_sub, neg_neg]⟩
/-- Surjectivity of $t_v^{\square,\mathrm{cris}}(M) \to H^1_f(\mathrm{ad}\, M)$. -/
theorem framedFLTangentToH1_surjective {d_v n : ℕ} (w : Fin d_v → Fin n → ℤ)
    (hfK : 1 ≤ d_v) (M : FilteredFrobMod R d_v n) :
    Function.Surjective (framedFLTangentToH1 w hfK M) := fun q ↦
  let ⟨Z, hZ⟩ := Submodule.Quotient.mk_surjective _ q; ⟨Submodule.Quotient.mk (Z, 0), hZ⟩

private def filZeroProj {n : ℕ} (w : Fin n → ℤ) :
    Matrix (Fin n) (Fin n) R →ₗ[R] adjointFilSubmodule w 0 R where
  toFun A := ⟨Matrix.of fun i j ↦ if w i ≤ w j then A i j else 0,
    fun i j hij ↦ by simp [show ¬ (w i ≤ w j) by omega]⟩
  map_add' A B := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
  map_smul' c A := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [SetLike.val_smul, RingHom.id_apply, Matrix.smul_apply, Matrix.of_apply]
    split_ifs <;> simp

private def oppNilProj {n : ℕ} (w : Fin n → ℤ) :
    Matrix (Fin n) (Fin n) R →ₗ[R] oppNilpotentSubmodule w R where
  toFun A := ⟨Matrix.of fun i j ↦ if w i ≤ w j then 0 else A i j, fun i j hij ↦ by simp [hij]⟩
  map_add' A B := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
  map_smul' c A := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [SetLike.val_smul, RingHom.id_apply, Matrix.smul_apply, Matrix.of_apply]
    split_ifs <;> simp

private theorem filZeroProj_add_oppNilProj {n : ℕ} (w : Fin n → ℤ)
    (A : Matrix (Fin n) (Fin n) R) :
    (filZeroProj (R := R) w A).1 + (oppNilProj (R := R) w A).1 = A :=
  Matrix.ext fun i j ↦ by dsimp [filZeroProj, oppNilProj]; split_ifs <;> simp

private theorem proj_on_fil {n : ℕ} {w : Fin n → ℤ} (X : adjointFilSubmodule w 0 R) :
    filZeroProj (R := R) w X.1 = X ∧ oppNilProj (R := R) w X.1 = 0 :=
  ⟨Subtype.ext <| Matrix.ext fun i j ↦ by
      dsimp [filZeroProj]; split_ifs with h; exacts [rfl, (X.2 i j (by omega)).symm],
    Subtype.ext <| Matrix.ext fun i j ↦ by
      dsimp [oppNilProj]; split_ifs with h; exacts [rfl, X.2 i j (by omega)]⟩

private theorem proj_on_opp {n : ℕ} {w : Fin n → ℤ} (N : oppNilpotentSubmodule w R) :
    filZeroProj (R := R) w N.1 = 0 ∧ oppNilProj (R := R) w N.1 = N :=
  ⟨Subtype.ext <| Matrix.ext fun i j ↦ by
      dsimp [filZeroProj]; split_ifs with h; exacts [N.2 i j h, rfl],
    Subtype.ext <| Matrix.ext fun i j ↦ by
      dsimp [oppNilProj]; split_ifs with h; exacts [(N.2 i j h).symm, rfl]⟩

private def frobConjLevi {d_v n : ℕ} (w : Fin d_v → Fin n → ℤ) (M : FilteredFrobMod R d_v n)
    (τ : Fin d_v) : adjointFilSubmodule (w τ) 0 R →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun X :=
    (M.divFrob τ : Matrix (Fin n) (Fin n) R) * leviEndoProj (w τ) R X.1 *
      (↑(M.divFrob τ)⁻¹ : Matrix (Fin n) (Fin n) R)
  map_add' _ _ := by simp only [Submodule.coe_add, map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by
    simp only [SetLike.val_smul, map_smul, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]

private def gaugeRecLinear {d_v n : ℕ} (w : Fin d_v → Fin n → ℤ)
    (M : FilteredFrobMod R d_v n) :
    ∀ (m : ℕ) (hm : m < d_v),
      ((Fin d_v → Matrix (Fin n) (Fin n) R) × Matrix (Fin n) (Fin n) R) →ₗ[R]
        adjointFilSubmodule (w ⟨m, hm⟩) 0 R
  | 0, hm => (filZeroProj (R := R) (w ⟨0, hm⟩)).comp (LinearMap.snd R _ _)
  | m + 1, hm =>
      let hm' : m < d_v := Nat.lt_of_succ_lt hm
      (filZeroProj (R := R) (w ⟨m + 1, hm⟩)).comp
        (((LinearMap.proj ⟨m, hm'⟩).comp (LinearMap.fst R _ _)) +
          (frobConjLevi w M ⟨m, hm'⟩).comp (gaugeRecLinear w M m hm'))

private theorem gaugeRecLinear_on_framedFLDiff {d_v n : ℕ} (w : Fin d_v → Fin n → ℤ)
    (hfK : 1 ≤ d_v) (M : FilteredFrobMod R d_v n)
    (X : ∀ τ : Fin d_v, adjointFilSubmodule (w τ) 0 R) :
    ∀ (m : ℕ) (hm : m < d_v),
      gaugeRecLinear w M m hm (framedFLDiff w hfK M X) = X ⟨m, hm⟩
  | 0, hm => (proj_on_fil (X ⟨0, hfK⟩)).1
  | m + 1, hm => by
      have hm' : m < d_v := Nat.lt_of_succ_lt hm
      have ih := gaugeRecLinear_on_framedFLDiff w hfK M X m hm'
      have hshift : frobShift hfK ⟨m, hm'⟩ = ⟨m + 1, hm⟩ := Fin.ext (Nat.mod_eq_of_lt hm)
      change filZeroProj (R := R) (w ⟨m + 1, hm⟩)
        (flDiff w hfK M X ⟨m, hm'⟩ +
          frobConjLevi w M ⟨m, hm'⟩ (gaugeRecLinear w M m hm' (framedFLDiff w hfK M X))) =
        X ⟨m + 1, hm⟩
      rw [ih, flDiff_apply, hshift]
      change filZeroProj (R := R) (w ⟨m + 1, hm⟩)
        (((X ⟨m + 1, hm⟩).1 - frobConjLevi w M ⟨m, hm'⟩ (X ⟨m, hm'⟩)) +
          frobConjLevi w M ⟨m, hm'⟩ (X ⟨m, hm'⟩)) = X ⟨m + 1, hm⟩
      rw [sub_add_cancel]
      exact (proj_on_fil (X ⟨m + 1, hm⟩)).1

private def framedFLSplitSection {d_v n : ℕ} (w : Fin d_v → Fin n → ℤ) (hfK : 1 ≤ d_v) :
    Matrix (Fin n) (Fin n) R × (∀ τ : Fin d_v, oppNilpotentSubmodule (w τ) R) →ₗ[R]
      (Fin d_v → Matrix (Fin n) (Fin n) R) × Matrix (Fin n) (Fin n) R where
  toFun p :=
    (fun τ ↦ if h : τ.val + 1 < d_v then (p.2 ⟨τ.val + 1, h⟩).1 else p.1,
      (p.2 ⟨0, hfK⟩).1)
  map_add' _ _ := Prod.ext (funext fun _ ↦ by
    simp only [Prod.fst_add, Pi.add_apply]; split_ifs <;> rfl) rfl
  map_smul' _ _ := Prod.ext (funext fun _ ↦ by
    simp only [Prod.smul_fst, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl) rfl

private theorem gaugeRecLinear_on_section {d_v n : ℕ} (w : Fin d_v → Fin n → ℤ)
    (hfK : 1 ≤ d_v) (M : FilteredFrobMod R d_v n)
    (p : Matrix (Fin n) (Fin n) R × (∀ τ : Fin d_v, oppNilpotentSubmodule (w τ) R)) :
    ∀ (m : ℕ) (hm : m < d_v),
      gaugeRecLinear w M m hm (framedFLSplitSection w hfK p) = 0
  | 0, hm => (proj_on_opp (p.2 ⟨0, hfK⟩)).1
  | m + 1, hm => by
      have hm' : m < d_v := Nat.lt_of_succ_lt hm
      have ih := gaugeRecLinear_on_section w hfK M p m hm'
      change filZeroProj (R := R) (w ⟨m + 1, hm⟩)
        ((if h : m + 1 < d_v then (p.2 ⟨m + 1, h⟩).1 else p.1) +
          frobConjLevi w M ⟨m, hm'⟩
            (gaugeRecLinear w M m hm' (framedFLSplitSection w hfK p))) = 0
      rw [ih, map_zero, add_zero, dite_eq_left_of_eq_true (eq_true hm)]
      exact (proj_on_opp (p.2 ⟨m + 1, hm⟩)).1

/-- **Arbitrary-rank constructive gauge-normalization splitting** over ANY commutative ring $R$:
for every rank $n$, local degree $d_v \ge 1$, weight family $w$, and filtered Frobenius module $M$,
$$t_v^{\square,\mathrm{cris}}(M) \simeq_R
  \mathfrak{gl}_n(R) \times \prod_{\tau : \mathrm{Fin}\, d_v} \mathfrak{n}^-_{w(\tau)}(R).$$ -/
def framedFLTangentSplitEquiv {d_v n : ℕ} (w : Fin d_v → Fin n → ℤ)
    (hfK : 1 ≤ d_v) (M : FilteredFrobMod R d_v n) :
    FramedFLTangent w hfK M ≃ₗ[R]
      Matrix (Fin n) (Fin n) R × (∀ τ : Fin d_v, oppNilpotentSubmodule (w τ) R) := by
  let lastIdx : Fin d_v := ⟨d_v - 1, Nat.sub_lt hfK Nat.zero_lt_one⟩
  let fstComp : ((Fin d_v → Matrix (Fin n) (Fin n) R) × Matrix (Fin n) (Fin n) R) →ₗ[R]
      Matrix (Fin n) (Fin n) R :=
    ((LinearMap.proj lastIdx).comp (LinearMap.fst R _ _)) -
      (((adjointFilSubmodule (w ⟨0, hfK⟩) 0 R).subtype.comp (gaugeRecLinear w M 0 hfK)) -
        (frobConjLevi w M lastIdx).comp (gaugeRecLinear w M (d_v - 1) lastIdx.isLt))
  let oppAt : ∀ τ : Fin d_v,
      ((Fin d_v → Matrix (Fin n) (Fin n) R) × Matrix (Fin n) (Fin n) R) →ₗ[R]
        oppNilpotentSubmodule (w τ) R := fun ⟨m, hm⟩ ↦
    match m with
    | 0 => (oppNilProj (R := R) (w ⟨0, hm⟩)).comp (LinearMap.snd R _ _)
    | m + 1 =>
        let hm' : m < d_v := Nat.lt_of_succ_lt hm
        (oppNilProj (R := R) (w ⟨m + 1, hm⟩)).comp
          (((LinearMap.proj ⟨m, hm'⟩).comp (LinearMap.fst R _ _)) +
            (frobConjLevi w M ⟨m, hm'⟩).comp (gaugeRecLinear w M m hm'))
  let splitPre := fstComp.prod (LinearMap.pi oppAt)
  have hlast : frobShift hfK lastIdx = ⟨0, hfK⟩ := Fin.ext <| by
    change (d_v - 1 + 1) % d_v = 0; rw [Nat.sub_add_cancel hfK, Nat.mod_self]
  have hker : LinearMap.range (framedFLDiff w hfK M) ≤ LinearMap.ker splitPre := by
    rintro _ ⟨X, rfl⟩
    rw [LinearMap.mem_ker]
    refine Prod.ext ?_ (funext fun ⟨m, hm⟩ ↦ ?_)
    · change flDiff w hfK M X lastIdx -
        ((gaugeRecLinear w M 0 hfK (framedFLDiff w hfK M X)).1 -
          frobConjLevi w M lastIdx
            (gaugeRecLinear w M (d_v - 1) lastIdx.isLt (framedFLDiff w hfK M X))) = 0
      rw [gaugeRecLinear_on_framedFLDiff w hfK M X 0 hfK,
        gaugeRecLinear_on_framedFLDiff w hfK M X (d_v - 1) lastIdx.isLt, flDiff_apply, hlast]
      exact sub_self _
    · cases m with
      | zero => exact (proj_on_fil (X ⟨0, hfK⟩)).2
      | succ m =>
          have hm' : m < d_v := Nat.lt_of_succ_lt hm
          have hshift : frobShift hfK ⟨m, hm'⟩ = ⟨m + 1, hm⟩ := Fin.ext (Nat.mod_eq_of_lt hm)
          change oppNilProj (R := R) (w ⟨m + 1, hm⟩)
            (flDiff w hfK M X ⟨m, hm'⟩ +
              frobConjLevi w M ⟨m, hm'⟩
                (gaugeRecLinear w M m hm' (framedFLDiff w hfK M X))) = 0
          rw [gaugeRecLinear_on_framedFLDiff w hfK M X m hm', flDiff_apply, hshift]
          change oppNilProj (R := R) (w ⟨m + 1, hm⟩)
            (((X ⟨m + 1, hm⟩).1 - frobConjLevi w M ⟨m, hm'⟩ (X ⟨m, hm'⟩)) +
              frobConjLevi w M ⟨m, hm'⟩ (X ⟨m, hm'⟩)) = 0
          rw [sub_add_cancel]
          exact (proj_on_fil (X ⟨m + 1, hm⟩)).2
  refine LinearEquiv.ofLinearMap (Submodule.liftQ _ splitPre hker)
    ((LinearMap.range (framedFLDiff w hfK M)).mkQ.comp (framedFLSplitSection w hfK)) ?_ ?_
  · apply LinearMap.ext; rintro ⟨A, N⟩
    change splitPre (framedFLSplitSection w hfK (A, N)) = (A, N)
    refine Prod.ext ?_ (funext fun ⟨m, hm⟩ ↦ ?_)
    · change (if h : d_v - 1 + 1 < d_v then (N ⟨d_v - 1 + 1, h⟩).1 else A) -
        ((gaugeRecLinear w M 0 hfK (framedFLSplitSection w hfK (A, N))).1 -
          frobConjLevi w M lastIdx
            (gaugeRecLinear w M (d_v - 1) lastIdx.isLt
              (framedFLSplitSection w hfK (A, N)))) = A
      rw [dite_eq_right_of_eq_false (eq_false (by omega)),
        gaugeRecLinear_on_section w hfK M (A, N) 0 hfK,
        gaugeRecLinear_on_section w hfK M (A, N) (d_v - 1) lastIdx.isLt]
      simp
    · cases m with
      | zero => exact (proj_on_opp (N ⟨0, hfK⟩)).2
      | succ m =>
          have hm' : m < d_v := Nat.lt_of_succ_lt hm
          change oppNilProj (R := R) (w ⟨m + 1, hm⟩)
            ((if h : m + 1 < d_v then (N ⟨m + 1, h⟩).1 else A) +
              frobConjLevi w M ⟨m, hm'⟩
                (gaugeRecLinear w M m hm' (framedFLSplitSection w hfK (A, N)))) = N ⟨m + 1, hm⟩
          rw [dite_eq_left_of_eq_true (eq_true hm),
            gaugeRecLinear_on_section w hfK M (A, N) m hm', map_zero, add_zero]
          exact (proj_on_opp (N ⟨m + 1, hm⟩)).2
  · apply LinearMap.ext; intro q
    obtain ⟨⟨Z, Y⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (framedFLSplitSection w hfK (splitPre (Z, Y))) =
      Submodule.Quotient.mk (Z, Y)
    rw [Submodule.Quotient.eq]
    let X : ∀ τ : Fin d_v, adjointFilSubmodule (w τ) 0 R :=
      fun τ ↦ gaugeRecLinear w M τ.val τ.isLt (Z, Y)
    refine ⟨-X, Prod.ext (funext fun ⟨m, hm⟩ ↦ ?_) ?_⟩
    · change flDiff w hfK M (-X) ⟨m, hm⟩ =
        (if h : m + 1 < d_v then (oppAt ⟨m + 1, h⟩ (Z, Y)).1 else fstComp (Z, Y)) -
          Z ⟨m, hm⟩
      rw [map_neg, Pi.neg_apply, flDiff_apply]
      by_cases hlt : m + 1 < d_v
      · rw [dite_eq_left_of_eq_true (eq_true hlt)]
        have hshift : frobShift hfK ⟨m, hm⟩ = ⟨m + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
        rw [hshift]
        set T := Z ⟨m, hm⟩ + frobConjLevi w M ⟨m, hm⟩ (X ⟨m, hm⟩)
        have hsum := filZeroProj_add_oppNilProj (R := R) (w ⟨m + 1, hlt⟩) T
        change -((filZeroProj (R := R) (w ⟨m + 1, hlt⟩) T).1 -
            frobConjLevi w M ⟨m, hm⟩ (X ⟨m, hm⟩)) =
          (oppNilProj (R := R) (w ⟨m + 1, hlt⟩) T).1 - Z ⟨m, hm⟩
        rw [eq_sub_of_add_eq' hsum]; dsimp only [T]; abel
      · rw [dite_eq_right_of_eq_false (eq_false hlt)]
        have hmeq : m = d_v - 1 := by omega
        subst hmeq
        have hidx : (⟨d_v - 1, hm⟩ : Fin d_v) = lastIdx := rfl
        rw [hidx, hlast]
        change -((X ⟨0, hfK⟩).1 - frobConjLevi w M lastIdx (X lastIdx)) =
          (Z lastIdx - ((X ⟨0, hfK⟩).1 - frobConjLevi w M lastIdx (X lastIdx))) - Z lastIdx
        abel
    · change -(X ⟨0, hfK⟩).1 = (oppNilProj (R := R) (w ⟨0, hfK⟩) Y).1 - Y
      have hsum := filZeroProj_add_oppNilProj (R := R) (w ⟨0, hfK⟩) Y
      have hX0 : (X ⟨0, hfK⟩).1 = (filZeroProj (R := R) (w ⟨0, hfK⟩) Y).1 := rfl
      rw [hX0, eq_sub_of_add_eq' hsum]; abel

/-- Coordinate $R$-linear isomorphism
`oppNilpotentSubmodule w R ≃ₗ[R] (negWeightPairFinset w → R)`. -/
@[expose] noncomputable def oppNilpotentCoordEquiv {n : ℕ} (w : Fin n → ℤ) :
    oppNilpotentSubmodule w R ≃ₗ[R] (negWeightPairFinset w → R) :=
  (Submodule.quotientEquivOfIsCompl (adjointFilSubmodule w 0 R) (oppNilpotentSubmodule w R)
    (oppNilpotent_mul_and_isCompl w R 0 0).2).symm.trans (adjointQuotientCoordEquiv w R)

/-- Free-module coordinate isomorphism $t_v^{\square,\mathrm{cris}}(M) \simeq_R
R^{n^2 + d_v n(n-1)/2}$ under regular Hodge–Tate weights over any commutative ring $R$. -/
noncomputable def framedFLTangentCoordEquiv {d_v n : ℕ} (hn : 1 ≤ n) (hfK : 1 ≤ d_v)
    {w : Fin d_v → Fin n → ℤ} (hw : ∀ τ : Fin d_v, Function.Injective (w τ))
    (M : FilteredFrobMod R d_v n) :
    FramedFLTangent w hfK M ≃ₗ[R] (Fin (crystFramedRelDim d_v n) → R) := by
  let uncurryL : ∀ {α β : Type}, (α → β → R) ≃ₗ[R] (α × β → R) := fun {α β} ↦
    { toFun := Function.uncurry, invFun := Function.curry,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eMat : Matrix (Fin n) (Fin n) R ≃ₗ[R] (Fin (n ^ 2) → R) :=
    (uncurryL (α := Fin n) (β := Fin n)).trans
      (LinearEquiv.funCongrLeft R R
        ((Fintype.equivFin (Fin n × Fin n)).trans
          (finCongr (by rw [Fintype.card_prod, Fintype.card_fin, sq]))).symm)
  let eOpp : ∀ τ : Fin d_v,
      oppNilpotentSubmodule (w τ) R ≃ₗ[R] (Fin (n * (n - 1) / 2) → R) :=
    fun τ ↦ (oppNilpotentCoordEquiv (R := R) (w τ)).trans
      (LinearEquiv.funCongrLeft R R
        ((Fintype.equivFin (negWeightPairFinset (w τ))).trans
          (finCongr (by rw [Fintype.card_coe,
            (card_weightPairs_of_injective hn (hw τ)).1]))).symm)
  let ePi : (∀ τ : Fin d_v, oppNilpotentSubmodule (w τ) R) ≃ₗ[R]
      (Fin (d_v * (n * (n - 1) / 2)) → R) :=
    (LinearEquiv.piCongrRight eOpp).trans
      ((uncurryL (α := Fin d_v) (β := Fin (n * (n - 1) / 2))).trans
        (LinearEquiv.funCongrLeft R R
          ((Fintype.equivFin (Fin d_v × Fin (n * (n - 1) / 2))).trans
            (finCongr (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]))).symm))
  let eSum : ((Fin (n ^ 2) → R) × (Fin (d_v * (n * (n - 1) / 2)) → R)) ≃ₗ[R]
      (Fin (crystFramedRelDim d_v n) → R) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin (n ^ 2)) (Fin (d_v * (n * (n - 1) / 2))) R R).symm
      |>.trans (LinearEquiv.funCongrLeft R R
        ((finSumFinEquiv (m := n ^ 2) (n := d_v * (n * (n - 1) / 2))).trans
          (finCongr (rfl : n ^ 2 + d_v * (n * (n - 1) / 2) = crystFramedRelDim d_v n))).symm)
  exact (framedFLTangentSplitEquiv w hfK M).trans ((eMat.prodCongr ePi).trans eSum)

/-- Exact rank $n^2 + d_v \frac{n(n-1)}{2}$ of `FramedFLTangent w hfK M` over any commutative ring
with `StrongRankCondition R`. -/
theorem finrank_framedFLTangent_regular [StrongRankCondition R] {d_v n : ℕ} (hn : 1 ≤ n)
    (hfK : 1 ≤ d_v) {w : Fin d_v → Fin n → ℤ}
    (hw : ∀ τ : Fin d_v, Function.Injective (w τ)) (M : FilteredFrobMod R d_v n) :
    finrank R (FramedFLTangent w hfK M) = n ^ 2 + d_v * (n * (n - 1) / 2) := by
  rw [(framedFLTangentCoordEquiv hn hfK hw M).finrank_eq, finrank_fin_fun]; rfl

/-- Bridge to `FontaineLaffaille.H1f`: summing `finrank_H1f_of_regular` over $d_v$ embeddings
yields $n^2 + \sum_\tau \dim_k H^1_f(M_\tau) = \sum_\tau \dim_k \mathrm{End}_{\mathrm{FL}}(M_\tau)
+ \mathrm{crystFramedRelDim}\, d_v\, n$. -/
theorem finrank_fontaineLaffaille_framed_balance {k : Type*} [Field k] {p d_v n : ℕ} [CharP k p]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (hV : finrank k V = n)
    (M : Fin d_v → PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.FilteredPhiMod k p V)
    (hreg : ∀ τ : Fin d_v, (M τ).IsRegular) :
    n ^ 2 + ∑ τ : Fin d_v,
        finrank k (PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.H1f (M τ)) =
      (∑ τ : Fin d_v, finrank k
        (PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.FilteredPhiHom.submodule
          (M τ) (M τ))) + crystFramedRelDim d_v n := by
  have hterm : ∀ τ : Fin d_v,
      finrank k (PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.H1f (M τ)) =
        finrank k
          (PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.FilteredPhiHom.submodule
            (M τ) (M τ)) + n * (n - 1) / 2 := fun τ ↦ by
    simpa [hV] using
      PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.finrank_H1f_of_regular
        (M τ) (hreg τ)
  rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  change n ^ 2 + ((∑ τ : Fin d_v, finrank k _) + d_v * (n * (n - 1) / 2)) =
    (∑ τ : Fin d_v, finrank k _) + (n ^ 2 + d_v * (n * (n - 1) / 2))
  omega
end FontaineLaffailleFramedComplex
/-! ### Section 3: Galois Framed Lifting Subfunctors and Tangent Comparison with $H^1_f$ -/
section GaloisFramedComparison
universe uG uW

private theorem finrank_exact_four_term {k A B C D : Type*} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
    [FiniteDimensional k B] [FiniteDimensional k D]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : C →ₗ[k] D)
    (hf : Function.Injective f) (hfg : LinearMap.ker g = LinearMap.range f)
    (hgh : LinearMap.ker h = LinearMap.range g) (hh : Function.Surjective h) :
    FiniteDimensional k C ∧ finrank k C + finrank k A = finrank k B + finrank k D := by
  have _ : FiniteDimensional k (LinearMap.ker h) := hgh.symm ▸ Module.Finite.range g
  have _ : FiniteDimensional k (C ⧸ LinearMap.ker h) :=
    Module.Finite.equiv (h.quotKerEquivOfSurjective hh).symm
  have hfinC : FiniteDimensional k C := Module.Finite.of_submodule_quotient (LinearMap.ker h)
  have hrkg := LinearMap.finrank_range_add_finrank_ker g
  have hrkh := LinearMap.finrank_range_add_finrank_ker h
  rw [LinearMap.range_eq_top.mpr hh, finrank_top, hgh] at hrkh
  rw [hfg, (LinearEquiv.ofInjective f hf).symm.finrank_eq] at hrkg
  exact ⟨hfinC, by omega⟩

private def principalCoboundaryLinear {k : Type*} [Field k] {G : Type uG} [Monoid G]
    {M : Type*} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M] :
    M →ₗ[k] NumberTheory.oneCocycleSubmodule k G M where
  toFun X := ⟨NumberTheory.principalOneCoboundary G X,
    NumberTheory.isOneCocycle_principalOneCoboundary X⟩
  map_add' X Y := Subtype.ext <| funext fun g ↦ by
    simp [NumberTheory.principalOneCoboundary_apply, smul_add]; abel
  map_smul' c X := Subtype.ext <| funext fun g ↦ by
    simp [NumberTheory.principalOneCoboundary_apply, smul_comm, smul_sub]

/-- Abstract 4-term framing exact sequence for any deformation condition pulled back along a
tangent-cohomology-compatible quotient transformation `η : F_fr ⟶ F_def`. -/
private theorem exact_four_term_of_cohomTangentBridge
    {𝒪 : Type*} [CommRing 𝒪] {k : Type*} [Field k] [Algebra 𝒪 k]
    {G : Type uG} [Monoid G] {M : Type*} [AddCommGroup M] [Module k M]
    [DistribMulAction G M] [SMulCommClass G k M]
    {F_fr F_def : ArtinLocalAlg 𝒪 k ⥤ Type uW}
    [IsPredeformationFunctor F_fr] [SatisfiesH2 F_fr]
    [IsPredeformationFunctor F_def] [SatisfiesH2 F_def]
    (η : F_fr ⟶ F_def) (D : Subfunctor F_def) [IsDeformationCondition D]
    (e_fr : NumberTheory.oneCocycleSubmodule k G M ≃ₗ[k] TangentSpace F_fr)
    (e_def : NumberTheory.FirstCohomology G M ≃ₗ[k] TangentSpace F_def)
    (hcomm : ∀ z, e_def (NumberTheory.firstCohomologyLinearMk k G M z) =
      tangentLinearMap η (e_fr z))
    (δ : M →ₗ[k] TangentSpace (D.preimage η).toFunctor)
    (π : TangentSpace (D.preimage η).toFunctor →ₗ[k]
      (deformationTangentSubmodule D).comap e_def.toLinearMap)
    (hδ : ∀ X, tangentLinearMap (D.preimage η).ι (δ X) =
      e_fr (principalCoboundaryLinear (k := k) (G := G) X))
    (hπ : ∀ v, (π v).1 = NumberTheory.firstCohomologyLinearMk k G M
      (e_fr.symm (tangentLinearMap (D.preimage η).ι v))) :
    Function.Injective
        (LinearMap.ker (principalCoboundaryLinear (k := k) (G := G) (M := M))).subtype
      ∧ LinearMap.ker δ =
          LinearMap.range (LinearMap.ker (principalCoboundaryLinear (k := k) (G := G)
            (M := M))).subtype
      ∧ LinearMap.ker π = LinearMap.range δ
      ∧ Function.Surjective π := by
  refine ⟨Submodule.subtype_injective _, ?_, ?_, ?_⟩
  · ext X
    rw [LinearMap.mem_ker, Submodule.range_subtype, LinearMap.mem_ker]
    refine ⟨fun h ↦ e_fr.injective ((hδ X).symm.trans (by rw [h, map_zero, map_zero])),
      fun h ↦ tangentLinearMap_subfunctor_ι_injective (D.preimage η)
        ((hδ X).trans (by rw [h, map_zero, map_zero]))⟩
  · ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hv
      have hv0 : NumberTheory.firstCohomologyLinearMk k G M
          (e_fr.symm (tangentLinearMap (D.preimage η).ι v)) = 0 :=
        (hπ v).symm.trans (congrArg Subtype.val hv)
      rw [← LinearMap.mem_ker, NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
        NumberTheory.mem_oneCoboundarySubmodule_iff] at hv0
      obtain ⟨X, hX⟩ := hv0
      refine ⟨X, tangentLinearMap_subfunctor_ι_injective (D.preimage η) ?_⟩
      rw [hδ X]
      exact e_fr.symm.injective ((LinearEquiv.symm_apply_apply _ _).trans (Subtype.ext hX))
    · rintro ⟨X, rfl⟩
      apply Subtype.ext
      rw [hπ (δ X), hδ X, LinearEquiv.symm_apply_apply, Submodule.coe_zero, ← LinearMap.mem_ker,
        NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
        NumberTheory.mem_oneCoboundarySubmodule_iff]
      exact ⟨X, rfl⟩
  · rintro ⟨ξ, hξ⟩
    obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := k) ξ
    have hz : e_fr z ∈ deformationTangentSubmodule (D.preimage η) := by
      rw [deformationTangentSubmodule_preimage, Submodule.mem_comap, ← hcomm z]
      exact hξ
    let v := (subfunctorTangentLinearEquiv (D.preimage η)).symm ⟨e_fr z, hz⟩
    refine ⟨v, Subtype.ext ?_⟩
    have hv : tangentLinearMap (D.preimage η).ι v = e_fr z :=
      congrArg Subtype.val ((subfunctorTangentLinearEquiv (D.preimage η)).apply_symm_apply _)
    rw [hπ v, hv, LinearEquiv.symm_apply_apply]

section UnpolarizedGaloisFramed

variable {𝒪 : Type*} [CommRing 𝒪] {k : Type*} [Field k] [Algebra 𝒪 k]
  {G : Type uG} [Monoid G] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Framed lifting subfunctor $D^\square \subseteq \mathrm{Lift}_{\rho_0}$. -/
abbrev framedConditionSubfunctor {ρ₀ : G →* GeneralLinearGroup ι k}
    (D : Subfunctor (deformationFunctor (Λ := 𝒪) ρ₀)) :
    Subfunctor (framedDeformationFunctor (Λ := 𝒪) ρ₀) :=
  D.preimage (toDeformationNatTrans (Λ := 𝒪) ρ₀)
/-- Local $H^1$ tangent subspace $H^1_D(G, \mathrm{Ad}(\rho_0)) \subseteq H^1$. -/
@[expose] noncomputable def localH1Submodule {ρ₀ : G →* GeneralLinearGroup ι k}
    (D : Subfunctor (deformationFunctor (Λ := 𝒪) ρ₀)) [IsDeformationCondition D] :
    Submodule k (NumberTheory.FirstCohomology G (AdjointModule ρ₀)) :=
  (deformationTangentSubmodule D).comap
    (deformationTangentCohomologyLinearEquiv (Λ := 𝒪) ρ₀).toLinearMap
/-- Local $Z^1$ framed tangent subspace $Z^1_D(G, \mathrm{Ad}(\rho_0)) \subseteq Z^1$. -/
@[expose] noncomputable def localZ1Submodule {ρ₀ : G →* GeneralLinearGroup ι k}
    (D : Subfunctor (deformationFunctor (Λ := 𝒪) ρ₀)) [IsDeformationCondition D] :
    Submodule k (NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)) :=
  (deformationTangentSubmodule (framedConditionSubfunctor D)).comap
    (framedTangentCohomologyLinearEquiv (Λ := 𝒪) ρ₀).toLinearMap
/-- Principal-coboundary map $\mathrm{Ad}(\rho_0) \to Z^1(G, \mathrm{Ad}(\rho_0))$. -/
@[expose] def adjointCoboundaryMap (ρ₀ : G →* GeneralLinearGroup ι k) :
    AdjointModule ρ₀ →ₗ[k] NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀) where
  toFun X := ⟨NumberTheory.principalOneCoboundary G X,
    NumberTheory.isOneCocycle_principalOneCoboundary X⟩
  map_add' X Y := Subtype.ext <| funext fun g ↦ by
    simp [NumberTheory.principalOneCoboundary_apply, smul_add]; abel
  map_smul' c X := Subtype.ext <| funext fun g ↦ by
    simp [NumberTheory.principalOneCoboundary_apply, smul_comm, smul_sub]
/-- The $G$-invariant adjoint centralizer $H^0(G, \mathrm{Ad}(\rho_0))$. -/
@[expose] def adjointH0Submodule (ρ₀ : G →* GeneralLinearGroup ι k) :
    Submodule k (AdjointModule ρ₀) := LinearMap.ker (adjointCoboundaryMap ρ₀)
/-- Characterization of $H^0(G, \mathrm{Ad}(\rho_0))$ as $G$-invariant endomorphisms. -/
theorem mem_adjointH0Submodule_iff {ρ₀ : G →* GeneralLinearGroup ι k}
    {X : AdjointModule ρ₀} : X ∈ adjointH0Submodule ρ₀ ↔ ∀ g : G, g • X = X := by
  change (⟨NumberTheory.principalOneCoboundary G X, _⟩ :
      NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)) = 0 ↔ _
  rw [Subtype.ext_iff]
  exact ⟨fun h g ↦ sub_eq_zero.mp (congrFun h g),
    fun h ↦ funext fun g ↦ sub_eq_zero.mpr (h g)⟩
/-- Exact preimage identification $Z^1_D = \pi^{-1}(H^1_D)$. -/
theorem localZ1Submodule_eq_comap_localH1Submodule {ρ₀ : G →* GeneralLinearGroup ι k}
    (D : Subfunctor (deformationFunctor (Λ := 𝒪) ρ₀)) [IsDeformationCondition D] :
    localZ1Submodule D =
      (localH1Submodule D).comap
        (NumberTheory.firstCohomologyLinearMk k G (AdjointModule ρ₀)) := by
  ext z
  simp only [localZ1Submodule, localH1Submodule, framedConditionSubfunctor,
    deformationTangentSubmodule_preimage, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    deformationTangentCohomologyLinearEquiv_apply_mk]
/-- Every coboundary in $\mathrm{im}(\mathrm{Ad}(\rho_0) \to Z^1)$ lies in $Z^1_D$. -/
theorem range_adjointCoboundaryMap_le_localZ1 {ρ₀ : G →* GeneralLinearGroup ι k}
    (D : Subfunctor (deformationFunctor (Λ := 𝒪) ρ₀)) [IsDeformationCondition D] :
    LinearMap.range (adjointCoboundaryMap ρ₀) ≤ localZ1Submodule D := by
  rintro z ⟨X, rfl⟩
  rw [localZ1Submodule_eq_comap_localH1Submodule, Submodule.mem_comap]
  have hzero : NumberTheory.firstCohomologyLinearMk k G (AdjointModule ρ₀)
      (adjointCoboundaryMap ρ₀ X) = 0 := by
    rw [← LinearMap.mem_ker, NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
      NumberTheory.mem_oneCoboundarySubmodule_iff]; exact ⟨X, rfl⟩
  rw [hzero]; exact Submodule.zero_mem _
/-- Infinitesimal framing coboundary map $\mathrm{Ad}(\rho_0) \to t_{D^\square}$. -/
@[expose] noncomputable def framingCoboundaryToTangent {ρ₀ : G →* GeneralLinearGroup ι k}
    (D : Subfunctor (deformationFunctor (Λ := 𝒪) ρ₀)) [IsDeformationCondition D] :
    AdjointModule ρ₀ →ₗ[k] TangentSpace (framedConditionSubfunctor D).toFunctor :=
  (subfunctorTangentLinearEquiv (framedConditionSubfunctor D)).symm.toLinearMap.comp
    (((framedTangentCohomologyLinearEquiv (Λ := 𝒪) ρ₀).toLinearMap.comp
      (adjointCoboundaryMap ρ₀)).codRestrict
        (deformationTangentSubmodule (framedConditionSubfunctor D))
        fun X ↦ range_adjointCoboundaryMap_le_localZ1 D ⟨X, rfl⟩)
/-- Forget-framing differential $t_{D^\square} \to H^1_D(G, \mathrm{Ad}(\rho_0))$. -/
@[expose] noncomputable def framedConditionTangentToH1 {ρ₀ : G →* GeneralLinearGroup ι k}
    (D : Subfunctor (deformationFunctor (Λ := 𝒪) ρ₀)) [IsDeformationCondition D] :
    TangentSpace (framedConditionSubfunctor D).toFunctor →ₗ[k] localH1Submodule D :=
  ((NumberTheory.firstCohomologyLinearMk k G (AdjointModule ρ₀)).comp
    ((framedTangentCohomologyLinearEquiv (Λ := 𝒪) ρ₀).symm.toLinearMap.comp
      (tangentLinearMap (framedConditionSubfunctor D).ι))).codRestrict
        (localH1Submodule D) fun v ↦ by
    have hv : (framedTangentCohomologyLinearEquiv (Λ := 𝒪) ρ₀).symm
        (tangentLinearMap (framedConditionSubfunctor D).ι v) ∈ localZ1Submodule D := by
      rw [localZ1Submodule, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply,
        ← range_tangentLinearMap_subfunctor_ι (framedConditionSubfunctor D)]
      exact ⟨v, rfl⟩
    rwa [localZ1Submodule_eq_comap_localH1Submodule, Submodule.mem_comap] at hv
/-- **Galois 4-term framing tangent exact sequence** $0 \to H^0 \to \mathrm{Ad}(\rho_0) \to
t_{D^\square} \to H^1_D \to 0$. -/
theorem framedCondition_tangent_exact {ρ₀ : G →* GeneralLinearGroup ι k}
    (D : Subfunctor (deformationFunctor (Λ := 𝒪) ρ₀)) [IsDeformationCondition D] :
    Function.Injective (adjointH0Submodule ρ₀).subtype ∧
      LinearMap.ker (framingCoboundaryToTangent D) =
        LinearMap.range (adjointH0Submodule ρ₀).subtype ∧
      LinearMap.ker (framedConditionTangentToH1 D) =
        LinearMap.range (framingCoboundaryToTangent D) ∧
      Function.Surjective (framedConditionTangentToH1 D) :=
  exact_four_term_of_cohomTangentBridge (toDeformationNatTrans (Λ := 𝒪) ρ₀) D
    (framedTangentCohomologyLinearEquiv (Λ := 𝒪) ρ₀)
    (deformationTangentCohomologyLinearEquiv (Λ := 𝒪) ρ₀)
    (deformationTangentCohomologyLinearEquiv_apply_mk (Λ := 𝒪) ρ₀)
    (framingCoboundaryToTangent D) (framedConditionTangentToH1 D)
    (fun _ ↦ congrArg Subtype.val
      ((subfunctorTangentLinearEquiv (framedConditionSubfunctor D)).apply_symm_apply _))
    (fun _ ↦ rfl)
/-- **Galois framed vs. unframed tangent dimension identity**:
$\dim_k t_{D^\square} + \dim_k H^0 = |\iota|^2 + \dim_k H^1_D$. -/
theorem finrank_framedConditionTangent_add_finrank_H0 {ρ₀ : G →* GeneralLinearGroup ι k}
    (D : Subfunctor (deformationFunctor (Λ := 𝒪) ρ₀)) [IsDeformationCondition D]
    [FiniteDimensional k (localH1Submodule D)] :
    finrank k (TangentSpace (framedConditionSubfunctor D).toFunctor) +
        finrank k (adjointH0Submodule ρ₀) =
      (Fintype.card ι) ^ 2 + finrank k (localH1Submodule D) := by
  obtain ⟨hinj, hkerδ, hkerπ, hsurjπ⟩ := framedCondition_tangent_exact D
  let eMat : AdjointModule ρ₀ ≃ₗ[k] Matrix ι ι k :=
    { toFun := fun X ↦ X.toMatrix, invFun := AdjointModule.ofMatrix,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have _ : FiniteDimensional k (AdjointModule ρ₀) := Module.Finite.equiv eMat.symm
  have h4 := (finrank_exact_four_term _ _ _ hinj hkerδ hkerπ hsurjπ).2
  have hadDim : finrank k (AdjointModule ρ₀) = (Fintype.card ι) ^ 2 := by
    rw [eMat.finrank_eq, finrank_matrix, finrank_self, mul_one, sq]
  rwa [hadDim] at h4

/-- Main tangent-space comparison with Fontaine–Laffaille $H^1_f$: if $H^0(G, \mathrm{Ad}(\rho_0))
\simeq_k H^0_{\mathrm{FL}}$ and $H^1_D(G, \mathrm{Ad}(\rho_0)) \simeq_k H^1_f$ for regular
Hodge–Tate weights $w(\tau)$, then $\dim_k t_{D^\square} = n^2 + d_v \frac{n(n-1)}{2}$ and
$t_{D^\square} \simeq_k t_v^{\square,\mathrm{cris}}(M) \simeq_k t_{F_{n^2 + d_v n(n-1)/2}}$. -/
theorem crystalline_framed_tangent_comparison {n d_v : ℕ} (hn : 1 ≤ n) (hfK : 1 ≤ d_v)
    {w : Fin d_v → Fin n → ℤ} (hw : ∀ τ : Fin d_v, Function.Injective (w τ))
    (M : FilteredFrobMod k d_v n)
    {ρ₀ : G →* GeneralLinearGroup (Fin n) k}
    (D : Subfunctor (deformationFunctor (Λ := 𝒪) ρ₀)) [IsDeformationCondition D]
    (e0 : adjointH0Submodule ρ₀ ≃ₗ[k] CrystFLH0 w hfK M)
    (e1 : localH1Submodule D ≃ₗ[k] CrystFLH1 w hfK M) :
    finrank k (TangentSpace (framedConditionSubfunctor D).toFunctor) = crystFramedRelDim d_v n ∧
      Nonempty (TangentSpace (framedConditionSubfunctor D).toFunctor ≃ₗ[k]
        FramedFLTangent w hfK M) ∧
      Nonempty (TangentSpace (framedConditionSubfunctor D).toFunctor ≃ₗ[k]
        TangentSpace (formalPowerSeriesFunctor 𝒪 k (crystFramedRelDim d_v n))) := by
  have _ : FiniteDimensional k (localH1Submodule D) := Module.Finite.equiv e1.symm
  let eMat : AdjointModule ρ₀ ≃ₗ[k] Matrix (Fin n) (Fin n) k :=
    { toFun := fun X ↦ X.toMatrix, invFun := AdjointModule.ofMatrix,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have _ : FiniteDimensional k (AdjointModule ρ₀) := Module.Finite.equiv eMat.symm
  obtain ⟨hinj, hkerδ, hkerπ, hsurjπ⟩ := framedCondition_tangent_exact D
  have _ : FiniteDimensional k (TangentSpace (framedConditionSubfunctor D).toFunctor) :=
    (finrank_exact_four_term _ _ _ hinj hkerδ hkerπ hsurjπ).1
  have hgal := finrank_framedConditionTangent_add_finrank_H0 D
  rw [Fintype.card_fin, e0.finrank_eq, e1.finrank_eq,
    (finrank_flExt1_euler_poincare w hfK M).2 hn hw] at hgal
  have hdim : finrank k (TangentSpace (framedConditionSubfunctor D).toFunctor) =
      crystFramedRelDim d_v n := by
    dsimp only [CrystFLH0] at hgal
    change finrank k _ = n ^ 2 + d_v * (n * (n - 1) / 2); omega
  have hflDim : finrank k (FramedFLTangent w hfK M) = crystFramedRelDim d_v n :=
    finrank_framedFLTangent_regular hn hfK hw M
  have hpsDim :
      finrank k (TangentSpace (formalPowerSeriesFunctor 𝒪 k (crystFramedRelDim d_v n))) =
        crystFramedRelDim d_v n :=
    finrank_tangentSpace_formalPowerSeriesFunctor 𝒪 k (crystFramedRelDim d_v n)
  exact ⟨hdim, ⟨LinearEquiv.ofFinrankEq _ _ (hdim.trans hflDim.symm)⟩,
    ⟨LinearEquiv.ofFinrankEq _ _ (hdim.trans hpsDim.symm)⟩⟩

end UnpolarizedGaloisFramed

/-- Relative-dimension rigidity: if `framedConditionSubfunctor D` is naturally isomorphic to
`formalPowerSeriesFunctor 𝒪 k d` and its local cohomology matches Fontaine–Laffaille $H^1_f$ for
regular weights, then it is formally smooth over $\mathcal{O}$ and
$d = n^2 + d_v \frac{n(n-1)}{2}$. -/
theorem crystalline_framed_relDim_rigidity {𝒪 : Type*} [CommRing 𝒪] {k : Type uG} [Field k]
    [Algebra 𝒪 k] {G : Type uG} [Monoid G] {n d_v d : ℕ} (hn : 1 ≤ n) (hfK : 1 ≤ d_v)
    {w : Fin d_v → Fin n → ℤ} (hw : ∀ τ : Fin d_v, Function.Injective (w τ))
    (M : FilteredFrobMod k d_v n)
    {ρ₀ : G →* GeneralLinearGroup (Fin n) k}
    (D : Subfunctor (deformationFunctor (Λ := 𝒪) ρ₀)) [IsDeformationCondition D]
    (e0 : adjointH0Submodule ρ₀ ≃ₗ[k] CrystFLH0 w hfK M)
    (e1 : localH1Submodule D ≃ₗ[k] CrystFLH1 w hfK M)
    (iso : (framedConditionSubfunctor D).toFunctor ≅ formalPowerSeriesFunctor 𝒪 k d) :
    IsFormallySmoothFunctor (framedConditionSubfunctor D).toFunctor ∧
      d = n ^ 2 + d_v * (n * (n - 1) / 2) := by
  have hsm : IsFormallySmoothFunctor (framedConditionSubfunctor D).toFunctor :=
    (isFormallySmoothFunctor_iff_of_iso iso).mpr
      (isFormallySmoothFunctor_formalPowerSeriesFunctor 𝒪 k d)
  have hdim1 := (crystalline_framed_tangent_comparison hn hfK hw M D e0 e1).1
  have hdim2 : finrank k (TangentSpace (framedConditionSubfunctor D).toFunctor) = d := by
    rw [(tangentEquivOfNatIso iso).finrank_eq, finrank_tangentSpace_formalPowerSeriesFunctor]
  exact ⟨hsm, hdim2.symm.trans hdim1⟩

section PolarizedGaloisFramed

variable {𝒪 : Type*} [CommRing 𝒪] {k : Type*} [Field k] [Algebra 𝒪 k]
  {Γ : Type uG} [Group Γ] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Polarized framed lifting subfunctor $D^{\square,\mathrm{pol}} \subseteq
\mathrm{Lift}^{\mathrm{pol}}_{r_0, \chi}$. -/
abbrev polarizedFramedConditionSubfunctor {r₀ : Γ →* CHTGroup ι k}
    {χ : Γ →* 𝒪ˣ} (D : Subfunctor (polarizedDeformationFunctor (Λ := 𝒪) r₀ χ)) :
    Subfunctor (polarizedFramedFunctor (Λ := 𝒪) r₀ χ) :=
  D.preimage (toPolarizedDeformationNatTrans (Λ := 𝒪) r₀ χ)
/-- Principal-coboundary map $\mathrm{ad}(r_0) \to Z^1(\Gamma, \mathrm{ad}(r_0))$. -/
@[expose] def polarizedAdjointCoboundaryMap (r₀ : Γ →* CHTGroup ι k) :
    PolarizedAdjointModule r₀ →ₗ[k]
      NumberTheory.oneCocycleSubmodule k Γ (PolarizedAdjointModule r₀) where
  toFun X := ⟨NumberTheory.principalOneCoboundary Γ X,
    NumberTheory.isOneCocycle_principalOneCoboundary X⟩
  map_add' X Y := Subtype.ext <| funext fun g ↦ by
    simp [NumberTheory.principalOneCoboundary_apply, smul_add]; abel
  map_smul' c X := Subtype.ext <| funext fun g ↦ by
    simp [NumberTheory.principalOneCoboundary_apply, smul_comm, smul_sub]
/-- The $\Gamma$-invariant polarized adjoint centralizer $H^0(\Gamma, \mathrm{ad}(r_0))$. -/
@[expose] def polarizedAdjointH0Submodule (r₀ : Γ →* CHTGroup ι k) :
    Submodule k (PolarizedAdjointModule r₀) := LinearMap.ker (polarizedAdjointCoboundaryMap r₀)

section PolarizedWithMultiplier

variable {r₀ : Γ →* CHTGroup ι k} {χ : Γ →* 𝒪ˣ}
  [hχ : Fact ((Units.map (algebraMap 𝒪 k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)]

/-- Polarized local cohomology tangent subspace $H^1_D(\Gamma, \mathrm{ad}(r_0))$. -/
@[expose] noncomputable def polarizedLocalH1Submodule
    (D : Subfunctor (polarizedDeformationFunctor (Λ := 𝒪) r₀ χ)) [IsDeformationCondition D] :
    Submodule k (NumberTheory.FirstCohomology Γ (PolarizedAdjointModule r₀)) :=
  (deformationTangentSubmodule D).comap
    (polarizedDeformationTangentEquiv (Λ := 𝒪) r₀ χ).toLinearMap
/-- Polarized local cocycle tangent subspace $Z^1_D(\Gamma, \mathrm{ad}(r_0))$. -/
@[expose] noncomputable def polarizedLocalZ1Submodule
    (D : Subfunctor (polarizedDeformationFunctor (Λ := 𝒪) r₀ χ)) [IsDeformationCondition D] :
    Submodule k (NumberTheory.oneCocycleSubmodule k Γ (PolarizedAdjointModule r₀)) :=
  (deformationTangentSubmodule (polarizedFramedConditionSubfunctor D)).comap
    (polarizedFramedTangentEquiv (Λ := 𝒪) r₀ χ).toLinearMap
/-- Exact preimage identification $Z^1_D = \pi^{-1}(H^1_D)$ in the polarized setting. -/
theorem polarizedLocalZ1Submodule_eq_comap_H1
    (D : Subfunctor (polarizedDeformationFunctor (Λ := 𝒪) r₀ χ)) [IsDeformationCondition D] :
    polarizedLocalZ1Submodule D =
      (polarizedLocalH1Submodule D).comap
        (NumberTheory.firstCohomologyLinearMk k Γ (PolarizedAdjointModule r₀)) := by
  ext z
  simp only [polarizedLocalZ1Submodule, polarizedLocalH1Submodule,
    polarizedFramedConditionSubfunctor, deformationTangentSubmodule_preimage, Submodule.mem_comap,
    LinearEquiv.coe_toLinearMap, polarizedDeformationTangentEquiv_apply_mk]
/-- Polarized framing coboundary map $\mathrm{ad}(r_0) \to t_{D^{\square,\mathrm{pol}}}$. -/
@[expose] noncomputable def polarizedFramingCoboundaryToTangent
    (D : Subfunctor (polarizedDeformationFunctor (Λ := 𝒪) r₀ χ)) [IsDeformationCondition D] :
    PolarizedAdjointModule r₀ →ₗ[k]
      TangentSpace (polarizedFramedConditionSubfunctor D).toFunctor :=
  (subfunctorTangentLinearEquiv (polarizedFramedConditionSubfunctor D)).symm.toLinearMap.comp
    (((polarizedFramedTangentEquiv (Λ := 𝒪) r₀ χ).toLinearMap.comp
      (polarizedAdjointCoboundaryMap r₀)).codRestrict
        (deformationTangentSubmodule (polarizedFramedConditionSubfunctor D))
        fun X ↦ by
          change polarizedAdjointCoboundaryMap r₀ X ∈ polarizedLocalZ1Submodule D
          rw [polarizedLocalZ1Submodule_eq_comap_H1, Submodule.mem_comap]
          have h0 : NumberTheory.firstCohomologyLinearMk k Γ (PolarizedAdjointModule r₀)
              (polarizedAdjointCoboundaryMap r₀ X) = 0 := by
            rw [← LinearMap.mem_ker, NumberTheory.ker_firstCohomologyLinearMk,
              Submodule.mem_comap, NumberTheory.mem_oneCoboundarySubmodule_iff]; exact ⟨X, rfl⟩
          rw [h0]; exact Submodule.zero_mem _)
/-- Forget-framing differential $t_{D^{\square,\mathrm{pol}}} \to H^1_D(\Gamma, \mathrm{ad})$. -/
@[expose] noncomputable def polarizedFramedConditionTangentToH1
    (D : Subfunctor (polarizedDeformationFunctor (Λ := 𝒪) r₀ χ)) [IsDeformationCondition D] :
    TangentSpace (polarizedFramedConditionSubfunctor D).toFunctor →ₗ[k]
      polarizedLocalH1Submodule D :=
  ((NumberTheory.firstCohomologyLinearMk k Γ (PolarizedAdjointModule r₀)).comp
    ((polarizedFramedTangentEquiv (Λ := 𝒪) r₀ χ).symm.toLinearMap.comp
      (tangentLinearMap (polarizedFramedConditionSubfunctor D).ι))).codRestrict
        (polarizedLocalH1Submodule D) fun v ↦ by
    have hv : (polarizedFramedTangentEquiv (Λ := 𝒪) r₀ χ).symm
        (tangentLinearMap (polarizedFramedConditionSubfunctor D).ι v) ∈
          polarizedLocalZ1Submodule D := by
      rw [polarizedLocalZ1Submodule, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply,
        ← range_tangentLinearMap_subfunctor_ι (polarizedFramedConditionSubfunctor D)]
      exact ⟨v, rfl⟩
    rwa [polarizedLocalZ1Submodule_eq_comap_H1, Submodule.mem_comap] at hv
/-- **Polarized Galois 4-term framing tangent exact sequence**
$0 \to H^0 \to \mathrm{ad}(r_0) \to t_{D^{\square,\mathrm{pol}}} \to H^1_D \to 0$. -/
theorem polarizedFramedCondition_tangent_exact
    (D : Subfunctor (polarizedDeformationFunctor (Λ := 𝒪) r₀ χ)) [IsDeformationCondition D] :
    Function.Injective (polarizedAdjointH0Submodule r₀).subtype ∧
      LinearMap.ker (polarizedFramingCoboundaryToTangent D) =
        LinearMap.range (polarizedAdjointH0Submodule r₀).subtype ∧
      LinearMap.ker (polarizedFramedConditionTangentToH1 D) =
        LinearMap.range (polarizedFramingCoboundaryToTangent D) ∧
      Function.Surjective (polarizedFramedConditionTangentToH1 D) :=
  exact_four_term_of_cohomTangentBridge (toPolarizedDeformationNatTrans (Λ := 𝒪) r₀ χ) D
    (polarizedFramedTangentEquiv (Λ := 𝒪) r₀ χ)
    (polarizedDeformationTangentEquiv (Λ := 𝒪) r₀ χ)
    (polarizedDeformationTangentEquiv_apply_mk (Λ := 𝒪) r₀ χ)
    (polarizedFramingCoboundaryToTangent D) (polarizedFramedConditionTangentToH1 D)
    (fun _ ↦ congrArg Subtype.val
      ((subfunctorTangentLinearEquiv (polarizedFramedConditionSubfunctor D)).apply_symm_apply _))
    (fun _ ↦ rfl)
/-- **Polarized Galois framed vs. unframed tangent dimension identity**:
$\dim_k t_{D^{\square,\mathrm{pol}}} + \dim_k H^0 = |\iota|^2 + \dim_k H^1_D$. -/
theorem finrank_polarizedFramedConditionTangent_add_H0
    (D : Subfunctor (polarizedDeformationFunctor (Λ := 𝒪) r₀ χ)) [IsDeformationCondition D]
    [FiniteDimensional k (polarizedLocalH1Submodule D)] :
    finrank k (TangentSpace (polarizedFramedConditionSubfunctor D).toFunctor) +
        finrank k (polarizedAdjointH0Submodule r₀) =
      (Fintype.card ι) ^ 2 + finrank k (polarizedLocalH1Submodule D) := by
  obtain ⟨hinj, hkerδ, hkerπ, hsurjπ⟩ := polarizedFramedCondition_tangent_exact D
  let eMat : PolarizedAdjointModule r₀ ≃ₗ[k] Matrix ι ι k :=
    { toFun := fun X ↦ X.toMatrix, invFun := fun M ↦ ⟨M⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have _ : FiniteDimensional k (PolarizedAdjointModule r₀) := Module.Finite.equiv eMat.symm
  have h4 := (finrank_exact_four_term _ _ _ hinj hkerδ hkerπ hsurjπ).2
  have hadDim : finrank k (PolarizedAdjointModule r₀) = (Fintype.card ι) ^ 2 := by
    rw [eMat.finrank_eq, finrank_matrix, finrank_self, mul_one, sq]
  rwa [hadDim] at h4

end PolarizedWithMultiplier

/-- Multiplier compatibility for split-place embeddings `CHTGroup.ofGL.comp ρ₀` with trivial
multiplier `1`. -/
local instance instFactMultiplierOfGLOne (ρ₀ : Γ →* GeneralLinearGroup ι k) :
    Fact ((Units.map (algebraMap 𝒪 k).toMonoidHom).comp (1 : Γ →* 𝒪ˣ) =
      CHTGroup.multiplier.comp (CHTGroup.ofGL.comp ρ₀)) :=
  ⟨MonoidHom.ext fun _ ↦ by simp⟩

/-- Split-place polarized-to-$\mathrm{GL}_n$ crystalline reduction: transporting a local
deformation condition $D \subseteq \mathrm{Def}_{\rho_0}$ along `ofGLPolarizedDeformationNatIso`
induces a natural isomorphism $D^\square \cong D^{\square,\mathrm{pol}}$ preserving formal
smoothness and tangent dimension. -/
theorem splitPlace_polarizedFramed_smooth_and_dim {ρ₀ : Γ →* GeneralLinearGroup ι k}
    (D : Subfunctor (deformationFunctor (Λ := 𝒪) ρ₀)) [IsDeformationCondition D] :
    let Dpol : Subfunctor (polarizedDeformationFunctor (Λ := 𝒪) (CHTGroup.ofGL.comp ρ₀) 1) :=
      D.preimage (ofGLPolarizedDeformationNatIso (Λ := 𝒪) ρ₀).inv
    Nonempty ((framedConditionSubfunctor D).toFunctor ≅
      (polarizedFramedConditionSubfunctor Dpol).toFunctor) ∧
    (IsFormallySmoothFunctor (framedConditionSubfunctor D).toFunctor ↔
      IsFormallySmoothFunctor (polarizedFramedConditionSubfunctor Dpol).toFunctor) ∧
    finrank k (TangentSpace (framedConditionSubfunctor D).toFunctor) =
      finrank k (TangentSpace (polarizedFramedConditionSubfunctor Dpol).toFunctor) := by
  intro Dpol
  have hmem_iff : ∀ (A : ArtinLocalAlg 𝒪 k) (ρ : (framedDeformationFunctor (Λ := 𝒪) ρ₀).obj A),
      ρ ∈ (framedConditionSubfunctor D).obj A ↔
        (ofGLPolarizedFramedNatIso (Λ := 𝒪) ρ₀).hom.app A ρ ∈
          (polarizedFramedConditionSubfunctor Dpol).obj A := fun A ρ ↦ by
    have hcomm : (ofGLPolarizedDeformationNatIso (Λ := 𝒪) ρ₀).inv.app A
        ((toPolarizedDeformationNatTrans (Λ := 𝒪) (CHTGroup.ofGL.comp ρ₀) 1).app A
          ((ofGLPolarizedFramedNatIso (Λ := 𝒪) ρ₀).hom.app A ρ)) =
        (toDeformationNatTrans (Λ := 𝒪) ρ₀).app A ρ := by
      have hq : (toPolarizedDeformationNatTrans (Λ := 𝒪) (CHTGroup.ofGL.comp ρ₀) 1).app A
          ((ofGLPolarizedFramedNatIso (Λ := 𝒪) ρ₀).hom.app A ρ) =
          (ofGLPolarizedDeformationNatIso (Λ := 𝒪) ρ₀).hom.app A
            ((toDeformationNatTrans (Λ := 𝒪) ρ₀).app A ρ) := by
        have h1 : (toPolarizedDeformationNatTrans (Λ := 𝒪) (CHTGroup.ofGL.comp ρ₀) 1).app A
            ((ofGLPolarizedFramedNatIso (Λ := 𝒪) ρ₀).hom.app A ρ) =
            PolarizedDeformation.mk (ofGLPolarizedFramedEquiv ρ₀ A ρ) :=
          toPolarizedDeformationNatTrans_app_apply (Λ := 𝒪) (CHTGroup.ofGL.comp ρ₀) 1 A _
        have h2 : (ofGLPolarizedDeformationNatIso (Λ := 𝒪) ρ₀).hom.app A
            ((toDeformationNatTrans (Λ := 𝒪) ρ₀).app A ρ) =
            ofGLPolarizedDeformationEquiv ρ₀ A (Deformation.mk ρ) :=
          congrArg ((ofGLPolarizedDeformationNatIso (Λ := 𝒪) ρ₀).hom.app A)
            (toDeformationNatTrans_app_apply (Λ := 𝒪) ρ₀ A ρ)
        let ρ' : FramedLift ρ₀ A := ρ
        have h3 : PolarizedDeformation.mk (ofGLPolarizedFramedEquiv ρ₀ A ρ') =
            ofGLPolarizedDeformationEquiv ρ₀ A (Deformation.mk ρ') := by
          rw [Deformation.mk_def]; rfl
        exact h1.trans (h3.trans h2.symm)
      rw [hq]
      exact congrArg (fun g ↦ g ((toDeformationNatTrans (Λ := 𝒪) ρ₀).app A ρ))
        ((ofGLPolarizedDeformationNatIso (Λ := 𝒪) ρ₀).hom_inv_id_app A)
    change ((toDeformationNatTrans (Λ := 𝒪) ρ₀).app A ρ) ∈ D.obj A ↔
      ((ofGLPolarizedDeformationNatIso (Λ := 𝒪) ρ₀).inv.app A
        ((toPolarizedDeformationNatTrans (Λ := 𝒪) (CHTGroup.ofGL.comp ρ₀) 1).app A
          ((ofGLPolarizedFramedNatIso (Λ := 𝒪) ρ₀).hom.app A ρ))) ∈ D.obj A
    rw [hcomm]
  let iso : (framedConditionSubfunctor D).toFunctor ≅
      (polarizedFramedConditionSubfunctor Dpol).toFunctor :=
    NatIso.ofComponents
      (fun A ↦ Equiv.toIso
        { toFun := fun ⟨ρ, hρ⟩ ↦
            ⟨(ofGLPolarizedFramedNatIso (Λ := 𝒪) ρ₀).hom.app A ρ, (hmem_iff A ρ).mp hρ⟩
          invFun := fun ⟨r, hr⟩ ↦
            ⟨(ofGLPolarizedFramedNatIso (Λ := 𝒪) ρ₀).inv.app A r,
              (hmem_iff A ((ofGLPolarizedFramedNatIso (Λ := 𝒪) ρ₀).inv.app A r)).mpr (by
                simpa using hr)⟩
          left_inv := fun ⟨ρ, _⟩ ↦ Subtype.ext <|
            congrArg (fun g ↦ g ρ) ((ofGLPolarizedFramedNatIso (Λ := 𝒪) ρ₀).hom_inv_id_app A)
          right_inv := fun ⟨r, _⟩ ↦ Subtype.ext <|
            congrArg (fun g ↦ g r) ((ofGLPolarizedFramedNatIso (Λ := 𝒪) ρ₀).inv_hom_id_app A) })
      (fun {A B} f ↦ by
        ext ⟨ρ, _⟩
        exact Subtype.ext <|
          congrArg (fun g ↦ g ρ) ((ofGLPolarizedFramedNatIso (Λ := 𝒪) ρ₀).hom.naturality f))
  exact ⟨⟨iso⟩, isFormallySmoothFunctor_iff_of_iso iso,
    (tangentEquivOfNatIso iso).finrank_eq⟩
end PolarizedGaloisFramed
/-- Rank-3 unitary Fontaine–Laffaille local crystalline ring bridge connecting
`UnitaryCrystallineSelmer.isFontaineLaffailleRegular_and_shortFiltered_of_flRange3` to
`crystallinePowerSeriesRing` (Krull dimension $10 + 3 d_v$ over any DVR) and `FramedFLTangent`
(dimension $9 + 3 d_v$). -/
theorem rankThree_flRange_crystalline_local_ring
    {k : Type*} [Field k] {p d_v : ℕ} (hfK : 1 ≤ d_v) {w : Fin 3 → ℕ}
    (hfl : NumberTheory.GaloisDeformation.FontaineLiftDim3.IsFontaineLaffailleRange3 p
      (fun i ↦ (w i : ℤ)))
    {R M_mod : Type*} [CommRing R] [AddCommGroup M_mod] [Module R M_mod]
    (F : NumberTheory.GaloisDeformation.FontaineLaffLift.FilteredModule R M_mod)
    (hAdm : NumberTheory.GaloisDeformation.FontaineLaffLift.IsAdmissibleFiltered F)
    (hMin : F.minWeight = (w 0 : ℤ)) (hMax : F.maxWeight = (w 2 : ℤ))
    (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    (M_frob : FilteredFrobMod k d_v 3) :
    NumberTheory.GaloisDeformation.CrysSubspaceU3.IsFontaineLaffailleRegular p (w 0) (w 1) (w 2) ∧
      NumberTheory.GaloisDeformation.FontaineLaffLift.IsShortFiltered p F ∧
      IsStrictlyOrderedFLWeight p (fun i : Fin 3 ↦ (w i : ℤ)) ∧
      crystFramedRelDim d_v 3 = 9 + 3 * d_v ∧
      finrank k (FramedFLTangent (fun _ : Fin d_v ↦ fun i : Fin 3 ↦ (w i : ℤ)) hfK M_frob) =
        9 + 3 * d_v ∧
      ringKrullDim (crystallinePowerSeriesRing 𝒪 d_v 3) =
        ((10 + 3 * d_v : ℕ) : WithBot ℕ∞) := by
  have hbridge :=
    UnitaryCrystallineSelmer.isFontaineLaffailleRegular_and_shortFiltered_of_flRange3
      (K := k) hfl F hAdm hMin hMax d_v 0
  have hord : IsStrictlyOrderedFLWeight p (fun i : Fin 3 ↦ (w i : ℤ)) :=
    isStrictlyOrderedFLWeight_of_endpoints (n := 3) (by omega) (by have := hfl.1; omega)
      hfl.2.1 hfl.2.2
  have hinj : Function.Injective (fun i : Fin 3 ↦ (w i : ℤ)) := hfl.2.1.injective
  have hdim_eq : crystFramedRelDim d_v 3 = 9 + 3 * d_v := by
    change 3 ^ 2 + d_v * (3 * (3 - 1) / 2) = 9 + 3 * d_v; omega
  have htan :
      finrank k (FramedFLTangent (fun _ : Fin d_v ↦ fun i : Fin 3 ↦ (w i : ℤ)) hfK M_frob) =
        9 + 3 * d_v := by
    rw [finrank_framedFLTangent_regular (by omega) hfK (fun _ ↦ hinj) M_frob]; omega
  have hkrull : ringKrullDim (crystallinePowerSeriesRing 𝒪 d_v 3) =
      ((10 + 3 * d_v : ℕ) : WithBot ℕ∞) := by
    rw [crystallinePowerSeriesRing_dvr_krullDim 𝒪 d_v 3]; congr 1; omega
  exact ⟨hbridge.1, hbridge.2.1, hord, hdim_eq, htan, hkrull⟩
end GaloisFramedComparison
/-! ### Section 4: Multi-Place Local Patching Ring and Thorne/CHT Numerical Balance -/
section MultiPlacePatching
universe u v

/-- Multi-place formal power series functor $\prod_{v \in S} F_{d(v)}$ on `ArtinLocalAlg 𝒪 k`. -/
@[expose] def multiPlaceFormalPowerSeriesFunctor (𝒪 : Type u) [CommRing 𝒪] (k : Type v)
    [Field k] [Algebra 𝒪 k] {S : Type v} (d : S → ℕ) : ArtinLocalAlg 𝒪 k ⥤ Type v where
  obj A := ∀ s : S, (formalPowerSeriesFunctor 𝒪 k (d s)).obj A
  map f := TypeCat.ofHom fun x s ↦ (formalPowerSeriesFunctor 𝒪 k (d s)).map f (x s)
  map_id _ := by ext x s; rfl
  map_comp _ _ := by ext x s; rfl
/-- Natural isomorphism $\prod_{s \in S} F_{d(s)} \cong F_{\sum_s d(s)}$ for finite $S$. -/
@[expose] noncomputable def multiPlaceFormalPowerSeriesIso (𝒪 : Type u) [CommRing 𝒪]
    (k : Type v) [Field k] [Algebra 𝒪 k] {S : Type v} [Fintype S] (d : S → ℕ) :
    multiPlaceFormalPowerSeriesFunctor 𝒪 k d ≅
      formalPowerSeriesFunctor 𝒪 k (∑ s : S, d s) := by
  let eIdx : (Σ s : S, Fin (d s)) ≃ Fin (∑ s : S, d s) :=
    (Fintype.equivFin (Σ s : S, Fin (d s))).trans
      (finCongr (by rw [Fintype.card_sigma]; simp [Fintype.card_fin]))
  let eCur : ∀ α : Type v, (∀ s : S, Fin (d s) → α) ≃ ((Σ s : S, Fin (d s)) → α) := fun _ ↦
    { toFun := fun f p ↦ f p.1 p.2, invFun := fun g s i ↦ g ⟨s, i⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  refine NatIso.ofComponents (fun A ↦ Equiv.toIso
    ((eCur (maximalIdeal A.obj.left)).trans
      (Equiv.arrowCongr eIdx (Equiv.refl _)))) fun {A B} f ↦ ?_
  ext x; rfl

/-- Thorne/CHT multi-place local crystalline patching balance: over finite places $S$ with
local degrees summing to $D^+$, the product functor is formally smooth over $\mathcal{O}$, has
Krull dimension $1 + |S| n^2 + D^+ \frac{n(n-1)}{2}$ over any DVR, and cancels archimedean
$D^+ \cdot \mathrm{unArchPlus}(n)$ with Euler–Poincaré defect `0`. -/
theorem thorne_localCrystalline_patching_dimension (𝒪 : Type u) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] (k : Type v) [Field k] [Algebra 𝒪 k]
    {S : Type v} [Fintype S] (deg : S → ℕ) (n : ℕ) :
    let Dplus := ∑ v : S, deg v
    let dLoc := fun v : S ↦ crystFramedRelDim (deg v) n
    ∑ v : S, dLoc v = Fintype.card S * n ^ 2 + Dplus * (n * (n - 1) / 2) ∧
      IsFormallySmoothFunctor (multiPlaceFormalPowerSeriesFunctor 𝒪 k dLoc) ∧
      ringKrullDim (MvPowerSeries (Fin (∑ v : S, dLoc v)) 𝒪) =
        ((1 + (Fintype.card S * n ^ 2 + Dplus * (n * (n - 1) / 2)) : ℕ) : WithBot ℕ∞) ∧
      PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.eulerPoincareDefect
        (∑ v : S, dLoc v - Fintype.card S * n ^ 2)
        (Dplus * PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.unArchPlus n) = 0 := by
  intro Dplus dLoc
  have hsum : ∑ v : S, dLoc v = Fintype.card S * n ^ 2 + Dplus * (n * (n - 1) / 2) := by
    have hterm : ∀ v : S, dLoc v = n ^ 2 + deg v * (n * (n - 1) / 2) := fun _ ↦ rfl
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, ← Finset.sum_mul]
  have hsm : IsFormallySmoothFunctor (multiPlaceFormalPowerSeriesFunctor 𝒪 k dLoc) :=
    (isFormallySmoothFunctor_iff_of_iso (multiPlaceFormalPowerSeriesIso 𝒪 k dLoc)).mpr
      (isFormallySmoothFunctor_formalPowerSeriesFunctor 𝒪 k (∑ v : S, dLoc v))
  have hkrull : ringKrullDim (MvPowerSeries (Fin (∑ v : S, dLoc v)) 𝒪) =
      ((1 + (Fintype.card S * n ^ 2 + Dplus * (n * (n - 1) / 2)) : ℕ) : WithBot ℕ∞) := by
    rw [MvPowerSeries.ringKrullDim_fin_eq_add,
      IsPrincipalIdealRing.ringKrullDim_eq_one 𝒪 (IsDiscreteValuationRing.not_isField 𝒪), hsum]
    push_cast; rfl
  have hbal :
      PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.eulerPoincareDefect
        (∑ v : S, dLoc v - Fintype.card S * n ^ 2)
        (Dplus * PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille.unArchPlus n) = 0 := by
    rw [hsum, Nat.add_sub_cancel_left]
    change ((Dplus * (n * (n - 1) / 2) : ℕ) : ℤ) - ((Dplus * (n * (n - 1) / 2) : ℕ) : ℤ) = 0
    exact sub_self _
  exact ⟨hsum, hsm, hkrull, hbal⟩
end MultiPlacePatching
/-! ### Section 5: Formal-Smoothness Separation and Ground Realizations -/
section SharpnessAndGroundRealizations
universe u

/-- Sharpness of formal smoothness: `corepFunctor (ArtinLocalAlg.dualNumbers k k)` has
$1$-dimensional tangent space yet is not formally smooth over $k$ (the identity fails to lift
across $k[t]/(t^3) \twoheadrightarrow k[\varepsilon]$). -/
theorem not_isFormallySmoothFunctor_corep_dualNumbers (k : Type u) [Field k] :
    finrank k (TangentSpace (corepFunctor (ArtinLocalAlg.dualNumbers k k))) = 1 ∧
      ¬ IsFormallySmoothFunctor (corepFunctor (ArtinLocalAlg.dualNumbers k k)) := by
  constructor
  · let epsM : maximalIdeal (ArtinLocalAlg.dualNumbers k k).obj.left :=
      ⟨(DualNumber.eps : k[ε]), ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mpr (fst_inr k 1)⟩
    let toK : TangentSpace (corepFunctor (ArtinLocalAlg.dualNumbers k k)) →ₗ[k] k :=
      { toFun := fun v ↦
          corepTangentLinearEquiv (ArtinLocalAlg.dualNumbers k k) v
            ((maximalIdeal _).toCotangent epsM)
        map_add' := fun v₁ v₂ ↦ by rw [map_add]; rfl
        map_smul' := fun c v ↦ by rw [map_smul]; rfl }
    have hbij : Function.Bijective toK := by
      refine ⟨fun v₁ v₂ h ↦ (corepTangentLinearEquiv _).injective ?_, fun c ↦ ?_⟩
      · ext z
        obtain ⟨⟨y, hy⟩, rfl⟩ := (maximalIdeal _).toCotangent_surjective z
        let y' : k[ε] := y; let c : k := y'.snd
        let cR : (ArtinLocalAlg.dualNumbers k k).obj.left := inl c
        have hyeq : (⟨y, hy⟩ : maximalIdeal (ArtinLocalAlg.dualNumbers k k).obj.left) =
            cR • epsM := Subtype.ext <| by
          change y' = inl c * DualNumber.eps
          exact TrivSqZeroExt.ext
            (by rw [ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff.mp hy, DualNumber.eps,
              inl_mul_inr, fst_inr])
            (by rw [DualNumber.eps, inl_mul_inr, snd_inr, smul_eq_mul, mul_one])
        have hcot : (maximalIdeal _).toCotangent ⟨y, hy⟩ =
            c • (maximalIdeal _).toCotangent epsM := by
          rw [hyeq, map_smul]
          exact algebraMap_smul (ArtinLocalAlg.dualNumbers k k).obj.left c _
        rw [hcot, map_smul, map_smul]; exact congrArg (c • ·) h
      · let v1 : TangentSpace (corepFunctor (ArtinLocalAlg.dualNumbers k k)) :=
          ⟨𝟙 (ArtinLocalAlg.dualNumbers k k)⟩
        have hv1 : toK v1 = 1 := by
          change corepTangentLinearEquiv (ArtinLocalAlg.dualNumbers k k) v1
              ((maximalIdeal _).toCotangent epsM) = 1
          rw [corepTangentLinearEquiv_apply_toCotangent]; exact DualNumber.snd_eps
        exact ⟨c • v1, by rw [map_smul, hv1, smul_eq_mul, mul_one]⟩
    rw [(LinearEquiv.ofBijective toK hbij).finrank_eq, finrank_self]
  · intro hsm
    let π := ArtinLocalAlg.truncatedPolyCubeToDualNumbers k
    obtain ⟨φ, hφ⟩ := hsm π (ArtinLocalAlg.truncatedPolyCubeToDualNumbers_surjective k)
      (𝟙 (ArtinLocalAlg.dualNumbers k k))
    let φ' : ArtinLocalAlg.dualNumbers k k ⟶ ArtinLocalAlg.truncatedPoly k 3 := φ
    let epsR : (ArtinLocalAlg.dualNumbers k k).obj.left := DualNumber.eps
    let x : (ArtinLocalAlg.truncatedPoly k 3).obj.left := φ'.hom.left.hom epsR
    have hxsq : (x : AdjoinRoot ((Polynomial.X : Polynomial k) ^ 3)) ^ 2 = 0 := by
      have h2 : x ^ 2 = 0 := by
        dsimp only [x]; rw [← map_pow, pow_two]
        have heps2 : epsR * epsR = 0 := DualNumber.eps_mul_eps
        rw [heps2, map_zero]
      exact h2
    have hπx : (π.hom.left.hom x : k[ε]) = DualNumber.eps :=
      congrArg (fun g : ArtinLocalAlg.dualNumbers k k ⟶ ArtinLocalAlg.dualNumbers k k ↦
        g.hom.left.hom epsR) hφ
    let x' : AdjoinRoot ((Polynomial.X : Polynomial k) ^ 3) := x
    obtain ⟨a, b, c, hx_dec⟩ := ArtinLocalAlg.adjoinRoot_X_cube_decompose x'
    have hπ_eval : (π.hom.left.hom x : k[ε]) = inl a + inr b := by
      rw [ArtinLocalAlg.truncatedPolyCubeToDualNumbers_apply x]
      change ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom k x' = inl a + inr b
      rw [hx_dec, map_add, map_add, map_mul, map_mul,
        ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_of,
        ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_of,
        ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_of,
        ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_root,
        ArtinLocalAlg.adjoinRootCubeToDualNumbersAlgHom_root_sq,
        mul_zero, add_zero, DualNumber.eps, inl_mul_inr, smul_eq_mul, mul_one]
    have hab : a = 0 ∧ b = 1 := by
      have heq : (inl a + inr b : k[ε]) = inr 1 := hπ_eval.symm.trans hπx
      exact ⟨by simpa using congrArg fst heq, by simpa using congrArg snd heq⟩
    rcases hab with ⟨rfl, rfl⟩
    rw [map_zero, zero_add, map_one, one_mul] at hx_dec
    have ht3 := ArtinLocalAlg.adjoinRoot_X_cube_root_pow_three k
    have ht4 : (AdjoinRoot.root ((Polynomial.X : Polynomial k) ^ 3)) ^ 4 = 0 := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, pow_add, ht3, zero_mul]
    have hsq_eq : x' ^ 2 = (AdjoinRoot.root ((Polynomial.X : Polynomial k) ^ 3)) ^ 2 := by
      rw [hx_dec]; set t := AdjoinRoot.root ((Polynomial.X : Polynomial k) ^ 3)
      have hcalc : (t + AdjoinRoot.of _ c * t ^ 2) ^ 2 =
          t ^ 2 + 2 * AdjoinRoot.of _ c * t ^ 3 + (AdjoinRoot.of _ c) ^ 2 * t ^ 4 := by ring
      rw [hcalc, ht3, ht4, mul_zero, mul_zero, add_zero, add_zero]
    exact ArtinLocalAlg.adjoinRoot_X_cube_root_sq_ne_zero k (hsq_eq.symm.trans hxsq)

private instance instFactPrimeFiveCLR : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance instFactPrimeSevenCLR : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Ground realizations verifying smoothness, Krull dimensions over `ℤ_[5]`, and arbitrary-rank
(`n = 2, 3, 4`, `d_v = 1, 2`) framed tangent dimensions over `ZMod 5` and `ZMod 7`. -/
example :
    crystFramedRelDim 1 2 = 5 ∧ crystFramedRelDim 2 2 = 6 ∧
      crystFramedRelDim 1 3 = 12 ∧ crystFramedRelDim 2 3 = 15 ∧
      crystFramedRelDim 1 4 = 22 ∧ crystFramedRelDim 2 4 = 28 ∧
      ringKrullDim (crystallinePowerSeriesRing ℤ_[5] 1 3) = (13 : WithBot ℕ∞) ∧
      ringKrullDim (crystallinePowerSeriesRing ℤ_[5] 2 3) = (16 : WithBot ℕ∞) ∧
      finrank (ZMod 5)
        (TangentSpace (formalPowerSeriesFunctor (ZMod 5) (ZMod 5) 12)) = 12 ∧
      finrank (ZMod 7)
        (FramedFLTangent (fun _ : Fin 2 ↦ (![0, 1, 2, 3] : Fin 4 → ℤ)) (by decide)
          (trivialFrobMod (ZMod 7) 2 4)) = 28 ∧
      IsFormallySmoothFunctor (formalPowerSeriesFunctor (ZMod 5) (ZMod 5) 12) := by
  have hinj4 : Function.Injective (![0, 1, 2, 3] : Fin 4 → ℤ) := by decide
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_,
    isFormallySmoothFunctor_formalPowerSeriesFunctor (ZMod 5) (ZMod 5) 12⟩
  · simpa using crystallinePowerSeriesRing_dvr_krullDim ℤ_[5] 1 3
  · simpa using crystallinePowerSeriesRing_dvr_krullDim ℤ_[5] 2 3
  · exact finrank_tangentSpace_formalPowerSeriesFunctor (ZMod 5) (ZMod 5) 12
  · simpa using finrank_framedFLTangent_regular (R := ZMod 7) (by omega) (by decide)
      (fun _ : Fin 2 ↦ hinj4) (trivialFrobMod (ZMod 7) 2 4)

end SharpnessAndGroundRealizations

end PaperLib.NumberTheory.GaloisDeformation.ThornePatching
