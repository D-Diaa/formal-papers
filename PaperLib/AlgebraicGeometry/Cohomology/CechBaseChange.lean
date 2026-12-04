module

public import PaperLib.AlgebraicGeometry.Cohomology.MumfordComplex
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk

import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Flat
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv

/-!
# Bounded Flat Ordered Čech Complex and Base-Change Compatibility

For a quasi-compact separated scheme `X` over a commutative ring `R` and a quasi-coherent
`𝒪_X`-module `M` with `R`-flat stalks, this module constructs a strictly bounded cochain complex
of flat `R`-modules (the ordered Čech complex on a finite affine open cover of `X`) computing
`H^q(X, M)` and `H^q(Y, g^* M)` for every base change `Y = X ×_R R'`, compatibly with the
canonical cohomology base-change map.

## Main declarations

* `AlgebraicGeometry.exists_bounded_flat_cechComplex_baseChange`: existence of a strictly bounded
  complex of flat `R`-modules computing `H^q(X, M)` and every base change `H^q(Y, g^* M)`, whose
  scalar-extension homology map is bijective iff `cohomologyBaseChange H M q` is bijective.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct
open scoped ChangeOfRings
open TauCeti TauCeti.CategoryTheory TauCeti.Topology TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry

universe u

local instance (S : Scheme.{u}) : HasFiniteBiproducts S.Modules := .of_hasFiniteProducts

private lemma rel_succ (n : ℕ) : (ComplexShape.up ℕ).Rel n (n + 1) := rfl

section ExactRightIso

private def exactRightIsoOfIso {R₀ : Type u} [CommRing R₀]
    {A₂ A₃ A₁ B₂ B₃ B₁ : ModuleCat.{u} R₀}
    {fA : A₂ ⟶ A₃} {gA : A₃ ⟶ A₁} {wA : fA ≫ gA = 0} (hEA : (ShortComplex.mk fA gA wA).Exact)
    [Epi gA]
    {fB : B₂ ⟶ B₃} {gB : B₃ ⟶ B₁} {wB : fB ≫ gB = 0} (hEB : (ShortComplex.mk fB gB wB).Exact)
    [Epi gB]
    (e₂ : A₂ ≅ B₂) (e₃ : A₃ ≅ B₃) (hcomm : fA ≫ e₃.hom = e₂.hom ≫ fB) :
    A₁ ≅ B₁ where
  hom := hEA.desc (e₃.hom ≫ gB) (by rw [← Category.assoc, hcomm, Category.assoc, wB, comp_zero])
  inv := hEB.desc (e₃.inv ≫ gA) (by
    rw [← cancel_epi e₂.hom, reassoc_of% hcomm.symm, e₃.hom_inv_id_assoc, wA, comp_zero])
  hom_inv_id := by
    rw [← cancel_epi gA, hEA.g_desc_assoc, Category.assoc, hEB.g_desc, e₃.hom_inv_id_assoc,
      Category.comp_id]
  inv_hom_id := by
    rw [← cancel_epi gB, hEB.g_desc_assoc, Category.assoc, hEA.g_desc, e₃.inv_hom_id_assoc,
      Category.comp_id]

private lemma exactRightIsoOfIso_g {R₀ : Type u} [CommRing R₀]
    {A₂ A₃ A₁ B₂ B₃ B₁ : ModuleCat.{u} R₀}
    {fA : A₂ ⟶ A₃} {gA : A₃ ⟶ A₁} {wA : fA ≫ gA = 0} (hEA : (ShortComplex.mk fA gA wA).Exact)
    [Epi gA]
    {fB : B₂ ⟶ B₃} {gB : B₃ ⟶ B₁} {wB : fB ≫ gB = 0} (hEB : (ShortComplex.mk fB gB wB).Exact)
    [Epi gB]
    (e₂ : A₂ ≅ B₂) (e₃ : A₃ ≅ B₃) (hcomm : fA ≫ e₃.hom = e₂.hom ≫ fB) :
    gA ≫ (exactRightIsoOfIso hEA hEB e₂ e₃ hcomm).hom = e₃.hom ≫ gB :=
  hEA.g_desc _ _

end ExactRightIso

section HomologyExtendDelta

variable {R : Type u} [CommRing R]

private def mkPt {M : ModuleCat.{u} R} (x : M) : ModuleCat.of R R ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R M x)

private lemma mkPt_one {M : ModuleCat.{u} R} (x : M) : mkPt x (1 : R) = x :=
  (LinearMap.toSpanSingleton_apply R M x 1).trans (one_smul R x)

private lemma mkPt_comp {M N : ModuleCat.{u} R} (x : M) (f : M ⟶ N) :
    mkPt x ≫ f = mkPt (f x) :=
  ModuleCat.hom_ext (LinearMap.ext_ring (by simp [mkPt]))

private lemma δ_liftCycles_eq {S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ)}
    (hS : S.ShortExact) (q : ℕ)
    (x₃ : S.X₃.X q) (hx₃ : S.X₃.d q (q + 1) x₃ = 0)
    (x₂ : S.X₂.X q) (hx₂ : S.g.f q x₂ = x₃)
    (x₁ : S.X₁.X (q + 1)) (hx₁ : S.f.f (q + 1) x₁ = S.X₂.d q (q + 1) x₂) :
    ∃ (z₃ : (S.X₃.sc q).cycles) (z₁ : (S.X₁.sc (q + 1)).cycles),
      (S.X₃.sc q).iCycles z₃ = x₃ ∧ (S.X₁.sc (q + 1)).iCycles z₁ = x₁ ∧
      (hS.δ q (q + 1) (rel_succ q)) ((S.X₃.sc q).homologyπ z₃) =
        (S.X₁.sc (q + 1)).homologyπ z₁ := by
  have h0 : mkPt (0 : S.X₃.X (q + 1)) = 0 := ModuleCat.hom_ext (LinearMap.ext_ring (by simp [mkPt]))
  have hnext0 : (ComplexShape.up ℕ).next q = q + 1 := (ComplexShape.up ℕ).next_eq' (rel_succ q)
  have hnext : (ComplexShape.up ℕ).next (q + 1) = q + 2 :=
    (ComplexShape.up ℕ).next_eq' (rel_succ (q + 1))
  have h1 : mkPt x₃ ≫ S.X₃.d q (q + 1) = 0 := by rw [mkPt_comp, hx₃, h0]
  have h2 : mkPt x₂ ≫ S.g.f q = mkPt x₃ := by rw [mkPt_comp, hx₂]
  have h3 : mkPt x₁ ≫ S.f.f (q + 1) = mkPt x₂ ≫ S.X₂.d q (q + 1) := by
    rw [mkPt_comp, mkPt_comp, hx₁]
  have h10 : mkPt x₁ ≫ S.X₁.d (q + 1) (q + 2) = 0 := by
    have _ : Mono (S.f.f (q + 2)) :=
      (hS.map_of_exact (HomologicalComplex.eval _ _ (q + 2))).mono_f
    rw [← cancel_mono (S.f.f (q + 2)), Category.assoc, ← S.f.comm (q + 1) (q + 2),
      ← Category.assoc, h3, Category.assoc, S.X₂.d_comp_d, comp_zero, zero_comp]
  have hδ := congrArg (fun ψ ↦ ψ (1 : R))
    (hS.δ_eq q (q + 1) (rel_succ q) _ h1 _ h2 _ h3 (q + 2) hnext)
  let z₃ : (S.X₃.sc q).cycles := (S.X₃.liftCycles (mkPt x₃) (q + 1) hnext0 h1) (1 : R)
  let z₁ : (S.X₁.sc (q + 1)).cycles := (S.X₁.liftCycles (mkPt x₁) (q + 2) hnext h10) (1 : R)
  refine ⟨z₃, z₁,
    (congrArg (fun ψ ↦ ψ (1 : R))
      (S.X₃.liftCycles_i (mkPt x₃) (q + 1) hnext0 h1)).trans (mkPt_one x₃),
    (congrArg (fun ψ ↦ ψ (1 : R))
      (S.X₁.liftCycles_i (mkPt x₁) (q + 2) hnext h10)).trans (mkPt_one x₁), ?_⟩
  simp only [ConcreteCategory.comp_apply] at hδ
  exact hδ

private lemma homologyExtendScalars_δ (R' : Type u) [CommRing R'] [Algebra R R']
    {S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ)}
    (hS : S.ShortExact) (hS' : (S.map (extendScalarsComplex R')).ShortExact) (q : ℕ) :
    (hS'.δ q (q + 1) (rel_succ q)).hom ∘ₗ homologyExtendScalars R' S.X₃ q =
      homologyExtendScalars R' S.X₁ (q + 1) ∘ₗ (hS.δ q (q + 1) (rel_succ q)).hom.baseChange R' := by
  let S' := S.map (extendScalarsComplex R')
  refine LinearMap.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | tmul s h =>
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]
    obtain ⟨z₃, rfl⟩ := (ModuleCat.epi_iff_surjective (S.X₃.sc q).homologyπ).mp inferInstance h
    let x₃ : S.X₃.X q := (S.X₃.sc q).iCycles z₃
    have hx₃ : S.X₃.d q (q + 1) x₃ = 0 := congrArg (fun ψ ↦ ψ z₃) (S.X₃.iCycles_d q (q + 1))
    have hEpiG : Epi (S.g.f q) := (hS.map_of_exact (HomologicalComplex.eval _ _ q)).epi_g
    obtain ⟨x₂, hx₂⟩ := (ModuleCat.epi_iff_surjective (S.g.f q)).mp hEpiG x₃
    have hdx₂ : S.g.f (q + 1) (S.X₂.d q (q + 1) x₂) = 0 := by
      have hcomm := congrArg (fun ψ ↦ ψ x₂) (S.g.comm q (q + 1))
      simp only [ConcreteCategory.comp_apply] at hcomm
      rw [← hcomm, hx₂, hx₃]
    obtain ⟨x₁, hx₁'⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (hS.map_of_exact (HomologicalComplex.eval _ _ (q + 1))).exact _ hdx₂
    have hx₁ : S.f.f (q + 1) x₁ = S.X₂.d q (q + 1) x₂ := hx₁'
    obtain ⟨w₃, z₁, hw₃, hz₁, hδ⟩ := δ_liftCycles_eq hS q x₃ hx₃ x₂ hx₂ x₁ hx₁
    have hzw : w₃ = z₃ :=
      (ModuleCat.mono_iff_injective (S.X₃.sc q).iCycles).mp inferInstance hw₃
    have hx₃' : S'.X₃.d q (q + 1) ((1 : R') ⊗ₜ[R,algebraMap R R'] x₃) = 0 := by
      change (ModuleCat.extendScalars (algebraMap R R')).map (S.X₃.d q (q + 1))
        ((1 : R') ⊗ₜ[R,algebraMap R R'] x₃) = 0
      rw [ModuleCat.ExtendScalars.map_tmul, hx₃, TensorProduct.tmul_zero]
      rfl
    have hx₂' : S'.g.f q ((1 : R') ⊗ₜ[R,algebraMap R R'] x₂) =
        (1 : R') ⊗ₜ[R,algebraMap R R'] x₃ := by
      change (ModuleCat.extendScalars (algebraMap R R')).map (S.g.f q)
        ((1 : R') ⊗ₜ[R,algebraMap R R'] x₂) = _
      rw [ModuleCat.ExtendScalars.map_tmul, hx₂]
    have hx₁'' : S'.f.f (q + 1) ((1 : R') ⊗ₜ[R,algebraMap R R'] x₁) =
        S'.X₂.d q (q + 1) ((1 : R') ⊗ₜ[R,algebraMap R R'] x₂) := by
      change (ModuleCat.extendScalars (algebraMap R R')).map (S.f.f (q + 1))
          ((1 : R') ⊗ₜ[R,algebraMap R R'] x₁) =
        (ModuleCat.extendScalars (algebraMap R R')).map (S.X₂.d q (q + 1))
          ((1 : R') ⊗ₜ[R,algebraMap R R'] x₂)
      rw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.ExtendScalars.map_tmul, hx₁]
    obtain ⟨z₃', z₁', hz₃', hz₁', hδ'⟩ := δ_liftCycles_eq hS' q _ hx₃' _ hx₂' _ hx₁''
    have hL := congrArg (hS'.δ q (q + 1) (rel_succ q))
      (homologyExtendScalars_tmul_homologyπ R' S.X₃ q z₃ z₃' hz₃' s)
    have hR := homologyExtendScalars_tmul_homologyπ R' S.X₁ (q + 1) z₁ z₁'
      (hz₁'.trans (congrArg ((1 : R') ⊗ₜ[R,algebraMap R R'] ·) hz₁.symm)) s
    have h1 : (hS'.δ q (q + 1) (rel_succ q)) (s • (S'.X₃.sc q).homologyπ z₃') =
        s • (S'.X₁.sc (q + 1)).homologyπ z₁' :=
      ((hS'.δ q (q + 1) (rel_succ q)).hom.map_smul s (S'.X₃.homologyπ q z₃')).trans
        (congrArg (s • ·) hδ')
    exact hL.trans <| (h1.trans hR.symm).trans <|
      congrArg (homologyExtendScalars R' S.X₁ (q + 1)) <|
        congrArg (s ⊗ₜ[R] ·) (hδ.symm.trans (by rw [hzw]))

end HomologyExtendDelta

section QcohResolution

@[irreducible] private def pullbackRestrictIso {X Y : Scheme.{u}} (g : Y ⟶ X) (W : X.Opens) :
    Scheme.Modules.pullback g ⋙ restrictFunctor (g ⁻¹ᵁ W).ι ≅
      restrictFunctor W.ι ⋙ Scheme.Modules.pullback (g ∣_ W) :=
  Functor.isoWhiskerLeft (Scheme.Modules.pullback g) (restrictFunctorIsoPullback (g ⁻¹ᵁ W).ι)
    ≪≫ pullbackComp (g ⁻¹ᵁ W).ι g ≪≫ pullbackCongr (morphismRestrict_ι g W).symm ≪≫
    (pullbackComp (g ∣_ W) W.ι).symm ≪≫
    Functor.isoWhiskerRight (restrictFunctorIsoPullback W.ι).symm _

private lemma pullback_split_of_split {X Y : Scheme.{u}} (g : Y ⟶ X) {M N : X.Modules}
    (f : M ⟶ N) (W : X.Opens) {r : (restrictFunctor W.ι).obj N ⟶ (restrictFunctor W.ι).obj M}
    (hr : (restrictFunctor W.ι).map f ≫ r = 𝟙 _) :
    ∃ s, (restrictFunctor (g ⁻¹ᵁ W).ι).map ((Scheme.Modules.pullback g).map f) ≫ s = 𝟙 _ := by
  let e := pullbackRestrictIso g W
  refine ⟨e.hom.app N ≫ (Scheme.Modules.pullback (g ∣_ W)).map r ≫ e.inv.app M, ?_⟩
  have hnat := e.hom.naturality f
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  rw [← Category.assoc, hnat, Category.assoc, ← Category.assoc _ _ (e.inv.app M),
    ← CategoryTheory.Functor.map_comp, hr, CategoryTheory.Functor.map_id, Category.id_comp,
    e.hom_inv_id_app]
  rfl

variable {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)

private lemma mono_of_local_split (hcover : ⨆ i, U i = ⊤) {M N : X.Modules} (f : M ⟶ N)
    (hsplit : ∀ i, ∃ r, (restrictFunctor (U i).ι).map f ≫ r = 𝟙 _) : Mono f := by
  rw [Scheme.Modules.mono_iff_of_isOpenCover (show TopologicalSpace.IsOpenCover U from hcover)]
  intro i
  obtain ⟨r, hr⟩ := hsplit i
  let e := restrictFunctorIsoPullback (U i).ι
  have _ : IsSplitMono ((Scheme.Modules.pullback (U i).ι).map f) :=
    ⟨⟨e.inv.app _ ≫ r ≫ e.hom.app M, by
      rw [← Category.assoc, e.inv.naturality, Category.assoc, ← Category.assoc _ r,
        hr, Category.id_comp, e.inv_hom_id_app]⟩⟩
  infer_instance

private lemma isAffineHom_ι [IsAffineHom (pullback.diagonal (terminal.from X))]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (i : ι) :
    IsAffineHom (U i).ι :=
  ⟨fun V hV ↦ (U i).ι.isAffineOpen_iff_of_isOpenImmersion.mp (by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact (by simpa using hU {i} (Finset.singleton_nonempty i) : IsAffineOpen (U i)).inf hV)⟩

variable [Finite ι]

private def qcohResEmb (M : X.Modules) :
    M ⟶ ⨁ fun i ↦ (pushforward (U i).ι).obj ((restrictFunctor (U i).ι).obj M) :=
  biproduct.lift fun i ↦ (restrictAdjunction (U i).ι).unit.app M

private abbrev qcohRes (M : X.Modules) : ShortComplex X.Modules :=
  ShortComplex.mk (qcohResEmb U M) (cokernel.π (qcohResEmb U M))
    (cokernel.condition (qcohResEmb U M))

private lemma qcohRes_split (M : X.Modules) (i : ι) :
    ∃ r, (restrictFunctor (U i).ι).map (qcohRes U M).f ≫ r = 𝟙 _ := by
  let F := fun j ↦ (pushforward (U j).ι).obj ((restrictFunctor (U j).ι).obj M)
  refine ⟨(restrictFunctor (U i).ι).map (biproduct.π F i) ≫
    (restrictAdjunction (U i).ι).counit.app ((restrictFunctor (U i).ι).obj M), ?_⟩
  rw [← Category.assoc, ← Functor.map_comp]
  exact (congrArg (fun φ ↦ (restrictFunctor (U i).ι).map φ ≫ _)
    (biproduct.lift_π (fun j ↦ (restrictAdjunction (U j).ι).unit.app M) i)).trans
    ((restrictAdjunction (U i).ι).left_triangle_components M)

private lemma qcohRes_shortExact (hcover : ⨆ i, U i = ⊤) (M : X.Modules) :
    (qcohRes U M).ShortExact :=
  .mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    (mono_of_local_split U hcover _ (qcohRes_split U M)) inferInstance

private lemma qcohRes_X₂_isQuasicoherent [IsAffineHom (pullback.diagonal (terminal.from X))]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (M : X.Modules) [M.IsQuasicoherent] :
    (qcohRes U M).X₂.IsQuasicoherent := by
  have _ : HasFiniteBiproducts X.Modules := .of_hasFiniteProducts
  let F := fun i ↦ (pushforward (U i).ι).obj ((restrictFunctor (U i).ι).obj M)
  refine TauCeti.AlgebraicGeometry.isQuasicoherent_of_isColimit (K := Discrete.functor F)
    (fun j ↦ ?_) (biproduct.isColimit F)
  have _ := isAffineHom_ι U hU j.as
  have _ := isQuasicoherent_restrictFunctor (U j.as).ι M
  change (F j.as).IsQuasicoherent
  infer_instance

private lemma qcohRes_X₃_isQuasicoherent [IsAffineHom (pullback.diagonal (terminal.from X))]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (M : X.Modules) [M.IsQuasicoherent] :
    (qcohRes U M).X₃.IsQuasicoherent := by
  have _ := qcohRes_X₂_isQuasicoherent U hU M
  exact TauCeti.AlgebraicGeometry.isQuasicoherent_of_isColimit
    (K := parallelPair (qcohRes U M).f 0) (fun j ↦ by cases j <;> assumption)
    (colimit.isColimit (parallelPair (qcohRes U M).f 0))

private lemma qcohRes_subsingleton_cohomology [IsAffineHom (pullback.diagonal (terminal.from X))]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] (k : ℕ) :
    Subsingleton (Cohomology (qcohRes U M).X₂ (k + 1)) := by
  have _ : HasFiniteBiproducts X.Modules := .of_hasFiniteProducts
  let _ : Fintype ι := Fintype.ofFinite ι
  let F := fun i ↦ (pushforward (U i).ι).obj ((restrictFunctor (U i).ι).obj M)
  have hUi (i : ι) : IsAffineOpen (U i) := by simpa using hU {i} (Finset.singleton_nonempty i)
  have hzero (i : ι) : IsZero ((cohomologyFunctor X (k + 1)).obj (F i)) := by
    have _ := isAffineHom_ι U hU i
    have _ : IsAffine (U i).toScheme := hUi i
    have _ := isQuasicoherent_restrictFunctor (U i).ι M
    have hsub : Subsingleton (Cohomology (F i) (k + 1)) :=
      ((U i).ι.cohomologyPushforwardIsoOfIsAffineHom U hUi hcover _
        (k + 1)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
        (subsingleton_cohomology_succ_of_isAffine _ k)
    exact @AddCommGrpCat.isZero_of_subsingleton _ hsub
  refine AddCommGrpCat.subsingleton_of_isZero (G := (cohomologyFunctor X (k + 1)).obj (⨁ F)) ?_
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← biproduct.total, Functor.map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [CategoryTheory.Functor.map_comp, (hzero i).eq_of_tgt
    ((cohomologyFunctor X (k + 1)).map (biproduct.π F i)) 0, zero_comp]

private def qcohResMap {M N : X.Modules} (f : M ⟶ N) : qcohRes U M ⟶ qcohRes U N :=
  let τ₂ : (qcohRes U M).X₂ ⟶ (qcohRes U N).X₂ :=
    biproduct.map fun i ↦ (pushforward (U i).ι).map ((restrictFunctor (U i).ι).map f)
  have hcomm : f ≫ (qcohRes U N).f = (qcohRes U M).f ≫ τ₂ := by
    refine biproduct.hom_ext _ _ fun i ↦ ?_
    simp only [qcohRes, qcohResEmb, τ₂, Category.assoc, biproduct.lift_π, biproduct.map_π,
      biproduct.lift_π_assoc]
    exact (restrictAdjunction (U i).ι).unit.naturality f
  { τ₁ := f
    τ₂ := τ₂
    τ₃ := cokernel.desc _ (τ₂ ≫ (qcohRes U N).g) (by
      rw [← Category.assoc, ← hcomm, Category.assoc, (qcohRes U N).zero, comp_zero])
    comm₁₂ := hcomm
    comm₂₃ := (cokernel.π_desc _ _ _).symm }

private lemma qcohRes_pullback_split {Y : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules) (i : ι) :
    ∃ s, (restrictFunctor (g ⁻¹ᵁ U i).ι).map ((Scheme.Modules.pullback g).map (qcohRes U M).f) ≫
        s = 𝟙 _ := by
  obtain ⟨r, hr⟩ := qcohRes_split U M i
  exact pullback_split_of_split g (qcohRes U M).f (U i) hr

private def pullbackCokernelOfπ {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {A B : C} (f : A ⟶ B) [HasCokernel f] [HasCokernel (F.map f)]
    [PreservesColimit (parallelPair f 0) F] :
    IsColimit (CokernelCofork.ofπ
      ((ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).map F).g
      ((ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).map F).zero) :=
  let eCok := PreservesCokernel.iso F f
  IsColimit.ofIsoColimit (cokernelIsCokernel (F.map f))
    (Cocone.ext eCok.symm fun j ↦ by
      cases j
      · simp [eCok, CokernelCofork.ofπ, ← CategoryTheory.Functor.map_comp, cokernel.condition]
      · simp [eCok, CokernelCofork.ofπ])

private def qcohResPullbackCokernel {Y : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules) :
    IsColimit (CokernelCofork.ofπ ((qcohRes U M).map (Scheme.Modules.pullback g)).g
      ((qcohRes U M).map (Scheme.Modules.pullback g)).zero) :=
  pullbackCokernelOfπ (Scheme.Modules.pullback g) (qcohResEmb U M)

private lemma qcohRes_pullback_shortExact (hcover : ⨆ i, U i = ⊤) {Y : Scheme.{u}} (g : Y ⟶ X)
    (M : X.Modules) : ((qcohRes U M).map (Scheme.Modules.pullback g)).ShortExact := by
  have hcovV : ⨆ i, g ⁻¹ᵁ U i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hcover, Scheme.Hom.preimage_top]
  have _ : Epi ((qcohRes U M).map (Scheme.Modules.pullback g)).g :=
    inferInstanceAs (Epi ((Scheme.Modules.pullback g).map (qcohRes U M).g))
  exact .mk' (ShortComplex.exact_of_g_is_cokernel _ (qcohResPullbackCokernel U g M))
    (mono_of_local_split _ hcovV _ (qcohRes_pullback_split U g M)) inferInstance

@[irreducible] private def qcohResPullbackτ₂ {Y : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules) :
    (Scheme.Modules.pullback g).obj (qcohRes U M).X₂ ⟶
      (qcohRes (fun i ↦ g ⁻¹ᵁ U i) ((Scheme.Modules.pullback g).obj M)).X₂ :=
  biproduct.lift fun i ↦
    (restrictAdjunction (g ⁻¹ᵁ U i).ι).homEquiv _ _ (qcohRes_pullback_split U g M i).choose

private lemma qcohResPullbackτ₂_comm {Y : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules) :
    ((qcohRes U M).map (Scheme.Modules.pullback g)).f ≫ qcohResPullbackτ₂ U g M =
      (qcohRes (fun i ↦ g ⁻¹ᵁ U i) ((Scheme.Modules.pullback g).obj M)).f := by
  unfold qcohResPullbackτ₂
  refine biproduct.hom_ext _ _ fun i ↦ ?_
  simp only [qcohRes, qcohResEmb, ShortComplex.map_f, Category.assoc, biproduct.lift_π]
  exact (((restrictAdjunction (g ⁻¹ᵁ U i).ι).homEquiv_naturality_left
    ((Scheme.Modules.pullback g).map (qcohRes U M).f)
    (qcohRes_pullback_split U g M i).choose).symm.trans <| by
      rw [(qcohRes_pullback_split U g M i).choose_spec, Adjunction.homEquiv_unit,
        CategoryTheory.Functor.map_id]
      exact Category.comp_id _)

private def qcohResPullbackHom {Y : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules) :
    (qcohRes U M).map (Scheme.Modules.pullback g) ⟶
      qcohRes (fun i ↦ g ⁻¹ᵁ U i) ((Scheme.Modules.pullback g).obj M) :=
  let V := fun i ↦ g ⁻¹ᵁ U i
  let gM := (Scheme.Modules.pullback g).obj M
  let cf := CokernelCofork.ofπ (qcohResPullbackτ₂ U g M ≫ (qcohRes V gM).g)
    (by rw [← Category.assoc, qcohResPullbackτ₂_comm U g M, (qcohRes V gM).zero])
  { τ₁ := 𝟙 gM
    τ₂ := qcohResPullbackτ₂ U g M
    τ₃ := (qcohResPullbackCokernel U g M).desc cf
    comm₁₂ := (Category.id_comp _).trans (qcohResPullbackτ₂_comm U g M).symm
    comm₂₃ := ((qcohResPullbackCokernel U g M).fac cf WalkingParallelPair.one).symm }

end QcohResolution

section CohDataDef

private structure CohData (S : Type u) [CommRing S] (X : Scheme.{u})
    [X.Over (Spec (.of S))] where
  obj : X.Modules → ℕ → ModuleCat.{u} S
  topIso : ∀ M : X.Modules, ((sectionsBasePresheafFunctor S).obj M).obj (op ⊤) ≅ obj M 0
  map : ∀ {M N : X.Modules}, (M ⟶ N) → ∀ n : ℕ, obj M n ⟶ obj N n
  δ : ∀ {T : ShortComplex X.Modules}, T.ShortExact → ∀ n : ℕ, obj T.X₃ n ⟶ obj T.X₁ (n + 1)

private def CohData.Valid {S : Type u} [CommRing S] {X : Scheme.{u}}
    [X.Over (Spec (.of S))] (D : CohData S X) : Prop :=
  (∀ (M : X.Modules) (n : ℕ), D.map (𝟙 M) n = 𝟙 (D.obj M n)) ∧
  (∀ {M N : X.Modules} (f : M ⟶ N),
    ((sectionsBasePresheafFunctor S).map f).app (op ⊤) ≫ (D.topIso N).hom =
      (D.topIso M).hom ≫ D.map f 0) ∧
  (∀ {T : ShortComplex X.Modules} (hT : T.ShortExact) (n : ℕ),
    ∃ hcomp : D.map T.g n ≫ D.δ hT n = 0,
      (ShortComplex.mk (D.map T.g n) (D.δ hT n) hcomp).Exact) ∧
  (∀ {T₁ T₂ : ShortComplex X.Modules} (hT₁ : T₁.ShortExact) (hT₂ : T₂.ShortExact)
    (φ : T₁ ⟶ T₂) (n : ℕ),
    D.map φ.τ₃ n ≫ D.δ hT₂ n = D.δ hT₁ n ≫ D.map φ.τ₁ (n + 1))

private def CohBCValid
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (DX : CohData R X) (DY : CohData R' Y)
    (bc : ∀ (M : X.Modules) (n : ℕ),
      R' ⊗[R] (DX.obj M n : Type u) →ₗ[R']
        (DY.obj ((Scheme.Modules.pullback g).obj M) n : Type u)) : Prop :=
  (∀ (M : X.Modules) (s : R')
    (m : ((sectionsBasePresheafFunctor R).obj M).obj (op ⊤)),
    s • (DY.topIso ((Scheme.Modules.pullback g).obj M)).hom
          (((sectionsPullbackExtend H.toCommSq M).app (op ⊤))
            ((1 : R') ⊗ₜ[R,algebraMap R R'] m)) =
      bc M 0 (s ⊗ₜ[R] (DX.topIso M).hom m)) ∧
  (∀ {T : ShortComplex X.Modules} (hT : T.ShortExact)
    (hT' : (T.map (Scheme.Modules.pullback g)).ShortExact) (q : ℕ),
    (DY.δ hT' q).hom ∘ₗ bc T.X₃ q =
      bc T.X₁ (q + 1) ∘ₗ (DX.δ hT q).hom.baseChange R')

end CohDataDef

section QcohCechIso

variable {S : Type u} [CommRing S] {X : Scheme.{u}} [X.Over (Spec (.of S))]

private instance instPreservesZeroMorphismsSectionsBasePresheafFunctor :
    (sectionsBasePresheafFunctor (X := X) S).PreservesZeroMorphisms where
  map_zero _ _ := by ext W x; rfl

private abbrev cechMod {ι : Type u} (U : ι → X.Opens) (M : X.Modules) :
    CochainComplex (ModuleCat.{u} S) ℕ :=
  (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)

variable {ι : Type u} (U : ι → X.Opens)

private lemma quasiIsoAt_cechAugmentation_sections (hcover : ⨆ i, U i = ⊤) (M : X.Modules) :
    QuasiIsoAt (cechAugmentation U isTerminalTop ((sectionsBasePresheafFunctor S).obj M)) 0 :=
  quasiIsoAt_cechAugmentation_zero_of_iSup_eq_top U hcover ⟨_,
    Presheaf.isSheaf_of_isSheaf_comp (Opens.grothendieckTopology X) _
      (forget₂ (ModuleCat.{u} S) Ab)
      ((Presheaf.isSheaf_of_iso_iff (sectionsBasePresheafCompForget₂Iso S M)).2 M.isSheaf)⟩

private def qcohCechZeroIso (D : CohData S X) (hcover : ⨆ i, U i = ⊤) (M : X.Modules) :
    (cechMod (S := S) U M).homology 0 ≅ D.obj M 0 :=
  have _ := quasiIsoAt_cechAugmentation_sections (S := S) U hcover M
  (asIso (HomologicalComplex.homologyMap
    (cechAugmentation U isTerminalTop ((sectionsBasePresheafFunctor S).obj M)) 0)).symm ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 _ ≪≫
    D.topIso M

private lemma qcohCechZeroIso_naturality (D : CohData S X) (hD : D.Valid) (hcover : ⨆ i, U i = ⊤)
    {M N : X.Modules} (f : M ⟶ N) :
    HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) 0 ≫
        (qcohCechZeroIso U D hcover N).hom =
      (qcohCechZeroIso U D hcover M).hom ≫ D.map f 0 := by
  have _ := quasiIsoAt_cechAugmentation_sections (S := S) U hcover M
  have _ := quasiIsoAt_cechAugmentation_sections (S := S) U hcover N
  rw [← cancel_epi (HomologicalComplex.homologyMap
    (cechAugmentation U isTerminalTop ((sectionsBasePresheafFunctor S).obj M)) 0)]
  simp only [qcohCechZeroIso, Iso.trans_hom, Iso.symm_hom, asIso_inv,
    ← HomologicalComplex.homologyMap_comp_assoc, cechAugmentation_naturality]
  simp only [HomologicalComplex.homologyMap_comp, Category.assoc, IsIso.hom_inv_id_assoc,
    HomologicalComplex.singleObjHomologySelfIso_hom_naturality_assoc]
  exact congrArg (_ ≫ ·) (hD.2.1 f)

private lemma shortExact_cechMod (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    {T : ShortComplex X.Modules} [T.X₁.IsQuasicoherent] (hT : T.ShortExact) :
    ((T.map (sectionsBasePresheafFunctor S)).map (cechComplexFunctor U)).ShortExact := by
  refine shortExact_map_cechComplexFunctor U (T.map (sectionsBasePresheafFunctor S)) fun m a ↦ ?_
  let W : X.Opens := ∏ᶜ fun j ↦ U (a j)
  have hW : IsAffineOpen W := CompleteLattice.finite_product_of_forall_finset_inf U hU a
  have hAb := _root_.CategoryTheory.Sheaf.H'.shortExact_map_sheafSections
    (shortExact_map_toSheaf hT) W (subsingleton_cohomologyOn_succ_of_isAffineOpen T.X₁ hW 0)
  exact ShortComplex.ShortExact.mk'
    ((ShortComplex.moduleCat_exact_iff _).2 ((ShortComplex.ab_exact_iff _).1 hAb.exact))
    ((ModuleCat.mono_iff_injective _).2 ((AddCommGrpCat.mono_iff_injective _).1 hAb.mono_f))
    ((ModuleCat.epi_iff_surjective _).2 ((AddCommGrpCat.epi_iff_surjective _).1 hAb.epi_g))

variable [Finite ι] [IsAffineHom (pullback.diagonal (terminal.from X))]

private lemma epi_δ_qcohRes (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    Epi ((shortExact_cechMod (S := S) U hU (qcohRes_shortExact U hcover M)).δ n (n + 1)
      (rel_succ n)) := by
  have _ := qcohRes_X₂_isQuasicoherent U hU M
  have hsub : Subsingleton ((cechMod (S := S) U (qcohRes U M).X₂).homology (n + 1)) :=
    (homologyCechComplexLinearEquiv (S := S) U hU hcover (qcohRes U M).X₂
      (n + 1)).toEquiv.subsingleton_congr.mpr
      (qcohRes_subsingleton_cohomology U hU hcover M n)
  refine (shortExact_cechMod (S := S) U hU (qcohRes_shortExact U hcover M)).epi_δ n (n + 1) _ ?_
  rw [IsZero.iff_id_eq_zero]
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ @Subsingleton.elim _ hsub x _)

@[irreducible] private def qcohCechStep (D : CohData S X) (hD : D.Valid)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (hEpiδ : ∀ (K : X.Modules) [K.IsQuasicoherent] (k : ℕ),
      Epi (D.δ (qcohRes_shortExact U hcover K) k))
    (n : ℕ)
    (e_n : ∀ (M : X.Modules) [M.IsQuasicoherent],
      (cechMod (S := S) U M).homology n ≅ D.obj M n)
    (nat_n : ∀ {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N),
      HomologicalComplex.homologyMap
          ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) n ≫ (e_n N).hom =
        (e_n M).hom ≫ D.map f n)
    (M : X.Modules) [M.IsQuasicoherent] :
    (cechMod (S := S) U M).homology (n + 1) ≅ D.obj M (n + 1) :=
  have _ := qcohRes_X₂_isQuasicoherent U hU M
  have _ := qcohRes_X₃_isQuasicoherent U hU M
  have _ := epi_δ_qcohRes (S := S) U hU hcover M n
  have _ := hEpiδ M n
  exactRightIsoOfIso
    ((shortExact_cechMod (S := S) U hU (qcohRes_shortExact U hcover M)).homology_exact₃
      n (n + 1) (rel_succ n))
    (hD.2.2.1 (qcohRes_shortExact U hcover M) n).choose_spec
    (e_n (qcohRes U M).X₂) (e_n (qcohRes U M).X₃) (nat_n (qcohRes U M).g)

private lemma qcohCechStep_δ (D : CohData S X) (hD : D.Valid)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (hEpiδ : ∀ (K : X.Modules) [K.IsQuasicoherent] (k : ℕ),
      Epi (D.δ (qcohRes_shortExact U hcover K) k))
    (n : ℕ)
    (e_n : ∀ (M : X.Modules) [M.IsQuasicoherent],
      (cechMod (S := S) U M).homology n ≅ D.obj M n)
    (nat_n : ∀ {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N),
      HomologicalComplex.homologyMap
          ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) n ≫ (e_n N).hom =
        (e_n M).hom ≫ D.map f n)
    (M : X.Modules) [M.IsQuasicoherent] :
    have _ := qcohRes_X₃_isQuasicoherent U hU M
    (shortExact_cechMod (S := S) U hU (qcohRes_shortExact U hcover M)).δ n (n + 1) (rel_succ n) ≫
        (qcohCechStep U D hD hU hcover hEpiδ n e_n nat_n M).hom =
      (e_n (qcohRes U M).X₃).hom ≫ D.δ (qcohRes_shortExact U hcover M) n := by
  have _ := qcohRes_X₂_isQuasicoherent U hU M
  have _ := qcohRes_X₃_isQuasicoherent U hU M
  have _ := epi_δ_qcohRes (S := S) U hU hcover M n
  have _ := hEpiδ M n
  unfold qcohCechStep
  exact exactRightIsoOfIso_g
    ((shortExact_cechMod (S := S) U hU (qcohRes_shortExact U hcover M)).homology_exact₃
      n (n + 1) (rel_succ n))
    (hD.2.2.1 (qcohRes_shortExact U hcover M) n).choose_spec
    (e_n (qcohRes U M).X₂) (e_n (qcohRes U M).X₃) (nat_n (qcohRes U M).g)

private lemma qcohCechStep_nat (D : CohData S X) (hD : D.Valid)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (hEpiδ : ∀ (K : X.Modules) [K.IsQuasicoherent] (k : ℕ),
      Epi (D.δ (qcohRes_shortExact U hcover K) k))
    (n : ℕ)
    (e_n : ∀ (M : X.Modules) [M.IsQuasicoherent],
      (cechMod (S := S) U M).homology n ≅ D.obj M n)
    (nat_n : ∀ {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N),
      HomologicalComplex.homologyMap
          ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) n ≫ (e_n N).hom =
        (e_n M).hom ≫ D.map f n)
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) :
    HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) (n + 1) ≫
        (qcohCechStep U D hD hU hcover hEpiδ n e_n nat_n N).hom =
      (qcohCechStep U D hD hU hcover hEpiδ n e_n nat_n M).hom ≫ D.map f (n + 1) := by
  have _ := qcohRes_X₃_isQuasicoherent U hU M
  have _ := qcohRes_X₃_isQuasicoherent U hU N
  let hČM := shortExact_cechMod (S := S) U hU (qcohRes_shortExact U hcover M)
  let hČN := shortExact_cechMod (S := S) U hU (qcohRes_shortExact U hcover N)
  have _ := epi_δ_qcohRes (S := S) U hU hcover M n
  rw [← cancel_epi (hČM.δ n (n + 1) (rel_succ n))]
  let φ := qcohResMap U f
  have hδC : hČM.δ n (n + 1) (rel_succ n) ≫
        HomologicalComplex.homologyMap
          ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) (n + 1) =
      HomologicalComplex.homologyMap
          ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map φ.τ₃)) n ≫
        hČN.δ n (n + 1) (rel_succ n) :=
    HomologicalComplex.HomologySequence.δ_naturality
      ((cechComplexFunctor U).mapShortComplex.map
        ((sectionsBasePresheafFunctor S).mapShortComplex.map φ)) hČM hČN n (n + 1) (rel_succ n)
  have hδH : D.map φ.τ₃ n ≫ D.δ (qcohRes_shortExact U hcover N) n =
      D.δ (qcohRes_shortExact U hcover M) n ≫ D.map f (n + 1) :=
    hD.2.2.2 (qcohRes_shortExact U hcover M) (qcohRes_shortExact U hcover N) φ n
  rw [reassoc_of% hδC, qcohCechStep_δ U D hD hU hcover hEpiδ n e_n nat_n N,
    reassoc_of% (nat_n φ.τ₃), hδH,
    ← reassoc_of% (qcohCechStep_δ U D hD hU hcover hEpiδ n e_n nat_n M)]

private def qcohCechIsoAndNat (D : CohData S X) (hD : D.Valid)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (hEpiδ : ∀ (K : X.Modules) [K.IsQuasicoherent] (k : ℕ),
      Epi (D.δ (qcohRes_shortExact U hcover K) k)) :
    (n : ℕ) →
      Σ' (e : ∀ (M : X.Modules) [M.IsQuasicoherent],
            (cechMod (S := S) U M).homology n ≅ D.obj M n),
        ∀ {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N),
          HomologicalComplex.homologyMap
              ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) n ≫ (e N).hom =
            (e M).hom ≫ D.map f n
  | 0 => ⟨fun M _ ↦ qcohCechZeroIso U D hcover M,
      fun f ↦ qcohCechZeroIso_naturality U D hD hcover f⟩
  | n + 1 =>
    let p := qcohCechIsoAndNat D hD hU hcover hEpiδ n
    ⟨fun M _ ↦ qcohCechStep U D hD hU hcover hEpiδ n p.1 p.2 M,
      fun f ↦ qcohCechStep_nat U D hD hU hcover hEpiδ n p.1 p.2 f⟩

@[irreducible] private def qcohCechIso (D : CohData S X) (hD : D.Valid)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (hEpiδ : ∀ (K : X.Modules) [K.IsQuasicoherent] (k : ℕ),
      Epi (D.δ (qcohRes_shortExact U hcover K) k))
    (n : ℕ) (M : X.Modules) [M.IsQuasicoherent] :
    (cechMod (S := S) U M).homology n ≅ D.obj M n :=
  (qcohCechIsoAndNat U D hD hU hcover hEpiδ n).1 M

private lemma qcohCechIso_zero (D : CohData S X) (hD : D.Valid)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (hEpiδ : ∀ (K : X.Modules) [K.IsQuasicoherent] (k : ℕ),
      Epi (D.δ (qcohRes_shortExact U hcover K) k))
    (M : X.Modules) [M.IsQuasicoherent] :
    qcohCechIso U D hD hU hcover hEpiδ 0 M = qcohCechZeroIso U D hcover M := by
  unfold qcohCechIso
  rfl

private lemma qcohCechIso_naturality (D : CohData S X) (hD : D.Valid)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (hEpiδ : ∀ (K : X.Modules) [K.IsQuasicoherent] (k : ℕ),
      Epi (D.δ (qcohRes_shortExact U hcover K) k))
    (n : ℕ) {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) :
    HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) n ≫
        (qcohCechIso U D hD hU hcover hEpiδ n N).hom =
      (qcohCechIso U D hD hU hcover hEpiδ n M).hom ≫ D.map f n := by
  unfold qcohCechIso
  exact (qcohCechIsoAndNat U D hD hU hcover hEpiδ n).2 f

private lemma δ_comp_qcohCechIso_hom (D : CohData S X) (hD : D.Valid)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (hEpiδ : ∀ (K : X.Modules) [K.IsQuasicoherent] (k : ℕ),
      Epi (D.δ (qcohRes_shortExact U hcover K) k))
    (n : ℕ) (M : X.Modules) [M.IsQuasicoherent] :
    have _ := qcohRes_X₃_isQuasicoherent U hU M
    (shortExact_cechMod (S := S) U hU (qcohRes_shortExact U hcover M)).δ n (n + 1) (rel_succ n) ≫
        (qcohCechIso U D hD hU hcover hEpiδ (n + 1) M).hom =
      (qcohCechIso U D hD hU hcover hEpiδ n (qcohRes U M).X₃).hom ≫
        D.δ (qcohRes_shortExact U hcover M) n := by
  unfold qcohCechIso
  exact qcohCechStep_δ U D hD hU hcover hEpiδ n
    (qcohCechIsoAndNat U D hD hU hcover hEpiδ n).1
    (qcohCechIsoAndNat U D hD hU hcover hEpiδ n).2 M

end QcohCechIso

section BaseChangeCompat

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
  {g : Y ⟶ X}
  (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
  {ι : Type u} [Finite ι] (U : ι → X.Opens)

private lemma sectionsPullbackExtend_naturality {M N : X.Modules} (f : M ⟶ N) (W : X.Opens) :
    (ModuleCat.extendScalars (algebraMap R R')).map
          (((sectionsBasePresheafFunctor R).map f).app (op W)) ≫
        (sectionsPullbackExtend H.toCommSq N).app (op W) =
      (sectionsPullbackExtend H.toCommSq M).app (op W) ≫
        (((sectionsBasePresheafFunctor R').map
          ((Scheme.Modules.pullback g).map f)).app (op (g ⁻¹ᵁ W))) := by
  apply ((ModuleCat.extendRestrictScalarsAdj (algebraMap R R')).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  ext (x : Γ(M, W))
  change ((ModuleCat.extendRestrictScalarsAdj (algebraMap R R')).homEquiv _ _
      ((sectionsPullbackExtend H.toCommSq N).app (op W))).hom (f.app W x) =
    ((Scheme.Modules.pullback g).map f).app (g ⁻¹ᵁ W)
      (((ModuleCat.extendRestrictScalarsAdj (algebraMap R R')).homEquiv _ _
        ((sectionsPullbackExtend H.toCommSq M).app (op W))).hom x)
  rw [extendRestrictScalarsAdj_homEquiv_sectionsPullbackExtend_app_hom_apply,
    extendRestrictScalarsAdj_homEquiv_sectionsPullbackExtend_app_hom_apply]
  exact (g.pullbackSections_naturality M W f x).symm

private lemma cechComplexBaseChangeIso_naturality
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) :
    (extendScalarsComplex R').map
          ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor R).map f)) ≫
        (cechComplexBaseChangeIso H U N hU).hom =
      (cechComplexBaseChangeIso H U M hU).hom ≫
        (cechComplexFunctor fun i ↦ g ⁻¹ᵁ U i).map
          ((sectionsBasePresheafFunctor R').map ((Scheme.Modules.pullback g).map f)) := by
  ext n : 1
  exact Pi.hom_ext _ _ fun a ↦
    let F := ModuleCat.extendScalars (algebraMap R R')
    let W := ∏ᶜ fun j ↦ U (a j)
    let r := (homOfLE (g.preimage_finite_product fun j ↦ U (a j)).ge).op
    let αY := (sectionsBasePresheafFunctor R').map ((Scheme.Modules.pullback g).map f)
    (Category.assoc _ _ _).trans <|
      (_ ≫= cechComplexBaseChangeIso_hom_f_π H U N hU n a).trans <|
      (Category.assoc _ _ _).symm.trans <|
      ((F.map_comp _ _).symm =≫ _).trans <|
      ((congrArg F.map (cechComplexFunctor_map_f_π U _ _ n a)) =≫ _).trans <|
      ((F.map_comp _ _) =≫ _).trans <|
      (Category.assoc _ _ _).trans <|
      (_ ≫= ((Category.assoc _ _ _).symm.trans <|
        (sectionsPullbackExtend_naturality H f W =≫ _).trans <|
        (Category.assoc _ _ _).trans <|
        (_ ≫= (αY.naturality r).symm))).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (Category.assoc _ _ _).symm.trans <|
      (((Category.assoc _ _ _).trans
        (cechComplexBaseChangeIso_hom_f_π H U M hU n a).symm) =≫ _).trans <|
      (Category.assoc _ _ _).trans <|
      (_ ≫= (cechComplexFunctor_map_f_π (fun i ↦ g ⁻¹ᵁ U i) _ αY n a).symm).trans <|
      (Category.assoc _ _ _).symm

private def singleExtendToSingle (M : X.Modules) :
    (extendScalarsComplex R').obj ((CochainComplex.single₀ (ModuleCat.{u} R)).obj
        (((sectionsBasePresheafFunctor R).obj M).obj (op ⊤))) ⟶
      (CochainComplex.single₀ (ModuleCat.{u} R')).obj
        (((sectionsBasePresheafFunctor R').obj
          ((Scheme.Modules.pullback g).obj M)).obj (op ⊤)) where
  f
    | 0 => (sectionsPullbackExtend H.toCommSq M).app (op ⊤)
    | _ + 1 => 0
  comm' i j hij := by
    cases j with
    | zero => exact False.elim (Nat.succ_ne_zero i hij)
    | succ j =>
      exact (HomologicalComplex.isZero_single_obj_X _ 0 _ (j + 1)
        (Nat.succ_ne_zero j)).eq_of_tgt _ _

private lemma cechAugmentation_baseChange_sq
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (M : X.Modules) [M.IsQuasicoherent] :
    (extendScalarsComplex R').map
          (cechAugmentation U isTerminalTop ((sectionsBasePresheafFunctor R).obj M)) ≫
        (cechComplexBaseChangeIso H U M hU).hom =
      singleExtendToSingle H M ≫
        cechAugmentation (fun i ↦ g ⁻¹ᵁ U i) isTerminalTop
          ((sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M)) := by
  ext n : 1
  cases n with
  | succ n =>
    exact (Functor.map_isZero (ModuleCat.extendScalars (algebraMap R R'))
      (HomologicalComplex.isZero_single_obj_X _ 0 _ (n + 1) (Nat.succ_ne_zero n))).eq_of_src _ _
  | zero =>
    exact Pi.hom_ext _ _ fun a ↦
      let F := ModuleCat.extendScalars (algebraMap R R')
      let P_Y := (sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M)
      let W := ∏ᶜ fun j ↦ U (a j)
      let r := (homOfLE (g.preimage_finite_product fun j ↦ U (a j)).ge).op
      (Category.assoc _ _ _).trans <|
        (_ ≫= cechComplexBaseChangeIso_hom_f_π H U M hU 0 a).trans <|
        (Category.assoc _ _ _).symm.trans <|
        ((F.map_comp _ _).symm =≫ _).trans <|
        ((congrArg F.map (cechAugmentation_f_zero_comp_π U isTerminalTop _ a)) =≫ _).trans <|
        (Category.assoc _ _ _).symm.trans <|
        (((sectionsPullbackExtend H.toCommSq M).naturality (isTerminalTop.from W).op) =≫ _).trans <|
        (Category.assoc _ _ _).trans <|
        (_ ≫= ((P_Y.map_comp _ r).symm.trans <|
          congrArg P_Y.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))).trans <|
        (_ ≫= (cechAugmentation_f_zero_comp_π (fun i ↦ g ⁻¹ᵁ U i)
          isTerminalTop P_Y a).symm).trans <|
        (Category.assoc _ _ _).symm

private lemma qcohCechIso_baseChange_zero
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    [IsAffineHom (pullback.diagonal (terminal.from Y))]
    {DX : CohData R X} (hDX : DX.Valid) {DY : CohData R' Y} (hDY : DY.Valid)
    {bc : ∀ (M : X.Modules) (n : ℕ),
      R' ⊗[R] (DX.obj M n : Type u) →ₗ[R']
        (DY.obj ((Scheme.Modules.pullback g).obj M) n : Type u)}
    (hBC : CohBCValid H DX DY bc)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (hEpiX : ∀ (K : X.Modules) [K.IsQuasicoherent] (k : ℕ),
      Epi (DX.δ (qcohRes_shortExact U hcover K) k))
    (hV : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf fun i ↦ g ⁻¹ᵁ U i))
    (hcoverV : ⨆ i, g ⁻¹ᵁ U i = ⊤)
    (hEpiY : ∀ (K : Y.Modules) [K.IsQuasicoherent] (k : ℕ),
      Epi (DY.δ (qcohRes_shortExact (fun i ↦ g ⁻¹ᵁ U i) hcoverV K) k))
    (M : X.Modules) [M.IsQuasicoherent] :
    ((qcohCechIso (fun i ↦ g ⁻¹ᵁ U i) DY hDY hV hcoverV hEpiY 0
        ((Scheme.Modules.pullback g).obj M)).hom.hom ∘ₗ
      (HomologicalComplex.homologyMap (cechComplexBaseChangeIso H U M hU).hom 0).hom) ∘ₗ
        homologyExtendScalars R' (cechMod (S := R) U M) 0 =
      bc M 0 ∘ₗ
        ((qcohCechIso U DX hDX hU hcover hEpiX 0 M).hom.hom).baseChange R' := by
  let V : ι → Y.Opens := fun i ↦ g ⁻¹ᵁ U i
  have _ := quasiIsoAt_cechAugmentation_sections (S := R) U hcover M
  have _ := quasiIsoAt_cechAugmentation_sections (S := R') V hcoverV
    ((Scheme.Modules.pullback g).obj M)
  let P_X := (sectionsBasePresheafFunctor R).obj M
  let P_Y := (sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M)
  let S₀ := (CochainComplex.single₀ (ModuleCat.{u} R)).obj (P_X.obj (op ⊤))
  let augX := cechAugmentation U isTerminalTop P_X
  let augY := cechAugmentation V isTerminalTop P_Y
  let h0X := HomologicalComplex.homologyMap augX 0
  have hsurj := LinearMap.baseChange_surjective R'
    ((ModuleCat.epi_iff_surjective h0X).mp inferInstance)
  refine LinearMap.ext fun t ↦ ?_
  obtain ⟨t₀, rfl⟩ := hsurj t
  induction t₀ using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul s a =>
    let e0 := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (P_X.obj (op ⊤))
    obtain ⟨m, rfl⟩ := e0.toLinearEquiv.symm.surjective a
    have hm : e0.toLinearEquiv.symm m = e0.inv m := rfl
    have hsq : HomologicalComplex.homologyMap ((extendScalarsComplex R').map augX) 0 ≫
          HomologicalComplex.homologyMap (cechComplexBaseChangeIso H U M hU).hom 0 =
        HomologicalComplex.homologyMap (singleExtendToSingle H M) 0 ≫
          HomologicalComplex.homologyMap augY 0 := by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
        cechAugmentation_baseChange_sq H U hU M]
    have hnat := LinearMap.congr_fun (homologyExtendScalars_naturality R' augX 0) (s ⊗ₜ[R] e0.inv m)
    have hY0 : HomologicalComplex.homologyMap augY 0 ≫
          (qcohCechIso V DY hDY hV hcoverV hEpiY 0 ((Scheme.Modules.pullback g).obj M)).hom =
        (HomologicalComplex.singleObjHomologySelfIso _ 0 _).hom ≫
          (DY.topIso ((Scheme.Modules.pullback g).obj M)).hom := by
      rw [qcohCechIso_zero]
      dsimp only [qcohCechZeroIso, augY, P_Y, Iso.trans_hom, Iso.symm_hom, asIso_inv]
      exact IsIso.hom_inv_id_assoc _ _
    have hX0 : e0.inv ≫ h0X ≫ (qcohCechIso U DX hDX hU hcover hEpiX 0 M).hom =
        (DX.topIso M).hom := by
      rw [qcohCechIso_zero]
      dsimp only [qcohCechZeroIso, e0, h0X, augX, P_X, Iso.trans_hom, Iso.symm_hom, asIso_inv]
      rw [IsIso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, hm] at hnat ⊢
    change (qcohCechIso V DY hDY hV hcoverV hEpiY 0 ((Scheme.Modules.pullback g).obj M)).hom
          ((HomologicalComplex.homologyMap (cechComplexBaseChangeIso H U M hU).hom 0)
            (homologyExtendScalars R' (cechMod (S := R) U M) 0 (s ⊗ₜ[R] h0X (e0.inv m)))) =
        bc M 0
          (s ⊗ₜ[R] (qcohCechIso U DX hDX hU hcover hEpiX 0 M).hom (h0X (e0.inv m)))
    have h1 := congrArg (fun ψ ↦ ψ (homologyExtendScalars R' S₀ 0 (s ⊗ₜ[R] e0.inv m))) hsq
    have h2 := congrArg (fun ψ ↦ ψ ((HomologicalComplex.homologyMap (singleExtendToSingle H M) 0)
      (homologyExtendScalars R' S₀ 0 (s ⊗ₜ[R] e0.inv m)))) hY0
    have h3 := congrArg (fun ψ ↦ ψ m) hX0
    simp only [ConcreteCategory.comp_apply] at h1 h2 h3
    rw [← hnat, h1, h2, h3]
    let z := (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0
      (P_X.obj (op ⊤))).inv m
    have hz_π : (S₀.sc 0).homologyπ z = e0.inv m :=
      congrArg (fun ψ ↦ ψ m) (HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ
        (ComplexShape.up ℕ) 0 (P_X.obj (op ⊤)))
    have hz_i : (S₀.sc 0).iCycles z = m :=
      congrArg (fun ψ ↦ ψ m) (HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles
        (ComplexShape.up ℕ) 0 (P_X.obj (op ⊤)))
    let S₀' := (extendScalarsComplex R').obj S₀
    let pt : ModuleCat.of R' R' ⟶ S₀'.X 0 :=
      mkPt ((1 : R') ⊗ₜ[R,algebraMap R R'] ((S₀.sc 0).iCycles z))
    have h0' : pt ≫ S₀'.d 0 1 = 0 :=
      (Functor.map_isZero (ModuleCat.extendScalars (algebraMap R R'))
        (HomologicalComplex.isZero_single_obj_X _ 0 _ 1 (Nat.succ_ne_zero 0))).eq_of_tgt _ _
    let z' : S₀'.cycles 0 :=
      (S₀'.liftCycles pt 1 ((ComplexShape.up ℕ).next_eq' (rel_succ 0)) h0') (1 : R')
    have hz' : (S₀'.sc 0).iCycles z' = (1 : R') ⊗ₜ[R,algebraMap R R'] ((S₀.sc 0).iCycles z) :=
      (congrArg (fun ψ ↦ ψ (1 : R'))
        (S₀'.liftCycles_i pt 1 ((ComplexShape.up ℕ).next_eq' (rel_succ 0)) h0')).trans
          (mkPt_one _)
    have hExt0 := homologyExtendScalars_tmul_homologyπ R' S₀ 0 z z' hz' s
    rw [← hz_π, hExt0]
    let f0 : S₀'.homology 0 ⟶ DY.obj ((Scheme.Modules.pullback g).obj M) 0 :=
      HomologicalComplex.homologyMap (singleExtendToSingle H M) 0 ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 _).hom ≫
        (DY.topIso ((Scheme.Modules.pullback g).obj M)).hom
    refine (f0.hom.map_smul s (S₀'.homologyπ 0 z')).trans ?_
    have hπ : S₀'.homologyπ 0 ≫
          HomologicalComplex.homologyMap (singleExtendToSingle H M) 0 ≫
          (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0
            (P_Y.obj (op ⊤))).hom =
        S₀'.iCycles 0 ≫ (singleExtendToSingle H M).f 0 := by
      rw [HomologicalComplex.homologyπ_naturality_assoc,
        HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
        HomologicalComplex.singleObjCyclesSelfIso_hom, HomologicalComplex.cyclesMap_i_assoc]
      dsimp only [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
      exact congrArg (S₀'.iCycles 0 ≫ ·) (Category.comp_id _)
    have hπz := congrArg (fun ψ ↦ ψ z') hπ
    simp only [ConcreteCategory.comp_apply] at hπz
    have hval : ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0
          (P_Y.obj (op ⊤))).hom)
          ((HomologicalComplex.homologyMap (singleExtendToSingle H M) 0)
            (S₀'.homologyπ 0 z')) =
        ((sectionsPullbackExtend H.toCommSq M).app (op ⊤)) ((1 : R') ⊗ₜ[R,algebraMap R R'] m) :=
      hπz.trans (congrArg ((singleExtendToSingle H M).f 0)
        (hz'.trans (congrArg ((1 : R') ⊗ₜ[R,algebraMap R R'] ·) hz_i)))
    exact (congrArg (fun x ↦ s • (DY.topIso
      ((Scheme.Modules.pullback g).obj M)).hom x) hval).trans
      (hBC.1 M s m)

private lemma qcohCechIso_baseChange_succ
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    [IsAffineHom (pullback.diagonal (terminal.from Y))]
    {DX : CohData R X} (hDX : DX.Valid) {DY : CohData R' Y} (hDY : DY.Valid)
    {bc : ∀ (M : X.Modules) (n : ℕ),
      R' ⊗[R] (DX.obj M n : Type u) →ₗ[R']
        (DY.obj ((Scheme.Modules.pullback g).obj M) n : Type u)}
    (hBC : CohBCValid H DX DY bc)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (hEpiX : ∀ (K : X.Modules) [K.IsQuasicoherent] (k : ℕ),
      Epi (DX.δ (qcohRes_shortExact U hcover K) k))
    (q : ℕ)
    (hV : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf fun i ↦ g ⁻¹ᵁ U i))
    (hcoverV : ⨆ i, g ⁻¹ᵁ U i = ⊤)
    (hEpiY : ∀ (K : Y.Modules) [K.IsQuasicoherent] (k : ℕ),
      Epi (DY.δ (qcohRes_shortExact (fun i ↦ g ⁻¹ᵁ U i) hcoverV K) k))
    (ih : ∀ (M : X.Modules) [M.IsQuasicoherent],
      ((qcohCechIso (fun i ↦ g ⁻¹ᵁ U i) DY hDY hV hcoverV hEpiY q
          ((Scheme.Modules.pullback g).obj M)).hom.hom ∘ₗ
        (HomologicalComplex.homologyMap (cechComplexBaseChangeIso H U M hU).hom q).hom) ∘ₗ
          homologyExtendScalars R' (cechMod (S := R) U M) q =
        bc M q ∘ₗ
          ((qcohCechIso U DX hDX hU hcover hEpiX q M).hom.hom).baseChange R')
    (M : X.Modules) [M.IsQuasicoherent] :
    ((qcohCechIso (fun i ↦ g ⁻¹ᵁ U i) DY hDY hV hcoverV hEpiY (q + 1)
        ((Scheme.Modules.pullback g).obj M)).hom.hom ∘ₗ
      (HomologicalComplex.homologyMap (cechComplexBaseChangeIso H U M hU).hom (q + 1)).hom) ∘ₗ
        homologyExtendScalars R' (cechMod (S := R) U M) (q + 1) =
      bc M (q + 1) ∘ₗ
        ((qcohCechIso U DX hDX hU hcover hEpiX (q + 1) M).hom.hom).baseChange R' := by
  let V : ι → Y.Opens := fun i ↦ g ⁻¹ᵁ U i
  have _ := qcohRes_X₂_isQuasicoherent U hU M
  have _ := qcohRes_X₃_isQuasicoherent U hU M
  let gM := (Scheme.Modules.pullback g).obj M
  let S := qcohRes U M
  have hS : S.ShortExact := qcohRes_shortExact U hcover M
  have hSg : (S.map (Scheme.Modules.pullback g)).ShortExact :=
    qcohRes_pullback_shortExact U hcover g M
  have hSV : (qcohRes V gM).ShortExact := qcohRes_shortExact V hcoverV gM
  have _ : (S.map (Scheme.Modules.pullback g)).X₁.IsQuasicoherent :=
    inferInstanceAs (gM.IsQuasicoherent)
  have _ : (S.map (Scheme.Modules.pullback g)).X₃.IsQuasicoherent :=
    inferInstanceAs (((Scheme.Modules.pullback g).obj S.X₃).IsQuasicoherent)
  have _ := qcohRes_X₃_isQuasicoherent V hV gM
  let hČS := shortExact_cechMod (S := R) U hU hS
  let hČSg := shortExact_cechMod (S := R') V hV hSg
  let hČSV := shortExact_cechMod (S := R') V hV hSV
  let eCS : ((S.map (sectionsBasePresheafFunctor R)).map (cechComplexFunctor U)).map
        (extendScalarsComplex R') ≅
      ((S.map (Scheme.Modules.pullback g)).map (sectionsBasePresheafFunctor R')).map
        (cechComplexFunctor V) :=
    ShortComplex.isoMk (cechComplexBaseChangeIso H U S.X₁ hU)
      (cechComplexBaseChangeIso H U S.X₂ hU) (cechComplexBaseChangeIso H U S.X₃ hU)
      (cechComplexBaseChangeIso_naturality H U hU S.f).symm
      (cechComplexBaseChangeIso_naturality H U hU S.g).symm
  have hČS' := ShortComplex.shortExact_of_iso eCS.symm hČSg
  let τ : S.map (Scheme.Modules.pullback g) ⟶ qcohRes V gM := qcohResPullbackHom U g M
  let f₃ : (Scheme.Modules.pullback g).obj S.X₃ ⟶ (qcohRes V gM).X₃ := τ.τ₃
  let φC := eCS.hom ≫
    (cechComplexFunctor V).mapShortComplex.map
      ((sectionsBasePresheafFunctor R').mapShortComplex.map τ)
  have hδφ := HomologicalComplex.HomologySequence.δ_naturality φC hČS' hČSV q (q + 1) (rel_succ q)
  have hτ₁ : φC.τ₁ = (cechComplexBaseChangeIso H U M hU).hom := by
    change (cechComplexBaseChangeIso H U M hU).hom ≫
      (cechComplexFunctor V).map ((sectionsBasePresheafFunctor R').map (𝟙 gM)) = _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [hτ₁, show φC.τ₃ = (cechComplexBaseChangeIso H U S.X₃ hU).hom ≫
    (cechComplexFunctor V).map ((sectionsBasePresheafFunctor R').map f₃) from rfl,
    HomologicalComplex.homologyMap_comp] at hδφ
  have _ := epi_δ_qcohRes (S := R) U hU hcover M q
  refine LinearMap.ext fun t ↦ ?_
  obtain ⟨u, rfl⟩ := LinearMap.baseChange_surjective R'
    ((ModuleCat.epi_iff_surjective (hČS.δ q (q + 1) (rel_succ q))).mp inferInstance) t
  have hδExt := LinearMap.congr_fun (homologyExtendScalars_δ R' hČS hČS' q) u
  have hδBC := LinearMap.congr_fun (hBC.2 hS hSg q)
    (((qcohCechIso U DX hDX hU hcover hEpiX q S.X₃).hom.hom).baseChange R' u)
  have hδX : ((qcohCechIso U DX hDX hU hcover hEpiX (q + 1) M).hom.hom).baseChange R'
        (((hČS.δ q (q + 1) (rel_succ q)).hom.baseChange R') u) =
      ((DX.δ hS q).hom.baseChange R')
        (((qcohCechIso U DX hDX hU hcover hEpiX q S.X₃).hom.hom).baseChange R' u) := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp]
    exact congrArg (fun φ ↦ φ.baseChange R' u)
      (congrArg ModuleCat.Hom.hom (δ_comp_qcohCechIso_hom U DX hDX hU hcover hEpiX q M))
  have hIH := LinearMap.congr_fun (ih S.X₃) u
  simp only [LinearMap.comp_apply] at hδExt hδBC hIH ⊢
  let w : (cechMod (S := R') V ((Scheme.Modules.pullback g).obj S.X₃)).homology q :=
    (HomologicalComplex.homologyMap (cechComplexBaseChangeIso H U S.X₃ hU).hom q)
      (homologyExtendScalars R' (cechMod (S := R) U S.X₃) q u)
  let w' : (cechMod (S := R') V (qcohRes V gM).X₃).homology q :=
    (HomologicalComplex.homologyMap
      ((cechComplexFunctor V).map ((sectionsBasePresheafFunctor R').map f₃)) q) w
  let y : DY.obj ((Scheme.Modules.pullback g).obj S.X₃) q :=
    (qcohCechIso V DY hDY hV hcoverV hEpiY q ((Scheme.Modules.pullback g).obj S.X₃)).hom w
  have hδY : (qcohCechIso V DY hDY hV hcoverV hEpiY (q + 1) gM).hom
        (hČSV.δ q (q + 1) (rel_succ q) w') =
      DY.δ hSV q
        ((qcohCechIso V DY hDY hV hcoverV hEpiY q (qcohRes V gM).X₃).hom w') :=
    congrArg (fun ψ ↦ ψ w') (δ_comp_qcohCechIso_hom V DY hDY hV hcoverV hEpiY q gM)
  have hnatY : (qcohCechIso V DY hDY hV hcoverV hEpiY q (qcohRes V gM).X₃).hom w' =
      DY.map f₃ q y :=
    congrArg (fun ψ ↦ ψ w) (qcohCechIso_naturality V DY hDY hV hcoverV hEpiY q f₃)
  have hδτEq : DY.map f₃ q ≫ DY.δ hSV q = DY.δ hSg q :=
    (hDY.2.2.2 hSg hSV τ q).trans ((_ ≫= hDY.1 gM (q + 1)).trans (Category.comp_id _))
  have h5 : DY.δ hSV q (DY.map f₃ q y) = DY.δ hSg q y :=
    congrArg (fun ψ ↦ ψ y) hδτEq
  have h1 := congrArg (fun x ↦ (qcohCechIso V DY hDY hV hcoverV hEpiY (q + 1) gM).hom
    ((HomologicalComplex.homologyMap (cechComplexBaseChangeIso H U M hU).hom (q + 1)) x))
    hδExt.symm
  have hδφ' : (HomologicalComplex.homologyMap (cechComplexBaseChangeIso H U M hU).hom (q + 1))
        (hČS'.δ q (q + 1) (rel_succ q)
          (homologyExtendScalars R' (cechMod (S := R) U S.X₃) q u)) =
      hČSV.δ q (q + 1) (rel_succ q) w' :=
    congrArg (fun ψ ↦ ψ (homologyExtendScalars R' (cechMod (S := R) U S.X₃) q u)) hδφ
  have h2 := congrArg (qcohCechIso V DY hDY hV hcoverV hEpiY (q + 1) gM).hom hδφ'
  have h4 := congrArg (DY.δ hSV q) hnatY
  have h6 := congrArg (DY.δ hSg q) hIH
  have h8 := congrArg (bc M (q + 1)) hδX.symm
  exact h1.trans (h2.trans (hδY.trans (h4.trans (h5.trans (h6.trans (hδBC.trans h8))))))

private lemma qcohCechIso_baseChange
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    [IsAffineHom (pullback.diagonal (terminal.from Y))]
    {DX : CohData R X} (hDX : DX.Valid) {DY : CohData R' Y} (hDY : DY.Valid)
    {bc : ∀ (M : X.Modules) (n : ℕ),
      R' ⊗[R] (DX.obj M n : Type u) →ₗ[R']
        (DY.obj ((Scheme.Modules.pullback g).obj M) n : Type u)}
    (hBC : CohBCValid H DX DY bc)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (hEpiX : ∀ (K : X.Modules) [K.IsQuasicoherent] (k : ℕ),
      Epi (DX.δ (qcohRes_shortExact U hcover K) k))
    (q : ℕ)
    (hV : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf fun i ↦ g ⁻¹ᵁ U i))
    (hcoverV : ⨆ i, g ⁻¹ᵁ U i = ⊤)
    (hEpiY : ∀ (K : Y.Modules) [K.IsQuasicoherent] (k : ℕ),
      Epi (DY.δ (qcohRes_shortExact (fun i ↦ g ⁻¹ᵁ U i) hcoverV K) k)) :
    ∀ (M : X.Modules) [M.IsQuasicoherent],
      ((qcohCechIso (fun i ↦ g ⁻¹ᵁ U i) DY hDY hV hcoverV hEpiY q
          ((Scheme.Modules.pullback g).obj M)).hom.hom ∘ₗ
        (HomologicalComplex.homologyMap (cechComplexBaseChangeIso H U M hU).hom q).hom) ∘ₗ
          homologyExtendScalars R' (cechMod (S := R) U M) q =
        bc M q ∘ₗ
          ((qcohCechIso U DX hDX hU hcover hEpiX q M).hom.hom).baseChange R' := by
  induction q with
  | zero =>
    exact fun M _ ↦ qcohCechIso_baseChange_zero H U hDX hDY hBC hU hcover hEpiX hV hcoverV hEpiY M
  | succ q ih =>
    exact fun M _ ↦
      qcohCechIso_baseChange_succ H U hDX hDY hBC hU hcover hEpiX q hV hcoverV hEpiY ih M

end BaseChangeCompat

section SchemeCohInstantiation

private def sectionsPresheafTopIso {S : Type u} [CommRing S] {X : Scheme.{u}}
    [X.Over (Spec (.of S))] (M : X.Modules) :
    ((sectionsBasePresheafFunctor S).obj M).obj (op ⊤) ≅ ModuleCat.of S Γ(M, ⊤) :=
  let P0 : ModuleCat.{u} S := ((sectionsBasePresheafFunctor S).obj M).obj (op ⊤)
  let G0 : ModuleCat.{u} S := ModuleCat.of S Γ(M, ⊤)
  { hom := ConcreteCategory.ofHom (C := ModuleCat.{u} S) (X := P0) (Y := G0)
      { toFun (x : P0) := (x : Γ(M, ⊤))
        map_add' _ _ := rfl
        map_smul' s x :=
          (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul S X M s x).symm }
    inv := ConcreteCategory.ofHom (C := ModuleCat.{u} S) (X := G0) (Y := P0)
      { toFun (x : G0) := (x : Γ(M, ⊤))
        map_add' _ _ := rfl
        map_smul' s x :=
          base_smul_globalSections_eq_baseRingToStructurePresheaf_smul S X M s x }
    hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
    inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) }

private def schemeCohData (S : Type u) [CommRing S] (X : Scheme.{u})
    [X.Over (Spec (.of S))] : CohData S X where
  obj M n := ModuleCat.of S (Cohomology M n)
  topIso M := sectionsPresheafTopIso (S := S) M ≪≫
    (cohomologyZeroBaseLinearEquiv S X M).symm.toModuleIso
  map f n := ModuleCat.ofHom (cohomologyMapBaseLinear S X f n)
  δ hT n := ModuleCat.ofHom (cohomologyδBaseLinear S X hT n (n + 1) rfl)

private lemma schemeCohData_valid (S : Type u) [CommRing S] (X : Scheme.{u})
    [X.Over (Spec (.of S))] : (schemeCohData S X).Valid := by
  refine ⟨fun M n ↦ ?_, fun {M N} f ↦ ?_, fun hT n ↦ ⟨?_, ?_⟩, fun hT₁ hT₂ φ n ↦ ?_⟩
  · dsimp only [schemeCohData]
    rw [cohomologyMapBaseLinear_id]
    rfl
  · dsimp only [schemeCohData]
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : Γ(M, ⊤)) ↦ ?_)
    have hApp : ∀ (K : X.Modules) (y : Γ(K, ⊤)),
        (sectionsPresheafTopIso (S := S) K ≪≫
          (cohomologyZeroBaseLinearEquiv S X K).symm.toModuleIso).hom y =
          (cohomologyZeroEquiv K).symm y := fun K y ↦ by
      apply (cohomologyZeroEquiv K).injective
      rw [AddEquiv.apply_symm_apply, ← cohomologyZeroBaseLinearEquiv_apply S X]
      exact LinearEquiv.apply_symm_apply (cohomologyZeroBaseLinearEquiv S X K) y
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    change (sectionsPresheafTopIso (S := S) N ≪≫
        (cohomologyZeroBaseLinearEquiv S X N).symm.toModuleIso).hom (f.app ⊤ x) =
      cohomologyMapBaseLinear S X f 0 ((sectionsPresheafTopIso (S := S) M ≪≫
        (cohomologyZeroBaseLinearEquiv S X M).symm.toModuleIso).hom x)
    rw [hApp N, hApp M]
    apply (cohomologyZeroEquiv N).injective
    rw [AddEquiv.apply_symm_apply, cohomologyMapBaseLinear_apply, cohomologyZeroEquiv_naturality,
      AddEquiv.apply_symm_apply]
  · exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear S X hT n).apply_apply_eq_zero x
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear S X hT n)
  · dsimp only [schemeCohData]
    exact ModuleCat.hom_ext <| LinearMap.ext fun (x : Cohomology _ n) ↦
      (cohomologyδBaseLinear_apply S X hT₂ n (n + 1) rfl _).trans <|
      (congrArg (cohomologyδ hT₂ n (n + 1) rfl)
        (congrFun (coe_cohomologyMapBaseLinear S X φ.τ₃ n) x)).trans <|
      (cohomologyδ_naturality hT₁ hT₂ φ n (n + 1) rfl x).symm.trans <|
      (congrArg (cohomologyMap φ.τ₁ (n + 1))
        (cohomologyδBaseLinear_apply S X hT₁ n (n + 1) rfl x).symm).trans <|
      (congrFun (coe_cohomologyMapBaseLinear S X φ.τ₁ (n + 1)) _).symm

private lemma schemeCohData_epi_δ {S : Type u} [CommRing S] {X : Scheme.{u}}
    [X.Over (Spec (.of S))] [IsAffineHom (pullback.diagonal (terminal.from X))]
    {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    Epi ((schemeCohData S X).δ (qcohRes_shortExact U hcover M) n) :=
  (ModuleCat.epi_iff_surjective _).2 <| by
    change Function.Surjective (cohomologyδBaseLinear S X _ n (n + 1) rfl)
    rw [coe_cohomologyδBaseLinear]
    exact cohomologyδ_surjective _ n (n + 1) rfl (qcohRes_subsingleton_cohomology U hU hcover M n)

private lemma schemeCohBCValid
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    CohBCValid H (schemeCohData R X) (schemeCohData R' Y) (cohomologyBaseChange H) := by
  refine ⟨fun M s m ↦ ?_, fun hT hT' q ↦ cohomologyδBaseLinear_comp_cohomologyBaseChange H hT hT' q⟩
  refine Eq.trans ?_ (cohomologyBaseChange_tmul H M 0 s (((schemeCohData R X).topIso M).hom m)).symm
  refine congrArg (s • ·) ?_
  have happ : ((sectionsPullbackExtend H.toCommSq M).app (op ⊤))
        ((1 : R') ⊗ₜ[R,algebraMap R R'] m) = g.pullbackSections M ⊤ m :=
    (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply _ m).symm.trans
      (extendRestrictScalarsAdj_homEquiv_sectionsPullbackExtend_app_hom_apply H.toCommSq M _ m)
  have hIso : ∀ (S₀ : Type u) [CommRing S₀] (Z : Scheme.{u}) [Z.Over (Spec (.of S₀))]
      (K : Z.Modules) (y : Γ(K, ⊤)),
      (sectionsPresheafTopIso (S := S₀) K ≪≫
        (cohomologyZeroBaseLinearEquiv S₀ Z K).symm.toModuleIso).hom y =
        (cohomologyZeroEquiv K).symm y := fun S₀ _ Z _ K y ↦ by
    apply (cohomologyZeroEquiv K).injective
    rw [AddEquiv.apply_symm_apply, ← cohomologyZeroBaseLinearEquiv_apply S₀ Z]
    exact LinearEquiv.apply_symm_apply (cohomologyZeroBaseLinearEquiv S₀ Z K) y
  dsimp only [schemeCohData]
  refine (congrArg _ happ).trans ((hIso R' Y ((Scheme.Modules.pullback g).obj M) _).trans ?_)
  refine Eq.trans ?_ (congrArg (g.cohomologyPullback M 0) (hIso R X M m).symm)
  apply (cohomologyZeroEquiv _).injective
  exact (AddEquiv.apply_symm_apply _ _).trans <|
    (congrArg (g.pullbackSections M ⊤)
      (AddEquiv.apply_symm_apply (cohomologyZeroEquiv M) m).symm).trans
      (g.cohomologyZeroEquiv_cohomologyPullback M ((cohomologyZeroEquiv M).symm m)).symm

end SchemeCohInstantiation

section BoundedFlatOrderedCech

private lemma flat_strictMonoCechComplexFunctor_obj_X_of_flat_stalk
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → X.Opens) (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x)) (n : ℕ) :
    Module.Flat R (((strictMonoCechComplexFunctor U).obj
      ((sectionsBasePresheafFunctor R).obj M)).X n) := by
  let P := (sectionsBasePresheafFunctor R).obj M
  have hFactor (a : {a : Fin (n + 1) → ι // StrictMono a}) :
      Module.Flat R (P.obj (op (∏ᶜ fun j ↦ U (a.1 j)))) :=
    CompleteLattice.finite_product_of_forall_finset_inf (p := fun W ↦ Module.Flat R (P.obj (op W)))
      U (fun s hs ↦ flat_sections_of_flat_stalk R M (hU s hs) fun x ↦ hM x.1) a.1
  let e : ((strictMonoCechComplexFunctor U).obj P).X n ≅
      ∏ᶜ fun a : {a : Fin (n + 1) → ι // StrictMono a} ↦ P.obj (op (∏ᶜ fun j ↦ U (a.1 j))) :=
    IsLimit.conePointUniqueUpToIso (isLimitStrictMonoCechComplexFan U P n) (limit.isLimit _)
  exact Module.Flat.of_linearEquiv
    (e ≪≫ ModuleCat.piIsoPi fun a : {a : Fin (n + 1) → ι // StrictMono a} ↦
      P.obj (op (∏ᶜ fun j ↦ U (a.1 j)))).toLinearEquiv

/-- **Bounded flat ordered Čech complex with canonical base-change compatibility**: for a
quasi-compact separated scheme `X` over a commutative ring `R` and a quasi-coherent `𝒪_X`-module
`M` with `R`-flat stalks, there exist a strictly bounded cochain complex `C` of flat `R`-modules
and a bound `r` computing `H^q(X, M)` and `H^q(Y, g^* M)` for every base change `Y = X ×_R R'`,
such that `cohomologyBaseChange H M q` is bijective iff `homologyExtendScalars R' C q` is. -/
theorem exists_bounded_flat_cechComplex_baseChange
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [CompactSpace X] [IsSeparated (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsQuasicoherent]
    (hFlat : ∀ x : X, Module.Flat R (M.presheaf.stalk x)) :
    ∃ (C : CochainComplex (ModuleCat.{u} R) ℕ) (r : ℕ),
      (∀ n, r ≤ n → IsZero (C.X n)) ∧
      (∀ n, Module.Flat R (C.X n)) ∧
      (∀ q, Nonempty ((C.homology q : Type u) ≃ₗ[R] Cohomology M q)) ∧
      (∀ (R' : Type u) [CommRing R'] [Algebra R R']
        (Y : Scheme.{u}) [Y.Over (Spec (.of R'))] (g : Y ⟶ X)
        (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (q : ℕ),
        Nonempty ((((extendScalarsComplex R').obj C).homology q : Type u) ≃ₗ[R']
          Cohomology ((Scheme.Modules.pullback g).obj M) q) ∧
        (Function.Bijective (cohomologyBaseChange H M q) ↔
          Function.Bijective (homologyExtendScalars R' C q))) := by
  have _ : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R))]
    infer_instance
  let 𝒰 := X.affineCover.finiteSubcover
  let eIdx := (Fintype.equivFin 𝒰.I₀).symm
  let ι := ULift.{u} (Fin (Fintype.card 𝒰.I₀))
  let _ : LinearOrder ι := LinearOrder.lift' ULift.down ULift.down_injective
  let U : ι → X.Opens := fun i ↦ (𝒰.f (eIdx i.down)).opensRange
  have hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U) := fun s hs ↦
    IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f (eIdx i.down))
  have hcover : ⨆ i : ι, U i = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨j, y, hy⟩ := 𝒰.exists_eq x
    refine Opens.mem_iSup.2 ⟨ULift.up (eIdx.symm j), ?_⟩
    change x ∈ (𝒰.f (eIdx (eIdx.symm j))).opensRange
    rw [eIdx.apply_symm_apply j]
    exact ⟨y, hy⟩
  let P := (sectionsBasePresheafFunctor R).obj M
  let C_full := cechMod (S := R) U M
  let C := (strictMonoCechComplexFunctor U).obj P
  let π : C_full ⟶ C := (toStrictMonoCechComplex U).app P
  have _ : QuasiIso π := inferInstance
  have hDX := schemeCohData_valid R X
  have hEpiX := fun (K : X.Modules) [K.IsQuasicoherent] (k : ℕ) ↦
    schemeCohData_epi_δ (S := R) U hU hcover K k
  refine ⟨C, Nat.card ι, fun _ hn ↦ isZero_strictMonoCechComplexFunctor_obj_X U hn P,
    fun n ↦ flat_strictMonoCechComplexFunctor_obj_X_of_flat_stalk U M hU hFlat n,
    fun q ↦ ⟨(asIso (HomologicalComplex.homologyMap π q)).symm.toLinearEquiv.trans
      (qcohCechIso U (schemeCohData R X) hDX hU hcover hEpiX q M).toLinearEquiv⟩,
    fun R' _ _ Y _ g H q ↦ ?_⟩
  have _ : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have _ : IsSeparated (Y ↘ Spec (.of R')) := MorphismProperty.of_isPullback H inferInstance
  have _ : IsSeparated (terminal.from Y) := by
    rw [← terminal.comp_from (Y ↘ Spec (.of R'))]
    infer_instance
  let V := fun i ↦ g ⁻¹ᵁ U i
  have hV := g.isAffineOpen_finset_inf_preimage hU
  have hcoverV : ⨆ i, V i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hcover, Scheme.Hom.preimage_top]
  have hQuasiIso' : QuasiIso ((extendScalarsComplex R').map π) := by
    dsimp only [π]
    rw [(strictMonoCechComplexHomotopyEquiv_hom U P).symm]
    exact ((ModuleCat.extendScalars (algebraMap R R')).mapHomotopyEquiv
      (strictMonoCechComplexHomotopyEquiv U P)).quasiIso_hom
  have _ : IsIso (HomologicalComplex.homologyMap π q) :=
    (quasiIsoAt_iff_isIso_homologyMap π q).mp ((quasiIso_iff π).mp inferInstance q)
  have _ : IsIso (HomologicalComplex.homologyMap ((extendScalarsComplex R').map π) q) :=
    (quasiIsoAt_iff_isIso_homologyMap _ q).mp ((quasiIso_iff _).mp hQuasiIso' q)
  have hDY := schemeCohData_valid R' Y
  have hEpiY := fun (K : Y.Modules) [K.IsQuasicoherent] (k : ℕ) ↦
    schemeCohData_epi_δ (S := R') V hV hcoverV K k
  let eX := (qcohCechIso U (schemeCohData R X) hDX hU hcover hEpiX q M).toLinearEquiv
  let eY := (qcohCechIso V (schemeCohData R' Y) hDY hV hcoverV hEpiY q
    ((Scheme.Modules.pullback g).obj M)).toLinearEquiv
  let eBC := (HomologicalComplex.homologyMapIso (cechComplexBaseChangeIso H U M hU) q).toLinearEquiv
  let eπ' :=
    (asIso (HomologicalComplex.homologyMap ((extendScalarsComplex R').map π) q)).toLinearEquiv
  refine ⟨⟨eπ'.symm.trans (eBC.trans eY)⟩, ?_⟩
  rw [bijective_homologyExtendScalars_iff_of_isIso R' π q]
  have hcompEq : (⇑eY ∘ ⇑eBC) ∘ ⇑(homologyExtendScalars R' C_full q) =
      ⇑(cohomologyBaseChange H M q) ∘ ⇑(eX.baseChange R R' _ _) :=
    congrArg DFunLike.coe
      (qcohCechIso_baseChange H U hDX hDY (schemeCohBCValid H) hU hcover hEpiX q hV hcoverV hEpiY M)
  have hiff : Function.Bijective (homologyExtendScalars R' C_full q) ↔
      Function.Bijective (cohomologyBaseChange H M q) :=
    (Function.Bijective.of_comp_iff' (eY.bijective.comp eBC.bijective) _).symm.trans <|
      (iff_of_eq (congrArg Function.Bijective hcompEq)).trans <|
      Function.Bijective.of_comp_iff _ (eX.baseChange R R' _ _).bijective
  exact hiff.symm

end BoundedFlatOrderedCech

end AlgebraicGeometry

end
