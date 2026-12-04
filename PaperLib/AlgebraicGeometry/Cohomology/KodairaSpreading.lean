module

public import PaperLib.AlgebraicGeometry.Cohomology.AffineDifferentials
public import PaperLib.AlgebraicGeometry.Cohomology.SmoothSpreading
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base

import PaperLib.AlgebraicGeometry.Cohomology.DeligneIllusie
import PaperLib.AlgebraicGeometry.Cohomology.DifferentialsBaseChange
import PaperLib.AlgebraicGeometry.Cohomology.OrderedCech
import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveVanishing
import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Permanence
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Modules.Pullback.Affine

/-!
# Characteristic-Zero Kodaira–Akizuki–Nakano Vanishing via Spreading Out

This module completes the spreading-out reduction of the Kodaira–Akizuki–Nakano vanishing theorem
from characteristic zero to the Deligne–Illusie theorem in positive characteristic
(`DeligneIllusie.kodaira_akizuki_nakano_of_w2Lift`).

## Main declarations

* `AlgebraicGeometry.subsingleton_cohomology_of_affineCover_card_le`: cohomology of any
  quasi-coherent sheaf on an `R`-scheme covered by `N + 1` opens whose finite nonempty
  intersections are affine vanishes in degrees `q ≥ N + 1`.
* `AlgebraicGeometry.kodaira_akizuki_nakano_charZero`: for a smooth projective scheme `X` of
  relative dimension `d` over a characteristic-zero field `k` and an ample invertible sheaf `L`,
  `H^q(X, Ω^p_{X/k} ⊗ L) = 0` for `p + q > d` and `H^q(X, Ω^p_{X/k} ⊗ L^∨) = 0` for `p + q < d`.
-/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open scoped TensorProduct MonoidalCategory
open AlgebraicGeometry.Cohomology.AffineDifferentials
open AlgebraicGeometry.Cohomology.DeligneIllusie
open AlgebraicGeometry.Cohomology.DifferentialsBaseChange
open AlgebraicGeometry.Cohomology.OrderedCech
open AlgebraicGeometry.Cohomology.ProjectiveVanishing
open AlgebraicGeometry.Cohomology.WittLift
open PaperLib.AlgebraicGeometry (isVeryAmple_pullback_npow exists_smoothProjectiveSpread
  exists_smoothProjectiveSpread_adjoinInv)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

section Auxiliary

private theorem moduleFlat_of_subsingleton (R M : Type u) [CommRing R] [AddCommGroup M]
    [Module R M] [Subsingleton M] : Module.Flat R M := by
  let e : M ≃ₗ[R] (Fin 0 → R) :=
    { toFun := fun _ ↦ Fin.elim0
      map_add' := fun _ _ ↦ funext fun i ↦ i.elim0
      map_smul' := fun _ _ ↦ funext fun i ↦ i.elim0
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ funext fun i ↦ i.elim0 }
  exact Module.Flat.of_linearEquiv e

private theorem subsingleton_tensorProduct_of_subsingleton {R S M : Type u} [CommRing R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] [Subsingleton M] :
    Subsingleton (S ⊗[R] M) := by
  refine ⟨fun x y ↦ ?_⟩
  have hzero : ∀ z : S ⊗[R] M, z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul s m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact (hzero x).trans (hzero y).symm

private noncomputable def pullbackExtDiffTensorIso {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    [Smooth (X ↘ Spec (.of R))] (g : Y ⟶ X)
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (b : ℕ) (L : InvertibleSheaf X) (L' : InvertibleSheaf Y)
    (hL : LineBundleClass.pullback g (LineBundleClass.mk L) = LineBundleClass.mk L')
    (pos : Bool) :
    (Scheme.Modules.pullback g).obj (extDiff R X b ⊗ (if pos then L.obj else L.dual.obj)) ≅
      extDiff S Y b ⊗ (if pos then L'.obj else L'.dual.obj) := by
  have _ : (extDiff R X b).IsQuasicoherent := isQuasicoherent_extDiff R X b
  let eTensor := asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g)
    (extDiff R X b) (if pos then L.obj else L.dual.obj))
  let eExt := pullbackExtDiffIso R S g H b
  let eLine : (Scheme.Modules.pullback g).obj (if pos then L.obj else L.dual.obj) ≅
      (if pos then L'.obj else L'.dual.obj) := by
    cases pos
    · have hdual : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj L.dual) =
          LineBundleClass.mk L'.dual := by
        rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
          hL, LineBundleClass.inv_mk]
      exact eqToIso (InvertibleSheaf.pullback_obj_obj g L.dual).symm ≪≫
        Classical.choice (LineBundleClass.mk_eq_mk_iff.mp hdual)
    · have hL' : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj L) =
          LineBundleClass.mk L' := by
        rwa [← LineBundleClass.pullback_mk]
      exact eqToIso (InvertibleSheaf.pullback_obj_obj g L).symm ≪≫
        Classical.choice (LineBundleClass.mk_eq_mk_iff.mp hL')
  exact eTensor ≪≫ (eExt ⊗ᵢ eLine)

private theorem isCoherent_extDiff_tensor (R : Type u) [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))]
    [LocallyOfFiniteType (X ↘ Spec (.of R))] (b : ℕ) (L : InvertibleSheaf X) (pos : Bool) :
    (extDiff R X b ⊗ (if pos then L.obj else L.dual.obj)).IsCoherent := by
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  let E : FiniteLocallyFreeSheaf X :=
    (FiniteLocallyFreeSheaf.exteriorPower X b).obj
      (FiniteLocallyFreeSheaf.relativeDifferentials R X)
  have hEobj : E.obj = extDiff R X b := by
    rw [FiniteLocallyFreeSheaf.exteriorPower_obj_obj,
      FiniteLocallyFreeSheaf.relativeDifferentials_obj]
  let L' : InvertibleSheaf X := if pos then L else L.dual
  have hL' : L'.obj = (if pos then L.obj else L.dual.obj) := by cases pos <;> rfl
  have hFLF : Scheme.Modules.isFiniteLocallyFree X (extDiff R X b ⊗ L'.obj) :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_tensor (hEobj ▸ E.property)
      ((InvertibleSheaf.toFiniteLocallyFree X).obj L').property
  have _ : (extDiff R X b ⊗ L'.obj).IsFinitePresentation := hFLF.2
  have hcoh : (extDiff R X b ⊗ L'.obj).IsCoherent := inferInstance
  exact hL' ▸ hcoh

/-- Cohomology of any quasi-coherent sheaf on an `R`-scheme covered by `N + 1` opens whose finite
nonempty intersections are affine vanishes in degrees `q ≥ N + 1`. -/
theorem subsingleton_cohomology_of_affineCover_card_le (R : Type u) [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] {N : ℕ}
    (V : ULift.{u} (Fin (N + 1)) → X.Opens)
    (hV : ∀ s : Finset (ULift.{u} (Fin (N + 1))), s.Nonempty → IsAffineOpen (s.inf V))
    (hcoverV : ⨆ i, V i = ⊤) (M : X.Modules) [M.IsQuasicoherent] {q : ℕ} (hq : N + 1 ≤ q) :
    Subsingleton (Scheme.Modules.Cohomology M q) := by
  let _ : LinearOrder (ULift.{u} (Fin (N + 1))) :=
    LinearOrder.lift' ULift.down ULift.down_injective
  let P := (Scheme.Modules.sectionsBasePresheafFunctor R).obj M
  let Č := (cechComplexFunctor V).obj P
  let Čₒ := (strictMonoCechComplexFunctor V).obj P
  let hEq : HomotopyEquiv Č Čₒ := strictMonoCechComplexHomotopyEquiv V P
  let eH : Scheme.Modules.Cohomology M q ≃ₗ[R] Čₒ.homology q :=
    (Scheme.Modules.homologyCechComplexLinearEquiv (S := R) V hV hcoverV M q).symm ≪≫ₗ
      (hEq.toHomologyIso q).toLinearEquiv
  have hzeroX : IsZero (Čₒ.X q) :=
    isZero_strictMonoCechComplexFunctor_obj_X V (by
      have hcard : Nat.card (ULift.{u} (Fin (N + 1))) = N + 1 := by simp
      omega) P
  have hzeroH : IsZero (Čₒ.homology q) := (Čₒ.sc q).isZero_homology_of_isZero_X₂ hzeroX
  have hsubH : Subsingleton (Čₒ.homology q) := by
    refine ⟨fun x y ↦ ?_⟩
    have hid : (𝟙 (Čₒ.homology q) : Čₒ.homology q ⟶ Čₒ.homology q) = 0 := hzeroH.eq_of_src _ _
    have hx : x = 0 := by simpa using ConcreteCategory.congr_hom hid x
    have hy : y = 0 := by simpa using ConcreteCategory.congr_hom hid y
    exact hx.trans hy.symm
  exact ⟨fun x y ↦ eH.injective (Subsingleton.elim _ _)⟩

private noncomputable def flatBaseChangeExtDiffTensorEquiv {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] [Module.Flat A B] {XA XB : Scheme.{u}}
    [XA.Over (Spec (.of A))] [XB.Over (Spec (.of B))] [Smooth (XA ↘ Spec (.of A))]
    [CompactSpace XA] [QuasiSeparatedSpace XA] (π : XB ⟶ XA)
    (hpb : IsPullback π (XB ↘ Spec (.of B)) (XA ↘ Spec (.of A))
      (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (LA : InvertibleSheaf XA) (LB : InvertibleSheaf XB)
    (hL : LineBundleClass.pullback π (LineBundleClass.mk LA) = LineBundleClass.mk LB)
    (b q : ℕ) (pos : Bool) :
    B ⊗[A] Scheme.Modules.Cohomology
        (extDiff A XA b ⊗ (if pos then LA.obj else LA.dual.obj)) q ≃ₗ[B]
      Scheme.Modules.Cohomology
        (extDiff B XB b ⊗ (if pos then LB.obj else LB.dual.obj)) q := by
  have _ : (extDiff A XA b).IsQuasicoherent := isQuasicoherent_extDiff A XA b
  have _ : (if pos then LA.obj else LA.dual.obj).IsQuasicoherent := by
    cases pos <;> dsimp <;> infer_instance
  have _ : (extDiff A XA b ⊗ (if pos then LA.obj else LA.dual.obj)).IsQuasicoherent :=
    inferInstance
  let eFlat := TauCeti.AlgebraicGeometry.cohomologyBaseChangeLinearEquiv hpb
    (extDiff A XA b ⊗ (if pos then LA.obj else LA.dual.obj)) q
  let eSh := pullbackExtDiffTensorIso π hpb b LA LB hL pos
  exact eFlat ≪≫ₗ Scheme.Modules.cohomologyBaseLinearEquivOfIso B eSh q

private def AllExtDiffCohomologyFree (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (L : InvertibleSheaf X) (d N : ℕ)
    (s : Finset (Fin (d + 1) × Fin (N + 1) × Bool)) : Prop :=
  ∀ idx ∈ s, Module.Free R (Scheme.Modules.Cohomology
    (extDiff R X idx.1.1 ⊗ (if idx.2.2 then L.obj else L.dual.obj)) idx.2.1.1)

private theorem exists_free_tensor_of_extDiff_tensor {k : Type u} [Field k]
    (A : Subalgebra ℤ k) (hA : A.FG) {X : Scheme.{u}} [X.Over (Spec (.of A))]
    [X.IsProjectiveOver A] [Smooth (X ↘ Spec (.of A))] [LocallyOfFiniteType (X ↘ Spec (.of A))]
    (L : InvertibleSheaf X) (b q : ℕ) (pos : Bool) :
    ∃ (B : Subalgebra ℤ k) (_ : Algebra A B) (_ : IsScalarTower ℤ A B)
      (_ : IsScalarTower A B k),
      B.FG ∧ (∃ f : A, f ≠ 0 ∧ IsLocalization.Away f B) ∧
        Module.Free B (B ⊗[A] Scheme.Modules.Cohomology
          (extDiff A X b ⊗ (if pos then L.obj else L.dual.obj)) q) := by
  have _ : IsNoetherianRing A := isNoetherianRing_of_fg hA
  have _ : (extDiff A X b ⊗ (if pos then L.obj else L.dual.obj)).IsCoherent :=
    isCoherent_extDiff_tensor A b L pos
  have _ : Module.Finite A (Scheme.Modules.Cohomology
      (extDiff A X b ⊗ (if pos then L.obj else L.dual.obj)) q) :=
    moduleFinite_cohomology_of_isProjectiveOver A _ q
  exact exists_free_tensor_of_moduleFinite A hA _

private theorem allExtDiffCohomologyFree_insert_of_baseChange {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] [Module.Flat A B] {XA XB : Scheme.{u}}
    [XA.Over (Spec (.of A))] [XB.Over (Spec (.of B))] [Smooth (XA ↘ Spec (.of A))]
    [CompactSpace XA] [QuasiSeparatedSpace XA] (π : XB ⟶ XA)
    (hpb : IsPullback π (XB ↘ Spec (.of B)) (XA ↘ Spec (.of A))
      (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (LA : InvertibleSheaf XA) (LB : InvertibleSheaf XB)
    (hL : LineBundleClass.pullback π (LineBundleClass.mk LA) = LineBundleClass.mk LB)
    {d N : ℕ} {idx : Fin (d + 1) × Fin (N + 1) × Bool}
    {s : Finset (Fin (d + 1) × Fin (N + 1) × Bool)}
    (hfree_s : AllExtDiffCohomologyFree A XA LA d N s)
    (hfree_idx : Module.Free B (B ⊗[A] Scheme.Modules.Cohomology
      (extDiff A XA idx.1.1 ⊗ (if idx.2.2 then LA.obj else LA.dual.obj)) idx.2.1.1)) :
    AllExtDiffCohomologyFree B XB LB d N (insert idx s) := by
  classical
  intro j hj
  let e := flatBaseChangeExtDiffTensorEquiv π hpb LA LB hL j.1.1 j.2.1.1 j.2.2
  rcases Finset.mem_insert.mp hj with rfl | hjs
  · exact Module.Free.of_equiv e
  · have _ : Module.Free A (Scheme.Modules.Cohomology
        (extDiff A XA j.1.1 ⊗ (if j.2.2 then LA.obj else LA.dual.obj)) j.2.1.1) := hfree_s j hjs
    exact Module.Free.of_equiv e

private theorem subsingleton_cohomology_descend_of_free {A κ k : Type u} [CommRing A]
    [Field κ] [Field k] [Algebra A κ] [Algebra A k] [Module.Flat A k]
    {XA Xκ Xk X : Scheme.{u}} [XA.Over (Spec (.of A))] [Xκ.Over (Spec (.of κ))]
    [Scheme.Over Xk (Spec (.of k))] [Scheme.Over X (Spec (.of k))] (d N : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    [Smooth (XA ↘ Spec (.of A))] [CompactSpace XA] [QuasiSeparatedSpace XA]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (πκ : Xκ ⟶ XA)
    (hpb_κ : IsPullback πκ (Xκ ↘ Spec (.of κ)) (XA ↘ Spec (.of A))
      (Spec.map (CommRingCat.ofHom (algebraMap A κ))))
    (πk : Xk ⟶ XA)
    (hpb_k : IsPullback πk (Xk ↘ Spec (.of k)) (XA ↘ Spec (.of A))
      (Spec.map (CommRingCat.ofHom (algebraMap A k))))
    (e : Xk ≅ X) (he_over : e.hom.IsOver (Spec (.of k)))
    (U : ULift.{u} (Fin (N + 1)) → XA.Opens)
    (hU : ∀ s : Finset (ULift.{u} (Fin (N + 1))), s.Nonempty → IsAffineOpen (s.inf U))
    (hcovU : ⨆ i, U i = ⊤)
    (LA : InvertibleSheaf XA) (Lκ : InvertibleSheaf Xκ) (L : InvertibleSheaf X)
    (hLκ : LineBundleClass.pullback πκ (LineBundleClass.mk LA) = LineBundleClass.mk Lκ)
    (hLA_eq : LineBundleClass.pullback πk (LineBundleClass.mk LA) =
      LineBundleClass.pullback e.hom (LineBundleClass.mk L))
    (hfree_all : AllExtDiffCohomologyFree A XA LA d N Finset.univ)
    (b q : ℕ) (pos : Bool)
    (hsub_κ : Subsingleton (Scheme.Modules.Cohomology
      (extDiff κ Xκ b ⊗ (if pos then Lκ.obj else Lκ.dual.obj)) q)) :
    Subsingleton (Scheme.Modules.Cohomology
      (extDiff k X b ⊗ (if pos then L.obj else L.dual.obj)) q) := by
  have _ : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth d _
  have hpb_e : IsPullback e.hom (Xk ↘ Spec (.of k)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
    have hid : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := by
      change Spec.map (𝟙 (CommRingCat.of k)) = _
      exact Spec.map_id _
    rw [hid]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, comp_over e.hom (Spec (.of k))]⟩
  by_cases hbd : d < b
  · have hzero : IsZero (extDiff k X b) := isZero_extDiff_of_lt k X hbd
    exact subsingleton_cohomology_of_isZero (isZero_tensor_of_isZero_left hzero) q
  · have hbd' : b ≤ d := Nat.le_of_not_lt hbd
    let MA : XA.Modules := extDiff A XA b ⊗ (if pos then LA.obj else LA.dual.obj)
    have _ : (extDiff A XA b).IsQuasicoherent := isQuasicoherent_extDiff A XA b
    have _ : (if pos then LA.obj else LA.dual.obj).IsQuasicoherent := by
      cases pos <;> dsimp <;> infer_instance
    have _ : MA.IsQuasicoherent := inferInstance
    let Mk : X.Modules := extDiff k X b ⊗ (if pos then L.obj else L.dual.obj)
    have _ : (extDiff k X b).IsQuasicoherent := isQuasicoherent_extDiff k X b
    have _ : (if pos then L.obj else L.dual.obj).IsQuasicoherent := by
      cases pos <;> dsimp <;> infer_instance
    have _ : Mk.IsQuasicoherent := inferInstance
    have hsub_A : Subsingleton (Scheme.Modules.Cohomology MA q) := by
      by_cases hqN : N + 1 ≤ q
      · exact subsingleton_cohomology_of_affineCover_card_le A U hU hcovU MA hqN
      · have hqN' : q < N + 1 := Nat.lt_of_not_ge hqN
        have hflatM : ∀ s : Finset (ULift.{u} (Fin (N + 1))), s.Nonempty →
            Module.Flat A (((Scheme.Modules.sectionsBasePresheafFunctor A).obj MA).obj
              (op (s.inf U))) := fun s hs ↦ by
          cases pos
          · exact flat_sections_extDiff_tensor_of_isAffineOpen A b LA.dual (s.inf U) (hU s hs)
          · exact flat_sections_extDiff_tensor_of_isAffineOpen A b LA (s.inf U) (hU s hs)
        have hflatH : ∀ n : ℕ, Module.Flat A (Scheme.Modules.Cohomology MA n) := fun n ↦ by
          by_cases hn : N + 1 ≤ n
          · have _ : Subsingleton (Scheme.Modules.Cohomology MA n) :=
              subsingleton_cohomology_of_affineCover_card_le A U hU hcovU MA hn
            exact moduleFlat_of_subsingleton A (Scheme.Modules.Cohomology MA n)
          · have hn' : n < N + 1 := Nat.lt_of_not_ge hn
            have _ : Module.Free A (Scheme.Modules.Cohomology MA n) :=
              hfree_all (⟨b, Nat.lt_succ_of_le hbd'⟩, ⟨n, hn'⟩, pos) (Finset.mem_univ _)
            infer_instance
        obtain ⟨eκ⟩ := nonempty_linearEquiv_tensor_cohomology_pullback_of_flat
          hpb_κ U hU hcovU MA hflatM hflatH q
        let eShκ := pullbackExtDiffTensorIso πκ hpb_κ b LA Lκ hLκ pos
        let eTot : κ ⊗[A] Scheme.Modules.Cohomology MA q ≃ₗ[κ]
            Scheme.Modules.Cohomology
              (extDiff κ Xκ b ⊗ (if pos then Lκ.obj else Lκ.dual.obj)) q :=
          eκ ≪≫ₗ Scheme.Modules.cohomologyBaseLinearEquivOfIso κ eShκ q
        have hsub_ten : Subsingleton (κ ⊗[A] Scheme.Modules.Cohomology MA q) :=
          ⟨fun x y ↦ eTot.injective (Subsingleton.elim _ _)⟩
        have _ : Module.Free A (Scheme.Modules.Cohomology MA q) :=
          hfree_all (⟨b, Nat.lt_succ_of_le hbd'⟩, ⟨q, hqN'⟩, pos) (Finset.mem_univ _)
        exact subsingleton_of_subsingleton_tensorProduct_of_free hsub_ten
    let eFlatk := TauCeti.AlgebraicGeometry.cohomologyBaseChangeLinearEquiv hpb_k MA q
    have hsub_tenk : Subsingleton (k ⊗[A] Scheme.Modules.Cohomology MA q) :=
      subsingleton_tensorProduct_of_subsingleton
    have hsub_pbA : Subsingleton
        (Scheme.Modules.Cohomology ((Scheme.Modules.pullback πk).obj MA) q) :=
      ⟨fun x y ↦ eFlatk.symm.injective (Subsingleton.elim _ _)⟩
    let Lk' : InvertibleSheaf Xk := (InvertibleSheaf.pullback e.hom).obj L
    let eShA := pullbackExtDiffTensorIso πk hpb_k b LA Lk'
      (hLA_eq.trans (LineBundleClass.pullback_mk e.hom L)) pos
    let eShe := pullbackExtDiffTensorIso e.hom hpb_e b L Lk'
      (LineBundleClass.pullback_mk e.hom L) pos
    let eComp : Scheme.Modules.Cohomology ((Scheme.Modules.pullback πk).obj MA) q ≃ₗ[k]
        Scheme.Modules.Cohomology ((Scheme.Modules.pullback e.hom).obj Mk) q :=
      Scheme.Modules.cohomologyBaseLinearEquivOfIso k (eShA ≪≫ eShe.symm) q
    let eBase := (TensorProduct.lid k (Scheme.Modules.Cohomology Mk q)).symm ≪≫ₗ
      TauCeti.AlgebraicGeometry.cohomologyBaseChangeLinearEquiv hpb_e Mk q
    let eFin : Scheme.Modules.Cohomology Mk q ≃ₗ[k]
        Scheme.Modules.Cohomology ((Scheme.Modules.pullback πk).obj MA) q :=
      eBase ≪≫ₗ eComp.symm
    exact ⟨fun x y ↦ eFin.injective (Subsingleton.elim _ _)⟩

end Auxiliary

section GenericFreeness

variable {k : Type u} [Field k]

private theorem exists_free_cohomology_spread_finset
    (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ)
    (L : InvertibleSheaf X)
    (A₀ : Subalgebra ℤ k) (hA₀ : A₀.FG) (hA₀_sm : Algebra.Smooth ℤ A₀)
    (hunit₀ : IsUnit (((d + 1).factorial : ℕ) : A₀))
    (N : ℕ) (I₀ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A₀))
    (hsm₀ : SmoothOfRelativeDimension d (Proj I₀.quotientGrading ↘ Spec (.of A₀)))
    (L₀ : InvertibleSheaf (Proj I₀.quotientGrading)) (m : ℕ)
    (hL₀_va : (L₀.npow m).IsVeryAmple A₀)
    (e₀ : Proj (homogeneousIdealBaseChange A₀ k I₀).quotientGrading ≅ X)
    (he₀_over : e₀.hom.IsOver (Spec (.of k)))
    (hL₀_eq : LineBundleClass.pullback (projQuotientBaseChange A₀ k I₀) (LineBundleClass.mk L₀) =
      LineBundleClass.pullback e₀.hom (LineBundleClass.mk L)) :
    ∀ s : Finset (Fin (d + 1) × Fin (N + 1) × Bool),
      ∃ (A : Subalgebra ℤ k) (_ : A.FG) (_ : Algebra.Smooth ℤ A)
        (_ : IsUnit (((d + 1).factorial : ℕ) : A))
        (IA : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))
        (_ : SmoothOfRelativeDimension d (Proj IA.quotientGrading ↘ Spec (.of A)))
        (LA : InvertibleSheaf (Proj IA.quotientGrading)) (_ : (LA.npow m).IsVeryAmple A)
        (e : Proj (homogeneousIdealBaseChange A k IA).quotientGrading ≅ X),
        e.hom.IsOver (Spec (.of k)) ∧
          LineBundleClass.pullback (projQuotientBaseChange A k IA) (LineBundleClass.mk LA) =
            LineBundleClass.pullback e.hom (LineBundleClass.mk L) ∧
          AllExtDiffCohomologyFree A (Proj IA.quotientGrading) LA d N s := by
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨A₀, hA₀, hA₀_sm, hunit₀, I₀, hsm₀, L₀, hL₀_va, e₀, he₀_over, hL₀_eq,
      fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert idx s hidx ih =>
    obtain ⟨A, hA, hAsm, hunitA, IA, hsmA, LA, hLA_va, eA, heA_over, hLA_eq, hfree_s⟩ := ih
    let XA := Proj IA.quotientGrading
    have _ : IsNoetherianRing A := isNoetherianRing_of_fg hA
    have _ : Smooth (XA ↘ Spec (.of A)) := SmoothOfRelativeDimension.smooth d _
    have _ : IsProper (XA ↘ Spec (.of A)) := inferInstance
    have _ : LocallyOfFiniteType (XA ↘ Spec (.of A)) := inferInstance
    have _ : XA.IsProjectiveOver A :=
      (LineBundleClass.isVeryAmple_mk_iff.mpr hLA_va).isProjectiveOver
    have _ : CompactSpace XA := QuasiCompact.compactSpace_of_compactSpace (XA ↘ Spec (.of A))
    have _ : QuasiSeparatedSpace XA := quasiSeparatedSpace_of_quasiSeparated (XA ↘ Spec (.of A))
    obtain ⟨B, _, _, _, hB_fg, ⟨f, _, hlocB⟩, hfree_idx_ten⟩ :=
      exists_free_tensor_of_extDiff_tensor A hA LA idx.1.1 idx.2.1.1 idx.2.2
    have _ : Algebra.IsStandardSmooth A B := Algebra.IsStandardSmooth.localization_away f
    have _ : Algebra.Smooth A B := inferInstance
    have hBsm : Algebra.Smooth ℤ B := Algebra.Smooth.comp ℤ A B
    have _ : Module.Flat A B := IsLocalization.flat B (Submonoid.powers f)
    have hunitB : IsUnit (((d + 1).factorial : ℕ) : B) := by
      simpa only [map_natCast] using hunitA.map (algebraMap A B)
    let IB := homogeneousIdealBaseChange A B IA
    let XB := Proj IB.quotientGrading
    let π := projQuotientBaseChange A B IA
    have hpb := isPullback_projQuotientBaseChange A B IA
    have hsmB : SmoothOfRelativeDimension d (XB ↘ Spec (.of B)) :=
      MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension.{u} d) hpb hsmA
    let LB : InvertibleSheaf XB := (InvertibleSheaf.pullback π).obj LA
    have hLB_va : (LB.npow m).IsVeryAmple B :=
      isVeryAmple_pullback_npow π hpb LA m hLA_va
    let eI : Proj (homogeneousIdealBaseChange B k IB).quotientGrading ≅
        Proj (homogeneousIdealBaseChange A k IA).quotientGrading :=
      eqToIso (congrArg (fun J : HomogeneousIdeal _ ↦ Proj J.quotientGrading)
        (homogeneousIdealBaseChange_comp (R := A) (S := B) (T := k) IA))
    have heI_over : eI.hom.IsOver (Spec (.of k)) :=
      ⟨eqToIso_over_projQuotient (homogeneousIdealBaseChange_comp (R := A) (S := B) (T := k) IA)⟩
    let eB := eI ≪≫ eA
    have heB_over : eB.hom.IsOver (Spec (.of k)) :=
      ⟨by rw [Iso.trans_hom, Category.assoc, comp_over eA.hom, comp_over eI.hom]⟩
    have hLB_eq : LineBundleClass.pullback (projQuotientBaseChange B k IB) (LineBundleClass.mk LB) =
        LineBundleClass.pullback eB.hom (LineBundleClass.mk L) := by
      have aux : ∀ {X₀ X₁ X₂ X₃ Y : Scheme.{u}} (g₁ : X₁ ⟶ X₀) (g₂ : X₂ ⟶ X₁)
          (g₀ : X₃ ⟶ X₀) (e₁ : X₂ ≅ X₃) (e₂ : X₃ ≅ Y) (hcomp : g₂ ≫ g₁ = e₁.hom ≫ g₀)
          (M₀ : InvertibleSheaf X₀) (M : InvertibleSheaf Y),
          LineBundleClass.pullback g₀ (LineBundleClass.mk M₀) =
            LineBundleClass.pullback e₂.hom (LineBundleClass.mk M) →
          LineBundleClass.pullback g₂ (LineBundleClass.mk ((InvertibleSheaf.pullback g₁).obj M₀)) =
            LineBundleClass.pullback (e₁ ≪≫ e₂).hom (LineBundleClass.mk M) := by
        intro _ _ _ _ _ g₁ g₂ g₀ e₁ e₂ hcomp M₀ M hM
        rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, hcomp,
          ← LineBundleClass.pullback_comp, hM, LineBundleClass.pullback_comp, Iso.trans_hom]
      exact aux π (projQuotientBaseChange B k IB) (projQuotientBaseChange A k IA) eI eA
        (projQuotientBaseChange_comp (R := A) (S := B) (T := k) IA) LA L hLA_eq
    have hfree_ins : AllExtDiffCohomologyFree B XB LB d N (insert idx s) :=
      allExtDiffCohomologyFree_insert_of_baseChange π hpb LA LB
        (LineBundleClass.pullback_mk π LA) hfree_s hfree_idx_ten
    exact ⟨B, hB_fg, hBsm, hunitB, IB, hsmB, LB, hLB_va, eB, heB_over, hLB_eq, hfree_ins⟩

end GenericFreeness

section MainTheorem

/-- **Kodaira–Akizuki–Nakano vanishing theorem in characteristic zero**: for a smooth projective
scheme `X` of relative dimension `d` over a characteristic-zero field `k` and an ample invertible
sheaf `L` on `X`,
- `H^q(X, Ω^p_{X/k} ⊗ L) = 0` for all `p + q > d`, and
- `H^q(X, Ω^p_{X/k} ⊗ L^∨) = 0` for all `p + q < d`. -/
theorem kodaira_akizuki_nakano_charZero (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (L : InvertibleSheaf X) (hL : L.IsAmple) :
    (∀ p q : ℕ, d < p + q →
      Subsingleton (Scheme.Modules.Cohomology (extDiff k X p ⊗ L.obj) q)) ∧
    (∀ p q : ℕ, p + q < d →
      Subsingleton (Scheme.Modules.Cohomology (extDiff k X p ⊗ L.dual.obj) q)) := by
  classical
  obtain ⟨A_raw, hA_raw, hA_raw_sm, N, I_raw, hsm_raw, L_raw, m, hm, hL_raw_va, e_raw,
    he_raw_over, hL_raw_eq⟩ := exists_smoothProjectiveSpread (k := k) X d L hL
  have hfac_ne : (((d + 1).factorial : ℕ) : A_raw) ≠ 0 := by
    intro h0
    have h0k : (((d + 1).factorial : ℕ) : k) = 0 := by
      simpa only [map_natCast, map_zero] using congrArg (algebraMap A_raw k) h0
    exact Nat.factorial_ne_zero (d + 1) (Nat.cast_eq_zero.mp h0k)
  obtain ⟨A₀, _, _, _, hA₀, hA₀_sm, hloc₀, I₀, hsm₀, L₀, hL₀_va, e₀, he₀_over, hL₀_eq⟩ :=
    exists_smoothProjectiveSpread_adjoinInv X d L A_raw hA_raw I_raw hsm_raw L_raw m
      hL_raw_va e_raw he_raw_over hL_raw_eq hfac_ne
  have hunit₀ : IsUnit (((d + 1).factorial : ℕ) : A₀) := by
    have := hloc₀
    simpa only [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := A₀) (((d + 1).factorial : ℕ) : A_raw)
  obtain ⟨A, hA, hAsm, hunitA, IA, hsmA, LA, hLA_va, e, he_over, hLA_eq, hfree_all⟩ :=
    exists_free_cohomology_spread_finset X d L A₀ hA₀ hA₀_sm hunit₀ N I₀ hsm₀ L₀ m
      hL₀_va e₀ he₀_over hL₀_eq Finset.univ
  let XA := Proj IA.quotientGrading
  have _ : Smooth (XA ↘ Spec (.of A)) := SmoothOfRelativeDimension.smooth d _
  have _ : IsProper (XA ↘ Spec (.of A)) := inferInstance
  have _ : CompactSpace XA := QuasiCompact.compactSpace_of_compactSpace (XA ↘ Spec (.of A))
  have _ : QuasiSeparatedSpace XA := quasiSeparatedSpace_of_quasiSeparated (XA ↘ Spec (.of A))
  obtain ⟨𝔪, h𝔪, p, hp_prime, hp_char, hp_perf, φW, hdp, hcompW⟩ :=
    exists_finite_residueField_w2Lift A d hunitA
  let κ := A ⧸ 𝔪
  let _ : Field κ := Ideal.Quotient.field 𝔪
  let _ : Algebra A (W2 κ p) := φW.toAlgebra
  let _ : Algebra (W2 κ p) κ := (w2ToRing p κ).toAlgebra
  have _ : IsScalarTower A (W2 κ p) κ :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (RingHom.congr_fun hcompW a).symm
  let IW := homogeneousIdealBaseChange A (W2 κ p) IA
  let XW := Proj IW.quotientGrading
  let Iκ := homogeneousIdealBaseChange (W2 κ p) κ IW
  let Xκ := Proj Iκ.quotientGrading
  let ι : Xκ ⟶ XW := projQuotientBaseChange (W2 κ p) κ IW
  let πW : XW ⟶ XA := projQuotientBaseChange A (W2 κ p) IA
  let πκ : Xκ ⟶ XA := ι ≫ πW
  have hpb_ι : IsPullback ι (Xκ ↘ Spec (.of κ)) (XW ↘ Spec (.of (W2 κ p)))
      (Spec.map (CommRingCat.ofHom (w2ToRing p κ))) :=
    isPullback_projQuotientBaseChange (W2 κ p) κ IW
  have hpb_W : IsPullback πW (XW ↘ Spec (.of (W2 κ p))) (XA ↘ Spec (.of A))
      (Spec.map (CommRingCat.ofHom (algebraMap A (W2 κ p)))) :=
    isPullback_projQuotientBaseChange A (W2 κ p) IA
  have hpb_κ : IsPullback πκ (Xκ ↘ Spec (.of κ)) (XA ↘ Spec (.of A))
      (Spec.map (CommRingCat.ofHom (algebraMap A κ))) := by
    have hspec : Spec.map (CommRingCat.ofHom (w2ToRing p κ)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (W2 κ p))) =
        Spec.map (CommRingCat.ofHom (algebraMap A κ)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext hcompW)
    rw [← hspec]
    exact hpb_ι.paste_horiz hpb_W
  have hsmW : SmoothOfRelativeDimension d (XW ↘ Spec (.of (W2 κ p))) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension.{u} d) hpb_W hsmA
  have _ : Smooth (XW ↘ Spec (.of (W2 κ p))) := SmoothOfRelativeDimension.smooth d _
  have _ : IsProper (XW ↘ Spec (.of (W2 κ p))) := inferInstance
  have _ : IsSeparated (XW ↘ Spec (.of (W2 κ p))) := inferInstance
  have _ : SmoothOfRelativeDimension d (Xκ ↘ Spec (.of κ)) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension.{u} d) hpb_κ hsmA
  have _ : IsProper (Xκ ↘ Spec (.of κ)) := inferInstance
  have _ : CompactSpace Xκ := QuasiCompact.compactSpace_of_compactSpace (Xκ ↘ Spec (.of κ))
  have _ : LocallyOfFiniteType (Xκ ↘ Spec (.of κ)) := inferInstance
  let Lκ : InvertibleSheaf Xκ := (InvertibleSheaf.pullback πκ).obj LA
  have hLκ_va : (Lκ.npow m).IsVeryAmple κ := isVeryAmple_pullback_npow πκ hpb_κ LA m hLA_va
  have hLκ_ample : Lκ.IsAmple := by
    rw [InvertibleSheaf.isAmple_iff_exists_npow_isVeryAmple κ]
    exact ⟨m, hm, hLκ_va⟩
  have _ : Xκ.IsProjectiveOver κ :=
    (LineBundleClass.isVeryAmple_mk_iff.mpr hLκ_va).isProjectiveOver
  obtain ⟨hvan_pos_κ, hvan_neg_κ⟩ :=
    kodaira_akizuki_nakano_of_w2Lift κ p Xκ XW d hdp ι hpb_ι Lκ hLκ_ample
  let Xk := Proj (homogeneousIdealBaseChange A k IA).quotientGrading
  let πk : Xk ⟶ XA := projQuotientBaseChange A k IA
  have hpb_k : IsPullback πk (Xk ↘ Spec (.of k)) (XA ↘ Spec (.of A))
      (Spec.map (CommRingCat.ofHom (algebraMap A k))) :=
    isPullback_projQuotientBaseChange A k IA
  have _ : Module.Flat A k := flat_field_of_subalgebra A
  have _ : IsProper (X ↘ Spec (.of k)) := inferInstance
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have _ : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  let U : ULift.{u} (Fin (N + 1)) → XA.Opens := fun i ↦
    Proj.basicOpen IA.quotientGrading
      (Ideal.Quotient.mk IA.toIdeal (MvPolynomial.X i.down))
  have hU : ∀ s : Finset (ULift.{u} (Fin (N + 1))), s.Nonempty → IsAffineOpen (s.inf U) :=
    fun s hs ↦ IsAffineOpen.finset_inf s hs fun i _ ↦
      Proj.isAffineOpen_basicOpen IA.quotientGrading _ (IA.mk_X_mem_quotientGrading i.down) one_pos
  have hcovU : ⨆ i, U i = ⊤ := by
    rw [← IA.iSup_basicOpen_eq_top]
    exact Equiv.ulift.surjective.iSup_comp
      (fun i : Fin (N + 1) ↦ Proj.basicOpen IA.quotientGrading
        (Ideal.Quotient.mk IA.toIdeal (MvPolynomial.X i)))
  exact ⟨fun b q hbq ↦ subsingleton_cohomology_descend_of_free d N πκ hpb_κ πk hpb_k e he_over
      U hU hcovU LA Lκ L (LineBundleClass.pullback_mk πκ LA) hLA_eq hfree_all b q true
      (hvan_pos_κ b q hbq),
    fun b q hbq ↦ subsingleton_cohomology_descend_of_free d N πκ hpb_κ πk hpb_k e he_over
      U hU hcovU LA Lκ L (LineBundleClass.pullback_mk πκ LA) hLA_eq hfree_all b q false
      (hvan_neg_κ b q hbq)⟩

end MainTheorem

end AlgebraicGeometry

end
