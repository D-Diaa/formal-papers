/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Restrict
public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Charts

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import PaperLib.AlgebraicGeometry.Morphisms.RelativeGraph
import PaperLib.AlgebraicGeometry.ProjectiveSpace.Segre
import PaperLib.AlgebraicGeometry.ProjectiveSpace.SegreCharts
import TauCeti.AlgebraicGeometry.DualNumber
import TauCeti.AlgebraicGeometry.EqualizerCarrier
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Chow's Lemma for Noetherian Schemes over an Affine Base

Proves Chow's lemma for arbitrary Noetherian separated morphisms of finite type and proper
morphisms over `Spec A` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions
* `finFiberProd`, `finFiberProdToBase`, `finFiberProdProj`, `finFiberProdLift`
* `openPullbackFstIso`, `openPullbackSndIso`, `toImageRestrict`

## Main results
* `chow_lemma_separated`, `chow_lemma_proper`, `chow_lemma_nonempty_proper`,
  `chow_lemma_dualNumber_and_prod`

## References
* A. Grothendieck, *Éléments de géométrie algébrique : II*, Publ. Math. IHÉS 8 (1961), Thm. 5.6.1,
  doi:10.1007/bf02699291.
-/

public section

open CategoryTheory Limits
open _root_.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.Morphisms

universe u

/-! ### Projective embeddings of affine opens and dense open gluing -/

section AffineGluing

/-- The inductive finite fiber product `P^{(n)}` together with its structure morphism to `S`,
packaged as an object of `Over S`: `P^{(0)} = S` with `𝟙 S`, and
`P^{(k + 1)} = P^{(k)} ×_S P k`. -/
@[expose]
public noncomputable def finFiberProdOver (S : Scheme.{u}) :
    (n : ℕ) → (P : Fin n → Scheme.{u}) → (∀ k, P k ⟶ S) → Over S
  | 0, _, _ => Over.mk (𝟙 S)
  | n + 1, P, p =>
      let prev := finFiberProdOver S n (P ∘ Fin.castSucc) (fun k ↦ p k.castSucc)
      Over.mk (pullback.fst prev.hom (p (Fin.last n)) ≫ prev.hom)

/-- The underlying scheme `P^{(n)}` of the inductive finite fiber product over `S`. -/
public noncomputable abbrev finFiberProd (S : Scheme.{u}) (n : ℕ)
    (P : Fin n → Scheme.{u}) (p : ∀ k, P k ⟶ S) : Scheme.{u} :=
  (finFiberProdOver S n P p).left

/-- The canonical structure morphism `P^{(n)} ⟶ S` on `finFiberProd S n P p`. -/
public noncomputable abbrev finFiberProdToBase (S : Scheme.{u}) (n : ℕ)
    (P : Fin n → Scheme.{u}) (p : ∀ k, P k ⟶ S) : finFiberProd S n P p ⟶ S :=
  (finFiberProdOver S n P p).hom

/-- The `k`-th coordinate projection `P^{(n)} ⟶ P k` from an inductive finite fiber product over
`S`. -/
public noncomputable def finFiberProdProj (S : Scheme.{u}) :
    (n : ℕ) → (P : Fin n → Scheme.{u}) → (p : ∀ k, P k ⟶ S) →
      (k : Fin n) → (finFiberProd S n P p ⟶ P k)
  | 0, _, _, k => k.elim0
  | n + 1, P, p, k =>
      if hk : k.1 < n then
        pullback.fst (finFiberProdToBase S n (P ∘ Fin.castSucc) (fun j ↦ p j.castSucc))
            (p (Fin.last n)) ≫
          finFiberProdProj S n (P ∘ Fin.castSucc) (fun j ↦ p j.castSucc) ⟨k.1, hk⟩ ≫
          eqToHom (congrArg P (Fin.ext rfl))
      else
        pullback.snd (finFiberProdToBase S n (P ∘ Fin.castSucc) (fun j ↦ p j.castSucc))
            (p (Fin.last n)) ≫
          eqToHom (congrArg P (Fin.ext (by simp [Fin.val_last]; omega)))

/-- Each coordinate projection `finFiberProdProj S n P p k` commutes with the structure morphisms
to `S`. -/
@[reassoc (attr := simp)]
public theorem finFiberProdProj_comp (S : Scheme.{u}) :
    ∀ (n : ℕ) (P : Fin n → Scheme.{u}) (p : ∀ k, P k ⟶ S) (k : Fin n),
      finFiberProdProj S n P p k ≫ p k = finFiberProdToBase S n P p
  | 0, _, _, k => k.elim0
  | n + 1, P, p, k => by
      dsimp only [finFiberProdProj, finFiberProd, finFiberProdToBase, finFiberProdOver]
      split_ifs with hk
      · have hk_eq : (⟨k.1, hk⟩ : Fin n).castSucc = k := Fin.ext rfl
        have hcomp : eqToHom (congrArg P hk_eq) ≫ p k = p ((⟨k.1, hk⟩ : Fin n).castSucc) := by
          cases hk_eq; simp
        rw [Category.assoc, Category.assoc, hcomp,
          finFiberProdProj_comp S n (P ∘ Fin.castSucc) (fun j ↦ p j.castSucc) ⟨k.1, hk⟩]
        rfl
      · have hk_eq : Fin.last n = k := Fin.ext (by simp [Fin.val_last]; omega)
        have hcomp : eqToHom (congrArg P hk_eq) ≫ p k = p (Fin.last n) := by
          cases hk_eq; simp
        rw [Category.assoc, hcomp]
        exact pullback.condition.symm

private noncomputable def finFiberProdLiftAux (S : Scheme.{u}) :
    (n : ℕ) → (P : Fin n → Scheme.{u}) → (p : ∀ k, P k ⟶ S) →
      {W : Scheme.{u}} → (f : W ⟶ S) → (g : ∀ k, W ⟶ P k) → (∀ k, g k ≫ p k = f) →
      { h : W ⟶ finFiberProd S n P p // h ≫ finFiberProdToBase S n P p = f }
  | 0, _, _, _, f, _, _ => ⟨f, Category.comp_id f⟩
  | n + 1, P, p, W, f, g, hg =>
      let prev := finFiberProdLiftAux S n (P ∘ Fin.castSucc) (fun j ↦ p j.castSucc) f
        (fun j ↦ g j.castSucc) (fun j ↦ hg j.castSucc)
      ⟨pullback.lift prev.val (g (Fin.last n)) (prev.property.trans (hg (Fin.last n)).symm), by
        change pullback.lift prev.val (g (Fin.last n)) _ ≫
          pullback.fst (finFiberProdOver S n (P ∘ Fin.castSucc) _).hom (p (Fin.last n)) ≫
            (finFiberProdOver S n (P ∘ Fin.castSucc) _).hom = f
        rw [← Category.assoc, pullback.lift_fst]
        exact prev.property⟩

/-- Universal lift into an inductive finite fiber product `finFiberProd S n P p` from compatible
`S`-morphisms `g k : W ⟶ P k`. -/
public noncomputable def finFiberProdLift (S : Scheme.{u}) (n : ℕ)
    (P : Fin n → Scheme.{u}) (p : ∀ k, P k ⟶ S) {W : Scheme.{u}} (f : W ⟶ S)
    (g : ∀ k, W ⟶ P k) (hg : ∀ k, g k ≫ p k = f) : W ⟶ finFiberProd S n P p :=
  (finFiberProdLiftAux S n P p f g hg).val

/-- The universal lift into `finFiberProd S n P p` commutes with the structure morphism to `S`. -/
@[reassoc (attr := simp)]
public theorem finFiberProdLift_toBase (S : Scheme.{u}) (n : ℕ)
    (P : Fin n → Scheme.{u}) (p : ∀ k, P k ⟶ S) {W : Scheme.{u}} (f : W ⟶ S)
    (g : ∀ k, W ⟶ P k) (hg : ∀ k, g k ≫ p k = f) :
    finFiberProdLift S n P p f g hg ≫ finFiberProdToBase S n P p = f :=
  (finFiberProdLiftAux S n P p f g hg).property

/-- The universal lift into `finFiberProd S n P p` commutes with each coordinate projection. -/
@[reassoc (attr := simp)]
public theorem finFiberProdLift_proj (S : Scheme.{u}) :
    ∀ (n : ℕ) (P : Fin n → Scheme.{u}) (p : ∀ k, P k ⟶ S)
      {W : Scheme.{u}} (f : W ⟶ S) (g : ∀ k, W ⟶ P k) (hg : ∀ k, g k ≫ p k = f) (k : Fin n),
      finFiberProdLift S n P p f g hg ≫ finFiberProdProj S n P p k = g k
  | 0, _, _, _, _, _, _, k => k.elim0
  | n + 1, P, p, W, f, g, hg, k => by
      dsimp only [finFiberProdProj, finFiberProd, finFiberProdToBase, finFiberProdOver]
      split_ifs with hk
      · have hk_eq : (⟨k.1, hk⟩ : Fin n).castSucc = k := Fin.ext rfl
        have ih := finFiberProdLift_proj S n (P ∘ Fin.castSucc) (fun j ↦ p j.castSucc) f
          (fun j ↦ g j.castSucc) (fun j ↦ hg j.castSucc) ⟨k.1, hk⟩
        dsimp only [finFiberProdLift] at ih
        rw [finFiberProdLift, finFiberProdLiftAux]
        simp only [← Category.assoc, pullback.lift_fst]
        rw [ih]
        cases hk_eq; simp
      · have hk_eq : Fin.last n = k := Fin.ext (by simp [Fin.val_last]; omega)
        rw [finFiberProdLift, finFiberProdLiftAux]
        simp only [← Category.assoc, pullback.lift_snd]
        cases hk_eq; simp

/-- Projectivity and Noetherianness of finite fiber products over an affine base:
if `p k : P k ⟶ Spec A` are projective morphisms for all `k : Fin n`, then the structure morphism
`finFiberProdToBase (Spec A) n P p` is projective (hence proper, separated, quasi-compact, and
locally of finite type), and if `A` is Noetherian then `finFiberProd (Spec A) n P p` is a
Noetherian scheme. -/
public theorem isProjective_and_isNoetherian_finFiberProd {A : Type u} [CommRing A]
    (n : ℕ) (P : Fin n → Scheme.{u}) (p : ∀ k, P k ⟶ Spec (.of A))
    (hp : ∀ k, IsProjective (p k)) :
    IsProjective (finFiberProdToBase (Spec (.of A)) n P p) ∧
      IsProper (finFiberProdToBase (Spec (.of A)) n P p) ∧
      IsSeparated (finFiberProdToBase (Spec (.of A)) n P p) ∧
      QuasiCompact (finFiberProdToBase (Spec (.of A)) n P p) ∧
      LocallyOfFiniteType (finFiberProdToBase (Spec (.of A)) n P p) ∧
      (IsNoetherianRing A → IsNoetherian (finFiberProd (Spec (.of A)) n P p)) := by
  have hproj : IsProjective (finFiberProdToBase (Spec (.of A)) n P p) := by
    induction n with
    | zero =>
      change IsProjective (𝟙 (Spec (.of A)))
      exact isProjective_id (Spec (.of A))
    | succ n ih =>
      let P' := P ∘ Fin.castSucc
      let p' : ∀ k : Fin n, P' k ⟶ Spec (.of A) := fun k ↦ p k.castSucc
      have hp' : IsProjective (finFiberProdToBase (Spec (.of A)) n P' p') :=
        ih P' p' (fun k ↦ hp k.castSucc)
      have hlast : IsProjective (p (Fin.last n)) := hp (Fin.last n)
      let ov1 : (finFiberProd (Spec (.of A)) n P' p').Over (Spec (.of A)) :=
        ⟨finFiberProdToBase (Spec (.of A)) n P' p'⟩
      let ov2 : (P (Fin.last n)).Over (Spec (.of A)) := ⟨p (Fin.last n)⟩
      have h1 : @Scheme.IsProjectiveOver A _ _ ov1 :=
        @IsProjective.isProjectiveOver A _ _ ov1 hp'
      have h2 : @Scheme.IsProjectiveOver A _ _ ov2 :=
        @IsProjective.isProjectiveOver A _ _ ov2 hlast
      have hpbOver :=
        @Scheme.instIsProjectiveOverPullback A _ (finFiberProd (Spec (.of A)) n P' p') ov1 h1
          (P (Fin.last n)) ov2 h2
      rw [Scheme.isProjectiveOver_iff_isProjective] at hpbOver
      have hhom :
          (pullback (finFiberProd (Spec (.of A)) n P' p' ↘ Spec (.of A))
            (P (Fin.last n) ↘ Spec (.of A)) ↘ Spec (.of A)) =
          finFiberProdToBase (Spec (.of A)) (n + 1) P p := by
        dsimp only [finFiberProdToBase, finFiberProdOver]
        exact pullback.condition.symm
      exact hhom ▸ hpbOver
  have : IsProjective (finFiberProdToBase (Spec (.of A)) n P p) := hproj
  have : IsProper (finFiberProdToBase (Spec (.of A)) n P p) := inferInstance
  refine ⟨hproj, inferInstance, inferInstance, inferInstance, inferInstance, fun _ ↦ ?_⟩
  exact TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType
    (finFiberProdToBase (Spec (.of A)) n P p)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Standard-chart closed embedding and disjoint section in projective space:
for any morphism `fU : U ⟶ Spec A` locally of finite type from an affine scheme `U`, there exist
`m ≥ 1`, a closed immersion `c : U ⟶ O` over `Spec A` into the standard affine open
`O := coordBasicOpen A (Fin (m + 1)) 0 ⊆ ℙ^m_A`, and a section `σ : Spec A ⟶ ℙ^m_A` such that
`σ ⁻¹' O = ∅` and `i := c ≫ O.ι : U ⟶ ℙ^m_A` is a quasi-compact immersion over `Spec A`. -/
public theorem exists_isClosedImmersion_coordBasicOpen_and_section
    {A : Type u} [CommRing A] {U : Scheme.{u}} [IsAffine U]
    (fU : U ⟶ Spec (.of A)) [LocallyOfFiniteType fU] :
    ∃ (m : ℕ) (_ : 1 ≤ m)
      (c : U ⟶ (coordBasicOpen A (Fin (m + 1)) 0).toScheme)
      (σ : Spec (.of A) ⟶ coordProjectiveSpace A (Fin (m + 1))),
      IsClosedImmersion c ∧
        c ≫ (coordBasicOpen A (Fin (m + 1)) 0).ι ≫
          coordProjectiveSpaceToSpec A (Fin (m + 1)) = fU ∧
        IsImmersion (c ≫ (coordBasicOpen A (Fin (m + 1)) 0).ι) ∧
        QuasiCompact (c ≫ (coordBasicOpen A (Fin (m + 1)) 0).ι) ∧
        σ ≫ coordProjectiveSpaceToSpec A (Fin (m + 1)) = 𝟙 (Spec (.of A)) ∧
        σ ⁻¹' (coordBasicOpen A (Fin (m + 1)) 0 : Set (coordProjectiveSpace A (Fin (m + 1)))) =
          ∅ := by
  classical
  let φA : A →+* Γ(U, ⊤) := ((Scheme.ΓSpecIso (.of A)).inv ≫ fU.appTop).hom
  have htoSpec_cancel :
      U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φA) = fU := by
    simp only [φA, CommRingCat.ofHom_hom, Spec.map_comp, ← Category.assoc,
      ← Scheme.toSpecΓ_naturality fU]
    rw [Category.assoc, ← Scheme.isoSpec_hom (Spec (.of A)), Scheme.isoSpec_Spec_hom,
      ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  have hφA : φA.FiniteType := by
    have hU : Spec.map (CommRingCat.ofHom φA) = U.isoSpec.inv ≫ fU := by
      rw [← htoSpec_cancel, ← Category.assoc, ← Scheme.isoSpec_hom U, Iso.inv_hom_id,
        Category.id_comp]
    have hSpec : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom φA)) := by
      rw [hU]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hSpec
  let : Algebra A Γ(U, ⊤) := φA.toAlgebra
  have hft : Algebra.FiniteType A Γ(U, ⊤) := RingHom.finiteType_algebraMap.mp hφA
  obtain ⟨s, hs⟩ := hft.out
  let L := s.toList
  let m : ℕ := L.length + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 L.length
  let ι := Fin (m + 1)
  let gen : {a : ι // a ≠ 0} → Γ(U, ⊤) := fun a ↦
    if h : a.val.val - 1 < L.length then L[a.val.val - 1] else 0
  let ψ : MvPolynomial {a : ι // a ≠ 0} A →ₐ[A] Γ(U, ⊤) := MvPolynomial.aeval gen
  have hψ_surj : Function.Surjective ψ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hs, Algebra.adjoin_le_iff]
    intro b hb
    have hbL : b ∈ L := Finset.mem_toList.mpr hb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbL
    have hj1 : j + 1 < m + 1 := by omega
    let a : {a : ι // a ≠ 0} := ⟨⟨j + 1, hj1⟩, by
      intro h0
      have : j + 1 = 0 := congrArg Fin.val h0
      omega⟩
    refine ⟨MvPolynomial.X a, ?_⟩
    change ψ (MvPolynomial.X a) = L[j]
    simp only [ψ, MvPolynomial.aeval_X]
    dsimp only [gen, a]
    simp only [Nat.add_sub_cancel]
    split_ifs
    rfl
  let eAway := mvPolynomialAwayXAlgEquiv A ι 0
  let φ0 : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule ι A)
      (MvPolynomial.X 0) →ₐ[A] Γ(U, ⊤) := ψ.comp eAway.toAlgHom
  have hφ0_surj : Function.Surjective φ0 := hψ_surj.comp eAway.surjective
  have hspec0 : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ0.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hφ0_surj
  let O := coordBasicOpen A ι 0
  let eO : Spec (.of (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule ι A)
      (MvPolynomial.X 0))) ≅ O.toScheme :=
    IsOpenImmersion.isoOfRangeEq (coordAwayι A ι 0) O.ι (by
      have h1 : Set.range (coordAwayι A ι 0) = (O : Set (coordProjectiveSpace A ι)) :=
        congrArg SetLike.coe (opensRange_coordAwayι A ι 0)
      have h2 : Set.range O.ι = (O : Set (coordProjectiveSpace A ι)) :=
        congrArg SetLike.coe (Scheme.Opens.opensRange_ι O)
      exact h1.trans h2.symm)
  let c : U ⟶ O.toScheme :=
    U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ0.toRingHom) ≫ eO.hom
  have hc : IsClosedImmersion c := by
    have : IsIso U.toSpecΓ := by rw [← Scheme.isoSpec_hom U]; infer_instance
    infer_instance
  have hc_fac : c ≫ O.ι ≫ coordProjectiveSpaceToSpec A ι = fU := by
    calc c ≫ O.ι ≫ coordProjectiveSpaceToSpec A ι
        = U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ0.toRingHom) ≫
            (eO.hom ≫ O.ι) ≫ coordProjectiveSpaceToSpec A ι := by
          simp only [c, Category.assoc]
      _ = U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ0.toRingHom) ≫
            coordAwayι A ι 0 ≫ coordProjectiveSpaceToSpec A ι := by
          dsimp only [eO]
          rw [IsOpenImmersion.isoOfRangeEq_hom_fac]
      _ = U.toSpecΓ ≫ (Spec.map (CommRingCat.ofHom φ0.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A _))) := by
          rw [coordAwayι_toSpec]
      _ = U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φA) := by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          congr 2
          ext x
          exact φ0.commutes x
      _ = fU := htoSpec_cancel
  have hi_imm : IsImmersion (c ≫ O.ι) := inferInstance
  have hi_qc : QuasiCompact (c ≫ O.ι) := by
    have hsep : IsSeparated (terminal.from (coordProjectiveSpace A ι)) := by
      have hcomp : IsSeparated (coordProjectiveSpaceToSpec A ι ≫ terminal.from (Spec (.of A))) :=
        inferInstance
      rwa [terminal.hom_ext (coordProjectiveSpaceToSpec A ι ≫ terminal.from (Spec (.of A)))
        (terminal.from (coordProjectiveSpace A ι))] at hcomp
    have : (coordProjectiveSpace A ι).IsSeparated := ⟨hsep⟩
    have : QuasiSeparatedSpace (coordProjectiveSpace A ι) := inferInstance
    have : QuasiCompact (coordAwayι A ι 0) := inferInstance
    have hcomp_eq : c ≫ O.ι =
        U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ0.toRingHom) ≫ coordAwayι A ι 0 := by
      simp only [c, Category.assoc, eO, IsOpenImmersion.isoOfRangeEq_hom_fac]
    rw [hcomp_eq]
    have : IsIso U.toSpecΓ := by rw [← Scheme.isoSpec_hom U]; infer_instance
    infer_instance
  let i1 : ι := ⟨1, by omega⟩
  have h01 : (0 : ι) ≠ i1 := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let ψ1 : MvPolynomial {a : ι // a ≠ i1} A →ₐ[A] A := MvPolynomial.aeval (fun _ ↦ (0 : A))
  let r1 : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule ι A)
      (MvPolynomial.X i1) →ₐ[A] A := ψ1.comp (mvPolynomialAwayXAlgEquiv A ι i1).toAlgHom
  let σ : Spec (.of A) ⟶ coordProjectiveSpace A ι :=
    Spec.map (CommRingCat.ofHom r1.toRingHom) ≫ coordAwayι A ι i1
  have hσ_sec : σ ≫ coordProjectiveSpaceToSpec A ι = 𝟙 (Spec (.of A)) := by
    dsimp only [σ]
    rw [Category.assoc, coordAwayι_toSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hr1 : r1.toRingHom.comp (algebraMap A _) = RingHom.id A := by
      ext a
      exact r1.commutes a
    rw [hr1, CommRingCat.ofHom_id, Spec.map_id]
  have hσ_disj : σ ⁻¹' (O : Set (coordProjectiveSpace A ι)) = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    intro hx
    have hx' : x ∈ (σ ⁻¹ᵁ O : (Spec (.of A)).Opens) := hx
    dsimp only [σ] at hx'
    rw [Scheme.Hom.comp_preimage] at hx'
    have hpre : coordAwayι A ι i1 ⁻¹ᵁ O =
        PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
          (X_mem_homogeneousSubmodule_one A ι i1) (X_mem_homogeneousSubmodule_one A ι 0)) :=
      Proj.awayι_preimage_basicOpen (MvPolynomial.homogeneousSubmodule ι A)
        (X_mem_homogeneousSubmodule_one A ι i1) Nat.one_pos
        (X_mem_homogeneousSubmodule_one A ι 0) Nat.one_pos
    rw [hpre] at hx'
    change Spec.map (CommRingCat.ofHom r1.toRingHom) x ∈ PrimeSpectrum.basicOpen _ at hx'
    have hx'' : r1 (HomogeneousLocalization.Away.isLocalizationElem
        (X_mem_homogeneousSubmodule_one A ι i1) (X_mem_homogeneousSubmodule_one A ι 0)) ∉
        x.asIdeal :=
      (PrimeSpectrum.mem_basicOpen _ _).mp hx'
    have hr1_zero : r1 (HomogeneousLocalization.Away.isLocalizationElem
        (X_mem_homogeneousSubmodule_one A ι i1) (X_mem_homogeneousSubmodule_one A ι 0)) = 0 := by
      dsimp only [r1, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
      rw [HomogeneousLocalization.Away.isLocalizationElem, mvPolynomialAwayXAlgEquiv_mk]
      simp [ψ1, h01]
    rw [hr1_zero] at hx''
    exact hx'' (Ideal.zero_mem _)
  exact ⟨m, hm, c, σ, hc, hc_fac, hi_imm, hi_qc, hσ_sec, hσ_disj⟩

/-- Dense open complement gluing: given `f : Y ⟶ S`, an open subscheme `U : Y.Opens`, a morphism
`p : P ⟶ S`, an open `O : P.Opens`, an `S`-morphism `i : U.toScheme ⟶ P` landing in `O`, and a
section `σ : S ⟶ P` disjoint from `O`, `V := U ∪ (Y \ closure U)` is dense in `Y` and `i` glues
uniquely with `σ ∘ f|_{Y \ closure U}` to an `S`-morphism `g : V.toScheme ⟶ P` with
`g⁻¹(O) = U`. -/
public theorem existsUnique_morphism_of_dense_open_compl_gluing
    {Y P S : Scheme.{u}} (f : Y ⟶ S) (U : Y.Opens) (p : P ⟶ S) (O : P.Opens)
    (i : U.toScheme ⟶ P) (hi_over : i ≫ p = U.ι ≫ f)
    (hi_range : Set.range i ⊆ (O : Set P))
    (σ : S ⟶ P) (hσ_sec : σ ≫ p = 𝟙 S) (hσ_disj : σ ⁻¹' (O : Set P) = ∅) :
    let Vcompl : Y.Opens := ⟨(closure (U : Set Y))ᶜ, isClosed_closure.isOpen_compl⟩
    let V : Y.Opens := U ⊔ Vcompl
    Dense (V : Set Y) ∧ Disjoint U Vcompl ∧
      ∃! g : V.toScheme ⟶ P,
        g ≫ p = V.ι ≫ f ∧
        Y.homOfLE (le_sup_left : U ≤ V) ≫ g = i ∧
        Y.homOfLE (le_sup_right : Vcompl ≤ V) ≫ g = Vcompl.ι ≫ f ≫ σ ∧
        (g ⁻¹ᵁ O : V.toScheme.Opens) = V.ι ⁻¹ᵁ U := by
  intro Vcompl V
  have hdense : Dense (V : Set Y) := by
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro y
    by_cases hy : y ∈ closure (U : Set Y)
    · exact closure_mono (le_sup_left : (U : Set Y) ≤ (V : Set Y)) hy
    · exact subset_closure (Or.inr hy)
  have hdisj : Disjoint U Vcompl := by
    rw [disjoint_iff_inf_le]
    intro y ⟨hyU, hyc⟩
    exact hyc (subset_closure hyU)
  refine ⟨hdense, hdisj, ?_⟩
  let subPair : Bool → V.toScheme.Opens
    | false => V.ι ⁻¹ᵁ Vcompl
    | true => V.ι ⁻¹ᵁ U
  have hcov : TopologicalSpace.IsOpenCover subPair := eq_top_iff.mpr fun y _ ↦ by
    rcases y.2 with hyU | hyVc
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨true, hyU⟩
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨false, hyVc⟩
  let 𝒰 : V.toScheme.OpenCover := Scheme.openCoverOfIsOpenCover V.toScheme subPair hcov
  let ιT : 𝒰.X true ⟶ V.toScheme := 𝒰.f true
  let ιF : 𝒰.X false ⟶ V.toScheme := 𝒰.f false
  have hrange_true : Set.range ιT = Set.range (Y.homOfLE (le_sup_left : U ≤ V)) := by
    ext x
    constructor
    · rintro ⟨⟨x', hx'⟩, rfl⟩
      exact ⟨⟨V.ι x', hx'⟩, Subtype.ext (Scheme.homOfLE_apply (le_sup_left : U ≤ V) ⟨V.ι x', hx'⟩)⟩
    · rintro ⟨y, rfl⟩
      have hy : V.ι (Y.homOfLE (le_sup_left : U ≤ V) y) ∈ (U : Set Y) := by
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
        exact y.2
      exact ⟨⟨_, hy⟩, rfl⟩
  have hrange_false : Set.range ιF = Set.range (Y.homOfLE (le_sup_right : Vcompl ≤ V)) := by
    ext x
    constructor
    · rintro ⟨⟨x', hx'⟩, rfl⟩
      exact ⟨⟨V.ι x', hx'⟩,
        Subtype.ext (Scheme.homOfLE_apply (le_sup_right : Vcompl ≤ V) ⟨V.ι x', hx'⟩)⟩
    · rintro ⟨y, rfl⟩
      have hy : V.ι (Y.homOfLE (le_sup_right : Vcompl ≤ V) y) ∈ (Vcompl : Set Y) := by
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
        exact y.2
      exact ⟨⟨_, hy⟩, rfl⟩
  have hιT : IsOpenImmersion ιT := inferInstanceAs (IsOpenImmersion (subPair true).ι)
  have hιF : IsOpenImmersion ιF := inferInstanceAs (IsOpenImmersion (subPair false).ι)
  let eTrue : 𝒰.X true ≅ U.toScheme :=
    IsOpenImmersion.isoOfRangeEq ιT (Y.homOfLE (le_sup_left : U ≤ V)) hrange_true
  let eFalse : 𝒰.X false ≅ Vcompl.toScheme :=
    IsOpenImmersion.isoOfRangeEq ιF (Y.homOfLE (le_sup_right : Vcompl ≤ V)) hrange_false
  let fCov : ∀ b : Bool, 𝒰.X b ⟶ P
    | false => eFalse.hom ≫ Vcompl.ι ≫ f ≫ σ
    | true => eTrue.hom ≫ i
  have hf_agree : ∀ b₁ b₂ : Bool,
      pullback.fst (𝒰.f b₁) (𝒰.f b₂) ≫ fCov b₁ =
        pullback.snd (𝒰.f b₁) (𝒰.f b₂) ≫ fCov b₂ := by
    intro b₁ b₂
    cases b₁ <;> cases b₂
    · have : pullback.fst (𝒰.f false) (𝒰.f false) = pullback.snd (𝒰.f false) (𝒰.f false) := by
        rw [← cancel_mono (𝒰.f false), pullback.condition]
      exact congrArg (· ≫ fCov false) this
    · have hemp : IsEmpty ↥(pullback (𝒰.f false) (𝒰.f true) : Scheme.{u}) := ⟨fun z ↦ by
        have hcond : (pullback.fst (𝒰.f false) (𝒰.f true) ≫ 𝒰.f false) z =
            (pullback.snd (𝒰.f false) (𝒰.f true) ≫ 𝒰.f true) z :=
          congrArg (fun φ : pullback (𝒰.f false) (𝒰.f true) ⟶ V.toScheme ↦ φ z)
            pullback.condition
        simp only [Scheme.Hom.comp_apply] at hcond
        have h1 : V.ι (𝒰.f false (pullback.fst (𝒰.f false) (𝒰.f true) z)) ∈
            (Vcompl : Set Y) :=
          (pullback.fst (𝒰.f false) (𝒰.f true) z).2
        have h2 : V.ι (𝒰.f false (pullback.fst (𝒰.f false) (𝒰.f true) z)) ∈ (U : Set Y) := by
          rw [hcond]
          exact (pullback.snd (𝒰.f false) (𝒰.f true) z).2
        exact hdisj.le_bot ⟨h2, h1⟩⟩
      exact (isInitialOfIsEmpty (X := pullback (𝒰.f false) (𝒰.f true))).hom_ext _ _
    · have hemp : IsEmpty ↥(pullback (𝒰.f true) (𝒰.f false) : Scheme.{u}) := ⟨fun z ↦ by
        have hcond : (pullback.fst (𝒰.f true) (𝒰.f false) ≫ 𝒰.f true) z =
            (pullback.snd (𝒰.f true) (𝒰.f false) ≫ 𝒰.f false) z :=
          congrArg (fun φ : pullback (𝒰.f true) (𝒰.f false) ⟶ V.toScheme ↦ φ z)
            pullback.condition
        simp only [Scheme.Hom.comp_apply] at hcond
        have h1 : V.ι (𝒰.f true (pullback.fst (𝒰.f true) (𝒰.f false) z)) ∈ (U : Set Y) :=
          (pullback.fst (𝒰.f true) (𝒰.f false) z).2
        have h2 : V.ι (𝒰.f true (pullback.fst (𝒰.f true) (𝒰.f false) z)) ∈
            (Vcompl : Set Y) := by
          rw [hcond]
          exact (pullback.snd (𝒰.f true) (𝒰.f false) z).2
        exact hdisj.le_bot ⟨h1, h2⟩⟩
      exact (isInitialOfIsEmpty (X := pullback (𝒰.f true) (𝒰.f false))).hom_ext _ _
    · have : pullback.fst (𝒰.f true) (𝒰.f true) = pullback.snd (𝒰.f true) (𝒰.f true) := by
        rw [← cancel_mono (𝒰.f true), pullback.condition]
      exact congrArg (· ≫ fCov true) this
  let g : V.toScheme ⟶ P := 𝒰.glueMorphisms fCov hf_agree
  have hg_true : Y.homOfLE (le_sup_left : U ≤ V) ≫ g = i := by
    have hfac : eTrue.inv ≫ ιT = Y.homOfLE (le_sup_left : U ≤ V) :=
      IsOpenImmersion.isoOfRangeEq_inv_fac ιT (Y.homOfLE (le_sup_left : U ≤ V)) hrange_true
    rw [← hfac, Category.assoc]
    change eTrue.inv ≫ 𝒰.f true ≫ g = i
    rw [𝒰.ι_glueMorphisms fCov hf_agree true]
    dsimp only [fCov]
    rw [Iso.inv_hom_id_assoc]
  have hg_false : Y.homOfLE (le_sup_right : Vcompl ≤ V) ≫ g = Vcompl.ι ≫ f ≫ σ := by
    have hfac : eFalse.inv ≫ ιF = Y.homOfLE (le_sup_right : Vcompl ≤ V) :=
      IsOpenImmersion.isoOfRangeEq_inv_fac ιF (Y.homOfLE (le_sup_right : Vcompl ≤ V)) hrange_false
    rw [← hfac, Category.assoc]
    change eFalse.inv ≫ 𝒰.f false ≫ g = Vcompl.ι ≫ f ≫ σ
    rw [𝒰.ι_glueMorphisms fCov hf_agree false]
    dsimp only [fCov]
    rw [Iso.inv_hom_id_assoc]
  have hg_over : g ≫ p = V.ι ≫ f := by
    apply 𝒰.hom_ext
    intro b
    cases b
    · rw [← Category.assoc, 𝒰.ι_glueMorphisms fCov hf_agree false]
      dsimp only [fCov]
      rw [Category.assoc, Category.assoc, Category.assoc, hσ_sec, Category.comp_id,
        ← Category.assoc, ← Category.assoc]
      have hfac : eFalse.hom ≫ Y.homOfLE (le_sup_right : Vcompl ≤ V) = ιF :=
        IsOpenImmersion.isoOfRangeEq_hom_fac ιF (Y.homOfLE (le_sup_right : Vcompl ≤ V))
          hrange_false
      rw [← Scheme.homOfLE_ι Y (le_sup_right : Vcompl ≤ V), ← Category.assoc, hfac]
    · rw [← Category.assoc, 𝒰.ι_glueMorphisms fCov hf_agree true]
      dsimp only [fCov]
      rw [Category.assoc, hi_over, ← Category.assoc]
      have hfac : eTrue.hom ≫ Y.homOfLE (le_sup_left : U ≤ V) = ιT :=
        IsOpenImmersion.isoOfRangeEq_hom_fac ιT (Y.homOfLE (le_sup_left : U ≤ V)) hrange_true
      rw [← Scheme.homOfLE_ι Y (le_sup_left : U ≤ V), ← Category.assoc, hfac]; rfl
  have hg_pre : (g ⁻¹ᵁ O : V.toScheme.Opens) = V.ι ⁻¹ᵁ U := by
    ext x
    change g x ∈ (O : Set P) ↔ V.ι x ∈ (U : Set Y)
    rcases x.2 with hxU | hxVc
    · have hpt : Y.homOfLE (le_sup_left : U ≤ V) ⟨V.ι x, hxU⟩ = x :=
        Subtype.ext (Scheme.homOfLE_apply (le_sup_left : U ≤ V) ⟨V.ι x, hxU⟩)
      have hgx : g x = i ⟨V.ι x, hxU⟩ := by
        conv_lhs => rw [← hpt]
        exact congrArg (fun φ : U.toScheme ⟶ P ↦ φ ⟨V.ι x, hxU⟩) hg_true
      rw [hgx]
      exact ⟨fun _ ↦ hxU, fun _ ↦ hi_range ⟨_, rfl⟩⟩
    · have hpt : Y.homOfLE (le_sup_right : Vcompl ≤ V) ⟨V.ι x, hxVc⟩ = x :=
        Subtype.ext (Scheme.homOfLE_apply (le_sup_right : Vcompl ≤ V) ⟨V.ι x, hxVc⟩)
      have hgx : g x = σ (f (Vcompl.ι ⟨V.ι x, hxVc⟩)) := by
        conv_lhs => rw [← hpt]
        exact congrArg (fun φ : Vcompl.toScheme ⟶ P ↦ φ ⟨V.ι x, hxVc⟩) hg_false
      rw [hgx]
      constructor
      · intro hxO
        have hmem : f (Vcompl.ι ⟨V.ι x, hxVc⟩) ∈ σ ⁻¹' (O : Set P) := hxO
        rw [hσ_disj] at hmem
        exact hmem.elim
      · intro hxU
        exact (hdisj.le_bot ⟨hxU, hxVc⟩).elim
  refine ⟨g, ⟨hg_over, hg_true, hg_false, hg_pre⟩, fun g₂ ⟨_, hg₂U, hg₂Vc, _⟩ ↦ ?_⟩
  apply 𝒰.hom_ext
  intro b
  cases b
  · rw [𝒰.ι_glueMorphisms fCov hf_agree false]
    dsimp only [fCov]
    have hfac : eFalse.hom ≫ Y.homOfLE (le_sup_right : Vcompl ≤ V) = ιF :=
      IsOpenImmersion.isoOfRangeEq_hom_fac ιF (Y.homOfLE (le_sup_right : Vcompl ≤ V)) hrange_false
    change ιF ≫ g₂ = _
    rw [← hfac, Category.assoc, hg₂Vc]
  · rw [𝒰.ι_glueMorphisms fCov hf_agree true]
    dsimp only [fCov]
    have hfac : eTrue.hom ≫ Y.homOfLE (le_sup_left : U ≤ V) = ιT :=
      IsOpenImmersion.isoOfRangeEq_hom_fac ιT (Y.homOfLE (le_sup_left : U ≤ V)) hrange_true
    change ιT ≫ g₂ = _
    rw [← hfac, Category.assoc, hg₂U]

end AffineGluing

/-! ### Scheme-theoretic images, equalizers, and open restrictions -/

section ImageRestriction

/-- Open-subscheme restriction of fiber products (first factor): the canonical morphism
`U₁ ×_S X₂ ⟶ X₁ ×_S X₂` sits in a Cartesian square over `U₁ ↪ X₁`, is an open immersion with
`opensRange = pullback.fst p₁ p₂ ⁻¹ᵁ U₁`, and identifies `U₁ ×_S X₂` with
`(pullback.fst p₁ p₂ ⁻¹ᵁ U₁).toScheme`. -/
public theorem isPullback_pullbackMap_fst_open {X₁ X₂ S : Scheme.{u}}
    (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S) (U₁ : X₁.Opens) :
    IsPullback (pullback.fst (U₁.ι ≫ p₁) p₂)
      (pullback.map (U₁.ι ≫ p₁) p₂ p₁ p₂ U₁.ι (𝟙 X₂) (𝟙 S) (by simp) (by simp))
      U₁.ι (pullback.fst p₁ p₂) := by
  refine IsPullback.of_bot ?_ (by simp) (IsPullback.of_hasPullback p₁ p₂)
  simpa using IsPullback.of_hasPullback (U₁.ι ≫ p₁) p₂

/-- Open-subscheme restriction of fiber products (first factor, isomorphism form):
`U₁ ×_S X₂ ≅ (pullback.fst p₁ p₂ ⁻¹ᵁ U₁).toScheme` over `X₁ ×_S X₂`, compatible with projections
to `U₁` and `X₂`. -/
public noncomputable def openPullbackFstIso {X₁ X₂ S : Scheme.{u}}
    (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S) (U₁ : X₁.Opens) :
    pullback (U₁.ι ≫ p₁) p₂ ≅ (pullback.fst p₁ p₂ ⁻¹ᵁ U₁).toScheme :=
  (isPullback_pullbackMap_fst_open p₁ p₂ U₁).isoIsPullback _ _
    (isPullback_morphismRestrict (pullback.fst p₁ p₂) U₁)

/-- `openPullbackFstIso` commutes with the inclusions into `X₁ ×_S X₂`. -/
@[reassoc (attr := simp)]
public theorem openPullbackFstIso_hom_ι {X₁ X₂ S : Scheme.{u}}
    (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S) (U₁ : X₁.Opens) :
    (openPullbackFstIso p₁ p₂ U₁).hom ≫ (pullback.fst p₁ p₂ ⁻¹ᵁ U₁).ι =
      pullback.map (U₁.ι ≫ p₁) p₂ p₁ p₂ U₁.ι (𝟙 X₂) (𝟙 S) (by simp) (by simp) :=
  (isPullback_pullbackMap_fst_open p₁ p₂ U₁).isoIsPullback_hom_snd _ _
    (isPullback_morphismRestrict (pullback.fst p₁ p₂) U₁)

/-- `(openPullbackFstIso p₁ p₂ U₁).inv` commutes with the inclusions into `X₁ ×_S X₂`. -/
@[reassoc (attr := simp)]
public theorem openPullbackFstIso_inv_map {X₁ X₂ S : Scheme.{u}}
    (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S) (U₁ : X₁.Opens) :
    (openPullbackFstIso p₁ p₂ U₁).inv ≫
        pullback.map (U₁.ι ≫ p₁) p₂ p₁ p₂ U₁.ι (𝟙 X₂) (𝟙 S) (by simp) (by simp) =
      (pullback.fst p₁ p₂ ⁻¹ᵁ U₁).ι := by
  rw [Iso.inv_comp_eq, openPullbackFstIso_hom_ι]

/-- `openPullbackFstIso` is compatible with the first projection to `U₁`. -/
@[reassoc (attr := simp)]
public theorem openPullbackFstIso_hom_restrict {X₁ X₂ S : Scheme.{u}}
    (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S) (U₁ : X₁.Opens) :
    (openPullbackFstIso p₁ p₂ U₁).hom ≫ (pullback.fst p₁ p₂ ∣_ U₁) =
      pullback.fst (U₁.ι ≫ p₁) p₂ :=
  (isPullback_pullbackMap_fst_open p₁ p₂ U₁).isoIsPullback_hom_fst _ _
    (isPullback_morphismRestrict (pullback.fst p₁ p₂) U₁)

/-- `openPullbackFstIso` is compatible with the second projection to `X₂`. -/
@[reassoc]
public theorem openPullbackFstIso_hom_snd {X₁ X₂ S : Scheme.{u}}
    (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S) (U₁ : X₁.Opens) :
    (openPullbackFstIso p₁ p₂ U₁).hom ≫ (pullback.fst p₁ p₂ ⁻¹ᵁ U₁).ι ≫ pullback.snd p₁ p₂ =
      pullback.snd (U₁.ι ≫ p₁) p₂ := by
  rw [openPullbackFstIso_hom_ι_assoc]
  simp

/-- Open-subscheme restriction of fiber products (second factor): the canonical morphism
`X₁ ×_S U₂ ⟶ X₁ ×_S X₂` sits in a Cartesian square over `U₂ ↪ X₂`. -/
public theorem isPullback_pullbackMap_snd_open {X₁ X₂ S : Scheme.{u}}
    (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S) (U₂ : X₂.Opens) :
    IsPullback (pullback.snd p₁ (U₂.ι ≫ p₂))
      (pullback.map p₁ (U₂.ι ≫ p₂) p₁ p₂ (𝟙 X₁) U₂.ι (𝟙 S) (by simp) (by simp))
      U₂.ι (pullback.snd p₁ p₂) := by
  refine IsPullback.of_bot ?_ (by simp) (IsPullback.of_hasPullback p₁ p₂).flip
  simpa using (IsPullback.of_hasPullback p₁ (U₂.ι ≫ p₂)).flip

/-- Open-subscheme restriction of fiber products (second factor, isomorphism form):
`X₁ ×_S U₂ ≅ (pullback.snd p₁ p₂ ⁻¹ᵁ U₂).toScheme` over `X₁ ×_S X₂`. -/
public noncomputable def openPullbackSndIso {X₁ X₂ S : Scheme.{u}}
    (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S) (U₂ : X₂.Opens) :
    pullback p₁ (U₂.ι ≫ p₂) ≅ (pullback.snd p₁ p₂ ⁻¹ᵁ U₂).toScheme :=
  (isPullback_pullbackMap_snd_open p₁ p₂ U₂).isoIsPullback _ _
    (isPullback_morphismRestrict (pullback.snd p₁ p₂) U₂)

/-- `openPullbackSndIso` commutes with the inclusions into `X₁ ×_S X₂`. -/
@[reassoc (attr := simp)]
public theorem openPullbackSndIso_hom_ι {X₁ X₂ S : Scheme.{u}}
    (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S) (U₂ : X₂.Opens) :
    (openPullbackSndIso p₁ p₂ U₂).hom ≫ (pullback.snd p₁ p₂ ⁻¹ᵁ U₂).ι =
      pullback.map p₁ (U₂.ι ≫ p₂) p₁ p₂ (𝟙 X₁) U₂.ι (𝟙 S) (by simp) (by simp) :=
  (isPullback_pullbackMap_snd_open p₁ p₂ U₂).isoIsPullback_hom_snd _ _
    (isPullback_morphismRestrict (pullback.snd p₁ p₂) U₂)

/-- `(openPullbackSndIso p₁ p₂ U₂).inv` commutes with the inclusions into `X₁ ×_S X₂`. -/
@[reassoc (attr := simp)]
public theorem openPullbackSndIso_inv_map {X₁ X₂ S : Scheme.{u}}
    (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S) (U₂ : X₂.Opens) :
    (openPullbackSndIso p₁ p₂ U₂).inv ≫
        pullback.map p₁ (U₂.ι ≫ p₂) p₁ p₂ (𝟙 X₁) U₂.ι (𝟙 S) (by simp) (by simp) =
      (pullback.snd p₁ p₂ ⁻¹ᵁ U₂).ι := by
  rw [Iso.inv_comp_eq, openPullbackSndIso_hom_ι]

/-- `openPullbackSndIso` is compatible with the second projection to `U₂`. -/
@[reassoc (attr := simp)]
public theorem openPullbackSndIso_hom_restrict {X₁ X₂ S : Scheme.{u}}
    (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S) (U₂ : X₂.Opens) :
    (openPullbackSndIso p₁ p₂ U₂).hom ≫ (pullback.snd p₁ p₂ ∣_ U₂) =
      pullback.snd p₁ (U₂.ι ≫ p₂) :=
  (isPullback_pullbackMap_snd_open p₁ p₂ U₂).isoIsPullback_hom_fst _ _
    (isPullback_morphismRestrict (pullback.snd p₁ p₂) U₂)

/-- `openPullbackSndIso` is compatible with the first projection to `X₁`. -/
@[reassoc]
public theorem openPullbackSndIso_hom_fst {X₁ X₂ S : Scheme.{u}}
    (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S) (U₂ : X₂.Opens) :
    (openPullbackSndIso p₁ p₂ U₂).hom ≫ (pullback.snd p₁ p₂ ⁻¹ᵁ U₂).ι ≫ pullback.fst p₁ p₂ =
      pullback.fst p₁ (U₂.ι ≫ p₂) := by
  rw [openPullbackSndIso_hom_ι_assoc]
  simp

/-- Restricted factor `j'_Ω : (γ ⁻¹ᵁ Ω).toScheme ⟶ (γ.imageι ⁻¹ᵁ Ω).toScheme` of `γ.toImage` over
an open subscheme `Ω : Z.Opens`. -/
public noncomputable def toImageRestrict {W Z : Scheme.{u}} (γ : W ⟶ Z) (Ω : Z.Opens) :
    (γ ⁻¹ᵁ Ω).toScheme ⟶ (γ.imageι ⁻¹ᵁ Ω).toScheme :=
  γ.toImage.resLE (γ.imageι ⁻¹ᵁ Ω) (γ ⁻¹ᵁ Ω)
    (by rw [← Scheme.Hom.comp_preimage, γ.toImage_imageι])

/-- `toImageRestrict` factors `γ ∣_ Ω` through `γ.imageι ∣_ Ω`. -/
@[reassoc (attr := simp)]
public theorem toImageRestrict_comp_imageιRestrict {W Z : Scheme.{u}} (γ : W ⟶ Z) (Ω : Z.Opens) :
    toImageRestrict γ Ω ≫ (γ.imageι ∣_ Ω) = γ ∣_ Ω := by
  dsimp only [toImageRestrict]
  rw [← cancel_mono Ω.ι, Category.assoc, morphismRestrict_ι, morphismRestrict_ι,
    ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, γ.toImage_imageι]

/-- Open restriction of a scheme-theoretic image: for a quasi-compact morphism `γ : W ⟶ Z` and
any open `Ω : Z.Opens`, `γ.imageι ∣_ Ω` is a closed immersion with the same kernel as `γ ∣_ Ω`
(hence is the scheme-theoretic image of `γ ∣_ Ω`), and `toImageRestrict γ Ω` is scheme-theoretically
dominant. -/
public theorem ker_morphismRestrict_imageι_eq {W Z : Scheme.{u}} (γ : W ⟶ Z)
    [QuasiCompact γ] (Ω : Z.Opens) :
    IsClosedImmersion (γ.imageι ∣_ Ω) ∧
      (γ.imageι ∣_ Ω).ker = (γ ∣_ Ω).ker ∧
      IsSchemeTheoreticallyDominant (toImageRestrict γ Ω) := by
  have him : IsClosedImmersion (γ.imageι ∣_ Ω) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict γ.imageι Ω).flip inferInstance
  have hker_im : (γ.imageι ∣_ Ω).ker = γ.ker.comap Ω.ι := by
    rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback γ.imageι
      (isPullback_morphismRestrict γ.imageι Ω), Scheme.Hom.imageι.eq_1,
      Scheme.IdealSheafData.ker_subschemeι]
  have hker_γ : (γ ∣_ Ω).ker = γ.ker.comap Ω.ι :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback_of_isOpenImmersion Ω.ι
      (isPullback_morphismRestrict γ Ω)
  have hker_eq : (γ.imageι ∣_ Ω).ker = (γ ∣_ Ω).ker := hker_im.trans hker_γ.symm
  have hqc : QuasiCompact (γ ∣_ Ω) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict γ Ω).flip inferInstance
  have hdom : IsSchemeTheoreticallyDominant (toImageRestrict γ Ω) := by
    have : IsClosedImmersion (γ.imageι ∣_ Ω) := him
    let r : (γ ∣_ Ω).image ⟶ (γ.imageι ⁻¹ᵁ Ω).toScheme :=
      IsClosedImmersion.lift (γ.imageι ∣_ Ω) (γ ∣_ Ω).imageι
        (by rw [hker_eq, Scheme.Hom.imageι.eq_1, Scheme.IdealSheafData.ker_subschemeι])
    have hr_iso : IsIso r :=
      IsClosedImmersion.isIso_of_ker_eq _ _ r (IsClosedImmersion.lift_fac _ _ _)
        (by rw [Scheme.Hom.imageι.eq_1, Scheme.IdealSheafData.ker_subschemeι, hker_eq])
    have hfac : (γ ∣_ Ω).toImage ≫ r = toImageRestrict γ Ω := by
      rw [← cancel_mono (γ.imageι ∣_ Ω), Category.assoc, IsClosedImmersion.lift_fac,
        Scheme.Hom.toImage_imageι, toImageRestrict_comp_imageιRestrict]
    rw [← hfac]
    have : IsSchemeTheoreticallyDominant (γ ∣_ Ω).toImage :=
      Scheme.Hom.isSchemeTheoreticallyDominant_toImage (γ ∣_ Ω)
    infer_instance
  exact ⟨him, hker_eq, hdom⟩

/-- Closed factorization of open-restricted scheme-theoretic images: if `e : E ⟶ Ω.toScheme` is a
closed immersion through which `γ ∣_ Ω` factors, then `γ.imageι ∣_ Ω` factors through a closed
immersion `r : (γ.imageι ⁻¹ᵁ Ω).toScheme ⟶ E`. -/
public theorem exists_isClosedImmersion_lift_morphismRestrict_imageι {W Z E : Scheme.{u}}
    (γ : W ⟶ Z) [QuasiCompact γ] (Ω : Z.Opens)
    (e : E ⟶ Ω.toScheme) [IsClosedImmersion e]
    (γt : (γ ⁻¹ᵁ Ω).toScheme ⟶ E) (hfac : γt ≫ e = γ ∣_ Ω) :
    ∃ r : (γ.imageι ⁻¹ᵁ Ω).toScheme ⟶ E, IsClosedImmersion r ∧ r ≫ e = γ.imageι ∣_ Ω := by
  obtain ⟨him, hker_eq, _⟩ := ker_morphismRestrict_imageι_eq γ Ω
  have hle : e.ker ≤ (γ.imageι ∣_ Ω).ker := by
    rw [hker_eq, ← hfac]
    exact Scheme.Hom.le_ker_comp γt e
  let r : (γ.imageι ⁻¹ᵁ Ω).toScheme ⟶ E := IsClosedImmersion.lift e (γ.imageι ∣_ Ω) hle
  have hr_fac : r ≫ e = γ.imageι ∣_ Ω := IsClosedImmersion.lift_fac e (γ.imageι ∣_ Ω) hle
  have : IsClosedImmersion (r ≫ e) := hr_fac ▸ him
  have hr_ci : IsClosedImmersion r := IsClosedImmersion.of_comp_isClosedImmersion r e
  exact ⟨r, hr_ci, hr_fac⟩

/-- If `γ ∣_ Ω` is a closed immersion, then `toImageRestrict γ Ω` is an isomorphism. -/
public theorem isIso_toImageRestrict_of_isClosedImmersion {W Z : Scheme.{u}}
    (γ : W ⟶ Z) [QuasiCompact γ] (Ω : Z.Opens)
    [IsClosedImmersion (γ ∣_ Ω)] : IsIso (toImageRestrict γ Ω) := by
  obtain ⟨him, hker_eq, _⟩ := ker_morphismRestrict_imageι_eq γ Ω
  exact IsClosedImmersion.isIso_of_ker_eq (γ ∣_ Ω) (γ.imageι ∣_ Ω) (toImageRestrict γ Ω)
    (toImageRestrict_comp_imageιRestrict γ Ω) hker_eq.symm

/-- `γ.toImage` is scheme-theoretically dominant and topologically dense; moreover, if `γ` factors
as a closed immersion `c : W ⟶ Ω₀.toScheme` followed by an open immersion `Ω₀.ι : Ω₀.toScheme ⟶ Z`,
then `γ.toImage` is a quasi-compact, scheme-theoretically dominant, topologically dense open
immersion with range `γ.imageι ⁻¹ᵁ Ω₀`. -/
public theorem dense_and_openImmersion_toImage {W Z : Scheme.{u}}
    (γ : W ⟶ Z) [QuasiCompact γ] :
    IsSchemeTheoreticallyDominant γ.toImage ∧ Dense (Set.range γ.toImage) ∧
      (∀ (Ω₀ : Z.Opens) (c : W ⟶ Ω₀.toScheme), IsClosedImmersion c → c ≫ Ω₀.ι = γ →
        IsOpenImmersion γ.toImage ∧ QuasiCompact γ.toImage ∧
          Set.range γ.toImage = (γ.imageι ⁻¹ᵁ Ω₀ : Set γ.image)) := by
  have hdom : IsSchemeTheoreticallyDominant γ.toImage :=
    Scheme.Hom.isSchemeTheoreticallyDominant_toImage γ
  have hcomp_qc : QuasiCompact (γ.toImage ≫ γ.imageι) := by
    rw [γ.toImage_imageι]
    infer_instance
  have hqc_to : QuasiCompact γ.toImage := QuasiCompact.of_comp γ.toImage γ.imageι
  have hdense : Dense (Set.range γ.toImage) := by
    rw [dense_iff_closure_eq, ← Scheme.Hom.support_ker γ.toImage,
      @Scheme.Hom.ker_eq_bot _ _ γ.toImage hdom, Scheme.IdealSheafData.support_bot]
    rfl
  refine ⟨hdom, hdense, fun Ω₀ c hc hfac ↦ ?_⟩
  have hpre : γ ⁻¹ᵁ Ω₀ = ⊤ := eq_top_iff.mpr fun w _ ↦ by
    change γ w ∈ (Ω₀ : Set Z)
    rw [← hfac, Scheme.Hom.comp_apply]
    exact (c w).2
  have hrange_top : Set.range (𝟙 W) = Set.range (γ ⁻¹ᵁ Ω₀).ι := by
    ext w
    simp [hpre]
  let eW : W ≅ (γ ⁻¹ᵁ Ω₀).toScheme :=
    IsOpenImmersion.isoOfRangeEq (𝟙 W) (γ ⁻¹ᵁ Ω₀).ι hrange_top
  have htop : eW.hom ≫ (γ ⁻¹ᵁ Ω₀).ι = 𝟙 W :=
    IsOpenImmersion.isoOfRangeEq_hom_fac (𝟙 W) (γ ⁻¹ᵁ Ω₀).ι hrange_top
  have hrestrict : eW.hom ≫ (γ ∣_ Ω₀) = c := by
    rw [← cancel_mono Ω₀.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, htop,
      Category.id_comp, hfac]
  have hci : IsClosedImmersion (γ ∣_ Ω₀) := by
    have hcomp_ci : IsClosedImmersion (eW.hom ≫ (γ ∣_ Ω₀)) := hrestrict ▸ hc
    have hinv_ci : γ ∣_ Ω₀ = eW.inv ≫ eW.hom ≫ (γ ∣_ Ω₀) := by simp
    rw [hinv_ci]
    infer_instance
  have hiso : IsIso (toImageRestrict γ Ω₀) :=
    isIso_toImageRestrict_of_isClosedImmersion γ Ω₀
  have hcomp : γ.toImage = eW.hom ≫ toImageRestrict γ Ω₀ ≫ (γ.imageι ⁻¹ᵁ Ω₀).ι := by
    rw [← cancel_mono γ.imageι, Category.assoc, Category.assoc, γ.toImage_imageι]
    have h1 : (γ.imageι ⁻¹ᵁ Ω₀).ι ≫ γ.imageι = (γ.imageι ∣_ Ω₀) ≫ Ω₀.ι :=
      (morphismRestrict_ι γ.imageι Ω₀).symm
    rw [h1, toImageRestrict_comp_imageιRestrict_assoc, ← Category.assoc, hrestrict, hfac]
  have hop : IsOpenImmersion γ.toImage := by
    rw [hcomp]
    infer_instance
  have hrange : Set.range γ.toImage = (γ.imageι ⁻¹ᵁ Ω₀ : Set γ.image) := by
    ext x
    rw [SetLike.mem_coe]
    constructor
    · rintro ⟨w, rfl⟩
      change (γ.toImage ≫ γ.imageι) w ∈ (Ω₀ : Set Z)
      rw [γ.toImage_imageι, ← hfac, Scheme.Hom.comp_apply]
      exact (c w).2
    · intro hx
      let x' : (γ.imageι ⁻¹ᵁ Ω₀).toScheme := ⟨x, hx⟩
      let w : W := inv (eW.hom ≫ toImageRestrict γ Ω₀) x'
      refine ⟨w, ?_⟩
      have hw : (eW.hom ≫ toImageRestrict γ Ω₀) w = x' := by
        dsimp only [w]
        rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
        rfl
      change γ.toImage w = x
      rw [hcomp]
      have hw' : ((eW.hom ≫ toImageRestrict γ Ω₀) ≫ (γ.imageι ⁻¹ᵁ Ω₀).ι) w = x := by
        rw [Scheme.Hom.comp_apply, hw]
        rfl
      simpa [Category.assoc] using hw'
  exact ⟨hop, hqc_to, hrange⟩

/-- Closedness of equalizers over a separated target:
(1) for `S`-morphisms `a, b : Z ⟶ T` with `T ⟶ S` separated, `equalizer.ι a b` is a closed
immersion;
(2) if `γ : W ⟶ Z` is quasi-compact and `γ ∣_ Ω` equalizes `Ω.ι ≫ a` and
`Ω.ι ≫ b`, then `γ.imageι ∣_ Ω` also equalizes `Ω.ι ≫ a` and `Ω.ι ≫ b`. -/
public theorem isClosedImmersion_equalizer_and_imageι_comp_eq {Z T S : Scheme.{u}}
    (s : T ⟶ S) [hs : IsSeparated s] {fZ : Z ⟶ S} (a b : Z ⟶ T)
    (ha : a ≫ s = fZ) (hb : b ≫ s = fZ) :
    IsClosedImmersion
        (equalizer.ι (Over.homMk a ha : Over.mk fZ ⟶ Over.mk s)
          (Over.homMk b hb : Over.mk fZ ⟶ Over.mk s)).left ∧
      ∀ {W : Scheme.{u}} (γ : W ⟶ Z) [QuasiCompact γ] (Ω : Z.Opens),
        (γ ∣_ Ω) ≫ Ω.ι ≫ a = (γ ∣_ Ω) ≫ Ω.ι ≫ b →
          (γ.imageι ∣_ Ω) ≫ Ω.ι ≫ a = (γ.imageι ∣_ Ω) ≫ Ω.ι ≫ b := by
  have : IsSeparated (Over.mk s).hom := hs
  refine ⟨isClosedImmersion_equalizer_ι_left _ _, fun {W} γ _ Ω heq ↦ ?_⟩
  obtain ⟨_, _, hdom⟩ := ker_morphismRestrict_imageι_eq γ Ω
  refine TauCeti.ext_of_isSchemeTheoreticallyDominant (toImageRestrict γ Ω) s ?_ ?_
  · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, ha, hb]
  · rw [toImageRestrict_comp_imageιRestrict_assoc, toImageRestrict_comp_imageιRestrict_assoc, heq]

/-- A proper morphism `ψ : Y' ⟶ P` that lands in an open subscheme `Q : P.Opens` and restricts to a
closed immersion `ψ_Q : Y' ⟶ Q.toScheme` is globally a closed immersion. -/
public theorem isClosedImmersion_of_isProper_of_open_isClosedImmersion {Y' P : Scheme.{u}}
    (ψ : Y' ⟶ P) [IsProper ψ] (Q : P.Opens) (ψ_Q : Y' ⟶ Q.toScheme)
    [IsClosedImmersion ψ_Q] (hfac : ψ_Q ≫ Q.ι = ψ) : IsClosedImmersion ψ := by
  let U₂ : P.Opens := ⟨(Set.range ψ)ᶜ, ψ.isClosedMap.isClosed_range.isOpen_compl⟩
  let pair : Bool → P.Opens
    | false => U₂
    | true => Q
  have hcov : TopologicalSpace.IsOpenCover pair := eq_top_iff.mpr fun p _ ↦ by
    by_cases hp : p ∈ Set.range ψ
    · obtain ⟨y, rfl⟩ := hp
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨true, ?_⟩
      rw [← hfac, Scheme.Hom.comp_apply]
      exact (ψ_Q y).2
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨false, hp⟩
  let 𝒰 : P.OpenCover := Scheme.openCoverOfIsOpenCover P pair hcov
  refine IsZariskiLocalAtTarget.of_openCover 𝒰 fun b ↦ ?_
  have hpb : (isPullback_morphismRestrict ψ (pair b)).flip.isoPullback.inv ≫
      (ψ ∣_ pair b) = pullback.snd ψ (pair b).ι := by
    rw [Iso.inv_comp_eq, IsPullback.isoPullback_hom_snd]
  change IsClosedImmersion (pullback.snd ψ (pair b).ι)
  rw [← hpb]
  have hres : IsClosedImmersion (ψ ∣_ pair b) := by
    cases b
    · have hemp : IsEmpty ↥(ψ ⁻¹ᵁ pair false) := ⟨fun ⟨y, hy⟩ ↦ hy ⟨y, rfl⟩⟩
      exact @IsClosedImmersion.instOfIsEmptyCarrierCarrierCommRingCat _ _ hemp _
    · have hpre : ψ ⁻¹ᵁ Q = ⊤ := eq_top_iff.mpr fun y _ ↦ by
        change ψ y ∈ (Q : Set P)
        rw [← hfac, Scheme.Hom.comp_apply]
        exact (ψ_Q y).2
      have hrange_top : Set.range (𝟙 Y') = Set.range (ψ ⁻¹ᵁ Q).ι := by
        ext y
        simp [hpre]
      let e : Y' ≅ (ψ ⁻¹ᵁ Q).toScheme :=
        IsOpenImmersion.isoOfRangeEq (𝟙 Y') (ψ ⁻¹ᵁ Q).ι hrange_top
      have htop : e.hom ≫ (ψ ⁻¹ᵁ Q).ι = 𝟙 Y' :=
        IsOpenImmersion.isoOfRangeEq_hom_fac (𝟙 Y') (ψ ⁻¹ᵁ Q).ι hrange_top
      have hcomp : e.inv ≫ ψ_Q = ψ ∣_ Q := by
        rw [← cancel_mono Q.ι, Category.assoc, morphismRestrict_ι, hfac, Iso.inv_comp_eq,
          ← Category.assoc, htop, Category.id_comp]
      change IsClosedImmersion (ψ ∣_ Q)
      rw [← hcomp]
      infer_instance
  infer_instance

end ImageRestriction

/-! ### Main theorems: Chow's Lemma -/

section MainTheorems

private lemma dense_iInf_of_isOpen {X : Type*} [TopologicalSpace X] {n : ℕ}
    (V : Fin n → TopologicalSpace.Opens X) (hV : ∀ k, Dense (V k : Set X)) :
    Dense ((⨅ k, V k : TopologicalSpace.Opens X) : Set X) := by
  induction n with
  | zero => simp [dense_univ]
  | succ n ih =>
    have h1 : (⨅ k : Fin (n + 1), V k : TopologicalSpace.Opens X) =
        (⨅ k : Fin n, V k.castSucc) ⊓ V (Fin.last n) := by
      ext x
      simp only [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_iInf,
        Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro hx
        exact ⟨fun k ↦ hx k.castSucc, hx (Fin.last n)⟩
      · rintro ⟨hhead, hlast⟩ k
        refine Fin.lastCases hlast (fun k' ↦ hhead k') k
    rw [h1, TopologicalSpace.Opens.coe_inf]
    exact (ih (fun k ↦ V k.castSucc) (fun k ↦ hV k.castSucc)).inter_of_isOpen_left
      (hV (Fin.last n)) (⨅ k : Fin n, V k.castSucc).isOpen

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem chow_lemma_separated_nonempty_factorization {A : Type u} [CommRing A]
    [IsNoetherianRing A] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A))
    [IsSeparated f] [QuasiCompact f] [LocallyOfFiniteType f] :
    ∃ (Y' P : Scheme.{u}) (f' : Y' ⟶ Spec (.of A)) (π : Y' ⟶ Y) (W : Y.Opens)
      (p_P : P ⟶ Spec (.of A)) (ψ : Y' ⟶ P) (Q : P.Opens) (ψ_Q : Y' ⟶ Q.toScheme),
      IsProjective p_P ∧
        IsProper π ∧
        IsImmersion ψ ∧
        QuasiCompact ψ ∧
        IsClosedImmersion ψ_Q ∧
        ψ_Q ≫ Q.ι = ψ ∧
        π ≫ f = f' ∧
        ψ ≫ p_P = f' ∧
        Dense (W : Set Y) ∧
        Dense ((π ⁻¹ᵁ W : Y'.Opens) : Set Y') ∧
        IsIso (π ∣_ W) := by
  have hnoethY : IsNoetherian Y := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType f
  have hcov_all : ⋃ U : Y.affineOpens, (U : Set Y) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    obtain ⟨_, ⟨U, hU, rfl⟩, hyU, _⟩ :=
      (Scheme.isBasis_affineOpens Y).exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hyU⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun U : Y.affineOpens ↦ (U : Set Y)) (fun U ↦ U.1.isOpen) hcov_all.ge
  let n : ℕ := s.card
  let eFin : Fin n ≃ s := s.equivFin.symm
  let U : Fin n → Y.Opens := fun k ↦ (eFin k).1.1
  have hU_aff : ∀ k, IsAffineOpen (U k) := fun k ↦ (eFin k).1.2
  have hU_cov : ⨆ k, U k = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    have hy : y ∈ ⋃ U ∈ s, (U : Set Y) := hs (Set.mem_univ y)
    simp only [Set.mem_iUnion, exists_prop] at hy
    obtain ⟨U₀, hU₀s, hyU₀⟩ := hy
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨s.equivFin ⟨U₀, hU₀s⟩, ?_⟩
    change y ∈ ((eFin (s.equivFin ⟨U₀, hU₀s⟩)).1.1 : Set Y)
    simp [eFin, hyU₀]
  have hchart : ∀ k, ∃ (m : ℕ) (_ : 1 ≤ m)
      (c : (U k).toScheme ⟶ (coordBasicOpen A (Fin (m + 1)) 0).toScheme)
      (σ : Spec (.of A) ⟶ coordProjectiveSpace A (Fin (m + 1))),
      IsClosedImmersion c ∧
        c ≫ (coordBasicOpen A (Fin (m + 1)) 0).ι ≫
          coordProjectiveSpaceToSpec A (Fin (m + 1)) = (U k).ι ≫ f ∧
        IsImmersion (c ≫ (coordBasicOpen A (Fin (m + 1)) 0).ι) ∧
        QuasiCompact (c ≫ (coordBasicOpen A (Fin (m + 1)) 0).ι) ∧
        σ ≫ coordProjectiveSpaceToSpec A (Fin (m + 1)) = 𝟙 (Spec (.of A)) ∧
        σ ⁻¹' (coordBasicOpen A (Fin (m + 1)) 0 : Set (coordProjectiveSpace A (Fin (m + 1)))) =
          ∅ := fun k ↦ by
    have : IsAffine (U k).toScheme := hU_aff k
    exact exists_isClosedImmersion_coordBasicOpen_and_section ((U k).ι ≫ f)
  choose m hm c σ hc hc_fac hi_imm hi_qc hσ_sec hσ_disj using hchart
  let P_k : Fin n → Scheme.{u} := fun k ↦ coordProjectiveSpace A (Fin (m k + 1))
  let p_k : ∀ k, P_k k ⟶ Spec (.of A) := fun k ↦ coordProjectiveSpaceToSpec A (Fin (m k + 1))
  let O_k : ∀ k, (P_k k).Opens := fun k ↦ coordBasicOpen A (Fin (m k + 1)) 0
  let i_k : ∀ k, (U k).toScheme ⟶ P_k k := fun k ↦ c k ≫ (O_k k).ι
  have hp_k_proj : ∀ k, IsProjective (p_k k) := fun k ↦ by
    dsimp only [P_k, p_k, coordProjectiveSpace, coordProjectiveSpaceToSpec]
    exact (isProjective_iff_exists_proj_mvPolynomial _).mpr
      ⟨m k, 𝟙 _, inferInstance, Category.id_comp _⟩
  have hglue : ∀ k,
      let Vcompl : Y.Opens := ⟨(closure (U k : Set Y))ᶜ, isClosed_closure.isOpen_compl⟩
      let V : Y.Opens := U k ⊔ Vcompl
      Dense (V : Set Y) ∧ Disjoint (U k) Vcompl ∧
        ∃! g : V.toScheme ⟶ P_k k,
          g ≫ p_k k = V.ι ≫ f ∧
          Y.homOfLE (le_sup_left : U k ≤ V) ≫ g = i_k k ∧
          Y.homOfLE (le_sup_right : Vcompl ≤ V) ≫ g = Vcompl.ι ≫ f ≫ σ k ∧
          (g ⁻¹ᵁ O_k k : V.toScheme.Opens) = V.ι ⁻¹ᵁ U k := fun k ↦ by
    refine existsUnique_morphism_of_dense_open_compl_gluing f (U k) (p_k k) (O_k k) (i_k k)
      (hc_fac k) ?_ (σ k) (hσ_sec k) (hσ_disj k)
    rintro _ ⟨x, rfl⟩
    exact (c k x).2
  let V_k : Fin n → Y.Opens := fun k ↦
    U k ⊔ ⟨(closure (U k : Set Y))ᶜ, isClosed_closure.isOpen_compl⟩
  have hV_dense : ∀ k, Dense (V_k k : Set Y) := fun k ↦ (hglue k).1
  let g_k : ∀ k, (V_k k).toScheme ⟶ P_k k := fun k ↦ (hglue k).2.2.choose
  have hg_k_over : ∀ k, g_k k ≫ p_k k = (V_k k).ι ≫ f :=
    fun k ↦ (hglue k).2.2.choose_spec.1.1
  have hg_k_U : ∀ k, Y.homOfLE (le_sup_left : U k ≤ V_k k) ≫ g_k k = i_k k :=
    fun k ↦ (hglue k).2.2.choose_spec.1.2.1
  have hg_k_pre : ∀ k, (g_k k ⁻¹ᵁ O_k k : (V_k k).toScheme.Opens) = (V_k k).ι ⁻¹ᵁ U k :=
    fun k ↦ (hglue k).2.2.choose_spec.1.2.2.2
  let W : Y.Opens := ⨅ k, V_k k
  have hW_dense : Dense (W : Set Y) := dense_iInf_of_isOpen V_k hV_dense
  let P : Scheme.{u} := finFiberProd (Spec (.of A)) n P_k p_k
  let p_P : P ⟶ Spec (.of A) := finFiberProdToBase (Spec (.of A)) n P_k p_k
  let pr_P : ∀ k, P ⟶ P_k k := finFiberProdProj (Spec (.of A)) n P_k p_k
  obtain ⟨hp_P_proj, hp_P_proper, hp_P_sep, hp_P_qc, hp_P_lft, hp_P_noeth⟩ :=
    isProjective_and_isNoetherian_finFiberProd n P_k p_k hp_k_proj
  have hP_noeth : IsNoetherian P := hp_P_noeth inferInstance
  let g_kW : ∀ k, W.toScheme ⟶ P_k k := fun k ↦ Y.homOfLE (iInf_le V_k k) ≫ g_k k
  have hg_kW_over : ∀ k, g_kW k ≫ p_k k = W.ι ≫ f := fun k ↦ by
    dsimp only [g_kW]; rw [Category.assoc, hg_k_over k, Scheme.homOfLE_ι_assoc]
  let g : W.toScheme ⟶ P := finFiberProdLift (Spec (.of A)) n P_k p_k (W.ι ≫ f) g_kW hg_kW_over
  have hg_over : g ≫ p_P = W.ι ≫ f :=
    finFiberProdLift_toBase (Spec (.of A)) n P_k p_k (W.ι ≫ f) g_kW hg_kW_over
  have hg_proj : ∀ k, g ≫ pr_P k = g_kW k :=
    fun k ↦ finFiberProdLift_proj (Spec (.of A)) n P_k p_k (W.ι ≫ f) g_kW hg_kW_over k
  let Z : Scheme.{u} := pullback f p_P
  let pr₁ : Z ⟶ Y := pullback.fst f p_P
  let pr₂ : Z ⟶ P := pullback.snd f p_P
  let γ : W.toScheme ⟶ Z := pullback.lift W.ι g hg_over.symm
  have hγ_fst : γ ≫ pr₁ = W.ι := pullback.lift_fst _ _ _
  have hγ_snd : γ ≫ pr₂ = g := pullback.lift_snd _ _ _
  let Ω₀ : Z.Opens := pr₁ ⁻¹ᵁ W
  let c₀ : W.toScheme ⟶ Ω₀.toScheme :=
    g.graphOver p_P ≫ (pullback.congrHom hg_over rfl).hom ≫ (openPullbackFstIso f p_P W).hom
  have hγ_fac : γ = c₀ ≫ Ω₀.ι := by
    dsimp only [c₀]
    rw [Category.assoc, Category.assoc, openPullbackFstIso_hom_ι]
    apply pullback.hom_ext <;> simp [γ]
  have hgraph_ci : IsClosedImmersion (g.graphOver p_P) :=
    @Scheme.Hom.instIsClosedImmersionGraphOver _ _ _ g p_P hp_P_sep
  have hc₀ : IsClosedImmersion c₀ := inferInstance
  have hγ_qc : QuasiCompact γ := by
    have : QuasiCompact Ω₀.ι := inferInstance; rw [hγ_fac]; infer_instance
  let Y' : Scheme.{u} := γ.image
  let j' : W.toScheme ⟶ Y' := γ.toImage
  let i_Y' : Y' ⟶ Z := γ.imageι
  let π : Y' ⟶ Y := i_Y' ≫ pr₁
  let ψ : Y' ⟶ P := i_Y' ≫ pr₂
  let f' : Y' ⟶ Spec (.of A) := π ≫ f
  have hψ_over : ψ ≫ p_P = f' := by
    dsimp only [ψ, f', π]; rw [Category.assoc, Category.assoc, ← pullback.condition]
  have hπ_proper : IsProper π := by
    have : IsProper pr₁ :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback f p_P).flip hp_P_proper
    infer_instance
  obtain ⟨_, _, hj'_op⟩ := dense_and_openImmersion_toImage γ
  obtain ⟨hj'_open, hj'_qc, hj'_range⟩ := hj'_op Ω₀ c₀ hc₀ hγ_fac.symm
  have hj'_dense : Dense (Set.range j') := (dense_and_openImmersion_toImage γ).2.1
  have hpre_W : Set.range j' = Set.range (π ⁻¹ᵁ W).ι := by
    rw [hj'_range, Scheme.Opens.range_ι]
    rfl
  have hW_dense' : Dense ((π ⁻¹ᵁ W : Y'.Opens) : Set Y') := by
    rw [← Scheme.Opens.range_ι, ← hpre_W]
    exact hj'_dense
  have hπ_iso : IsIso (π ∣_ W) := by
    have hcomp_W : j' ≫ π = W.ι := by
      dsimp only [π, j']; rw [← Category.assoc, γ.toImage_imageι, hγ_fst]
    let eW : W.toScheme ≅ (π ⁻¹ᵁ W).toScheme :=
      IsOpenImmersion.isoOfRangeEq j' (π ⁻¹ᵁ W).ι hpre_W
    have heW_inv : eW.hom ≫ (π ⁻¹ᵁ W).ι = j' :=
      IsOpenImmersion.isoOfRangeEq_hom_fac j' (π ⁻¹ᵁ W).ι hpre_W
    have hinv : eW.hom ≫ (π ∣_ W) = 𝟙 W.toScheme := by
      rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, heW_inv,
        hcomp_W, Category.id_comp]
    have heq : (π ∣_ W) = eW.inv := by
      rw [← Category.comp_id eW.inv, Iso.eq_inv_comp]
      exact hinv
    rw [heq]; infer_instance
  let Q_k : Fin n → P.Opens := fun k ↦ pr_P k ⁻¹ᵁ O_k k
  have hpre_sub₁ : ∀ k, π ⁻¹ᵁ U k ≤ ψ ⁻¹ᵁ Q_k k := fun k ↦ by
    let Ω : Z.Opens := pr₁ ⁻¹ᵁ U k
    let a_k : Ω.toScheme ⟶ P_k k := (pr₁ ∣_ U k) ≫ i_k k
    let b_k : Ω.toScheme ⟶ P_k k := Ω.ι ≫ pr₂ ≫ pr_P k
    have hp_k_sep : IsSeparated (p_k k) := by
      have : IsProjective (p_k k) := hp_k_proj k
      infer_instance
    have ha_over : a_k ≫ p_k k = Ω.ι ≫ pr₁ ≫ f := by
      dsimp only [a_k, i_k]
      rw [Category.assoc, Category.assoc, hc_fac k, morphismRestrict_ι_assoc]
    have hb_over : b_k ≫ p_k k = Ω.ι ≫ pr₁ ≫ f := by
      dsimp only [b_k]
      rw [Category.assoc, Category.assoc, finFiberProdProj_comp, pullback.condition]
    have hγ_eq : (γ ∣_ Ω) ≫ a_k = (γ ∣_ Ω) ≫ b_k := by
      let ιU : (γ ⁻¹ᵁ Ω).toScheme ⟶ (U k).toScheme := (γ ∣_ Ω) ≫ (pr₁ ∣_ U k)
      have hιU_ι : ιU ≫ (U k).ι = (γ ⁻¹ᵁ Ω).ι ≫ W.ι := by
        dsimp only [ιU]
        rw [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc, hγ_fst]
      have hιU_V : ιU ≫ Y.homOfLE (le_sup_left : U k ≤ V_k k) =
          (γ ⁻¹ᵁ Ω).ι ≫ Y.homOfLE (iInf_le V_k k) := by
        rw [← cancel_mono (V_k k).ι, Category.assoc, Scheme.homOfLE_ι]
        conv_rhs => rw [Category.assoc, Scheme.homOfLE_ι]
        exact hιU_ι
      calc (γ ∣_ Ω) ≫ a_k
          = ιU ≫ i_k k := by dsimp only [a_k, ιU]; rw [Category.assoc]
        _ = ιU ≫ Y.homOfLE (le_sup_left : U k ≤ V_k k) ≫ g_k k := by rw [hg_k_U k]
        _ = (γ ⁻¹ᵁ Ω).ι ≫ g_kW k := by
            rw [← Category.assoc, hιU_V, Category.assoc]
        _ = (γ ⁻¹ᵁ Ω).ι ≫ g ≫ pr_P k := by rw [hg_proj k]
        _ = (γ ∣_ Ω) ≫ b_k := by
            dsimp only [b_k]
            rw [← hγ_snd, ← Category.assoc, morphismRestrict_ι_assoc, Category.assoc,
              Category.assoc]
    have hi_eq : (i_Y' ∣_ Ω) ≫ a_k = (i_Y' ∣_ Ω) ≫ b_k := by
      obtain ⟨_, _, hdom⟩ := ker_morphismRestrict_imageι_eq γ Ω
      refine TauCeti.ext_of_isSchemeTheoreticallyDominant (toImageRestrict γ Ω) (p_k k) ?_ ?_
      · rw [Category.assoc, Category.assoc]
        change (i_Y' ∣_ Ω) ≫ a_k ≫ p_k k = (i_Y' ∣_ Ω) ≫ b_k ≫ p_k k
        rw [ha_over, hb_over]
      · rw [toImageRestrict_comp_imageιRestrict_assoc, toImageRestrict_comp_imageιRestrict_assoc,
          hγ_eq]
    intro y' hy'
    have hyΩ : y' ∈ i_Y' ⁻¹ᵁ Ω := hy'
    let y'_Ω : (i_Y' ⁻¹ᵁ Ω).toScheme := ⟨y', hyΩ⟩
    have hpt : ((i_Y' ∣_ Ω) ≫ a_k) y'_Ω = ((i_Y' ∣_ Ω) ≫ b_k) y'_Ω :=
      congrArg (fun φ : (i_Y' ⁻¹ᵁ Ω).toScheme ⟶ P_k k ↦ φ y'_Ω) hi_eq
    have hmem : ((i_Y' ∣_ Ω) ≫ b_k) y'_Ω ∈ (O_k k : Set (P_k k)) := by
      rw [← hpt]
      exact (c k ((pr₁ ∣_ U k) ((i_Y' ∣_ Ω) y'_Ω))).2
    have hbeq : ((i_Y' ∣_ Ω) ≫ b_k) y'_Ω = pr_P k (ψ y') := by
      dsimp only [b_k, ψ]
      rw [morphismRestrict_ι_assoc]
      rfl
    rwa [hbeq] at hmem
  have hpre_sub₂_and_ci : ∀ k, ψ ⁻¹ᵁ Q_k k ≤ π ⁻¹ᵁ U k ∧ IsClosedImmersion (ψ ∣_ Q_k k) :=
    fun k ↦ by
      let Ω' : Z.Opens := pr₂ ⁻¹ᵁ Q_k k
      let pr_O : (Q_k k).toScheme ⟶ (O_k k).toScheme := pr_P k ∣_ O_k k
      let F_k : Scheme.{u} := pullback (c k) pr_O
      let q₁ : F_k ⟶ (U k).toScheme := pullback.fst (c k) pr_O
      let q₂ : F_k ⟶ (Q_k k).toScheme := pullback.snd (c k) pr_O
      have hck_ci : IsClosedImmersion (c k) := hc k
      have hq₂_ci : IsClosedImmersion q₂ := MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback (c k) pr_O) hck_ci
      let p_Q : (Q_k k).toScheme ⟶ Spec (.of A) := (Q_k k).ι ≫ p_P
      have hq_over : (q₁ ≫ (U k).ι) ≫ f = q₂ ≫ p_Q := by
        calc (q₁ ≫ (U k).ι) ≫ f
            = q₁ ≫ c k ≫ (O_k k).ι ≫ p_k k := by rw [Category.assoc, hc_fac k]
          _ = (q₁ ≫ c k) ≫ (O_k k).ι ≫ p_k k := by simp only [Category.assoc]
          _ = (q₂ ≫ pr_O) ≫ (O_k k).ι ≫ p_k k := by rw [pullback.condition]
          _ = q₂ ≫ ((pr_O ≫ (O_k k).ι) ≫ p_k k) := by simp only [Category.assoc]
          _ = q₂ ≫ ((Q_k k).ι ≫ pr_P k ≫ p_k k) := by
              rw [morphismRestrict_ι, Category.assoc]
          _ = q₂ ≫ p_Q := by rw [finFiberProdProj_comp]
      let eΩ' := openPullbackSndIso f p_P (Q_k k)
      let h_pb : F_k ⟶ pullback f p_Q := pullback.lift (q₁ ≫ (U k).ι) q₂ hq_over
      have hh_pb_ci : IsClosedImmersion h_pb := by
        let pbMap : pullback f (q₂ ≫ p_Q) ⟶ pullback f p_Q :=
          pullback.map f (q₂ ≫ p_Q) f p_Q (𝟙 Y) q₂ (𝟙 (Spec (.of A))) (by simp) (by simp)
        have hpb_q₂ : IsPullback (pullback.snd f (q₂ ≫ p_Q)) pbMap q₂ (pullback.snd f p_Q) := by
          refine IsPullback.of_bot ?_ (by simp [pbMap]) (IsPullback.of_hasPullback f p_Q).flip
          simpa [pbMap] using (IsPullback.of_hasPullback f (q₂ ≫ p_Q)).flip
        have hpbMap_ci : IsClosedImmersion pbMap := MorphismProperty.of_isPullback hpb_q₂ hq₂_ci
        have hh_eq : h_pb = (q₁ ≫ (U k).ι).graphOver f ≫ (pullback.congrHom hq_over rfl).hom ≫
            (pullbackSymmetry (q₂ ≫ p_Q) f).hom ≫ pbMap := by
          apply pullback.hom_ext
          · simp [h_pb, pbMap, Scheme.Hom.graphOver_snd]
          · simp [h_pb, pbMap]
        rw [hh_eq]
        infer_instance
      let h_k : F_k ⟶ Ω'.toScheme := h_pb ≫ eΩ'.hom
      have hh_ci : IsClosedImmersion h_k := inferInstance
      have hh_fst : h_k ≫ Ω'.ι ≫ pr₁ = q₁ ≫ (U k).ι := by
        dsimp only [h_k, h_pb]; rw [Category.assoc, openPullbackSndIso_hom_fst, pullback.lift_fst]
      have hh_snd : h_k ≫ (pr₂ ∣_ Q_k k) = q₂ := by
        dsimp only [h_k, h_pb]
        rw [Category.assoc, openPullbackSndIso_hom_restrict, pullback.lift_snd]
      have hsub_W : γ ⁻¹ᵁ Ω' ≤ W.ι ⁻¹ᵁ U k := by
        intro w hw
        have hwg : g w ∈ (Q_k k : Set P) := by
          change pr₂ (γ w) ∈ (Q_k k : Set P) at hw; rwa [← Scheme.Hom.comp_apply, hγ_snd] at hw
        have hwO : g_k k (Y.homOfLE (iInf_le V_k k) w) ∈ (O_k k : Set (P_k k)) := by
          change pr_P k (g w) ∈ (O_k k : Set (P_k k)) at hwg
          rwa [← Scheme.Hom.comp_apply, hg_proj k] at hwg
        have hw_pre : Y.homOfLE (iInf_le V_k k) w ∈ (g_k k ⁻¹ᵁ O_k k : (V_k k).toScheme.Opens) :=
          hwO
        rw [hg_k_pre k] at hw_pre
        change (V_k k).ι (Y.homOfLE (iInf_le V_k k) w) ∈ (U k : Set Y) at hw_pre
        rwa [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι] at hw_pre
      let u_pre : (γ ⁻¹ᵁ Ω').toScheme ⟶ (U k).toScheme :=
        W.toScheme.homOfLE hsub_W ≫ (W.ι ∣_ U k)
      let q_pre : (γ ⁻¹ᵁ Ω').toScheme ⟶ (Q_k k).toScheme := (γ ∣_ Ω') ≫ (pr₂ ∣_ Q_k k)
      have hu_ι : u_pre ≫ (U k).ι = (γ ⁻¹ᵁ Ω').ι ≫ W.ι := by
        dsimp only [u_pre]; rw [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
      have hq_ι : q_pre ≫ (Q_k k).ι = (γ ⁻¹ᵁ Ω').ι ≫ g := by
        dsimp only [q_pre]
        rw [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc, hγ_snd]
      have huq_cond : u_pre ≫ c k = q_pre ≫ pr_O := by
        rw [← cancel_mono (O_k k).ι, Category.assoc, Category.assoc]
        have hu_V : u_pre ≫ Y.homOfLE (le_sup_left : U k ≤ V_k k) =
            (γ ⁻¹ᵁ Ω').ι ≫ Y.homOfLE (iInf_le V_k k) := by
          rw [← cancel_mono (V_k k).ι, Category.assoc, Category.assoc, Category.assoc,
            Scheme.homOfLE_ι, Scheme.homOfLE_ι]
          exact hu_ι
        calc u_pre ≫ c k ≫ (O_k k).ι
            = u_pre ≫ i_k k := rfl
          _ = u_pre ≫ Y.homOfLE (le_sup_left : U k ≤ V_k k) ≫ g_k k := by rw [hg_k_U k]
          _ = (γ ⁻¹ᵁ Ω').ι ≫ g_kW k := by rw [← Category.assoc, hu_V, Category.assoc]
          _ = (γ ⁻¹ᵁ Ω').ι ≫ g ≫ pr_P k := by rw [hg_proj k]
          _ = (q_pre ≫ (Q_k k).ι) ≫ pr_P k := by rw [hq_ι, Category.assoc]
          _ = q_pre ≫ pr_O ≫ (O_k k).ι := by rw [Category.assoc, morphismRestrict_ι]
      let γt : (γ ⁻¹ᵁ Ω').toScheme ⟶ F_k := pullback.lift u_pre q_pre huq_cond
      have hfac : γt ≫ h_k = γ ∣_ Ω' := by
        rw [← cancel_mono Ω'.ι]
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, hh_fst, ← Category.assoc, pullback.lift_fst, hu_ι,
            Category.assoc, morphismRestrict_ι_assoc, hγ_fst]
        · calc (γt ≫ h_k) ≫ Ω'.ι ≫ pr₂
              = γt ≫ h_k ≫ (pr₂ ∣_ Q_k k) ≫ (Q_k k).ι := by
                rw [Category.assoc, morphismRestrict_ι]
            _ = (γt ≫ q₂) ≫ (Q_k k).ι := by rw [← Category.assoc h_k, hh_snd, ← Category.assoc]
            _ = (γ ⁻¹ᵁ Ω').ι ≫ g := by rw [pullback.lift_snd, hq_ι]
            _ = (γ ∣_ Ω') ≫ Ω'.ι ≫ pr₂ := by rw [morphismRestrict_ι_assoc, hγ_snd]
      obtain ⟨r_k, hr_ci, hr_fac⟩ :=
        exists_isClosedImmersion_lift_morphismRestrict_imageι γ Ω' h_k γt hfac
      have hsub₂ : ψ ⁻¹ᵁ Q_k k ≤ π ⁻¹ᵁ U k := by
        intro y' hy'
        have hyΩ' : y' ∈ i_Y' ⁻¹ᵁ Ω' := hy'
        let y'_Q : (i_Y' ⁻¹ᵁ Ω').toScheme := ⟨y', hyΩ'⟩
        have hπ_eq : π y' = (U k).ι (q₁ (r_k y'_Q)) := by
          have h1 : (r_k ≫ h_k ≫ Ω'.ι ≫ pr₁) y'_Q = (q₁ (r_k y'_Q)).1 := by rw [hh_fst]; rfl
          have h2 : (r_k ≫ h_k ≫ Ω'.ι ≫ pr₁) y'_Q = π y' := by
            rw [← Category.assoc, ← Category.assoc, hr_fac, Category.assoc,
              morphismRestrict_ι_assoc]
            rfl
          exact h2.symm.trans h1
        change π y' ∈ (U k : Set Y); rw [hπ_eq]; exact (q₁ (r_k y'_Q)).2
      have hψ_ci : IsClosedImmersion (ψ ∣_ Q_k k) := by
        have hpre_eq' : ψ ⁻¹ᵁ Q_k k = i_Y' ⁻¹ᵁ Ω' := Scheme.Hom.comp_preimage i_Y' pr₂ (Q_k k)
        let e_pre : (ψ ⁻¹ᵁ Q_k k).toScheme ≅ (i_Y' ⁻¹ᵁ Ω').toScheme :=
          IsOpenImmersion.isoOfRangeEq (ψ ⁻¹ᵁ Q_k k).ι (i_Y' ⁻¹ᵁ Ω').ι (by rw [hpre_eq'])
        have he_pre_fac : e_pre.hom ≫ (i_Y' ⁻¹ᵁ Ω').ι = (ψ ⁻¹ᵁ Q_k k).ι :=
          IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
        have hfac_k : (ψ ∣_ Q_k k) = e_pre.hom ≫ r_k ≫ q₂ := by
          rw [← cancel_mono (Q_k k).ι]
          calc (ψ ∣_ Q_k k) ≫ (Q_k k).ι
              = (ψ ⁻¹ᵁ Q_k k).ι ≫ ψ := morphismRestrict_ι ψ (Q_k k)
            _ = e_pre.hom ≫ (i_Y' ⁻¹ᵁ Ω').ι ≫ i_Y' ≫ pr₂ := by
                rw [← he_pre_fac, Category.assoc]
            _ = e_pre.hom ≫ (i_Y' ∣_ Ω') ≫ Ω'.ι ≫ pr₂ := by rw [morphismRestrict_ι_assoc]
            _ = e_pre.hom ≫ (r_k ≫ h_k) ≫ Ω'.ι ≫ pr₂ := by rw [hr_fac]
            _ = e_pre.hom ≫ r_k ≫ (h_k ≫ (pr₂ ∣_ Q_k k)) ≫ (Q_k k).ι := by
                rw [Category.assoc, Category.assoc, Category.assoc, morphismRestrict_ι]; rfl
            _ = (e_pre.hom ≫ r_k ≫ q₂) ≫ (Q_k k).ι := by rw [hh_snd]; simp only [Category.assoc]
        rw [hfac_k]
        infer_instance
      exact ⟨hsub₂, hψ_ci⟩
  have hpre_eq : ∀ k, π ⁻¹ᵁ U k = ψ ⁻¹ᵁ Q_k k :=
    fun k ↦ le_antisymm (hpre_sub₁ k) (hpre_sub₂_and_ci k).1
  let Q : P.Opens := ⨆ k, Q_k k
  have hψ_pre : ψ ⁻¹ᵁ Q = ⊤ := eq_top_iff.mpr fun y' _ ↦ by
    have hyU : π y' ∈ (⨆ k, U k : Y.Opens) := by rw [hU_cov]; trivial
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hyU
    have hyQ : y' ∈ ψ ⁻¹ᵁ Q_k k := by rw [← hpre_eq k]; exact hk
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hyQ⟩
  let ψ_Q : Y' ⟶ Q.toScheme := IsOpenImmersion.lift Q.ι ψ (by
    rintro _ ⟨y', rfl⟩
    rw [Scheme.Opens.range_ι]
    have hy : y' ∈ ψ ⁻¹ᵁ Q := by rw [hψ_pre]; trivial
    exact hy)
  have hψ_Q_fac : ψ_Q ≫ Q.ι = ψ := IsOpenImmersion.lift_fac Q.ι ψ _
  have hψ_Q_ci : IsClosedImmersion ψ_Q := by
    let covQ : Fin n → Q.toScheme.Opens := fun k ↦ Q.ι ⁻¹ᵁ Q_k k
    have hcovQ : TopologicalSpace.IsOpenCover covQ := eq_top_iff.mpr fun q _ ↦ by
      obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp (q.2 : Q.ι q ∈ Q)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hk⟩
    let 𝒰Q : Q.toScheme.OpenCover := Scheme.openCoverOfIsOpenCover Q.toScheme covQ hcovQ
    refine IsZariskiLocalAtTarget.of_openCover 𝒰Q fun k ↦ ?_
    have hpb : (isPullback_morphismRestrict ψ_Q (covQ k)).flip.isoPullback.inv ≫
        (ψ_Q ∣_ covQ k) = pullback.snd ψ_Q (covQ k).ι := by
      rw [Iso.inv_comp_eq, IsPullback.isoPullback_hom_snd]
    change IsClosedImmersion (pullback.snd ψ_Q (covQ k).ι)
    rw [← hpb]
    have hres_k : IsClosedImmersion (ψ_Q ∣_ covQ k) := by
      have hrQ : Set.range ((covQ k).ι ≫ Q.ι) = Set.range (Q_k k).ι := by
        ext p; constructor
        · rintro ⟨⟨⟨q, _⟩, hqk⟩, rfl⟩; exact ⟨⟨q, hqk⟩, rfl⟩
        · rintro ⟨⟨p', hp'k⟩, rfl⟩
          exact ⟨⟨⟨p', TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hp'k⟩⟩, hp'k⟩, rfl⟩
      let eQk : (covQ k).toScheme ≅ (Q_k k).toScheme :=
        IsOpenImmersion.isoOfRangeEq ((covQ k).ι ≫ Q.ι) (Q_k k).ι hrQ
      have heQk_fac : eQk.hom ≫ (Q_k k).ι = (covQ k).ι ≫ Q.ι :=
        IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrQ
      have hpreQ : ψ_Q ⁻¹ᵁ covQ k = ψ ⁻¹ᵁ Q_k k := by rw [← Scheme.Hom.comp_preimage, hψ_Q_fac]
      let eY'k : (ψ_Q ⁻¹ᵁ covQ k).toScheme ≅ (ψ ⁻¹ᵁ Q_k k).toScheme :=
        IsOpenImmersion.isoOfRangeEq (ψ_Q ⁻¹ᵁ covQ k).ι (ψ ⁻¹ᵁ Q_k k).ι (by rw [hpreQ])
      have heY'k_fac : eY'k.hom ≫ (ψ ⁻¹ᵁ Q_k k).ι = (ψ_Q ⁻¹ᵁ covQ k).ι :=
        IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
      have hcomm : (ψ_Q ∣_ covQ k) ≫ eQk.hom = eY'k.hom ≫ (ψ ∣_ Q_k k) := by
        rw [← cancel_mono (Q_k k).ι]
        calc (ψ_Q ∣_ covQ k) ≫ eQk.hom ≫ (Q_k k).ι
            = (ψ_Q ∣_ covQ k) ≫ (covQ k).ι ≫ Q.ι := by rw [heQk_fac]
          _ = (ψ_Q ⁻¹ᵁ covQ k).ι ≫ ψ := by rw [morphismRestrict_ι_assoc, hψ_Q_fac]
          _ = eY'k.hom ≫ (ψ ⁻¹ᵁ Q_k k).ι ≫ ψ := by rw [← heY'k_fac, Category.assoc]
          _ = eY'k.hom ≫ (ψ ∣_ Q_k k) ≫ (Q_k k).ι := by rw [morphismRestrict_ι]
      have hci_ψk : IsClosedImmersion (ψ ∣_ Q_k k) := (hpre_sub₂_and_ci k).2
      have hinv_eq : (ψ_Q ∣_ covQ k) = eY'k.hom ≫ (ψ ∣_ Q_k k) ≫ eQk.inv := by
        rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [hinv_eq]; infer_instance
    infer_instance
  have hψ_imm : IsImmersion ψ := by rw [← hψ_Q_fac]; infer_instance
  have hψ_qc : QuasiCompact ψ := by
    have : QuasiSeparatedSpace P := inferInstance
    have : QuasiCompact Q.ι := inferInstance
    rw [← hψ_Q_fac]; infer_instance
  exact ⟨Y', P, f', π, W, p_P, ψ, Q, ψ_Q, hp_P_proj, hπ_proper, hψ_imm, hψ_qc, hψ_Q_ci,
    hψ_Q_fac, rfl, hψ_over, hW_dense, hW_dense', hπ_iso⟩

/-- **Chow's lemma for Noetherian separated schemes of finite type over an affine base**:
let `A` be a Noetherian commutative ring and `f : Y ⟶ Spec A` a separated morphism of finite type
(not necessarily reduced or irreducible). Then there exist a scheme `Y'`, a quasi-projective
morphism `f' : Y' ⟶ Spec A`, a proper modification `π : Y' ⟶ Y` with `π ≫ f = f'`, and a
topologically dense open subscheme `W : Y.Opens` such that `π ⁻¹ᵁ W` is topologically dense in `Y'`
and `π ∣_ W` is an isomorphism. -/
public theorem chow_lemma_separated {A : Type u} [CommRing A] [IsNoetherianRing A]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A))
    [IsSeparated f] [QuasiCompact f] [LocallyOfFiniteType f] :
    ∃ (Y' : Scheme.{u}) (f' : Y' ⟶ Spec (.of A)) (π : Y' ⟶ Y) (W : Y.Opens),
      IsQuasiProjective f' ∧ IsProper π ∧ TauCeti.AlgebraicGeometry.IsModification π ∧
        π ≫ f = f' ∧ Dense (W : Set Y) ∧ Dense ((π ⁻¹ᵁ W : Y'.Opens) : Set Y') ∧
        IsIso (π ∣_ W) := by
  by_cases hY : IsEmpty ↥Y
  · have : IsClosedImmersion f := inferInstance
    have : IsProjective f := inferInstance
    have : IsQuasiProjective f := inferInstance
    have hmod := TauCeti.AlgebraicGeometry.IsModification.of_isIso (𝟙 Y)
    have hdense : Dense ((⊥ : Y.Opens) : Set Y) :=
      dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun y ↦ (hY.false y).elim)
    have hdense' : Dense (((𝟙 Y ⁻¹ᵁ (⊥ : Y.Opens)) : Y.Opens) : Set Y) :=
      dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun y ↦ (hY.false y).elim)
    exact ⟨Y, f, 𝟙 Y, ⊥, inferInstance, inferInstance, hmod, Category.id_comp f,
      hdense, hdense', inferInstance⟩
  rw [not_isEmpty_iff] at hY
  obtain ⟨Y', P, f', π, W, p_P, ψ, Q, ψ_Q, hp_P_proj, hπ_proper, hψ_imm, hψ_qc, _, _,
      hπ_over, hψ_over, hW_dense, hW_dense', hπ_iso⟩ :=
    chow_lemma_separated_nonempty_factorization f
  have : IsQuasiProjective p_P := inferInstance
  have hf'_qp : IsQuasiProjective f' := by
    rw [← hψ_over]; exact IsQuasiProjective.comp_immersion ψ p_P
  have hmod : TauCeti.AlgebraicGeometry.IsModification π :=
    @TauCeti.AlgebraicGeometry.IsModification.mk _ _ π hπ_proper ⟨W, hW_dense, hW_dense', hπ_iso⟩
  exact ⟨Y', f', π, W, hf'_qp, hπ_proper, hmod, hπ_over, hW_dense, hW_dense', hπ_iso⟩

/-- **Chow's lemma for Noetherian proper schemes over an affine base** (Grothendieck, EGA II,
Theorem 5.6.1): let `A` be a Noetherian commutative ring and `f : Y ⟶ Spec A` a proper morphism
of schemes (not necessarily reduced or irreducible). Then there exist a scheme `Y'`, a projective
morphism `f' : Y' ⟶ Spec A`, a proper modification `π : Y' ⟶ Y` with `π ≫ f = f'`, and a
topologically dense open subscheme `W : Y.Opens` such that `π ⁻¹ᵁ W` is topologically dense in `Y'`
and `π ∣_ W` is an isomorphism; moreover, whenever `Y` is nonempty, `W`, `π ⁻¹ᵁ W`, and `Y'` are
nonempty. -/
public theorem chow_lemma_proper {A : Type u} [CommRing A] [IsNoetherianRing A]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A)) [IsProper f] :
    ∃ (Y' : Scheme.{u}) (f' : Y' ⟶ Spec (.of A)) (π : Y' ⟶ Y) (W : Y.Opens),
      IsProjective f' ∧ IsProper π ∧ TauCeti.AlgebraicGeometry.IsModification π ∧
        π ≫ f = f' ∧ Dense (W : Set Y) ∧ Dense ((π ⁻¹ᵁ W : Y'.Opens) : Set Y') ∧
        IsIso (π ∣_ W) ∧
        (Nonempty Y → (W : Set Y).Nonempty ∧ ((π ⁻¹ᵁ W : Y'.Opens) : Set Y').Nonempty ∧
          Nonempty Y') := by
  by_cases hY : IsEmpty ↥Y
  · have : IsClosedImmersion f := inferInstance
    have : IsProjective f := inferInstance
    have hmod := TauCeti.AlgebraicGeometry.IsModification.of_isIso (𝟙 Y)
    have hdense : Dense ((⊥ : Y.Opens) : Set Y) :=
      dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun y ↦ (hY.false y).elim)
    have hdense' : Dense (((𝟙 Y ⁻¹ᵁ (⊥ : Y.Opens)) : Y.Opens) : Set Y) :=
      dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun y ↦ (hY.false y).elim)
    exact ⟨Y, f, 𝟙 Y, ⊥, inferInstance, inferInstance, hmod, Category.id_comp f,
      hdense, hdense', inferInstance, fun ⟨y⟩ ↦ (hY.false y).elim⟩
  rw [not_isEmpty_iff] at hY
  obtain ⟨Y', P, f', π, W, p_P, ψ, Q, ψ_Q, hp_P_proj, hπ_proper, _, _, hψ_Q_ci, hψ_Q_fac,
      hπ_over, hψ_over, hW_dense, hW_dense', hπ_iso⟩ :=
    chow_lemma_separated_nonempty_factorization f
  have hp_P_sep : IsSeparated p_P := inferInstance
  have hψ_comp_proper : IsProper (ψ ≫ p_P) := by rw [hψ_over, ← hπ_over]; infer_instance
  have hψ_proper : IsProper ψ := IsProper.of_comp ψ p_P
  have hψ_ci : IsClosedImmersion ψ :=
    isClosedImmersion_of_isProper_of_open_isClosedImmersion ψ Q ψ_Q hψ_Q_fac
  have hf'_proj : IsProjective f' := by
    rw [← hψ_over]; exact IsProjective.comp_closedImmersion ψ p_P
  have hmod : TauCeti.AlgebraicGeometry.IsModification π :=
    @TauCeti.AlgebraicGeometry.IsModification.mk _ _ π hπ_proper ⟨W, hW_dense, hW_dense', hπ_iso⟩
  have hW_ne : (W : Set Y).Nonempty := hW_dense.nonempty
  have hW'_ne : ((π ⁻¹ᵁ W : Y'.Opens) : Set Y').Nonempty := by
    obtain ⟨w, hw⟩ := hW_ne; let w' : (π ⁻¹ᵁ W).toScheme := inv (π ∣_ W) ⟨w, hw⟩; exact ⟨w'.1, w'.2⟩
  have hY'_ne : Nonempty Y' := ⟨hW'_ne.some⟩
  exact ⟨Y', f', π, W, hf'_proj, hπ_proper, hmod, hπ_over, hW_dense, hW_dense', hπ_iso,
    fun _ ↦ ⟨hW_ne, hW'_ne, hY'_ne⟩⟩

/-- **Chow's lemma for nonempty Noetherian proper schemes over an affine base**:
given a Noetherian commutative ring `A` and a nonempty proper morphism `f : Y ⟶ Spec A`
(not necessarily reduced or irreducible), there exist a projective `A`-scheme
`f' : Y' ⟶ Spec A`, a proper `A`-morphism `π : Y' ⟶ Y` (`π ≫ f = f'`), and a nonempty open
subscheme `W : Y.Opens` such that `π ∣_ W` is an isomorphism. -/
public theorem chow_lemma_nonempty_proper {A : Type u} [CommRing A] [IsNoetherianRing A]
    {Y : Scheme.{u}} [Nonempty Y] (f : Y ⟶ Spec (.of A)) [IsProper f] :
    ∃ (Y' : Scheme.{u}) (f' : Y' ⟶ Spec (.of A)) (π : Y' ⟶ Y) (W : Y.Opens),
      IsProjective f' ∧ IsProper π ∧ π ≫ f = f' ∧ (W : Set Y).Nonempty ∧ IsIso (π ∣_ W) := by
  obtain ⟨Y', f', π, W, hf'_proj, hπ_proper, _, hπ_over, _, _, hπ_iso, hne⟩ :=
    chow_lemma_proper f
  exact ⟨Y', f', π, W, hf'_proj, hπ_proper, hπ_over, (hne ‹_›).1, hπ_iso⟩

end MainTheorems

/-! ### Non-vacuity witnesses on non-reduced and reducible proper schemes -/

section Witnesses

/-- Over any field `k`, `Spec (k[ε]/(ε²)) ⟶ Spec k` and `Spec (k × k) ⟶ Spec k` give
non-reduced and reducible nonempty Noetherian proper schemes satisfying the hypotheses and
conclusions of `chow_lemma_proper` and `chow_lemma_nonempty_proper`. -/
public theorem chow_lemma_dualNumber_and_prod (k : Type u) [Field k] :
    (Nonempty (Spec (.of (DualNumber k))) ∧
      IsProper (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) ∧
      ¬ IsReduced (Spec (.of (DualNumber k))) ∧
      (∃ (Y' : Scheme.{u}) (f' : Y' ⟶ Spec (.of k))
        (π : Y' ⟶ Spec (.of (DualNumber k))) (W : (Spec (.of (DualNumber k))).Opens),
        IsProjective f' ∧ IsProper π ∧
        π ≫ Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) = f' ∧
        (W : Set (Spec (.of (DualNumber k)))).Nonempty ∧ IsIso (π ∣_ W))) ∧
    (Nonempty (Spec (.of (k × k))) ∧
      IsProper (Spec.map (CommRingCat.ofHom (algebraMap k (k × k)))) ∧
      ¬ IrreducibleSpace (Spec (.of (k × k))) ∧
      (∃ (Y' : Scheme.{u}) (f' : Y' ⟶ Spec (.of k))
        (π : Y' ⟶ Spec (.of (k × k))) (W : (Spec (.of (k × k))).Opens),
        IsProjective f' ∧ IsProper π ∧
        π ≫ Spec.map (CommRingCat.ofHom (algebraMap k (k × k))) = f' ∧
        (W : Set (Spec (.of (k × k)))).Nonempty ∧ IsIso (π ∣_ W))) := by
  have h1_ne : Nonempty (Spec (.of (DualNumber k))) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  have h1_prop : IsProper (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))) := by
    let eLin : DualNumber k ≃ₗ[k] k × k :=
      { toFun := fun x ↦ (x.fst, x.snd)
        invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ TrivSqZeroExt.ext (by simp) (by simp)
        right_inv := fun _ ↦ Prod.ext (by simp) (by simp) }
    have := (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap k (DualNumber k)))).mpr
      (RingHom.finite_algebraMap.mpr (Module.Finite.equiv eLin.symm))
    infer_instance
  have h1_nred : ¬ IsReduced (Spec (.of (DualNumber k))) := by
    intro h
    have hred : IsReduced Γ(Spec (.of (DualNumber k)), ⊤) := inferInstance
    let e := (Scheme.ΓSpecIso (.of (DualNumber k))).commRingCatIsoToRingEquiv
    have hred' : IsReduced (DualNumber k) := isReduced_of_injective e.symm e.symm.injective
    have hnil : IsNilpotent (DualNumber.eps : DualNumber k) := ⟨2, by simp⟩
    exact one_ne_zero (congrArg TrivSqZeroExt.snd hnil.eq_zero)
  have h1_chow := chow_lemma_nonempty_proper
    (Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))
  have h2_ne : Nonempty (Spec (.of (k × k))) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  have h2_prop : IsProper (Spec.map (CommRingCat.ofHom (algebraMap k (k × k)))) := by
    have := (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap k (k × k)))).mpr
      (RingHom.finite_algebraMap.mpr (Module.Finite.prod : Module.Finite k (k × k)))
    infer_instance
  have h2_nirr : ¬ IrreducibleSpace (Spec (.of (k × k))) := by
    intro h
    let u₁ : Set (Spec (.of (k × k))) :=
      (PrimeSpectrum.basicOpen ((1, 0) : k × k) : Set (PrimeSpectrum (k × k)))
    let u₂ : Set (Spec (.of (k × k))) :=
      (PrimeSpectrum.basicOpen ((0, 1) : k × k) : Set (PrimeSpectrum (k × k)))
    let p₁ : Spec (.of (k × k)) := ⟨RingHom.ker (RingHom.fst k k), RingHom.ker_isPrime _⟩
    let p₂ : Spec (.of (k × k)) := ⟨RingHom.ker (RingHom.snd k k), RingHom.ker_isPrime _⟩
    have hp₁_ne : u₁.Nonempty := ⟨p₁, fun hmem ↦ one_ne_zero (RingHom.mem_ker.mp hmem)⟩
    have hp₂_ne : u₂.Nonempty := ⟨p₂, fun hmem ↦ one_ne_zero (RingHom.mem_ker.mp hmem)⟩
    have hne : (Set.univ ∩ (u₁ ∩ u₂)).Nonempty :=
      h.isIrreducible_univ.2 u₁ u₂
        PrimeSpectrum.isOpen_basicOpen PrimeSpectrum.isOpen_basicOpen
        (by rwa [Set.univ_inter]) (by rwa [Set.univ_inter])
    rcases hne with ⟨p, _, hp1, hp2⟩
    have hp1' : ((1, 0) : k × k) ∉ p.asIdeal := (PrimeSpectrum.mem_basicOpen _ _).mp hp1
    have hp2' : ((0, 1) : k × k) ∉ p.asIdeal := (PrimeSpectrum.mem_basicOpen _ _).mp hp2
    have hmul : ((1, 0) : k × k) * (0, 1) ∈ p.asIdeal := by
      rw [show ((1, 0) : k × k) * (0, 1) = 0 by ext <;> simp]; exact Ideal.zero_mem _
    exact (p.isPrime.mem_or_mem hmul).elim hp1' hp2'
  have h2_chow := chow_lemma_nonempty_proper
    (Spec.map (CommRingCat.ofHom (algebraMap k (k × k))))
  exact ⟨⟨h1_ne, h1_prop, h1_nred, h1_chow⟩, ⟨h2_ne, h2_prop, h2_nirr, h2_chow⟩⟩

end Witnesses

end PaperLib.AlgebraicGeometry.Morphisms
