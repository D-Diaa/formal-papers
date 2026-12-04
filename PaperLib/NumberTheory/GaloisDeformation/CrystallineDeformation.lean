/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisCohomology.TangentDimension
public import PaperLib.NumberTheory.GaloisDeformation.SelmerCondition
public import PaperLib.NumberTheory.ModularityLifting.HodgeFiltration
public import PaperLib.RingTheory.KrullDimension.PowerSeries
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Zariski-Closed Deformation Conditions, Regular Hodge–Tate Filtrations, and Crystalline Dimensions

Building on `Subfunctor`, `TangentCohomology`, `SelmerCondition`, `HodgeFiltration`,
`TangentDimension`, and `KrullDimension.PowerSeries`, this module formalizes:
1. **Zariski-closed representation classes (`IsClosedRepClass`) and Ramakrishna's SPQ criterion**:
   `IsClosedRepClass`, `IsSubobjectProductClosedRepClass` and descent via $A' \times_A A''
   \hookrightarrow A' \times A''$, `closedFramedSubfunctor` and `closedDeformationSubfunctor` with
   Schlessinger inheritance and cohomological tangent equivalences, unramified / fixed-determinant /
   polynomial-identity instances, and `upperTriangularFramedSubfunctor` with conjugation sharpness.
2. **Regular Hodge–Tate filtrations on $\mathrm{End}_K(V)$**: `endFilZeroSubmodule` and
   `piEndFilZeroSubmodule`, lower-triangular equivalence under `StrictMono w`, exact dimensions
   $\frac{n(n + 1)}{2}$, $\frac{n(n - 1)}{2}$, and $d_{\mathrm{loc}} \cdot \frac{n(n - 1)}{2}$,
   plus constant-weight sharpness ($n \ge 2$).
3. **Bloch–Kato $H^1_f$ exact sequence and Kisin's crystalline dimension formula**:
   `CrystallineTangentComplex` and `ofComparison`, $\dim_k D_{\mathrm{cris}}$ cancellation giving
   $\dim_k H^1_f = \dim_k H^0 + d_{\mathrm{loc}} \cdot \frac{n(n - 1)}{2}$ and framed dimension
   $n^2 + d_{\mathrm{loc}} \cdot \frac{n(n - 1)}{2}$, `MvPowerSeries` Krull dimensions over fields
   and DVRs, and concrete models over `ℚ` and `ZMod p` ($\dim_k H^0 = 0, 1$).

## Main declarations

* `GaloisDeformation.IsClosedRepClass`, `GaloisDeformation.IsSubobjectProductClosedRepClass`,
  `GaloisDeformation.closedFramedSubfunctor`, `GaloisDeformation.closedDeformationSubfunctor`,
  `GaloisDeformation.satisfiesH4_closedDeformationSubfunctor_of_hasScalarCentralizer`,
  `GaloisDeformation.closedFramedTangentLinearEquiv`,
  `GaloisDeformation.closedDeformationTangentLinearEquiv`.
* `GaloisDeformation.isClosedRepClass_unramified`, `GaloisDeformation.isClosedRepClass_fixedDet`,
  `GaloisDeformation.isClosedRepClass_polyIdentity`,
  `GaloisDeformation.exists_upperTriangular_not_conj_kerAugmentationGL`.
* `GaloisDeformation.endFilZeroSubmodule`, `GaloisDeformation.endFilZeroEquivLowerTriangular`,
  `GaloisDeformation.finrank_quotient_endFilZeroSubmodule_of_strictMono`,
  `GaloisDeformation.finrank_quotient_piEndFilZeroSubmodule_of_strictMono`,
  `GaloisDeformation.finrank_quotient_endFilZeroSubmodule_const_ne_of_two_le`.
* `GaloisDeformation.CrystallineTangentComplex`,
  `GaloisDeformation.CrystallineTangentComplex.ofComparison`,
  `GaloisDeformation.CrystallineTangentComplex.finrank_h1f_eq`,
  `GaloisDeformation.CrystallineTangentComplex.framed_crystalline_dim_eq`,
  `GaloisDeformation.CrystallineTangentComplex.isRegularLocalRing_and_ringKrullDim_framed_field`,
  `GaloisDeformation.CrystallineTangentComplex.isRegularLocalRing_and_ringKrullDim_framed_dvr`,
  `GaloisDeformation.trivialInvariantsCrystallineComplex`,
  `GaloisDeformation.scalarInvariantsCrystallineComplex`.

## References
* R. Ramakrishna, *On a variation of Mazur's deformation functor*, Compositio Math. 87 (1993).
* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, Progr. Math. 86 (1990).
* M. Kisin, *Moduli of finite flat group schemes, and modularity*, Ann. of Math. (2) 170 (2009),
  §2.4 and Theorem 3.3.8.
-/

public section

open CategoryTheory IsLocalRing TauCeti.Deformation GaloisDeformation DualNumber TrivSqZeroExt
open Matrix (GeneralLinearGroup)

universe u v uG

namespace PaperLib.GaloisDeformation

/-! ### 1. Zariski-closed representation classes and Ramakrishna's SPQ criterion -/
section RamakrishnaClosedClass
/-- Conjugation `(conjGlRep u ρ) g = u * ρ g * u⁻¹` of `ρ : G →* GL_n(R)` by `u : GL_n(R)`. -/
@[expose] def conjGlRep {R : Type*} [CommRing R] {G : Type*} [Monoid G] {n : Type*} [DecidableEq n]
    [Fintype n] (u : GeneralLinearGroup n R) (ρ : G →* GeneralLinearGroup n R) :
    G →* GeneralLinearGroup n R := (MulAut.conj u).toMonoidHom.comp ρ
/-- Evaluation of `conjGlRep u ρ` at `g : G`. -/
@[simp, grind =] theorem conjGlRep_apply {R : Type*} [CommRing R] {G : Type*} [Monoid G]
    {n : Type*} [DecidableEq n] [Fintype n] (u : GeneralLinearGroup n R)
    (ρ : G →* GeneralLinearGroup n R) (g : G) : conjGlRep u ρ g = u * ρ g * u⁻¹ := rfl
/-- Entrywise group isomorphism `GL_n(R₁ × R₂) ≃* GL_n(R₁) × GL_n(R₂)`. -/
@[expose] def glProdMulEquiv (n : Type*) [DecidableEq n] [Fintype n] (R₁ R₂ : Type*) [CommRing R₁]
    [CommRing R₂] :
    GeneralLinearGroup n (R₁ × R₂) ≃* GeneralLinearGroup n R₁ × GeneralLinearGroup n R₂ where
  toFun u :=
    (GeneralLinearGroup.map (RingHom.fst R₁ R₂) u, GeneralLinearGroup.map (RingHom.snd R₁ R₂) u)
  invFun p :=
    have hmul : ∀ (A A' : Matrix n n R₁) (B B' : Matrix n n R₂), A * A' = 1 → B * B' = 1 →
        (Matrix.of fun r s ↦ (A r s, B r s)) * Matrix.of (fun r s ↦ (A' r s, B' r s)) = 1 := by
      intro A A' B B' hA hB
      ext i j
      · change RingHom.fst R₁ R₂ (((Matrix.of fun r s ↦ (A r s, B r s)) *
          Matrix.of fun r s ↦ (A' r s, B' r s)) i j) = _
        rw [Matrix.mul_apply, map_sum]
        have e₁ := congrFun (congrFun hA i) j
        rw [Matrix.mul_apply] at e₁
        refine e₁.trans ?_
        simp only [Matrix.one_apply]
        split_ifs
        · rfl
        · rfl
      · change RingHom.snd R₁ R₂ (((Matrix.of fun r s ↦ (A r s, B r s)) *
          Matrix.of fun r s ↦ (A' r s, B' r s)) i j) = _
        rw [Matrix.mul_apply, map_sum]
        have e₂ := congrFun (congrFun hB i) j
        rw [Matrix.mul_apply] at e₂
        refine e₂.trans ?_
        simp only [Matrix.one_apply]
        split_ifs
        · rfl
        · rfl
    { val := Matrix.of fun i j ↦ (p.1.val i j, p.2.val i j)
      inv := Matrix.of fun i j ↦ (p.1.inv i j, p.2.inv i j)
      val_inv := hmul p.1.val p.1.inv p.2.val p.2.inv p.1.val_inv p.2.val_inv
      inv_val := hmul p.1.inv p.1.val p.2.inv p.2.val p.1.inv_val p.2.inv_val }
  left_inv _ := Units.ext (Matrix.ext fun _ _ ↦ Prod.ext rfl rfl)
  right_inv _ := Prod.ext (Units.ext (Matrix.ext fun _ _ ↦ rfl))
    (Units.ext (Matrix.ext fun _ _ ↦ rfl))
  map_mul' u v := Prod.ext (map_mul _ u v) (map_mul _ u v)

/-- Binary product representation `ρ₁ × ρ₂ : G →* GL_n(R₁ × R₂)`. -/
@[expose]
def prodGlRep {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] {G : Type*} [Monoid G] {n : Type*}
    [DecidableEq n] [Fintype n] (ρ₁ : G →* GeneralLinearGroup n R₁)
    (ρ₂ : G →* GeneralLinearGroup n R₂) : G →* GeneralLinearGroup n (R₁ × R₂) :=
  (glProdMulEquiv n R₁ R₂).symm.toMonoidHom.comp (ρ₁.prod ρ₂)
/-- Projecting `prodGlRep ρ₁ ρ₂` to `R₁` recovers `ρ₁`. -/
@[simp] theorem map_fst_prodGlRep {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] {G : Type*}
    [Monoid G] {n : Type*} [DecidableEq n] [Fintype n] (ρ₁ : G →* GeneralLinearGroup n R₁)
    (ρ₂ : G →* GeneralLinearGroup n R₂) (g : G) :
    GeneralLinearGroup.map (RingHom.fst R₁ R₂) (prodGlRep ρ₁ ρ₂ g) = ρ₁ g :=
  congrArg Prod.fst ((glProdMulEquiv n R₁ R₂).apply_symm_apply (ρ₁ g, ρ₂ g))
/-- Projecting `prodGlRep ρ₁ ρ₂` to `R₂` recovers `ρ₂`. -/
@[simp] theorem map_snd_prodGlRep {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] {G : Type*}
    [Monoid G] {n : Type*} [DecidableEq n] [Fintype n] (ρ₁ : G →* GeneralLinearGroup n R₁)
    (ρ₂ : G →* GeneralLinearGroup n R₂) (g : G) :
    GeneralLinearGroup.map (RingHom.snd R₁ R₂) (prodGlRep ρ₁ ρ₂ g) = ρ₂ g :=
  congrArg Prod.snd ((glProdMulEquiv n R₁ R₂).apply_symm_apply (ρ₁ g, ρ₂ g))

/-- Zariski-closed / fiber-product-closed representation class `P` on `ArtinLocalAlg Λ k`. -/
structure IsClosedRepClass {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
    {G : Type uG} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]
    (ρ₀ : G →* GeneralLinearGroup n k)
    (P : ∀ (A : ArtinLocalAlg Λ k), (G →* GeneralLinearGroup n A.obj.left) → Prop) : Prop where
  /-- Invariance under conjugation by `kerAugmentationGL n A`. -/
  conj_kerAugmentationGL : ∀ {A : ArtinLocalAlg Λ k} (u : kerAugmentationGL n A)
    {ρ : G →* GeneralLinearGroup n A.obj.left}, P A ρ → P A (conjGlRep u.1 ρ)
  /-- The residual representation `ρ₀` lies in `P (residue Λ k)`. -/
  residue_mem : P (ArtinLocalAlg.residue Λ k) ρ₀
  /-- Closure under pushforward along morphisms `f : A ⟶ B` in `ArtinLocalAlg Λ k`. -/
  map_mem : ∀ {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) {ρ : G →* GeneralLinearGroup n A.obj.left},
    P A ρ → P B ((GeneralLinearGroup.map f.hom.left.hom.toRingHom).comp ρ)
  /-- Closure under fiber products `A' ×_A A''` along surjective morphisms `g : A'' ↠ A`. -/
  pullback_mem : ∀ {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom)
    {ρ : G →* GeneralLinearGroup n (ArtinLocalAlg.pullback f g hg).obj.left},
    P A' ((GeneralLinearGroup.map
      (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom).comp ρ) →
    P A'' ((GeneralLinearGroup.map
      (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.toRingHom).comp ρ) →
    P (ArtinLocalAlg.pullback f g hg) ρ

/-- Ramakrishna subobject–product–pushforward representation class across commutative `Λ`-algebras.
-/
structure IsSubobjectProductClosedRepClass (Λ : Type u) [CommRing Λ]
    {k : Type v} [Field k] [Algebra Λ k] {G : Type uG} [Monoid G]
    {n : Type*} [DecidableEq n] [Fintype n] (ρ₀ : G →* GeneralLinearGroup n k)
    (Q : ∀ (R : Type v) [CommRing R] [Algebra Λ R], (G →* GeneralLinearGroup n R) → Prop) :
    Prop where
  /-- Invariance under `GL_n(R)`-conjugation. -/
  conj_mem : ∀ {R : Type v} [CommRing R] [Algebra Λ R] (u : GeneralLinearGroup n R)
    {ρ : G →* GeneralLinearGroup n R}, Q R ρ → Q R (conjGlRep u ρ)
  /-- Membership of `ρ₀` over the residue field `k`. -/
  residue_mem : Q k ρ₀
  /-- Pushforward closure along `Λ`-algebra homomorphisms `φ : R →ₐ[Λ] S`. -/
  map_mem : ∀ {R S : Type v} [CommRing R] [Algebra Λ R] [CommRing S] [Algebra Λ S] (φ : R →ₐ[Λ] S)
    {ρ : G →* GeneralLinearGroup n R}, Q R ρ → Q S ((GeneralLinearGroup.map φ.toRingHom).comp ρ)
  /-- Binary product closure over `R₁ × R₂`. -/
  prod_mem : ∀ {R₁ R₂ : Type v} [CommRing R₁] [Algebra Λ R₁] [CommRing R₂] [Algebra Λ R₂]
    {ρ₁ : G →* GeneralLinearGroup n R₁} {ρ₂ : G →* GeneralLinearGroup n R₂},
    Q R₁ ρ₁ → Q R₂ ρ₂ → Q (R₁ × R₂) (prodGlRep ρ₁ ρ₂)
  /-- Subobject reflection along injective `Λ`-algebra homomorphisms `ι : R →ₐ[Λ] S`. -/
  of_injective_map : ∀ {R S : Type v} [CommRing R] [Algebra Λ R] [CommRing S] [Algebra Λ S]
    (ι : R →ₐ[Λ] S), Function.Injective ι → ∀ {ρ : G →* GeneralLinearGroup n R},
      Q S ((GeneralLinearGroup.map ι.toRingHom).comp ρ) → Q R ρ

/-- **Ramakrishna's subobject–product criterion**: every `IsSubobjectProductClosedRepClass`
restricts on `ArtinLocalAlg Λ k` to an `IsClosedRepClass` via $A' \times_A A'' \hookrightarrow
A' \times A''$. -/
theorem IsSubobjectProductClosedRepClass.toIsClosedRepClass
    {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
    {G : Type uG} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]
    {ρ₀ : G →* GeneralLinearGroup n k}
    {Q : ∀ (R : Type v) [CommRing R] [Algebra Λ R], (G →* GeneralLinearGroup n R) → Prop}
    (hQ : IsSubobjectProductClosedRepClass Λ ρ₀ Q) :
    IsClosedRepClass (Λ := Λ) ρ₀ (fun A : ArtinLocalAlg Λ k ↦ Q A.obj.left) where
  conj_kerAugmentationGL {_} u {_} hρ := hQ.conj_mem u.1 hρ
  residue_mem := hQ.residue_mem
  map_mem {_ _} f {_} hρ := hQ.map_mem f.hom.left.hom hρ
  pullback_mem {A' A'' A} f g hg {ρ} h1 h2 := by
    let ι : (ArtinLocalAlg.pullback f g hg).obj.left →ₐ[Λ] A'.obj.left × A''.obj.left :=
      Subalgebra.val (AlgHom.pullback (R := Λ) f.hom.left.hom g.hom.left.hom)
    have heq : (GeneralLinearGroup.map ι.toRingHom).comp ρ =
        prodGlRep
          ((GeneralLinearGroup.map
            (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom).comp ρ)
          ((GeneralLinearGroup.map
            (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.toRingHom).comp ρ) := by
      apply MonoidHom.ext
      intro γ
      apply (glProdMulEquiv n A'.obj.left A''.obj.left).injective
      refine Prod.ext ?_ ?_
      · refine (?_ : _ = _).trans (map_fst_prodGlRep _ _ γ).symm
        apply Units.ext
        ext i j
        exact (ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg
          ((ρ γ : Matrix n n _) i j)).symm
      · refine (?_ : _ = _).trans (map_snd_prodGlRep _ _ γ).symm
        apply Units.ext
        ext i j
        exact (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg
          ((ρ γ : Matrix n n _) i j)).symm
    apply hQ.of_injective_map ι Subtype.val_injective
    rw [heq]
    exact hQ.prod_mem h1 h2

section SubfunctorsAndTangent
variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {G : Type uG} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]
  (ρ₀ : G →* GeneralLinearGroup n k)
  (P : ∀ (A : ArtinLocalAlg Λ k), (G →* GeneralLinearGroup n A.obj.left) → Prop)

/-- Framed deformation subfunctor $\mathrm{Lift}_{\rho_0}^P \subseteq \mathrm{Lift}_{\rho_0}$. -/
@[expose] def closedFramedSubfunctor (hP : IsClosedRepClass ρ₀ P) :
    Subfunctor (framedDeformationFunctor (Λ := Λ) ρ₀) where
  obj A := { ρ : (framedDeformationFunctor (Λ := Λ) ρ₀).obj A | P A (ρ : FramedLift ρ₀ A).hom }
  map {A B} f ρ hρ := by
    let ρA : FramedLift ρ₀ A := ρ
    change P B (FramedLift.map f ρA).hom
    rw [FramedLift.map_def]
    exact hP.map_mem f hρ
/-- Membership in `(closedFramedSubfunctor ρ₀ P hP).obj A`. -/
@[simp, grind =] theorem mem_closedFramedSubfunctor_iff (hP : IsClosedRepClass ρ₀ P)
    {A : ArtinLocalAlg Λ k} {ρ : FramedLift ρ₀ A} :
    (ρ : (framedDeformationFunctor (Λ := Λ) ρ₀).obj A) ∈
        (closedFramedSubfunctor ρ₀ P hP).obj A ↔ P A ρ.hom := Iff.rfl

/-- Unframed deformation subfunctor $\mathrm{Def}_{\rho_0}^P \subseteq \mathrm{Def}_{\rho_0}$. -/
@[expose] def closedDeformationSubfunctor (hP : IsClosedRepClass ρ₀ P) :
    Subfunctor (deformationFunctor (Λ := Λ) ρ₀) where
  obj A := { x : (deformationFunctor (Λ := Λ) ρ₀).obj A |
    Quotient.lift (fun ρ : FramedLift ρ₀ A ↦ P A ρ.hom)
      (fun ρ₁ ρ₂ hrel ↦ by
        obtain ⟨u, hu⟩ := areStrictlyEquivalent_iff.mp ((strictEquivSetoid_rel (A := A)).mp hrel)
        refine propext ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
        · exact hu ▸ hP.conj_kerAugmentationGL u h₁
        · have hu' : u⁻¹ • ρ₂ = ρ₁ := by rw [← hu, inv_smul_smul]
          exact hu' ▸ hP.conj_kerAugmentationGL u⁻¹ h₂)
      (x : Deformation ρ₀ A) }
  map {A B} f x hx := by
    let xA : Deformation ρ₀ A := x
    obtain ⟨ρ, hρ⟩ := Deformation.mk_surjective xA
    have hx' : P A ρ.hom := by
      have hm : Quotient.lift _ _ xA := hx
      rw [← hρ, Deformation.mk_def] at hm
      exact hm
    change Quotient.lift _ _ (Deformation.map f xA)
    rw [← hρ, Deformation.map_mk, Deformation.mk_def]
    change P B (FramedLift.map f ρ).hom
    rw [FramedLift.map_def]
    exact hP.map_mem f hx'
/-- Membership of `Deformation.mk ρ` in `closedDeformationSubfunctor`. -/
@[simp, grind =] theorem mem_closedDeformationSubfunctor_mk_iff (hP : IsClosedRepClass ρ₀ P)
    {A : ArtinLocalAlg Λ k} {ρ : FramedLift ρ₀ A} :
    (Deformation.mk ρ : Deformation ρ₀ A) ∈
        ((closedDeformationSubfunctor ρ₀ P hP).obj A : Set (Deformation ρ₀ A)) ↔ P A ρ.hom := by
  change Quotient.lift _ _ (Deformation.mk ρ) ↔ P A ρ.hom
  rw [Deformation.mk_def]
  rfl
/-- Preimage of `closedDeformationSubfunctor` along `toDeformationNatTrans`. -/
@[simp] theorem preimage_toDeformationNatTrans_closedDeformationSubfunctor
    (hP : IsClosedRepClass ρ₀ P) :
    (closedDeformationSubfunctor ρ₀ P hP).preimage (toDeformationNatTrans (Λ := Λ) ρ₀) =
      closedFramedSubfunctor ρ₀ P hP := by
  ext A ρ
  let ρA : FramedLift ρ₀ A := ρ
  exact (Iff.of_eq (congrArg (· ∈ (closedDeformationSubfunctor ρ₀ P hP).obj A)
    (toDeformationNatTrans_app_apply (Λ := Λ) ρ₀ A ρA))).trans
    (mem_closedDeformationSubfunctor_mk_iff ρ₀ P hP)

/-- `closedFramedSubfunctor ρ₀ P hP` is a strong deformation condition. -/
@[expose] scoped instance isStrongDeformationCondition_closedFramedSubfunctor
    (hP : IsClosedRepClass ρ₀ P) :
    IsStrongDeformationCondition (closedFramedSubfunctor ρ₀ P hP) where
  nonempty_residue := ⟨residueFramedLift ρ₀,
    Eq.mpr (congrArg (P (ArtinLocalAlg.residue Λ k)) (residueFramedLift_def (Λ := Λ) ρ₀))
      hP.residue_mem⟩
  mem_pullback_of_surjective {A' A'' A} f g hg w h1 h2 := by
    let wP : FramedLift ρ₀ (ArtinLocalAlg.pullback f g hg) := w
    have h1' : P A' ((GeneralLinearGroup.map
        (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom).comp wP.hom) :=
      FramedLift.map_def (ArtinLocalAlg.pullbackFst f g hg) wP ▸ h1
    have h2' : P A'' ((GeneralLinearGroup.map
        (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.toRingHom).comp wP.hom) :=
      FramedLift.map_def (ArtinLocalAlg.pullbackSnd f g hg) wP ▸ h2
    exact hP.pullback_mem f g hg h1' h2'
/-- `closedFramedSubfunctor ρ₀ P hP` is a deformation condition on `framedDeformationFunctor ρ₀`. -/
theorem isDeformationCondition_closedFramedSubfunctor (hP : IsClosedRepClass ρ₀ P) :
    IsDeformationCondition (closedFramedSubfunctor ρ₀ P hP) := inferInstance
/-- `(closedFramedSubfunctor ρ₀ P hP).toFunctor` preserves all surjective pullbacks. -/
theorem preservesSurjectivePullbacks_closedFramedSubfunctor (hP : IsClosedRepClass ρ₀ P) :
    PreservesSurjectivePullbacks (closedFramedSubfunctor ρ₀ P hP).toFunctor := inferInstance

/-- `closedDeformationSubfunctor ρ₀ P hP` is a strong deformation condition. -/
@[expose] scoped instance isStrongDeformationCondition_closedDeformationSubfunctor
    (hP : IsClosedRepClass ρ₀ P) :
    IsStrongDeformationCondition (closedDeformationSubfunctor ρ₀ P hP) where
  nonempty_residue := ⟨Deformation.mk (residueFramedLift ρ₀),
    (mem_closedDeformationSubfunctor_mk_iff ρ₀ P hP).mpr
      (Eq.mpr (congrArg (P (ArtinLocalAlg.residue Λ k)) (residueFramedLift_def (Λ := Λ) ρ₀))
        hP.residue_mem)⟩
  mem_pullback_of_surjective {A' A'' A} f g hg w h1 h2 := by
    let wP : Deformation ρ₀ (ArtinLocalAlg.pullback f g hg) := w
    obtain ⟨ρ, hρ⟩ := Deformation.mk_surjective wP
    change Deformation.map (ArtinLocalAlg.pullbackFst f g hg) wP ∈
      ((closedDeformationSubfunctor ρ₀ P hP).obj A' : Set (Deformation ρ₀ A')) at h1
    change Deformation.map (ArtinLocalAlg.pullbackSnd f g hg) wP ∈
      ((closedDeformationSubfunctor ρ₀ P hP).obj A'' : Set (Deformation ρ₀ A'')) at h2
    rw [← hρ, Deformation.map_mk, mem_closedDeformationSubfunctor_mk_iff, FramedLift.map_def]
      at h1 h2
    change wP ∈ ((closedDeformationSubfunctor ρ₀ P hP).obj _ : Set (Deformation ρ₀ _))
    rw [← hρ, mem_closedDeformationSubfunctor_mk_iff]
    exact hP.pullback_mem f g hg h1 h2
/-- `closedDeformationSubfunctor ρ₀ P hP` is a Schlessinger deformation condition. -/
theorem isDeformationCondition_closedDeformationSubfunctor (hP : IsClosedRepClass ρ₀ P) :
    IsDeformationCondition (closedDeformationSubfunctor ρ₀ P hP) := inferInstance
/-- `(closedDeformationSubfunctor ρ₀ P hP).toFunctor` satisfies Schlessinger's $(H_1)$. -/
theorem satisfiesH1_closedDeformationSubfunctor (hP : IsClosedRepClass ρ₀ P) :
    SatisfiesH1 (closedDeformationSubfunctor ρ₀ P hP).toFunctor := inferInstance
/-- `(closedDeformationSubfunctor ρ₀ P hP).toFunctor` satisfies Schlessinger's $(H_2)$. -/
theorem satisfiesH2_closedDeformationSubfunctor (hP : IsClosedRepClass ρ₀ P) :
    SatisfiesH2 (closedDeformationSubfunctor ρ₀ P hP).toFunctor := inferInstance
/-- Under `HasScalarCentralizer ρ₀`, `closedDeformationSubfunctor` preserves surjective pullbacks.
-/
theorem preservesSurjectivePullbacks_closedDeformationSubfunctor_of_hasScalarCentralizer
    (hρ₀ : HasScalarCentralizer ρ₀) (hP : IsClosedRepClass ρ₀ P) :
    PreservesSurjectivePullbacks (closedDeformationSubfunctor ρ₀ P hP).toFunctor := by
  let _ := preservesSurjectivePullbacks_deformationFunctor_of_hasScalarCentralizer (Λ := Λ) hρ₀
  infer_instance
/-- Under `HasScalarCentralizer ρ₀`, `closedDeformationSubfunctor` satisfies Condition $(H_4)$. -/
theorem satisfiesH4_closedDeformationSubfunctor_of_hasScalarCentralizer
    (hρ₀ : HasScalarCentralizer ρ₀) (hP : IsClosedRepClass ρ₀ P) :
    SatisfiesH4 (closedDeformationSubfunctor ρ₀ P hP).toFunctor := by
  let _ := satisfiesH4_deformationFunctor_of_hasScalarCentralizer (Λ := Λ) hρ₀
  infer_instance

/-- Cocycle tangent subspace $Z^1_P(G, \mathrm{Ad}(\rho_0))$ of `closedFramedSubfunctor ρ₀ P hP`. -/
@[expose] noncomputable def closedCocycleTangentSubmodule (hP : IsClosedRepClass ρ₀ P) :
    Submodule k (NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)) :=
  (deformationTangentSubmodule (closedFramedSubfunctor ρ₀ P hP)).comap
    (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap
/-- Cohomology tangent subspace $H^1_P(G, \mathrm{Ad}(\rho_0))$ of
`closedDeformationSubfunctor ρ₀ P hP`. -/
@[expose] noncomputable def closedCohomologyTangentSubmodule (hP : IsClosedRepClass ρ₀ P) :
    Submodule k (NumberTheory.FirstCohomology G (AdjointModule ρ₀)) :=
  (deformationTangentSubmodule (closedDeformationSubfunctor ρ₀ P hP)).comap
    (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).toLinearMap
/-- Criterion for $z \in Z^1_P(G, \mathrm{Ad}(\rho_0))$ via $g \mapsto (I_n + \varepsilon z(g))
\iota_0(\rho_0(g))$. -/
@[simp, grind =] theorem mem_closedCocycleTangentSubmodule_iff (hP : IsClosedRepClass ρ₀ P)
    {z : NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)} :
    z ∈ closedCocycleTangentSubmodule ρ₀ P hP ↔
      P (ArtinLocalAlg.dualNumbers Λ k)
        (GeneralLinearGroup.infinitesimalLiftOfCocycle
          (isAdjointCocycle_of_mem_oneCocycleSubmodule z)) :=
  Submodule.mem_comap.trans
    ((mem_deformationTangentSubmodule_iff _).trans
      ((mem_closedFramedSubfunctor_iff ρ₀ P hP).trans
        (Iff.of_eq (congrArg (P (ArtinLocalAlg.dualNumbers Λ k))
          (MonoidHom.ext (framedTangentCohomologyLinearEquiv_apply_hom (Λ := Λ) ρ₀ z))))))
/-- Criterion for `[z] ∈ H^1_P(G, Ad(ρ₀))` via $g \mapsto (I_n + \varepsilon z(g))
\iota_0(\rho_0(g))$. -/
@[grind =] theorem firstCohomologyLinearMk_mem_closedCohomologyTangentSubmodule_iff
    (hP : IsClosedRepClass ρ₀ P)
    {z : NumberTheory.oneCocycleSubmodule k G (AdjointModule ρ₀)} :
    NumberTheory.firstCohomologyLinearMk k G (AdjointModule ρ₀) z ∈
        closedCohomologyTangentSubmodule ρ₀ P hP ↔
      P (ArtinLocalAlg.dualNumbers Λ k)
        (GeneralLinearGroup.infinitesimalLiftOfCocycle
          (isAdjointCocycle_of_mem_oneCocycleSubmodule z)) := by
  change deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀
      (NumberTheory.firstCohomologyLinearMk k G (AdjointModule ρ₀) z) ∈
      deformationTangentSubmodule (closedDeformationSubfunctor ρ₀ P hP) ↔ _
  rw [deformationTangentCohomologyLinearEquiv_apply_mk, mem_deformationTangentSubmodule_iff,
    tangentLinearMap_apply_toDualNumbers]
  let ρz : FramedLift ρ₀ (ArtinLocalAlg.dualNumbers Λ k) :=
    (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀ z).val
  have hmk := toDeformationNatTrans_app_apply (Λ := Λ) ρ₀ (ArtinLocalAlg.dualNumbers Λ k) ρz
  have heq : ρz.hom = GeneralLinearGroup.infinitesimalLiftOfCocycle
      (isAdjointCocycle_of_mem_oneCocycleSubmodule z) :=
    MonoidHom.ext (framedTangentCohomologyLinearEquiv_apply_hom (Λ := Λ) ρ₀ z)
  exact (Iff.of_eq (congrArg
    (· ∈ (closedDeformationSubfunctor ρ₀ P hP).obj (ArtinLocalAlg.dualNumbers Λ k)) hmk)).trans
    ((mem_closedDeformationSubfunctor_mk_iff ρ₀ P hP).trans
      (Iff.of_eq (congrArg (P (ArtinLocalAlg.dualNumbers Λ k)) heq)))
/-- Canonical $k$-linear isomorphism $Z^1_P(G, \mathrm{Ad}(\rho_0)) \simeq_k
t_{\mathrm{Lift}_{\rho_0}^P}$. -/
@[expose] noncomputable def closedFramedTangentLinearEquiv (hP : IsClosedRepClass ρ₀ P) :
    closedCocycleTangentSubmodule ρ₀ P hP ≃ₗ[k]
      TangentSpace (closedFramedSubfunctor ρ₀ P hP).toFunctor :=
  (((framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).submoduleMap _).trans
    (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_of_surjective
      (framedTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).surjective _))).trans
    (subfunctorTangentLinearEquiv (closedFramedSubfunctor ρ₀ P hP)).symm
/-- Canonical $k$-linear isomorphism $H^1_P(G, \mathrm{Ad}(\rho_0)) \simeq_k
t_{\mathrm{Def}_{\rho_0}^P}$. -/
@[expose] noncomputable def closedDeformationTangentLinearEquiv (hP : IsClosedRepClass ρ₀ P) :
    closedCohomologyTangentSubmodule ρ₀ P hP ≃ₗ[k]
      TangentSpace (closedDeformationSubfunctor ρ₀ P hP).toFunctor :=
  (((deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).submoduleMap _).trans
    (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_of_surjective
      (deformationTangentCohomologyLinearEquiv (Λ := Λ) ρ₀).surjective _))).trans
    (subfunctorTangentLinearEquiv (closedDeformationSubfunctor ρ₀ P hP)).symm

end SubfunctorsAndTangent

section ConcreteClosedClasses
variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {G : Type uG} [Monoid G] {n : Type*} [DecidableEq n] [Fintype n]

/-- Unramified representation predicate $\forall \gamma \in I,\, \rho(\gamma) = 1$. -/
@[expose] def unramifiedRepPred (I : Submonoid G) {R : Type v} [CommRing R]
    (ρ : G →* GeneralLinearGroup n R) : Prop := ∀ γ ∈ I, ρ γ = 1
/-- The trivial representation `1 : G →* GL_n(R)` satisfies `unramifiedRepPred I` for all `I`. -/
@[simp] theorem unramifiedRepPred_trivialHom (I : Submonoid G) {R : Type v} [CommRing R] :
    unramifiedRepPred I (1 : G →* GeneralLinearGroup n R) := fun _ _ ↦ rfl
/-- Pulling back `ρ : G →* GL_n(R)` along `Prod.fst` is unramified on `{1} × H`. -/
theorem unramifiedRepPred_comp_fst {H : Type*} [Monoid H] {R : Type v} [CommRing R]
    (ρ : G →* GeneralLinearGroup n R) :
    unramifiedRepPred ((⊥ : Submonoid G).prod (⊤ : Submonoid H)) (ρ.comp (MonoidHom.fst G H)) := by
  rintro ⟨g, _⟩ ⟨hg, _⟩
  have hg1 : g = 1 := Submonoid.mem_bot.mp hg
  change ρ g = 1
  rw [hg1, map_one]
/-- `unramifiedRepPred I` forms a Ramakrishna SPQ class when `ρ₀|_I = 1`. -/
theorem isSubobjectProductClosedRepClass_unramified (ρ₀ : G →* GeneralLinearGroup n k)
    (I : Submonoid G) (hI : ∀ γ ∈ I, ρ₀ γ = 1) :
    IsSubobjectProductClosedRepClass Λ ρ₀ (fun R _ _ ρ ↦ unramifiedRepPred I (R := R) ρ) where
  conj_mem {_} _ _ u {_} hρ γ hγ := by rw [conjGlRep_apply, hρ γ hγ, mul_one, mul_inv_cancel]
  residue_mem := hI
  map_mem {_ _} _ _ _ _ _ {_} hρ γ hγ := by rw [MonoidHom.comp_apply, hρ γ hγ, map_one]
  prod_mem {R₁ R₂} _ _ _ _ {ρ₁ ρ₂} h₁ h₂ γ hγ := by
    apply (glProdMulEquiv n R₁ R₂).injective
    rw [map_one]
    exact Prod.ext ((map_fst_prodGlRep ρ₁ ρ₂ γ).trans (h₁ γ hγ))
      ((map_snd_prodGlRep ρ₁ ρ₂ γ).trans (h₂ γ hγ))
  of_injective_map {R S} _ _ _ _ ι hι {ρ} hρ γ hγ := by
    have hmap := hρ γ hγ
    rw [MonoidHom.comp_apply] at hmap
    apply Units.ext
    ext i j
    apply hι
    have hij := congrArg (fun M : GeneralLinearGroup n S ↦ (M : Matrix n n S) i j) hmap
    change ι ((ρ γ : Matrix n n R) i j) =
      ((1 : GeneralLinearGroup n S) : Matrix n n S) i j at hij
    rw [hij]
    simp only [GeneralLinearGroup.coe_one, Matrix.one_apply]
    split_ifs
    · exact (map_one ι).symm
    · exact (map_zero ι).symm
/-- `unramifiedRepPred I` is a closed representation class on `ArtinLocalAlg Λ k`. -/
theorem isClosedRepClass_unramified (ρ₀ : G →* GeneralLinearGroup n k) (I : Submonoid G)
    (hI : ∀ γ ∈ I, ρ₀ γ = 1) : IsClosedRepClass (Λ := Λ) ρ₀ (fun _ ρ ↦ unramifiedRepPred I ρ) :=
  (isSubobjectProductClosedRepClass_unramified (Λ := Λ) ρ₀ I hI).toIsClosedRepClass
/-- Unconditional SPQ class witness #1: `unramifiedRepPred I` on `1 : G →* GL_n(k)`. -/
theorem isSubobjectProductClosedRepClass_unramified_trivial (I : Submonoid G) :
    IsSubobjectProductClosedRepClass Λ (1 : G →* GeneralLinearGroup n k)
      (fun R _ _ ρ ↦ unramifiedRepPred I (R := R) ρ) :=
  isSubobjectProductClosedRepClass_unramified 1 I (fun _ _ ↦ rfl)
/-- Unconditional closed representation class witness #1: `unramifiedRepPred I` on `1`. -/
theorem isClosedRepClass_unramified_trivial (I : Submonoid G) :
    IsClosedRepClass (Λ := Λ) (1 : G →* GeneralLinearGroup n k) (fun _ ρ ↦ unramifiedRepPred I ρ) :=
  isClosedRepClass_unramified 1 I (fun _ _ ↦ rfl)
/-- `closedDeformationSubfunctor` for `unramifiedRepPred I` equals `unramifiedSubfunctor`. -/
@[simp] theorem closedDeformationSubfunctor_unramified_eq (ρ₀ : G →* GeneralLinearGroup n k)
    (I : Submonoid G) (hI : ∀ γ ∈ I, ρ₀ γ = 1) :
    closedDeformationSubfunctor ρ₀ (fun _ ρ ↦ unramifiedRepPred I ρ)
        (isClosedRepClass_unramified ρ₀ I hI) = unramifiedSubfunctor (Λ := Λ) ρ₀ I hI := by
  ext A x
  let xA : Deformation ρ₀ A := x
  obtain ⟨ρ, rfl⟩ := Deformation.mk_surjective xA
  exact (mem_closedDeformationSubfunctor_mk_iff _ _ _).trans
    (mem_unramifiedSubfunctor_mk_iff ρ₀ I hI).symm

/-- Fixed-determinant representation predicate $\det(\rho(g)) = \iota_R(\chi(g))$. -/
@[expose] def fixedDetRepPred (χ : G →* Λˣ) {R : Type v} [CommRing R] [Algebra Λ R]
    (ρ : G →* GeneralLinearGroup n R) : Prop :=
  ∀ g : G, GeneralLinearGroup.det (ρ g) = Units.map (algebraMap Λ R).toMonoidHom (χ g)
/-- The trivial representation `1 : G →* GL_n(R)` satisfies `fixedDetRepPred 1`. -/
@[simp] theorem fixedDetRepPred_trivialHom {R : Type v} [CommRing R] [Algebra Λ R] :
    fixedDetRepPred (1 : G →* Λˣ) (1 : G →* GeneralLinearGroup n R) := fun _ ↦ by simp
/-- In rank `1`, the scalar representation attached to `χ : G →* Λˣ` satisfies `fixedDetRepPred χ`.
-/
theorem fixedDetRepPred_scalar_fin_one (χ : G →* Λˣ) {R : Type v} [CommRing R] [Algebra Λ R] :
    fixedDetRepPred χ
      ((GeneralLinearGroup.scalar (Fin 1)).comp
        ((Units.map (algebraMap Λ R).toMonoidHom).comp χ)) := fun g ↦ by
  apply Units.ext
  simp
/-- `fixedDetRepPred χ` forms a Ramakrishna SPQ class when `χ` lifts `det ∘ ρ₀`. -/
theorem isSubobjectProductClosedRepClass_fixedDet (ρ₀ : G →* GeneralLinearGroup n k) (χ : G →* Λˣ)
    (hχ : ∀ g : G, Units.map (algebraMap Λ k).toMonoidHom (χ g) = GeneralLinearGroup.det (ρ₀ g)) :
    IsSubobjectProductClosedRepClass Λ ρ₀ (fun R _ _ ρ ↦ fixedDetRepPred χ (R := R) ρ) where
  conj_mem {_} _ _ u {_} hρ g := by
    rw [conjGlRep_apply, map_mul, map_mul, map_inv, hρ g, mul_comm (GeneralLinearGroup.det u),
      mul_inv_cancel_right]
  residue_mem g := (hχ g).symm
  map_mem {R S} _ _ _ _ φ {ρ} hρ g := by
    apply Units.ext
    have hg := congrArg Units.val (hρ g)
    have hmat : ((GeneralLinearGroup.map φ.toRingHom (ρ g)).val : Matrix n n S) =
        φ.toRingHom.mapMatrix (ρ g).val := rfl
    change ((GeneralLinearGroup.map φ.toRingHom (ρ g)).val).det = algebraMap Λ S (χ g : Λ)
    rw [hmat, ← RingHom.map_det]
    exact (congrArg φ hg).trans (φ.commutes (χ g : Λ))
  prod_mem {R₁ R₂} _ _ _ _ {ρ₁ ρ₂} h₁ h₂ g := by
    apply Units.ext
    apply Prod.ext
    · have hmat1 : (RingHom.fst R₁ R₂).mapMatrix (prodGlRep ρ₁ ρ₂ g).val =
          (GeneralLinearGroup.map (RingHom.fst R₁ R₂) (prodGlRep ρ₁ ρ₂ g)).val := rfl
      change RingHom.fst R₁ R₂ (prodGlRep ρ₁ ρ₂ g : Matrix n n (R₁ × R₂)).det =
        algebraMap Λ R₁ (χ g : Λ)
      rw [RingHom.map_det, hmat1, map_fst_prodGlRep]
      exact congrArg Units.val (h₁ g)
    · have hmat2 : (RingHom.snd R₁ R₂).mapMatrix (prodGlRep ρ₁ ρ₂ g).val =
          (GeneralLinearGroup.map (RingHom.snd R₁ R₂) (prodGlRep ρ₁ ρ₂ g)).val := rfl
      change RingHom.snd R₁ R₂ (prodGlRep ρ₁ ρ₂ g : Matrix n n (R₁ × R₂)).det =
        algebraMap Λ R₂ (χ g : Λ)
      rw [RingHom.map_det, hmat2, map_snd_prodGlRep]
      exact congrArg Units.val (h₂ g)
  of_injective_map {R S} _ _ _ _ ι hι {ρ} hρ g := by
    apply Units.ext
    apply hι
    have hg := congrArg Units.val (hρ g)
    have hmat : ((GeneralLinearGroup.map ι.toRingHom (ρ g)).val : Matrix n n S) =
        ι.toRingHom.mapMatrix (ρ g).val := rfl
    change ((GeneralLinearGroup.map ι.toRingHom (ρ g)).val).det = algebraMap Λ S (χ g : Λ) at hg
    rw [hmat, ← RingHom.map_det] at hg
    exact hg.trans (ι.commutes (χ g : Λ)).symm
/-- `fixedDetRepPred χ` is a closed representation class on `ArtinLocalAlg Λ k`. -/
theorem isClosedRepClass_fixedDet (ρ₀ : G →* GeneralLinearGroup n k) (χ : G →* Λˣ)
    (hχ : ∀ g : G, Units.map (algebraMap Λ k).toMonoidHom (χ g) = GeneralLinearGroup.det (ρ₀ g)) :
    IsClosedRepClass (Λ := Λ) ρ₀ (fun _ ρ ↦ fixedDetRepPred χ ρ) :=
  (isSubobjectProductClosedRepClass_fixedDet ρ₀ χ hχ).toIsClosedRepClass
/-- Unconditional SPQ class witness #2: `fixedDetRepPred 1` on `1 : G →* GL_n(k)`. -/
theorem isSubobjectProductClosedRepClass_fixedDet_trivial :
    IsSubobjectProductClosedRepClass Λ (1 : G →* GeneralLinearGroup n k)
      (fun R _ _ ρ ↦ fixedDetRepPred (1 : G →* Λˣ) (R := R) ρ) :=
  isSubobjectProductClosedRepClass_fixedDet 1 1 (fun _ ↦ by simp)
/-- Unconditional closed representation class witness #2: `fixedDetRepPred 1` on `1`. -/
theorem isClosedRepClass_fixedDet_trivial :
    IsClosedRepClass (Λ := Λ) (1 : G →* GeneralLinearGroup n k)
      (fun _ ρ ↦ fixedDetRepPred (1 : G →* Λˣ) ρ) :=
  isClosedRepClass_fixedDet 1 1 (fun _ ↦ by simp)
/-- `closedDeformationSubfunctor` for `fixedDetRepPred χ` equals `fixedDetSubfunctor`. -/
theorem closedDeformationSubfunctor_fixedDet_eq (ρ₀ : G →* GeneralLinearGroup n k)
    (χ : G →* Λˣ)
    (hχ : ∀ g : G, Units.map (algebraMap Λ k).toMonoidHom (χ g) = GeneralLinearGroup.det (ρ₀ g)) :
    closedDeformationSubfunctor ρ₀ (fun _ ρ ↦ fixedDetRepPred χ ρ)
        (isClosedRepClass_fixedDet ρ₀ χ hχ) = fixedDetSubfunctor (Λ := Λ) ρ₀ χ hχ := by
  ext A x
  let xA : Deformation ρ₀ A := x
  obtain ⟨ρ, rfl⟩ := Deformation.mk_surjective xA
  exact (mem_closedDeformationSubfunctor_mk_iff _ _ _).trans
    (mem_fixedDetSubfunctor_mk_iff ρ₀ χ hχ).symm

/-- Polynomial-identity representation predicate $\forall s \in S,\, Q_s(\rho(s)) = 0$ in $M_n(R)$.
-/
@[expose]
def polyIdentityRepPred (S : Set G) (Q : G → Polynomial Λ) {R : Type v} [CommRing R] [Algebra Λ R]
    (ρ : G →* GeneralLinearGroup n R) : Prop :=
  ∀ s ∈ S, Polynomial.aeval (ρ s : Matrix n n R) (Q s) = 0
/-- `1 : G →* GL_n(R)` satisfies the unipotent polynomial relation `X - 1 = 0` on any `S`. -/
@[simp] theorem polyIdentityRepPred_X_sub_one_trivialHom (S : Set G) {R : Type v} [CommRing R]
    [Algebra Λ R] : polyIdentityRepPred S (fun _ ↦ Polynomial.X - (1 : Polynomial Λ))
      (1 : G →* GeneralLinearGroup n R) := fun _ _ ↦ by simp
/-- Every representation involutive on `S` (`ρ s ^ 2 = 1`) satisfies `X ^ 2 - 1 = 0` on `S`. -/
theorem polyIdentityRepPred_X_sq_sub_one_of_sq_eq_one (S : Set G) {R : Type v} [CommRing R]
    [Algebra Λ R] {ρ : G →* GeneralLinearGroup n R} (hρ : ∀ s ∈ S, ρ s ^ 2 = 1) :
    polyIdentityRepPred S (fun _ ↦ Polynomial.X ^ 2 - (1 : Polynomial Λ)) ρ := by
  intro s hs
  rw [map_sub, map_pow, map_one, Polynomial.aeval_X, ← Units.val_pow_eq_pow_val, hρ s hs,
    Units.val_one, sub_self]
private def matrixConjAlgHom {R : Type v} [CommRing R] [Algebra Λ R]
    (u : GeneralLinearGroup n R) : Matrix n n R →ₐ[Λ] Matrix n n R where
  toFun X := u.val * X * u.inv
  map_one' := (mul_one u.val).symm ▸ u.val_inv
  map_mul' X Y := by
    have hassoc : (u.val * X * u.inv) * (u.val * Y * u.inv) =
        u.val * X * (u.inv * u.val) * Y * u.inv := by simp only [mul_assoc]
    rw [hassoc, u.inv_val, mul_one]
    simp only [mul_assoc]
  map_zero' := by simp
  map_add' X Y := by rw [mul_add, add_mul]
  commutes' r := by rw [(Algebra.commutes r u.val).symm, mul_assoc, u.val_inv, mul_one]
/-- `polyIdentityRepPred S Q` forms a Ramakrishna SPQ class when `Q s` annihilates `ρ₀ s` on `S`. -/
theorem isSubobjectProductClosedRepClass_polyIdentity (ρ₀ : G →* GeneralLinearGroup n k)
    (S : Set G) (Q : G → Polynomial Λ)
    (hQ : ∀ s ∈ S, Polynomial.aeval (ρ₀ s : Matrix n n k) (Q s) = 0) :
    IsSubobjectProductClosedRepClass Λ ρ₀ (fun R _ _ ρ ↦ polyIdentityRepPred S Q (R := R) ρ) where
  conj_mem {R} _ _ u {ρ} hρ s hs := by
    have hval : ((conjGlRep u ρ s : GeneralLinearGroup n R) : Matrix n n R) =
        matrixConjAlgHom (Λ := Λ) u (ρ s : Matrix n n R) := rfl
    rw [hval, Polynomial.aeval_algHom_apply, hρ s hs, map_zero]
  residue_mem := hQ
  map_mem {R R'} _ _ _ _ φ {ρ} hρ s hs := by
    have hval : ((GeneralLinearGroup.map φ.toRingHom (ρ s) : GeneralLinearGroup n R') :
        Matrix n n R') = φ.mapMatrix (ρ s : Matrix n n R) := rfl
    change Polynomial.aeval ((GeneralLinearGroup.map φ.toRingHom (ρ s) : GeneralLinearGroup n R') :
      Matrix n n R') (Q s) = 0
    rw [hval, Polynomial.aeval_algHom_apply, hρ s hs, map_zero]
  prod_mem {R₁ R₂} _ _ _ _ {ρ₁ ρ₂} h₁ h₂ s hs := by
    let π₁ : R₁ × R₂ →ₐ[Λ] R₁ := AlgHom.fst Λ R₁ R₂
    let π₂ : R₁ × R₂ →ₐ[Λ] R₂ := AlgHom.snd Λ R₁ R₂
    have e₁ : π₁.mapMatrix (Polynomial.aeval (prodGlRep ρ₁ ρ₂ s : Matrix n n (R₁ × R₂)) (Q s)) =
        0 := by
      have hf1 : π₁.mapMatrix (prodGlRep ρ₁ ρ₂ s : Matrix n n (R₁ × R₂)) =
          (ρ₁ s : Matrix n n R₁) := congrArg Units.val (map_fst_prodGlRep ρ₁ ρ₂ s)
      rw [← Polynomial.aeval_algHom_apply, hf1, h₁ s hs]
    have e₂ : π₂.mapMatrix (Polynomial.aeval (prodGlRep ρ₁ ρ₂ s : Matrix n n (R₁ × R₂)) (Q s)) =
        0 := by
      have hf2 : π₂.mapMatrix (prodGlRep ρ₁ ρ₂ s : Matrix n n (R₁ × R₂)) =
          (ρ₂ s : Matrix n n R₂) := congrArg Units.val (map_snd_prodGlRep ρ₁ ρ₂ s)
      rw [← Polynomial.aeval_algHom_apply, hf2, h₂ s hs]
    ext i j
    · exact congrFun (congrFun e₁ i) j
    · exact congrFun (congrFun e₂ i) j
  of_injective_map {R R'} _ _ _ _ ι hι {ρ} hρ s hs := by
    ext i j
    apply hι
    have hs' := hρ s hs
    have hval : ((GeneralLinearGroup.map ι.toRingHom (ρ s) : GeneralLinearGroup n R') :
        Matrix n n R') = ι.mapMatrix (ρ s : Matrix n n R) := rfl
    change Polynomial.aeval ((GeneralLinearGroup.map ι.toRingHom (ρ s) : GeneralLinearGroup n R') :
      Matrix n n R') (Q s) = 0 at hs'
    rw [hval, Polynomial.aeval_algHom_apply] at hs'
    exact (congrFun (congrFun hs' i) j).trans (map_zero ι).symm
/-- `polyIdentityRepPred S Q` is a closed representation class on `ArtinLocalAlg Λ k`. -/
theorem isClosedRepClass_polyIdentity (ρ₀ : G →* GeneralLinearGroup n k) (S : Set G)
    (Q : G → Polynomial Λ) (hQ : ∀ s ∈ S, Polynomial.aeval (ρ₀ s : Matrix n n k) (Q s) = 0) :
    IsClosedRepClass (Λ := Λ) ρ₀ (fun _ ρ ↦ polyIdentityRepPred S Q ρ) :=
  (isSubobjectProductClosedRepClass_polyIdentity ρ₀ S Q hQ).toIsClosedRepClass

/-- Framed upper-triangular (Borel-ordinary) subfunctor $\mathrm{Lift}_{\rho_0}^{\mathrm{Borel}}$.
-/
@[expose] def upperTriangularFramedSubfunctor {m : ℕ} (ρ₀ : G →* GeneralLinearGroup (Fin m) k)
    (_hρ₀ : ∀ g : G, ∀ i j : Fin m, j < i → (ρ₀ g : Matrix (Fin m) (Fin m) k) i j = 0) :
    Subfunctor (framedDeformationFunctor (Λ := Λ) ρ₀) where
  obj A := { ρ : (framedDeformationFunctor (Λ := Λ) ρ₀).obj A |
    ∀ g : G, ∀ i j : Fin m, j < i →
      ((ρ : FramedLift ρ₀ A).hom g : Matrix (Fin m) (Fin m) A.obj.left) i j = 0 }
  map {A B} f ρ hρ g i j hij := by
    let ρA : FramedLift ρ₀ A := ρ
    change ((FramedLift.map f ρA).hom g : Matrix (Fin m) (Fin m) B.obj.left) i j = 0
    rw [FramedLift.map_hom_apply, GeneralLinearGroup.map_apply, hρ g i j hij, map_zero]
/-- `upperTriangularFramedSubfunctor ρ₀ hρ₀` is a strong deformation condition. -/
@[expose] scoped instance instIsStrongDeformationConditionUpperTriangularFramedSubfunctor {m : ℕ}
    (ρ₀ : G →* GeneralLinearGroup (Fin m) k)
    (hρ₀ : ∀ g : G, ∀ i j : Fin m, j < i → (ρ₀ g : Matrix (Fin m) (Fin m) k) i j = 0) :
    IsStrongDeformationCondition (upperTriangularFramedSubfunctor (Λ := Λ) ρ₀ hρ₀) where
  nonempty_residue := ⟨residueFramedLift ρ₀, fun g i j hij ↦
    (congrArg (fun M : GeneralLinearGroup (Fin m) k ↦ (M : Matrix (Fin m) (Fin m) k) i j)
      (residueFramedLift_hom_apply (Λ := Λ) ρ₀ g)).trans (hρ₀ g i j hij)⟩
  mem_pullback_of_surjective {A' A'' _} f g hg w h1 h2 γ i j hij := by
    let wP : FramedLift ρ₀ (ArtinLocalAlg.pullback f g hg) := w
    have h1' : ((FramedLift.map (ArtinLocalAlg.pullbackFst f g hg) wP).hom γ :
        Matrix (Fin m) (Fin m) A'.obj.left) i j = 0 := h1 γ i j hij
    have h2' : ((FramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) wP).hom γ :
        Matrix (Fin m) (Fin m) A''.obj.left) i j = 0 := h2 γ i j hij
    rw [FramedLift.map_hom_apply, GeneralLinearGroup.map_apply] at h1' h2'
    exact Subtype.ext (Prod.ext
      ((ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg
        ((wP.hom γ : Matrix (Fin m) (Fin m) _) i j)).symm.trans h1')
      ((ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg
        ((wP.hom γ : Matrix (Fin m) (Fin m) _) i j)).symm.trans h2'))
end ConcreteClosedClasses

private lemma single01_mul_single01 (k : Type*) [Field k] (a b : k) :
    Matrix.single (0 : Fin 3) (1 : Fin 3) a * Matrix.single (0 : Fin 3) (1 : Fin 3) b =
      (0 : Matrix (Fin 3) (Fin 3) k) := by
  rw [Matrix.single_mul_single_of_ne]
  simp
private def upperShearFinThree (k : Type*) [Field k] :
    Multiplicative ℤ →* GeneralLinearGroup (Fin 3) k where
  toFun g :=
    let r : ℤ := Multiplicative.toAdd g
    { val := 1 + Matrix.single (0 : Fin 3) (1 : Fin 3) (r : k)
      inv := 1 + Matrix.single (0 : Fin 3) (1 : Fin 3) (-(r : k))
      val_inv := by
        rw [add_mul, one_mul, mul_add, mul_one, single01_mul_single01, add_zero, add_assoc,
          ← Matrix.single_add, neg_add_cancel, Matrix.single_zero, add_zero]
      inv_val := by
        rw [add_mul, one_mul, mul_add, mul_one, single01_mul_single01, add_zero, add_assoc,
          ← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero] }
  map_one' := by
    apply Units.ext
    change (1 : Matrix (Fin 3) (Fin 3) k) +
      Matrix.single (0 : Fin 3) (1 : Fin 3) ((0 : ℤ) : k) = 1
    simp
  map_mul' g₁ g₂ := by
    apply Units.ext
    let r₁ : ℤ := Multiplicative.toAdd g₁
    let r₂ : ℤ := Multiplicative.toAdd g₂
    change (1 : Matrix (Fin 3) (Fin 3) k) +
        Matrix.single (0 : Fin 3) (1 : Fin 3) (((r₁ + r₂ : ℤ) : k)) =
      (1 + Matrix.single (0 : Fin 3) (1 : Fin 3) (r₁ : k)) *
        (1 + Matrix.single (0 : Fin 3) (1 : Fin 3) (r₂ : k))
    rw [Int.cast_add, add_mul, one_mul, mul_add, mul_one, single01_mul_single01, add_zero,
      add_assoc, ← Matrix.single_add, add_comm (r₂ : k)]

/-- **Sharpness of strict-congruence conjugation invariance**: over every field `k` at rank `3`,
`upperTriangularFramedSubfunctor` is not invariant under `kerAugmentationGL (Fin 3) (k[ε])`. -/
theorem exists_upperTriangular_not_conj_kerAugmentationGL (k : Type v) [Field k] :
    ∃ (ρ₀ : Multiplicative ℤ →* GeneralLinearGroup (Fin 3) k)
      (hρ₀ : ∀ g, ∀ i j : Fin 3, j < i → (ρ₀ g : Matrix (Fin 3) (Fin 3) k) i j = 0)
      (ρ : FramedLift ρ₀ (ArtinLocalAlg.dualNumbers k k))
      (u : kerAugmentationGL (Fin 3) (ArtinLocalAlg.dualNumbers k k)),
      (ρ : (framedDeformationFunctor (Λ := k) ρ₀).obj (ArtinLocalAlg.dualNumbers k k)) ∈
        (upperTriangularFramedSubfunctor (Λ := k) ρ₀ hρ₀).obj (ArtinLocalAlg.dualNumbers k k) ∧
      (u • ρ : (framedDeformationFunctor (Λ := k) ρ₀).obj (ArtinLocalAlg.dualNumbers k k)) ∉
        (upperTriangularFramedSubfunctor (Λ := k) ρ₀ hρ₀).obj (ArtinLocalAlg.dualNumbers k k) := by
  let ρ₀ := upperShearFinThree k
  have hρ₀ : ∀ g, ∀ i j : Fin 3, j < i → (ρ₀ g : Matrix (Fin 3) (Fin 3) k) i j = 0 := by
    intro g i j hij
    let r : ℤ := Multiplicative.toAdd g
    change ((1 : Matrix (Fin 3) (Fin 3) k) +
      Matrix.single (0 : Fin 3) (1 : Fin 3) (r : k)) i j = 0
    have hne : i ≠ j := ne_of_gt hij
    have hi0 : i ≠ 0 := by omega
    rw [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add]
    dsimp [Matrix.single]
    split_ifs with h
    · exact absurd h.1 hi0.symm
    · rfl
  let D := ArtinLocalAlg.dualNumbers k k
  let MatD := Matrix (Fin 3) (Fin 3) D.obj.left
  have hres : (residueFramedLift (Λ := k) ρ₀ :
      (framedDeformationFunctor (Λ := k) ρ₀).obj (ArtinLocalAlg.residue k k)) ∈
      (upperTriangularFramedSubfunctor (Λ := k) ρ₀ hρ₀).obj (ArtinLocalAlg.residue k k) :=
    fun g i j hij ↦
      (congrArg (fun M : GeneralLinearGroup (Fin 3) k ↦ (M : Matrix (Fin 3) (Fin 3) k) i j)
        (residueFramedLift_hom_apply (Λ := k) ρ₀ g)).trans (hρ₀ g i j hij)
  let ρ : FramedLift ρ₀ D :=
    FramedLift.map (ArtinLocalAlg.fromResidueDualNumbers k k) (residueFramedLift (Λ := k) ρ₀)
  have hρ : (ρ : (framedDeformationFunctor (Λ := k) ρ₀).obj D) ∈
      (upperTriangularFramedSubfunctor (Λ := k) ρ₀ hρ₀).obj D :=
    (upperTriangularFramedSubfunctor (Λ := k) ρ₀ hρ₀).map
      (ArtinLocalAlg.fromResidueDualNumbers k k) hres
  let eVal : D.obj.left := (ε : k[ε])
  let E : MatD := Matrix.single 2 0 eVal
  have hE : ∀ i j : Fin 3, E i j ∈ maximalIdeal D.obj.left := by
    intro i j
    rw [ArtinLocalAlg.mem_maximalIdeal_dualNumbers_iff]
    dsimp [E, Matrix.single]
    split_ifs
    · exact fst_inr k (1 : k)
    · exact fst_zero
  let u : kerAugmentationGL (Fin 3) D := oneAddMaximal D E hE
  refine ⟨ρ₀, hρ₀, ρ, u, hρ, fun hbad ↦ ?_⟩
  let g₁ : Multiplicative ℤ := Multiplicative.ofAdd 1
  have h21_zero : ((u • ρ).hom g₁ : MatD) 2 1 = 0 := hbad g₁ 2 1 (by simp)
  have hmul_gl : (u • ρ).hom g₁ * u.1 = u.1 * ρ.hom g₁ := by
    rw [FramedLift.smul_hom_apply, inv_mul_cancel_right]
  have hmul : ((u • ρ).hom g₁ : MatD) * (u.1 : MatD) = (u.1 : MatD) * (ρ.hom g₁ : MatD) := by
    simpa only [Units.val_mul] using congrArg Units.val hmul_gl
  have hlhs : (((u • ρ).hom g₁ : MatD) * (u.1 : MatD)) 2 1 = 0 := by
    rw [val_coe_oneAddMaximal D E hE, mul_add, mul_one, Matrix.add_apply, h21_zero, zero_add,
      Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hl0 : E l 1 = 0 := by simp [E, Matrix.single]
    rw [hl0, mul_zero]
  have hrhs : ((u.1 : MatD) * (ρ.hom g₁ : MatD)) 2 1 = eVal := by
    have hρ01 : (ρ.hom g₁ : MatD) 0 1 = 1 := by
      change ((FramedLift.map (ArtinLocalAlg.fromResidueDualNumbers k k)
        (residueFramedLift (Λ := k) ρ₀)).hom g₁ : MatD) 0 1 = 1
      rw [FramedLift.map_hom_apply, GeneralLinearGroup.map_apply]
      have hres01 : ((residueFramedLift (Λ := k) ρ₀).hom g₁ :
          Matrix (Fin 3) (Fin 3) (ArtinLocalAlg.residue k k).obj.left) 0 1 = 1 :=
        (congrArg (fun M : GeneralLinearGroup (Fin 3) k ↦ (M : Matrix (Fin 3) (Fin 3) k) 0 1)
          (residueFramedLift_hom_apply (Λ := k) ρ₀ g₁)).trans (by
            change ((1 : Matrix (Fin 3) (Fin 3) k) +
              Matrix.single (0 : Fin 3) (1 : Fin 3) ((1 : ℤ) : k)) 0 1 = 1
            simp)
      rw [hres01, map_one]
    have hρ21 : (ρ.hom g₁ : MatD) 2 1 = 0 := hρ g₁ 2 1 (by simp)
    rw [val_coe_oneAddMaximal D E hE, add_mul, one_mul, Matrix.add_apply, hρ21, zero_add,
      Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 3)]
    · rw [show E 2 0 = eVal from Matrix.single_apply_same 2 0 eVal, hρ01, mul_one]
    · intro l _ hl0
      have hs : E 2 l = 0 := by simp [E, Matrix.single, hl0.symm]
      rw [hs, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ (0 : Fin 3)) hmem
  have heps0 : (ε : k[ε]) = 0 :=
    hrhs.symm.trans ((congrFun (congrFun hmul 2) 1).symm.trans hlhs)
  exact DualNumber.eps_ne_zero (R := k) heps0
end RamakrishnaClosedClass

/-! ### 2. Regular Hodge–Tate filtrations on $\mathrm{End}_K(V)$ -/

section RegularHodgeTateFiltration

/-- Filtration-preserving endomorphism submodule $\mathrm{Fil}^0\mathrm{End}_K(V)$. -/
@[expose] def endFilZeroSubmodule {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    (Fil : ℤ → Submodule K V) : Submodule K (V →ₗ[K] V) where
  carrier := { f : V →ₗ[K] V | ∀ m : ℤ, ∀ v ∈ Fil m, f v ∈ Fil m }
  add_mem' {_ _} hf hg m v hv := Submodule.add_mem _ (hf m v hv) (hg m v hv)
  zero_mem' m _ _ := Submodule.zero_mem (Fil m)
  smul_mem' c {_} hf m v hv := Submodule.smul_mem _ c (hf m v hv)
/-- Membership criterion for `endFilZeroSubmodule Fil`. -/
@[grind =] theorem mem_endFilZeroSubmodule_iff {K V : Type*} [CommSemiring K]
    [AddCommMonoid V] [Module K V] {Fil : ℤ → Submodule K V} {f : V →ₗ[K] V} :
    f ∈ endFilZeroSubmodule Fil ↔ ∀ m : ℤ, ∀ v ∈ Fil m, f v ∈ Fil m := Iff.rfl
/-- The identity endomorphism `1 = LinearMap.id` belongs to `endFilZeroSubmodule Fil`. -/
theorem one_mem_endFilZeroSubmodule {K V : Type*} [CommSemiring K] [AddCommMonoid V]
    [Module K V] (Fil : ℤ → Submodule K V) : (1 : V →ₗ[K] V) ∈ endFilZeroSubmodule Fil :=
  fun _ _ hv ↦ hv
/-- `endFilZeroSubmodule Fil` is closed under endomorphism composition. -/
theorem mul_mem_endFilZeroSubmodule {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    {Fil : ℤ → Submodule K V} {f g : V →ₗ[K] V} (hf : f ∈ endFilZeroSubmodule Fil)
    (hg : g ∈ endFilZeroSubmodule Fil) : f * g ∈ endFilZeroSubmodule Fil :=
  fun m v hv ↦ hf m (g v) (hg m v hv)

/-- Lower-triangular matrix submodule $\{M \in M_n(K) \mid \forall i < j,\, M_{ij} = 0\}$. -/
@[expose] def lowerTriangularMatrixSubmodule (K : Type*) [Semiring K] (n : ℕ) :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := { M : Matrix (Fin n) (Fin n) K | ∀ i j : Fin n, i < j → M i j = 0 }
  add_mem' {_ _} hM hN i j hij := by rw [Matrix.add_apply, hM i j hij, hN i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c {_} hM i j hij := by rw [Matrix.smul_apply, hM i j hij, smul_zero]
/-- Membership criterion for `lowerTriangularMatrixSubmodule K n`. -/
@[grind =] theorem mem_lowerTriangularMatrixSubmodule_iff {K : Type*} [Semiring K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) K} :
    M ∈ lowerTriangularMatrixSubmodule K n ↔ ∀ i j : Fin n, i < j → M i j = 0 := Iff.rfl

/-- Multi-embedding filtration-preserving submodule $\prod_\tau \mathrm{Fil}_\tau^0\mathrm{End}_K$.
-/
@[expose] def piEndFilZeroSubmodule {K ι : Type*} [CommSemiring K] {V : ι → Type*}
    [∀ τ, AddCommMonoid (V τ)] [∀ τ, Module K (V τ)] (Fil : ∀ τ : ι, ℤ → Submodule K (V τ)) :
    Submodule K (∀ τ : ι, V τ →ₗ[K] V τ) :=
  Submodule.pi Set.univ fun τ ↦ endFilZeroSubmodule (Fil τ)
/-- Coordinatewise membership criterion for `piEndFilZeroSubmodule Fil`. -/
@[grind =] theorem mem_piEndFilZeroSubmodule_iff {K ι : Type*} [CommSemiring K]
    {V : ι → Type*} [∀ τ, AddCommMonoid (V τ)] [∀ τ, Module K (V τ)]
    {Fil : ∀ τ : ι, ℤ → Submodule K (V τ)} {f : ∀ τ : ι, V τ →ₗ[K] V τ} :
    f ∈ piEndFilZeroSubmodule Fil ↔ ∀ τ : ι, f τ ∈ endFilZeroSubmodule (Fil τ) := by
  simp [piEndFilZeroSubmodule]

/-- **General adapted-basis matrix characterization**: when `Fil` is adapted to `(b, w)`,
`f ∈ endFilZeroSubmodule Fil` iff `(LinearMap.toMatrix b b f) i j = 0` whenever `w i < w j`. -/
theorem mem_endFilZeroSubmodule_iff_toMatrix_of_isAdaptedZBasis
    {K V I : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V] [Fintype I] [DecidableEq I]
    {Fil : ℤ → Submodule K V} {b : Module.Basis I K V} {w : I → ℤ}
    (hadapt : Submodule.IsAdaptedZBasis Fil b w) {f : V →ₗ[K] V} :
    f ∈ endFilZeroSubmodule Fil ↔
      ∀ i j : I, w i < w j → LinearMap.toMatrix b b f i j = 0 := by
  have hrepr := (Submodule.isAdaptedZBasis_iff_repr b w).mp hadapt
  refine ⟨fun hf i j hwij ↦ ?_, fun hM m v hv ↦ ?_⟩
  · have hbj : b j ∈ Fil (w j) := by
      rw [hadapt (w j)]
      exact Submodule.subset_span (Set.mem_image_of_mem b (le_refl (w j)))
    rw [LinearMap.toMatrix_apply]
    exact (hrepr (w j) (f (b j))).mp (hf (w j) (b j) hbj) i hwij
  · rw [hadapt m] at hv
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by
        rw [map_add]
        exact Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ by
        rw [map_smul]
        exact Submodule.smul_mem _ c hx) hv
    rintro _ ⟨j, hmj, rfl⟩
    rw [hrepr m (f (b j))]
    intro i hwi
    rw [← LinearMap.toMatrix_apply]
    exact hM i j (lt_of_lt_of_le hwi hmj)

/-- **Regular Hodge–Tate lower-triangular criterion** under `StrictMono w`. -/
theorem mem_endFilZeroSubmodule_iff_lowerTriangular_of_strictMono
    {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V] {n : ℕ}
    {Fil : ℤ → Submodule K V} {b : Module.Basis (Fin n) K V} {w : Fin n → ℤ}
    (hadapt : Submodule.IsAdaptedZBasis Fil b w) (hw : StrictMono w) {f : V →ₗ[K] V} :
    f ∈ endFilZeroSubmodule Fil ↔
      LinearMap.toMatrix b b f ∈ lowerTriangularMatrixSubmodule K n := by
  rw [mem_endFilZeroSubmodule_iff_toMatrix_of_isAdaptedZBasis hadapt,
    mem_lowerTriangularMatrixSubmodule_iff]
  exact forall₂_congr fun _ _ ↦ by rw [hw.lt_iff_lt]

/-- Canonical $K$-linear equivalence
$\mathrm{Fil}^0\mathrm{End}_K(V) \simeq_K \mathrm{LowerTri}_n(K)$ for `StrictMono w`. -/
@[expose] noncomputable def endFilZeroEquivLowerTriangular
    {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {n : ℕ} {Fil : ℤ → Submodule K V}
    (b : Module.Basis (Fin n) K V) {w : Fin n → ℤ} (hadapt : Submodule.IsAdaptedZBasis Fil b w)
    (hw : StrictMono w) : endFilZeroSubmodule Fil ≃ₗ[K] lowerTriangularMatrixSubmodule K n := by
  have hmap : (endFilZeroSubmodule Fil).map (LinearMap.toMatrix b b).toLinearMap =
      lowerTriangularMatrixSubmodule K n := by
    ext M
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    refine ⟨fun ⟨f, hf, hfM⟩ ↦ ?_, fun hM ↦ ⟨(LinearMap.toMatrix b b).symm M, ?_, ?_⟩⟩
    · rw [← hfM]
      exact (mem_endFilZeroSubmodule_iff_lowerTriangular_of_strictMono hadapt hw).mp hf
    · rw [mem_endFilZeroSubmodule_iff_lowerTriangular_of_strictMono hadapt hw,
        LinearEquiv.apply_symm_apply]
      exact hM
    · exact (LinearMap.toMatrix b b).apply_symm_apply M
  exact ((LinearMap.toMatrix b b).submoduleMap (endFilZeroSubmodule Fil)).trans
    (LinearEquiv.ofEq _ _ hmap)

private abbrev LowerTriIdx (n : ℕ) : Type := { p : Fin n × Fin n // p.2 ≤ p.1 }
private def lowerTriangularPiEquiv (K : Type*) [Semiring K] (n : ℕ) :
    (LowerTriIdx n → K) ≃ₗ[K] lowerTriangularMatrixSubmodule K n where
  toFun c := ⟨Matrix.of fun i j ↦ if h : j ≤ i then c ⟨(i, j), h⟩ else 0,
    fun i j hij ↦ by simp [not_le_of_gt hij]⟩
  invFun M p := M.1 p.1.1 p.1.2
  map_add' c₁ c₂ := Subtype.ext (Matrix.ext fun i j ↦
    if h : j ≤ i then by simp [h] else by simp [h])
  map_smul' r c := Subtype.ext (Matrix.ext fun i j ↦
    if h : j ≤ i then by simp [h] else by simp [h])
  left_inv c := funext fun p ↦ by simp [p.2]
  right_inv M := Subtype.ext (Matrix.ext fun i j ↦
    if h : j ≤ i then by simp [h] else by simp [h, M.2 i j (lt_of_not_ge h)])

private lemma card_lowerTriIdx (n : ℕ) : Fintype.card (LowerTriIdx n) = n * (n + 1) / 2 := by
  let L : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  let U : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let D : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 = p.2
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hdisj_LU : Disjoint L U := Finset.disjoint_filter.mpr fun _ _ hle hlt ↦ not_lt_of_ge hle hlt
  have hunion_LU : L ∪ U = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, L, U]
    exact ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt p.2 p.1⟩
  have hdisj_DS : Disjoint D S := Finset.disjoint_filter.mpr fun _ _ heq hlt ↦ ne_of_gt hlt heq
  have hunion_DS : D ∪ S = L := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, D, S, L]
    exact ⟨fun h ↦ h.elim (fun heq ↦ le_of_eq heq.symm) le_of_lt,
      fun hle ↦ (lt_or_eq_of_le hle).symm.imp Eq.symm id⟩
  have hcard_D : D.card = n := by
    have hbij : D.card = (Finset.univ : Finset (Fin n)).card :=
      Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h1 ↦ Prod.ext h1
          ((Finset.mem_filter.mp hp₁).2.symm.trans (h1.trans (Finset.mem_filter.mp hp₂).2)))
        (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    rw [hbij, Finset.card_fin]
  have hcard_US : U.card = S.card :=
    Finset.card_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, Prod.swap_swap p⟩)
  have hsum1 : L.card + U.card = n * n := by
    rw [← Finset.card_union_of_disjoint hdisj_LU, hunion_LU, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have hsum2 : D.card + S.card = L.card := by
    rw [← Finset.card_union_of_disjoint hdisj_DS, hunion_DS]
  have htwo_L : 2 * L.card = n * (n + 1) := by
    have hnn : n * (n + 1) = n * n + n := by ring
    omega
  have hdiv : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' ⟨L.card, htwo_L.symm⟩
  rw [Fintype.card_subtype]
  change L.card = n * (n + 1) / 2
  omega

/-- Exact dimension of `lowerTriangularMatrixSubmodule K n`: $\frac{n(n + 1)}{2}$. -/
@[simp] theorem finrank_lowerTriangularMatrixSubmodule (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (lowerTriangularMatrixSubmodule K n) = n * (n + 1) / 2 := by
  rw [← (lowerTriangularPiEquiv K n).finrank_eq, Module.finrank_pi, card_lowerTriIdx]
/-- **Dimension of $\mathrm{Fil}^0\mathrm{End}_K(V)$ for regular Hodge–Tate weights**. -/
theorem finrank_endFilZeroSubmodule_of_strictMono {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {n : ℕ} {Fil : ℤ → Submodule K V} (b : Module.Basis (Fin n) K V) {w : Fin n → ℤ}
    (hadapt : Submodule.IsAdaptedZBasis Fil b w) (hw : StrictMono w) :
    Module.finrank K (endFilZeroSubmodule Fil) = n * (n + 1) / 2 := by
  rw [(endFilZeroEquivLowerTriangular b hadapt hw).finrank_eq,
    finrank_lowerTriangularMatrixSubmodule]
/-- Binomial-coefficient form: $\dim_K \mathrm{Fil}^0\mathrm{End}_K(V) = \binom{n + 1}{2}$. -/
theorem finrank_endFilZeroSubmodule_eq_choose_of_strictMono {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {n : ℕ} {Fil : ℤ → Submodule K V} (b : Module.Basis (Fin n) K V) {w : Fin n → ℤ}
    (hadapt : Submodule.IsAdaptedZBasis Fil b w) (hw : StrictMono w) :
    Module.finrank K (endFilZeroSubmodule Fil) = (n + 1).choose 2 := by
  rw [finrank_endFilZeroSubmodule_of_strictMono b hadapt hw, Nat.choose_two_right,
    Nat.add_sub_cancel, Nat.mul_comm]
/-- **Exact Hodge–Tate tangent quotient dimension**: for `StrictMono w`,
$\dim_K(\mathrm{End}_K(V) / \mathrm{Fil}^0\mathrm{End}_K(V)) = \frac{n(n - 1)}{2}$. -/
theorem finrank_quotient_endFilZeroSubmodule_of_strictMono {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {n : ℕ} {Fil : ℤ → Submodule K V} (b : Module.Basis (Fin n) K V) {w : Fin n → ℤ}
    (hadapt : Submodule.IsAdaptedZBasis Fil b w) (hw : StrictMono w) :
    Module.finrank K ((V →ₗ[K] V) ⧸ endFilZeroSubmodule Fil) = n * (n - 1) / 2 := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : FiniteDimensional K (V →ₗ[K] V) := Module.Finite.equiv (LinearMap.toMatrix b b).symm
  have htot : Module.finrank K (V →ₗ[K] V) = n ^ 2 := by
    rw [(LinearMap.toMatrix b b).finrank_eq, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one, sq]
  have hsum := Submodule.finrank_quotient_add_finrank (endFilZeroSubmodule Fil)
  rw [htot, finrank_endFilZeroSubmodule_eq_choose_of_strictMono b hadapt hw] at hsum
  have hbinom := Nat.choose_two_add_choose_succ_two n
  have hq : Module.finrank K ((V →ₗ[K] V) ⧸ endFilZeroSubmodule Fil) = n.choose 2 := by omega
  rw [hq, Nat.choose_two_right]
/-- Binomial-coefficient form: $\dim_K(\mathrm{End}_K(V) / \mathrm{Fil}^0\mathrm{End}_K(V)) =
\binom{n}{2}$. -/
theorem finrank_quotient_endFilZeroSubmodule_eq_choose_of_strictMono {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ} {Fil : ℤ → Submodule K V} (b : Module.Basis (Fin n) K V)
    {w : Fin n → ℤ} (hadapt : Submodule.IsAdaptedZBasis Fil b w) (hw : StrictMono w) :
    Module.finrank K ((V →ₗ[K] V) ⧸ endFilZeroSubmodule Fil) = n.choose 2 := by
  rw [finrank_quotient_endFilZeroSubmodule_of_strictMono b hadapt hw, Nat.choose_two_right]

/-- Canonical $K$-linear equivalence identifying the quotient by `piEndFilZeroSubmodule Fil` with
$\prod_\tau (\mathrm{End}_K(V_\tau) / \mathrm{Fil}_\tau^0\mathrm{End}_K(V_\tau))$. -/
@[expose]
noncomputable def piQuotientEndFilZeroLinearEquiv {K ι : Type*} [CommRing K] {V : ι → Type*}
    [∀ τ, AddCommGroup (V τ)] [∀ τ, Module K (V τ)] (Fil : ∀ τ : ι, ℤ → Submodule K (V τ)) :
    ((∀ τ : ι, V τ →ₗ[K] V τ) ⧸ piEndFilZeroSubmodule Fil) ≃ₗ[K]
      ∀ τ : ι, (V τ →ₗ[K] V τ) ⧸ endFilZeroSubmodule (Fil τ) := by
  let proj : (∀ τ : ι, V τ →ₗ[K] V τ) →ₗ[K]
      ∀ τ : ι, (V τ →ₗ[K] V τ) ⧸ endFilZeroSubmodule (Fil τ) :=
    LinearMap.pi fun τ ↦ (endFilZeroSubmodule (Fil τ)).mkQ.comp (LinearMap.proj τ)
  have hker : LinearMap.ker proj = piEndFilZeroSubmodule Fil := by
    ext f
    simp [proj, funext_iff, mem_piEndFilZeroSubmodule_iff]
  have hsurj : Function.Surjective proj := fun q ↦ by
    choose g hg using fun τ ↦ Submodule.Quotient.mk_surjective _ (q τ)
    exact ⟨g, funext fun τ ↦ hg τ⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (proj.quotKerEquivOfSurjective hsurj)
/-- **Multi-embedding regular Hodge–Tate quotient dimension**: $d_{\mathrm{loc}} \cdot
\frac{n(n - 1)}{2}$. -/
theorem finrank_quotient_piEndFilZeroSubmodule_of_strictMono {K : Type*} [Field K] {d_loc n : ℕ}
    {V : Fin d_loc → Type*} [∀ τ, AddCommGroup (V τ)] [∀ τ, Module K (V τ)]
    {Fil : ∀ τ : Fin d_loc, ℤ → Submodule K (V τ)}
    (b : ∀ τ : Fin d_loc, Module.Basis (Fin n) K (V τ)) {w : Fin d_loc → Fin n → ℤ}
    (hadapt : ∀ τ : Fin d_loc, Submodule.IsAdaptedZBasis (Fil τ) (b τ) (w τ))
    (hw : ∀ τ : Fin d_loc, StrictMono (w τ)) :
    Module.finrank K ((∀ τ : Fin d_loc, V τ →ₗ[K] V τ) ⧸ piEndFilZeroSubmodule Fil) =
      d_loc * (n * (n - 1) / 2) := by
  have : ∀ τ : Fin d_loc, Module.Finite K ((V τ →ₗ[K] V τ) ⧸ endFilZeroSubmodule (Fil τ)) :=
    fun τ ↦ by
      have : FiniteDimensional K (V τ) := Module.Finite.of_basis (b τ)
      have : FiniteDimensional K (V τ →ₗ[K] V τ) :=
        Module.Finite.equiv (LinearMap.toMatrix (b τ) (b τ)).symm
      infer_instance
  rw [(piQuotientEndFilZeroLinearEquiv Fil).finrank_eq, Module.finrank_pi_fintype]
  have hterm : ∀ τ : Fin d_loc,
      Module.finrank K ((V τ →ₗ[K] V τ) ⧸ endFilZeroSubmodule (Fil τ)) = n * (n - 1) / 2 :=
    fun τ ↦ finrank_quotient_endFilZeroSubmodule_of_strictMono (b τ) (hadapt τ) (hw τ)
  simp [hterm]

/-- For $n \ge 2$, any constant weight `fun _ : Fin n ↦ w₀` is NOT `StrictMono`. -/
theorem not_strictMono_const_fin_of_two_le {n : ℕ} (hn : 2 ≤ n) (w₀ : ℤ) :
    ¬ StrictMono (fun _ : Fin n ↦ w₀) :=
  fun hw ↦ lt_irrefl w₀ (hw (show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ by simp))
/-- For any constant weight `w = fun _ ↦ w₀` adapted to `(Fil, b)`, `endFilZeroSubmodule Fil = ⊤`.
-/
theorem endFilZeroSubmodule_eq_top_of_const_weight {K V : Type*} [CommSemiring K]
    [AddCommMonoid V] [Module K V] {n : ℕ} {Fil : ℤ → Submodule K V} (b : Module.Basis (Fin n) K V)
    (w₀ : ℤ) (hadapt : Submodule.IsAdaptedZBasis Fil b (fun _ : Fin n ↦ w₀)) :
    endFilZeroSubmodule Fil = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [mem_endFilZeroSubmodule_iff_toMatrix_of_isAdaptedZBasis hadapt]
  exact fun _ _ hlt ↦ absurd hlt (lt_irrefl w₀)
/-- **Irregular-weight sharpness**: for $n \ge 2$ and constant weight, the Hodge quotient has
dimension $0 \neq \frac{n(n - 1)}{2}$. -/
theorem finrank_quotient_endFilZeroSubmodule_const_ne_of_two_le {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ} (hn : 2 ≤ n) {Fil : ℤ → Submodule K V}
    (b : Module.Basis (Fin n) K V) (w₀ : ℤ)
    (hadapt : Submodule.IsAdaptedZBasis Fil b (fun _ : Fin n ↦ w₀)) :
    Module.finrank K ((V →ₗ[K] V) ⧸ endFilZeroSubmodule Fil) = 0 ∧
      Module.finrank K ((V →ₗ[K] V) ⧸ endFilZeroSubmodule Fil) ≠ n * (n - 1) / 2 := by
  have h0 : Module.finrank K ((V →ₗ[K] V) ⧸ endFilZeroSubmodule Fil) = 0 := by
    rw [endFilZeroSubmodule_eq_top_of_const_weight b w₀ hadapt]
    exact Module.finrank_zero_of_subsingleton
  refine ⟨h0, ?_⟩
  rw [h0]
  have hmul : 2 ≤ n * (n - 1) := by
    have hm1 : 1 ≤ n - 1 := by omega
    nlinarith
  omega

end RegularHodgeTateFiltration

/-! ### 3. Bloch–Kato $H^1_f$ exact sequence and Kisin's crystalline dimension formula -/

section CrystallineDimension

/-- Bloch–Kato crystalline tangent complex realizing the $4$-term exact sequence
$0 \to H^0 \xrightarrow{\iota} D_{\mathrm{cris}} \xrightarrow{\alpha} D_{\mathrm{cris}} \times
(H_{\mathrm{dR}}/\mathrm{Fil}^0) \xrightarrow{\partial} H^1_f \to 0$ (Kisin 2009, Theorem 3.3.8). -/
structure CrystallineTangentComplex (k : Type*) [Field k] (n d_loc : ℕ)
    (H0 : Type*) [AddCommGroup H0] [Module k H0] [FiniteDimensional k H0]
    (Dcris : Type*) [AddCommGroup Dcris] [Module k Dcris] [FiniteDimensional k Dcris]
    (HdRMod : Type*) [AddCommGroup HdRMod] [Module k HdRMod] [FiniteDimensional k HdRMod]
    (H1f : Type*) [AddCommGroup H1f] [Module k H1f] [FiniteDimensional k H1f] where
  /-- Inclusion $\iota : H^0 \hookrightarrow D_{\mathrm{cris}}$. -/
  ι : H0 →ₗ[k] Dcris
  /-- Comparison map $\alpha : D_{\mathrm{cris}} \to D_{\mathrm{cris}} \times
  (H_{\mathrm{dR}}/\mathrm{Fil}^0)$. -/
  α : Dcris →ₗ[k] Dcris × HdRMod
  /-- Boundary map $\partial : D_{\mathrm{cris}} \times (H_{\mathrm{dR}}/\mathrm{Fil}^0)
  \twoheadrightarrow H^1_f$. -/
  boundary : (Dcris × HdRMod) →ₗ[k] H1f
  /-- Injectivity of $\iota$. -/
  injective_ι : Function.Injective ι
  /-- Exactness $\ker(\alpha) = \mathrm{range}(\iota)$ at $D_{\mathrm{cris}}$. -/
  exact_ι_α : Function.Exact ι α
  /-- Exactness $\ker(\partial) = \mathrm{range}(\alpha)$. -/
  exact_α_boundary : Function.Exact α boundary
  /-- Surjectivity of $\partial$ onto $H^1_f$. -/
  surjective_boundary : Function.Surjective boundary
  /-- Regular Hodge–Tate quotient dimension $d_{\mathrm{loc}} \cdot \frac{n(n - 1)}{2}$. -/
  finrank_hdRMod : Module.finrank k HdRMod = d_loc * (n * (n - 1) / 2)

namespace CrystallineTangentComplex

/-- Canonical constructor producing a `CrystallineTangentComplex` from $D_{\mathrm{cris}}$,
regular adapted filtrations $(\mathrm{Fil}_\tau)$ on $V$, `oneSubPhi`, and `ι_dR`. -/
@[expose] noncomputable def ofComparison {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {n d_loc : ℕ} (Dcris : Type*) [AddCommGroup Dcris] [Module k Dcris]
    [FiniteDimensional k Dcris] {Fil : Fin d_loc → ℤ → Submodule k V}
    (b : Fin d_loc → Module.Basis (Fin n) k V) {w : Fin d_loc → Fin n → ℤ}
    (hadapt : ∀ τ : Fin d_loc, Submodule.IsAdaptedZBasis (Fil τ) (b τ) (w τ))
    (hw : ∀ τ : Fin d_loc, StrictMono (w τ)) (oneSubPhi : Dcris →ₗ[k] Dcris)
    (ι_dR : Dcris →ₗ[k] ((Fin d_loc → (V →ₗ[k] V)) ⧸ piEndFilZeroSubmodule Fil)) :
    CrystallineTangentComplex k n d_loc (LinearMap.ker (oneSubPhi.prod ι_dR)) Dcris
      ((Fin d_loc → (V →ₗ[k] V)) ⧸ piEndFilZeroSubmodule Fil)
      ((Dcris × ((Fin d_loc → (V →ₗ[k] V)) ⧸ piEndFilZeroSubmodule Fil)) ⧸
        LinearMap.range (oneSubPhi.prod ι_dR)) where
  ι := (LinearMap.ker (oneSubPhi.prod ι_dR)).subtype
  α := oneSubPhi.prod ι_dR
  boundary := (LinearMap.range (oneSubPhi.prod ι_dR)).mkQ
  injective_ι := Subtype.val_injective
  exact_ι_α x := ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.2⟩
  exact_α_boundary y := by
    change Submodule.Quotient.mk y = (0 : _ ⧸ LinearMap.range (oneSubPhi.prod ι_dR)) ↔
      ∃ x, (oneSubPhi.prod ι_dR) x = y
    rw [Submodule.Quotient.mk_eq_zero]
    rfl
  surjective_boundary := Submodule.mkQ_surjective _
  finrank_hdRMod := finrank_quotient_piEndFilZeroSubmodule_of_strictMono b hadapt hw

section Formulas
variable {k : Type*} [Field k] {n d_loc : ℕ}
  {H0 : Type*} [AddCommGroup H0] [Module k H0] [FiniteDimensional k H0]
  {Dcris : Type*} [AddCommGroup Dcris] [Module k Dcris] [FiniteDimensional k Dcris]
  {HdRMod : Type*} [AddCommGroup HdRMod] [Module k HdRMod] [FiniteDimensional k HdRMod]
  {H1f : Type*} [AddCommGroup H1f] [Module k H1f] [FiniteDimensional k H1f]

/-- **Unframed Bloch–Kato crystalline tangent formula**: $\dim_k D_{\mathrm{cris}}$ cancels, giving
$\dim_k H^1_f = \dim_k H^0 + d_{\mathrm{loc}} \cdot \frac{n(n - 1)}{2}$. -/
theorem finrank_h1f_eq (D : CrystallineTangentComplex k n d_loc H0 Dcris HdRMod H1f) :
    Module.finrank k H1f = Module.finrank k H0 + d_loc * (n * (n - 1) / 2) := by
  have hrn_α := D.α.finrank_range_add_finrank_ker
  rw [D.exact_ι_α.linearMap_ker_eq, LinearMap.finrank_range_of_inj D.injective_ι] at hrn_α
  have hrn_bdry := D.boundary.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr D.surjective_boundary, finrank_top,
    D.exact_α_boundary.linearMap_ker_eq, Module.finrank_prod, D.finrank_hdRMod] at hrn_bdry
  omega
/-- Specialization of `finrank_h1f_eq` to $d_{\mathrm{loc}} = 1$: $\dim_k H^1_f = \dim_k H^0 +
\frac{n(n - 1)}{2}$. -/
theorem finrank_h1f_eq_of_d_loc_one
    (D : CrystallineTangentComplex k n 1 H0 Dcris HdRMod H1f) :
    Module.finrank k H1f = Module.finrank k H0 + n * (n - 1) / 2 := by
  rw [D.finrank_h1f_eq, one_mul]
/-- **Kisin's framed crystalline dimension formula (Kisin 2009, Theorem 3.3.8)**: for
$\dim_k H^0 \le n^2$, $(n^2 - \dim_k H^0) + \dim_k H^1_f = n^2 + d_{\mathrm{loc}} \cdot
\frac{n(n - 1)}{2}$. -/
theorem framed_crystalline_dim_eq (D : CrystallineTangentComplex k n d_loc H0 Dcris HdRMod H1f)
    (hH0 : Module.finrank k H0 ≤ n ^ 2) :
    (n ^ 2 - Module.finrank k H0) + Module.finrank k H1f =
      n ^ 2 + d_loc * (n * (n - 1) / 2) := by
  have h1 := D.finrank_h1f_eq
  omega

private def adjointToMatrixLinearEquiv {G : Type*} [Monoid G]
    (ρ₀ : G →* GeneralLinearGroup (Fin n) k) :
    AdjointModule ρ₀ ≃ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun x := x.toMatrix
  invFun M := ⟨M⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
private lemma finrank_adjointModule_eq_sq {G : Type*} [Monoid G]
    (ρ₀ : G →* GeneralLinearGroup (Fin n) k) : Module.finrank k (AdjointModule ρ₀) = n ^ 2 := by
  rw [(adjointToMatrixLinearEquiv ρ₀).finrank_eq, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one, sq]
/-- Any `H0` embedding $k$-linearly into `AdjointModule ρ₀` satisfies $\dim_k H^0 \le n^2$. -/
theorem finrank_h0_le_sq_of_injective_adjoint {G : Type*} [Monoid G]
    (_D : CrystallineTangentComplex k n d_loc H0 Dcris HdRMod H1f)
    (ρ₀ : G →* GeneralLinearGroup (Fin n) k) (j : H0 →ₗ[k] AdjointModule ρ₀)
    (hj : Function.Injective j) : Module.finrank k H0 ≤ n ^ 2 := by
  have : FiniteDimensional k (AdjointModule ρ₀) :=
    Module.Finite.equiv (adjointToMatrixLinearEquiv ρ₀).symm
  rw [← finrank_adjointModule_eq_sq ρ₀, ← LinearMap.finrank_range_of_inj hj]
  exact Submodule.finrank_le (LinearMap.range j)
/-- Subtraction-free framed tangent space dimension: $\dim_k((\mathrm{Ad}(\rho_0)/\mathrm{im}(j))
\times H^1_f) = n^2 + d_{\mathrm{loc}} \cdot \frac{n(n - 1)}{2}$. -/
theorem finrank_framed_tangent_prod_eq {G : Type*} [Monoid G]
    (D : CrystallineTangentComplex k n d_loc H0 Dcris HdRMod H1f)
    (ρ₀ : G →* GeneralLinearGroup (Fin n) k) (j : H0 →ₗ[k] AdjointModule ρ₀)
    (hj : Function.Injective j) :
    Module.finrank k ((AdjointModule ρ₀ ⧸ LinearMap.range j) × H1f) =
      n ^ 2 + d_loc * (n * (n - 1) / 2) := by
  have : FiniteDimensional k (AdjointModule ρ₀) :=
    Module.Finite.equiv (adjointToMatrixLinearEquiv ρ₀).symm
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range j)
  rw [finrank_adjointModule_eq_sq ρ₀, LinearMap.finrank_range_of_inj hj] at hquot
  have hfr := D.framed_crystalline_dim_eq (D.finrank_h0_le_sq_of_injective_adjoint ρ₀ j hj)
  rw [Module.finrank_prod]
  omega

/-- **Generic-fiber framed crystalline Krull dimension** over a field `E`. -/
theorem isRegularLocalRing_and_ringKrullDim_framed_field
    (D : CrystallineTangentComplex k n d_loc H0 Dcris HdRMod H1f)
    (hH0 : Module.finrank k H0 ≤ n ^ 2) (E : Type*) [Field E] {R : Type*} [CommRing R]
    (e : R ≃+* MvPowerSeries (Fin ((n ^ 2 - Module.finrank k H0) + Module.finrank k H1f)) E) :
    IsRegularLocalRing R ∧ ringKrullDim R = (n ^ 2 + d_loc * (n * (n - 1) / 2) : ℕ) := by
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, ?_⟩
  rw [ringKrullDim_eq_of_ringEquiv e, MvPowerSeries.ringKrullDim_of_field E, Nat.card_fin,
    D.framed_crystalline_dim_eq hH0]
/-- **Generic-fiber unframed crystalline Krull dimension** over a field `E`. -/
theorem isRegularLocalRing_and_ringKrullDim_unframed_field
    (D : CrystallineTangentComplex k n d_loc H0 Dcris HdRMod H1f) (E : Type*) [Field E]
    {R : Type*} [CommRing R] (e : R ≃+* MvPowerSeries (Fin (Module.finrank k H1f)) E) :
    IsRegularLocalRing R ∧
      ringKrullDim R = (Module.finrank k H0 + d_loc * (n * (n - 1) / 2) : ℕ) := by
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, ?_⟩
  rw [ringKrullDim_eq_of_ringEquiv e, MvPowerSeries.ringKrullDim_of_field E, Nat.card_fin,
    D.finrank_h1f_eq]
/-- **Integral DVR framed crystalline Krull dimension** over a discrete valuation ring `O`. -/
theorem isRegularLocalRing_and_ringKrullDim_framed_dvr
    (D : CrystallineTangentComplex k n d_loc H0 Dcris HdRMod H1f)
    (hH0 : Module.finrank k H0 ≤ n ^ 2)
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {R : Type*} [CommRing R]
    (e : R ≃+* MvPowerSeries (Fin ((n ^ 2 - Module.finrank k H0) + Module.finrank k H1f)) O) :
    IsRegularLocalRing R ∧ ringKrullDim R = (n ^ 2 + d_loc * (n * (n - 1) / 2) + 1 : ℕ) := by
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, ?_⟩
  rw [ringKrullDim_eq_of_ringEquiv e, MvPowerSeries.ringKrullDim_of_isDiscreteValuationRing,
    Nat.card_fin, D.framed_crystalline_dim_eq hH0]
  push_cast
  rfl

end Formulas
end CrystallineTangentComplex

section ConcreteModels

/-- Standard regular decreasing filtration on `Fin n → k` with weights $w(s) = s$. -/
@[expose]
noncomputable def stdRegularFil (k : Type*) [Field k] (n : ℕ) : ℤ → Submodule k (Fin n → k) :=
  fun m ↦ Submodule.span k ((Pi.basisFun k (Fin n)) '' { s : Fin n | m ≤ (s.1 : ℤ) })
/-- Standard multi-embedding Hodge tangent quotient on `Fin n → k` across `Fin d_loc`. -/
abbrev StdHodgeQuot (k : Type*) [Field k] (n d_loc : ℕ) : Type _ :=
  (Fin d_loc → ((Fin n → k) →ₗ[k] (Fin n → k))) ⧸
    piEndFilZeroSubmodule (fun _ : Fin d_loc ↦ stdRegularFil k n)
/-- Comparison map `(id, 0)` on `Matrix (Fin n) (Fin n) k` with trivial invariant kernel. -/
noncomputable abbrev trivialInvariantsComparisonMap (k : Type*) [Field k] (n d_loc : ℕ) :
    Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k × StdHodgeQuot k n d_loc :=
  (LinearMap.id : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k).prod
    (0 : Matrix (Fin n) (Fin n) k →ₗ[k] StdHodgeQuot k n d_loc)
/-- Concrete Bloch–Kato crystalline tangent model over any field `k` with $H^0 = 0$. -/
@[expose]
noncomputable def trivialInvariantsCrystallineComplex (k : Type*) [Field k] (n d_loc : ℕ) :
    CrystallineTangentComplex k n d_loc
      (LinearMap.ker (trivialInvariantsComparisonMap k n d_loc)) (Matrix (Fin n) (Fin n) k)
      (StdHodgeQuot k n d_loc)
      ((Matrix (Fin n) (Fin n) k × StdHodgeQuot k n d_loc) ⧸
        LinearMap.range (trivialInvariantsComparisonMap k n d_loc)) :=
  CrystallineTangentComplex.ofComparison (Matrix (Fin n) (Fin n) k)
    (fun _ ↦ Pi.basisFun k (Fin n)) (fun _ _ ↦ rfl) (fun _ _ _ h ↦ Int.ofNat_lt.mpr h)
    LinearMap.id 0
/-- `trivialInvariantsCrystallineComplex k n d_loc` has $\dim_k H^0 = 0$. -/
@[simp] theorem finrank_h0_trivialInvariantsCrystallineComplex (k : Type*) [Field k]
    (n d_loc : ℕ) :
    Module.finrank k (LinearMap.ker (trivialInvariantsComparisonMap k n d_loc)) = 0 := by
  have hbot : LinearMap.ker (trivialInvariantsComparisonMap k n d_loc) = ⊥ := by
    ext M
    simp [trivialInvariantsComparisonMap]
  rw [hbot, finrank_bot]
/-- Over `ℚ` at $(n, d_{\mathrm{loc}}) = (2, 1)$ with $H^0 = 0$, $\dim_{\mathbb{Q}} H^1_f = 1$
and framed dimension $(4 - 0) + 1 = 5$. -/
theorem finrank_h1f_trivialInvariantsCrystallineComplex_rat :
    Module.finrank ℚ ((Matrix (Fin 2) (Fin 2) ℚ × StdHodgeQuot ℚ 2 1) ⧸
        LinearMap.range (trivialInvariantsComparisonMap ℚ 2 1)) = 1 ∧
      (2 ^ 2 - 0) + Module.finrank ℚ ((Matrix (Fin 2) (Fin 2) ℚ × StdHodgeQuot ℚ 2 1) ⧸
        LinearMap.range (trivialInvariantsComparisonMap ℚ 2 1)) = 5 := by
  have h1 := (trivialInvariantsCrystallineComplex ℚ 2 1).finrank_h1f_eq
  rw [finrank_h0_trivialInvariantsCrystallineComplex] at h1
  norm_num at h1
  refine ⟨h1, ?_⟩
  rw [h1]
  norm_num
/-- Over `ZMod p` (`p` prime) at $(n, d_{\mathrm{loc}}) = (3, 2)$ with $H^0 = 0$,
$\dim_{\mathbb{F}_p} H^1_f = 6$ and framed dimension $(9 - 0) + 6 = 15$. -/
theorem finrank_h1f_trivialInvariantsCrystallineComplex_zmod (p : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) ((Matrix (Fin 3) (Fin 3) (ZMod p) × StdHodgeQuot (ZMod p) 3 2) ⧸
        LinearMap.range (trivialInvariantsComparisonMap (ZMod p) 3 2)) = 6 ∧
      (3 ^ 2 - 0) + Module.finrank (ZMod p)
        ((Matrix (Fin 3) (Fin 3) (ZMod p) × StdHodgeQuot (ZMod p) 3 2) ⧸
          LinearMap.range (trivialInvariantsComparisonMap (ZMod p) 3 2)) = 15 := by
  have h1 := (trivialInvariantsCrystallineComplex (ZMod p) 3 2).finrank_h1f_eq
  rw [finrank_h0_trivialInvariantsCrystallineComplex] at h1
  norm_num at h1
  refine ⟨h1, ?_⟩
  rw [h1]
  norm_num

/-- Operator $u(M) = M - M_{0,0} I_{m+1}$ on $M_{m+1}(k)$ with kernel $k \cdot I_{m+1}$. -/
@[expose] def scalarKernelEnd (k : Type*) [Field k] (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) k →ₗ[k] Matrix (Fin (m + 1)) (Fin (m + 1)) k where
  toFun M := M - M 0 0 • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k)
  map_add' M N := by
    rw [Matrix.add_apply, add_smul]
    abel
  map_smul' c M := by
    rw [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, mul_smul, smul_sub]
/-- Diagonal de Rham comparison map sending $M \in M_{m+1}(k)$ to $[(\mathrm{toLin}'(M))_\tau]$. -/
@[expose] noncomputable def diagHodgeComparisonMap (k : Type*) [Field k] (m d_loc : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) k →ₗ[k] StdHodgeQuot k (m + 1) d_loc :=
  (piEndFilZeroSubmodule (fun _ : Fin d_loc ↦ stdRegularFil k (m + 1))).mkQ.comp
    (LinearMap.pi fun _ : Fin d_loc ↦
      (Matrix.toLin' : Matrix (Fin (m + 1)) (Fin (m + 1)) k ≃ₗ[k] _).toLinearMap)
/-- Product comparison map `(scalarKernelEnd, diagHodgeComparisonMap)` with scalar kernel. -/
noncomputable abbrev scalarInvariantsComparisonMap (k : Type*) [Field k] (m d_loc : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) k →ₗ[k]
      Matrix (Fin (m + 1)) (Fin (m + 1)) k × StdHodgeQuot k (m + 1) d_loc :=
  (scalarKernelEnd k m).prod (diagHodgeComparisonMap k m d_loc)
/-- Concrete Bloch–Kato crystalline tangent model with $1$-dimensional scalar invariants
$H^0 = k \cdot I_{m+1}$. -/
@[expose] noncomputable def scalarInvariantsCrystallineComplex (k : Type*) [Field k] (m d_loc : ℕ) :
    CrystallineTangentComplex k (m + 1) d_loc
      (LinearMap.ker (scalarInvariantsComparisonMap k m d_loc))
      (Matrix (Fin (m + 1)) (Fin (m + 1)) k) (StdHodgeQuot k (m + 1) d_loc)
      ((Matrix (Fin (m + 1)) (Fin (m + 1)) k × StdHodgeQuot k (m + 1) d_loc) ⧸
        LinearMap.range (scalarInvariantsComparisonMap k m d_loc)) :=
  CrystallineTangentComplex.ofComparison (Matrix (Fin (m + 1)) (Fin (m + 1)) k)
    (fun _ ↦ Pi.basisFun k (Fin (m + 1))) (fun _ _ ↦ rfl) (fun _ _ _ h ↦ Int.ofNat_lt.mpr h)
    (scalarKernelEnd k m) (diagHodgeComparisonMap k m d_loc)
/-- `scalarInvariantsCrystallineComplex k m d_loc` has $\dim_k H^0 = 1$. -/
@[simp] theorem finrank_h0_scalarInvariantsCrystallineComplex (k : Type*) [Field k]
    (m d_loc : ℕ) :
    Module.finrank k (LinearMap.ker (scalarInvariantsComparisonMap k m d_loc)) = 1 := by
  let K0 := LinearMap.ker (scalarInvariantsComparisonMap k m d_loc)
  have hmem_scalar : ∀ c : k, c • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k) ∈ K0 := fun c ↦ by
    rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero]
    refine ⟨?_, ?_⟩
    · change c • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k) -
        ((c • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k)) 0 0) • 1 = 0
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_self]
    · change Submodule.Quotient.mk (fun _ : Fin d_loc ↦
        Matrix.toLin' (c • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k))) = 0
      rw [Submodule.Quotient.mk_eq_zero, mem_piEndFilZeroSubmodule_iff]
      intro _
      rw [map_smul, Matrix.toLin'_one]
      exact Submodule.smul_mem _ c (one_mem_endFilZeroSubmodule _)
  let e : k ≃ₗ[k] K0 :=
    { toFun := fun c ↦ ⟨c • 1, hmem_scalar c⟩
      invFun := fun M ↦ M.1 0 0
      map_add' := fun c₁ c₂ ↦ Subtype.ext (add_smul c₁ c₂ 1)
      map_smul' := fun r c ↦ Subtype.ext (mul_smul r c 1)
      left_inv := fun c ↦ by simp [Matrix.one_apply_eq]
      right_inv := fun M ↦ by
        apply Subtype.ext
        have hM := (Prod.mk_eq_zero.mp M.2).1
        change M.1 - M.1 0 0 • 1 = 0 at hM
        exact (sub_eq_zero.mp hM).symm }
  rw [← e.finrank_eq, Module.finrank_self]
/-- Over `ℚ` with scalar invariants $\dim_{\mathbb{Q}} H^0 = 1$ at $(n, d_{\mathrm{loc}}) = (2, 2)$,
$\dim_{\mathbb{Q}} H^1_f = 3$ and framed dimension $(4 - 1) + 3 = 6$. -/
theorem finrank_h1f_and_framed_scalarInvariantsCrystallineComplex_rat :
    Module.finrank ℚ (LinearMap.ker (scalarInvariantsComparisonMap ℚ 1 2)) = 1 ∧
      Module.finrank ℚ ((Matrix (Fin 2) (Fin 2) ℚ × StdHodgeQuot ℚ 2 2) ⧸
        LinearMap.range (scalarInvariantsComparisonMap ℚ 1 2)) = 3 ∧
      (2 ^ 2 - 1) + Module.finrank ℚ ((Matrix (Fin 2) (Fin 2) ℚ × StdHodgeQuot ℚ 2 2) ⧸
        LinearMap.range (scalarInvariantsComparisonMap ℚ 1 2)) = 6 := by
  have h0 := finrank_h0_scalarInvariantsCrystallineComplex ℚ 1 2
  have h1 : Module.finrank ℚ ((Matrix (Fin 2) (Fin 2) ℚ × StdHodgeQuot ℚ 2 2) ⧸
      LinearMap.range (scalarInvariantsComparisonMap ℚ 1 2)) = 3 := by
    have heq := (scalarInvariantsCrystallineComplex ℚ 1 2).finrank_h1f_eq
    rw [h0] at heq
    norm_num at heq
    exact heq
  refine ⟨h0, h1, ?_⟩
  rw [h1]
  norm_num
/-- Over `ZMod p` (`p` prime) with scalar invariants $\dim_{\mathbb{F}_p} H^0 = 1$ at
$(n, d_{\mathrm{loc}}) = (3, 2)$, $\dim_{\mathbb{F}_p} H^1_f = 7$ and framed dimension
$(9 - 1) + 7 = 15$. -/
theorem finrank_h1f_and_framed_scalarInvariantsCrystallineComplex_zmod (p : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (LinearMap.ker (scalarInvariantsComparisonMap (ZMod p) 2 2)) = 1 ∧
      Module.finrank (ZMod p) ((Matrix (Fin 3) (Fin 3) (ZMod p) × StdHodgeQuot (ZMod p) 3 2) ⧸
        LinearMap.range (scalarInvariantsComparisonMap (ZMod p) 2 2)) = 7 ∧
      (3 ^ 2 - 1) + Module.finrank (ZMod p)
        ((Matrix (Fin 3) (Fin 3) (ZMod p) × StdHodgeQuot (ZMod p) 3 2) ⧸
          LinearMap.range (scalarInvariantsComparisonMap (ZMod p) 2 2)) = 15 := by
  have h0 := finrank_h0_scalarInvariantsCrystallineComplex (ZMod p) 2 2
  have h1 : Module.finrank (ZMod p)
      ((Matrix (Fin 3) (Fin 3) (ZMod p) × StdHodgeQuot (ZMod p) 3 2) ⧸
        LinearMap.range (scalarInvariantsComparisonMap (ZMod p) 2 2)) = 7 := by
    have heq := (scalarInvariantsCrystallineComplex (ZMod p) 2 2).finrank_h1f_eq
    rw [h0] at heq
    norm_num at heq
    exact heq
  refine ⟨h0, h1, ?_⟩
  rw [h1]
  norm_num

end ConcreteModels
end CrystallineDimension
end PaperLib.GaloisDeformation
