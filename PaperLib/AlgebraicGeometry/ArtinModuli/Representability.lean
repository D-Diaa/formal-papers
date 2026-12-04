module

public import PaperLib.AlgebraicGeometry.Stack.AlgebraicStack
public import PaperLib.AlgebraicGeometry.ArtinModuli.ArtinAxioms
public import PaperLib.AlgebraicGeometry.ArtinModuli.VersalHull
public import Mathlib.RingTheory.PowerSeries.Inverse

import PaperLib.AlgebraicGeometry.ArtinModuli.AlgebraizationProof
import PaperLib.AlgebraicGeometry.ArtinModuli.StackAlgebraize
import PaperLib.AlgebraicGeometry.Sites.Syntomic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Denumerable
import Mathlib.RingTheory.PowerSeries.Ideal

/-!
# Artin's Algebraization Theorem and Artin's Representability Theorem for Algebraic Stacks

Pure-proofs under standard Lean axioms of Artin's Algebraization Theorem (`artin_algebraization`)
over `CommAlgCat` and
Artin's Representability Theorem for Algebraic Stacks (`artin_representability_algebraicStack`)
over `SchPseudofunctor`, together with their formal deformation and stack interfaces, structural
corollaries, base cases, and hypothesis-sharpness counterexamples.

## Main declarations

- Algebraization (`TauCeti.Deformation`): `artinToCommAlg`, `artinRestrict`, `localProRep`,
  `formalDeformationNatTrans`, `IsFormallyVersalElement`, `augQuotientMap`, `IsAlgebraization`,
  `artin_algebraization`, `artin_algebraization_of_miniversalHull`, plus base cases in Lean with
  standard axioms and
  `not_exists_algebraization_powerSeries_rat`, `not_isLimitPreserving_coyoneda_powerSeries_rat`.
- Stack representability (`TauCeti.AlgebraicGeometry`): `IsLimitPreservingStack`,
  `isLimitPreservingStack_discrete_iff`, `stackRSComparison`, `HasStackRimSchlessinger`,
  `stackDeformFunctor`, `HasFiniteDimStackTangentSpaces`, `HasEffectiveFormalDeformations`,
  `IsStackFormallyVersalAt`, `IsStackFormallySmooth`, `HasOpenVersality`,
  `HasOpenFormalSmoothness`, `HasSmallFieldIsoClasses`,
  `artin_representability_algebraicStack`,
  `isAlgebraicStack_of_artin_axioms`, `exists_etale_local_smooth_chart_of_artin_axioms`,
  `isAlgebraicStack_discrete_of_artin_axioms`, plus base cases under standard Lean axioms and
  sharpness
  counterexamples.

## Source correspondence

- Literature: M. Artin, *Algebraization of formal moduli: I*, in *Global Analysis (Papers in Honor
  of K. Kodaira)*, Univ. Tokyo Press (1969), 21–71, Thm. 1.6; Stacks Tag 07X8
  (`artin_algebraization`); M. Artin, *Versal deformations and algebraic stacks*, Invent. Math. 27
  (1974), 165–189, Thm. 5.3; Stacks Tag 07Y1 / 07Y5 (`artin_representability_algebraicStack`).
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v

/-! ### 1. Formal Versality and Artin's Algebraization Theorem -/

namespace TauCeti.Deformation

open scoped Polynomial PowerSeries

section Algebraization

variable (k : Type u) [Field k]

/-- Forgetful functor sending an augmented Artinian local `k`-algebra `A` to `A.obj.left`. -/
def artinToCommAlg : ArtinLocalAlg.{u, u} k k ⥤ CommAlgCat.{u} k where
  obj A := A.obj.left
  map f := f.hom.left
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Explicit definition of `artinToCommAlg`. -/
theorem artinToCommAlg_def : artinToCommAlg k =
    { obj := fun A ↦ A.obj.left, map := fun f ↦ f.hom.left,
      map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl } := rfl

/-- Object evaluation of `artinToCommAlg k` at `A`. -/
@[simp, grind =] theorem artinToCommAlg_obj (A : ArtinLocalAlg.{u, u} k k) :
    (artinToCommAlg k).obj A = A.obj.left := rfl

/-- Morphism evaluation of `artinToCommAlg k` on `f : A ⟶ B`. -/
@[simp, grind =] theorem artinToCommAlg_map {A B : ArtinLocalAlg.{u, u} k k} (f : A ⟶ B) :
    (artinToCommAlg k).map f = f.hom.left := rfl

variable {k}

/-- Restriction of `F : CommAlgCat.{u} k ⥤ Type u` to `ArtinLocalAlg.{u, u} k k`. -/
def artinRestrict (F : CommAlgCat.{u} k ⥤ Type u) : ArtinLocalAlg.{u, u} k k ⥤ Type u :=
  artinToCommAlg k ⋙ F

/-- Explicit formula for `artinRestrict`. -/
theorem artinRestrict_def (F : CommAlgCat.{u} k ⥤ Type u) :
    artinRestrict F = artinToCommAlg k ⋙ F := rfl

/-- Object evaluation of `artinRestrict F` at `A`. -/
@[grind =] theorem artinRestrict_obj (F : CommAlgCat.{u} k ⥤ Type u)
    (A : ArtinLocalAlg.{u, u} k k) : (artinRestrict F).obj A = F.obj A.obj.left := rfl

/-- Morphism evaluation of `artinRestrict F` on `f : A ⟶ B`. -/
@[simp, grind =] theorem artinRestrict_map (F : CommAlgCat.{u} k ⥤ Type u)
    {A B : ArtinLocalAlg.{u, u} k k} (f : A ⟶ B) :
    (artinRestrict F).map f = F.map f.hom.left := rfl

/-- Pro-representable local deformation functor `h_{(R, πR)}` of augmented homs `R ⟶ A`. -/
def localProRep (R : CommAlgCat.{u} k) (πR : R ⟶ CommAlgCat.of k k) :
    ArtinLocalAlg.{u, u} k k ⥤ Type u where
  obj A := {f : R ⟶ A.obj.left // f ≫ A.obj.hom = πR}
  map {_ _} g := TypeCat.ofHom fun f ↦
    ⟨f.1 ≫ g.hom.left, by rw [Category.assoc, g.hom.w, f.2]⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun f ↦ Subtype.ext (Category.comp_id f.1)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun f ↦ Subtype.ext (Category.assoc f.1 _ _)

/-- Explicit object formula for `localProRep`. -/
@[grind =] theorem localProRep_obj (R : CommAlgCat.{u} k) (πR : R ⟶ CommAlgCat.of k k)
    (A : ArtinLocalAlg.{u, u} k k) :
    (localProRep R πR).obj A = {f : R ⟶ A.obj.left // f ≫ A.obj.hom = πR} := rfl

/-- Underlying algebra homomorphism of `(localProRep R πR).map g f`. -/
@[simp, grind =] theorem localProRep_map_apply_val (R : CommAlgCat.{u} k)
    (πR : R ⟶ CommAlgCat.of k k) {A B : ArtinLocalAlg.{u, u} k k} (g : A ⟶ B)
    (f : (localProRep R πR).obj A) : ((localProRep R πR).map g f).1 = f.1 ≫ g.hom.left := rfl

/-- `localProRep R πR` satisfies Schlessinger's connectedness condition `(H0)`. -/
theorem hasSchlessingerH0_localProRep (R : CommAlgCat.{u} k) (πR : R ⟶ CommAlgCat.of k k) :
    HasSchlessingerH0 (localProRep R πR) where
  nonempty_unique_residue := ⟨{
    default := ⟨πR, Category.comp_id πR⟩
    uniq := fun ⟨f, hf⟩ ↦ Subtype.ext ((Category.comp_id f).symm.trans hf) }⟩

/-- Canonical natural transformation `localProRep R πR ⟶ artinRestrict F` from `ξ ∈ F(R)`. -/
def formalDeformationNatTrans (F : CommAlgCat.{u} k ⥤ Type u) {R : CommAlgCat.{u} k}
    (πR : R ⟶ CommAlgCat.of k k) (ξ : F.obj R) : localProRep R πR ⟶ artinRestrict F where
  app _ := TypeCat.ofHom fun f ↦ F.map f.1 ξ
  naturality {_ _} g := ConcreteCategory.hom_ext _ _ fun f ↦ by
    change F.map (f.1 ≫ g.hom.left) ξ = F.map g.hom.left (F.map f.1 ξ)
    rw [CategoryTheory.Functor.map_comp_apply]

/-- Explicit component formula for `formalDeformationNatTrans`. -/
@[simp, grind =] theorem formalDeformationNatTrans_app_apply (F : CommAlgCat.{u} k ⥤ Type u)
    {R : CommAlgCat.{u} k} (πR : R ⟶ CommAlgCat.of k k) (ξ : F.obj R)
    (A : ArtinLocalAlg.{u, u} k k) (f : (localProRep R πR).obj A) :
    (formalDeformationNatTrans F πR ξ).app A f = F.map f.1 ξ := rfl

/-- `ξ ∈ F(R)` is **formally versal** at `(R, πR)` if `formalDeformationNatTrans F πR ξ` is
formally smooth on `ArtinLocalAlg.{u, u} k k`. -/
def IsFormallyVersalElement (F : CommAlgCat.{u} k ⥤ Type u) {R : CommAlgCat.{u} k}
    (πR : R ⟶ CommAlgCat.of k k) (ξ : F.obj R) : Prop :=
  IsFormallySmoothNatTrans (formalDeformationNatTrans F πR ξ)

/-- Explicit unfolding of `IsFormallyVersalElement`. -/
theorem isFormallyVersalElement_def (F : CommAlgCat.{u} k ⥤ Type u) {R : CommAlgCat.{u} k}
    (πR : R ⟶ CommAlgCat.of k k) (ξ : F.obj R) :
    IsFormallyVersalElement F πR ξ =
      IsFormallySmoothNatTrans (formalDeformationNatTrans F πR ξ) := rfl

/-- Characterization of `IsFormallyVersalElement F πR ξ` as formal smoothness of
`formalDeformationNatTrans F πR ξ`. -/
@[grind =] theorem isFormallyVersalElement_iff (F : CommAlgCat.{u} k ⥤ Type u)
    {R : CommAlgCat.{u} k} (πR : R ⟶ CommAlgCat.of k k) (ξ : F.obj R) :
    IsFormallyVersalElement F πR ξ ↔
      IsFormallySmoothNatTrans (formalDeformationNatTrans F πR ξ) := Iff.rfl

/-- Compatibility of `ι : B ⟶ R` with augmentations carries `(ker πB)^n` into `(ker πR)^n`. -/
theorem pow_ker_le_comap_pow_ker {B R : CommAlgCat.{u} k} {πB : B ⟶ CommAlgCat.of k k}
    {πR : R ⟶ CommAlgCat.of k k} {ι : B ⟶ R} (hcomp : ι ≫ πR = πB) (n : ℕ) :
    RingHom.ker πB.hom.toRingHom ^ n ≤
      Ideal.comap ι.hom.toRingHom (RingHom.ker πR.hom.toRingHom ^ n) := by
  refine (Ideal.pow_right_mono ?_ n).trans (Ideal.le_comap_pow ι.hom.toRingHom n)
  intro b hb; rw [Ideal.mem_comap, RingHom.mem_ker]
  exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hcomp) b).trans hb

/-- Canonical quotient ring homomorphism `B ⧸ (ker πB)^(n + 1) →+* R ⧸ (ker πR)^(n + 1)`. -/
noncomputable def augQuotientMap {B R : CommAlgCat.{u} k} {πB : B ⟶ CommAlgCat.of k k}
    {πR : R ⟶ CommAlgCat.of k k} {ι : B ⟶ R} (hcomp : ι ≫ πR = πB) (n : ℕ) :
    (B ⧸ RingHom.ker πB.hom.toRingHom ^ (n + 1)) →+*
      (R ⧸ RingHom.ker πR.hom.toRingHom ^ (n + 1)) :=
  Ideal.quotientMap (RingHom.ker πR.hom.toRingHom ^ (n + 1)) ι.hom.toRingHom
    (pow_ker_le_comap_pow_ker hcomp (n + 1))

/-- Evaluation of `augQuotientMap hcomp n` on a quotient class `Ideal.Quotient.mk _ b`. -/
@[grind =] theorem augQuotientMap_mk {B R : CommAlgCat.{u} k} {πB : B ⟶ CommAlgCat.of k k}
    {πR : R ⟶ CommAlgCat.of k k} {ι : B ⟶ R} (hcomp : ι ≫ πR = πB) (n : ℕ) (b : B) :
    augQuotientMap hcomp n (Ideal.Quotient.mk (RingHom.ker πB.hom.toRingHom ^ (n + 1)) b) =
      Ideal.Quotient.mk (RingHom.ker πR.hom.toRingHom ^ (n + 1)) (ι.hom b) := rfl

/-- An **algebraization** of `ξ ∈ F(R)` at `(R, πR)`: a finite-type `k`-algebra `B`, an
augmentation `πB : B ⟶ k`, `η ∈ F(B)`, and `ι : B ⟶ R` inducing bijections on
`B ⧸ (ker πB)^(n + 1)` and matching `η` with `ξ` on every truncation. -/
@[mk_iff]
structure IsAlgebraization (F : CommAlgCat.{u} k ⥤ Type u) {R : CommAlgCat.{u} k}
    (πR : R ⟶ CommAlgCat.of k k) (ξ : F.obj R) (B : CommAlgCat.{u} k)
    (πB : B ⟶ CommAlgCat.of k k) (η : F.obj B) (ι : B ⟶ R) : Prop where
  /-- The algebraizing `k`-algebra `B` is of finite type over `k`. -/
  finiteType : Algebra.FiniteType k B
  /-- `ι` commutes with the augmentations to `k`. -/
  comp_aug : ι ≫ πR = πB
  /-- `ι` induces bijections on all infinitesimal quotients `B ⧸ (ker πB)^(n + 1)`. -/
  bijective_quotient : ∀ n : ℕ, Function.Bijective (augQuotientMap comp_aug n)
  /-- `η` agrees with `ξ` over every Artinian truncation `R ⧸ (ker πR)^(n + 1)`. -/
  map_quotient_eq : ∀ n : ℕ,
    F.map (ι ≫ CommAlgCat.ofHom
        (Ideal.Quotient.mkₐ k (RingHom.ker πR.hom.toRingHom ^ (n + 1)))) η =
      F.map (CommAlgCat.ofHom
        (Ideal.Quotient.mkₐ k (RingHom.ker πR.hom.toRingHom ^ (n + 1)))) ξ

/-- **Artin's Algebraization Theorem** (Artin 1969, Thm. 1.6; Stacks Tag 07X8): every formally
versal `ξ ∈ F(R)` of a limit-preserving `F : CommAlgCat.{u} k ⥤ Type u` over a complete
Noetherian local `k`-algebra `(R, πR)` with residue field `k` admits an algebraization. -/
theorem artin_algebraization
    (F : CommAlgCat.{u} k ⥤ Type u) [CommAlgCat.IsLimitPreserving F]
    (R : CommAlgCat.{u} k) [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (πR : R ⟶ CommAlgCat.of k k)
    (hπR : RingHom.ker πR.hom.toRingHom = IsLocalRing.maximalIdeal R)
    (ξ : F.obj R) (hξ : IsFormallyVersalElement F πR ξ) :
    ∃ (B : CommAlgCat.{u} k) (πB : B ⟶ CommAlgCat.of k k) (η : F.obj B) (ι : B ⟶ R),
      IsAlgebraization F πR ξ B πB η ι := by
  obtain ⟨B, πB, η, ι, hft, hcomp, hbij, hmap⟩ :=
    artin_algebraization_core F R πR hπR ξ fun {A' A} p hp f hf η' hcompat ↦ by
      have hsurj :=
        ((isFormallyVersalElement_iff F πR ξ).mp hξ).surjective_relativeLiftingMap p hp
      obtain ⟨⟨f', hf'⟩, heq⟩ := hsurj ⟨(⟨f, hf⟩, η'), hcompat⟩
      have h1 : f' ≫ p.hom.left = f :=
        congrArg Subtype.val (congrArg (fun q ↦ q.1.1) heq)
      have h2 : F.map f' ξ = η' :=
        congrArg (fun q ↦ q.1.2) heq
      exact ⟨f', hf', h1, h2⟩
  exact ⟨B, πB, η, ι, hft, hcomp, hbij, hmap⟩

/-- Every miniversal hull over a complete Noetherian local `k`-algebra `(R, πR)` for a
limit-preserving functor `F` admits an algebraization. -/
theorem artin_algebraization_of_miniversalHull
    (F : CommAlgCat.{u} k ⥤ Type u) [CommAlgCat.IsLimitPreserving F]
    (R : CommAlgCat.{u} k) [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (πR : R ⟶ CommAlgCat.of k k)
    (hπR : RingHom.ker πR.hom.toRingHom = IsLocalRing.maximalIdeal R) (ξ : F.obj R)
    [HasSchlessingerH0 (localProRep R πR)] [HasSchlessingerH2 (localProRep R πR)]
    [HasSchlessingerH0 (artinRestrict F)] [HasSchlessingerH2 (artinRestrict F)]
    [hmin : IsMiniversalHull (formalDeformationNatTrans F πR ξ)] :
    ∃ (B : CommAlgCat.{u} k) (πB : B ⟶ CommAlgCat.of k k) (η : F.obj B) (ι : B ⟶ R),
      IsAlgebraization F πR ξ B πB η ι :=
  artin_algebraization F R πR hπR ξ hmin.toIsFormallySmoothNatTrans

end Algebraization

/-! ### 2. Base Cases and Sharpness (under standard Lean axioms) Counterexample for Artin
Algebraization -/

section AlgebraizationWitnesses

/-- **Base Case 1 for Artin Algebraization**: over any finite-dimensional `k`-algebra `R` (e.g.
any Artinian local `k`-algebra), every `ξ ∈ F(R)` algebraizes via `B = R, ι = 𝟙 R`. -/
theorem exists_algebraization_of_finite {k : Type u} [Field k]
    (F : CommAlgCat.{u} k ⥤ Type u) (R : CommAlgCat.{u} k) [Module.Finite k R]
    (πR : R ⟶ CommAlgCat.of k k) (ξ : F.obj R) :
    ∃ (B : CommAlgCat.{u} k) (πB : B ⟶ CommAlgCat.of k k) (η : F.obj B) (ι : B ⟶ R),
      IsAlgebraization F πR ξ B πB η ι := by
  refine ⟨R, πR, ξ, 𝟙 R, inferInstance, Category.id_comp πR, fun n ↦ ?_,
    fun _ ↦ by rw [Category.id_comp]⟩
  have hid : (augQuotientMap (Category.id_comp πR) n :
      (R ⧸ RingHom.ker πR.hom.toRingHom ^ (n + 1)) → _) = id :=
    funext fun x ↦ by obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
  rw [hid]; exact Function.bijective_id

/-- Constant-coefficient `k`-algebra homomorphism `k⟦X⟧ →ₐ[k] k`. -/
def powerSeriesConstantCoeffAlgHom (k : Type u) [Field k] : k⟦X⟧ →ₐ[k] k where
  toRingHom := PowerSeries.constantCoeff
  commutes' := PowerSeries.constantCoeff_C

/-- Evaluation of `powerSeriesConstantCoeffAlgHom k` as `PowerSeries.constantCoeff`. -/
@[simp, grind =] theorem powerSeriesConstantCoeffAlgHom_apply {k : Type u} [Field k]
    (f : k⟦X⟧) : powerSeriesConstantCoeffAlgHom k f = PowerSeries.constantCoeff f := rfl

private lemma ker_powerSeriesConstantCoeff (k : Type u) [Field k] :
    RingHom.ker (powerSeriesConstantCoeffAlgHom k).toRingHom =
      Ideal.span {(PowerSeries.X : k⟦X⟧)} := by
  ext f; rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]; rfl

private lemma ker_polynomialEvalZero (k : Type u) [Field k] :
    RingHom.ker (Polynomial.aeval (R := k) (0 : k)).toRingHom =
      Ideal.span {(Polynomial.X : k[X])} := by
  ext p; rw [RingHom.mem_ker, Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
  change Polynomial.eval 0 p = 0 ↔ p.coeff 0 = 0; rw [Polynomial.coeff_zero_eq_eval_zero]

private lemma coeToPowerSeries_comp_constCoeff (k : Type u) [Field k] :
    (CommAlgCat.ofHom (Polynomial.coeToPowerSeries.algHom (R := k) k) :
        CommAlgCat.of k k[X] ⟶ CommAlgCat.of k k⟦X⟧) ≫
      CommAlgCat.ofHom (powerSeriesConstantCoeffAlgHom k) =
    CommAlgCat.ofHom (Polynomial.aeval (0 : k)) :=
  CommAlgCat.hom_ext <| Polynomial.algHom_ext <| by
    simp [CommAlgCat.hom_comp, AlgHom.comp_apply, Polynomial.coeToPowerSeries.algHom]

private lemma bijective_poly_to_powerSeries_quotient (k : Type u) [Field k] (n : ℕ) :
    Function.Bijective (augQuotientMap (coeToPowerSeries_comp_constCoeff k) n) := by
  have hkerB : RingHom.ker (CommAlgCat.ofHom (Polynomial.aeval (R := k) (0 : k))).hom.toRingHom ^
      (n + 1) = Ideal.span {(Polynomial.X : k[X]) ^ (n + 1)} := by
    change RingHom.ker (Polynomial.aeval (R := k) (0 : k)).toRingHom ^ (n + 1) = _
    rw [ker_polynomialEvalZero, Ideal.span_singleton_pow]
  have hkerR : RingHom.ker (CommAlgCat.ofHom (powerSeriesConstantCoeffAlgHom k)).hom.toRingHom ^
      (n + 1) = Ideal.span {(PowerSeries.X : k⟦X⟧) ^ (n + 1)} := by
    change RingHom.ker (powerSeriesConstantCoeffAlgHom k).toRingHom ^ (n + 1) = _
    rw [ker_powerSeriesConstantCoeff, Ideal.span_singleton_pow]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [augQuotientMap_mk, augQuotientMap_mk, Ideal.Quotient.eq, hkerR, Ideal.mem_span_singleton,
      ← map_sub, PowerSeries.X_pow_dvd_iff] at hxy
    rw [Ideal.Quotient.eq, hkerB, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro d hd; have hcd := hxy d hd
    change PowerSeries.coeff d (((p - q : k[X]) : k⟦X⟧)) = 0 at hcd
    simpa [Polynomial.coeff_coe] using hcd
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk _ (f.trunc (n + 1)), ?_⟩
    rw [augQuotientMap_mk, Ideal.Quotient.eq, hkerR, Ideal.mem_span_singleton,
      PowerSeries.X_pow_dvd_iff]
    intro d hd; change PowerSeries.coeff d (((f.trunc (n + 1) : k[X]) : k⟦X⟧) - f) = 0
    simp [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, hd]

/-- **Base Case 2 for Artin Algebraization**: for `CommAlgCat.affineLineFunctor k`, the formal
coordinate `X ∈ k⟦X⟧` algebraizes explicitly to `X ∈ k[X]`. -/
theorem exists_algebraization_affineLineFunctor (k : Type u) [Field k] :
    ∃ (B : CommAlgCat.{u} k) (πB : B ⟶ CommAlgCat.of k k)
      (η : (CommAlgCat.affineLineFunctor k).obj B) (ι : B ⟶ CommAlgCat.of k k⟦X⟧),
      IsAlgebraization (CommAlgCat.affineLineFunctor k)
        (CommAlgCat.ofHom (powerSeriesConstantCoeffAlgHom k)) (PowerSeries.X : k⟦X⟧)
        B πB η ι := by
  let ι : CommAlgCat.of k k[X] ⟶ CommAlgCat.of k k⟦X⟧ :=
    CommAlgCat.ofHom (Polynomial.coeToPowerSeries.algHom (R := k) k)
  refine ⟨CommAlgCat.of k k[X], CommAlgCat.ofHom (Polynomial.aeval (0 : k)),
    (Polynomial.X : k[X]), ι, inferInstance, coeToPowerSeries_comp_constCoeff k,
    bijective_poly_to_powerSeries_quotient k, fun n ↦ ?_⟩
  simp only [CommAlgCat.affineLineFunctor_map_apply, CommAlgCat.hom_comp, AlgHom.comp_apply,
    CommAlgCat.hom_ofHom, ι]
  change Ideal.Quotient.mk _ ((Polynomial.X : k[X]) : k⟦X⟧) = Ideal.Quotient.mk _ PowerSeries.X
  rw [Polynomial.coe_X]

/-- **Base Case 3 for Artin Algebraization**: for `CommAlgCat.unitsFunctor k`, the formal unit
`1 + X ∈ k⟦X⟧ˣ` algebraizes explicitly to `1 + X ∈ (k[X]_{(1 + X)})ˣ`. -/
theorem exists_algebraization_unitsFunctor (k : Type u) [Field k] :
    let uX : (k⟦X⟧)ˣ := (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp :
      IsUnit (PowerSeries.constantCoeff (1 + PowerSeries.X : k⟦X⟧)))).unit
    ∃ (B : CommAlgCat.{u} k) (πB : B ⟶ CommAlgCat.of k k)
      (η : (CommAlgCat.unitsFunctor k).obj B) (ι : B ⟶ CommAlgCat.of k k⟦X⟧),
      IsAlgebraization (CommAlgCat.unitsFunctor k)
        (CommAlgCat.ofHom (powerSeriesConstantCoeffAlgHom k)) uX B πB η ι := by
  intro uX; let s : k[X] := 1 + Polynomial.X
  let B : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away s)
  let R : CommAlgCat.{u} k := CommAlgCat.of k k⟦X⟧
  let πR : R ⟶ CommAlgCat.of k k := CommAlgCat.ofHom (powerSeriesConstantCoeffAlgHom k)
  let π0 : CommAlgCat.of k k[X] ⟶ CommAlgCat.of k k :=
    CommAlgCat.ofHom (Polynomial.aeval (0 : k))
  let ι0 : CommAlgCat.of k k[X] ⟶ R :=
    CommAlgCat.ofHom (Polynomial.coeToPowerSeries.algHom (R := k) k)
  let j : CommAlgCat.of k k[X] ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k k[X] B)
  have hs_eval : IsUnit (Polynomial.aeval (R := k) (0 : k) s) := by simp [s]
  have hs_ps : IsUnit (Polynomial.coeToPowerSeries.algHom (R := k) k s) := by
    rw [show Polynomial.coeToPowerSeries.algHom (R := k) k s = 1 + PowerSeries.X by simp [s]]
    exact uX.isUnit
  let πB : B ⟶ CommAlgCat.of k k :=
    CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom s (f := Polynomial.aeval (0 : k)) hs_eval)
  let ι : B ⟶ R := CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom s
    (f := Polynomial.coeToPowerSeries.algHom (R := k) k) hs_ps)
  have hj_ι : j ≫ ι = ι0 := CommAlgCat.hom_ext <| Polynomial.algHom_ext <| by
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, CommAlgCat.hom_ofHom, j, ι, ι0,
      IsScalarTower.coe_toAlgHom', IsLocalization.Away.liftAlgHom]
    exact IsLocalization.Away.lift_eq s hs_ps Polynomial.X
  have hj_π : j ≫ πB = π0 := CommAlgCat.hom_ext <| Polynomial.algHom_ext <| by
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, CommAlgCat.hom_ofHom, j, πB, π0,
      IsScalarTower.coe_toAlgHom', IsLocalization.Away.liftAlgHom]
    exact IsLocalization.Away.lift_eq s hs_eval Polynomial.X
  have hcomp : ι ≫ πR = πB := CommAlgCat.hom_ext <|
    IsLocalization.algHom_ext (Submonoid.powers s) <| Polynomial.algHom_ext <|
      DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (by
        rw [← Category.assoc, hj_ι, coeToPowerSeries_comp_constCoeff k]
        exact hj_π.symm : j ≫ ι ≫ πR = j ≫ πB)) Polynomial.X
  have _ : Algebra.FinitePresentation k[X] (Localization.Away s) :=
    IsLocalization.Away.finitePresentation s
  refine ⟨B, πB, (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s).unit, ι,
    Algebra.FiniteType.trans (R := k) (S := k[X]) (A := Localization.Away s)
      inferInstance inferInstance, hcomp, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hbij0 := bijective_poly_to_powerSeries_quotient k n
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [augQuotientMap_mk, augQuotientMap_mk, Ideal.Quotient.eq, ← map_sub] at hxy
      rw [Ideal.Quotient.eq]
      obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, hmk⟩ :=
        IsLocalization.surj (Submonoid.powers s) (b₁ - b₂)
      have hp_eq : ι0.hom p = ι.hom (algebraMap k[X] B p) :=
        (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hj_ι) p).symm
      have hpeq := hbij0.1 (a₁ := Ideal.Quotient.mk _ p) (a₂ := Ideal.Quotient.mk _ 0) (by
        rw [augQuotientMap_mk, augQuotientMap_mk, map_zero, Ideal.Quotient.eq, sub_zero, hp_eq,
          ← hmk, map_mul]
        exact Ideal.mul_mem_right _ _ hxy)
      rw [Ideal.Quotient.eq, sub_zero] at hpeq
      obtain ⟨v, hv⟩ := IsLocalization.map_units B (⟨s ^ m, m, rfl⟩ : Submonoid.powers s)
      rw [show b₁ - b₂ = algebraMap k[X] B p * (v⁻¹ : Bˣ) by
        rw [← hmk, ← hv, mul_assoc, Units.mul_inv, mul_one]]
      exact Ideal.mul_mem_right _ _ (pow_ker_le_comap_pow_ker hj_π (n + 1) hpeq)
    · obtain ⟨x0, hx0⟩ := hbij0.2 y; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x0
      have hp_eq : ι.hom (algebraMap k[X] B p) = ι0.hom p :=
        DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hj_ι) p
      exact ⟨Ideal.Quotient.mk _ (algebraMap k[X] B p), by
        rw [augQuotientMap_mk, hp_eq]; exact hx0⟩
  · apply Units.ext
    change Ideal.Quotient.mk _ (ι.hom (algebraMap k[X] B s)) =
      Ideal.Quotient.mk _ (1 + PowerSeries.X)
    rw [show ι.hom (algebraMap k[X] B s) = ι0.hom s from
      DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hj_ι) s]
    simp [ι0, s, Polynomial.coeToPowerSeries.algHom]

private lemma not_countable_powerSeries_rat : ¬ Countable (ℚ⟦X⟧) := by
  intro _
  have hinj : Function.Injective (fun b : ℕ → Bool ↦ PowerSeries.mk fun n ↦
      if b n then (1 : ℚ) else 0) := fun b₁ b₂ h ↦ funext fun n ↦ by
    have hn := congrArg (PowerSeries.coeff n) h
    simp only [PowerSeries.coeff_mk] at hn
    cases hb₁ : b₁ n <;> cases hb₂ : b₂ n <;> simp_all
  have _ : Countable (ℕ → Bool) := Function.Injective.countable hinj
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨m, hm⟩ := hg (fun n ↦ !(g n n))
  have hdiag := congrFun hm m; cases h : g m m <;> simp [h] at hdiag

private lemma countable_of_finiteType_rat (B : Type) [CommRing B] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] : Countable B := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹_›
  have _ : Countable (MvPolynomial (Fin n) ℚ) :=
    Countable.of_equiv ((Fin n →₀ ℕ) →₀ ℚ) (AddMonoidAlgebra.coeffEquiv).symm
  exact Function.Surjective.countable hf

/-- The identity `𝟙 ℚ⟦X⟧` is formally versal for `coyoneda.obj (op ℚ⟦X⟧)` at the
constant-coefficient augmentation `ℚ⟦X⟧ ⟶ ℚ`. -/
theorem isFormallyVersalElement_powerSeries_rat :
    IsFormallyVersalElement (coyoneda.obj (op (CommAlgCat.of ℚ ℚ⟦X⟧)))
      (CommAlgCat.ofHom (powerSeriesConstantCoeffAlgHom ℚ))
      (𝟙 (CommAlgCat.of ℚ ℚ⟦X⟧)) := by
  rw [isFormallyVersalElement_iff]
  have hIso : IsIso (formalDeformationNatTrans (coyoneda.obj (op (CommAlgCat.of ℚ ℚ⟦X⟧)))
      (CommAlgCat.ofHom (powerSeriesConstantCoeffAlgHom ℚ))
      (𝟙 (CommAlgCat.of ℚ ℚ⟦X⟧))) := by
    rw [NatTrans.isIso_iff_isIso_app]; intro A; rw [isIso_iff_bijective]
    refine ⟨fun (f₁ f₂ : (localProRep _ _).obj A) h ↦ Subtype.ext ?_, fun f ↦ ?_⟩
    · change 𝟙 (CommAlgCat.of ℚ ℚ⟦X⟧) ≫ f₁.1 =
          𝟙 (CommAlgCat.of ℚ ℚ⟦X⟧) ≫ f₂.1 at h
      simpa only [Category.id_comp] using h
    · let f' : CommAlgCat.of ℚ ℚ⟦X⟧ ⟶ A.obj.left := f
      have hfX : A.obj.hom.hom (f'.hom PowerSeries.X) = 0 := by
        by_contra hne; let c : ℚ := A.obj.hom.hom (f'.hom PowerSeries.X)
        have hu' := ((PowerSeries.isUnit_iff_constantCoeff.mpr
          (by simpa [c] using Ne.isUnit hne) : IsUnit (PowerSeries.C c - PowerSeries.X)).map
          f'.hom).map A.obj.hom.hom
        rw [show A.obj.hom.hom (f'.hom (PowerSeries.C c - PowerSeries.X)) = 0 by
          rw [map_sub, map_sub, show f'.hom (PowerSeries.C c) = algebraMap ℚ A.obj.left c from
            f'.hom.commutes c, A.obj.hom.hom.commutes c]; simp [c]] at hu'
        exact not_isUnit_zero hu'
      have haug : f' ≫ A.obj.hom = CommAlgCat.ofHom (powerSeriesConstantCoeffAlgHom ℚ) := by
        refine CommAlgCat.hom_ext <| AlgHom.ext fun p ↦ ?_
        rw [CommAlgCat.hom_comp, AlgHom.comp_apply]
        conv_lhs => rw [PowerSeries.eq_shift_mul_X_add_const p]
        rw [map_add, map_mul, map_add, map_mul, hfX, mul_zero, zero_add,
          show f'.hom (PowerSeries.C (PowerSeries.constantCoeff p)) =
            algebraMap ℚ A.obj.left (PowerSeries.constantCoeff p) from f'.hom.commutes _,
          A.obj.hom.hom.commutes]; rfl
      exact ⟨⟨f', haug⟩, Category.id_comp f'⟩
  exact isFormallySmoothNatTrans_of_isIso _

/-- **Sharpness Counterexample for Artin Algebraization**: over `ℚ⟦X⟧`, the formally versal
element `𝟙 ℚ⟦X⟧` of `coyoneda.obj (op ℚ⟦X⟧)` admits no algebraization. -/
theorem not_exists_algebraization_powerSeries_rat :
    ¬ ∃ (B : CommAlgCat.{0} ℚ) (πB : B ⟶ CommAlgCat.of ℚ ℚ)
      (η : (coyoneda.obj (op (CommAlgCat.of ℚ ℚ⟦X⟧))).obj B)
      (ι : B ⟶ CommAlgCat.of ℚ ℚ⟦X⟧),
      IsAlgebraization (coyoneda.obj (op (CommAlgCat.of ℚ ℚ⟦X⟧)))
        (CommAlgCat.ofHom (powerSeriesConstantCoeffAlgHom ℚ))
        (𝟙 (CommAlgCat.of ℚ ℚ⟦X⟧)) B πB η ι := by
  rintro ⟨B, πB, η, ι, hAlg⟩
  have _ : Algebra.FiniteType ℚ B := hAlg.finiteType
  have _ : Countable B := countable_of_finiteType_rat B
  have hret : ∀ p : ℚ⟦X⟧, ι.hom (η.hom p) = p := fun p ↦ by
    ext n; have hp := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hAlg.map_quotient_eq n)) p
    let I := RingHom.ker (powerSeriesConstantCoeffAlgHom ℚ).toRingHom ^ (n + 1)
    change Ideal.Quotient.mk I (ι.hom (η.hom p)) = Ideal.Quotient.mk I p at hp
    have hI : I = Ideal.span {(PowerSeries.X : ℚ⟦X⟧) ^ (n + 1)} := by
      dsimp only [I]; rw [ker_powerSeriesConstantCoeff, Ideal.span_singleton_pow]
    rw [Ideal.Quotient.eq, hI, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hp
    simpa only [map_sub, sub_eq_zero] using hp n (Nat.lt_succ_self n)
  exact not_countable_powerSeries_rat
    (Function.Injective.countable (Function.LeftInverse.injective (g := ι.hom) hret))

/-- **Under standard Lean axioms, failure of `IsLimitPreserving`**: writing `ℚ⟦X⟧` as the filtered
colimit of
its finitely generated `ℚ`-subalgebras shows `coyoneda.obj (op ℚ⟦X⟧)` fails limit preservation. -/
theorem not_isLimitPreserving_coyoneda_powerSeries_rat :
    ¬ CommAlgCat.IsLimitPreserving (coyoneda.obj (op (CommAlgCat.of ℚ ℚ⟦X⟧))) := by
  intro hLP; let J := {S : Subalgebra ℚ ℚ⟦X⟧ // S.FG}
  have _ : IsFiltered J :=
    { cocone_objs := fun S T ↦ ⟨⟨S.1 ⊔ T.1, Subalgebra.FG.sup S.2 T.2⟩,
        homOfLE (show S.1 ≤ S.1 ⊔ T.1 from le_sup_left),
        homOfLE (show T.1 ≤ S.1 ⊔ T.1 from le_sup_right), trivial⟩
      cocone_maps := fun _ _ _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
      nonempty := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩ }
  let D : J ⥤ CommAlgCat.{0} ℚ :=
    { obj := fun S ↦ CommAlgCat.of ℚ S.1
      map := fun h ↦ CommAlgCat.ofHom (Subalgebra.inclusion (leOfHom h))
      map_id := fun _ ↦ CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
      map_comp := fun _ _ ↦ CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl) }
  let c : Cocone D :=
    { pt := CommAlgCat.of ℚ ℚ⟦X⟧
      ι := { app := fun S ↦ CommAlgCat.ofHom S.1.val
             naturality := fun _ _ _ ↦ CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl) } }
  let adS (x : ℚ⟦X⟧) : J :=
    ⟨Algebra.adjoin ℚ (({x} : Finset ℚ⟦X⟧) : Set _), Subalgebra.fg_adjoin_finset {x}⟩
  have hmem (x : ℚ⟦X⟧) : x ∈ (adS x).1 := Algebra.subset_adjoin (by simp)
  have hbot (x : ℚ⟦X⟧) : (⟨⊥, Subalgebra.fg_bot⟩ : J) ≤ adS x :=
    show (⊥ : Subalgebra ℚ ℚ⟦X⟧) ≤ (adS x).1 from bot_le
  have hval (s : Cocone D) {S T : J} (hST : S ≤ T) (x : S.1) :
      (s.ι.app T).hom ⟨x.1, hST x.2⟩ = (s.ι.app S).hom x :=
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (s.w (homOfLE hST))) x
  have hcolim : IsColimit c :=
    { desc := fun s ↦ CommAlgCat.ofHom
        { toFun := fun x ↦ (s.ι.app (adS x)).hom ⟨x, hmem x⟩
          map_one' := by rw [hval s (hbot 1) ⟨1, one_mem _⟩]; exact map_one _
          map_mul' := fun x y ↦ by
            let U : J := ⟨(adS x).1 ⊔ (adS y).1, Subalgebra.FG.sup (adS x).2 (adS y).2⟩
            have hx : adS x ≤ U := show (adS x).1 ≤ U.1 from le_sup_left
            have hy : adS y ≤ U := show (adS y).1 ≤ U.1 from le_sup_right
            have hxy : adS (x * y) ≤ U :=
              Algebra.adjoin_le (by simpa using mul_mem (hx (hmem x)) (hy (hmem y)))
            rw [← hval s hxy ⟨x * y, hmem _⟩, ← hval s hx ⟨x, hmem x⟩,
              ← hval s hy ⟨y, hmem y⟩, ← map_mul]; rfl
          map_zero' := by rw [hval s (hbot 0) ⟨0, zero_mem _⟩]; exact map_zero _
          map_add' := fun x y ↦ by
            let U : J := ⟨(adS x).1 ⊔ (adS y).1, Subalgebra.FG.sup (adS x).2 (adS y).2⟩
            have hx : adS x ≤ U := show (adS x).1 ≤ U.1 from le_sup_left
            have hy : adS y ≤ U := show (adS y).1 ≤ U.1 from le_sup_right
            have hxy : adS (x + y) ≤ U :=
              Algebra.adjoin_le (by simpa using add_mem (hx (hmem x)) (hy (hmem y)))
            rw [← hval s hxy ⟨x + y, hmem _⟩, ← hval s hx ⟨x, hmem x⟩,
              ← hval s hy ⟨y, hmem y⟩, ← map_add]; rfl
          commutes' := fun q ↦ by
            let aq := algebraMap ℚ ℚ⟦X⟧ q
            rw [hval s (hbot aq) ⟨aq, algebraMap_mem _ q⟩]
            exact (s.ι.app ⟨⊥, Subalgebra.fg_bot⟩).hom.commutes q }
      fac := fun s S ↦ CommAlgCat.hom_ext <| AlgHom.ext fun x ↦
        (hval s (show adS x.1 ≤ S from Algebra.adjoin_le (by simp)) ⟨x.1, hmem x.1⟩).symm
      uniq := fun s m hm ↦ CommAlgCat.hom_ext <| AlgHom.ext fun x ↦
        DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hm (adS x))) ⟨x, hmem x⟩ }
  obtain ⟨S, ξS, hξS⟩ :=
    hLP.exists_stage_of_isColimit hcolim (𝟙 (CommAlgCat.of ℚ ℚ⟦X⟧))
  have htop : S.1 = ⊤ := eq_top_iff.mpr fun p _ ↦ by
    have hp : S.1.val (ξS.hom p) = p := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hξS) p
    exact hp ▸ (ξS.hom p).2
  have _ : Algebra.FiniteType ℚ ℚ⟦X⟧ := ⟨htop ▸ S.2⟩
  exact not_countable_powerSeries_rat (countable_of_finiteType_rat ℚ⟦X⟧)

end AlgebraizationWitnesses

end TauCeti.Deformation

/-! ### 3. Stack-Level Artin Representability Axioms and Theorem -/

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open PaperLib.AlgebraicGeometry.ArtinModuli
open PaperLib.AlgebraicGeometry.Stack
open PaperLib.CategoryTheory.Pseudofunctor (IsStackInGroupoids)
open scoped PaperLib.CategoryTheory.Pseudofunctor

attribute [local instance] uliftCategory

section StackAxioms

/-- **Artin's Representability Theorem for Algebraic Stacks** (Artin 1974, Thm. 5.3; Stacks Tag
07Y1 / 07Y5): an fppf stack in groupoids `𝒳` with algebraic-space-representable diagonal and
`u`-small field-valued isomorphism classes satisfying limit preservation, Rim–Schlessinger
homogeneity, finite-dimensional tangent spaces, effectivity of formal deformations, and openness of
formal smoothness admits a smooth surjective atlas from a scheme locally of finite presentation over
`⊤_ Scheme`. -/
theorem artin_representability_algebraicStack (𝒳 : SchPseudofunctor.{u})
    (hStack : SatisfiesArtinStackAxiom 𝒳) [HasAlgSpaceDiagonal 𝒳]
    [IsLimitPreservingStack 𝒳] [HasStackRimSchlessinger 𝒳]
    [HasFiniteDimStackTangentSpaces 𝒳] [HasEffectiveFormalDeformations 𝒳]
    [HasOpenFormalSmoothness 𝒳] [HasSmallFieldIsoClasses 𝒳] :
    ∃ (U : Scheme.{u}) (u : 𝒳.obj (.mk (op U))),
      LocallyOfFinitePresentation (terminal.from U) ∧ StackSmoothAtlas 𝒳 u :=
  artin_representability_algebraicStack_proof 𝒳 hStack

/-- Every scheme pseudofunctor satisfying Artin's representability axioms is an algebraic
stack. -/
theorem isAlgebraicStack_of_artin_axioms (𝒳 : SchPseudofunctor.{u})
    (hStack : SatisfiesArtinStackAxiom 𝒳) [hDiag : HasAlgSpaceDiagonal 𝒳]
    [IsLimitPreservingStack 𝒳] [HasStackRimSchlessinger 𝒳]
    [HasFiniteDimStackTangentSpaces 𝒳] [HasEffectiveFormalDeformations 𝒳]
    [HasOpenFormalSmoothness 𝒳] [HasSmallFieldIsoClasses 𝒳] : IsAlgebraicStack 𝒳 := by
  obtain ⟨U, u, -, hu⟩ := artin_representability_algebraicStack 𝒳 hStack
  exact ⟨hStack, hDiag, U, u, hu⟩

/-- Every stack satisfying Artin's axioms admits an lfp smooth atlas `(U, u)` over which every
family `t ∈ 𝒳(T)` lifts étale-locally via an étale covering in `Scheme.etaleTopology T`. -/
theorem exists_etale_local_smooth_chart_of_artin_axioms (𝒳 : SchPseudofunctor.{u})
    (hStack : SatisfiesArtinStackAxiom 𝒳) [HasAlgSpaceDiagonal 𝒳]
    [IsLimitPreservingStack 𝒳] [HasStackRimSchlessinger 𝒳]
    [HasFiniteDimStackTangentSpaces 𝒳] [HasEffectiveFormalDeformations 𝒳]
    [HasOpenFormalSmoothness 𝒳] [HasSmallFieldIsoClasses 𝒳] :
    ∃ (U : Scheme.{u}) (u : 𝒳.obj (.mk (op U))),
      LocallyOfFinitePresentation (terminal.from U) ∧
      ∀ ⦃T : Scheme.{u}⦄ (t : 𝒳.obj (.mk (op T))),
        ∃ (ι : Type u) (W : ι → Scheme.{u}) (e : ∀ i, W i ⟶ T) (f : ∀ i, W i ⟶ U),
          (∀ i, Etale (e i)) ∧ Sieve.ofArrows W e ∈ Scheme.etaleTopology T ∧
            ∀ i, Nonempty ((𝒳.map (f i).op.toLoc).toFunctor.obj u ≅
              (𝒳.map (e i).op.toLoc).toFunctor.obj t) := by
  obtain ⟨U, u, hlfp, hu⟩ := artin_representability_algebraicStack 𝒳 hStack
  refine ⟨U, u, hlfp, fun {T} t ↦ ?_⟩
  obtain ⟨V, a, -, hsm, hsurj⟩ := hu.exists_etaleAtlas_smooth_surjective t
  let p : V ⟶ T := yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t)
  have _ : Smooth p := hsm; have _ : Surjective p := hsurj
  obtain ⟨ι, W, e, s, het, hmem, hsp⟩ := exists_etale_sections_of_smooth_surjective p
  refine ⟨ι, W, e, fun i ↦ (a.app (op (W i)) (s i)).fst, het, hmem, fun i ↦ ?_⟩
  have hmap : yoneda.map p = a ≫ twoFiberSnd 𝒳 u t := yoneda.map_preimage _
  have hsnd : (a.app (op (W i)) (s i)).snd = e i :=
    (congrArg (fun k ↦ k.app (op (W i)) (s i)) hmap).symm.trans (hsp i)
  exact ⟨(a.app (op (W i)) (s i)).iso ≪≫ eqToIso (by rw [hsnd])⟩

/-- Specialization of Artin's representability theorem to a discrete presheaf `F : SchemePresheaf`:
`discreteSchPseudofunctor F` is an algebraic stack admitting a locally finitely presented smooth
stack atlas. -/
theorem isAlgebraicStack_discrete_of_artin_axioms (F : SchemePresheaf.{u})
    (hSheaf : Presheaf.IsSheaf Scheme.fppfTopology F) (hDiag : Spaces.RepresentableDiagonal F)
    [Spaces.IsLimitPreservingPresheaf F] [HasStackRimSchlessinger (discreteSchPseudofunctor F)]
    [HasFiniteDimStackTangentSpaces (discreteSchPseudofunctor F)]
    [HasEffectiveFormalDeformations (discreteSchPseudofunctor F)]
    [HasOpenFormalSmoothness (discreteSchPseudofunctor F)] :
    IsAlgebraicStack (discreteSchPseudofunctor F) ∧
      ∃ (U : Scheme.{u}) (u : (discreteSchPseudofunctor F).obj (.mk (op U))),
        LocallyOfFinitePresentation (terminal.from U) ∧
          StackSmoothAtlas (discreteSchPseudofunctor F) u := by
  have hStack : SatisfiesArtinStackAxiom (discreteSchPseudofunctor F) :=
    (isStackInGroupoids_discreteSchPseudofunctor_iff F Scheme.fppfTopology).mpr hSheaf
  have hAlgDiag : HasAlgSpaceDiagonal (discreteSchPseudofunctor F) :=
    (hasSchemeRepresentableDiagonal_discreteSchPseudofunctor hDiag).toHasAlgSpaceDiagonal
  have _ : IsLimitPreservingStack (discreteSchPseudofunctor F) :=
    (isLimitPreservingStack_discrete_iff F).mpr inferInstance
  obtain ⟨U, u, hlfp, hu⟩ :=
    artin_representability_algebraicStack (discreteSchPseudofunctor F) hStack
  exact ⟨⟨hStack, hAlgDiag, U, u, hu⟩, U, u, hlfp, hu⟩

end StackAxioms

/-! ### 4. Base Cases and Sharpness Counterexamples (under standard Lean axioms) for Artin
Representability -/

section RepresentabilityWitnesses

open scoped Polynomial

/-- **Base Case 1 for Artin Representability**: every scheme `X` locally of finite presentation
over `⊤_ Scheme` defines an algebraic stack admitting an lfp smooth atlas `(X, 𝟙 X)`. -/
theorem exists_lfp_stackSmoothAtlas_discrete_yoneda (X : Scheme.{u})
    [LocallyOfFinitePresentation (terminal.from X)] :
    IsAlgebraicStack (discreteSchPseudofunctor (yoneda.obj X)) ∧
      ∃ (U : Scheme.{u}) (u : (discreteSchPseudofunctor (yoneda.obj X)).obj (.mk (op U))),
        LocallyOfFinitePresentation (terminal.from U) ∧
          StackSmoothAtlas (discreteSchPseudofunctor (yoneda.obj X)) u :=
  ⟨isAlgebraicStack_discrete_yoneda X, X,
    ULift.up (Discrete.mk (yonedaEquiv (𝟙 (yoneda.obj X)))), inferInstance,
    (SmoothAtlas.of_isIso (𝟙 (yoneda.obj X))).toStackSmoothAtlas_discrete⟩

/-- Concrete `[Nontrivial]` witness of Base Case 1 on the affine line `Spec (ULift ℤ)[X]`. -/
theorem exists_lfp_stackSmoothAtlas_discrete_spec_polyULiftZ :
    let X : Scheme.{u} := Spec (CommRingCat.of (Polynomial (ULift.{u} ℤ)))
    Nontrivial (Polynomial (ULift.{u} ℤ)) ∧
      IsAlgebraicStack (discreteSchPseudofunctor (yoneda.obj X)) ∧
      ∃ (U : Scheme.{u}) (u : (discreteSchPseudofunctor (yoneda.obj X)).obj (.mk (op U))),
        LocallyOfFinitePresentation (terminal.from U) ∧
          StackSmoothAtlas (discreteSchPseudofunctor (yoneda.obj X)) u := by
  intro X
  let f : X ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) (Polynomial (ULift.{u} ℤ))))
  have hf : LocallyOfFinitePresentation f :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  let e := (terminalIsoIsTerminal specULiftZIsTerminal).symm
  have _ : LocallyOfFinitePresentation (terminal.from X) := by
    rw [terminal.hom_ext (terminal.from X) (f ≫ e.hom)]
    exact MorphismProperty.comp_mem _ f e.hom hf inferInstance
  exact ⟨inferInstance, exists_lfp_stackSmoothAtlas_discrete_yoneda X⟩

/-- **Base Case 2 for Artin Representability**: every algebraic space `F` admitting an étale
atlas `a : h_U ⟶ F` with `U` lfp over `⊤_ Scheme` defines an algebraic stack with an lfp smooth
atlas. -/
theorem exists_lfp_stackSmoothAtlas_discrete_of_isAlgebraicSpace {F : SchemePresheaf.{u}}
    (hF : Spaces.IsAlgebraicSpace F) {U : Scheme.{u}} (a : yoneda.obj U ⟶ F)
    (ha : Spaces.EtaleAtlas a) [LocallyOfFinitePresentation (terminal.from U)] :
    IsAlgebraicStack (discreteSchPseudofunctor F) ∧
      ∃ (U' : Scheme.{u}) (u : (discreteSchPseudofunctor F).obj (.mk (op U'))),
        LocallyOfFinitePresentation (terminal.from U') ∧
          StackSmoothAtlas (discreteSchPseudofunctor F) u :=
  ⟨isAlgebraicStack_discrete_of_isAlgebraicSpace hF, U, ULift.up (Discrete.mk (yonedaEquiv a)),
    inferInstance, (etaleAtlas_toSmoothAtlas ha).toStackSmoothAtlas_discrete⟩

/-- `discreteSchPseudofunctor (yoneda.obj (Spec ℚ))` fails `IsLimitPreservingStack`. -/
theorem not_isLimitPreservingStack_discrete_spec_rat :
    ¬ IsLimitPreservingStack
        (discreteSchPseudofunctor (yoneda.obj (Spec (CommRingCat.of ℚ)))) := by
  rw [isLimitPreservingStack_discrete_iff]
  exact Spaces.not_isLimitPreservingPresheaf_yoneda_spec_rat

private lemma isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]; intro P hP
  by_cases hbot : P = ⊥
  · subst hbot; rw [eq_bot_iff]; intro z hz; rw [Ideal.mem_bot]; by_contra hz0
    obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (z.natAbs + 1)
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hp_prime).irreducible
    have hle : p ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hz0)
      (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr
        (Ideal.mem_span_singleton.mp (Ideal.mem_sInf.mp hz ⟨bot_le, hmax⟩))))
    omega
  · obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal P
    have _ : (Ideal.span {a}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
      ((Ideal.span_singleton_prime (fun h ↦ hbot (by simp [h]))).mp hP).irreducible
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- **Sharpness Counterexample 1 for Artin Representability**: while `Spec ℚ` satisfies Artin's
stack axiom and has algebraic-space-representable diagonal, it fails `IsLimitPreservingStack` and
admits no smooth atlas from a scheme locally of finite presentation over `Spec ℤ`. -/
theorem not_exists_lfp_stackSmoothAtlas_discrete_spec_rat :
    let 𝒳 := discreteSchPseudofunctor (yoneda.obj (Spec (CommRingCat.of ℚ)))
    SatisfiesArtinStackAxiom 𝒳 ∧ HasAlgSpaceDiagonal 𝒳 ∧
      ¬ IsLimitPreservingStack 𝒳 ∧
      ¬ ∃ (U : Scheme.{0}) (u : 𝒳.obj (.mk (op U))),
        LocallyOfFinitePresentation (terminal.from U) ∧ StackSmoothAtlas 𝒳 u := by
  intro 𝒳
  have hAS : IsAlgebraicStack 𝒳 := isAlgebraicStack_discrete_yoneda (Spec (CommRingCat.of ℚ))
  refine ⟨hAS.artinStackAxiom, hAS.algSpaceDiagonal,
    not_isLimitPreservingStack_discrete_spec_rat, ?_⟩
  rintro ⟨U, u, hUlfp, hu⟩
  let Q : Scheme.{0} := Spec (CommRingCat.of ℚ)
  let t : 𝒳.obj (.mk (op Q)) := ULift.up (Discrete.mk (𝟙 Q))
  obtain ⟨W, a, ha, -, hsurj⟩ := hu.exists_etaleAtlas_smooth_surjective t
  let p : W ⟶ Q := yoneda.preimage (a ≫ twoFiberSnd 𝒳 u t)
  let q : W ⟶ U := yoneda.preimage (a ≫ twoFiberFst 𝒳 u t)
  let eFst : twoFiberPresheaf 𝒳 u t ≅ yoneda.obj U := NatIso.ofComponents
    (fun _ ↦ Equiv.toIso
      { toFun := fun x ↦ x.fst
        invFun := fun f ↦
          { fst := f, snd := f ≫ u.down.as
            iso := eqToIso (congrArg (fun z ↦ ULift.up (Discrete.mk z))
              (by change f ≫ u.down.as = (f ≫ u.down.as) ≫ 𝟙 Q; rw [Category.comp_id])) }
        left_inv := fun x ↦ TwoFiberPoint.ext rfl (by
            have h := Discrete.eq_of_hom (x.iso.hom : Discrete.mk _ ⟶ Discrete.mk _)
            change x.fst ≫ u.down.as = x.snd ≫ 𝟙 Q at h; rwa [Category.comp_id] at h)
          (@Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _)
        right_inv := fun _ ↦ rfl })
    (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  have ha_q : Spaces.EtaleAtlas (yoneda.map q) := by
    rw [yoneda.map_preimage, ← (show eFst.hom = twoFiberFst 𝒳 u t by ext T x; rfl)]
    exact ⟨(MorphismProperty.relative_respectsIso _).postcomp _ eFst.hom _ ha.etale,
      (MorphismProperty.relative_respectsIso _).postcomp _ eFst.hom _ ha.surjective⟩
  have _ : Etale q := ((Spaces.etaleAtlas_yoneda_map_iff q).mp ha_q).1
  have _ : LocallyOfFinitePresentation (terminal.from U) := hUlfp
  have hW_lfp : LocallyOfFinitePresentation (terminal.from W) := by
    rw [terminal.hom_ext (terminal.from W) (q ≫ terminal.from U)]; infer_instance
  obtain ⟨w, -⟩ := (AlgebraicGeometry.surjective_iff p).mp hsurj ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨i, x, -⟩ := W.affineCover.exists_eq w
  let V : Scheme.{0} := W.affineCover.X i; let j : V ⟶ W := W.affineCover.f i
  let A : Type := Γ(V, ⊤)
  have _ : Nontrivial A := by
    by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
    exact (V.isoSpec.hom x).isPrime.ne_top (Subsingleton.elim _ _)
  let fZ : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℤ) :=
    V.isoSpec.inv ≫ j ≫ terminal.from W ≫ (terminalIsoIsTerminal specZIsTerminal).hom
  have hfZ_lfp : LocallyOfFinitePresentation fZ :=
    MorphismProperty.comp_mem _ _ _ inferInstance (MorphismProperty.comp_mem _ _ _ inferInstance
      (MorphismProperty.comp_mem _ _ _ hW_lfp inferInstance))
  have hringZ : (Spec.preimage fZ).hom.FiniteType := RingHom.FiniteType.of_finitePresentation
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp
      (by rwa [Spec.map_preimage]))
  let g : ℚ →+* A := (Spec.preimage (V.isoSpec.inv ≫ j ≫ p)).hom
  have _ : IsJacobsonRing ℤ := isJacobsonRing_int
  have _ : Module.Finite ℤ ℚ := RingHom.finite_algebraMap.mp <|
    RingHom.finite_of_algHom_finiteType_of_isJacobsonRing (algebraMap ℤ ℚ) g
      ((RingHom.ext_int (g.comp (algebraMap ℤ ℚ)) (Spec.preimage fZ).hom).symm ▸ hringZ)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.IsIntegral.isIntegral (R := ℤ) (1 / 2 : ℚ))
  rw [eq_intCast] at hz
  have h2z : (2 : ℤ) * z = 1 :=
    Int.cast_injective (by push_cast; rw [hz]; norm_num : ((2 * z : ℤ) : ℚ) = 1)
  omega

/-- **Sharpness Counterexample 2 for Artin Representability**: the constant `Bool` presheaf on
`Scheme.{0}` violates the fppf sheaf condition on the empty scheme, so its discrete pseudofunctor
fails both `SatisfiesArtinStackAxiom` and `IsAlgebraicStack`. -/
theorem not_isAlgebraicStack_nonSheaf_discrete :
    let F : SchemePresheaf.{0} := (Functor.const Scheme.{0}ᵒᵖ).obj Bool
    ¬ SatisfiesArtinStackAxiom (discreteSchPseudofunctor F) ∧
      ¬ IsAlgebraicStack (discreteSchPseudofunctor F) := by
  intro F
  have hnotAx : ¬ SatisfiesArtinStackAxiom (discreteSchPseudofunctor F) := by
    change ¬ IsStackInGroupoids (discreteSchPseudofunctor F) Scheme.fppfTopology
    rw [isStackInGroupoids_discreteSchPseudofunctor_iff]; intro hSh
    let E : Scheme.{0} := Spec (CommRingCat.of PUnit.{1})
    have hE_empty : IsEmpty E := ⟨fun p ↦ p.isPrime.ne_top (Subsingleton.elim _ _)⟩
    have hbot_et : (⊥ : Sieve E) ∈ Scheme.etaleTopology E := by
      have hcov : Presieve.ofArrows (fun i : PEmpty.{1} ↦ i.elim)
          (fun i : PEmpty.{1} ↦ i.elim) ∈ (Scheme.precoverage @Etale) E :=
        (Scheme.ofArrows_mem_precoverage_iff @Etale).mpr
          ⟨fun x ↦ hE_empty.elim x, fun i ↦ i.elim⟩
      refine GrothendieckTopology.superset_covering Scheme.etaleTopology ?_
        (Precoverage.generate_mem_toGrothendieck hcov)
      rw [Sieve.generate_le_iff]; rintro _ _ ⟨i⟩; exact i.elim
    have hshE := (isSheaf_iff_isSheaf_of_type _ _).mp hSh (⊥ : Sieve E)
      (Scheme.etaleTopology_le_fppfTopology E hbot_et)
    exact Bool.noConfusion (hshE.isSeparatedFor.ext (t₁ := true) (t₂ := false)
      fun _ _ h ↦ False.elim h)
  exact ⟨hnotAx, fun h ↦ hnotAx h.artinStackAxiom⟩

end RepresentabilityWitnesses

end TauCeti.AlgebraicGeometry
