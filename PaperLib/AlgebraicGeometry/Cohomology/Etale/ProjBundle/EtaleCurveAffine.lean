/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleCurveBase
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.CategoryTheory.Sites.SheafCohomology.MayerVietoris
public import TauCeti.CategoryTheory.Sites.SheafCohomology.SectionsQuotient
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import PaperLib.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.ExactSequence
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed
import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Flat
/-! # Small-Étale Cohomology of the Projective Line and Affine Spaces
On `Scheme.smallEtaleTopology` with `TauCeti.AlgebraicGeometry.projectiveLine` and `Sheaf.H`
(standard Lean axioms): `H^q_ét(ℙ¹_k, μ_n^{⊗ i})`, `𝔸^d_k` acyclicity, and sharpness examples. -/
public noncomputable section
universe u
open scoped Polynomial TensorProduct
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.CategoryTheory PaperLib.AlgebraicGeometry.Cohomology
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
/-- Sheaf isomorphism from an additive equivalence `A ≃+ B` on `smallEtaleLocallyConstantAb`. -/
@[expose] def smallEtaleLocallyConstantAbIsoOfAddEquiv (X : Scheme.{u}) {A B : Type u}
    [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    X.smallEtaleLocallyConstantAb A ≅ X.smallEtaleLocallyConstantAb B where
  hom := X.smallEtaleLocallyConstantAbMap e.toAddMonoidHom
  inv := X.smallEtaleLocallyConstantAbMap e.symm.toAddMonoidHom
  hom_inv_id := Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun _ ↦ LocallyConstant.ext fun _ ↦ e.symm_apply_apply _
  inv_hom_id := Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun _ ↦ LocallyConstant.ext fun _ ↦ e.apply_symm_apply _

/-- For any connected scheme `X`, `H⁰_ét(X, smallEtaleMuTwist k X n i) ≃+ muTensorPower k n i`. -/
@[expose] def smallEtaleMuTwistH0AddEquiv (k : Type u) [CommMonoid k] (X : Scheme.{u})
    [ConnectedSpace X] (n : ℕ) (i : ℤ) :
    (smallEtaleMuTwist k X n i).H.{u} 0 ≃+ muTensorPower k n i :=
  X.smallEtaleLocallyConstantH0AddEquivOfConnected (muTensorPower k n i)

/-- Modulus-reduction morphism `smallEtaleMuTwist k X m' i ⟶ smallEtaleMuTwist k X m i`. -/
@[expose] def smallEtaleMuTwistReduce (k : Type u) [CommMonoid k] (X : Scheme.{u}) {m m' : ℕ}
    [NeZero m] [NeZero m'] (hdvd : m ∣ m') (i : ℤ) :
    smallEtaleMuTwist k X m' i ⟶ smallEtaleMuTwist k X m i :=
  X.smallEtaleLocallyConstantAbMap (muTensorPowerReduce k hdvd i).toAddMonoidHom

/-- Canonical isomorphism `X.smallEtaleZMod n ≅ smallEtaleMuTwist k X n 0`. -/
@[expose] def smallEtaleZModIsoTwistZero (k : Type u) [CommMonoid k] (X : Scheme.{u}) (n : ℕ) :
    X.smallEtaleZMod n ≅ smallEtaleMuTwist k X n 0 where
  hom := ⟨{ app := fun _ ↦ AddCommGrpCat.ofHom
              (LocallyConstant.mapAddMonoidHom (muTensorPowerZeroEquiv k n).symm.toAddMonoidHom)
            naturality := fun _ _ _ ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl }⟩
  inv := ⟨{ app := fun _ ↦ AddCommGrpCat.ofHom
              (LocallyConstant.mapAddMonoidHom (muTensorPowerZeroEquiv k n).toAddMonoidHom)
            naturality := fun _ _ _ ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl }⟩
  hom_inv_id := Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun _ ↦ LocallyConstant.ext fun _ ↦ rfl
  inv_hom_id := Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun _ ↦ LocallyConstant.ext fun _ ↦ rfl

/-- Choice-free shift morphism `μ_n(k) ⟶ μ_n(k)^{⊗ (i + 1)}` determined by `a : μ_n^{⊗ i}`. -/
@[expose] def smallEtaleMuShiftHom (k : Type u) [CommMonoid k] (X : Scheme.{u}) (n : ℕ) (i : ℤ)
    (a : muTensorPower k n i) :
    X.smallEtaleLocallyConstantAb (Additive (rootsOfUnity n k)) ⟶ smallEtaleMuTwist k X n (i + 1) :=
  X.smallEtaleLocallyConstantAbMap
    { toFun := fun ζ ↦ muTensorPowerShiftSuccHom k n i (a ⊗ₜ[ULift.{u} (ZMod n)] ζ)
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
      map_add' := fun _ _ ↦ by rw [TensorProduct.tmul_add, map_add] }

/-- Canonical isomorphism `X.smallEtaleMu n ≅ smallEtaleMuTwist k X n 1`. -/
@[expose] def smallEtaleMuIsoTwistOne {k : Type u} [Field k] [IsSepClosed k] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) (n : ℕ) [NeZero n] (hn : IsUnit (n : k)) :
    X.smallEtaleMu n ≅ smallEtaleMuTwist k X n 1 :=
  smallEtaleMuIsoLocallyConstant π n hn ≪≫
    smallEtaleLocallyConstantAbIsoOfAddEquiv X (muTensorPowerOneEquiv k n).symm.toAddEquiv

private lemma abExt {A B : AddCommGrpCat.{u}} {f g : A ⟶ B} (h : ∀ x, f x = g x) : f = g :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext h)

private abbrev specHom {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom f)

private abbrev Laur (k : Type u) [Field k] := Localization.Away (Polynomial.X : k[X])

private abbrev gIsoHom (R : Type u) [CommRing R] := (Scheme.ΓSpecIso (.of R)).hom.hom

private abbrev gIsoInv (R : Type u) [CommRing R] := (Scheme.ΓSpecIso (.of R)).inv.hom

private abbrev uMap {A B : Type u} [Monoid A] [Monoid B] (f : A →* B) := Units.map f

private lemma isUnit_base_top {k : Type u} [CommRing k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    {n : ℕ} (hn : IsUnit (n : k)) : IsUnit (n : Γ(X, ⊤)) := by
  have h := (hn.map (gIsoInv k)).map π.appTop.hom; rwa [map_natCast, map_natCast] at h

private abbrev baseRingHom {k : Type u} [CommRing k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    (U : X.Etale) : k →+* Γ(U.left, ⊤) := ((U.hom ≫ π).appTop.hom).comp (gIsoInv k)

private lemma baseRingHom_comp {k : Type u} [CommRing k] {X : Scheme.{u}} (π : X ⟶ Spec (.of k))
    {U V : X.Etale} (f : V ⟶ U) (a : k) :
    f.left.appTop.hom (baseRingHom π U a) = baseRingHom π V a := by
  change f.left.appTop ((U.hom ≫ π).appTop _) = (V.hom ≫ π).appTop _
  rw [← MorphismProperty.Over.w f, Category.assoc, Scheme.Hom.comp_appTop,
    Scheme.Hom.comp_appTop]; rfl

private lemma isDomain_laur {k : Type u} [Field k] : IsDomain (Laur k) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero (R := k))))
/-! ### 3. Small-Étale Cohomology of `ℙ¹_k` via Kummer `c₁(𝒪(1))` -/
section ProjectiveLineEtale
private lemma poly_dvd_X_pow {k : Type u} [Field k] :
    ∀ (N : ℕ) {p q : k[X]}, p * q = (Polynomial.X : k[X]) ^ N →
      ∃ (c : kˣ) (r : ℕ), p = Polynomial.C (c : k) * Polynomial.X ^ r
  | 0, _, q, hpq => let ⟨c, hcU, h⟩ := Polynomial.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨q, hpq⟩)
    ⟨hcU.unit, 0, h ▸ by rw [pow_zero, mul_one, hcU.unit_spec]⟩
  | N + 1, p, q, hpq => by
    rcases Polynomial.prime_X.dvd_or_dvd (a := p) (b := q)
      ⟨Polynomial.X ^ N, by rw [hpq, pow_succ']⟩ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · obtain ⟨c, r, h⟩ := poly_dvd_X_pow N (mul_left_cancel₀ Polynomial.X_ne_zero <| by
        rw [← mul_assoc, hpq, pow_succ'])
      exact ⟨c, r + 1, h ▸ by ring⟩
    · exact poly_dvd_X_pow N (mul_left_cancel₀ Polynomial.X_ne_zero <| by
        rw [← mul_assoc, mul_comm Polynomial.X p, mul_assoc, hpq, pow_succ'])

private abbrev uX_laur (k : Type u) [Field k] : (Laur k)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : k[X])).unit

private def laurentUnitsTo (k : Type u) [Field k] : kˣ × Multiplicative ℤ →* (Laur k)ˣ where
  toFun p := uMap (algebraMap k (Laur k)).toMonoidHom p.1 * uX_laur k ^ (Multiplicative.toAdd p.2)
  map_one' := by simp
  map_mul' _ _ := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul, zpow_add]; ac_rfl

private lemma bijective_laurentUnitsTo (k : Type u) [Field k] :
    Function.Bijective (laurentUnitsTo k) := by
  let L := Laur k; let uX := uX_laur k
  have hinjL : Function.Injective (algebraMap k[X] L) := IsLocalization.injective L
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))
  have : Nontrivial L := hinjL.nontrivial
  refine ⟨?_, ?_⟩
  · rintro ⟨c₁, m₁⟩ ⟨c₂, m₂⟩ h
    let a₁ := Multiplicative.toAdd m₁; let a₂ := Multiplicative.toAdd m₂
    let N : ℕ := max (-a₁).toNat (-a₂).toNat
    have hval (c : kˣ) (a : ℤ) (ha : 0 ≤ a + N) :
        (uMap (algebraMap k L).toMonoidHom c * uX ^ a * uX ^ (N : ℤ)).1 =
          algebraMap k[X] L (Polynomial.C (c : k) * Polynomial.X ^ (a + N).toNat) := by
      have hz : uX ^ (a + N) = uX ^ (a + N).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg ha]
      rw [mul_assoc, ← zpow_add, hz, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
      change algebraMap k L c * uX.1 ^ _ = _
      rw [IsScalarTower.algebraMap_apply k k[X] L, Polynomial.algebraMap_eq, IsUnit.unit_spec]
    have heqP : Polynomial.C (c₁ : k) * Polynomial.X ^ (a₁ + N).toNat =
        Polynomial.C (c₂ : k) * Polynomial.X ^ (a₂ + N).toNat := hinjL <|
      (hval c₁ a₁ (by omega)).symm.trans <|
        (congrArg Units.val (congrArg (· * uX ^ (N : ℤ)) h)).trans (hval c₂ a₂ (by omega))
    have hdeg := congrArg Polynomial.natDegree heqP
    rw [Polynomial.natDegree_C_mul c₁.ne_zero, Polynomial.natDegree_C_mul c₂.ne_zero,
      Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hdeg
    have hlc := congrArg Polynomial.leadingCoeff heqP
    rw [Polynomial.leadingCoeff_C_mul_X_pow, Polynomial.leadingCoeff_C_mul_X_pow] at hlc
    exact Prod.ext (Units.ext hlc) (Multiplicative.toAdd.injective (show a₁ = a₂ by omega))
  · intro u; let S := Submonoid.powers (Polynomial.X : k[X])
    obtain ⟨⟨p, ⟨_, a, rfl⟩⟩, hu⟩ := IsLocalization.mk'_surjective S u.1
    obtain ⟨⟨q, ⟨_, b, rfl⟩⟩, huv⟩ := IsLocalization.mk'_surjective S u⁻¹.1
    dsimp only at hu huv
    have h1 := (IsLocalization.mk'_spec' L p (⟨Polynomial.X ^ a, ⟨a, rfl⟩⟩ : S)).symm.trans
      (by rw [hu, mul_comm])
    have h2 := (IsLocalization.mk'_spec' L q (⟨Polynomial.X ^ b, ⟨b, rfl⟩⟩ : S)).symm.trans
      (by rw [huv, mul_comm])
    obtain ⟨c, r, rfl⟩ := poly_dvd_X_pow (a + b) (p := p) (q := q) (hinjL <| by
      rw [map_mul, h1, h2, pow_add, map_mul, mul_mul_mul_comm, Units.mul_inv, one_mul])
    refine ⟨(c, Multiplicative.ofAdd ((r : ℤ) - a)), Units.ext <|
      mul_right_cancel₀ (uX ^ a).ne_zero ?_⟩
    have huXa : (uX ^ a).1 = algebraMap k[X] L (Polynomial.X ^ a) :=
      (Units.val_pow_eq_pow_val uX a).trans (map_pow (algebraMap k[X] L) _ a).symm
    rw [huXa, ← h1, ← huXa]
    change (uMap (algebraMap k L).toMonoidHom c * uX ^ ((r : ℤ) - a)).1 * (uX ^ a).1 = _
    rw [← Units.val_mul, mul_assoc, ← zpow_natCast uX a, ← zpow_add, sub_add_cancel, zpow_natCast,
      Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
    change algebraMap k L c * uX.1 ^ r = _
    rw [IsScalarTower.algebraMap_apply k k[X] L, Polynomial.algebraMap_eq]
    exact congrArg (algebraMap k[X] L (Polynomial.C (c : k)) * · ^ r)
      (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : k[X])).unit_spec

/-- Canonical multiplicative isomorphism `(k[X, X⁻¹])ˣ ≃* kˣ × Multiplicative ℤ`. -/
def laurentUnitsEquiv (k : Type u) [Field k] :
    (Localization.Away (Polynomial.X : k[X]))ˣ ≃* kˣ × Multiplicative ℤ :=
  (MulEquiv.ofBijective (laurentUnitsTo k) (bijective_laurentUnitsTo k)).symm

private lemma laurentUnitsEquiv_symm_apply (k : Type u) [Field k] (p : kˣ × Multiplicative ℤ) :
    (laurentUnitsEquiv k).symm p = laurentUnitsTo k p := rfl

/-- Inverse formula for `laurentUnitsEquiv k`. -/
lemma laurentUnitsEquiv_symm_eq (k : Type u) [Field k] (c : kˣ) (m : Multiplicative ℤ) :
    (laurentUnitsEquiv k).symm (c, m) =
      Units.map (algebraMap k (Localization.Away (Polynomial.X : k[X]))).toMonoidHom c *
        (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : k[X])).unit ^
          (Multiplicative.toAdd m) := by rfl

/-- `laurentUnitsEquiv k` sends a scalar unit `c : kˣ` to `(c, 1)`. -/
@[simp] lemma laurentUnitsEquiv_algebraMap (k : Type u) [Field k] (c : kˣ) :
    laurentUnitsEquiv k
      (Units.map (algebraMap k (Localization.Away (Polynomial.X : k[X])) : k →* _) c) = (c, 1) :=
  (laurentUnitsEquiv k).symm.injective <| by
    rw [MulEquiv.symm_apply_apply, laurentUnitsEquiv_symm_eq, toAdd_one, zpow_zero, mul_one]
    rfl

/-- `laurentUnitsEquiv k` sends the coordinate unit `X` to `(1, Multiplicative.ofAdd 1)`. -/
@[simp] lemma laurentUnitsEquiv_X (k : Type u) [Field k] :
    laurentUnitsEquiv k (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : k[X])).unit =
      (1, Multiplicative.ofAdd 1) :=
  (laurentUnitsEquiv k).symm.injective <| by
    rw [MulEquiv.symm_apply_apply, laurentUnitsEquiv_symm_eq, map_one, one_mul, toAdd_ofAdd,
      zpow_one]

/-- The canonical two-chart Mayer–Vietoris square on `ℙ¹_k`. -/
@[expose] def projLineMVSquare (k : Type u) [Field k] :
    (projectiveLine k).smallEtaleTopology.MayerVietorisSquare := by
  let P1 := projectiveLine k
  let U0 : P1.Opens := (projectiveLine.polynomialChartι k 0).opensRange
  let U1 : P1.Opens := (projectiveLine.polynomialChartι k 1).opensRange
  let X4 := Scheme.Etale.mk (𝟙 P1); let X2 := Scheme.Etale.mk U0.ι; let X3 := Scheme.Etale.mk U1.ι
  let X1 := Scheme.Etale.mk ((U0 ⊓ U1 : P1.Opens).ι)
  let mkH {A B : P1.Etale} (m : A.left ⟶ B.left) (hw : m ≫ B.hom = A.hom) : A ⟶ B :=
    (Scheme.Etale.forgetFullyFaithful P1).preimage (Over.homMk m hw)
  let f12 : X1 ⟶ X2 := mkH (P1.homOfLE inf_le_left) (P1.homOfLE_ι _)
  let f13 : X1 ⟶ X3 := mkH (P1.homOfLE inf_le_right) (P1.homOfLE_ι _)
  let f24 : X2 ⟶ X4 := mkH U0.ι (Category.comp_id _)
  let f34 : X3 ⟶ X4 := mkH U1.ι (Category.comp_id _)
  let sq : Square P1.Etale := Square.mk f12 f13 f24 f34 <|
    have : Mono X4.hom := inferInstanceAs (Mono (𝟙 P1)); etale_hom_ext_of_mono
  have : Mono X2.hom := inferInstanceAs (Mono U0.ι)
  have : Mono X3.hom := inferInstanceAs (Mono U1.ι)
  have : Mono X1.hom := inferInstanceAs (Mono (U0 ⊓ U1 : P1.Opens).ι)
  have : Mono sq.f₂₄ := ⟨fun _ _ _ ↦ etale_hom_ext_of_mono⟩
  have : Mono sq.f₃₄ := ⟨fun _ _ _ ↦ etale_hom_ext_of_mono⟩
  have hpb_sch := isPullback_opens_inf U0 U1
  have hpb : sq.IsPullback := Square.IsPullback.mk sq <| PullbackCone.IsLimit.mk _
    (fun s ↦ mkH (A := s.pt) (B := X1)
      (hpb_sch.lift s.fst.left s.snd.left (s.fst.w.trans s.snd.w.symm))
      ((congrArg (_ ≫ ·) (P1.homOfLE_ι (inf_le_left : U0 ⊓ U1 ≤ U0)).symm).trans <|
        (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ U0.ι) (hpb_sch.lift_fst _ _ _)).trans s.fst.w))
    (fun _ ↦ etale_hom_ext_of_mono) (fun _ ↦ etale_hom_ext_of_mono)
    (fun _ _ _ _ ↦ etale_hom_ext_of_mono)
  have hcov : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ P1.smallEtaleTopology sq.X₄ := by
    rw [Scheme.mem_smallEtaleTopology_iff]; intro p
    have hsup : U0 ⊔ U1 = ⊤ := by
      dsimp only [U0, U1]; simp only [projectiveLine.opensRange_polynomialChartι]
      exact projectiveLine.basicOpen_coord_sup_eq_top k
    rcases TopologicalSpace.Opens.mem_sup.mp (hsup ▸ trivial : p ∈ U0 ⊔ U1) with h0 | h1
    · exact ⟨X2, f24, ⟨p, h0⟩, Sieve.ofArrows_mk _ _ WalkingPair.left,
        (congrArg CommaMorphism.left ((Scheme.Etale.forgetFullyFaithful _).map_preimage _)) ▸ rfl⟩
    · exact ⟨X3, f34, ⟨p, h1⟩, Sieve.ofArrows_mk _ _ WalkingPair.right,
        (congrArg CommaMorphism.left ((Scheme.Etale.forgetFullyFaithful _).map_preimage _)) ▸ rfl⟩
  exact GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback sq hpb hcov

/-- Open immersion `Spec k[X, X⁻¹] ⟶ ℙ¹_k` identifying `D₊(X₀) ⊓ D₊(X₁)`. -/
@[expose] def projLineOverlapι (k : Type u) [Field k] :
    Spec (.of (Localization.Away (Polynomial.X : k[X]))) ⟶ projectiveLine k :=
  Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away (Polynomial.X : k[X])))) ≫
    projectiveLine.polynomialChartι k 0

/-- `projLineOverlapι k` is an open immersion. -/
instance instIsOpenImmersionProjLineOverlapι (k : Type u) [Field k] :
    IsOpenImmersion (projLineOverlapι k) :=
  have := IsOpenImmersion.of_isLocalization (R := k[X])
    (S := Localization.Away (Polynomial.X : k[X])) (Polynomial.X : k[X])
  by unfold projLineOverlapι; infer_instance

private lemma opensRange_projLineOverlapι (k : Type u) [Field k] :
    (projLineOverlapι k).opensRange = (projectiveLine.polynomialChartι k 0).opensRange ⊓
      (projectiveLine.polynomialChartι k 1).opensRange := by
  ext p; let L := Laur k; let locMap := specHom (algebraMap k[X] L)
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨⟨q, hq⟩, h1⟩ ↦ ?_⟩
  · subst hq; refine ⟨⟨locMap q, (Scheme.Hom.comp_apply locMap _ q).symm⟩, ?_⟩
    rw [projLineOverlapι, Scheme.Hom.comp_apply]
    exact (projectiveLine.polynomialChartι_mem_range_iff k 0 (locMap q)).mpr <|
      (congrArg (PrimeSpectrum.comap (algebraMap k[X] L) q ∈ ·)
        (PrimeSpectrum.localization_away_comap_range L (Polynomial.X : k[X]))).mp ⟨q, rfl⟩
  · subst hq
    obtain ⟨z, hz⟩ : q ∈ Set.range (PrimeSpectrum.comap (algebraMap k[X] L)) :=
      (PrimeSpectrum.localization_away_comap_range L (Polynomial.X : k[X])).symm ▸
        (projectiveLine.polynomialChartι_mem_range_iff k 0 q).mp h1
    exact ⟨z, (Scheme.Hom.comp_apply locMap _ z).trans (congrArg _ hz)⟩

/-- Isomorphism `Spec k[X, X⁻¹] ≅ (projLineX1 k).left`. -/
def projLineOverlapIso (k : Type u) [Field k] :
    Spec (.of (Localization.Away (Polynomial.X : k[X]))) ≅ (projLineMVSquare k).X₁.left :=
  (projLineOverlapι k).isoOpensRange ≪≫
    eqToIso (congrArg (fun W : (projectiveLine k).Opens ↦ (W : Scheme))
      (opensRange_projLineOverlapι k))

/-- `projLineOverlapIso k` identifies `Spec k[X, X⁻¹]` with `(projLineMVSquare k).X₁.left` over
`ℙ¹_k`. -/
@[simp] lemma projLineOverlapIso_hom_comp (k : Type u) [Field k] :
    (projLineOverlapIso k).hom ≫ (projLineMVSquare k).X₁.hom = projLineOverlapι k :=
  (Category.assoc _ _ _).trans <| (congrArg ((projLineOverlapι k).isoOpensRange.hom ≫ ·)
    ((fun {A B : (projectiveLine k).Opens} (h : A = B) ↦ by subst h; simp :
      ∀ {A B : (projectiveLine k).Opens} (h : A = B),
        (eqToIso (congrArg (fun W : (projectiveLine k).Opens ↦ (W : Scheme)) h)).hom ≫ B.ι = A.ι)
      (opensRange_projLineOverlapι k))).trans (Scheme.Hom.isoOpensRange_hom_ι _)

private def projLineOverlapRingEquiv (k : Type u) [Field k] :
    Localization.Away (Polynomial.X : k[X]) ≃+* Γ((projLineMVSquare k).X₁.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of (Localization.Away (Polynomial.X : k[X])))).symm ≪≫
    Scheme.Γ.mapIso (projLineOverlapIso k).symm.op).commRingCatIsoToRingEquiv

/-- Canonical transition unit `X ∈ Γ(D₊(X₀) ⊓ D₊(X₁), ⊤)ˣ` defining `𝒪(1)` on `ℙ¹_k`. -/
def projLineTransitionUnit (k : Type u) [Field k] :
    (projectiveLine k).smallEtaleGm.obj.obj (op (projLineMVSquare k).X₁) :=
  Additive.ofMul (uMap (projLineOverlapRingEquiv k).toMonoidHom (uX_laur k))

/-- Defining equation of `projLineTransitionUnit k` via `projLineOverlapIso k`. -/
lemma projLineTransitionUnit_eq (k : Type u) [Field k] :
    projLineTransitionUnit k = Additive.ofMul (Units.map
      (((Scheme.ΓSpecIso (.of (Localization.Away (Polynomial.X : k[X])))).symm ≪≫
        Scheme.Γ.mapIso (projLineOverlapIso k).symm.op).commRingCatIsoToRingEquiv.toMonoidHom)
      (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : k[X])).unit) := by rfl

private def smallEtaleGmSecEquiv {X : Scheme.{u}} (U : X.Etale) :
    X.smallEtaleGm.obj.obj (op U) ≃+ Additive Γ(U.left, ⊤)ˣ :=
  (eqToIso (X.smallEtaleGm_obj U)).addCommGroupIsoToAddEquiv

private lemma projLineTransitionUnit_zsmul (k : Type u) [Field k] (m : ℤ) :
    (smallEtaleGmSecEquiv (projLineMVSquare k).X₁ (m • projLineTransitionUnit k)).toMul =
      uMap (projLineOverlapRingEquiv k).toMonoidHom (uX_laur k ^ m) :=
  (congrArg Additive.toMul (map_zsmul (smallEtaleGmSecEquiv _) m (projLineTransitionUnit k))).trans
    <| (toMul_zsmul m _).trans
      (map_zpow (uMap (projLineOverlapRingEquiv k).toMonoidHom) (uX_laur k) m).symm

private def projLineX4Term (k : Type u) [Field k] :
    IsTerminal (projLineMVSquare k).X₄ := Scheme.Etale.mkIdTerminal (projectiveLine k)

/-- Canonical class `[𝒪(1)] ∈ H¹_ét(ℙ¹_k, 𝔾_m)` via the Mayer–Vietoris connecting homomorphism. -/
def projLineO1Class (k : Type u) [Field k] : (projectiveLine k).smallEtaleGm.H.{u} 1 :=
  ((projectiveLine k).smallEtaleGm.cohomologyPresheafObjIsoH 1 (projLineX4Term k)).hom
    (mayerVietorisSectionClass (projLineMVSquare k) _ (projLineTransitionUnit k))

/-- Defining equation of `projLineO1Class k` as the Mayer–Vietoris boundary of
`projLineTransitionUnit k`. -/
lemma projLineO1Class_eq (k : Type u) [Field k] :
    projLineO1Class k = ((projectiveLine k).smallEtaleGm.cohomologyPresheafObjIsoH 1
      (Scheme.Etale.mkIdTerminal (projectiveLine k))).hom
        (mayerVietorisSectionClass (projLineMVSquare k) (projectiveLine k).smallEtaleGm
          (projLineTransitionUnit k)) := by rfl

/-- Canonical first Chern class `c₁(𝒪(1)) ∈ H²_ét(ℙ¹_k, μ_n)` via the Kummer boundary map. -/
@[expose] def projLineChernClass (k : Type u) [Field k] (n : ℕ) (hn : IsUnit (n : k)) :
    ((projectiveLine k).smallEtaleMu n).H.{u} 2 :=
  Sheaf.H.δ (Scheme.shortExact_smallEtaleKummerShortComplex (projectiveLine k) n (by
    have h := (hn.map (Scheme.ΓSpecIso (.of k)).inv.hom).map
      (projectiveLine k ↘ Spec (.of k)).appTop.hom
    rwa [map_natCast, map_natCast] at h)) 1 2 rfl (projLineO1Class k)

/-- Defining equation of `projLineChernClass k n hn` as the Kummer coboundary of
`projLineO1Class k`. -/
lemma projLineChernClass_eq (k : Type u) [Field k] (n : ℕ) (hn : IsUnit (n : k))
    (hP1 : IsUnit (n : Γ(projectiveLine k, ⊤))) :
    projLineChernClass k n hn =
      Sheaf.H.δ (Scheme.shortExact_smallEtaleKummerShortComplex (projectiveLine k) n hP1) 1 2 rfl
        (projLineO1Class k) := rfl

/-- Modulus-reduction compatibility of `projLineChernClass` for `m ∣ m'`. -/
theorem smallEtaleMuReduce_projLineChernClass (k : Type u) [Field k] {m m' : ℕ} (hdvd : m ∣ m')
    (hm' : IsUnit (m' : k)) :
    Sheaf.H.map (smallEtaleMuReduce (projectiveLine k) hdvd) 2 (projLineChernClass k m' hm') =
      projLineChernClass k m (isUnit_of_dvd hdvd hm') := by
  let P1 := projectiveLine k; let hm := isUnit_of_dvd hdvd hm'
  let h1 := Scheme.shortExact_smallEtaleKummerShortComplex P1 m' (isUnit_base_top (P1 ↘ _) hm')
  let h2 := Scheme.shortExact_smallEtaleKummerShortComplex P1 m (isUnit_base_top (P1 ↘ _) hm)
  let φ : P1.smallEtaleKummerShortComplex m' ⟶ P1.smallEtaleKummerShortComplex m :=
    { τ₁ := smallEtaleMuReduce P1 hdvd, τ₂ := P1.smallEtalePowHom (m' / m), τ₃ := 𝟙 P1.smallEtaleGm
      comm₁₂ := Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ abExt fun x ↦
        let x' : Additive (rootsOfUnity m' Γ(U.unop.left, ⊤)) := x
        (P1.smallEtaleMuToGm_app_apply m U.unop (rootsOfUnityReduceHom _ hdvd x')).trans <|
          (P1.smallEtalePowHom_app_apply (m' / m) U.unop
            (Additive.ofMul (x'.toMul : Γ(U.unop.left, ⊤)ˣ))).symm.trans <|
          congrArg ((P1.smallEtalePowHom (m' / m)).hom.app U)
            (P1.smallEtaleMuToGm_app_apply m' U.unop x').symm
      comm₂₃ := Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ abExt fun x ↦
        let u : Additive Γ(U.unop.left, ⊤)ˣ := x
        (congrArg ((P1.smallEtalePowHom m).hom.app U)
          (P1.smallEtalePowHom_app_apply (m' / m) U.unop u)).trans <|
        (P1.smallEtalePowHom_app_apply m U.unop _).trans <|
          (congrArg Additive.ofMul ((pow_mul u.toMul (m' / m) m).symm.trans
            (congrArg (u.toMul ^ ·) (Nat.div_mul_cancel hdvd)))).trans
          (P1.smallEtalePowHom_app_apply m' U.unop u).symm }
  exact (Sheaf.H.δ_naturality 1 2 rfl h1 h2 φ (projLineO1Class k)).symm.trans
    (congrArg (Sheaf.H.δ h2 1 2 rfl) (Sheaf.H.map_id_apply (projLineO1Class k)))

private def projLineH1GmFromZ (k : Type u) [Field k] :
    ℤ →+ (projectiveLine k).smallEtaleGm.H.{u} 1 :=
  AddMonoidHom.mk' (fun m ↦ m • projLineO1Class k) fun _ _ ↦ add_zsmul _ _ _

private lemma uMap_ringEquiv_injective {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Function.Injective (uMap e.toMonoidHom) :=
  fun _ _ h ↦ Units.ext (e.injective (congrArg Units.val h))

private def projLineH1GmEquiv (k : Type u) [Field k] :=
  ((projectiveLine k).smallEtaleGm.cohomologyPresheafObjIsoH 1
    (projLineX4Term k)).addCommGroupIsoToAddEquiv

private lemma projLineOverlapRingEquiv_algebraMap (k : Type u) [Field k] (c : k) :
    projLineOverlapRingEquiv k (algebraMap k (Laur k) c) =
      baseRingHom (projectiveLine k ↘ Spec (.of k)) (projLineMVSquare k).X₁ c :=
  have h1 : (projLineOverlapIso k).inv ≫ specHom (algebraMap k (Laur k)) =
      (projLineMVSquare k).X₁.hom ≫ (projectiveLine k ↘ Spec (.of k)) :=
    (Iso.inv_comp_eq (projLineOverlapIso k)).mpr <| by
      rw [← Category.assoc, projLineOverlapIso_hom_comp, projLineOverlapι, Category.assoc,
        projectiveLine.polynomialChartι_over, ← Spec.map_comp]; rfl
  ConcreteCategory.congr_hom (show CommRingCat.ofHom (algebraMap k _) ≫ (Scheme.ΓSpecIso _).inv ≫
      (projLineOverlapIso k).inv.appTop = (Scheme.ΓSpecIso (.of k)).inv ≫
      ((projLineMVSquare k).X₁.hom ≫ (projectiveLine k ↘ Spec (.of k))).appTop by
    rw [← h1, Scheme.Hom.comp_appTop, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality,
      Category.assoc]) c

private lemma injective_projLineH1GmFromZ (k : Type u) [Field k] :
    Function.Injective (projLineH1GmFromZ k) := by
  let P1 := projectiveLine k; let mv := projLineMVSquare k; let π := P1 ↘ Spec (.of k)
  let toA := smallEtaleGmSecEquiv (X := P1) mv.X₁; let eR := projLineOverlapRingEquiv k
  have hunit_chart (i : Fin 2) (U : P1.Etale) (eU : Spec (.of k[X]) ≅ U.left)
      (heU : eU.hom ≫ U.hom = projectiveLine.polynomialChartι k i) (s : Γ(U.left, ⊤)ˣ) :
      ∃ c : kˣ, s = uMap (baseRingHom π U).toMonoidHom c := by
    let rC := (Scheme.Γ.mapIso eU.op ≪≫ Scheme.ΓSpecIso (.of k[X])).commRingCatIsoToRingEquiv
    obtain ⟨c, hcU, hcEq⟩ := Polynomial.isUnit_iff.mp ((uMap rC.toMonoidHom s).isUnit)
    refine ⟨hcU.unit, Units.ext (rC.injective ?_)⟩
    have hR : rC (baseRingHom π U c) = Polynomial.C c := ConcreteCategory.congr_hom
      (show (Scheme.ΓSpecIso (.of k)).inv ≫ (U.hom ≫ π).appTop ≫ eU.hom.appTop ≫
          (Scheme.ΓSpecIso (.of k[X])).hom = CommRingCat.ofHom (algebraMap k k[X]) by
        rw [← Scheme.Hom.comp_appTop_assoc, show eU.hom ≫ U.hom ≫ π = specHom (algebraMap k k[X]) by
            rw [← Category.assoc, heU, projectiveLine.polynomialChartι_over],
          ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]) c
    change rC s.1 = rC (baseRingHom π U hcU.unit.1); rw [hcU.unit_spec, hR, hcEq]; rfl
  refine (injective_iff_map_eq_zero (projLineH1GmFromZ k)).mpr fun m hm ↦ ?_
  obtain ⟨s₂, s₃, hs⟩ := (mayerVietorisSectionClass_eq_zero_iff mv P1.smallEtaleGm
      (m • projLineTransitionUnit k)).mp <|
    (projLineH1GmEquiv k).injective (by rw [map_zero, map_zsmul, map_zsmul]; exact hm)
  obtain ⟨c₂, hc₂⟩ := hunit_chart 0 mv.X₂ (projectiveLine.polynomialChartι k 0).isoOpensRange
    (Scheme.Hom.isoOpensRange_hom_ι _) (smallEtaleGmSecEquiv mv.X₂ s₂).toMul
  obtain ⟨c₃, hc₃⟩ := hunit_chart 1 mv.X₃ (projectiveLine.polynomialChartι k 1).isoOpensRange
    (Scheme.Hom.isoOpensRange_hom_ι _) (smallEtaleGmSecEquiv mv.X₃ s₃).toMul
  have hL : (toA (P1.smallEtaleGm.obj.map mv.f₁₂.op s₂ -
      P1.smallEtaleGm.obj.map mv.f₁₃.op s₃)).toMul =
      uMap eR.toMonoidHom ((laurentUnitsEquiv k).symm (c₂ * c₃⁻¹, Multiplicative.ofAdd 0)) := by
    let u₂ := (toA (P1.smallEtaleGm.obj.map mv.f₁₂.op s₂)).toMul
    let u₃ := (toA (P1.smallEtaleGm.obj.map mv.f₁₃.op s₃)).toMul
    have h2 : u₂ = uMap (baseRingHom π mv.X₁).toMonoidHom c₂ := Units.ext <|
      (congrArg mv.f₁₂.left.appTop.hom (congrArg Units.val hc₂)).trans (baseRingHom_comp π _ _)
    have h3 : u₃ = uMap (baseRingHom π mv.X₁).toMonoidHom c₃ := Units.ext <|
      (congrArg mv.f₁₃.left.appTop.hom (congrArg Units.val hc₃)).trans (baseRingHom_comp π _ _)
    have hconst : (laurentUnitsEquiv k).symm (c₂ * c₃⁻¹, Multiplicative.ofAdd 0) =
        uMap (algebraMap k (Laur k)).toMonoidHom (c₂ * c₃⁻¹) :=
      (laurentUnitsEquiv_symm_apply k _).trans <| by
        change _ * uX_laur k ^ (0 : ℤ) = _; rw [zpow_zero, mul_one]
    rw [map_sub, toMul_sub, div_eq_mul_inv]; change u₂ * u₃⁻¹ = _
    rw [h2, h3, ← map_inv, ← map_mul, hconst]
    exact Units.ext (projLineOverlapRingEquiv_algebraMap k (c₂ * c₃⁻¹).1).symm
  have hR : (toA (m • projLineTransitionUnit k)).toMul =
      uMap eR.toMonoidHom ((laurentUnitsEquiv k).symm (1, Multiplicative.ofAdd m)) :=
    (projLineTransitionUnit_zsmul k m).trans <| congrArg (uMap eR.toMonoidHom) <|
      (one_mul _).symm.trans (congrArg (· * uX_laur k ^ m) (map_one _).symm)
  have hEq := (laurentUnitsEquiv k).symm.injective <| uMap_ringEquiv_injective eR <|
    hL.symm.trans ((congrArg (fun z ↦ (toA z).toMul) hs).trans hR)
  exact (Multiplicative.ofAdd.injective (congrArg Prod.snd hEq)).symm

private lemma surjective_projLineH1GmFromZ (k : Type u) [Field k]
    (hA1 : Subsingleton ((Spec (.of k[X])).smallEtaleGm.H.{u} 1)) :
    Function.Surjective (projLineH1GmFromZ k) := fun y ↦ by
  let P1 := projectiveLine k; let mv := projLineMVSquare k; let π := P1 ↘ Spec (.of k)
  let toA := smallEtaleGmSecEquiv (X := P1) mv.X₁; let eR := projLineOverlapRingEquiv k
  let e1 := projLineH1GmEquiv k
  have hH'0 (U : P1.Etale) (eU : Spec (.of k[X]) ≅ U.left) :
      Subsingleton (P1.smallEtaleGm.H' 1 U) :=
    @Equiv.subsingleton _ _ (((smallEtaleH'AddEquivSliceH P1 U P1.smallEtaleGm 1).trans
      (sheafHMapAddEquiv (smallEtaleSliceRestrictGmIso U) 1)).trans
        (smallEtaleGmHAddEquivOfSchemeIso eU 1).symm).toEquiv hA1
  obtain ⟨s, hs⟩ := mayerVietorisSectionClass_surjective mv P1.smallEtaleGm
    (hH'0 mv.X₂ (projectiveLine.polynomialChartι k 0).isoOpensRange)
    (hH'0 mv.X₃ (projectiveLine.polynomialChartι k 1).isoOpensRange) (e1.symm y)
  let u := uMap eR.symm.toMonoidHom (toA s).toMul; let cm := laurentUnitsEquiv k u
  refine ⟨Multiplicative.toAdd cm.2, e1.symm.injective ?_⟩
  rw [← hs]; change e1.symm (Multiplicative.toAdd cm.2 • projLineO1Class k) = _
  rw [show projLineO1Class k = e1 (mayerVietorisSectionClass mv P1.smallEtaleGm
      (projLineTransitionUnit k)) from rfl, map_zsmul, AddEquiv.symm_apply_apply, ← map_zsmul]
  apply sub_eq_zero.mp; rw [← map_sub, mayerVietorisSectionClass_eq_zero_iff]
  refine ⟨(smallEtaleGmSecEquiv mv.X₂).symm
    (Additive.ofMul (uMap (baseRingHom π mv.X₂).toMonoidHom cm.1⁻¹)), 0, ?_⟩
  rw [map_zero, sub_zero]
  apply toA.injective; apply Additive.toMul.injective; apply uMap_ringEquiv_injective eR.symm
  have hu : u = uMap (algebraMap k (Laur k)).toMonoidHom cm.1 *
      uX_laur k ^ (Multiplicative.toAdd cm.2) :=
    ((laurentUnitsEquiv k).symm_apply_apply u).symm.trans (laurentUnitsEquiv_symm_apply k cm)
  have hcancel (w : (Laur k)ˣ) : uMap eR.symm.toMonoidHom (uMap eR.toMonoidHom w) = w :=
    Units.ext (eR.symm_apply_apply w.1)
  have hLHS : (toA (P1.smallEtaleGm.obj.map mv.f₁₂.op ((smallEtaleGmSecEquiv mv.X₂).symm
      (Additive.ofMul (uMap (baseRingHom π mv.X₂).toMonoidHom cm.1⁻¹))))).toMul =
      uMap eR.toMonoidHom (uMap (algebraMap k (Laur k)).toMonoidHom cm.1⁻¹) :=
    Units.ext ((baseRingHom_comp π mv.f₁₂ _).trans (projLineOverlapRingEquiv_algebraMap k _).symm)
  rw [hLHS, hcancel, map_sub, toMul_sub, div_eq_mul_inv, projLineTransitionUnit_zsmul k,
    map_mul, map_inv, hcancel]
  exact (show uMap (algebraMap k (Laur k)).toMonoidHom cm.1⁻¹ =
    uX_laur k ^ (Multiplicative.toAdd cm.2) * u⁻¹ by
    rw [hu, mul_inv, mul_left_comm, mul_inv_cancel, mul_one, map_inv])

/-- `H¹_ét(ℙ¹_k, 𝔾_m) ≃+ ℤ` sending `1 ↦ projLineO1Class k` whenever `H¹_ét(𝔸¹_k, 𝔾_m) = 0`. -/
def projLineH1GmAddEquiv (k : Type u) [Field k]
    (hA1 : Subsingleton ((Spec (.of k[X])).smallEtaleGm.H.{u} 1)) :
    (projectiveLine k).smallEtaleGm.H.{u} 1 ≃+ ℤ :=
  (AddEquiv.ofBijective (projLineH1GmFromZ k)
    ⟨injective_projLineH1GmFromZ k, surjective_projLineH1GmFromZ k hA1⟩).symm

/-- The inverse of `projLineH1GmAddEquiv` maps `1 : ℤ` to `projLineO1Class k`. -/
@[simp] lemma projLineH1GmAddEquiv_symm_one (k : Type u) [Field k]
    (hA1 : Subsingleton ((Spec (.of k[X])).smallEtaleGm.H.{u} 1)) :
    (projLineH1GmAddEquiv k hA1).symm 1 = projLineO1Class k := by exact one_zsmul _

/-- `projLineH1GmAddEquiv` maps `projLineO1Class k` to `1 : ℤ`. -/
@[simp] lemma projLineH1GmAddEquiv_o1Class (k : Type u) [Field k]
    (hA1 : Subsingleton ((Spec (.of k[X])).smallEtaleGm.H.{u} 1)) :
    projLineH1GmAddEquiv k hA1 (projLineO1Class k) = 1 :=
  (projLineH1GmAddEquiv k hA1).symm.injective <| by
    rw [AddEquiv.symm_apply_apply, projLineH1GmAddEquiv_symm_one]

private lemma subsingleton_A1_H_succ_gm (k : Type u) [Field k] [IsAlgClosed k] (r : ℕ) :
    Subsingleton ((Spec (.of k[X])).smallEtaleGm.H.{u} (r + 1)) :=
  @Equiv.subsingleton _ _ (smallEtaleGmHAddEquivOfSchemeIso (Scheme.Spec.mapIso
    (IsLocalization.atUnits k[X] (Submonoid.powers (1 : k[X])) (S := Localization.Away (1 : k[X]))
      (by rintro _ ⟨_, rfl⟩; simp)).toRingEquiv.toCommRingCatIso.op) (r + 1)).symm.toEquiv
    (subsingleton_H_succ_smallEtaleGm_localization_away_polynomial (k := k) (f := 1) one_ne_zero r)

/-- Over any algebraically closed field `k`, `Pic(ℙ¹_k) ≃ H¹_ét(ℙ¹_k, 𝔾_m) ≃+ ℤ`. -/
@[expose] def projLineH1GmAddEquivOfAlgClosed (k : Type u) [Field k] [IsAlgClosed k] :
    (projectiveLine k).smallEtaleGm.H.{u} 1 ≃+ ℤ :=
  projLineH1GmAddEquiv k
    (@Equiv.subsingleton _ _ (smallEtaleGmHAddEquivOfSchemeIso (Scheme.Spec.mapIso
      (IsLocalization.atUnits k[X] (Submonoid.powers (1 : k[X])) (S := Localization.Away (1 : k[X]))
        (by rintro _ ⟨_, rfl⟩; simp)).toRingEquiv.toCommRingCatIso.op) 1).symm.toEquiv
      (subsingleton_H_succ_smallEtaleGm_localization_away_polynomial (k := k) (f := 1)
        one_ne_zero 0))

/-- `projLineH1GmAddEquivOfAlgClosed` maps `projLineO1Class k` to `1 : ℤ`. -/
@[simp] lemma projLineH1GmAddEquivOfAlgClosed_o1Class (k : Type u) [Field k] [IsAlgClosed k] :
    projLineH1GmAddEquivOfAlgClosed k (projLineO1Class k) = 1 :=
  projLineH1GmAddEquiv_o1Class k _

private def rootsOfUnityAlgClosureEquiv (k : Type u) [Field k] [IsSepClosed k] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : k)) :
    Additive (rootsOfUnity n k) ≃+ Additive (rootsOfUnity n (AlgebraicClosure k)) :=
  let L := AlgebraicClosure k
  let f := MonoidHom.toAdditive (restrictRootsOfUnity (algebraMap k L) n)
  AddEquiv.ofBijective f <| by
    have hinj : Function.Injective f := fun _ _ h ↦ Additive.toMul.injective <| Subtype.ext <|
      Units.ext <| (algebraMap k L).injective (congrArg (fun z : Additive (rootsOfUnity n L) ↦
        (z.toMul : Lˣ).1) h)
    obtain ⟨e₁⟩ := exists_linearEquiv_rootsOfUnity k n hn
    obtain ⟨e₂⟩ := exists_linearEquiv_rootsOfUnity L n (by simpa using hn.map (algebraMap k L))
    have h' := Finite.injective_iff_bijective.mp (e₂.symm.injective.comp (hinj.comp e₁.injective))
    exact ⟨hinj, fun y ↦ let ⟨x, hx⟩ := h'.2 (e₂.symm y); ⟨e₁ x, e₂.symm.injective hx⟩⟩

private def smallEtaleMuBaseChangeAddEquiv {k A B : Type u} [Field k] [IsSepClosed k] [CommRing A]
    [Nontrivial A] [Algebra k A] [CommRing B] [Algebra (AlgebraicClosure k) B]
    (e : TensorProduct k (AlgebraicClosure k) A ≃+* B) (n : ℕ) [NeZero n] (hn : IsUnit (n : k))
    (r : ℕ) : ((Spec (.of A)).smallEtaleMu n).H.{u} r ≃+ ((Spec (.of B)).smallEtaleMu n).H.{u} r :=
  (sheafHMapAddEquiv (smallEtaleMuIsoLocallyConstant (specHom (algebraMap k A)) n hn) r).trans <|
    (smallEtaleLocallyConstantBaseChangeAddEquiv e _ r).trans <|
      (sheafHMapAddEquiv (smallEtaleLocallyConstantAbIsoOfAddEquiv _
        (rootsOfUnityAlgClosureEquiv k n hn)) r).trans
        (sheafHMapAddEquiv (smallEtaleMuIsoLocallyConstant (specHom (algebraMap _ B)) n
          (hn.map (algebraMap k (AlgebraicClosure k)))) r).symm

private lemma subsingleton_H_succ_smallEtaleMu_of_gm {L R : Type u} [Field L] [CommRing R]
    [Algebra L R] (n : ℕ) (hn : IsUnit (n : L))
    (hGm : ∀ r : ℕ, Subsingleton ((Spec (.of R)).smallEtaleGm.H.{u} (r + 1)))
    (hpow : ∀ u : Rˣ, ∃ v : Rˣ, v ^ n = u) (q : ℕ) :
    Subsingleton (((Spec (.of R)).smallEtaleMu n).H.{u} (q + 1)) := by
  let S := Spec (.of R); let hnS := isUnit_base_top (specHom (algebraMap L R)) hn
  have hsc := Scheme.shortExact_smallEtaleKummerShortComplex S n hnS
  cases q with
  | zero =>
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have : Subsingleton ((S.smallEtaleKummerShortComplex n).X₂.H.{u} 1) := hGm 0
    obtain ⟨y, rfl⟩ := Sheaf.H.longSequence_exact₁ hsc x (Subsingleton.elim _ _) rfl
    obtain ⟨v, hv⟩ := hpow (uMap (gIsoHom R).toMonoidHom (S.smallEtaleGmH0AddEquiv y).toMul)
    rw [← S.smallEtaleGmH0AddEquiv.symm_apply_apply y, ← S.kummerDelta_apply n hnS]
    exact (S.kummerDelta_eq_zero_iff n hnS _).mpr ⟨uMap (gIsoInv R).toMonoidHom v, Units.ext <|
      (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.injective <| by
        change gIsoHom R ((gIsoInv R v.1) ^ n) = _
        rw [← map_pow, (Scheme.ΓSpecIso (.of R)).inv_hom_id_apply]; exact congrArg Units.val hv⟩
  | succ q => exact Sheaf.H.subsingleton_X₁ hsc (q + 1) (q + 2) rfl (hGm q) (hGm (q + 1))

private def laurentTensorEquiv (k L : Type u) [Field k] [Field L] [Algebra k L] :
    TensorProduct k L (Laur k) ≃+* Laur L := by
  let f : TensorProduct k L (Laur k) →ₐ[L] Laur L :=
    Algebra.TensorProduct.lift (Algebra.ofId L _)
      (IsLocalization.Away.liftAlgHom (S := Laur k) (Polynomial.X : k[X])
        (f := (IsScalarTower.toAlgHom k L[X] _).comp (Polynomial.mapAlgHom (Algebra.ofId k L)))
        (by simpa using IsLocalization.Away.algebraMap_isUnit (Polynomial.X : L[X])))
      fun _ _ ↦ .all _ _
  let gP : L[X] →ₐ[L] TensorProduct k L (Laur k) :=
    Polynomial.aeval ((1 : L) ⊗ₜ[k] algebraMap k[X] _ Polynomial.X)
  let g : Laur L →ₐ[L] TensorProduct k L (Laur k) :=
    IsLocalization.Away.liftAlgHom (Polynomial.X : L[X]) (f := gP) (by
      simpa [gP] using (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : k[X])).map
        (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := Laur k)))
  refine (AlgEquiv.ofAlgHom f g ?_ ?_).toRingEquiv
  · exact AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (Submonoid.powers
      (Polynomial.X : L[X])) <| Polynomial.ringHom_ext' (RingHom.ext fun c ↦ by
        change f (g (algebraMap L[X] (Laur L) (Polynomial.C c))) =
          algebraMap L[X] (Laur L) (Polynomial.C c)
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply L L[X],
          g.commutes, f.commutes])
      (by change f (g (algebraMap L[X] _ Polynomial.X)) = _; simp [f, g, gP])
  · exact Algebra.TensorProduct.ext (AlgHom.ext fun c ↦ by
        change g (f (algebraMap L _ c)) = algebraMap L _ c; rw [f.commutes, g.commutes]) <|
      AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (Submonoid.powers
        (Polynomial.X : k[X])) <| Polynomial.ringHom_ext' (RingHom.ext fun c ↦ by
          have hfC : f ((1 : L) ⊗ₜ[k] algebraMap k[X] (Laur k) (Polynomial.C c)) =
              algebraMap L (Laur L) (algebraMap k L c) := by
            simp only [f, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
              IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
            exact (((IsScalarTower.toAlgHom k L[X] (Laur L)).comp
              (Polynomial.mapAlgHom (Algebra.ofId k L))).commutes c).trans
              (IsScalarTower.algebraMap_apply k L (Laur L) c)
          change g (f ((1 : L) ⊗ₜ[k] algebraMap k[X] (Laur k) (Polynomial.C c))) =
            (1 : L) ⊗ₜ[k] algebraMap k[X] (Laur k) (Polynomial.C c)
          rw [hfC, g.commutes]
          change algebraMap k L c ⊗ₜ[k] (1 : Laur k) =
            (1 : L) ⊗ₜ[k] algebraMap k[X] (Laur k) (Polynomial.C c)
          rw [← mul_one (algebraMap k L c), ← Algebra.smul_def, TensorProduct.smul_tmul,
            Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply k k[X] (Laur k),
            Polynomial.algebraMap_eq])
        (by change g (f ((1 : L) ⊗ₜ[k] algebraMap k[X] _ Polynomial.X)) = _; simp [f, g, gP])

private lemma subsingleton_affineLine_H_succ_mu (k : Type u) [Field k] [IsSepClosed k] (n : ℕ)
    [NeZero n] (hn : IsUnit (n : k)) (q : ℕ) :
    Subsingleton (((Spec (.of k[X])).smallEtaleMu n).H.{u} (q + 1)) := by
  let L := AlgebraicClosure k
  exact @Equiv.subsingleton _ _
    (smallEtaleMuBaseChangeAddEquiv (polyEquivTensor k L).symm.toRingEquiv n hn (q + 1)).toEquiv <|
    subsingleton_H_succ_smallEtaleMu_of_gm (L := L) (R := L[X]) n
      (by simpa using hn.map (algebraMap k L) : IsUnit (n : L)) (subsingleton_A1_H_succ_gm L)
      (fun u ↦ by
        obtain ⟨c, hcU, hcEq⟩ := Polynomial.isUnit_iff.mp u.isUnit
        obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c (NeZero.pos n)
        have haU : IsUnit a := isUnit_iff_ne_zero.mpr fun h0 ↦
          hcU.ne_zero (by rw [← ha, h0, zero_pow (NeZero.ne n)])
        exact ⟨uMap Polynomial.C.toMonoidHom haU.unit,
          Units.ext (by simp [Units.val_pow_eq_pow_val, ← map_pow, ha, hcEq])⟩) q

private lemma gmLine_cohomology_aux (k : Type u) [Field k] [IsSepClosed k] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : k)) :
    (∃ f : ZMod n →+ ((Spec (.of (Laur k))).smallEtaleMu n).H.{u} 1, Function.Surjective f) ∧
    ∀ q : ℕ, Subsingleton (((Spec (.of (Laur k))).smallEtaleMu n).H.{u} (q + 2)) := by
  let L := AlgebraicClosure k; let SL := Spec (.of (Laur L))
  have hnL : IsUnit (n : L) := by simpa using hn.map (algebraMap k L)
  have := isDomain_laur (k := k); have : Nontrivial (Laur k) := inferInstance
  let eTr (r : ℕ) := smallEtaleMuBaseChangeAddEquiv (laurentTensorEquiv k L) n hn r
  have hGm (r : ℕ) : Subsingleton (SL.smallEtaleGm.H.{u} (r + 1)) :=
    subsingleton_H_succ_smallEtaleGm_localization_away_polynomial (k := L) Polynomial.X_ne_zero r
  have hnSL := isUnit_base_top (specHom (algebraMap L (Laur L))) hnL
  have hsc := Scheme.shortExact_smallEtaleKummerShortComplex SL n hnSL
  refine ⟨?_, fun q ↦ @Equiv.subsingleton _ _ (eTr (q + 2)).toEquiv
    (Sheaf.H.subsingleton_X₁ hsc (q + 1) (q + 2) rfl (hGm q) (hGm (q + 1)))⟩
  let uX : Γ(SL, ⊤)ˣ := uMap (gIsoInv (Laur L)).toMonoidHom (uX_laur L)
  let ψ : ZMod n →+ (SL.smallEtaleMu n).H.{u} 1 := ZMod.lift n ⟨
    AddMonoidHom.mk' (fun m ↦ m • SL.kummerDelta n hnSL (Additive.ofMul uX))
      (fun _ _ ↦ add_zsmul _ _ _),
    by change (n : ℤ) • SL.kummerDelta n hnSL (Additive.ofMul uX) = 0
       rw [← map_zsmul, SL.kummerDelta_eq_zero_iff]
       exact ⟨uX, by change uX ^ n = uX ^ (n : ℤ); rw [zpow_natCast]⟩⟩
  refine ⟨(eTr 1).symm.toAddMonoidHom.comp ψ, (eTr 1).symm.surjective.comp fun y ↦ ?_⟩
  have : Subsingleton ((SL.smallEtaleKummerShortComplex n).X₂.H.{u} 1) := hGm 0
  obtain ⟨x0, rfl⟩ := Sheaf.H.longSequence_exact₁ hsc y (Subsingleton.elim _ _) rfl
  let cm := laurentUnitsEquiv L
    (uMap (gIsoHom (Laur L)).toMonoidHom (SL.smallEtaleGmH0AddEquiv x0).toMul)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq cm.1.1 (NeZero.pos n)
  have haU : IsUnit a := isUnit_iff_ne_zero.mpr fun h0 ↦
    cm.1.ne_zero (by rw [← ha, h0, zero_pow (NeZero.ne n)])
  refine ⟨((Multiplicative.toAdd cm.2 : ℤ) : ZMod n), sub_eq_zero.mp ?_⟩
  rw [← SL.smallEtaleGmH0AddEquiv.symm_apply_apply x0, ← SL.kummerDelta_apply n hnSL, ZMod.lift_coe]
  change Multiplicative.toAdd cm.2 • SL.kummerDelta n hnSL (Additive.ofMul uX) -
    SL.kummerDelta n hnSL (SL.smallEtaleGmH0AddEquiv x0) = 0
  rw [← map_zsmul, ← map_sub, SL.kummerDelta_eq_zero_iff]
  refine ⟨uMap ((gIsoInv (Laur L)).comp (algebraMap L (Laur L))).toMonoidHom haU.unit⁻¹,
    uMap_ringEquiv_injective (Scheme.ΓSpecIso (.of (Laur L))).commRingCatIsoToRingEquiv ?_⟩
  have hcm : uMap (gIsoHom (Laur L)).toMonoidHom (SL.smallEtaleGmH0AddEquiv x0).toMul =
      uMap (algebraMap L (Laur L)).toMonoidHom cm.1 * uX_laur L ^ (Multiplicative.toAdd cm.2) :=
    ((laurentUnitsEquiv L).symm_apply_apply _).symm.trans (laurentUnitsEquiv_symm_apply L cm)
  have hpow : (uMap (algebraMap L (Laur L)).toMonoidHom haU.unit⁻¹) ^ n =
      (uMap (algebraMap L (Laur L)).toMonoidHom cm.1)⁻¹ := by
    rw [← map_pow, ← map_inv]; refine congrArg (uMap _) (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_pow,
      haU.unit_spec, ha]
  have hLHS : uMap (gIsoHom (Laur L)).toMonoidHom
      (uMap ((gIsoInv (Laur L)).comp (algebraMap L (Laur L))).toMonoidHom haU.unit⁻¹) =
      uMap (algebraMap L (Laur L)).toMonoidHom haU.unit⁻¹ :=
    Units.ext ((Scheme.ΓSpecIso (.of (Laur L))).inv_hom_id_apply _)
  change uMap (gIsoHom (Laur L)).toMonoidHom
      ((uMap ((gIsoInv (Laur L)).comp (algebraMap L (Laur L))).toMonoidHom haU.unit⁻¹) ^ n) =
    uMap (gIsoHom (Laur L)).toMonoidHom
      ((Multiplicative.toAdd cm.2 • Additive.ofMul uX - SL.smallEtaleGmH0AddEquiv x0).toMul)
  rw [toMul_sub, div_eq_mul_inv, toMul_zsmul, toMul_ofMul, map_pow, hLHS, hpow, map_mul, map_inv,
    hcm, mul_inv, show uMap (gIsoHom (Laur L)).toMonoidHom (uX ^ (Multiplicative.toAdd cm.2)) =
      uX_laur L ^ (Multiplicative.toAdd cm.2) from (map_zpow _ _ _).trans <|
        congrArg (· ^ _) (Units.ext ((Scheme.ΓSpecIso (.of (Laur L))).inv_hom_id_apply _)),
    mul_left_comm, mul_inv_cancel, mul_one]

private def projLine_H'_mu_iso (k : Type u) [Field k] [IsSepClosed k] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : k)) {R : Type u} [CommRing R] [Algebra k R] (U : (projectiveLine k).Etale)
    (eU : Spec (.of R) ≅ U.left) (r : ℕ) :
    ((projectiveLine k).smallEtaleMu n).H' r U ≃+ ((Spec (.of R)).smallEtaleMu n).H.{u} r :=
  (smallEtaleH'AddEquivSliceH _ U _ r).trans <|
    (sheafHMapAddEquiv ((smallEtaleSliceRestrict _ U AddCommGrpCat.{u}).mapIso
      (smallEtaleMuIsoLocallyConstant (projectiveLine k ↘ Spec (.of k)) n hn) ≪≫
      smallEtaleSliceRestrictLocallyConstantIso U _) r).trans <|
    (smallEtaleLocallyConstantHAddEquivOfSchemeIso eU _ r).symm.trans <|
      (sheafHMapAddEquiv (smallEtaleMuIsoLocallyConstant (specHom (algebraMap k R)) n hn) r).symm

private lemma subsingleton_projLine_H'_mu_charts (k : Type u) [Field k] [IsSepClosed k] (n : ℕ)
    [NeZero n] (hn : IsUnit (n : k)) (r : ℕ) :
    Subsingleton (((projectiveLine k).smallEtaleMu n).H' (r + 1) (projLineMVSquare k).X₂) ∧
    Subsingleton (((projectiveLine k).smallEtaleMu n).H' (r + 1) (projLineMVSquare k).X₃) :=
  let hA := subsingleton_affineLine_H_succ_mu k n hn r
  let f (i : Fin 2) := (projectiveLine.polynomialChartι k i).isoOpensRange
  ⟨@Equiv.subsingleton _ _ (projLine_H'_mu_iso k n hn _ (f 0) (r + 1)).toEquiv hA,
   @Equiv.subsingleton _ _ (projLine_H'_mu_iso k n hn _ (f 1) (r + 1)).toEquiv hA⟩

/-- **Part (a), `H⁰_ét(ℙ¹_k, underline(μ_n(k)^{⊗ i})) ≃+ μ_n(k)^{⊗ i}`** for any field `k`,
`n : ℕ`, `i : ℤ` (agreeing with `μ_{n,ℙ¹_k}^{⊗ i}` when `k` is separably closed and `n ∈ kˣ`). -/
@[expose] def projLineH0MuTwistAddEquiv (k : Type u) [Field k] (n : ℕ) (i : ℤ) :
    (smallEtaleMuTwist k (projectiveLine k) n i).H.{u} 0 ≃+ muTensorPower k n i :=
  smallEtaleMuTwistH0AddEquiv k (projectiveLine k) n i

private lemma projLineChernClass_eq_mv_delta (k : Type u) [Field k] (n : ℕ) (hn : IsUnit (n : k)) :
    let P1 := projectiveLine k; let mv := projLineMVSquare k
    let hK := Scheme.shortExact_smallEtaleKummerShortComplex P1 n (isUnit_base_top (P1 ↘ _) hn)
    projLineChernClass k n hn = ((P1.smallEtaleMu n).cohomologyPresheafObjIsoH 2
        (projLineX4Term k)).hom
      (mv.δ (P1.smallEtaleMu n) 1 2 rfl
        (((cohomologyZeroSectionsEquiv P1.smallEtaleGm mv.X₁).symm
          (projLineTransitionUnit k)).comp hK.extClass (zero_add 1))) := by
  intro P1 mv hK; let hT := projLineX4Term k
  let x0 := (cohomologyZeroSectionsEquiv P1.smallEtaleGm mv.X₁).symm (projLineTransitionUnit k)
  change (((P1.smallEtaleGm.cohomologyPresheafObjIsoH 1 hT).hom
    (mayerVietorisSectionClass mv P1.smallEtaleGm (projLineTransitionUnit k))).comp
      hK.extClass rfl) = _
  rw [mayerVietorisSectionClass_apply, Sheaf.cohomologyPresheafObjIsoH_hom_apply,
    Sheaf.cohomologyPresheafObjIsoH_hom_apply]
  change ((Abelian.Ext.mk₀ hT.freeYonedaSheafIsoConstant.inv).comp
      (mv.shortComplex_shortExact.extClass.comp x0 (add_zero 1)) (zero_add 1)).comp
      hK.extClass rfl =
    (Abelian.Ext.mk₀ hT.freeYonedaSheafIsoConstant.inv).comp
      (mv.shortComplex_shortExact.extClass.comp (x0.comp hK.extClass (zero_add 1)) rfl) (zero_add 2)
  exact (Abelian.Ext.comp_assoc _ _ _ (zero_add 1) (show 1 + 1 = 2 from rfl) rfl).trans <|
    congrArg (Abelian.Ext.comp _ · (zero_add 2))
      (Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 1) rfl)

private lemma nsmul_projLineChernClass_eq_zero (k : Type u) [Field k] (n : ℕ)
    (hn : IsUnit (n : k)) : (n : ℤ) • projLineChernClass k n hn = 0 := by
  let P1 := projectiveLine k; let mv := projLineMVSquare k; let F := P1.smallEtaleMu n
  let hK := Scheme.shortExact_smallEtaleKummerShortComplex P1 n (isUnit_base_top (P1 ↘ _) hn)
  let eH2 := (F.cohomologyPresheafObjIsoH 2
    (projLineX4Term k)).addCommGroupIsoToAddEquiv
  let eq0 := cohomologyZeroSectionsEquiv P1.smallEtaleGm mv.X₁
  let X1 := (freeYonedaSheafFunctor P1.smallEtaleTopology).obj mv.X₁
  let x0 : Abelian.Ext X1 P1.smallEtaleGm 0 := eq0.symm (projLineTransitionUnit k)
  have hpow : (n : ℤ) • x0 = x0.comp (Abelian.Ext.mk₀ (P1.smallEtalePowHom n)) (add_zero 0) :=
    eq0.injective <| (map_zsmul eq0 (n : ℤ) x0).trans <|
      (congrArg ((n : ℤ) • ·) (eq0.apply_symm_apply _)).trans <|
      ((smallEtaleGmSecEquiv mv.X₁).injective <| Additive.toMul.injective <| Units.ext <|
        ((congrArg Units.val (projLineTransitionUnit_zsmul k n)).trans <|
          congrArg (fun z : Γ(mv.X₁.left, ⊤)ˣ ↦ z.1) ((congrArg (uMap _) (zpow_natCast _ n)).trans
            (map_pow _ _ n))).trans
          (congrArg (fun z : Additive Γ(mv.X₁.left, ⊤)ˣ ↦ z.toMul.1)
            (P1.smallEtalePowHom_app_apply n mv.X₁ (projLineTransitionUnit k))).symm).trans <|
      (congrArg ((P1.smallEtalePowHom n).hom.app (op mv.X₁)) (eq0.apply_symm_apply _).symm).trans
        (cohomologyZeroSectionsEquiv_naturality_right (P1.smallEtalePowHom n) mv.X₁ x0).symm
  have hzero : ((n : ℤ) • x0).comp hK.extClass (zero_add 1) = 0 :=
    (congrArg (·.comp hK.extClass (zero_add 1)) hpow).trans <|
    (Abelian.Ext.comp_assoc _ _ _ (add_zero 0) (zero_add 1) (zero_add 1)).trans <|
    (congrArg (x0.comp · (zero_add 1)) hK.comp_extClass).trans
      (Abelian.Ext.comp_zero x0 F 1 1 (zero_add 1))
  exact (congrArg ((n : ℤ) • ·) (projLineChernClass_eq_mv_delta k n hn)).trans <|
    (map_zsmul eH2 (n : ℤ) _).symm.trans <| (congrArg eH2 <|
    (map_zsmul (mv.δ F 1 2 rfl).hom (n : ℤ) _).symm.trans <|
    (congrArg (mv.δ F 1 2 rfl) <|
      (map_zsmul (hK.extClass.postcomp X1 (zero_add 1)) (n : ℤ) x0).symm.trans hzero).trans
      (map_zero (mv.δ F 1 2 rfl).hom)).trans (map_zero eH2)

private def projLineH2MuFromZMod (k : Type u) [Field k] (n : ℕ) (hn : IsUnit (n : k)) :
    ZMod n →+ ((projectiveLine k).smallEtaleMu n).H.{u} 2 :=
  ZMod.lift n ⟨AddMonoidHom.mk' (fun m ↦ m • projLineChernClass k n hn) fun _ _ ↦ add_zsmul _ _ _,
    nsmul_projLineChernClass_eq_zero k n hn⟩

private lemma bijective_projLineH2MuFromZMod (k : Type u) [Field k] [IsSepClosed k] (n : ℕ)
    [NeZero n] (hn : IsUnit (n : k)) : Function.Bijective (projLineH2MuFromZMod k n hn) := by
  let P1 := projectiveLine k; let mv := projLineMVSquare k; let F := P1.smallEtaleMu n
  let hT := projLineX4Term k
  let hK := Scheme.shortExact_smallEtaleKummerShortComplex P1 n (isUnit_base_top (P1 ↘ _) hn)
  have hU0 (r : ℕ) := (subsingleton_projLine_H'_mu_charts k n hn r).1
  have hU1 (r : ℕ) := (subsingleton_projLine_H'_mu_charts k n hn r).2
  have hδ_bij : Function.Bijective (mv.δ F 1 2 rfl) :=
    ⟨(AddCommGrpCat.mono_iff_injective _).mp <|
        have := hU0 0; have := hU1 0
        ((mv.sequence_exact F 1 2 rfl).exact' 1 2 3).mono_g
          (((biprod_isZero_iff _ _).2 ⟨AddCommGrpCat.isZero_of_subsingleton _,
            AddCommGrpCat.isZero_of_subsingleton _⟩).eq_of_src _ _),
     (AddCommGrpCat.epi_iff_surjective _).mp (mv.epi_δ F 1 2 rfl (hU0 1) (hU1 1))⟩
  obtain ⟨fX1, hfX1⟩ := (gmLine_cohomology_aux k n hn).1
  let eH2 := (F.cohomologyPresheafObjIsoH 2 hT).addCommGroupIsoToAddEquiv
  let gSurj : ZMod n →+ F.H.{u} 2 := eH2.toAddMonoidHom.comp <| (mv.δ F 1 2 rfl).hom.comp <|
    (projLine_H'_mu_iso k n hn mv.X₁ (projLineOverlapIso k) 1).symm.toAddMonoidHom.comp fX1
  have hgSurj : Function.Surjective gSurj :=
    eH2.surjective.comp (hδ_bij.2.comp
      ((projLine_H'_mu_iso k n hn mv.X₁ _ 1).symm.surjective.comp hfX1))
  let eq0 := cohomologyZeroSectionsEquiv P1.smallEtaleGm mv.X₁
  let X1 := (freeYonedaSheafFunctor P1.smallEtaleTopology).obj mv.X₁
  let x0 : Abelian.Ext X1 P1.smallEtaleGm 0 := eq0.symm (projLineTransitionUnit k)
  have hinj : Function.Injective (projLineH2MuFromZMod k n hn) :=
    (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
      have hma : m • projLineChernClass k n hn = 0 := (ZMod.lift_coe n _ m).symm.trans ha
      have h0 : (m • x0).comp hK.extClass (zero_add 1) = 0 := hδ_bij.1 <| eH2.injective <|
        (congrArg (fun z ↦ eH2 (mv.δ F 1 2 rfl z))
          (map_zsmul (hK.extClass.postcomp X1 (zero_add 1)) m x0)).trans <|
        (congrArg eH2 (map_zsmul (mv.δ F 1 2 rfl).hom m _)).trans <|
        (map_zsmul eH2 m _).trans <|
          (congrArg (m • ·) (projLineChernClass_eq_mv_delta k n hn).symm).trans <|
          hma.trans <| (map_zero eH2).symm.trans (congrArg eH2 (map_zero (mv.δ F 1 2 rfl).hom).symm)
      obtain ⟨y0, hy0⟩ := ((ShortComplex.ab_exact_iff_function_exact _).mp
        ((Abelian.Ext.covariantSequence_exact X1 hK 0 1 (zero_add 1)).exact' 1 2 3) (m • x0)).mp h0
      let y := eq0 y0
      have hy : (P1.smallEtalePowHom n).hom.app (op mv.X₁) y = m • projLineTransitionUnit k :=
        (cohomologyZeroSectionsEquiv_naturality_right (P1.smallEtalePowHom n) mv.X₁ y0).symm.trans
          <| (congrArg eq0 hy0).trans <| (map_zsmul eq0 m x0).trans
            (congrArg (m • ·) (eq0.apply_symm_apply _))
      let eRing := projLineOverlapRingEquiv k; let toA := smallEtaleGmSecEquiv (X := P1) mv.X₁
      let deg (w : P1.smallEtaleGm.obj.obj (op mv.X₁)) : ℤ :=
        Multiplicative.toAdd (laurentUnitsEquiv k (uMap eRing.symm.toMonoidHom (toA w).toMul)).2
      have hEq := congrArg deg hy
      have hL : deg ((P1.smallEtalePowHom n).hom.app (op mv.X₁) y) = n * deg y := by
        dsimp only [deg]
        rw [show toA ((P1.smallEtalePowHom n).hom.app (op mv.X₁) y) =
            Additive.ofMul ((toA y).toMul ^ n) from P1.smallEtalePowHom_app_apply n mv.X₁ (toA y),
          toMul_ofMul, map_pow, map_pow]; simp
      have hR0 : uMap eRing.symm.toMonoidHom (toA (m • projLineTransitionUnit k)).toMul =
          (laurentUnitsEquiv k).symm (1, Multiplicative.ofAdd m) :=
        (congrArg (uMap eRing.symm.toMonoidHom) (projLineTransitionUnit_zsmul k m)).trans <|
          (Units.ext (eRing.symm_apply_apply _)).trans <|
            (one_mul _).symm.trans (congrArg (· * uX_laur k ^ m) (map_one _).symm)
      have hR : deg (m • projLineTransitionUnit k) = m := by
        dsimp only [deg]; rw [hR0, MulEquiv.apply_symm_apply]; rfl
      rw [hL, hR] at hEq; exact (ZMod.intCast_zmod_eq_zero_iff_dvd m n).mpr ⟨_, hEq.symm⟩
  have hbij := (Finite.injective_iff_bijective).mp ((Function.injective_surjInv hgSurj).comp hinj)
  exact ⟨hinj, fun y ↦ let ⟨b, hb⟩ := hgSurj y; let ⟨a, ha⟩ := hbij.2 b
    ⟨a, (Function.surjInv_eq hgSurj _).symm.trans ((congrArg gSurj ha).trans hb)⟩⟩

/-- **Part (a), `H²_ét(ℙ¹_k, μ_n) ≃+ ZMod n`** via Kummer `c₁(𝒪(1))` over separably closed `k`. -/
def projLineH2MuAddEquiv (k : Type u) [Field k] [IsSepClosed k] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : k)) : ((projectiveLine k).smallEtaleMu n).H.{u} 2 ≃+ ZMod n :=
  (AddEquiv.ofBijective (projLineH2MuFromZMod k n hn) (bijective_projLineH2MuFromZMod k n hn)).symm

/-- `projLineH2MuAddEquiv` maps `projLineChernClass k n hn` to `1 : ZMod n`. -/
@[simp] lemma projLineH2MuAddEquiv_chernClass (k : Type u) [Field k] [IsSepClosed k] (n : ℕ)
    [NeZero n] (hn : IsUnit (n : k)) :
    projLineH2MuAddEquiv k n hn (projLineChernClass k n hn) = 1 :=
  (projLineH2MuAddEquiv k n hn).symm.injective <| by
    rw [AddEquiv.symm_apply_apply, show (1 : ZMod n) = ((1 : ℤ) : ZMod n) from Int.cast_one.symm]
    change projLineChernClass k n hn = projLineH2MuFromZMod k n hn ((1 : ℤ) : ZMod n)
    rw [projLineH2MuFromZMod, ZMod.lift_coe]; exact (one_zsmul _).symm

/-- Modulus-reduction compatibility of `projLineH2MuAddEquiv` for `m ∣ m'`. -/
theorem projLineH2MuAddEquiv_reduce (k : Type u) [Field k] [IsSepClosed k] {m m' : ℕ} [NeZero m]
    [NeZero m'] (hdvd : m ∣ m') (hm' : IsUnit (m' : k))
    (x : ((projectiveLine k).smallEtaleMu m').H.{u} 2) :
    projLineH2MuAddEquiv k m (isUnit_of_dvd hdvd hm')
        (Sheaf.H.map (smallEtaleMuReduce (projectiveLine k) hdvd) 2 x) =
      ZMod.castHom hdvd (ZMod m) (projLineH2MuAddEquiv k m' hm' x) := by
  obtain ⟨a, rfl⟩ := (projLineH2MuAddEquiv k m' hm').symm.surjective x
  obtain ⟨r, rfl⟩ := ZMod.intCast_surjective a
  rw [AddEquiv.apply_symm_apply, map_intCast (ZMod.castHom hdvd (ZMod m)) r,
    show (r : ZMod m') = r • (1 : ZMod m') from (zsmul_one r).symm,
    ← projLineH2MuAddEquiv_chernClass k m' hm', map_zsmul (projLineH2MuAddEquiv k m' hm').symm r,
    AddEquiv.symm_apply_apply, map_zsmul, smallEtaleMuReduce_projLineChernClass k hdvd hm',
    map_zsmul, projLineH2MuAddEquiv_chernClass, zsmul_one]

private def projLineH2MuTwistFrom (k : Type u) [Field k] [IsSepClosed k] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : k)) (i : ℤ) :
    muTensorPower k n (i - 1) →+ (smallEtaleMuTwist k (projectiveLine k) n i).H.{u} 2 :=
  let P1 := projectiveLine k; let π := P1 ↘ Spec (.of k)
  let eCongr : smallEtaleMuTwist k P1 n (i - 1 + 1) ≅ smallEtaleMuTwist k P1 n i :=
    smallEtaleLocallyConstantAbIsoOfAddEquiv P1
      (muTensorPowerCongr k n (sub_add_cancel i 1)).toAddEquiv
  have h1 : ∀ a b, smallEtaleMuShiftHom k P1 n (i - 1) (a + b) =
      smallEtaleMuShiftHom k P1 n (i - 1) a + smallEtaleMuShiftHom k P1 n (i - 1) b := fun _ _ ↦
    Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦ abExt fun _ ↦ LocallyConstant.ext fun _ ↦
      (congrArg (muTensorPowerShiftSuccHom k n (i - 1)) (TensorProduct.add_tmul _ _ _)).trans
        (map_add _ _ _)
  AddMonoidHom.mk' (fun a ↦ Sheaf.H.map ((smallEtaleMuIsoLocallyConstant π n hn).hom ≫
      smallEtaleMuShiftHom k P1 n (i - 1) a ≫ eCongr.hom) 2 (projLineChernClass k n hn))
    fun a b ↦ by rw [h1 a b, Preadditive.add_comp, Preadditive.comp_add, Sheaf.H.map_add_apply]

private lemma bijective_projLineH2MuTwistFrom (k : Type u) [Field k] [IsSepClosed k] (n : ℕ)
    [NeZero n] (hn : IsUnit (n : k)) (i : ℤ) :
    Function.Bijective (projLineH2MuTwistFrom k n hn i) := by
  let P1 := projectiveLine k; let π := P1 ↘ Spec (.of k)
  let eCongr : smallEtaleMuTwist k P1 n (i - 1 + 1) ≅ smallEtaleMuTwist k P1 n i :=
    smallEtaleLocallyConstantAbIsoOfAddEquiv P1
      (muTensorPowerCongr k n (sub_add_cancel i 1)).toAddEquiv
  obtain ⟨x₀, hx₀_uniq, hx₀_bij⟩ := exists_bijective_muTensorPowerShiftSuccHom_tmul k n hn (i - 1)
  let eShift : P1.smallEtaleLocallyConstantAb (Additive (rootsOfUnity n k)) ≅
      smallEtaleMuTwist k P1 n (i - 1 + 1) :=
    smallEtaleLocallyConstantAbIsoOfAddEquiv P1 (AddEquiv.ofBijective
      ({ toFun := fun ζ ↦ muTensorPowerShiftSuccHom k n (i - 1) (x₀ ⊗ₜ[ULift.{u} (ZMod n)] ζ)
         map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
         map_add' := fun _ _ ↦ by rw [TensorProduct.tmul_add, map_add] } :
        Additive (rootsOfUnity n k) →+ muTensorPower k n (i - 1 + 1)) hx₀_bij)
  let eFull : (P1.smallEtaleMu n).H.{u} 2 ≃+ (smallEtaleMuTwist k P1 n i).H.{u} 2 :=
    sheafHMapAddEquiv (smallEtaleMuIsoLocallyConstant π n hn ≪≫ eShift ≪≫ eCongr) 2
  have hψ_zmod (r : ZMod n) : projLineH2MuTwistFrom k n hn i (r • x₀) =
      eFull ((projLineH2MuAddEquiv k n hn).symm r) := by
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective r
    rw [Int.cast_smul_eq_zsmul, map_zsmul, ← zsmul_one (m : ℤ),
      ← projLineH2MuAddEquiv_chernClass k n hn, map_zsmul (projLineH2MuAddEquiv k n hn).symm m,
      AddEquiv.symm_apply_apply, map_zsmul]; rfl
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨r₁, rfl, -⟩ := hx₀_uniq a; obtain ⟨r₂, rfl, -⟩ := hx₀_uniq b
    rw [hψ_zmod, hψ_zmod] at hab
    rw [(projLineH2MuAddEquiv k n hn).symm.injective (eFull.injective hab)]
  · exact ⟨projLineH2MuAddEquiv k n hn (eFull.symm y) • x₀, by
      rw [hψ_zmod, AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply]⟩

/-- **Part (a), choice-free `H²_ét(ℙ¹_k, μ_n^{⊗ i}) ≃+ μ_n^{⊗ (i - 1)}`** via `c₁(𝒪(1))`. -/
def projLineH2MuTwistAddEquiv (k : Type u) [Field k] [IsSepClosed k] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : k)) (i : ℤ) :
    (smallEtaleMuTwist k (projectiveLine k) n i).H.{u} 2 ≃+ muTensorPower k n (i - 1) :=
  (AddEquiv.ofBijective _ (bijective_projLineH2MuTwistFrom k n hn i)).symm

/-- Evaluation of `(projLineH2MuTwistAddEquiv k n hn i).symm` via `projLineChernClass` and
`smallEtaleMuShiftHom`. -/
lemma projLineH2MuTwistAddEquiv_symm_apply (k : Type u) [Field k] [IsSepClosed k] (n : ℕ)
    [NeZero n] (hn : IsUnit (n : k)) (i : ℤ) (a : muTensorPower k n (i - 1)) :
    (projLineH2MuTwistAddEquiv k n hn i).symm a =
      Sheaf.H.map ((smallEtaleMuIsoLocallyConstant (projectiveLine k ↘ Spec (.of k)) n hn).hom ≫
        smallEtaleMuShiftHom k (projectiveLine k) n (i - 1) a ≫
        (smallEtaleLocallyConstantAbIsoOfAddEquiv (projectiveLine k)
          (muTensorPowerCongr k n (sub_add_cancel i 1)).toAddEquiv).hom) 2
        (projLineChernClass k n hn) := by rfl

/-- At twist `i = 1`, `projLineH2MuTwistAddEquiv` maps the image of `projLineChernClass` under
`smallEtaleMuIsoTwistOne` to `(muTensorPowerZeroEquiv k n).symm 1`. -/
@[simp] lemma projLineH2MuTwistAddEquiv_one_chernClass (k : Type u) [Field k] [IsSepClosed k]
    (n : ℕ) [NeZero n] (hn : IsUnit (n : k)) :
    projLineH2MuTwistAddEquiv k n hn 1
        (Sheaf.H.map (smallEtaleMuIsoTwistOne (projectiveLine k ↘ Spec (.of k)) n hn).hom 2
          (projLineChernClass k n hn)) = (muTensorPowerZeroEquiv k n).symm 1 := by
  apply (projLineH2MuTwistAddEquiv k n hn 1).symm.injective
  rw [AddEquiv.symm_apply_apply, projLineH2MuTwistAddEquiv_symm_apply]
  refine congrArg (fun f ↦ Sheaf.H.map f 2 (projLineChernClass k n hn)) ?_
  exact congrArg ((smallEtaleMuIsoLocallyConstant (projectiveLine k ↘ Spec (.of k)) n hn).hom ≫ ·)
    <| Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ abExt fun
      (c : LocallyConstant U.unop.left (Additive (rootsOfUnity n k))) ↦
      LocallyConstant.ext fun y ↦ by
        change (TensorProduct.rid (ULift.{u} (ZMod n)) _).symm (c y) =
          TensorProduct.comm (ULift.{u} (ZMod n)) _ _ ((1 : ULift.{u} (ZMod n)) ⊗ₜ c y)
        rw [TensorProduct.rid_symm_apply, TensorProduct.comm_tmul]

/-- At twist `i = 1`, `projLineH2MuTwistAddEquiv` agrees with `projLineH2MuAddEquiv` under
`smallEtaleMuIsoTwistOne` and `muTensorPowerZeroEquiv`. -/
lemma projLineH2MuTwistAddEquiv_one (k : Type u) [Field k] [IsSepClosed k] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : k)) (x : ((projectiveLine k).smallEtaleMu n).H.{u} 2) :
    muTensorPowerZeroEquiv k n (projLineH2MuTwistAddEquiv k n hn 1
      (Sheaf.H.map (smallEtaleMuIsoTwistOne (projectiveLine k ↘ Spec (.of k)) n hn).hom 2 x)) =
      projLineH2MuAddEquiv k n hn x := by
  obtain ⟨a, rfl⟩ := (projLineH2MuAddEquiv k n hn).symm.surjective x
  obtain ⟨r, rfl⟩ := ZMod.intCast_surjective a
  rw [AddEquiv.apply_symm_apply, show (r : ZMod n) = r • (1 : ZMod n) from (zsmul_one r).symm,
    ← projLineH2MuAddEquiv_chernClass k n hn, map_zsmul (projLineH2MuAddEquiv k n hn).symm r,
    AddEquiv.symm_apply_apply, map_zsmul, map_zsmul, map_zsmul,
    projLineH2MuTwistAddEquiv_one_chernClass, AddEquiv.apply_symm_apply,
    projLineH2MuAddEquiv_chernClass, zsmul_one]

/-- Modulus-reduction compatibility of `projLineH2MuTwistAddEquiv` for `m ∣ m'`. -/
theorem projLineH2MuTwistAddEquiv_reduce (k : Type u) [Field k] [IsSepClosed k] {m m' : ℕ}
    [NeZero m] [NeZero m'] (hdvd : m ∣ m') (hm' : IsUnit (m' : k)) (i : ℤ)
    (x : (smallEtaleMuTwist k (projectiveLine k) m' i).H.{u} 2) :
    projLineH2MuTwistAddEquiv k m (isUnit_of_dvd hdvd hm') i
        (Sheaf.H.map (smallEtaleMuTwistReduce k (projectiveLine k) hdvd i) 2 x) =
      muTensorPowerReduce k hdvd (i - 1) (projLineH2MuTwistAddEquiv k m' hm' i x) := by
  let P1 := projectiveLine k; let π := P1 ↘ Spec (.of k); let hm := isUnit_of_dvd hdvd hm'
  obtain ⟨a, rfl⟩ := (projLineH2MuTwistAddEquiv k m' hm' i).symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  apply (projLineH2MuTwistAddEquiv k m hm i).symm.injective; rw [AddEquiv.symm_apply_apply]
  change Sheaf.H.map (smallEtaleMuTwistReduce k P1 hdvd i) 2 (Sheaf.H.map _ 2
    (projLineChernClass k m' hm')) = Sheaf.H.map _ 2 (projLineChernClass k m hm)
  rw [← Sheaf.H.map_comp_apply, ← smallEtaleMuReduce_projLineChernClass k hdvd hm',
    ← Sheaf.H.map_comp_apply]
  refine congrArg (fun f ↦ Sheaf.H.map f 2 (projLineChernClass k m' hm')) ?_
  rw [Category.assoc, Category.assoc, ← Category.assoc (smallEtaleMuReduce P1 hdvd),
    smallEtaleMuIsoLocallyConstant_reduce_comm π hdvd hm', Category.assoc]
  have hcongr : ∀ {j₁ j₂ : ℤ} (h : j₁ = j₂) (z : muTensorPower k m' j₁),
      muTensorPowerReduce k hdvd j₂ (muTensorPowerCongr k m' h z) =
        muTensorPowerCongr k m h (muTensorPowerReduce k hdvd j₁ z) := by rintro _ _ rfl _; rfl
  exact congrArg ((smallEtaleMuIsoLocallyConstant π m' hm').hom ≫ ·) <|
    Sheaf.hom_ext <| NatTrans.ext <| funext fun _ ↦ abExt fun _ ↦ LocallyConstant.ext fun _ ↦
      (hcongr (sub_add_cancel i 1) _).trans <|
        congrArg (muTensorPowerCongr k m (sub_add_cancel i 1))
          (muTensorPowerReduce_shiftSuccHom k hdvd (i - 1) a _)

/-- **Part (a), vanishing `H^q_ét(ℙ¹_k, μ_n^{⊗ i}) = 0`** for all `q ∉ {0, 2}` and `i : ℤ`. -/
theorem subsingleton_projLine_H_muTwist_of_ne_zero_ne_two (k : Type u) [Field k] [IsSepClosed k]
    (n : ℕ) [NeZero n] (hn : IsUnit (n : k)) (i : ℤ) {q : ℕ} (hq0 : q ≠ 0) (hq2 : q ≠ 2) :
    Subsingleton ((smallEtaleMuTwist k (projectiveLine k) n i).H.{u} q) := by
  let P1 := projectiveLine k; let π := P1 ↘ Spec (.of k); let mv := projLineMVSquare k
  let hT := projLineX4Term k; let F := P1.smallEtaleMu n
  obtain ⟨e₁⟩ := exists_linearEquiv_rootsOfUnity k n hn
  obtain ⟨e₂⟩ := exists_linearEquiv_muTensorPower k n hn i
  suffices h : Subsingleton (F.H.{u} q) from @Equiv.subsingleton _ _
    (sheafHMapAddEquiv (smallEtaleMuIsoLocallyConstant π n hn ≪≫
      smallEtaleLocallyConstantAbIsoOfAddEquiv P1 (e₁.symm.trans e₂).toAddEquiv) q).symm.toEquiv h
  have hU0 (r : ℕ) := (subsingleton_projLine_H'_mu_charts k n hn r).1
  have hU1 (r : ℕ) := (subsingleton_projLine_H'_mu_charts k n hn r).2
  rcases q with _ | _ | _ | r
  · exact absurd rfl hq0
  · refine @Equiv.subsingleton _ _
      ((F.cohomologyPresheafObjIsoH 1 hT).addCommGroupIsoToAddEquiv.symm.toEquiv)
      (subsingleton_of_forall_eq 0 fun y ↦ ?_)
    obtain ⟨s, rfl⟩ := mayerVietorisSectionClass_surjective mv F (hU0 0) (hU1 0) y
    have : IsDomain (Laur k) := isDomain_laur
    have : IrreducibleSpace (Spec (.of (Laur k))) :=
      inferInstanceAs (IrreducibleSpace (PrimeSpectrum (Laur k)))
    have : ConnectedSpace mv.X₁.left :=
      (projLineOverlapIso k).hom.homeomorph.connectedSpace_iff.mp inferInstance
    obtain ⟨x₀⟩ := (inferInstance : Nonempty mv.X₁.left)
    let eLC := smallEtaleMuIsoLocallyConstant π n hn
    let eA (U : P1.Etale) := ((sheafToPresheaf P1.smallEtaleTopology AddCommGrpCat.{u}).mapIso
      eLC).app (op U)
    let cX₁ : LocallyConstant mv.X₁.left (Additive (rootsOfUnity n k)) := (eA mv.X₁).hom s
    refine (mayerVietorisSectionClass_eq_zero_iff mv F s).mpr
      ⟨(eA mv.X₂).inv (LocallyConstant.const _ (cX₁ x₀)), 0, ?_⟩
    rw [map_zero, sub_zero]; apply (eA mv.X₁).addCommGroupIsoToAddEquiv.injective
    exact (ConcreteCategory.congr_hom (eLC.hom.hom.naturality mv.f₁₂.op) _).trans <|
      (congrArg ((P1.smallEtaleLocallyConstantAb _).obj.map mv.f₁₂.op)
        ((eA mv.X₂).inv_hom_id_apply _)).trans <|
        LocallyConstant.ext fun x ↦ congrFun (cX₁.isLocallyConstant.eq_const x) x₀
  · exact absurd rfl hq2
  · have hX1 : Subsingleton (F.H' (r + 2) mv.X₁) :=
      @Equiv.subsingleton _ _ (projLine_H'_mu_iso k n hn mv.X₁ (projLineOverlapIso k)
        (r + 2)).toEquiv ((gmLine_cohomology_aux k n hn).2 r)
    exact @Equiv.subsingleton _ _
      ((F.cohomologyPresheafObjIsoH (r + 3) hT).addCommGroupIsoToAddEquiv.symm.toEquiv)
      (mv.subsingleton_H'_X₄ F (r + 2) (r + 3) rfl hX1 (hU0 (r + 2)) (hU1 (r + 2)))

/-- Direct `smallEtaleMu` vanishing `H^q_ét(ℙ¹_k, μ_n) = 0` for `q ∉ {0, 2}`. -/
theorem subsingleton_projLine_H_mu_of_ne_zero_ne_two (k : Type u) [Field k] [IsSepClosed k]
    (n : ℕ) [NeZero n] (hn : IsUnit (n : k)) {q : ℕ} (hq0 : q ≠ 0) (hq2 : q ≠ 2) :
    Subsingleton (((projectiveLine k).smallEtaleMu n).H.{u} q) :=
  @Equiv.subsingleton _ _ (sheafHMapAddEquiv (smallEtaleMuIsoTwistOne
      (projectiveLine k ↘ Spec (.of k)) n hn) q).toEquiv
    (subsingleton_projLine_H_muTwist_of_ne_zero_ne_two k n hn 1 hq0 hq2)
end ProjectiveLineEtale
/-! ### 4. Affine Space Acyclicity, Non-Vacuity, and Sharpness Counterexamples -/
section AffineSpaceEtale
/-- Affine `d`-space `𝔸^d_k = Spec k[X_0, …, X_{d-1}]`. -/
@[expose] def affineSpace (k : Type u) [CommRing k] (d : ℕ) : Scheme.{u} :=
  Spec (.of (MvPolynomial (Fin d) k))

/-- Projection `𝔸^{d+1}_k ⟶ 𝔸^d_k` forgetting the last coordinate. -/
@[expose] def affineSpaceProj (k : Type u) [CommRing k] (d : ℕ) :
    affineSpace k (d + 1) ⟶ affineSpace k d :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.rename Fin.castSucc).toRingHom)

/-- `𝔸^d_k` is connected over any integral domain `k`. -/
instance instConnectedSpaceAffineSpace (k : Type u) [CommRing k] [IsDomain k] (d : ℕ) :
    ConnectedSpace (affineSpace k d) :=
  have : IrreducibleSpace (affineSpace k d) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (MvPolynomial (Fin d) k)))
  inferInstance

/-- **Part (b), `H⁰_ét(𝔸^d_k, underline(μ_n(k)^{⊗ i})) ≃+ μ_n(k)^{⊗ i}`** for any field `k`,
`d, n : ℕ`, `i : ℤ` (agreeing with `μ_{n,𝔸^d}^{⊗ i}` when `k` is separably closed and `n ∈ kˣ`). -/
@[expose] def affineSpaceH0MuTwistAddEquiv (k : Type u) [Field k] (d n : ℕ) (i : ℤ) :
    (smallEtaleMuTwist k (affineSpace k d) n i).H.{u} 0 ≃+ muTensorPower k n i :=
  smallEtaleMuTwistH0AddEquiv k (affineSpace k d) n i

/-- Modulus-reduction compatibility of `affineSpaceH0MuTwistAddEquiv` for `m ∣ m'`. -/
theorem affineSpaceH0MuTwistAddEquiv_reduce (k : Type u) [Field k] (d : ℕ) {m m' : ℕ} [NeZero m]
    [NeZero m'] (hdvd : m ∣ m') (i : ℤ) (x : (smallEtaleMuTwist k (affineSpace k d) m' i).H.{u} 0) :
    affineSpaceH0MuTwistAddEquiv k d m i
        (Sheaf.H.map (smallEtaleMuTwistReduce k (affineSpace k d) hdvd i) 0 x) =
      muTensorPowerReduce k hdvd i (affineSpaceH0MuTwistAddEquiv k d m' i x) := by
  let Ad := affineSpace k d; let s₀ : Ad := Classical.arbitrary Ad
  exact (Ad.smallEtaleLocallyConstantH0AddEquiv_apply_of_connected
      (muTensorPower k m i) _ s₀).symm.trans <|
    (congrArg (fun c : LocallyConstant Ad _ ↦ c s₀)
      (Sheaf.H.equiv₀_naturality (Scheme.Etale.mkIdTerminal Ad)
        (smallEtaleMuTwistReduce k Ad hdvd i) x).symm).trans <|
    congrArg (muTensorPowerReduce k hdvd i)
      (Ad.smallEtaleLocallyConstantH0AddEquiv_apply_of_connected (muTensorPower k m' i) x s₀)

private lemma subsingleton_affineSpace_zero_H_succ_muTwist (k : Type u) [Field k] [IsSepClosed k]
    (n : ℕ) (i : ℤ) (q : ℕ) :
    Subsingleton ((smallEtaleMuTwist k (affineSpace k 0) n i).H.{u} (q + 1)) :=
  @Equiv.subsingleton _ _ (smallEtaleLocallyConstantHAddEquivOfSchemeIso (Scheme.Spec.mapIso
    (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toRingEquiv.toCommRingCatIso.op)
    (muTensorPower k n i) (q + 1)).symm.toEquiv
    (Scheme.subsingleton_H_succ_of_isSepClosed k
      ((Spec (.of k)).smallEtaleLocallyConstantAb (muTensorPower k n i)) q)

/-- **Part (b), unconditional `H^{q+1}_ét(𝔸^d_k, μ_n^{⊗ i}) = 0` for `d ≤ 1`** over separably
closed `k` with `IsUnit (n : k)`. -/
theorem subsingleton_affineSpace_H_succ_muTwist_of_le_one (k : Type u) [Field k] [IsSepClosed k]
    {d : ℕ} (hd : d ≤ 1) (n : ℕ) [NeZero n] (hn : IsUnit (n : k)) (i : ℤ) (q : ℕ) :
    Subsingleton ((smallEtaleMuTwist k (affineSpace k d) n i).H.{u} (q + 1)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · exact subsingleton_affineSpace_zero_H_succ_muTwist k n i q
  · obtain ⟨e₁⟩ := exists_linearEquiv_rootsOfUnity k n hn
    obtain ⟨e₂⟩ := exists_linearEquiv_muTensorPower k n hn i
    let e1 : MvPolynomial (Fin 1) k ≃ₐ[k] k[X] := (MvPolynomial.finSuccEquiv k 0).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv k (Fin 0)))
    exact @Equiv.subsingleton _ _ ((smallEtaleLocallyConstantHAddEquivOfSchemeIso
      (Scheme.Spec.mapIso e1.toRingEquiv.toCommRingCatIso.op) (muTensorPower k n i)
      (q + 1)).symm.trans (sheafHMapAddEquiv (smallEtaleMuIsoLocallyConstant
        (specHom (algebraMap k k[X])) n hn ≪≫ smallEtaleLocallyConstantAbIsoOfAddEquiv _
        (e₁.symm.trans e₂).toAddEquiv) (q + 1)).symm).toEquiv
      (subsingleton_affineLine_H_succ_mu k n hn q)

/-- **Part (b), unconditional pushforward isomorphism
`π_* underline(μ_n(k)^{⊗ i}) ≅ underline(μ_n(k)^{⊗ i})`** along `affineSpaceProj k d` for any field
`k`, `d, n : ℕ`, `i : ℤ` (agreeing with `μ_n^{⊗ i}` when `k` is separably closed and `n ∈ kˣ`). -/
def affineSpaceProjPushforwardIso (k : Type u) [Field k] (d n : ℕ) (i : ℤ) :
    smallEtaleMuTwist k (affineSpace k d) n i ≅
      ((affineSpaceProj k d).smallEtalePushforward AddCommGrpCat.{u}).obj
        (smallEtaleMuTwist k (affineSpace k (d + 1)) n i) := by
  let R := MvPolynomial (Fin d) k; let f := affineSpaceProj k d
  have hIso : IsIso (smallEtaleLocallyConstantPushforwardHom f (muTensorPower k n i)) :=
    isIso_smallEtaleLocallyConstantPushforwardHom_of_locally_connected f _ fun U ↦ by
      choose D iCR iDom iAlg iEt iD iOI hRD hx using exists_affine_domain_open_etale_spec U
      let V (x : U.left) : (affineSpace k d).Etale :=
        have := U.prop; have := iOI x; Scheme.Etale.mk (iD x ≫ U.hom)
      let g (x : U.left) : V x ⟶ U :=
        (Scheme.Etale.forgetFullyFaithful _).preimage (Over.homMk (iD x) rfl)
      refine ⟨U.left, V, g, (Scheme.mem_smallEtaleTopology_iff _).mpr fun x ↦
        let ⟨y, hy⟩ := hx x; ⟨V x, g x, y, Sieve.ofArrows_mk _ _ x, hy⟩, fun x ↦ ?_⟩
      let _ := iCR x; let _ := iDom x; let _ := iAlg x; have := iEt x
      have : IrreducibleSpace (V x).left := inferInstanceAs (IrreducibleSpace (PrimeSpectrum (D x)))
      have hconnV : ConnectedSpace (V x).left := inferInstance
      let _ : Algebra R (MvPolynomial (Fin (d + 1)) k) :=
        (MvPolynomial.rename Fin.castSucc).toRingHom.toAlgebra
      let σ : Fin (d + 1) ≃ Fin (d + 1) :=
        { toFun := Fin.lastCases 0 Fin.succ, invFun := Fin.cases (Fin.last d) Fin.castSucc
          left_inv := Fin.lastCases (by simp) (by simp)
          right_inv := Fin.cases (by simp) (by simp) }
      let e0 := (MvPolynomial.renameEquiv k σ).trans (MvPolynomial.finSuccEquiv k d)
      let e1 : MvPolynomial (Fin (d + 1)) k ≃ₐ[R] R[X] :=
        { toRingEquiv := e0.toRingEquiv
          commutes' := fun r ↦ by
            change e0 (MvPolynomial.rename Fin.castSucc r) = Polynomial.C r
            induction r using MvPolynomial.induction_on with
            | C a =>
              rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, e0.commutes,
                IsScalarTower.algebraMap_apply k R R[X], Polynomial.algebraMap_eq,
                MvPolynomial.algebraMap_eq]
            | add _ _ hp hq => simp [hp, hq]
            | mul_X _ _ hp =>
              simp only [map_mul, hp, MvPolynomial.rename_X, e0, AlgEquiv.trans_apply,
                MvPolynomial.renameEquiv_apply, σ, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
              rw [MvPolynomial.finSuccEquiv_X_succ] }
      let ePoly := (Algebra.TensorProduct.congr (.refl : D x ≃ₐ[R] D x) e1).trans
        (polyEquivTensor R (D x)).symm
      let isoPB : (f.smallEtaleBaseChange.obj (V x)).left ≅ Spec (.of (D x)[X]) :=
        Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app (V x)) ≪≫
          pullback.congrHom (hRD x).symm rfl ≪≫ pullbackSpecIso R (D x) _ ≪≫
          Scheme.Spec.mapIso ePoly.symm.toRingEquiv.toCommRingCatIso.op
      have : IrreducibleSpace (Spec (.of (D x)[X])) :=
        inferInstanceAs (IrreducibleSpace (PrimeSpectrum (D x)[X]))
      exact ⟨hconnV, isoPB.inv.homeomorph.connectedSpace_iff.mp inferInstance⟩
  exact @asIso _ _ _ _ _ hIso

/-- The forward morphism of `affineSpaceProjPushforwardIso` is the canonical pushforward map. -/
@[simp] lemma affineSpaceProjPushforwardIso_hom (k : Type u) [Field k] (d n : ℕ) (i : ℤ) :
    (affineSpaceProjPushforwardIso k d n i).hom =
      smallEtaleLocallyConstantPushforwardHom (affineSpaceProj k d) (muTensorPower k n i) := by
  rfl

/-- **Part (b), Leray homotopy reduction**: `R^{r+1} π_* (μ_n^{⊗ i}) = 0` along
`𝔸^{d'+1}_k ⟶ 𝔸^{d'}_k` (`d' < d`) implies `H^{q+1}_ét(𝔸^d_k, μ_n^{⊗ i}) = 0`. -/
theorem subsingleton_affineSpace_H_succ_muTwist_of_higherDirectImage_zero (k : Type u) [Field k]
    [IsSepClosed k] (d n : ℕ) (i : ℤ)
    (hR : ∀ (d' : ℕ), d' < d → ∀ r : ℕ, IsZero (((affineSpaceProj k d').smallEtaleHigherDirectImage
      (r + 1)).obj (smallEtaleMuTwist k (affineSpace k (d' + 1)) n i))) (q : ℕ) :
    Subsingleton ((smallEtaleMuTwist k (affineSpace k d) n i).H.{u} (q + 1)) := by
  induction d with
  | zero => exact subsingleton_affineSpace_zero_H_succ_muTwist k n i q
  | succ d ih =>
    exact @Equiv.subsingleton _ _ ((sheafHMapAddEquiv
      (affineSpaceProjPushforwardIso k d n i) (q + 1)).trans (AddEquiv.ofBijective _
        ((affineSpaceProj k d).bijective_smallEtaleLerayEdge_of_isZero_higherDirectImage
          (hR d (Nat.lt_succ_self d)) (q + 1)))).symm.toEquiv
      (ih fun d' hd' ↦ hR d' (Nat.lt_succ_of_lt hd'))

/- Closed 0-binder non-vacuity checks over `AlgebraicClosure (ULift ℚ)`. -/
private abbrev Qbar := AlgebraicClosure (ULift.{u} ℚ)

private lemma isUnit_two_qbar : IsUnit (2 : Qbar.{u}) := isUnit_iff_ne_zero.mpr fun h ↦
  two_ne_zero (congrArg ULift.down ((algebraMap (ULift.{u} ℚ) Qbar.{u}).injective
    ((map_ofNat (algebraMap (ULift.{u} ℚ) Qbar.{u}) 2).trans (h.trans (map_zero _).symm))))

example : Nonempty (((projectiveLine Qbar.{u}).smallEtaleMu 2).H.{u} 2 ≃+ ZMod 2) ∧
    Subsingleton (((projectiveLine Qbar.{u}).smallEtaleMu 2).H.{u} 1) :=
  ⟨⟨projLineH2MuAddEquiv _ 2 isUnit_two_qbar⟩,
    subsingleton_projLine_H_mu_of_ne_zero_ne_two _ 2 isUnit_two_qbar one_ne_zero (by decide)⟩

example : Nonempty ((smallEtaleMuTwist Qbar.{u} (affineSpace Qbar.{u} 2) 2 0).H.{u} 0 ≃+ ZMod 2) ∧
    Subsingleton ((smallEtaleMuTwist Qbar.{u} (affineSpace Qbar.{u} 1) 2 1).H.{u} 1) :=
  ⟨⟨(affineSpaceH0MuTwistAddEquiv _ 2 2 0).trans (muTensorPowerZeroEquiv _ 2)⟩,
    subsingleton_affineSpace_H_succ_muTwist_of_le_one _ le_rfl 2 isUnit_two_qbar 1 0⟩

private lemma nontrivial_H1_smallEtaleMu_two_of_rat_section {X : Scheme.{u}}
    (π : X ⟶ Spec (.of (ULift.{u} ℚ))) (ev : Γ(X, ⊤) →+* ℚ) :
    Nontrivial ((X.smallEtaleMu 2).H.{u} 1) := by
  have h2X : IsUnit (2 : Γ(X, ⊤)) := isUnit_base_top π (isUnit_iff_ne_zero.mpr (by decide))
  refine ⟨⟨X.kummerDelta 2 h2X (Additive.ofMul (-1)), 0, fun h0 ↦ ?_⟩⟩
  obtain ⟨z, hz⟩ := (X.kummerDelta_eq_zero_iff 2 h2X (Additive.ofMul (-1))).mp h0
  have hsq : (ev z.1) ^ 2 = -1 := by simpa using congrArg ev (congrArg Units.val hz)
  exact (show ¬((0 : ℚ) ≤ -1) by decide) (hsq ▸ sq_nonneg (ev z.1))

/-- Sharpness (non-separably-closed base): `H¹_ét(ℙ¹_ℚ, μ_2)` is nontrivial. -/
theorem nontrivial_projLine_H1_smallEtaleMu_two_rat :
    Nontrivial (((projectiveLine (ULift.{u} ℚ)).smallEtaleMu 2).H.{u} 1) :=
  nontrivial_H1_smallEtaleMu_two_of_rat_section (projectiveLine _ ↘ Spec (.of _))
    ((ULift.ringEquiv (R := ℚ)).toRingHom.comp <| (gIsoHom (ULift.{u} ℚ)).comp
      (projectiveLine.infinitySection (ULift.{u} ℚ)).appTop.hom)

/-- Sharpness (non-separably-closed base): `H¹_ét(𝔸^d_ℚ, μ_2)` is nontrivial for every `d : ℕ`. -/
theorem nontrivial_affineSpace_H1_smallEtaleMu_two_rat (d : ℕ) :
    Nontrivial (((affineSpace (ULift.{u} ℚ) d).smallEtaleMu 2).H.{u} 1) :=
  nontrivial_H1_smallEtaleMu_two_of_rat_section (specHom MvPolynomial.C)
    ((ULift.ringEquiv (R := ℚ)).toRingHom.comp <| (MvPolynomial.eval 0).comp (gIsoHom _))

/-- Sharpness (`char(k) = p = n`): `H¹_ét(𝔸^{d+1}_k, ℤ/p)` is nontrivial (Artin–Schreier). -/
theorem nontrivial_affineSpace_H1_smallEtaleZMod_charP (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (d : ℕ) :
    Nontrivial (((affineSpace k (d + 1)).smallEtaleZMod p).H.{u} 1) := by
  let R := MvPolynomial (Fin (d + 1)) k; let Ad := affineSpace k (d + 1)
  have hp0 : (p : Γ(Ad, ⊤)) = 0 := (map_natCast (gIsoInv R) p).symm.trans <|
    (congrArg (gIsoInv R) ((map_natCast (MvPolynomial.C : k →+* R) p).symm.trans <|
      (congrArg MvPolynomial.C (CharP.cast_eq_zero k p)).trans (map_zero _))).trans (map_zero _)
  let x0 : Γ(Ad, ⊤) := gIsoInv R (MvPolynomial.X 0)
  refine ⟨⟨Ad.artinSchreierDelta p hp0 x0, 0, fun h0 ↦ ?_⟩⟩
  obtain ⟨b, hb⟩ := (Ad.artinSchreierDelta_eq_zero_iff p hp0 x0).mp h0
  let ev : R →+* k[X] :=
    (MvPolynomial.aeval fun i : Fin (d + 1) ↦ if i = 0 then (Polynomial.X : k[X]) else 0).toRingHom
  let g := gIsoHom R; let q : k[X] := ev (g b)
  have hq : q ^ p - q = Polynomial.X := by
    have h1 : g b ^ p - g b = MvPolynomial.X 0 :=
      (congrArg (· - g b) (map_pow g b p).symm).trans <| (map_sub g (b ^ p) b).symm.trans <|
        (congrArg g hb).trans ((Scheme.ΓSpecIso (.of R)).inv_hom_id_apply (MvPolynomial.X 0))
    exact (congrArg (· - q) (map_pow ev (g b) p).symm).trans <| (map_sub ev _ _).symm.trans <|
      (congrArg ev h1).trans (by change MvPolynomial.aeval _ (MvPolynomial.X 0) = _; simp)
  by_cases hdeg : q.natDegree = 0
  · obtain ⟨_, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg
    have h : (q ^ p - q).natDegree = 0 := by rw [← hc, ← map_pow, ← map_sub, Polynomial.natDegree_C]
    rw [hq, Polynomial.natDegree_X] at h; omega
  · have hpos : 1 ≤ q.natDegree := Nat.pos_of_ne_zero hdeg
    have hlt : q.natDegree < (q ^ p).natDegree := by
      rw [Polynomial.natDegree_pow]
      exact (one_mul _).symm.trans_lt (Nat.mul_lt_mul_of_pos_right (Fact.out : p.Prime).one_lt hpos)
    have hsub : (q ^ p - q).natDegree = (q ^ p).natDegree :=
      (sub_eq_add_neg (q ^ p) q).symm ▸ Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rwa [Polynomial.natDegree_neg])
    rw [hq, Polynomial.natDegree_X, Polynomial.natDegree_pow] at hsub
    have := Nat.mul_le_mul (Fact.out : p.Prime).two_le hpos; omega

/-- Sharpness (`char(k) = p = n`): on `ℙ¹_k` in characteristic `p`, `μ_p` is zero. -/
theorem isZero_projLine_smallEtaleMu_charP (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] : IsZero ((projectiveLine k).smallEtaleMu p) := by
  let P1 := projectiveLine k; rw [IsZero.iff_id_eq_zero]
  refine Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ abExt fun x ↦ Additive.toMul.injective <|
    Subtype.ext <| Units.ext <| TopCat.Presheaf.section_ext U.unop.left.sheaf ⊤ _ _ fun y _ ↦ by
      let x' : Additive (rootsOfUnity p Γ(U.unop.left, ⊤)) := x
      let γ := (U.unop.left.presheaf.germ ⊤ y trivial).hom
      have : IsRegularLocalRing (U.unop.left.presheaf.stalk y) :=
        ((U.unop.hom).isRegularLocalRing_stalk_iff_of_flat_of_formallyUnramified y).mp
          (projectiveLine.isRegularLocalRing_stalk k (U.unop.hom y))
      have : IsDomain (U.unop.left.presheaf.stalk y) := TauCeti.IsRegularLocalRing.isDomain
      have : CharP (U.unop.left.presheaf.stalk y) p :=
        (RingHom.charP_iff_charP (γ.comp (baseRingHom (P1 ↘ Spec (.of k)) U.unop)) p).mp
          inferInstance
      have hzp : (γ x'.toMul.1.1) ^ p = 1 := (map_pow γ _ p).symm.trans <|
        (congrArg γ ((Units.val_pow_eq_pow_val x'.toMul.1 p).symm.trans
          (congrArg Units.val ((mem_rootsOfUnity p _).mp x'.toMul.2)))).trans (map_one _)
      have h0 : (γ x'.toMul.1.1 - 1) ^ p = 0 := by rw [sub_pow_char, hzp, one_pow, sub_self]
      exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)).trans (map_one _).symm
end AffineSpaceEtale
end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
