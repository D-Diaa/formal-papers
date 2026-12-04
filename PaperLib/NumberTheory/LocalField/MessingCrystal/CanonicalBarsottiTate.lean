module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.TensorProduct.Quotient
public import PaperLib.AlgebraicGeometry.GroupScheme.DivisionShear
public import PaperLib.NumberTheory.LocalField.MessingCrystal.BarsottiTateGroup
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Constant
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Isogeny
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Scheme
public import TauCeti.Algebra.MonoidAlgebra.Exactness
public import TauCeti.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation

/-!
# Canonical Barsotti–Tate Groups and Cartier Duality

This module constructs the canonical height-`1` Barsotti–Tate groups `ℚ_p/ℤ_p` (`qpZp`) and
`μ_{p^∞}` (`muPInfinity`) over `Spec (.of R)` for an arbitrary commutative ring `R`, establishes
their Cartier duality `(muPInfinity R p).dual R ≅ qpZp R p` and
`(qpZp R p).dual R ≅ muPInfinity R p`, and proves scheme-theoretic torsion exactness
(`IsTorsionExact`) for both families over every commutative ring `R`.

## Main declarations

* `MessingCrystal.zmodCharGroup`, `MessingCrystal.charProj`, `MessingCrystal.charIncl`,
  `MessingCrystal.charPowHom`: cyclic character groups `ℤ/p^nℤ` in `FGCommGrpCat.{u}` with
  reduction projections, `p`-fold inclusions, and power endomorphisms.
* `MessingCrystal.qpZp`, `MessingCrystal.muPInfinity`: the constant Barsotti–Tate group
  `ℚ_p/ℤ_p` and the multiplicative-type Barsotti–Tate group `μ_{p^∞}` over `Spec (.of R)`.
* `MessingCrystal.muPInfinityDualIso`, `MessingCrystal.qpZpDualIso`: Cartier duality
  identifications `(muPInfinity R p).dual R ≅ qpZp R p` and `(qpZp R p).dual R ≅ muPInfinity R p`.
* `MessingCrystal.isTorsionExact_qpZp`, `MessingCrystal.isTorsionExact_muPInfinity`:
  `IsTorsionExact` for both canonical Barsotti–Tate groups over every commutative ring `R`.

## References

* J. Tate, *`p`-divisible groups*, Proc. Conf. Local Fields (Driebergen, 1966), Springer, 1967.
* W. Messing, *The Crystals Associated to Barsotti-Tate Groups*, Lecture Notes in Math. 264,
  Springer, 1972, Ch. I–II.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace MessingCrystal

universe u v

/-! ### 1. Cyclic Character Groups and Exactness -/

section CyclicCharacters

/-- The cyclic character group `ℤ/p^nℤ` lifted into `FGCommGrpCat.{u}` via
`RootsOfUnityGroup.characterGroup`. -/
abbrev zmodCharGroup (p n : ℕ) : FGCommGrpCat.{u} :=
  RootsOfUnityGroup.characterGroup.{u} (p ^ n)

/-- Finiteness of `zmodCharGroup p n = ℤ/p^nℤ` when `p ≠ 0`. -/
scoped instance instFiniteZModCharGroup (p n : ℕ) [NeZero p] :
    Finite (zmodCharGroup.{u} p n) := by
  change Finite (ULift.{u} (Multiplicative (ZMod (p ^ n))))
  infer_instance

private def zmodInclAddHom (p n : ℕ) : ZMod (p ^ n) →+ ZMod (p ^ (n + 1)) :=
  ZMod.lift (p ^ n)
    ⟨{ toFun := fun k : ℤ ↦ (p : ZMod (p ^ (n + 1))) * (k : ZMod (p ^ (n + 1)))
       map_zero' := by simp
       map_add' := fun a b ↦ by push_cast; ring },
      by
        change (p : ZMod (p ^ (n + 1))) *
          (((p ^ n : ℕ) : ℤ) : ZMod (p ^ (n + 1))) = 0
        push_cast
        rw [← pow_succ', ← Nat.cast_pow]
        exact ZMod.natCast_self (p ^ (n + 1))⟩

private lemma zmodInclAddHom_natCast (p n k : ℕ) :
    zmodInclAddHom p n (k : ZMod (p ^ n)) =
      (p : ZMod (p ^ (n + 1))) * (k : ZMod (p ^ (n + 1))) := by
  rw [← Int.cast_natCast k, zmodInclAddHom, ZMod.lift_coe]
  change (p : ZMod (p ^ (n + 1))) * ((k : ℤ) : ZMod (p ^ (n + 1))) = _
  push_cast
  rfl

private lemma zmodInclAddHom_apply (p n : ℕ) [NeZero p] (x : ZMod (p ^ n)) :
    zmodInclAddHom p n x = (p : ZMod (p ^ (n + 1))) * (x.val : ZMod (p ^ (n + 1))) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact zmodInclAddHom_natCast p n x.val

private lemma zmodInclAddHom_injective (p n : ℕ) [NeZero p] :
    Function.Injective (zmodInclAddHom p n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [zmodInclAddHom_apply, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, pow_succ'] at hx
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hdvd : p ^ n ∣ x.val := (Nat.mul_dvd_mul_iff_left hp_pos).mp hx
  exact (ZMod.val_eq_zero x).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt x))

private def zmodProjAddHom (p n : ℕ) : ZMod (p ^ (n + 1)) →+ ZMod (p ^ n) :=
  (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom

private lemma zmodProjAddHom_apply (p n : ℕ) (y : ZMod (p ^ (n + 1))) :
    zmodProjAddHom p n y = ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) y :=
  rfl

private lemma zmodProjAddHom_surjective (p n : ℕ) :
    Function.Surjective (zmodProjAddHom p n) :=
  ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ n))

private def mulLiftCharacterHom {m n : ℕ} (f : ZMod m →+ ZMod n) :
    RootsOfUnityGroup.characterGroup.{u} m ⟶ RootsOfUnityGroup.characterGroup.{u} n :=
  FGCommGrpCat.ofHom <|
    (MulEquiv.ulift.symm :
      Multiplicative (ZMod n) ≃* ULift.{u} (Multiplicative (ZMod n))).toMonoidHom.comp <|
      f.toMultiplicative.comp
        (MulEquiv.ulift :
          ULift.{u} (Multiplicative (ZMod m)) ≃* Multiplicative (ZMod m)).toMonoidHom

private lemma mulLiftCharacterHom_apply_up {m n : ℕ} (f : ZMod m →+ ZMod n)
    (x : Multiplicative (ZMod m)) :
    (mulLiftCharacterHom.{u} f).hom.hom (ULift.up x) =
      ULift.up (Multiplicative.ofAdd (f x.toAdd)) :=
  rfl

/-- Natural reduction projection `ℤ/p^{n+1}ℤ ↠ ℤ/p^nℤ` in `FGCommGrpCat.{u}`. -/
def charProj (p n : ℕ) : zmodCharGroup.{u} p (n + 1) ⟶ zmodCharGroup.{u} p n :=
  mulLiftCharacterHom.{u} (zmodProjAddHom p n)

/-- Natural `p`-fold inclusion `ℤ/p^nℤ ↪ ℤ/p^{n+1}ℤ` sending `1 ↦ p` in `FGCommGrpCat.{u}`. -/
def charIncl (p n : ℕ) : zmodCharGroup.{u} p n ⟶ zmodCharGroup.{u} p (n + 1) :=
  mulLiftCharacterHom.{u} (zmodInclAddHom p n)

/-- Scalar power endomorphism `x ↦ x ^ k` on any group in `FGCommGrpCat.{u}`. -/
@[expose]
def charPowHom (G : FGCommGrpCat.{u}) (k : ℕ) : G ⟶ G :=
  FGCommGrpCat.ofHom (powMonoidHom k : G →* G)

@[simp]
theorem charPowHom_apply (G : FGCommGrpCat.{u}) (k : ℕ) (x : G) :
    (charPowHom G k).hom.hom x = x ^ k :=
  rfl

/-- Reduction `charProj p n : ℤ/p^{n+1}ℤ → ℤ/p^nℤ` is surjective. -/
theorem charProj_surjective (p n : ℕ) : Function.Surjective (charProj.{u} p n).hom.hom := by
  intro y
  obtain ⟨x, hx⟩ := zmodProjAddHom_surjective p n y.down.toAdd
  refine ⟨ULift.up (Multiplicative.ofAdd x), ?_⟩
  rw [charProj, mulLiftCharacterHom_apply_up]; simp only [toAdd_ofAdd]; rw [hx, ofAdd_toAdd]

/-- When `p ≠ 0`, `charIncl p n : ℤ/p^nℤ → ℤ/p^{n+1}ℤ` (`1 ↦ p`) is injective. -/
theorem charIncl_injective (p n : ℕ) [NeZero p] :
    Function.Injective (charIncl.{u} p n).hom.hom := by
  intro ⟨x⟩ ⟨y⟩ hxy
  rw [charIncl, mulLiftCharacterHom_apply_up, mulLiftCharacterHom_apply_up] at hxy
  exact congrArg (fun z ↦ ULift.up (Multiplicative.ofAdd z))
    (zmodInclAddHom_injective p n (Multiplicative.ofAdd.injective (congrArg ULift.down hxy)))

/-- Composition `charIncl p n ≫ charProj p n` equals the `p`-th power map on `ℤ/p^nℤ`. -/
theorem charIncl_comp_charProj (p n : ℕ) [NeZero p] :
    charIncl.{u} p n ≫ charProj.{u} p n = charPowHom (zmodCharGroup.{u} p n) p := by
  apply FGCommGrpCat.hom_ext; apply MonoidHom.ext; intro ⟨x⟩
  change (charProj.{u} p n).hom.hom ((charIncl.{u} p n).hom.hom (ULift.up x)) = (ULift.up x) ^ p
  rw [charIncl, charProj, mulLiftCharacterHom_apply_up, mulLiftCharacterHom_apply_up]
  simp only [toAdd_ofAdd]
  have hpow : zmodProjAddHom p n (zmodInclAddHom p n x.toAdd) = p • x.toAdd := by
    rw [zmodInclAddHom_apply, zmodProjAddHom_apply, map_mul, ZMod.castHom_apply,
      ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow p (Nat.le_succ n)),
      ZMod.cast_natCast (pow_dvd_pow p (Nat.le_succ n)), ZMod.natCast_zmod_val, nsmul_eq_mul]
  rw [hpow, ofAdd_nsmul, ofAdd_toAdd]; rfl

/-- Composition `charProj p n ≫ charIncl p n` equals the `p`-th power map on `ℤ/p^{n+1}ℤ`. -/
theorem charProj_comp_charIncl (p n : ℕ) [NeZero p] :
    charProj.{u} p n ≫ charIncl.{u} p n = charPowHom (zmodCharGroup.{u} p (n + 1)) p := by
  apply FGCommGrpCat.hom_ext; apply MonoidHom.ext; intro ⟨y⟩
  change (charIncl.{u} p n).hom.hom ((charProj.{u} p n).hom.hom (ULift.up y)) = (ULift.up y) ^ p
  rw [charIncl, charProj, mulLiftCharacterHom_apply_up, mulLiftCharacterHom_apply_up]
  simp only [toAdd_ofAdd]
  have hpow : zmodInclAddHom p n (zmodProjAddHom p n y.toAdd) = p • y.toAdd := by
    rw [zmodProjAddHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val,
      zmodInclAddHom_natCast, ZMod.natCast_zmod_val, nsmul_eq_mul]
  rw [hpow, ofAdd_nsmul, ofAdd_toAdd]; rfl

private lemma charPowHom_self_eq_one (p n : ℕ) :
    (charPowHom (zmodCharGroup.{u} p n) (p ^ n)).hom.hom = 1 := by
  apply MonoidHom.ext; intro ⟨x⟩; apply congrArg ULift.up
  change x ^ (p ^ n) = 1
  have hadd : (p ^ n) • x.toAdd = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [← ofAdd_toAdd x, ← ofAdd_nsmul, hadd, ofAdd_zero]

/-- Raising to the `p^n`-th power annihilates `zmodCharGroup p n`. -/
theorem charPowHom_pow_self (p n : ℕ) :
    charPowHom (zmodCharGroup.{u} p n) (p ^ n) = charPowHom (zmodCharGroup.{u} p n) 0 := by
  apply FGCommGrpCat.hom_ext
  rw [charPowHom_self_eq_one]
  apply MonoidHom.ext; intro ⟨x⟩; rw [MonoidHom.one_apply, charPowHom_apply, pow_zero]

/-- The image of `(-)^{p^n}` on `ℤ/p^{n+1}ℤ` equals `ker (charProj p n)`. -/
theorem mrange_charPowHom_eq_mker_charProj (p n : ℕ) [NeZero p] :
    MonoidHom.mrange (charPowHom (zmodCharGroup.{u} p (n + 1)) (p ^ n)).hom.hom =
      MonoidHom.mker (charProj.{u} p n).hom.hom := by
  ext ⟨y⟩; rw [MonoidHom.mem_mrange, MonoidHom.mem_mker]; constructor
  · rintro ⟨⟨x⟩, hx⟩
    have hx' : x ^ (p ^ n) = y := congrArg ULift.down hx
    rw [charProj, mulLiftCharacterHom_apply_up]
    apply congrArg ULift.up; apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_one]
    rw [← hx', toAdd_pow, zmodProjAddHom_apply, map_nsmul, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul]
  · intro hy
    rw [charProj, mulLiftCharacterHom_apply_up] at hy
    have h0 : zmodProjAddHom p n y.toAdd = 0 := ofAdd_eq_one.mp (congrArg ULift.down hy)
    rw [zmodProjAddHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val,
      ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    refine ⟨ULift.up (Multiplicative.ofAdd (k : ZMod (p ^ (n + 1)))), congrArg ULift.up ?_⟩
    change (Multiplicative.ofAdd (k : ZMod (p ^ (n + 1)))) ^ (p ^ n) = y
    rw [← ofAdd_nsmul, nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val, ofAdd_toAdd]

/-- The image of `charIncl p n` equals the `p^n`-torsion kernel in `ℤ/p^{n+1}ℤ`. -/
theorem mrange_charIncl_eq_mker_charPowHom (p n : ℕ) [NeZero p] :
    MonoidHom.mrange (charIncl.{u} p n).hom.hom =
      MonoidHom.mker (charPowHom (zmodCharGroup.{u} p (n + 1)) (p ^ n)).hom.hom := by
  ext ⟨y⟩; rw [MonoidHom.mem_mrange, MonoidHom.mem_mker]; constructor
  · rintro ⟨⟨x⟩, hx⟩
    have hx' : Multiplicative.ofAdd (zmodInclAddHom p n x.toAdd) = y := congrArg ULift.down hx
    apply congrArg ULift.up; change y ^ (p ^ n) = 1
    rw [← hx', ← ofAdd_nsmul, zmodInclAddHom_apply, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul,
      ← pow_succ, ZMod.natCast_self, zero_mul, ofAdd_zero]
  · intro hy
    have hy' : y ^ (p ^ n) = 1 := congrArg ULift.down hy
    have h0 : (p ^ n) • y.toAdd = 0 := by rw [← ofAdd_eq_one, ofAdd_nsmul, ofAdd_toAdd]; exact hy'
    rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val y.toAdd, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at h0
    have h0' : p ^ n * p ∣ p ^ n * y.toAdd.val := (pow_succ p n) ▸ h0
    obtain ⟨k, hk⟩ :=
      (Nat.mul_dvd_mul_iff_left (pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) n)).mp h0'
    refine ⟨ULift.up (Multiplicative.ofAdd (k : ZMod (p ^ n))), ?_⟩
    rw [charIncl, mulLiftCharacterHom_apply_up]; apply congrArg ULift.up; simp only [toAdd_ofAdd]
    rw [zmodInclAddHom_natCast, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val, ofAdd_toAdd]

end CyclicCharacters

/-! ### 2. Canonical Barsotti–Tate Groups `ℚ_p/ℤ_p` and `μ_{p^∞}` -/

section CanonicalBTGroups

private lemma nontrivial_of_specPoint {R : Type u} [CommRing R] (s : Spec (CommRingCat.of R)) :
    Nontrivial R :=
  ⟨⟨1, 0, fun h ↦ s.isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ (by simp [h]) isUnit_one)⟩⟩

private lemma finrank_constantGroup_hom (R : Type u) [CommRing R] [Nontrivial R]
    (G : Type u) [Group G] [Finite G] (x : Spec (CommRingCat.of R)) :
    (ConstantGroup.groupScheme R G).X.hom.finrank x = Nat.card G := by
  classical
  cases nonempty_fintype G
  have : Module.Free R (ConstantGroup.coordinateRing R G) :=
    Module.Free.of_equiv (ConstantGroup.functionLinearEquiv R G).symm
  rw [ConstantGroup.groupScheme_def,
    finrank_hopfSpec R (CommHopfAlgCat.of R (ConstantGroup.coordinateRing R G)) x]
  change Module.rankAtStalk (R := R) (ConstantGroup.coordinateRing R G) x = Nat.card G
  rw [Module.rankAtStalk_eq_finrank_of_free]
  change Module.finrank R (ConstantGroup.coordinateRing R G) = Nat.card G
  rw [LinearEquiv.finrank_eq (ConstantGroup.functionLinearEquiv R G),
    Module.finrank_eq_nat_card_basis (Pi.basisFun R G)]

private lemma natCard_zmodCharGroup (p n : ℕ) :
    Nat.card (zmodCharGroup.{u} p n) = p ^ n :=
  (Nat.card_congr Equiv.ulift).trans
    ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod (p ^ n)))

private lemma hopfSpec_map_convPow_id (R : Type u) [CommRing R]
    (H : CommHopfAlgCat.{u} R) [Coalgebra.IsCocomm R H] (k : ℕ) :
    ((hopfSpec (CommRingCat.of R)).map
        (CommHopfAlgCat.ofHom ((WithConv.toConv (BialgHom.id R H) ^ k).ofConv)).op).hom.hom =
      𝟙 ((hopfSpec (CommRingCat.of R)).obj (op H)).X ^ (k : ℤ) := by
  let φ : WithConv (H →ₐc[R] H) := WithConv.toConv (BialgHom.id R H) ^ k
  change ((hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom φ.ofConv).op).hom.hom =
    𝟙 ((hopfSpec (CommRingCat.of R)).obj (op H)).X ^ (k : ℤ)
  have hsp : AlgebraicGeometry.Spec.mapMulEquiv (R := R) (S := H) (T := H)
      (WithConv.toConv φ.ofConv.toAlgHom) =
      𝟙 ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) ^ (k : ℤ) := by
    have hpow : WithConv.toConv φ.ofConv.toAlgHom = WithConv.toConv (AlgHom.id R H) ^ k :=
      BialgHom.toAlgHom_convPow (WithConv.toConv (BialgHom.id R H)) k
    rw [hpow, map_pow, zpow_natCast]
    congr 1
    ext1
    simp [Spec.mapMulEquiv]
  rw [zpow_natCast] at hsp ⊢
  ext1
  have hL : ((hopfSpec (CommRingCat.of R)).map
      (CommHopfAlgCat.ofHom φ.ofConv).op).hom.hom.left =
      (AlgebraicGeometry.Spec.mapMulEquiv (R := R) (S := H) (T := H)
        (WithConv.toConv φ.ofConv.toAlgHom)).left := rfl
  exact hL.trans (congrArg Over.Hom.left hsp)

private lemma monoidAlgebra_mapDomain_powHom (R : Type u) [CommRing R]
    (G : FGCommGrpCat.{u}) (k : ℕ) :
    MonoidAlgebra.mapDomainBialgHom R (charPowHom G k).hom.hom =
      (WithConv.toConv (BialgHom.id R (MonoidAlgebra R G)) ^ k).ofConv := by
  have hpow : (charPowHom G k).hom.hom = (MonoidHom.id G) ^ k := by
    ext x; simp [charPowHom]
  rw [hpow]
  clear hpow
  induction k with
  | zero =>
    rw [pow_zero]
    change MonoidAlgebra.mapDomainBialgHom R 1 =
      (1 : WithConv (MonoidAlgebra R G →ₐc[R] MonoidAlgebra R G)).ofConv
    apply BialgHom.coe_toAlgHom_injective
    ext x
    simp
  | succ k ih =>
    have hsucc : (MonoidHom.id G) ^ (k + 1) = (MonoidHom.id G) ^ k * MonoidHom.id G := pow_succ _ k
    rw [hsucc, MonoidAlgebra.mapDomainBialgHom_mul, ih, MonoidAlgebra.mapDomainBialgHom_id,
      WithConv.toConv_ofConv, pow_succ]

private lemma constantGroup_coordinateBialgHom_powHom (R : Type u) [CommRing R]
    (G : Type u) [CommGroup G] [Finite G] (k : ℕ) :
    ConstantGroup.coordinateBialgHom R G G (powMonoidHom k : G →* G) =
      (WithConv.toConv (BialgHom.id R (ConstantGroup.coordinateRing R G)) ^ k).ofConv := by
  apply BialgHom.coe_toAlgHom_injective
  rw [ConstantGroup.coordinateBialgHom_toAlgHom]
  have hpow : WithConv.toConv ((WithConv.toConv
      (BialgHom.id R (ConstantGroup.coordinateRing R G)) ^ k).ofConv).toAlgHom =
      WithConv.toConv (AlgHom.id R (ConstantGroup.coordinateRing R G)) ^ k :=
    BialgHom.toAlgHom_convPow _ k
  apply DFunLike.ext
  intro a
  apply (ConstantGroup.functionAlgEquiv R G).injective
  ext g
  rw [ConstantGroup.functionAlgEquiv_coordinateMap_apply, ← ConstantGroup.eval_apply,
    ← ConstantGroup.eval_apply]
  have hev : (AlgHom.mapValue (ConstantGroup.eval R G g)
      (WithConv.toConv (AlgHom.id R (ConstantGroup.coordinateRing R G)) ^ k)).ofConv a =
      ConstantGroup.eval R G (g ^ k) a := by
    rw [map_pow]
    have h0 : AlgHom.mapValue (ConstantGroup.eval R G g)
        (WithConv.toConv (AlgHom.id R (ConstantGroup.coordinateRing R G))) =
        ConstantGroup.toPoints R G g := by
      apply WithConv.ofConv_injective
      ext x
      simp [AlgHom.mapValue_apply, ConstantGroup.toPoints_apply]
    rw [h0, ← map_pow, ConstantGroup.toPoints_apply]
  change ConstantGroup.eval R G (g ^ k) a = _
  rw [← hev, ← hpow, WithConv.ofConv_toConv, AlgHom.mapValue_apply]
  rfl

private lemma grpOver_zpow_id_of_iso {S : Scheme.{u}} {A B : Grp (Over S)}
    (e : A ≅ B) (k : ℤ) :
    e.inv.hom.hom ≫ (𝟙 A.X ^ k) ≫ e.hom.hom.hom = 𝟙 B.X ^ k := by
  let _ : IsMonHom e.hom.hom.hom := e.hom.hom.isMonHom_hom
  let _ : IsMonHom e.inv.hom.hom := e.inv.hom.isMonHom_hom
  have hinv : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 B.X := by
    rw [← Grp.comp_hom_hom, e.inv_hom_id]; rfl
  rw [← Category.assoc, GrpObj.comp_zpow, GrpObj.zpow_comp, Category.comp_id, hinv]

private lemma diagonalizable_groupSchemeMap_powHom_hom (R : Type u) [CommRing R]
    (G : FGCommGrpCat.{u}) (k : ℕ) :
    (DiagonalizableGroup.groupSchemeMap R (charPowHom G k)).hom.hom =
      𝟙 (DiagonalizableGroup.groupScheme R G).X ^ (k : ℤ) := by
  have h1 : (DiagonalizableGroup.coordinateMap R (charPowHom G k)).hom =
      CommHopfAlgCat.ofHom
        ((WithConv.toConv (BialgHom.id R (MonoidAlgebra R G)) ^ k).ofConv) := by
    apply CommHopfAlgCat.hom_ext
    change FiniteTypeCommHopfAlgCat.toBialgHom (DiagonalizableGroup.coordinateMap R _) = _
    rw [DiagonalizableGroup.toBialgHom_coordinateMap]
    exact monoidAlgebra_mapDomain_powHom R G k
  rw [DiagonalizableGroup.groupSchemeMap_def, h1]
  simp only [Grp.comp_hom_hom]
  rw [hopfSpec_map_convPow_id R (DiagonalizableGroup.coordinateRing R G).obj k]
  exact grpOver_zpow_id_of_iso (eqToIso (DiagonalizableGroup.groupScheme_def R G)).symm (k : ℤ)

private lemma constant_groupSchemeMap_powHom_hom (R : Type u) [CommRing R]
    (G : Type u) [CommGroup G] [Finite G] (k : ℕ) :
    (ConstantGroup.groupSchemeMap R (powMonoidHom k : G →* G)).hom.hom =
      𝟙 (ConstantGroup.groupScheme R G).X ^ (k : ℤ) := by
  have h1 : CommHopfAlgCat.ofHom (ConstantGroup.coordinateBialgHom R G G (powMonoidHom k)) =
      CommHopfAlgCat.ofHom ((WithConv.toConv
        (BialgHom.id R (ConstantGroup.coordinateRing R G)) ^ k).ofConv) := by
    apply CommHopfAlgCat.hom_ext
    exact constantGroup_coordinateBialgHom_powHom R G k
  rw [ConstantGroup.groupSchemeMap_def, h1]
  simp only [Grp.comp_hom_hom]
  rw [hopfSpec_map_convPow_id R (CommHopfAlgCat.of R (ConstantGroup.coordinateRing R G)) k]
  exact grpOver_zpow_id_of_iso (eqToIso (ConstantGroup.groupScheme_def R G)).symm (k : ℤ)

private def flfConstantHom (R : Type u) [CommRing R]
    {G H : Type u} [CommGroup G] [Finite G] [CommGroup H] [Finite H] (f : G →* H) :
    ConstantGroup.finiteLocallyFreeGroupScheme R G ⟶
      ConstantGroup.finiteLocallyFreeGroupScheme R H :=
  (Functor.FullyFaithful.ofFullyFaithful
    (FiniteLocallyFreeCommAffineGroupSchemeCat.forgetToGrp R)).preimage <|
      eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R G) ≫
        ConstantGroup.groupSchemeMap R f ≫
        eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R H).symm

private lemma fromAffine_flfConstantHom_hom (R : Type u) [CommRing R]
    {G H : Type u} [CommGroup G] [Finite G] [CommGroup H] [Finite H] (f : G →* H) :
    ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
      (flfConstantHom R f)).hom =
      eqToHom (FiniteFlatCommGroupScheme.grpMk_fromAffine_obj (R := CommRingCat.of R)
          (ConstantGroup.finiteLocallyFreeGroupScheme R G)) ≫
        eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R G) ≫
        ConstantGroup.groupSchemeMap R f ≫
        eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R H).symm ≫
        eqToHom (FiniteFlatCommGroupScheme.grpMk_fromAffine_obj (R := CommRingCat.of R)
          (ConstantGroup.finiteLocallyFreeGroupScheme R H)).symm := by
  rw [FiniteFlatCommGroupScheme.fromAffine_map_hom, flfConstantHom]
  have h := (Functor.FullyFaithful.ofFullyFaithful
    (FiniteLocallyFreeCommAffineGroupSchemeCat.forgetToGrp R)).map_preimage
      (eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R G) ≫
        ConstantGroup.groupSchemeMap R f ≫
        eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R H).symm)
  change (FiniteLocallyFreeCommAffineGroupSchemeCat.forgetToGrp R).map
    ((Functor.FullyFaithful.ofFullyFaithful
      (FiniteLocallyFreeCommAffineGroupSchemeCat.forgetToGrp R)).preimage _) = _
  rw [h]
  simp

private def flfDiagonalizableHom (R : Type u) [CommRing R]
    {G H : FGCommGrpCat.{u}} [Finite G] [Finite H] (f : G ⟶ H) :
    DiagonalizableGroup.finiteLocallyFreeGroupScheme R H ⟶
      DiagonalizableGroup.finiteLocallyFreeGroupScheme R G :=
  (Functor.FullyFaithful.ofFullyFaithful
    (FiniteLocallyFreeCommAffineGroupSchemeCat.forgetToGrp R)).preimage <|
      eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R H) ≫
        DiagonalizableGroup.groupSchemeMap R f ≫
        eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R G).symm

private lemma fromAffine_flfDiagonalizableHom_hom (R : Type u) [CommRing R]
    {G H : FGCommGrpCat.{u}} [Finite G] [Finite H] (f : G ⟶ H) :
    ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
      (flfDiagonalizableHom R f)).hom =
      eqToHom (FiniteFlatCommGroupScheme.grpMk_fromAffine_obj (R := CommRingCat.of R)
          (DiagonalizableGroup.finiteLocallyFreeGroupScheme R H)) ≫
        eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R H) ≫
        DiagonalizableGroup.groupSchemeMap R f ≫
        eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R G).symm ≫
        eqToHom (FiniteFlatCommGroupScheme.grpMk_fromAffine_obj (R := CommRingCat.of R)
          (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G)).symm := by
  rw [FiniteFlatCommGroupScheme.fromAffine_map_hom, flfDiagonalizableHom]
  have h := (Functor.FullyFaithful.ofFullyFaithful
    (FiniteLocallyFreeCommAffineGroupSchemeCat.forgetToGrp R)).map_preimage
      (eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R H) ≫
        DiagonalizableGroup.groupSchemeMap R f ≫
        eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R G).symm)
  change (FiniteLocallyFreeCommAffineGroupSchemeCat.forgetToGrp R).map
    ((Functor.FullyFaithful.ofFullyFaithful
      (FiniteLocallyFreeCommAffineGroupSchemeCat.forgetToGrp R)).preimage _) = _
  rw [h]
  simp

private def flfConstantIso (R : Type u) [CommRing R] (G : Type u) [CommGroup G] [Finite G] :
    Grp.mk ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
      (ConstantGroup.finiteLocallyFreeGroupScheme R G)).toOver ≅ ConstantGroup.groupScheme R G :=
  eqToIso ((FiniteFlatCommGroupScheme.grpMk_fromAffine_obj (R := CommRingCat.of R)
      (ConstantGroup.finiteLocallyFreeGroupScheme R G)).trans
    (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R G))

private def flfConstantHopfIso (R : Type u) [CommRing R] (G : Type u) [CommGroup G] [Finite G] :
    Grp.mk ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
      (ConstantGroup.finiteLocallyFreeGroupScheme R G)).toOver ≅
      (hopfSpec (CommRingCat.of R)).obj
        (op (CommHopfAlgCat.of R (ConstantGroup.coordinateRing R G))) :=
  eqToIso ((FiniteFlatCommGroupScheme.grpMk_fromAffine_obj (R := CommRingCat.of R)
      (ConstantGroup.finiteLocallyFreeGroupScheme R G)).trans
    ((ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R G).trans
      (ConstantGroup.groupScheme_def R G)))

private def flfDiagonalizableIso (R : Type u) [CommRing R] (G : FGCommGrpCat.{u}) [Finite G] :
    Grp.mk ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
      (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G)).toOver ≅
      DiagonalizableGroup.groupScheme R G :=
  eqToIso ((FiniteFlatCommGroupScheme.grpMk_fromAffine_obj (R := CommRingCat.of R)
      (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G)).trans
    (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R G))

private def flfDiagonalizableHopfIso (R : Type u) [CommRing R] (G : FGCommGrpCat.{u}) [Finite G] :
    Grp.mk ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
      (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G)).toOver ≅
      (hopfSpec (CommRingCat.of R)).obj (op (DiagonalizableGroup.coordinateRing R G).obj) :=
  eqToIso ((FiniteFlatCommGroupScheme.grpMk_fromAffine_obj (R := CommRingCat.of R)
      (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G)).trans
    ((DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R G).trans
      (DiagonalizableGroup.groupScheme_def R G)))

private lemma eqToHom_symm_comp {C : Type*} [Category C] {X Y : C} (h : X = Y) :
    eqToHom h.symm ≫ eqToHom h = 𝟙 Y := by subst h; simp

private lemma eqToHom_comp_symm {C : Type*} [Category C] {X Y : C} (h : X = Y) :
    eqToHom h ≫ eqToHom h.symm = 𝟙 X := by subst h; simp

private lemma flfConstantHom_hopfSpec_comm (R : Type u) [CommRing R]
    {G H : Type u} [CommGroup G] [Finite G] [CommGroup H] [Finite H] (f : G →* H) :
    ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map (flfConstantHom R f)).hom ≫
      (flfConstantHopfIso R H).hom =
      (flfConstantHopfIso R G).hom ≫
        (hopfSpec (CommRingCat.of R)).map
          (CommHopfAlgCat.ofHom (ConstantGroup.coordinateBialgHom R G H f)).op := by
  rw [fromAffine_flfConstantHom_hom, ConstantGroup.groupSchemeMap_def]
  dsimp only [flfConstantHopfIso, eqToIso]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id]

private lemma flfDiagonalizableHom_hopfSpec_comm (R : Type u) [CommRing R]
    {G H : FGCommGrpCat.{u}} [Finite G] [Finite H] (f : G ⟶ H) :
    ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        (flfDiagonalizableHom R f)).hom ≫
      (flfDiagonalizableHopfIso R G).hom =
      (flfDiagonalizableHopfIso R H).hom ≫
        (hopfSpec (CommRingCat.of R)).map (DiagonalizableGroup.coordinateMap R f).hom.op := by
  rw [fromAffine_flfDiagonalizableHom_hom, DiagonalizableGroup.groupSchemeMap_def]
  dsimp only [flfDiagonalizableHopfIso, eqToIso]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id]

private lemma grpOver_hom_eq {S : Scheme.{u}} {A B : Grp (Over S)} {u v : A ⟶ B} (h : u = v) :
    u.hom.hom = v.hom.hom :=
  congrArg (fun k : A ⟶ B ↦ k.hom.hom) h

private lemma flfConstantHom_comp_eq_zpow (R : Type u) [CommRing R]
    {G H : Type u} [CommGroup G] [Finite G] [CommGroup H] [Finite H]
    (f : G →* H) (g : H →* G) (k : ℕ) (hcomp : g.comp f = (powMonoidHom k : G →* G)) :
    ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        (flfConstantHom R f)).hom.hom.hom ≫
      ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        (flfConstantHom R g)).hom.hom.hom =
      𝟙 ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
        (ConstantGroup.finiteLocallyFreeGroupScheme R G)).toOver ^ (k : ℤ) := by
  have hgrp : ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
      (flfConstantHom R f)).hom ≫
      ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        (flfConstantHom R g)).hom =
      (flfConstantIso R G).hom ≫ ConstantGroup.groupSchemeMap R (powMonoidHom k : G →* G) ≫
        (flfConstantIso R G).inv := by
    rw [fromAffine_flfConstantHom_hom R f, fromAffine_flfConstantHom_hom R g]
    dsimp only [flfConstantIso, eqToIso]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (ConstantGroup.groupSchemeMap R f), ← ConstantGroup.groupSchemeMap_comp,
      hcomp]
    rfl
  have hhom := grpOver_hom_eq hgrp
  rw [Grp.comp_hom_hom] at hhom
  rw [hhom]
  let e := flfConstantIso R G
  have h1 := grpOver_zpow_id_of_iso e.symm (k : ℤ)
  rw [← constant_groupSchemeMap_powHom_hom] at h1
  exact h1

private lemma flfDiagonalizableHom_comp_eq_zpow (R : Type u) [CommRing R]
    {G H : FGCommGrpCat.{u}} [Finite G] [Finite H]
    (f : H ⟶ G) (g : G ⟶ H) (k : ℕ) (hcomp : g ≫ f = charPowHom G k) :
    ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        (flfDiagonalizableHom R f)).hom.hom.hom ≫
      ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        (flfDiagonalizableHom R g)).hom.hom.hom =
      𝟙 ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
        (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G)).toOver ^ (k : ℤ) := by
  have hgrp : ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
      (flfDiagonalizableHom R f)).hom ≫
      ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        (flfDiagonalizableHom R g)).hom =
      (flfDiagonalizableIso R G).hom ≫ DiagonalizableGroup.groupSchemeMap R (charPowHom G k) ≫
        (flfDiagonalizableIso R G).inv := by
    rw [fromAffine_flfDiagonalizableHom_hom R f, fromAffine_flfDiagonalizableHom_hom R g]
    dsimp only [flfDiagonalizableIso, eqToIso]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (DiagonalizableGroup.groupSchemeMap R f),
      ← DiagonalizableGroup.groupSchemeMap_comp, hcomp]
    rfl
  have hhom := grpOver_hom_eq hgrp
  rw [Grp.comp_hom_hom] at hhom
  rw [hhom]
  let e := flfDiagonalizableIso R G
  have h1 := grpOver_zpow_id_of_iso e.symm (k : ℤ)
  rw [← diagonalizable_groupSchemeMap_powHom_hom] at h1
  exact h1

/-- The constant height-`1` Barsotti–Tate group `ℚ_p/ℤ_p` over `Spec (.of R)` with `n`-th
level `ConstantGroup (ℤ/p^nℤ)`. -/
def qpZp (R : Type u) [CommRing R] (p : ℕ) [NeZero p] :
    BarsottiTateGroup (Spec (CommRingCat.of R)) p where
  height := 1
  level n := (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
    (ConstantGroup.finiteLocallyFreeGroupScheme R (zmodCharGroup.{u} p n))
  incl n := (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
    (flfConstantHom R (charIncl.{u} p n).hom.hom)
  proj n := (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
    (flfConstantHom R (charProj.{u} p n).hom.hom)
  finrank_level n s := by
    have _ : Nontrivial R := nontrivial_of_specPoint s
    rw [one_mul, FiniteFlatCommGroupScheme.fromAffine_obj_structureMap]
    change (ConstantGroup.finiteLocallyFreeGroupScheme R
      (zmodCharGroup.{u} p n)).obj.obj.X.hom.finrank s = p ^ n
    rw [ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj, finrank_constantGroup_hom,
      natCard_zmodCharGroup]
  killed_by_pow n := by
    let e := flfConstantIso R (zmodCharGroup.{u} p n)
    have hpow : (powMonoidHom (p ^ n) : zmodCharGroup.{u} p n →* _) =
        (powMonoidHom 0 : zmodCharGroup.{u} p n →* _) := by
      have h1 : (powMonoidHom (p ^ n) : zmodCharGroup.{u} p n →* _) = 1 :=
        charPowHom_self_eq_one.{u} p n
      rw [h1]; ext x; simp
    have hm := congrArg (fun g ↦ (ConstantGroup.groupSchemeMap R g).hom.hom) hpow
    rw [constant_groupSchemeMap_powHom_hom, constant_groupSchemeMap_powHom_hom,
      Nat.cast_zero, zpow_zero] at hm
    have hp_z : (p : ℤ) ^ n = ((p ^ n : ℕ) : ℤ) := by norm_cast
    rw [hp_z, ← (grpOver_zpow_id_of_iso e.symm ((p ^ n : ℕ) : ℤ)), hm, MonObj.one_comp,
      MonObj.comp_one]
  incl_comp_proj n :=
    flfConstantHom_comp_eq_zpow R (charIncl.{u} p n).hom.hom (charProj.{u} p n).hom.hom p
      (congrArg (fun k : zmodCharGroup.{u} p n ⟶ zmodCharGroup.{u} p n ↦ k.hom.hom)
        (charIncl_comp_charProj.{u} p n))
  proj_comp_incl n :=
    flfConstantHom_comp_eq_zpow R (charProj.{u} p n).hom.hom (charIncl.{u} p n).hom.hom p
      (congrArg (fun k : zmodCharGroup.{u} p (n + 1) ⟶ zmodCharGroup.{u} p (n + 1) ↦ k.hom.hom)
        (charProj_comp_charIncl.{u} p n))

@[simp]
theorem qpZp_height (R : Type u) [CommRing R] (p : ℕ) [NeZero p] :
    (qpZp R p).height = 1 := by
  dsimp [qpZp]

@[simp]
theorem qpZp_level (R : Type u) [CommRing R] (p : ℕ) [NeZero p] (n : ℕ) :
    (qpZp R p).level n = (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
      (ConstantGroup.finiteLocallyFreeGroupScheme R (zmodCharGroup.{u} p n)) := by
  dsimp [qpZp]

private lemma qpZp_incl (R : Type u) [CommRing R] (p : ℕ) [NeZero p] (n : ℕ) :
    (qpZp R p).incl n = eqToHom (qpZp_level R p n) ≫
      (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        (flfConstantHom R (charIncl.{u} p n).hom.hom) ≫
      eqToHom (qpZp_level R p (n + 1)).symm := by
  dsimp only [qpZp]
  change _ = eqToHom (rfl : (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj _ = _) ≫
    _ ≫ eqToHom (rfl : (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj _ = _)
  simp

private lemma qpZp_proj (R : Type u) [CommRing R] (p : ℕ) [NeZero p] (n : ℕ) :
    (qpZp R p).proj n = eqToHom (qpZp_level R p (n + 1)) ≫
      (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        (flfConstantHom R (charProj.{u} p n).hom.hom) ≫
      eqToHom (qpZp_level R p n).symm := by
  dsimp only [qpZp]
  change _ = eqToHom (rfl : (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj _ = _) ≫
    _ ≫ eqToHom (rfl : (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj _ = _)
  simp

/-- The multiplicative height-`1` Barsotti–Tate group `μ_{p^∞}` over `Spec (.of R)` with `n`-th
level `RootsOfUnityGroup.groupScheme R (p ^ n) = D(ℤ/p^nℤ)`. -/
def muPInfinity (R : Type u) [CommRing R] (p : ℕ) [NeZero p] :
    BarsottiTateGroup (Spec (CommRingCat.of R)) p where
  height := 1
  level n := (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
    (DiagonalizableGroup.finiteLocallyFreeGroupScheme R (zmodCharGroup.{u} p n))
  incl n := (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
    (flfDiagonalizableHom R (charProj.{u} p n))
  proj n := (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
    (flfDiagonalizableHom R (charIncl.{u} p n))
  finrank_level n s := by
    have _ : Nontrivial R := nontrivial_of_specPoint s
    rw [one_mul, FiniteFlatCommGroupScheme.fromAffine_obj_structureMap]
    change (DiagonalizableGroup.finiteLocallyFreeGroupScheme R
      (zmodCharGroup.{u} p n)).obj.obj.X.hom.finrank s = p ^ n
    rw [DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj]
    exact TauCeti.GroupScheme.finrank_rootsOfUnity_hom R (p ^ n) s
  killed_by_pow n := by
    let e := flfDiagonalizableIso R (zmodCharGroup.{u} p n)
    have hm := congrArg (fun g ↦ (DiagonalizableGroup.groupSchemeMap R g).hom.hom)
      (charPowHom_pow_self.{u} p n)
    rw [diagonalizable_groupSchemeMap_powHom_hom, diagonalizable_groupSchemeMap_powHom_hom,
      Nat.cast_zero, zpow_zero] at hm
    have hp_z : (p : ℤ) ^ n = ((p ^ n : ℕ) : ℤ) := by norm_cast
    rw [hp_z, ← (grpOver_zpow_id_of_iso e.symm ((p ^ n : ℕ) : ℤ)), hm, MonObj.one_comp,
      MonObj.comp_one]
  incl_comp_proj n :=
    flfDiagonalizableHom_comp_eq_zpow R (charProj.{u} p n) (charIncl.{u} p n) p
      (charIncl_comp_charProj.{u} p n)
  proj_comp_incl n :=
    flfDiagonalizableHom_comp_eq_zpow R (charIncl.{u} p n) (charProj.{u} p n) p
      (charProj_comp_charIncl.{u} p n)

@[simp]
theorem muPInfinity_height (R : Type u) [CommRing R] (p : ℕ) [NeZero p] :
    (muPInfinity R p).height = 1 := by
  dsimp [muPInfinity]

@[simp]
theorem muPInfinity_level (R : Type u) [CommRing R] (p : ℕ) [NeZero p] (n : ℕ) :
    (muPInfinity R p).level n = (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
      (DiagonalizableGroup.finiteLocallyFreeGroupScheme R (zmodCharGroup.{u} p n)) := by
  dsimp [muPInfinity]

private lemma muPInfinity_incl (R : Type u) [CommRing R] (p : ℕ) [NeZero p] (n : ℕ) :
    (muPInfinity R p).incl n = eqToHom (muPInfinity_level R p n) ≫
      (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        (flfDiagonalizableHom R (charProj.{u} p n)) ≫
      eqToHom (muPInfinity_level R p (n + 1)).symm := by
  dsimp only [muPInfinity]
  change _ = eqToHom (rfl : (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj _ = _) ≫
    _ ≫ eqToHom (rfl : (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj _ = _)
  simp

private lemma muPInfinity_proj (R : Type u) [CommRing R] (p : ℕ) [NeZero p] (n : ℕ) :
    (muPInfinity R p).proj n = eqToHom (muPInfinity_level R p (n + 1)) ≫
      (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        (flfDiagonalizableHom R (charIncl.{u} p n)) ≫
      eqToHom (muPInfinity_level R p n).symm := by
  dsimp only [muPInfinity]
  change _ = eqToHom (rfl : (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj _ = _) ≫
    _ ≫ eqToHom (rfl : (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj _ = _)
  simp

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
private def flfDiagHopfSpecIso (R : Type u) [CommRing R] (G : FGCommGrpCat.{u}) [Finite G] :
    (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).functor.obj (op (FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R G))) ≅
      DiagonalizableGroup.finiteLocallyFreeGroupScheme R G :=
  functorObjIso R (op (FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R G))) ≪≫
    (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι.preimageIso
      ((affineGroupSchemeProperty (CommRingCat.of R)).ι.preimageIso
        (eqToIso ((DiagonalizableGroup.groupScheme_def R G).symm.trans
          (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R G).symm)))

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
private def flfConstHopfSpecIso (R : Type u) [CommRing R] (G : Type u) [CommGroup G] [Finite G] :
    (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
      R).functor.obj (op (FiniteLocallyFreeBicommutativeHopfAlgCat.of R
        (ConstantGroup.coordinateRing R G))) ≅
      ConstantGroup.finiteLocallyFreeGroupScheme R G :=
  functorObjIso R
      (op (FiniteLocallyFreeBicommutativeHopfAlgCat.of R (ConstantGroup.coordinateRing R G))) ≪≫
    (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι.preimageIso
      ((affineGroupSchemeProperty (CommRingCat.of R)).ι.preimageIso
        (eqToIso ((ConstantGroup.groupScheme_def R G).symm.trans
          (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R G).symm)))

private def flfDiagCartierDualIso (R : Type u) [CommRing R] (G : FGCommGrpCat.{u}) [Finite G] :
    FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R
        (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G) ≅
      ConstantGroup.finiteLocallyFreeGroupScheme R G :=
  (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R).mapIso
      (flfDiagHopfSpecIso R G).op ≪≫
    FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualHopfSpecIso R
      (FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R G)) ≪≫
    flfConstHopfSpecIso R G

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
private lemma diagonalizable_cartierDualIso_naturality (R : Type u) [CommRing R]
    {G H : FGCommGrpCat.{u}} [Finite G] [Finite H] (φ : G ⟶ H) :
    (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R).map
        (flfDiagonalizableHom R φ).op ≫
      (flfDiagCartierDualIso R H).hom =
      (flfDiagCartierDualIso R G).hom ≫ flfConstantHom R φ.hom.hom := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  let D := FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R
  let fAlg : FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R G) ⟶
      FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R H) :=
    FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R φ.hom.hom)
  let F := FiniteLocallyFreeCommAffineGroupSchemeCat.forgetToGrp R
  have hF : ∀ {A B : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (u : A ⟶ B),
      F.map u = u.hom.hom := fun _ ↦ rfl
  have h1 : (flfDiagHopfSpecIso R H).hom ≫ flfDiagonalizableHom R φ =
      E.functor.map fAlg.op ≫ (flfDiagHopfSpecIso R G).hom := by
    apply (Functor.FullyFaithful.ofFullyFaithful F).map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    have hdiag : ∀ K : FGCommGrpCat.{u}, [Finite K] →
        F.map (flfDiagHopfSpecIso R K).hom =
          (functorCompιIso R).hom.app
            (op (FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R K))) ≫ eqToHom
            ((DiagonalizableGroup.groupScheme_def R K).symm.trans
              (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R K).symm) := by
      intro K _
      dsimp only [flfDiagHopfSpecIso, Iso.trans_hom]
      rw [CategoryTheory.Functor.map_comp, hF, functorObjIso_hom_hom_hom]
      congr 1
      change ((affineGroupSchemeProperty (CommRingCat.of R)).ι).map
          ((finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι.map
            ((finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι.preimage
              ((affineGroupSchemeProperty (CommRingCat.of R)).ι.preimage _))) = _
      rw [CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_preimage]; rfl
    have hnat := (functorCompιIso R).hom.naturality fAlg.op
    have hmap : F.map (E.functor.map fAlg.op) =
        ((finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι ⋙
          (affineGroupSchemeProperty (CommRingCat.of R)).ι).map (E.functor.map fAlg.op) := rfl
    have hf : F.map (flfDiagonalizableHom R φ) =
        eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R H) ≫
          DiagonalizableGroup.groupSchemeMap R φ ≫
          eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R G).symm :=
      (Functor.FullyFaithful.ofFullyFaithful F).map_preimage _
    rw [hdiag G, hdiag H, hmap, ← CategoryTheory.Functor.comp_map, hf,
      DiagonalizableGroup.groupSchemeMap_def]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc _ ((functorCompιIso R).hom.app _), hnat, Category.assoc]; rfl
  have h1op : D.map (flfDiagonalizableHom R φ).op ≫ D.map (flfDiagHopfSpecIso R H).op.hom =
      D.map (flfDiagHopfSpecIso R G).op.hom ≫ D.map (E.functor.map fAlg.op).op := by
    rw [Iso.op_hom, Iso.op_hom, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, ← op_comp, ← op_comp, h1]
  have h2 : D.map (E.functor.map fAlg.op).op ≫
      (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualHopfSpecIso R
        (FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R H))).hom =
      (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualHopfSpecIso R
        (FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R G))).hom ≫
        E.functor.map (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap fAlg).op := by
    rw [FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualHopfSpecIso_hom,
      FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualHopfSpecIso_hom,
      ← FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor_map]
    have hd_nat := congrArg (fun k : _ ⟶ _ ↦ E.functor.map
      (FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor.map k).op)
      (E.unitIso.hom.naturality fAlg.op).symm
    simp only [op_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.comp_map,
      CategoryTheory.Functor.id_map] at hd_nat
    change E.functor.map (FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor.map
          (E.inverse.map (E.functor.map fAlg.op))).op ≫
        (eqToHom (rfl : _ = _) ≫
          E.functor.map (FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor.map
            (E.unitIso.hom.app _)).op) =
        (eqToHom (rfl : _ = _) ≫
          E.functor.map (FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor.map
            (E.unitIso.hom.app _)).op) ≫
          E.functor.map (FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor.map fAlg.op).op
    simp only [eqToHom_refl, Category.id_comp]
    exact hd_nat
  have h3 : E.functor.map (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap fAlg).op ≫
      (flfConstHopfSpecIso R H).hom =
      (flfConstHopfSpecIso R G).hom ≫ flfConstantHom R φ.hom.hom := by
    have hd_alg : FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap fAlg =
        FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
          (ConstantGroup.coordinateBialgHom R G H φ.hom.hom) := by
      apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
      rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_dualMap]
      apply BialgHom.coe_toAlgHom_injective; apply DFunLike.ext; intro α
      apply (ConstantGroup.functionAlgEquiv R G).injective; ext g
      change ConstantGroup.functionAlgEquiv R G
          (ConvolutionDual.map R (MonoidAlgebra.mapDomainBialgHom R φ.hom.hom) α) g =
        ConstantGroup.functionAlgEquiv R G
          ((ConstantGroup.coordinateBialgHom R G H φ.hom.hom).toAlgHom α) g
      rw [ConstantGroup.functionAlgEquiv_apply, ConvolutionDual.map_apply_apply,
        MonoidAlgebra.mapDomainBialgHom_single, ← ConstantGroup.functionAlgEquiv_apply,
        ConstantGroup.coordinateBialgHom_toAlgHom,
        ConstantGroup.functionAlgEquiv_coordinateMap_apply]
    rw [hd_alg]
    let cAlg : FiniteLocallyFreeBicommutativeHopfAlgCat.of R (ConstantGroup.coordinateRing R H) ⟶
        FiniteLocallyFreeBicommutativeHopfAlgCat.of R (ConstantGroup.coordinateRing R G) :=
      FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
        (ConstantGroup.coordinateBialgHom R G H φ.hom.hom)
    change E.functor.map cAlg.op ≫ (flfConstHopfSpecIso R H).hom =
      (flfConstHopfSpecIso R G).hom ≫ flfConstantHom R φ.hom.hom
    apply (Functor.FullyFaithful.ofFullyFaithful F).map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    have hconst : ∀ K : FGCommGrpCat.{u}, [Finite K] →
        F.map (flfConstHopfSpecIso R K).hom =
          (functorCompιIso R).hom.app
            (op (FiniteLocallyFreeBicommutativeHopfAlgCat.of R
              (ConstantGroup.coordinateRing R K))) ≫ eqToHom
            ((ConstantGroup.groupScheme_def R K).symm.trans
              (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R K).symm) := by
      intro K _
      dsimp only [flfConstHopfSpecIso, Iso.trans_hom]
      rw [CategoryTheory.Functor.map_comp, hF, functorObjIso_hom_hom_hom]
      congr 1
      change ((affineGroupSchemeProperty (CommRingCat.of R)).ι).map
          ((finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι.map
            ((finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι.preimage
              ((affineGroupSchemeProperty (CommRingCat.of R)).ι.preimage _))) = _
      rw [CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_preimage]; rfl
    have hnat := (functorCompιIso R).hom.naturality cAlg.op
    have hmap : F.map (E.functor.map cAlg.op) =
        ((finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι ⋙
          (affineGroupSchemeProperty (CommRingCat.of R)).ι).map (E.functor.map cAlg.op) := rfl
    have hf : F.map (flfConstantHom R φ.hom.hom) =
        eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R G) ≫
          ConstantGroup.groupSchemeMap R φ.hom.hom ≫
          eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R H).symm :=
      (Functor.FullyFaithful.ofFullyFaithful F).map_preimage _
    rw [hconst G, hconst H, hmap, ← CategoryTheory.Functor.comp_map, ← Category.assoc, hnat,
      Category.assoc, hf, ConstantGroup.groupSchemeMap_def]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rfl
  dsimp only [flfDiagCartierDualIso, Iso.trans_hom, Iso.op_hom, CategoryTheory.Functor.mapIso_hom]
  rw [← Category.assoc, ← Category.assoc, h1op, Category.assoc, Category.assoc,
    ← Category.assoc (D.map (E.functor.map fAlg.op).op), h2, Category.assoc, Category.assoc, h3]
  simp only [Category.assoc]; rfl

private lemma dual_muPInfinity_level (R : Type u) [CommRing R] (p : ℕ) [NeZero p] (n : ℕ) :
    ((muPInfinity R p).dual R).level n =
      (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
        (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R
          (DiagonalizableGroup.finiteLocallyFreeGroupScheme R (zmodCharGroup.{u} p n))) :=
  (BarsottiTateGroup.dual_level R (muPInfinity R p) n).trans <|
    congrArg (fun X ↦ (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
      (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R X))
      (FiniteFlatCommGroupScheme.toAffine_obj_fromAffine_obj (R := CommRingCat.of R)
        (DiagonalizableGroup.finiteLocallyFreeGroupScheme R (zmodCharGroup.{u} p n)))

private lemma dual_muPInfinity_fromAffine_map {R : Type u} [CommRing R] {p : ℕ} [NeZero p]
    {m n : ℕ} (k : (muPInfinity R p).level m ⟶ (muPInfinity R p).level n)
    (k' : DiagonalizableGroup.finiteLocallyFreeGroupScheme R (zmodCharGroup.{u} p m) ⟶
      DiagonalizableGroup.finiteLocallyFreeGroupScheme R (zmodCharGroup.{u} p n))
    (hk : k = eqToHom (muPInfinity_level R p m) ≫
      (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map k' ≫
      eqToHom (muPInfinity_level R p n).symm) :
    eqToHom (BarsottiTateGroup.dual_level R (muPInfinity R p) n) ≫
      (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R).map
          ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map k).op) ≫
      eqToHom (BarsottiTateGroup.dual_level R (muPInfinity R p) m).symm =
      eqToHom (dual_muPInfinity_level R p n) ≫
        (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R).map k'.op) ≫
        eqToHom (dual_muPInfinity_level R p m).symm := by
  have h0 : ∀ {X₀ X₁ Y₀ Y₁ : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)}
      (e₀ : X₀ = Y₀) (e₁ : X₁ = Y₁) (u : X₀ ⟶ X₁) (v : Y₀ ⟶ Y₁),
      u = eqToHom e₀ ≫ v ≫ eqToHom e₁.symm →
      (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
          ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R).map u.op) =
        eqToHom (congrArg (fun Z ↦ (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
            (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R Z)) e₁) ≫
          (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
            ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R).map v.op) ≫
          eqToHom (congrArg (fun Z ↦ (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).obj
            (FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual R Z)) e₀).symm := by
    intro X₀ X₁ Y₀ Y₁ e₀ e₁ u v hu; subst e₀ e₁
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hu ⊢; rw [hu]
  have hm : (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj
      ((muPInfinity R p).level m) = _ :=
    (congrArg (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj
      (muPInfinity_level R p m)).trans
      (FiniteFlatCommGroupScheme.toAffine_obj_fromAffine_obj (R := CommRingCat.of R) _)
  have hn : (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj
      ((muPInfinity R p).level n) = _ :=
    (congrArg (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj
      (muPInfinity_level R p n)).trans
      (FiniteFlatCommGroupScheme.toAffine_obj_fromAffine_obj (R := CommRingCat.of R) _)
  have conj : (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map k =
      eqToHom hm ≫ k' ≫ eqToHom hn.symm := by
    have hEq : ∀ {X Y} (e : X = Y),
        (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map (eqToHom e) =
          eqToHom (congrArg (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).obj e) :=
      fun e ↦ by subst e; simp
    refine (congrArg (FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map hk).trans ?_
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hEq, hEq,
      FiniteFlatCommGroupScheme.toAffine_map_fromAffine_map]
  rw [h0 hm hn _ k' conj]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private abbrev btDualLevel {R : Type u} [CommRing R] {p : ℕ}
    {G H : BarsottiTateGroup (Spec (CommRingCat.of R)) p} {m n : ℕ} (u : G.level m ⟶ H.level n) :
    (H.dual R).level n ⟶ (G.dual R).level m :=
  eqToHom (BarsottiTateGroup.dual_level R H n) ≫
    (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
      ((FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualFunctor R).map
        ((FiniteFlatCommGroupScheme.toAffine (CommRingCat.of R)).map u).op) ≫
    eqToHom (BarsottiTateGroup.dual_level R G m).symm

private def muDualLevelIso (R : Type u) [CommRing R] (p : ℕ) [NeZero p] (n : ℕ) :
    ((muPInfinity R p).dual R).level n ≅ (qpZp R p).level n :=
  eqToIso (dual_muPInfinity_level R p n) ≪≫
    (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).mapIso
      (flfDiagCartierDualIso R (zmodCharGroup.{u} p n)) ≪≫
    eqToIso (qpZp_level R p n).symm

private lemma muDual_level_sq {R : Type u} [CommRing R] {p : ℕ} [NeZero p] {m n : ℕ}
    (u : (muPInfinity R p).level n ⟶ (muPInfinity R p).level m)
    (v : (qpZp R p).level m ⟶ (qpZp R p).level n)
    (φ : zmodCharGroup.{u} p m ⟶ zmodCharGroup.{u} p n)
    (hu : u = eqToHom (muPInfinity_level R p n) ≫
      (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        (flfDiagonalizableHom R φ) ≫ eqToHom (muPInfinity_level R p m).symm)
    (hv : v = eqToHom (qpZp_level R p m) ≫
      (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        (flfConstantHom R φ.hom.hom) ≫ eqToHom (qpZp_level R p n).symm) :
    btDualLevel u ≫ (muDualLevelIso R p n).hom = (muDualLevelIso R p m).hom ≫ v := by
  dsimp only [btDualLevel, muDualLevelIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    eqToIso]
  rw [dual_muPInfinity_fromAffine_map u (flfDiagonalizableHom R φ) hu, hv]
  simp only [Category.assoc]
  rw [← Category.assoc (eqToHom (dual_muPInfinity_level R p n).symm), eqToHom_symm_comp,
    Category.id_comp, ← Category.assoc (eqToHom (qpZp_level R p m).symm), eqToHom_symm_comp,
    Category.id_comp]
  congr 1
  rw [← Category.assoc _ _ (eqToHom (qpZp_level R p n).symm),
    ← Category.assoc _ _ (eqToHom (qpZp_level R p n).symm)]
  congr 1; rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  exact congrArg (FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
    (diagonalizable_cartierDualIso_naturality R φ)

/-- Canonical Cartier duality isomorphism `(muPInfinity R p).dual R ≅ qpZp R p` over
`Spec (.of R)`. -/
def muPInfinityDualIso (R : Type u) [CommRing R] (p : ℕ) [NeZero p] :
    (muPInfinity R p).dual R ≅ qpZp R p where
  hom :=
    { levelMap n := (muDualLevelIso R p n).hom
      comm_incl n := by
        rw [BarsottiTateGroup.dual_incl]
        exact (muDual_level_sq ((muPInfinity R p).proj n) ((qpZp R p).incl n)
          (charIncl.{u} p n) (muPInfinity_proj R p n) (qpZp_incl R p n)).symm
      comm_proj n := by
        rw [BarsottiTateGroup.dual_proj]
        exact (muDual_level_sq ((muPInfinity R p).incl n) ((qpZp R p).proj n)
          (charProj.{u} p n) (muPInfinity_incl R p n) (qpZp_proj R p n)).symm }
  inv :=
    { levelMap n := (muDualLevelIso R p n).inv
      comm_incl n := by
        rw [BarsottiTateGroup.dual_incl, Iso.inv_comp_eq,
          ← Category.assoc (muDualLevelIso R p n).hom, Iso.eq_comp_inv]
        exact muDual_level_sq ((muPInfinity R p).proj n) ((qpZp R p).incl n)
          (charIncl.{u} p n) (muPInfinity_proj R p n) (qpZp_incl R p n)
      comm_proj n := by
        rw [BarsottiTateGroup.dual_proj, Iso.inv_comp_eq,
          ← Category.assoc (muDualLevelIso R p (n + 1)).hom, Iso.eq_comp_inv]
        exact muDual_level_sq ((muPInfinity R p).incl n) ((qpZp R p).proj n)
          (charProj.{u} p n) (muPInfinity_incl R p n) (qpZp_proj R p n) }
  hom_inv_id := by apply BTHom.ext; funext n; exact (muDualLevelIso R p n).hom_inv_id
  inv_hom_id := by apply BTHom.ext; funext n; exact (muDualLevelIso R p n).inv_hom_id

private lemma btDualMap_comm {R : Type u} [CommRing R] {p : ℕ}
    {G H : BarsottiTateGroup (Spec (CommRingCat.of R)) p} {m n : ℕ}
    (u₁ : G.level m ⟶ H.level m) (u₂ : G.level n ⟶ H.level n)
    (v₁ : G.level n ⟶ G.level m) (v₂ : H.level n ⟶ H.level m)
    (h : u₂ ≫ v₂ = v₁ ≫ u₁) :
    btDualLevel u₁ ≫ btDualLevel v₁ = btDualLevel v₂ ≫ btDualLevel u₂ := by
  dsimp only [btDualLevel]; simp only [Category.assoc]
  rw [← Category.assoc (eqToHom (BarsottiTateGroup.dual_level R G m).symm), eqToHom_symm_comp,
    Category.id_comp, ← Category.assoc (eqToHom (BarsottiTateGroup.dual_level R H n).symm),
    eqToHom_symm_comp, Category.id_comp]
  congr 1; simp only [← Category.assoc]; congr 1
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← op_comp, ← op_comp,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h]

private def btDualMap {R : Type u} [CommRing R] {p : ℕ}
    {G H : BarsottiTateGroup (Spec (CommRingCat.of R)) p} (f : G ⟶ H) :
    H.dual R ⟶ G.dual R where
  levelMap n := btDualLevel (f.levelMap n)
  comm_incl n := by
    rw [BarsottiTateGroup.dual_incl, BarsottiTateGroup.dual_incl]
    exact btDualMap_comm (f.levelMap n) (f.levelMap (n + 1)) (G.proj n) (H.proj n) (f.comm_proj n)
  comm_proj n := by
    rw [BarsottiTateGroup.dual_proj, BarsottiTateGroup.dual_proj]
    exact btDualMap_comm (f.levelMap (n + 1)) (f.levelMap n) (G.incl n) (H.incl n) (f.comm_incl n)

private lemma btDualMap_comp_eq_id {R : Type u} [CommRing R] {p : ℕ}
    {G H : BarsottiTateGroup (Spec (CommRingCat.of R)) p}
    (f : G ⟶ H) (g : H ⟶ G) (hfg : f ≫ g = 𝟙 G) :
    btDualMap g ≫ btDualMap f = 𝟙 (G.dual R) := by
  apply BTHom.ext; funext n
  change btDualLevel (g.levelMap n) ≫ btDualLevel (f.levelMap n) = 𝟙 _
  dsimp only [btDualLevel]; simp only [Category.assoc]
  have heq : f.levelMap n ≫ g.levelMap n = 𝟙 (G.level n) :=
    congrFun (congrArg BTHom.levelMap hfg) n
  rw [← Category.assoc (eqToHom (BarsottiTateGroup.dual_level R H n).symm), eqToHom_symm_comp,
    Category.id_comp, ← Category.assoc _ _ (eqToHom (BarsottiTateGroup.dual_level R G n).symm),
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← op_comp,
    ← CategoryTheory.Functor.map_comp, heq, CategoryTheory.Functor.map_id, op_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    eqToHom_comp_symm]

/-- Canonical Cartier duality isomorphism `(qpZp R p).dual R ≅ muPInfinity R p` over
`Spec (.of R)`. -/
def qpZpDualIso (R : Type u) [CommRing R] (p : ℕ) [NeZero p] :
    (qpZp R p).dual R ≅ muPInfinity R p where
  hom := btDualMap (muPInfinityDualIso R p).hom ≫
    (BarsottiTateGroup.dualDualIso R (muPInfinity R p)).inv
  inv := (BarsottiTateGroup.dualDualIso R (muPInfinity R p)).hom ≫
    btDualMap (muPInfinityDualIso R p).inv
  hom_inv_id := by
    have h1 := btDualMap_comp_eq_id (muPInfinityDualIso R p).inv (muPInfinityDualIso R p).hom
      (muPInfinityDualIso R p).inv_hom_id
    rw [Category.assoc, ← Category.assoc (BarsottiTateGroup.dualDualIso R _).inv, Iso.inv_hom_id,
      Category.id_comp, h1]
  inv_hom_id := by
    have h1 := btDualMap_comp_eq_id (muPInfinityDualIso R p).hom (muPInfinityDualIso R p).inv
      (muPInfinityDualIso R p).hom_inv_id
    rw [Category.assoc, ← Category.assoc (btDualMap _), h1, Category.id_comp, Iso.hom_inv_id]

end CanonicalBTGroups

/-! ### 3. Scheme-Theoretic Torsion Exactness -/

section TorsionExactness

private lemma mono_specMap_of_surjective {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hφ : Function.Surjective φ) : Mono (Spec.map φ) := by
  refine ⟨fun {Z} u v huv ↦ AlgebraicGeometry.ext_of_isAffine ?_⟩
  have happ := congrArg Scheme.Hom.appTop huv
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at happ
  have h2 := congrArg ((Scheme.ΓSpecIso A).inv ≫ ·) happ
  rw [← Category.assoc, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, Category.assoc] at h2
  refine (cancel_epi (Scheme.ΓSpecIso B).inv).mp (CommRingCat.hom_ext <| RingHom.ext fun y ↦ ?_)
  obtain ⟨x, rfl⟩ := hφ y
  exact congrArg (fun k : A ⟶ _ ↦ k x) h2

private lemma isPushout_of_ker_map {A B C P : Type u} [CommRing A] [CommRing B] [CommRing C]
    [CommRing P] (f : A →+* B) (g : A →+* C) (inl : B →+* P) (inr : C →+* P)
    (hw : inl.comp f = inr.comp g) (hgs : Function.Surjective g) (hinls : Function.Surjective inl)
    (hker : Ideal.map f (RingHom.ker g) = RingHom.ker inl) :
    IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g)
      (CommRingCat.ofHom inl) (CommRingCat.ofHom inr) := by
  algebraize [f, g]
  let eC0 := RingHom.quotientKerEquivOfSurjective hgs
  let eC : (A ⧸ RingHom.ker g) ≃ₐ[A] C :=
    { eC0 with commutes' := fun a ↦ RingHom.quotientKerEquivOfSurjective_apply_mk hgs a }
  let e1 : B ⊗[A] C ≃ₐ[A] B ⊗[A] (A ⧸ RingHom.ker g) :=
    Algebra.TensorProduct.congr AlgEquiv.refl eC.symm
  let e2 : B ⊗[A] (A ⧸ RingHom.ker g) ≃ₐ[B] (B ⧸ Ideal.map f (RingHom.ker g)) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (RingHom.ker g)).symm
  let e3 : (B ⧸ Ideal.map f (RingHom.ker g)) ≃+* P :=
    (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hinls)
  let e : B ⊗[A] C ≃+* P := e1.toRingEquiv.trans (e2.toRingEquiv.trans e3)
  have he_left : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (A := B)) ≫
      e.toCommRingCatIso.hom = CommRingCat.ofHom inl := by
    apply CommRingCat.hom_ext; ext b
    change e3 (e2 (e1 (b ⊗ₜ[A] 1))) = inl b
    have he1 : e1 (b ⊗ₜ[A] (1 : C)) = b ⊗ₜ[A] Ideal.Quotient.mk (RingHom.ker g) 1 := by simp [e1]
    have he2 : e2 (b ⊗ₜ[A] Ideal.Quotient.mk (RingHom.ker g) 1) =
        Ideal.Quotient.mk (Ideal.map f (RingHom.ker g)) b := by
      erw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul, one_smul]; rfl
    rw [he1, he2]; simp [e3]
  have he_right : CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom (A := C)) ≫
      e.toCommRingCatIso.hom = CommRingCat.ofHom inr := by
    apply CommRingCat.hom_ext; ext c
    obtain ⟨a, rfl⟩ := hgs c
    change e3 (e2 (e1 (1 ⊗ₜ[A] g a))) = inr (g a)
    have hca : eC.symm (g a) = Ideal.Quotient.mk (RingHom.ker g) a := eC.injective <| by
      rw [eC.apply_symm_apply]
      exact (RingHom.quotientKerEquivOfSurjective_apply_mk hgs a).symm
    have he1 : e1 ((1 : B) ⊗ₜ[A] g a) = (1 : B) ⊗ₜ[A] Ideal.Quotient.mk (RingHom.ker g) a := by
      change (1 : B) ⊗ₜ[A] eC.symm (g a) = _; rw [hca]
    have he2 : e2 ((1 : B) ⊗ₜ[A] Ideal.Quotient.mk (RingHom.ker g) a) =
        Ideal.Quotient.mk (Ideal.map f (RingHom.ker g)) (f a) := by
      erw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul, Algebra.smul_def, mul_one]
      rfl
    rw [he1, he2]
    simp only [e3, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      RingHom.quotientKerEquivOfSurjective_apply_mk]
    exact RingHom.congr_fun hw a
  exact (CommRingCat.isPushout_tensorProduct A B C).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    e.toCommRingCatIso (by simp) (by simp) he_left he_right

private lemma isPullback_over_of_left {S : Scheme.{u}} {P X Y Z : Over S}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : fst ≫ f = snd ≫ g) (hl : IsPullback fst.left snd.left f.left g.left) :
    IsPullback fst snd f g :=
  ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s ↦ Over.homMk
      (hl.lift s.fst.left s.snd.left (congrArg Over.Hom.left s.condition))
      (by rw [← Over.w fst, ← Category.assoc, hl.lift_fst, Over.w s.fst]))
    (fun s ↦ by ext1; exact hl.lift_fst _ _ _)
    (fun s ↦ by ext1; exact hl.lift_snd _ _ _)
    (fun s m hm₁ hm₂ ↦ by
      ext1
      exact hl.hom_ext (by simpa using congrArg Over.Hom.left hm₁)
        (by simpa using congrArg Over.Hom.left hm₂))⟩⟩

private lemma torsionExactStep_of_hopfSpec
    {R : Type u} [CommRing R] {k : ℤ}
    {G₀ G₁ : FiniteFlatCommGroupScheme (Spec (CommRingCat.of R))}
    {H₀ H₁ : CommHopfAlgCat.{u} R}
    (e₀ : Grp.mk G₀.toOver ≅ (hopfSpec (CommRingCat.of R)).obj (op H₀))
    (e₁ : Grp.mk G₁.toOver ≅ (hopfSpec (CommRingCat.of R)).obj (op H₁))
    (bIncl : H₁ →ₐc[R] H₀) (hbIncl : Function.Surjective bIncl)
    (bPow : H₁ →ₐc[R] H₁)
    (hw : bIncl.toAlgHom.toRingHom.comp bPow.toAlgHom.toRingHom =
      (algebraMap R H₀).comp (Bialgebra.counitAlgHom R H₁).toRingHom)
    (hker : Ideal.map bPow.toAlgHom.toRingHom
      (RingHom.ker (Bialgebra.counitAlgHom R H₁).toRingHom) =
      RingHom.ker bIncl.toAlgHom.toRingHom)
    (inc : G₀ ⟶ G₁) (proj : G₁ ⟶ G₀)
    (hinc : inc.hom ≫ e₁.hom = e₀.hom ≫
      (hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom bIncl).op)
    (hpow : (𝟙 ((hopfSpec (CommRingCat.of R)).obj (op H₁)).X ^ k) =
      ((hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom bPow).op).hom.hom)
    (hflat : Flat proj.hom.hom.hom.left) :
    Mono inc.hom.hom.hom ∧
    IsPullback inc.hom.hom.hom (CartesianMonoidalCategory.toUnit _)
      (𝟙 G₁.toOver ^ k) η[G₁.toOver] ∧
    Flat proj.hom.hom.hom.left := by
  let S := Spec (CommRingCat.of R)
  let hS₀ := (hopfSpec (CommRingCat.of R)).obj (op H₀)
  let hS₁ := (hopfSpec (CommRingCat.of R)).obj (op H₁)
  let j₀ : G₀.toOver ≅ hS₀.X := (Grp.forget _).mapIso e₀
  let j₁ : G₁.toOver ≅ hS₁.X := (Grp.forget _).mapIso e₁
  have hincO : inc.hom.hom.hom = j₀.hom ≫
      ((hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom bIncl).op).hom.hom ≫ j₁.inv := by
    have h := grpOver_hom_eq hinc
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom] at h
    change inc.hom.hom.hom ≫ j₁.hom =
      j₀.hom ≫ ((hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom bIncl).op).hom.hom at h
    rw [← Category.comp_id inc.hom.hom.hom, ← j₁.hom_inv_id, ← Category.assoc, h, Category.assoc]
  have hmSpec : Mono ((hopfSpec (CommRingCat.of R)).map
      (CommHopfAlgCat.ofHom bIncl).op).hom.hom.left :=
    mono_specMap_of_surjective _ hbIncl
  have hmOver : Mono inc.hom.hom.hom :=
    (Over.forget S).mono_of_mono_map (by
      rw [hincO, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      have _ : IsIso ((Over.forget S).map j₀.hom) := ((Over.forget S).mapIso j₀).isIso_hom
      have _ : IsIso ((Over.forget S).map j₁.inv) := ((Over.forget S).mapIso j₁).isIso_inv
      have _ : Mono ((Over.forget S).map ((hopfSpec (CommRingCat.of R)).map
          (CommHopfAlgCat.ofHom bIncl).op).hom.hom) := hmSpec
      have _ : Mono ((Over.forget S).map ((hopfSpec (CommRingCat.of R)).map
          (CommHopfAlgCat.ofHom bIncl).op).hom.hom ≫ (Over.forget S).map j₁.inv) :=
        mono_comp _ _
      exact mono_comp _ _)
  have hgs : Function.Surjective (Bialgebra.counitAlgHom R H₁).toRingHom := fun r ↦
    ⟨algebraMap R H₁ r, by change Bialgebra.counitAlgHom R H₁ (algebraMap R H₁ r) = r; simp⟩
  have hpbSpec : IsPullback
      (Spec.map (CommRingCat.ofHom bIncl.toAlgHom.toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap R H₀)))
      (Spec.map (CommRingCat.ofHom bPow.toAlgHom.toRingHom))
      (Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom R H₁).toRingHom)) :=
    AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _
      (isPushout_of_ker_map _ _ _ _ hw hgs hbIncl hker)
  have htoUnit : (CartesianMonoidalCategory.toUnit hS₀.X).left =
      eqToHom (TauCeti.hopfSpec_obj_X_left R H₀) ≫ Spec.map (CommRingCat.ofHom (algebraMap R H₀))
        := by
    rw [show (CartesianMonoidalCategory.toUnit hS₀.X).left = hS₀.X.hom by simp]
    exact TauCeti.hopfSpec_obj_X_hom R H₀
  have hpowL : (𝟙 hS₁.X ^ k).left =
      eqToHom (TauCeti.hopfSpec_obj_X_left R H₁) ≫
        Spec.map (CommRingCat.ofHom bPow.toAlgHom.toRingHom) ≫
        eqToHom (TauCeti.hopfSpec_obj_X_left R H₁).symm := by rw [hpow]; rfl
  have hpbHopfLeft : IsPullback
      ((hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom bIncl).op).hom.hom.left
      (CartesianMonoidalCategory.toUnit hS₀.X).left
      (𝟙 hS₁.X ^ k).left η[hS₁.X].left := by
    have hinclL : ((hopfSpec (CommRingCat.of R)).map
        (CommHopfAlgCat.ofHom bIncl).op).hom.hom.left =
        eqToHom (TauCeti.hopfSpec_obj_X_left R H₀) ≫
          Spec.map (CommRingCat.ofHom bIncl.toAlgHom.toRingHom) ≫
          eqToHom (TauCeti.hopfSpec_obj_X_left R H₁).symm := rfl
    rw [hinclL, htoUnit, hpowL, TauCeti.hopfSpec_obj_one_left R H₁]
    refine hpbSpec.of_iso (eqToIso (TauCeti.hopfSpec_obj_X_left R H₀)).symm
      (eqToIso (TauCeti.hopfSpec_obj_X_left R H₁)).symm (Iso.refl _)
      (eqToIso (TauCeti.hopfSpec_obj_X_left R H₁)).symm ?_ ?_ ?_ ?_ <;>
    · simp only [Iso.symm_hom, Iso.refl_hom, eqToIso, eqToHom_trans_assoc, eqToHom_refl,
        Category.comp_id, Category.id_comp, AlgHom.toRingHom_eq_coe]
  have hpbOverLeft : IsPullback inc.hom.hom.hom.left
      (CartesianMonoidalCategory.toUnit G₀.toOver).left
      (𝟙 G₁.toOver ^ k).left η[G₁.toOver].left := by
    have hpowG : 𝟙 G₁.toOver ^ k = j₁.hom ≫ (𝟙 hS₁.X ^ k) ≫ j₁.inv :=
      (grpOver_zpow_id_of_iso e₁.symm k).symm
    have htoU : CartesianMonoidalCategory.toUnit G₀.toOver =
        j₀.hom ≫ CartesianMonoidalCategory.toUnit hS₀.X :=
      CartesianMonoidalCategory.toUnit_unique _ _
    have hηG : η[G₁.toOver] = η[hS₁.X] ≫ j₁.inv := by
      have _ : IsMonHom j₁.inv := e₁.inv.hom.isMonHom_hom; simp
    have hj₀ : j₀.inv.left ≫ j₀.hom.left = 𝟙 _ := by rw [← Over.comp_left, j₀.inv_hom_id]; rfl
    have hj₁ : j₁.inv.left ≫ j₁.hom.left = 𝟙 _ := by rw [← Over.comp_left, j₁.inv_hom_id]; rfl
    rw [hincO, htoU, hpowG, hηG, Over.comp_left, Over.comp_left, Over.comp_left,
      Over.comp_left, Over.comp_left, Over.comp_left]
    refine hpbHopfLeft.of_iso ((Over.forget S).mapIso j₀.symm) ((Over.forget S).mapIso j₁.symm)
      (Iso.refl _) ((Over.forget S).mapIso j₁.symm) ?_ ?_ ?_ ?_
    · change _ ≫ j₁.inv.left = j₀.inv.left ≫ _; rw [← Category.assoc, ← Category.assoc, hj₀,
        Category.id_comp]
    · change (CartesianMonoidalCategory.toUnit hS₀.X).left ≫ 𝟙 _ = j₀.inv.left ≫ _
      rw [Category.comp_id, ← Category.assoc, hj₀, Category.id_comp]
    · change _ ≫ j₁.inv.left = j₁.inv.left ≫ _; rw [← Category.assoc, ← Category.assoc, hj₁,
        Category.id_comp]
    · change η[hS₁.X].left ≫ j₁.inv.left = 𝟙 _ ≫ _; rw [Category.id_comp]
  exact ⟨hmOver, isPullback_over_of_left (by ext1; exact hpbOverLeft.w) hpbOverLeft, hflat⟩

private lemma constantGroup_coordinateMap_surjective (R : Type u) [CommRing R]
    {G H : Type u} [CommGroup G] [Finite G] [CommGroup H] [Finite H]
    (j : G →* H) (hj : Function.Injective j) :
    Function.Surjective (ConstantGroup.coordinateMap R G H j) := by
  classical
  intro a
  refine ⟨(ConstantGroup.functionAlgEquiv R H).symm
    (fun y ↦ if h : ∃ g : G, j g = y then ConstantGroup.functionAlgEquiv R G a h.choose else 0),
    ?_⟩
  apply (ConstantGroup.functionAlgEquiv R G).injective; ext g
  rw [ConstantGroup.functionAlgEquiv_coordinateMap_apply, AlgEquiv.apply_symm_apply]
  split_ifs with hg
  · exact congrArg (ConstantGroup.functionAlgEquiv R G a) (hj hg.choose_spec)
  · exfalso; exact hg ⟨g, rfl⟩

private lemma map_ker_counit_coordinateMap (R : Type u) [CommRing R]
    {G H : Type u} [CommGroup G] [Finite G] [CommGroup H] [Finite H]
    (j : G →* H) (φ : H →* H) (hexact : MonoidHom.mrange j = MonoidHom.mker φ) :
    Ideal.map (ConstantGroup.coordinateMap R H H φ).toRingHom
        (RingHom.ker (Bialgebra.counitAlgHom R (ConstantGroup.coordinateRing R H)).toRingHom) =
      RingHom.ker (ConstantGroup.coordinateMap R G H j).toRingHom := by
  classical
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]; intro a ha; rw [Ideal.mem_comap, RingHom.mem_ker]
    apply (ConstantGroup.functionAlgEquiv R G).injective; rw [map_zero]; ext g
    change ConstantGroup.functionAlgEquiv R G
      (ConstantGroup.coordinateMap R G H j (ConstantGroup.coordinateMap R H H φ a)) g = 0
    rw [ConstantGroup.functionAlgEquiv_coordinateMap_apply,
      ConstantGroup.functionAlgEquiv_coordinateMap_apply]
    have hφ : φ (j g) = 1 := MonoidHom.mem_mker.mp (hexact ▸ MonoidHom.mem_mrange.mpr ⟨g, rfl⟩)
    rw [hφ, ← ConstantGroup.eval_apply, ConstantGroup.eval_one_eq_counitAlgHom]
    exact RingHom.mem_ker.mp ha
  · intro x hx; rw [RingHom.mem_ker] at hx
    let a0 : ConstantGroup.coordinateRing R H :=
      (ConstantGroup.functionAlgEquiv R H).symm (fun y ↦ if y = 1 then 0 else 1)
    have ha0 : a0 ∈ RingHom.ker
        (Bialgebra.counitAlgHom R (ConstantGroup.coordinateRing R H)).toRingHom := by
      rw [RingHom.mem_ker]
      change (Bialgebra.counitAlgHom R (ConstantGroup.coordinateRing R H)) a0 = 0
      rw [← ConstantGroup.eval_one_eq_counitAlgHom, ConstantGroup.eval_apply,
        AlgEquiv.apply_symm_apply]; simp
    have hprod : x = x * ConstantGroup.coordinateMap R H H φ a0 := by
      apply (ConstantGroup.functionAlgEquiv R H).injective; ext y
      rw [map_mul, Pi.mul_apply, ConstantGroup.functionAlgEquiv_coordinateMap_apply,
        AlgEquiv.apply_symm_apply]
      by_cases hy : φ y = 1
      · obtain ⟨g, rfl⟩ := MonoidHom.mem_mrange.mp (hexact.symm ▸ MonoidHom.mem_mker.mpr hy)
        have hx0 := congrArg (fun k ↦ ConstantGroup.functionAlgEquiv R G k g) hx
        change ConstantGroup.functionAlgEquiv R G (ConstantGroup.coordinateMap R G H j x) g =
          ConstantGroup.functionAlgEquiv R G 0 g at hx0
        rw [ConstantGroup.functionAlgEquiv_coordinateMap_apply, map_zero, Pi.zero_apply] at hx0
        rw [hx0, zero_mul]
      · simp [hy]
    rw [hprod]; exact Ideal.mul_mem_left _ x (Ideal.mem_map_of_mem _ ha0)

/-- The canonical constant Barsotti–Tate group `ℚ_p/ℤ_p` is torsion-exact over every commutative
ring `R`. -/
theorem isTorsionExact_qpZp (R : Type u) [CommRing R] (p : ℕ) [NeZero p] :
    (qpZp R p).IsTorsionExact := by
  intro n
  let M₀ := zmodCharGroup.{u} p n
  let M₁ := zmodCharGroup.{u} p (n + 1)
  let e₀ := flfConstantHopfIso R M₀
  let e₁ := flfConstantHopfIso R M₁
  let φ : M₁ →* M₁ := powMonoidHom (p ^ n)
  let bIncl := ConstantGroup.coordinateBialgHom R M₀ M₁ (charIncl.{u} p n).hom.hom
  let bPow := ConstantGroup.coordinateBialgHom R M₁ M₁ φ
  have hw : bIncl.toAlgHom.toRingHom.comp bPow.toAlgHom.toRingHom =
      (algebraMap R (ConstantGroup.coordinateRing R M₀)).comp
        (Bialgebra.counitAlgHom R (ConstantGroup.coordinateRing R M₁)).toRingHom := by
    apply RingHom.ext; intro a; apply (ConstantGroup.functionAlgEquiv R M₀).injective; ext x
    simp only [bIncl, bPow, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ConstantGroup.coordinateBialgHom_toAlgHom,
      ConstantGroup.functionAlgEquiv_coordinateMap_apply]
    have hx_ker : φ ((charIncl.{u} p n).hom.hom x) = 1 := by
      have hker_eq := mrange_charIncl_eq_mker_charPowHom.{u} p n
      change (charIncl.{u} p n).hom.hom x ∈
        MonoidHom.mker (charPowHom (zmodCharGroup.{u} p (n + 1)) (p ^ n)).hom.hom
      rw [← hker_eq]; exact MonoidHom.mem_mrange.mpr ⟨x, rfl⟩
    rw [hx_ker, ← ConstantGroup.counit_apply, Algebra.algebraMap_eq_smul_one, map_smul]; simp
  have hinc : ((qpZp R p).incl n).hom ≫ e₁.hom = e₀.hom ≫
      (hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom bIncl).op := by
    dsimp only [qpZp, e₀, e₁, M₀, M₁, bIncl]
    exact flfConstantHom_hopfSpec_comm R (G := zmodCharGroup.{u} p n)
      (H := zmodCharGroup.{u} p (n + 1)) (charIncl.{u} p n).hom.hom
  have hpow : (𝟙 ((hopfSpec (CommRingCat.of R)).obj
      (op (CommHopfAlgCat.of R (ConstantGroup.coordinateRing R M₁)))).X ^ ((p : ℤ) ^ n)) =
      ((hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom bPow).op).hom.hom := by
    have hp_z : (p : ℤ) ^ n = ((p ^ n : ℕ) : ℤ) := by norm_cast
    rw [hp_z, show bPow = (WithConv.toConv
        (BialgHom.id R (ConstantGroup.coordinateRing R M₁)) ^ (p ^ n)).ofConv from
      constantGroup_coordinateBialgHom_powHom R M₁ (p ^ n)]
    exact (hopfSpec_map_convPow_id R (CommHopfAlgCat.of R (ConstantGroup.coordinateRing R M₁))
      (p ^ n)).symm
  have hflat : Flat ((qpZp R p).proj n).hom.hom.hom.left := by
    dsimp only [qpZp]
    rw [show ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        (flfConstantHom R (charProj.{u} p n).hom.hom)).hom = _ from
      fromAffine_flfConstantHom_hom R (charProj.{u} p n).hom.hom]
    simp only [Grp.comp', Mon.comp_hom', Over.comp_left,
      MorphismProperty.cancel_left_of_respectsIso (P := @Flat),
      MorphismProperty.cancel_right_of_respectsIso (P := @Flat)]
    let q := (ConstantGroup.groupSchemeMap R (charProj.{u} p n).hom.hom).hom.hom
    have het_comp : Etale (q.left ≫ (ConstantGroup.groupScheme R M₀).X.hom) := by
      rw [Over.w q]; infer_instance
    have _ : Etale q.left := Etale.of_comp q.left (ConstantGroup.groupScheme R M₀).X.hom
    infer_instance
  have hbIncl_surj : Function.Surjective bIncl := by
    simpa [bIncl, ← ConstantGroup.coordinateBialgHom_toAlgHom] using
      constantGroup_coordinateMap_surjective R (charIncl.{u} p n).hom.hom (charIncl_injective p n)
  have hker : Ideal.map bPow.toAlgHom.toRingHom
      (RingHom.ker (Bialgebra.counitAlgHom R (ConstantGroup.coordinateRing R M₁)).toRingHom) =
      RingHom.ker bIncl.toAlgHom.toRingHom := by
    simpa only [bIncl, bPow, ConstantGroup.coordinateBialgHom_toAlgHom] using
      map_ker_counit_coordinateMap R (charIncl.{u} p n).hom.hom φ
        (by simpa [φ, charPowHom] using mrange_charIncl_eq_mker_charPowHom.{u} p n)
  exact torsionExactStep_of_hopfSpec e₀ e₁ bIncl hbIncl_surj bPow hw hker
    ((qpZp R p).incl n) ((qpZp R p).proj n) hinc hpow hflat

/-- The canonical multiplicative Barsotti–Tate group `μ_{p^∞}` is torsion-exact over every
commutative ring `R`. -/
theorem isTorsionExact_muPInfinity (R : Type u) [CommRing R] (p : ℕ) [NeZero p] :
    (muPInfinity R p).IsTorsionExact := by
  intro n
  let M₀ := zmodCharGroup.{u} p n
  let M₁ := zmodCharGroup.{u} p (n + 1)
  let e₀ := flfDiagonalizableHopfIso R M₀
  let e₁ := flfDiagonalizableHopfIso R M₁
  let φ : M₁.obj →* M₁.obj := powMonoidHom (p ^ n)
  let bIncl : (DiagonalizableGroup.coordinateRing R M₁).obj →ₐc[R]
      (DiagonalizableGroup.coordinateRing R M₀).obj :=
    MonoidAlgebra.mapDomainBialgHom R (charProj.{u} p n).hom.hom
  let bPow : (DiagonalizableGroup.coordinateRing R M₁).obj →ₐc[R]
      (DiagonalizableGroup.coordinateRing R M₁).obj :=
    MonoidAlgebra.mapDomainBialgHom R φ
  have hw : bIncl.toAlgHom.toRingHom.comp bPow.toAlgHom.toRingHom =
      (algebraMap R (MonoidAlgebra R M₀)).comp
        (Bialgebra.counitAlgHom R (MonoidAlgebra R M₁)).toRingHom := by
    apply MonoidAlgebra.ringHom_ext
    · intro r
      change bIncl (bPow (algebraMap R (MonoidAlgebra R M₁) r)) =
        algebraMap R (MonoidAlgebra R M₀)
          (Bialgebra.counitAlgHom R (MonoidAlgebra R M₁) (algebraMap R (MonoidAlgebra R M₁) r))
      have hr1 : bPow (algebraMap R (MonoidAlgebra R M₁) r) =
          algebraMap R (MonoidAlgebra R M₁) r := by simp [bPow]
      have hr2 : bIncl (algebraMap R (MonoidAlgebra R M₁) r) =
          algebraMap R (MonoidAlgebra R M₀) r := by simp [bIncl]
      rw [hr1, hr2, AlgHom.commutes (Bialgebra.counitAlgHom R (MonoidAlgebra R M₁))]; simp
    · intro m
      change bIncl (bPow (MonoidAlgebra.single m 1)) =
        algebraMap R (MonoidAlgebra R M₀)
          (Bialgebra.counitAlgHom R (MonoidAlgebra R M₁) (MonoidAlgebra.single m 1))
      simp only [bIncl, bPow, MonoidAlgebra.mapDomainBialgHom_single, Bialgebra.counitAlgHom_apply,
        Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
        smul_eq_mul, mul_one]
      have hcou : Coalgebra.counit (R := R) (MonoidAlgebra.single m (1 : R)) = 1 := by
        change (Bialgebra.counitAlgHom R (MonoidAlgebra R M₁) :
          MonoidAlgebra R M₁ →+* R) (MonoidAlgebra.single m 1) = 1
        rw [TauCeti.MonoidAlgebra.counitAlgHom_toRingHom]; simp
      have hmem : φ m ∈ MonoidHom.mker (charProj.{u} p n).hom.hom := by
        rw [← mrange_charPowHom_eq_mker_charProj p n]; exact MonoidHom.mem_mrange.mpr ⟨m, rfl⟩
      rw [MonoidHom.mem_mker.mp hmem, hcou]
  have hinc : ((muPInfinity R p).incl n).hom ≫ e₁.hom = e₀.hom ≫
      (hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom bIncl).op := by
    have hcoord : (DiagonalizableGroup.coordinateMap R (charProj.{u} p n)).hom =
        CommHopfAlgCat.ofHom bIncl := by
      apply CommHopfAlgCat.hom_ext
      change FiniteTypeCommHopfAlgCat.toBialgHom (DiagonalizableGroup.coordinateMap R _) = _
      rw [DiagonalizableGroup.toBialgHom_coordinateMap]; rfl
    dsimp only [muPInfinity, e₀, e₁, M₀, M₁]
    rw [← hcoord]
    exact flfDiagonalizableHom_hopfSpec_comm R (charProj.{u} p n)
  have hpow : (𝟙 ((hopfSpec (CommRingCat.of R)).obj
      (op (DiagonalizableGroup.coordinateRing R M₁).obj)).X ^ ((p : ℤ) ^ n)) =
      ((hopfSpec (CommRingCat.of R)).map (CommHopfAlgCat.ofHom bPow).op).hom.hom := by
    have hp_z : (p : ℤ) ^ n = ((p ^ n : ℕ) : ℤ) := by norm_cast
    have hb : bPow = (WithConv.toConv (BialgHom.id R (MonoidAlgebra R M₁)) ^ (p ^ n)).ofConv := by
      simpa [bPow, φ, charPowHom] using monoidAlgebra_mapDomain_powHom R M₁ (p ^ n)
    rw [hp_z, hb]
    exact (hopfSpec_map_convPow_id R (DiagonalizableGroup.coordinateRing R M₁).obj (p ^ n)).symm
  have hker : Ideal.map bPow.toAlgHom.toRingHom
      (RingHom.ker (Bialgebra.counitAlgHom R (MonoidAlgebra R M₁)).toRingHom) =
      RingHom.ker bIncl.toAlgHom.toRingHom := by
    change Ideal.map (MonoidAlgebra.mapDomainRingHom R φ)
        (RingHom.ker (Bialgebra.counitAlgHom R (MonoidAlgebra R M₁) : MonoidAlgebra R M₁ →+* R)) =
      RingHom.ker (MonoidAlgebra.mapDomainRingHom R (charProj.{u} p n).hom.hom)
    rw [TauCeti.MonoidAlgebra.counitAlgHom_toRingHom]
    exact TauCeti.MonoidAlgebra.map_ker_augmentation_eq_ker_mapDomainRingHom R φ
      (charProj.{u} p n).hom.hom (mrange_charPowHom_eq_mker_charProj p n)
  have hflat : Flat ((muPInfinity R p).proj n).hom.hom.hom.left := by
    dsimp only [muPInfinity]
    rw [show ((FiniteFlatCommGroupScheme.fromAffine (CommRingCat.of R)).map
        (flfDiagonalizableHom R (charIncl.{u} p n))).hom = _ from
      fromAffine_flfDiagonalizableHom_hom R (charIncl.{u} p n)]
    simp only [Grp.comp', Mon.comp_hom', Over.comp_left,
      MorphismProperty.cancel_left_of_respectsIso (P := @Flat),
      MorphismProperty.cancel_right_of_respectsIso (P := @Flat)]
    have hc := DiagonalizableGroup.isCentralIsogeny_groupSchemeMap_of_injective_of_finite_quotient
      R (charIncl.{u} p n) (charIncl_injective p n)
    exact ((TauCeti.GroupScheme.isCentralIsogeny_iff _).mp hc).2.1
  exact torsionExactStep_of_hopfSpec e₀ e₁ bIncl
    (MonoidAlgebra.mapDomain_surjective (charProj_surjective p n))
    bPow hw hker ((muPInfinity R p).incl n) ((muPInfinity R p).proj n) hinc hpow hflat

end TorsionExactness

end MessingCrystal
