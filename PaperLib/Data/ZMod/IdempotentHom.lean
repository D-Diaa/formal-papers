module

public import PaperLib.GroupTheory.FiniteAbelian.CyclicCochainCard
public import Mathlib.RingTheory.LocalRing.Defs

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Idempotents, Surjective Cyclic Homomorphisms, and Non-Unital Homomorphisms of Residue Rings

Multiplicative and dependent-product equivalences for idempotent elements, idempotent cardinalities
in local rings, domains, `ZMod n`, and finite products of residue rings, totient enumeration of
surjective homomorphisms between finite cyclic groups and between residue rings, the Gallian–Van
Buskirk classification and exact cardinality formulas for non-unital ring homomorphisms
`ZMod m →ₙ+* ZMod n`, and the sharp `2`-adic criterion for `2 ^ n.primeFactors.card ∣ n.totient`.

## Main declarations

* `IsIdempotentElem.pi_iff`, `MulEquiv.idempotentEquiv`, `Pi.idempotentEquiv`,
  `IsLocalRing.natCard_isIdempotentElem`, `IsDomain.natCard_isIdempotentElem`,
  `ZMod.natCard_isIdempotentElem`, `ZMod.natCard_isIdempotentElem_pi`: idempotent equivalences and
  cardinalities across local rings, domains, `ZMod n`, and finite products of residue rings.
* `MonoidHom.dvd_natCard_of_surjective`, `AddMonoidHom.dvd_natCard_of_surjective`,
  `IsCyclic.natCard_surjective_monoidHom_of_dvd`,
  `IsAddCyclic.natCard_surjective_addMonoidHom_of_dvd`,
  `IsCyclic.natCard_surjective_monoidHom`, `IsAddCyclic.natCard_surjective_addMonoidHom`,
  `ZMod.natCard_surjective_addMonoidHom_of_dvd`, `ZMod.natCard_surjective_addMonoidHom`:
  divisibility and Euler-totient cardinality formulas for surjective cyclic homomorphisms.
* `NonUnitalRingHom.mkOfAddMul`, `ZMod.nonUnitalRingHomEquiv`,
  `ZMod.nonUnitalRingHomEquivIdempotent`, `ZMod.natCard_nonUnitalRingHom_of_dvd`,
  `ZMod.natCard_nonUnitalRingHom_prime_pow`, `ZMod.natCard_nonUnitalRingHom`,
  `ZMod.natCard_nonUnitalRingHom_eq_sub`: Gallian–Van Buskirk classification and exact cardinality
  formulas for non-unital ring homomorphisms out of `ZMod m`.
* `Nat.two_pow_card_primeFactors_dvd_totient_iff`, `ZMod.natCard_nonUnitalRingHom_twelve_six`,
  `ZMod.natCard_nonUnitalRingHom_six_twelve`, `ZMod.not_dvd_totient_six_witness`,
  `ZMod.dvd_totient_ten_witness`: sharp characterization of `2 ^ ω(n) ∣ φ(n)` and concrete
  benchmark witnesses.
-/

@[expose] public section

/-! ### 1. Idempotent equivalences and cardinalities -/

section IdempotentCard

/-- An element of a dependent product is idempotent if and only if every coordinate is
idempotent. -/
@[simp, grind =]
theorem IsIdempotentElem.pi_iff {ι : Type*} {M : ι → Type*} [∀ i, Mul (M i)] {x : Π i, M i} :
    IsIdempotentElem x ↔ ∀ i, IsIdempotentElem (x i) := by
  simp [IsIdempotentElem, funext_iff]

/-- A multiplicative equivalence restricts to an equivalence between subtypes of idempotent
elements. -/
def MulEquiv.idempotentEquiv {M N : Type*} [Mul M] [Mul N] (e : M ≃* N) :
    {a : M // IsIdempotentElem a} ≃ {b : N // IsIdempotentElem b} where
  toFun a := ⟨e a.1, a.2.map e⟩
  invFun b := ⟨e.symm b.1, b.2.map e.symm⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)

/-- Definitional formula for `MulEquiv.idempotentEquiv`. -/
theorem MulEquiv.idempotentEquiv_def {M N : Type*} [Mul M] [Mul N] (e : M ≃* N)
    (a : {a : M // IsIdempotentElem a}) :
    e.idempotentEquiv a = ⟨e a.1, a.2.map e⟩ := rfl

/-- Evaluating `MulEquiv.idempotentEquiv e` on `a` applies `e` to the underlying element. -/
@[simp, grind =]
theorem MulEquiv.coe_idempotentEquiv_apply {M N : Type*} [Mul M] [Mul N] (e : M ≃* N)
    (a : {a : M // IsIdempotentElem a}) :
    (e.idempotentEquiv a : N) = e (a : M) := rfl

/-- Evaluating `(MulEquiv.idempotentEquiv e).symm` on `b` applies `e.symm` to the underlying
element. -/
@[simp, grind =]
theorem MulEquiv.coe_idempotentEquiv_symm_apply {M N : Type*} [Mul M] [Mul N] (e : M ≃* N)
    (b : {b : N // IsIdempotentElem b}) :
    (e.idempotentEquiv.symm b : M) = e.symm (b : N) := rfl

/-- Coordinatewise projection identifies idempotent elements of a dependent product with dependent
families of idempotent elements. -/
def Pi.idempotentEquiv {ι : Type*} (M : ι → Type*) [∀ i, Mul (M i)] :
    {x : Π i, M i // IsIdempotentElem x} ≃ Π i, {a : M i // IsIdempotentElem a} where
  toFun x i := ⟨x.1 i, IsIdempotentElem.pi_iff.mp x.2 i⟩
  invFun f := ⟨fun i ↦ (f i).1, IsIdempotentElem.pi_iff.mpr fun i ↦ (f i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `Pi.idempotentEquiv`. -/
theorem Pi.idempotentEquiv_def {ι : Type*} {M : ι → Type*} [∀ i, Mul (M i)]
    (x : {x : Π i, M i // IsIdempotentElem x}) (i : ι) :
    Pi.idempotentEquiv M x i = ⟨x.1 i, IsIdempotentElem.pi_iff.mp x.2 i⟩ := rfl

/-- The `i`-th coordinate of `Pi.idempotentEquiv M x` equals `x i`. -/
@[simp, grind =]
theorem Pi.idempotentEquiv_apply {ι : Type*} {M : ι → Type*} [∀ i, Mul (M i)]
    (x : {x : Π i, M i // IsIdempotentElem x}) (i : ι) :
    (Pi.idempotentEquiv M x i : M i) = (x : Π i, M i) i := rfl

/-- The `i`-th coordinate of `(Pi.idempotentEquiv M).symm f` equals `f i`. -/
@[simp, grind =]
theorem Pi.idempotentEquiv_symm_apply {ι : Type*} {M : ι → Type*} [∀ i, Mul (M i)]
    (f : Π i, {a : M i // IsIdempotentElem a}) (i : ι) :
    ((Pi.idempotentEquiv M).symm f : Π i, M i) i = (f i : M i) := rfl

/-- Every (possibly noncommutative) local ring has exactly `2` idempotent elements (`0` and `1`). -/
theorem IsLocalRing.natCard_isIdempotentElem (R : Type*) [Ring R] [IsLocalRing R] :
    Nat.card {a : R // IsIdempotentElem a} = 2 := by
  rw [Nat.card_eq_two_iff' (0 : {a : R // IsIdempotentElem a})]
  refine ⟨1, ?_, fun a ha ↦ Subtype.ext ?_⟩
  · intro h
    exact one_ne_zero (α := R) (congrArg Subtype.val h)
  · exact a.2.eq_zero_or_eq_one_of_isLocalRing.resolve_left fun h0 ↦ ha (Subtype.ext h0)

/-- Every (possibly noncommutative) domain has exactly `2` idempotent elements (`0` and `1`). -/
theorem IsDomain.natCard_isIdempotentElem (R : Type*) [Ring R] [IsDomain R] :
    Nat.card {a : R // IsIdempotentElem a} = 2 := by
  rw [Nat.card_eq_two_iff' (0 : {a : R // IsIdempotentElem a})]
  refine ⟨1, ?_, fun a ha ↦ Subtype.ext ?_⟩
  · intro h
    exact one_ne_zero (α := R) (congrArg Subtype.val h)
  · exact (IsIdempotentElem.iff_eq_zero_or_one.mp a.2).resolve_left fun h0 ↦ ha (Subtype.ext h0)

/-- For every nonzero natural number `n`, the residue ring `ZMod n` has `2 ^ n.primeFactors.card`
idempotent elements. -/
theorem ZMod.natCard_isIdempotentElem (n : ℕ) [NeZero n] :
    Nat.card {a : ZMod n // IsIdempotentElem a} = 2 ^ n.primeFactors.card := by
  have heq := (ZMod.equivPi n (NeZero.ne n)).toMulEquiv.idempotentEquiv.trans
    (Pi.idempotentEquiv fun p : n.primeFactors ↦ ZMod ((p : ℕ) ^ n.factorization p))
  rw [Nat.card_congr heq, Nat.card_pi]
  have hfac : ∀ p : n.primeFactors,
      Nat.card {a : ZMod ((p : ℕ) ^ n.factorization p) // IsIdempotentElem a} = 2 := by
    intro p
    have hp : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    have hr : NeZero (n.factorization p) :=
      ⟨(hp.out.factorization_pos_of_dvd (NeZero.ne n) (Nat.dvd_of_mem_primeFactors p.2)).ne'⟩
    exact IsLocalRing.natCard_isIdempotentElem _
  simp [hfac]

/-- For a finite family of nonzero moduli `m : ι → ℕ`, the product ring `Π i, ZMod (m i)` has
`2 ^ ∑ i, (m i).primeFactors.card` idempotent elements. -/
theorem ZMod.natCard_isIdempotentElem_pi {ι : Type*} [Fintype ι] (m : ι → ℕ) [∀ i, NeZero (m i)] :
    Nat.card {a : Π i, ZMod (m i) // IsIdempotentElem a} = 2 ^ ∑ i, (m i).primeFactors.card := by
  rw [Nat.card_congr (Pi.idempotentEquiv fun i ↦ ZMod (m i)), Nat.card_pi]
  simp [ZMod.natCard_isIdempotentElem, Finset.prod_pow_eq_pow_sum]

end IdempotentCard

/-! ### 2. Surjective homomorphisms between finite cyclic groups and `ZMod` -/

section SurjectiveCyclicHom

/-- If `ψ : G →* H` is a surjective group homomorphism, then `Nat.card H` divides `Nat.card G`. -/
@[to_additive
/-- If `ψ : G →+ H` is a surjective additive group homomorphism, then `Nat.card H` divides
`Nat.card G`. -/]
theorem MonoidHom.dvd_natCard_of_surjective {G H : Type*} [Group G] [Group H]
    {ψ : G →* H} (hψ : Function.Surjective ψ) :
    Nat.card H ∣ Nat.card G := by
  have hcard : Nat.card (G ⧸ ψ.ker) = Nat.card H :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ).toEquiv
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker, hcard]
  exact dvd_mul_right (Nat.card H) (Nat.card ψ.ker)

/-- If `G` is a cyclic group and `H` is a finite cyclic group with `Nat.card H ∣ Nat.card G`, the
number of surjective group homomorphisms `G →* H` equals `(Nat.card H).totient`. -/
@[to_additive
/-- If `G` is an additive cyclic group and `H` is a finite additive cyclic group with
`Nat.card H ∣ Nat.card G`, the number of surjective additive group homomorphisms `G →+ H` equals
`(Nat.card H).totient`. -/]
theorem IsCyclic.natCard_surjective_monoidHom_of_dvd {G H : Type*} [Group G] [Group H]
    [Finite H] [IsCyclic G] [IsCyclic H] (hdvd : Nat.card H ∣ Nat.card G) :
    Nat.card {ψ : G →* H // Function.Surjective ψ} = (Nat.card H).totient := by
  classical
  cases nonempty_fintype H
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hordG : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  have heq : {ψ : G →* H // Function.Surjective ψ} ≃ {h : H // orderOf h = Nat.card H} :=
    { toFun := fun ψ ↦ ⟨ψ.1 g, orderOf_eq_card_of_forall_mem_zpowers fun y ↦ by
        obtain ⟨x, rfl⟩ := ψ.2 y
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, (map_zpow ψ.1 g k).symm⟩⟩
      invFun := fun h ↦
        have hdiv : orderOf h.1 ∣ orderOf g := by rw [h.2, hordG]; exact hdvd
        ⟨monoidHomOfForallMemZpowers hg hdiv, fun y ↦ by
          have hcard_zp : Nat.card (Subgroup.zpowers h.1) = Nat.card H := by
            rw [Nat.card_zpowers, h.2]
          have htop : Subgroup.zpowers h.1 = ⊤ := Subgroup.eq_top_of_card_eq _ hcard_zp
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top y)
          refine ⟨g ^ k, ?_⟩
          rw [map_zpow, monoidHomOfForallMemZpowers_apply_gen]⟩
      left_inv := fun ψ ↦ Subtype.ext <|
        (MonoidHom.eq_iff_eq_on_generator hg _ _).mpr (by simp)
      right_inv := fun h ↦ Subtype.ext (by simp) }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcard := IsCyclic.card_orderOf_eq_totient (α := H) (d := Fintype.card H) dvd_rfl
  simpa [Fintype.card_subtype] using hcard

/-- For a cyclic group `G` and a finite cyclic group `H`, the number of surjective group
homomorphisms `G →* H` is `(Nat.card H).totient` if `Nat.card H ∣ Nat.card G`, and `0`
otherwise. -/
@[to_additive
/-- For an additive cyclic group `G` and a finite additive cyclic group `H`, the number of
surjective additive group homomorphisms `G →+ H` is `(Nat.card H).totient` if
`Nat.card H ∣ Nat.card G`, and `0` otherwise. -/]
theorem IsCyclic.natCard_surjective_monoidHom (G H : Type*) [Group G] [Group H]
    [Finite H] [IsCyclic G] [IsCyclic H] :
    Nat.card {ψ : G →* H // Function.Surjective ψ} =
      if Nat.card H ∣ Nat.card G then (Nat.card H).totient else 0 := by
  classical
  split_ifs with hdvd
  · exact IsCyclic.natCard_surjective_monoidHom_of_dvd hdvd
  · have hemp : IsEmpty {ψ : G →* H // Function.Surjective ψ} :=
      ⟨fun ψ ↦ hdvd (MonoidHom.dvd_natCard_of_surjective ψ.2)⟩
    exact Nat.card_eq_zero.mpr (Or.inl hemp)

/-- Whenever `n ≠ 0` and `n ∣ m` (for any `m : ℕ`, including `m = 0`), the number of surjective
additive homomorphisms `ZMod m →+ ZMod n` equals `n.totient`. -/
theorem ZMod.natCard_surjective_addMonoidHom_of_dvd {m n : ℕ} [NeZero n] (hdvd : n ∣ m) :
    Nat.card {ψ : ZMod m →+ ZMod n // Function.Surjective ψ} = n.totient := by
  have hm0 : (m : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff m n).mpr hdvd
  have heq : {ψ : ZMod m →+ ZMod n // Function.Surjective ψ} ≃ IsUnit.submonoid (ZMod n) :=
    { toFun := fun ψ ↦ ⟨ψ.1 1, by
        obtain ⟨x, hx⟩ := ψ.2 1
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
        have hmul : ψ.1 1 * (k : ZMod n) = 1 := by
          rw [mul_comm, ← zsmul_eq_mul, ← map_zsmul, zsmul_eq_mul, mul_one]
          exact hx
        exact IsUnit.of_mul_eq_one (k : ZMod n) hmul⟩
      invFun := fun u ↦
        let a : AddSubgroup.torsionBy (ZMod n) (m : ℤ) :=
          ⟨u.1, AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [nsmul_eq_mul, hm0, zero_mul])⟩
        ⟨(ZMod.addMonoidHomEquivTorsionBy m (ZMod n)).symm a, fun y ↦ by
          obtain ⟨v, hv⟩ := u.2
          obtain ⟨k, hk⟩ := ZMod.intCast_surjective (y * ((v⁻¹ : (ZMod n)ˣ) : ZMod n))
          refine ⟨(k : ZMod m), ?_⟩
          rw [ZMod.addMonoidHomEquivTorsionBy_symm_apply_intCast, zsmul_eq_mul, hk]
          change y * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) * u.1 = y
          rw [← hv, mul_assoc, Units.inv_mul, mul_one]⟩
      left_inv := fun ψ ↦ Subtype.ext <|
        (ZMod.addMonoidHomEquivTorsionBy m (ZMod n)).injective <| Subtype.ext <| by simp
      right_inv := fun u ↦ Subtype.ext <| by simp }
  rw [Nat.card_congr heq, ← Nat.card_congr Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- For every `m n : ℕ` with `n ≠ 0`, the number of surjective additive homomorphisms
`ZMod m →+ ZMod n` equals `n.totient` if `n ∣ m`, and `0` otherwise. -/
theorem ZMod.natCard_surjective_addMonoidHom (m n : ℕ) [NeZero n] :
    Nat.card {ψ : ZMod m →+ ZMod n // Function.Surjective ψ} =
      if n ∣ m then n.totient else 0 := by
  classical
  split_ifs with hdvd
  · exact ZMod.natCard_surjective_addMonoidHom_of_dvd hdvd
  · have hemp : IsEmpty {ψ : ZMod m →+ ZMod n // Function.Surjective ψ} := ⟨fun ψ ↦ by
      obtain ⟨x, hx⟩ := ψ.2 1
      have hmx : m • x = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have hm0 : (m : ZMod n) = 0 := by
        rw [← mul_one (m : ZMod n), ← nsmul_eq_mul, ← hx, ← map_nsmul, hmx, map_zero]
      exact hdvd ((ZMod.natCast_eq_zero_iff m n).mp hm0)⟩
    exact Nat.card_eq_zero.mpr (Or.inl hemp)

end SurjectiveCyclicHom

/-! ### 3. Gallian–Van Buskirk non-unital ring homomorphism enumeration -/

section GallianVanBuskirk

/-- Constructs a non-unital ring homomorphism between non-unital rings from a function preserving
addition and multiplication (since preservation of zero follows automatically in additive
groups). -/
def NonUnitalRingHom.mkOfAddMul {R S : Type*} [NonUnitalRing R] [NonUnitalRing S]
    (f : R → S) (hadd : ∀ a b, f (a + b) = f a + f b) (hmul : ∀ a b, f (a * b) = f a * f b) :
    R →ₙ+* S where
  toFun := f
  map_mul' := hmul
  map_zero' := (AddMonoidHom.mk' f hadd).map_zero
  map_add' := hadd

/-- Definitional formula for `NonUnitalRingHom.mkOfAddMul`. -/
theorem NonUnitalRingHom.mkOfAddMul_def {R S : Type*} [NonUnitalRing R] [NonUnitalRing S]
    (f : R → S) (hadd : ∀ a b, f (a + b) = f a + f b) (hmul : ∀ a b, f (a * b) = f a * f b) :
    NonUnitalRingHom.mkOfAddMul f hadd hmul =
      { toFun := f, map_mul' := hmul, map_zero' := (AddMonoidHom.mk' f hadd).map_zero,
        map_add' := hadd } := rfl

/-- Applying `NonUnitalRingHom.mkOfAddMul f hadd hmul` to `x` evaluates `f x`. -/
@[simp, grind =]
theorem NonUnitalRingHom.mkOfAddMul_apply {R S : Type*} [NonUnitalRing R] [NonUnitalRing S]
    (f : R → S) (hadd : ∀ a b, f (a + b) = f a + f b) (hmul : ∀ a b, f (a * b) = f a * f b)
    (x : R) :
    NonUnitalRingHom.mkOfAddMul f hadd hmul x = f x := rfl

namespace ZMod

private lemma zsmul_mul_zsmul_of_isIdempotentElem {R : Type*} [NonUnitalRing R] {e : R}
    (he : IsIdempotentElem e) (a b : ℤ) :
    (a • e) * (b • e) = (a * b) • e := by
  have hR : ∀ (x y : R) (k : ℤ), (k • x) * y = k • (x * y) := fun x y k ↦
    (AddMonoidHom.mk' (· * y) fun u v ↦ add_mul u v y).map_zsmul k x
  have hL : ∀ (x y : R) (k : ℤ), x * (k • y) = k • (x * y) := fun x y k ↦
    (AddMonoidHom.mk' (x * ·) (mul_add x)).map_zsmul k y
  rw [hR, hL, he.eq, ← mul_zsmul', mul_comm b a]

/-- Evaluation at `1 : ZMod m` identifies non-unital ring homomorphisms `ZMod m →ₙ+* R` into a
non-unital ring `R` with idempotent `m`-torsion elements of `R` (for every `m : ℕ`, including
`m = 0`). -/
def nonUnitalRingHomEquiv (m : ℕ) (R : Type*) [NonUnitalRing R] :
    (ZMod m →ₙ+* R) ≃ {e : R // IsIdempotentElem e ∧ m • e = 0} where
  toFun φ := ⟨φ 1, IsIdempotentElem.one.map φ, by
    rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]⟩
  invFun e :=
    let ψ := (addMonoidHomEquivTorsionBy m R).symm ⟨e.1, AddSubgroup.torsionBy.nsmul_iff.mpr e.2.2⟩
    NonUnitalRingHom.mkOfAddMul ψ ψ.map_add fun x y ↦ by
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
      obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
      rw [← Int.cast_mul, addMonoidHomEquivTorsionBy_symm_apply_intCast,
        addMonoidHomEquivTorsionBy_symm_apply_intCast,
        addMonoidHomEquivTorsionBy_symm_apply_intCast]
      exact (zsmul_mul_zsmul_of_isIdempotentElem e.2.1 a b).symm
  left_inv φ := NonUnitalRingHom.ext fun x ↦ by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    change (addMonoidHomEquivTorsionBy m R).symm _ (k : ZMod m) = φ (k : ZMod m)
    rw [addMonoidHomEquivTorsionBy_symm_apply_intCast, ← map_zsmul, zsmul_eq_mul, mul_one]
  right_inv e := Subtype.ext <| by
    change (addMonoidHomEquivTorsionBy m R).symm _ 1 = e.1
    exact addMonoidHomEquivTorsionBy_symm_apply_one _

/-- Definitional evaluation of `ZMod.nonUnitalRingHomEquiv` at a non-unital ring homomorphism. -/
theorem nonUnitalRingHomEquiv_def {m : ℕ} {R : Type*} [NonUnitalRing R] (φ : ZMod m →ₙ+* R) :
    (nonUnitalRingHomEquiv m R φ : R) = φ 1 := rfl

/-- Evaluating `ZMod.nonUnitalRingHomEquiv m R` on `φ` returns `φ 1`. -/
@[simp, grind =]
theorem coe_nonUnitalRingHomEquiv_apply {m : ℕ} {R : Type*} [NonUnitalRing R]
    (φ : ZMod m →ₙ+* R) :
    (nonUnitalRingHomEquiv m R φ : R) = φ 1 := rfl

/-- Evaluating `(ZMod.nonUnitalRingHomEquiv m R).symm e` on an integer cast `(k : ZMod m)` returns
`k • (e : R)`. -/
@[simp, grind =]
theorem nonUnitalRingHomEquiv_symm_apply_intCast {m : ℕ} {R : Type*} [NonUnitalRing R]
    (e : {e : R // IsIdempotentElem e ∧ m • e = 0}) (k : ℤ) :
    (nonUnitalRingHomEquiv m R).symm e (k : ZMod m) = k • (e : R) :=
  addMonoidHomEquivTorsionBy_symm_apply_intCast
    ⟨e.1, AddSubgroup.torsionBy.nsmul_iff.mpr e.2.2⟩ k

/-- Evaluating `(ZMod.nonUnitalRingHomEquiv m R).symm e` on a natural cast `(k : ZMod m)` returns
`k • (e : R)`. -/
@[simp, grind =]
theorem nonUnitalRingHomEquiv_symm_apply_natCast {m : ℕ} {R : Type*} [NonUnitalRing R]
    (e : {e : R // IsIdempotentElem e ∧ m • e = 0}) (k : ℕ) :
    (nonUnitalRingHomEquiv m R).symm e (k : ZMod m) = k • (e : R) := by
  simpa [Int.cast_natCast, natCast_zsmul] using
    nonUnitalRingHomEquiv_symm_apply_intCast e (k : ℤ)

/-- Evaluating `(ZMod.nonUnitalRingHomEquiv m R).symm e` at `1` recovers `(e : R)`. -/
@[simp, grind =]
theorem nonUnitalRingHomEquiv_symm_apply_one {m : ℕ} {R : Type*} [NonUnitalRing R]
    (e : {e : R // IsIdempotentElem e ∧ m • e = 0}) :
    (nonUnitalRingHomEquiv m R).symm e 1 = (e : R) := by
  simpa using nonUnitalRingHomEquiv_symm_apply_intCast e 1

/-- When `n ∣ m`, every element of `ZMod n` is `m`-torsion, so evaluation at `1` identifies
non-unital ring homomorphisms `ZMod m →ₙ+* ZMod n` bijectively with idempotents of `ZMod n`. -/
def nonUnitalRingHomEquivIdempotent {m n : ℕ} (hdvd : n ∣ m) :
    (ZMod m →ₙ+* ZMod n) ≃ {e : ZMod n // IsIdempotentElem e} :=
  (nonUnitalRingHomEquiv m (ZMod n)).trans <|
    Equiv.subtypeEquivRight fun e ↦ and_iff_left <| by
      rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff m n).mpr hdvd, zero_mul]

/-- Definitional evaluation of `ZMod.nonUnitalRingHomEquivIdempotent` at `φ`. -/
theorem nonUnitalRingHomEquivIdempotent_def {m n : ℕ} (hdvd : n ∣ m)
    (φ : ZMod m →ₙ+* ZMod n) :
    (nonUnitalRingHomEquivIdempotent hdvd φ : ZMod n) = φ 1 := rfl

/-- Evaluating `ZMod.nonUnitalRingHomEquivIdempotent hdvd` on `φ` returns `φ 1`. -/
@[simp, grind =]
theorem coe_nonUnitalRingHomEquivIdempotent_apply {m n : ℕ} (hdvd : n ∣ m)
    (φ : ZMod m →ₙ+* ZMod n) :
    (nonUnitalRingHomEquivIdempotent hdvd φ : ZMod n) = φ 1 := rfl

/-- Evaluating `(ZMod.nonUnitalRingHomEquivIdempotent hdvd).symm e` at `1` recovers `(e : ZMod n)`.
-/
@[simp, grind =]
theorem nonUnitalRingHomEquivIdempotent_symm_apply_one {m n : ℕ} (hdvd : n ∣ m)
    (e : {e : ZMod n // IsIdempotentElem e}) :
    (nonUnitalRingHomEquivIdempotent hdvd).symm e 1 = (e : ZMod n) :=
  nonUnitalRingHomEquiv_symm_apply_one _

/-- When `n ≠ 0` and `n ∣ m`, there are `2 ^ n.primeFactors.card` non-unital ring homomorphisms
`ZMod m →ₙ+* ZMod n`. -/
theorem natCard_nonUnitalRingHom_of_dvd {m n : ℕ} [NeZero n] (hdvd : n ∣ m) :
    Nat.card (ZMod m →ₙ+* ZMod n) = 2 ^ n.primeFactors.card := by
  rw [Nat.card_congr (nonUnitalRingHomEquivIdempotent hdvd), natCard_isIdempotentElem]

/-- For a prime power `p ^ r` (`p` prime, `r ≠ 0`), the number of non-unital ring homomorphisms
`ZMod m →ₙ+* ZMod (p ^ r)` is `2` if `p ^ r ∣ m`, and `1` otherwise. -/
theorem natCard_nonUnitalRingHom_prime_pow (m : ℕ) {p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) :
    Nat.card (ZMod m →ₙ+* ZMod (p ^ r)) = if p ^ r ∣ m then 2 else 1 := by
  have hpFact : Fact p.Prime := ⟨hp⟩
  have hrNe : NeZero r := ⟨hr⟩
  classical
  split_ifs with hdvd
  · rw [Nat.card_congr (nonUnitalRingHomEquivIdempotent hdvd)]
    exact IsLocalRing.natCard_isIdempotentElem _
  · rw [Nat.card_congr (nonUnitalRingHomEquiv m (ZMod (p ^ r)))]
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨0, .zero, smul_zero m⟩, fun ⟨e, he, hm⟩ ↦ ?_⟩
    rcases he.eq_zero_or_eq_one_of_isLocalRing with rfl | rfl
    · rfl
    · rw [nsmul_eq_mul, mul_one] at hm
      exact absurd ((ZMod.natCast_eq_zero_iff m (p ^ r)).mp hm) hdvd

/-- For every `m n : ℕ` with `n ≠ 0`, the number of non-unital ring homomorphisms
`ZMod m →ₙ+* ZMod n` equals `2 ^ {p ∈ n.primeFactors | p ^ n.factorization p ∣ m}.card`. -/
theorem natCard_nonUnitalRingHom (m n : ℕ) [NeZero n] :
    Nat.card (ZMod m →ₙ+* ZMod n) =
      2 ^ {p ∈ n.primeFactors | p ^ n.factorization p ∣ m}.card := by
  classical
  let crt := ZMod.equivPi n (NeZero.ne n)
  have heq : (ZMod m →ₙ+* ZMod n) ≃
      Π p : n.primeFactors, (ZMod m →ₙ+* ZMod ((p : ℕ) ^ n.factorization p)) :=
    (nonUnitalRingHomEquiv m (ZMod n)).trans <|
      { toFun := fun e p ↦ (nonUnitalRingHomEquiv m _).symm
          ⟨crt e.1 p, e.2.1.map ((Pi.evalRingHom _ p).comp crt.toRingHom), by
            have hm : crt (m • e.1) = 0 := by rw [e.2.2, map_zero]
            simpa [map_nsmul] using congr_fun hm p⟩
        invFun := fun f ↦
          ⟨crt.symm fun p ↦ nonUnitalRingHomEquiv m _ (f p),
            (IsIdempotentElem.pi_iff.mpr fun p ↦ (nonUnitalRingHomEquiv m _ (f p)).2.1).map
              crt.symm,
            by
              rw [← map_nsmul, RingEquiv.map_eq_zero_iff]
              funext p
              exact (nonUnitalRingHomEquiv m _ (f p)).2.2⟩
        left_inv := fun e ↦ Subtype.ext <| by simp
        right_inv := fun f ↦ funext fun p ↦ (nonUnitalRingHomEquiv m _).injective <|
          Subtype.ext <| by simp }
  rw [Nat.card_congr heq, Nat.card_pi]
  have hfac : ∀ p : n.primeFactors,
      Nat.card (ZMod m →ₙ+* ZMod ((p : ℕ) ^ n.factorization p)) =
        if (p : ℕ) ^ n.factorization p ∣ m then 2 else 1 := by
    intro p
    have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    have hr : n.factorization p ≠ 0 :=
      (hp.factorization_pos_of_dvd (NeZero.ne n) (Nat.dvd_of_mem_primeFactors p.2)).ne'
    exact natCard_nonUnitalRingHom_prime_pow m hp hr
  simp only [hfac]
  rw [Finset.prod_coe_sort n.primeFactors
    (fun p ↦ if p ^ n.factorization p ∣ m then 2 else 1)]
  simp [Finset.prod_ite]

/-- Gallian–Van Buskirk formula: for every `m n : ℕ` with `n ≠ 0`,
`Nat.card (ZMod m →ₙ+* ZMod n) = 2 ^ (n.primeFactors.card - (n / m.gcd n).primeFactors.card)`. -/
theorem natCard_nonUnitalRingHom_eq_sub (m n : ℕ) [NeZero n] :
    Nat.card (ZMod m →ₙ+* ZMod n) =
      2 ^ (n.primeFactors.card - (n / m.gcd n).primeFactors.card) := by
  classical
  rw [natCard_nonUnitalRingHom]
  congr 1
  set g := m.gcd n
  have hn : n ≠ 0 := NeZero.ne n
  have hg : g ≠ 0 := Nat.gcd_ne_zero_right hn
  have hgn : g ∣ n := Nat.gcd_dvd_right m n
  have hset : (n / g).primeFactors = {p ∈ n.primeFactors | ¬ p ^ n.factorization p ∣ m} := by
    ext p
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_div hgn,
      Finsupp.tsub_apply, Finset.mem_filter, ← Nat.support_factorization, Finsupp.mem_support_iff]
    constructor
    · intro hsub
      have hlt : g.factorization p < n.factorization p := by omega
      have hne : n.factorization p ≠ 0 := by omega
      have hp : p.Prime := Nat.prime_of_mem_primeFactors
        (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne)
      refine ⟨hne, fun hpm ↦ ?_⟩
      have hpg : p ^ n.factorization p ∣ g :=
        Nat.dvd_gcd hpm (Nat.ordProj_dvd n p)
      have hle : n.factorization p ≤ g.factorization p :=
        (hp.pow_dvd_iff_le_factorization hg).mp hpg
      omega
    · rintro ⟨hne, hnot⟩
      have hp : p.Prime := Nat.prime_of_mem_primeFactors
        (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne)
      have hle_gn : g.factorization p ≤ n.factorization p :=
        (Nat.factorization_le_iff_dvd hg hn).mpr hgn p
      have hnot_le : ¬ n.factorization p ≤ g.factorization p := by
        intro hle
        exact hnot (dvd_trans ((hp.pow_dvd_iff_le_factorization hg).mpr hle) (Nat.gcd_dvd_left m n))
      omega
  have hpart := Finset.card_filter_add_card_filter_not
    (s := n.primeFactors) (fun p ↦ p ^ n.factorization p ∣ m)
  rw [hset]
  omega

end ZMod

end GallianVanBuskirk

/-! ### 4. Sharp 2-adic totient divisibility criterion and concrete witnesses -/

section TotientDivisibility

/-- For every `n ≠ 0`, `2 ^ n.primeFactors.card` divides `n.totient` if and only if `n` is *not* of
the form `2 * α` where every prime factor `p` of `α` satisfies `p ≡ 3 [MOD 4]`. -/
theorem Nat.two_pow_card_primeFactors_dvd_totient_iff {n : ℕ} [NeZero n] :
    2 ^ n.primeFactors.card ∣ n.totient ↔
      ¬ ∃ α, n = 2 * α ∧ ∀ p, p.Prime → p ∣ α → p ≡ 3 [MOD 4] := by
  have hn : n ≠ 0 := NeZero.ne n
  have htot_ne : n.totient ≠ 0 := (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  rw [Nat.prime_two.pow_dvd_iff_le_factorization htot_ne, Nat.totient_eq_prod_factorization hn,
    Finsupp.prod, Nat.support_factorization]
  have hprod_ne : ∀ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - 1) ≠ 0 := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact mul_ne_zero (pow_ne_zero _ hprime.ne_zero) (Nat.sub_ne_zero_of_lt hprime.one_lt)
  rw [Nat.factorization_prod_apply hprod_ne]
  set f : ℕ → ℕ := fun p ↦ (p ^ (n.factorization p - 1) * (p - 1)).factorization 2
  change n.primeFactors.card ≤ ∑ p ∈ n.primeFactors, f p ↔ _
  have hf_two : 2 ∈ n.primeFactors → f 2 = n.factorization 2 - 1 := by
    intro h2in
    simp [f, Nat.factorization_pow, Nat.prime_two.factorization_self]
  have hf_odd : ∀ p ∈ n.primeFactors, p ≠ 2 → f p = (p - 1).factorization 2 ∧ 1 ≤ f p := by
    intro p hp hp2
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hodd : Odd p := hprime.odd_of_ne_two hp2
    have hpow_ne : p ^ (n.factorization p - 1) ≠ 0 := pow_ne_zero _ hprime.ne_zero
    have hsub_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hprime.one_lt
    have hcop : ¬ 2 ∣ p := by
      rcases hodd with ⟨k, hk⟩
      omega
    have hf_eq : f p = (p - 1).factorization 2 := by
      simp [f, Nat.factorization_mul hpow_ne hsub_ne, Nat.factorization_pow,
        Nat.factorization_eq_zero_of_not_dvd hcop]
    have hdvd2 : 2 ^ 1 ∣ p - 1 := by
      rcases hodd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    exact ⟨hf_eq, hf_eq ▸ (Nat.prime_two.pow_dvd_iff_le_factorization hsub_ne).mp hdvd2⟩
  have hf_mod4 : ∀ p ∈ n.primeFactors, p ≠ 2 → (f p = 1 ↔ p ≡ 3 [MOD 4]) := by
    intro p hp hp2
    obtain ⟨hf_eq, h1⟩ := hf_odd p hp hp2
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hodd : Odd p := hprime.odd_of_ne_two hp2
    have hsub_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hprime.one_lt
    have h4 : 2 ≤ f p ↔ 4 ∣ p - 1 := by
      rw [hf_eq, show (4 : ℕ) = 2 ^ 2 from rfl,
        Nat.prime_two.pow_dvd_iff_le_factorization hsub_ne]
    rcases hodd with ⟨k, hk⟩
    rw [Nat.ModEq]
    omega
  by_cases h2 : 2 ∈ n.primeFactors
  · by_cases hv2 : 2 ≤ n.factorization 2
    · constructor
      · rintro hle ⟨α, rfl, hα⟩
        have halpha_ne : α ≠ 0 := by omega
        have h2α : 2 ∣ α := by
          rw [Nat.factorization_mul (by decide) halpha_ne, Finsupp.add_apply,
            Nat.prime_two.factorization_self] at hv2
          exact Nat.dvd_of_factorization_pos (by omega)
        have hmod := hα 2 Nat.prime_two h2α
        norm_num [Nat.ModEq] at hmod
      · intro hnot
        calc n.primeFactors.card
            = ∑ p ∈ n.primeFactors, 1 := by simp
          _ ≤ ∑ p ∈ n.primeFactors, f p := Finset.sum_le_sum fun p hp ↦ by
              by_cases hp2 : p = 2
              · subst hp2; rw [hf_two hp]; omega
              · exact (hf_odd p hp hp2).2
    · have hv1 : n.factorization 2 = 1 := by
        have hpos : 0 < n.factorization 2 :=
          Nat.prime_two.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors h2)
        omega
      rw [← Finset.insert_erase h2, Finset.card_insert_of_notMem (Finset.notMem_erase _ _),
        Finset.sum_insert (Finset.notMem_erase _ _), hf_two h2, hv1]
      simp only [Nat.sub_self, zero_add]
      constructor
      · rintro hle ⟨α, hα_eq, hα⟩
        have hsum_eq : ∑ p ∈ n.primeFactors.erase 2, f p = (n.primeFactors.erase 2).card := by
          calc ∑ p ∈ n.primeFactors.erase 2, f p
              = ∑ p ∈ n.primeFactors.erase 2, 1 := Finset.sum_congr rfl fun p hp ↦ by
                  have hp_mem := Finset.mem_of_mem_erase hp
                  have hp2 := Finset.ne_of_mem_erase hp
                  have hprime := Nat.prime_of_mem_primeFactors hp_mem
                  have hdvd_n : p ∣ 2 * α := hα_eq ▸ Nat.dvd_of_mem_primeFactors hp_mem
                  have hcop2 : Nat.Coprime p 2 :=
                    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
                      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm).symm
                  exact (hf_mod4 p hp_mem hp2).mpr (hα p hprime (hcop2.dvd_of_dvd_mul_left hdvd_n))
            _ = (n.primeFactors.erase 2).card := by simp
        omega
      · intro hnot
        have hex : ∃ q ∈ n.primeFactors.erase 2, ¬ q ≡ 3 [MOD 4] := by
          by_contra! hall
          apply hnot
          have h2dvd : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2
          refine ⟨n / 2, (Nat.mul_div_cancel' h2dvd).symm, fun p hp hpdvd ↦ ?_⟩
          have hp2 : p ≠ 2 := by
            rintro rfl
            have h4dvd : 2 ^ 2 ∣ n := by
              obtain ⟨c, hc⟩ := hpdvd
              refine ⟨c, ?_⟩
              have hmul2 := Nat.mul_div_cancel' h2dvd
              omega
            have hv4 := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp h4dvd
            omega
          have hp_mem : p ∈ n.primeFactors.erase 2 :=
            Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
              ⟨hp, dvd_trans hpdvd (Nat.div_dvd_of_dvd h2dvd), hn⟩⟩
          exact hall p hp_mem
        obtain ⟨q, hq_mem, hq_mod⟩ := hex
        have hq_in : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq_mem
        have hq2 : q ≠ 2 := Finset.ne_of_mem_erase hq_mem
        have hfq : 2 ≤ f q := by
          have h1 := (hf_odd q hq_in hq2).2
          have hne1 : f q ≠ 1 := mt (hf_mod4 q hq_in hq2).mp hq_mod
          omega
        rw [← Finset.insert_erase hq_mem,
          Finset.card_insert_of_notMem (Finset.notMem_erase _ _),
          Finset.sum_insert (Finset.notMem_erase _ _)]
        have hrest : ((n.primeFactors.erase 2).erase q).card ≤
            ∑ p ∈ (n.primeFactors.erase 2).erase q, f p := by
          calc ((n.primeFactors.erase 2).erase q).card
              = ∑ p ∈ (n.primeFactors.erase 2).erase q, 1 := by simp
            _ ≤ ∑ p ∈ (n.primeFactors.erase 2).erase q, f p := Finset.sum_le_sum fun p hp ↦
                (hf_odd p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
                  (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp))).2
        omega
  · constructor
    · rintro hle ⟨α, rfl, -⟩
      exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 α, hn⟩)
    · intro hnot
      calc n.primeFactors.card
          = ∑ p ∈ n.primeFactors, 1 := by simp
        _ ≤ ∑ p ∈ n.primeFactors, f p := Finset.sum_le_sum fun p hp ↦
            (hf_odd p hp (fun hp2 ↦ h2 (hp2 ▸ hp))).2

namespace ZMod

private lemma card_primeFactors_six : (6 : ℕ).primeFactors.card = 2 := by
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.Coprime.primeFactors_mul (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    rfl
  exact hpf ▸ by decide

private lemma card_primeFactors_ten : (10 : ℕ).primeFactors.card = 2 := by
  have hp5 : (5 : ℕ).Prime := by decide
  have hpf : (10 : ℕ).primeFactors = {2, 5} := by
    rw [show (10 : ℕ) = 2 * 5 from rfl, Nat.Coprime.primeFactors_mul (by decide),
      Nat.prime_two.primeFactors, hp5.primeFactors]
    rfl
  exact hpf ▸ by decide

private lemma card_primeFactors_twelve : (12 : ℕ).primeFactors.card = 2 := by
  have hpf : (12 : ℕ).primeFactors = {2, 3} := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 from rfl, Nat.Coprime.primeFactors_mul (by decide),
      Nat.primeFactors_pow 2 (by decide), Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors]
    rfl
  exact hpf ▸ by decide

/-- Concrete evaluation: there are `4` non-unital ring homomorphisms `ZMod 12 →ₙ+* ZMod 6`. -/
theorem natCard_nonUnitalRingHom_twelve_six :
    Nat.card (ZMod 12 →ₙ+* ZMod 6) = 4 := by
  rw [natCard_nonUnitalRingHom_of_dvd (by decide), card_primeFactors_six]
  rfl

/-- Concrete asymmetric evaluation: there are `2` non-unital ring homomorphisms
`ZMod 6 →ₙ+* ZMod 12` (since `2 ^ 2 ∤ 6` while `3 ∣ 6`). -/
theorem natCard_nonUnitalRingHom_six_twelve :
    Nat.card (ZMod 6 →ₙ+* ZMod 12) = 2 := by
  rw [natCard_nonUnitalRingHom_eq_sub, card_primeFactors_twelve,
    show 12 / Nat.gcd 6 12 = 2 by decide, Nat.prime_two.primeFactors]
  decide

/-- At `n = 6 = 2 * 3` (`3 ≡ 3 [MOD 4]`), `ZMod 6` has `4` idempotent elements and `2` surjective
additive endomorphisms, witnessing `¬ 2 ^ (6 : ℕ).primeFactors.card ∣ (6 : ℕ).totient`. -/
theorem not_dvd_totient_six_witness :
    Nat.card {a : ZMod 6 // IsIdempotentElem a} = 4 ∧
      Nat.card {ψ : ZMod 6 →+ ZMod 6 // Function.Surjective ψ} = 2 ∧
      ¬ 2 ^ (6 : ℕ).primeFactors.card ∣ (6 : ℕ).totient := by
  refine ⟨by rw [natCard_isIdempotentElem, card_primeFactors_six]; rfl,
    by rw [natCard_surjective_addMonoidHom]; decide, ?_⟩
  rw [Nat.two_pow_card_primeFactors_dvd_totient_iff]
  push Not
  refine ⟨3, rfl, fun p hp hpdvd ↦ ?_⟩
  have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hpdvd
  subst hp3
  decide

/-- At `n = 10 = 2 * 5` (`5 ≡ 1 [MOD 4]`), `ZMod 10` has `4` idempotent elements and `4` surjective
additive endomorphisms, witnessing `2 ^ (10 : ℕ).primeFactors.card ∣ (10 : ℕ).totient`. -/
theorem dvd_totient_ten_witness :
    Nat.card {a : ZMod 10 // IsIdempotentElem a} = 4 ∧
      Nat.card {ψ : ZMod 10 →+ ZMod 10 // Function.Surjective ψ} = 4 ∧
      2 ^ (10 : ℕ).primeFactors.card ∣ (10 : ℕ).totient := by
  refine ⟨by rw [natCard_isIdempotentElem, card_primeFactors_ten]; rfl,
    by rw [natCard_surjective_addMonoidHom]; decide, ?_⟩
  rw [card_primeFactors_ten]
  decide

end ZMod

end TotientDivisibility
