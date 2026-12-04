/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Left Pre-Quasifields, Right Division, and Spread Geometry

Foundational theory of **left pre-quasifields** (weak left quasifields) and their spread geometry,
proved unconditionally under standard Lean axioms:

1. **Axioms and multiplicative arithmetic** (`PaperLib.LeftPreQuasifield`): an additive commutative
   group `(K, +)` equipped with a multiplication `mul : K → K → K` satisfying two-sided zero
   annihilation, left distributivity `mul x (y + z) = mul x y + mul x z`, and bijectivity of
   nonzero left and right multiplications. We establish `mul_neg`, `mul_sub`, `mul_nsmul`,
   `mul_zsmul`, `leftAddHom`, `leftAddEquiv`, `mul_eq_zero_iff`, `mul_right_inj`, and
   `mul_left_inj`.
2. **Right division** (`PaperLib.LeftPreQuasifield.rightDiv`): totalized right division solving
   `Q.mul z y = x` for `y ≠ 0` and returning `0` at `y = 0`, with `rightDiv_def`,
   `rightDiv_zero_right`, `rightDiv_zero_left`, `rightDiv_mul_cancel`, `mul_rightDiv_cancel`, and
   `rightDiv_eq_iff`.
3. **Finite elementary abelian structure**: every finite nontrivial left pre-quasifield has prime
   exponent (`PaperLib.LeftPreQuasifield.exists_prime_nsmul_eq_zero`) and cardinality `p ^ m` for a
   prime `p` and `m ≥ 1` (`PaperLib.LeftPreQuasifield.exists_prime_natCard_eq_pow`).
4. **`ZMod p`-linear structure**: left multiplication maps
   (`PaperLib.LeftPreQuasifield.leftLinearMap`, `PaperLib.LeftPreQuasifield.leftLinearEquiv`) and
   difference maps (`PaperLib.LeftPreQuasifield.subMulLinearMap`,
   `PaperLib.LeftPreQuasifield.subMulLinearEquiv`).
5. **Spread geometry on `K × K`**: the distinguished infinity component
   `PaperLib.LeftPreQuasifield.spreadInfty` and finite-slope components
   `PaperLib.LeftPreQuasifield.spreadLine`, with membership characterizations, `finrank` equalities,
   pairwise disjointness, complementarity, and unique spread membership of nonzero vectors
   (`PaperLib.LeftPreQuasifield.existsUnique_spread_of_ne_zero`).
6. **Canonical models and non-associative witnesses**: fields
   (`PaperLib.LeftPreQuasifield.ofField`), characteristic-`2` Frobenius twists `x * y ^ 2`
   (`PaperLib.LeftPreQuasifield.frobeniusTwist`), and non-associativity and non-degeneracy
   witnesses on `GaloisField 2 3` (`PaperLib.LeftPreQuasifield.exists_non_assoc_frobeniusTwist`,
   `PaperLib.LeftPreQuasifield.exists_rightDiv_ne_zero`).

## Main definitions

- `PaperLib.LeftPreQuasifield`, `PaperLib.LeftPreQuasifield.leftAddHom`,
  `PaperLib.LeftPreQuasifield.leftAddEquiv`, `PaperLib.LeftPreQuasifield.rightDiv`,
  `PaperLib.LeftPreQuasifield.leftLinearMap`, `PaperLib.LeftPreQuasifield.leftLinearEquiv`,
  `PaperLib.LeftPreQuasifield.subMulLinearMap`, `PaperLib.LeftPreQuasifield.subMulLinearEquiv`,
  `PaperLib.LeftPreQuasifield.spreadInfty`, `PaperLib.LeftPreQuasifield.spreadLine`,
  `PaperLib.LeftPreQuasifield.ofField`, `PaperLib.LeftPreQuasifield.frobeniusTwist`.

## Main results

- `PaperLib.LeftPreQuasifield.mul_eq_zero_iff`, `PaperLib.LeftPreQuasifield.mul_right_inj`,
  `PaperLib.LeftPreQuasifield.mul_left_inj`, `PaperLib.LeftPreQuasifield.subMul_injective`.
- `PaperLib.LeftPreQuasifield.rightDiv_mul_cancel`,
  `PaperLib.LeftPreQuasifield.mul_rightDiv_cancel`, `PaperLib.LeftPreQuasifield.rightDiv_eq_iff`,
  `PaperLib.LeftPreQuasifield.exists_rightDiv_ne_zero_of_nontrivial`.
- `PaperLib.LeftPreQuasifield.exists_prime_nsmul_eq_zero`,
  `PaperLib.LeftPreQuasifield.exists_prime_natCard_eq_pow`.
- `PaperLib.LeftPreQuasifield.finrank_spreadInfty`, `PaperLib.LeftPreQuasifield.finrank_spreadLine`,
  `PaperLib.LeftPreQuasifield.disjoint_spreadLine`,
  `PaperLib.LeftPreQuasifield.disjoint_spreadInfty_spreadLine`,
  `PaperLib.LeftPreQuasifield.isCompl_spreadInfty_spreadLine`,
  `PaperLib.LeftPreQuasifield.isCompl_spreadLine`,
  `PaperLib.LeftPreQuasifield.existsUnique_spread_of_ne_zero`.
- `PaperLib.LeftPreQuasifield.exists_non_assoc_frobeniusTwist`,
  `PaperLib.LeftPreQuasifield.exists_rightDiv_ne_zero`,
  `PaperLib.LeftPreQuasifield.exists_spread_witness_frobeniusTwist`.

## References

- J. André, *Über nicht-Desarguessche Ebenen mit transitiver Translationsgruppe*, Mathematische
  Zeitschrift **60** (1954), 156–186, DOI:10.1007/bf01187370.
- D. E. Knuth, *Finite semifields and projective planes*, Journal of Algebra **2** (1965),
  182–217, DOI:10.1016/0021-8693(65)90018-9.
- P. Dembowski, *Finite Geometries*, Ergebnisse der Mathematik und ihrer Grenzgebiete **44**,
  Springer-Verlag, Berlin, 1968, DOI:10.1007/978-3-642-62012-6.
-/

public section

namespace PaperLib

/-! ### 1. Definition and Additive-Multiplicative Arithmetic -/

/-- A **left pre-quasifield** (or weak left quasifield) on an additive commutative group `K`
equips `K` with a multiplication `mul` annihilating `0` on both sides, distributing over `+` on
the left, and having bijective left and right translations by every nonzero element. -/
@[ext]
structure LeftPreQuasifield (K : Type*) [AddCommGroup K] where
  /-- Multiplication operation on `K`. -/
  mul : K → K → K
  /-- Right annihilation by `0`: `mul x 0 = 0`. -/
  mul_zero : ∀ x : K, mul x 0 = 0
  /-- Left annihilation by `0`: `mul 0 x = 0`. -/
  zero_mul : ∀ x : K, mul 0 x = 0
  /-- Left distributivity: `mul x (y + z) = mul x y + mul x z`. -/
  left_distrib : ∀ x y z : K, mul x (y + z) = mul x y + mul x z
  /-- Right multiplication by a nonzero element `a` is bijective. -/
  bijective_mul_right : ∀ {a : K}, a ≠ 0 → Function.Bijective (fun x ↦ mul x a)
  /-- Left multiplication by a nonzero element `a` is bijective. -/
  bijective_mul_left : ∀ {a : K}, a ≠ 0 → Function.Bijective (fun x ↦ mul a x)

attribute [simp, grind =] LeftPreQuasifield.mul_zero LeftPreQuasifield.zero_mul

namespace LeftPreQuasifield

section Arithmetic

variable {K : Type*} [AddCommGroup K] (Q : LeftPreQuasifield K)

/-- Left multiplication by `x` as an additive group endomorphism `K →+ K`. -/
@[expose]
def leftAddHom (x : K) : K →+ K where
  toFun := fun y ↦ Q.mul x y
  map_zero' := Q.mul_zero x
  map_add' := Q.left_distrib x

/-- Definitional formula for `LeftPreQuasifield.leftAddHom`. -/
theorem leftAddHom_def (x : K) :
    Q.leftAddHom x = ⟨⟨fun y ↦ Q.mul x y, Q.mul_zero x⟩, Q.left_distrib x⟩ :=
  rfl

@[simp, grind =]
theorem leftAddHom_apply (x y : K) : Q.leftAddHom x y = Q.mul x y :=
  rfl

/-- Left multiplication distributes over additive negation: `Q.mul x (-y) = -Q.mul x y`. -/
@[simp, grind =]
theorem mul_neg (x y : K) : Q.mul x (-y) = -Q.mul x y :=
  (Q.leftAddHom x).map_neg y

/-- Left multiplication distributes over subtraction: `Q.mul x (y - z) = Q.mul x y - Q.mul x z`. -/
@[simp, grind =]
theorem mul_sub (x y z : K) : Q.mul x (y - z) = Q.mul x y - Q.mul x z :=
  (Q.leftAddHom x).map_sub y z

/-- Natural-number scalar multiples commute with left multiplication:
`Q.mul x (n • y) = n • Q.mul x y`. -/
@[simp, grind =]
theorem mul_nsmul (x : K) (n : ℕ) (y : K) : Q.mul x (n • y) = n • Q.mul x y :=
  (Q.leftAddHom x).map_nsmul n y

/-- Integer scalar multiples commute with left multiplication:
`Q.mul x (k • y) = k • Q.mul x y`. -/
@[simp, grind =]
theorem mul_zsmul (x : K) (k : ℤ) (y : K) : Q.mul x (k • y) = k • Q.mul x y :=
  (Q.leftAddHom x).map_zsmul k y

/-- Left multiplication by a nonzero element `a : K` as an additive automorphism `K ≃+ K`. -/
@[expose]
noncomputable def leftAddEquiv {a : K} (ha : a ≠ 0) : K ≃+ K :=
  AddEquiv.ofBijective (Q.leftAddHom a) (Q.bijective_mul_left ha)

/-- Definitional formula for `LeftPreQuasifield.leftAddEquiv`. -/
theorem leftAddEquiv_def {a : K} (ha : a ≠ 0) :
    Q.leftAddEquiv ha = AddEquiv.ofBijective (Q.leftAddHom a) (Q.bijective_mul_left ha) :=
  rfl

@[simp, grind =]
theorem leftAddEquiv_apply {a : K} (ha : a ≠ 0) (y : K) : Q.leftAddEquiv ha y = Q.mul a y :=
  rfl

@[simp, grind =]
theorem leftAddEquiv_toAddMonoidHom {a : K} (ha : a ≠ 0) :
    (Q.leftAddEquiv ha : K →+ K) = Q.leftAddHom a :=
  rfl

@[simp, grind =]
theorem mul_leftAddEquiv_symm {a : K} (ha : a ≠ 0) (y : K) :
    Q.mul a ((Q.leftAddEquiv ha).symm y) = y :=
  (Q.leftAddEquiv ha).apply_symm_apply y

@[simp, grind =]
theorem leftAddEquiv_symm_mul {a : K} (ha : a ≠ 0) (y : K) :
    (Q.leftAddEquiv ha).symm (Q.mul a y) = y :=
  (Q.leftAddEquiv ha).symm_apply_apply y

/-- A left pre-quasifield has no zero divisors: `Q.mul x y = 0` iff `x = 0` or `y = 0`. -/
@[simp, grind =]
theorem mul_eq_zero_iff {x y : K} : Q.mul x y = 0 ↔ x = 0 ∨ y = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr ((Q.bijective_mul_left hx).injective (h.trans (Q.mul_zero x).symm))
  · rintro (rfl | rfl)
    · exact Q.zero_mul y
    · exact Q.mul_zero x

/-- Left cancellation by a nonzero element: for `a ≠ 0`, `Q.mul a x = Q.mul a y` iff `x = y`. -/
@[simp, grind =]
theorem mul_right_inj {a : K} (ha : a ≠ 0) {x y : K} : Q.mul a x = Q.mul a y ↔ x = y :=
  (Q.bijective_mul_left ha).injective.eq_iff

/-- Right cancellation by a nonzero element: for `a ≠ 0`, `Q.mul x a = Q.mul y a` iff `x = y`. -/
@[simp, grind =]
theorem mul_left_inj {a : K} (ha : a ≠ 0) {x y : K} : Q.mul x a = Q.mul y a ↔ x = y :=
  (Q.bijective_mul_right ha).injective.eq_iff

/-- For distinct `y₁ ≠ y₂`, the difference map `x ↦ Q.mul y₁ x - Q.mul y₂ x` is injective. -/
theorem subMul_injective {y₁ y₂ : K} (h : y₁ ≠ y₂) :
    Function.Injective (fun x ↦ Q.mul y₁ x - Q.mul y₂ x) := by
  let f : K →+ K := Q.leftAddHom y₁ - Q.leftAddHom y₂
  change Function.Injective f
  refine (injective_iff_map_eq_zero f).mpr fun x hx ↦ ?_
  by_contra hx0
  have heq : Q.mul y₁ x = Q.mul y₂ x := sub_eq_zero.mp hx
  exact h ((Q.mul_left_inj hx0).mp heq)

end Arithmetic

/-! ### 2. Right Division -/

section RightDiv

variable {K : Type*} [AddCommGroup K] (Q : LeftPreQuasifield K)

/-- Totalized right division on a left pre-quasifield `Q`: for `y ≠ 0`, `Q.rightDiv x y` is the
unique element `z` satisfying `Q.mul z y = x`, and `Q.rightDiv x 0 = 0`. -/
@[expose]
noncomputable def rightDiv (x y : K) : K :=
  @dite K (y = 0) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun hy ↦ ((Q.bijective_mul_right hy).surjective x).choose)

/-- Definitional formula for `LeftPreQuasifield.rightDiv`. -/
theorem rightDiv_def (x y : K) :
    Q.rightDiv x y = @dite K (y = 0) (Classical.propDecidable _) (fun _ ↦ 0)
      (fun hy ↦ ((Q.bijective_mul_right hy).surjective x).choose) :=
  rfl

@[simp, grind =]
theorem rightDiv_zero_right (x : K) : Q.rightDiv x 0 = 0 :=
  dite_eq_left rfl

@[simp, grind =]
theorem mul_rightDiv_cancel (x : K) {y : K} (hy : y ≠ 0) : Q.mul (Q.rightDiv x y) y = x := by
  rw [rightDiv_def, dite_eq_right hy]
  exact ((Q.bijective_mul_right hy).surjective x).choose_spec

@[simp, grind =]
theorem rightDiv_mul_cancel (x : K) {y : K} (hy : y ≠ 0) : Q.rightDiv (Q.mul x y) y = x :=
  (Q.mul_left_inj hy).mp (Q.mul_rightDiv_cancel (Q.mul x y) hy)

@[simp, grind =]
theorem rightDiv_zero_left (y : K) : Q.rightDiv 0 y = 0 := by
  by_cases hy : y = 0
  · subst hy
    exact Q.rightDiv_zero_right 0
  · exact (Q.mul_left_inj hy).mp ((Q.mul_rightDiv_cancel 0 hy).trans (Q.zero_mul y).symm)

/-- Characterization of right division: for `y ≠ 0`, `Q.rightDiv x y = z` iff `Q.mul z y = x`. -/
theorem rightDiv_eq_iff {x y z : K} (hy : y ≠ 0) : Q.rightDiv x y = z ↔ Q.mul z y = x :=
  ⟨fun h ↦ h ▸ Q.mul_rightDiv_cancel x hy, fun h ↦ h ▸ Q.rightDiv_mul_cancel z hy⟩

/-- For `y ≠ 0`, `Q.rightDiv x y = 0` if and only if `x = 0`. -/
theorem rightDiv_eq_zero_iff {x y : K} (hy : y ≠ 0) : Q.rightDiv x y = 0 ↔ x = 0 := by
  rw [Q.rightDiv_eq_iff hy, Q.zero_mul, eq_comm]

/-- Any nontrivial left pre-quasifield admits a pair `(x, y)` with `Q.rightDiv x y ≠ 0`. -/
theorem exists_rightDiv_ne_zero_of_nontrivial [Nontrivial K] :
    ∃ x y : K, Q.rightDiv x y ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : K)
  exact ⟨Q.mul a a, a, by rwa [Q.rightDiv_mul_cancel a ha]⟩

end RightDiv

/-! ### 3. Elementary Abelian Structure of Finite Left Pre-Quasifields -/

section FiniteStructure

variable {K : Type*} [AddCommGroup K]

/-- Every finite nontrivial left pre-quasifield `(K, +, mul)` has prime additive exponent:
there exists a prime `p` such that `p • x = 0` for all `x : K`. -/
theorem exists_prime_nsmul_eq_zero (Q : LeftPreQuasifield K) [Finite K] [Nontrivial K] :
    ∃ p : ℕ, p.Prime ∧ ∀ x : K, p • x = 0 := by
  have hcard_ne_one : Nat.card K ≠ 1 := Nat.ne_of_gt Finite.one_lt_card
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hcard_ne_one
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
  have he0 : e ≠ 0 := by
    intro h0
    subst h0
    rw [addOrderOf_zero] at he
    exact hp.ne_one he.symm
  have hpe : p • e = 0 := he ▸ addOrderOf_nsmul_eq_zero e
  refine ⟨p, hp, fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (Q.bijective_mul_right he0).surjective x
  rw [← Q.mul_nsmul, hpe, Q.mul_zero]

/-- The underlying additive group of any finite nontrivial left pre-quasifield has prime-power
cardinality `p ^ m` with `p` prime and `1 ≤ m`. -/
theorem exists_prime_natCard_eq_pow (Q : LeftPreQuasifield K) [Finite K] [Nontrivial K] :
    ∃ p m : ℕ, p.Prime ∧ 1 ≤ m ∧ Nat.card K = p ^ m := by
  obtain ⟨p, hp, hsmul⟩ := Q.exists_prime_nsmul_eq_zero
  have : Fact p.Prime := ⟨hp⟩
  let mInst : Module (ZMod p) K := AddCommGroup.zmodModule hsmul
  have finInst : @Module.Finite (ZMod p) K _ _ mInst :=
    @Module.Finite.of_finite (ZMod p) K _ _ mInst _
  have hcard : Nat.card K = p ^ @Module.finrank (ZMod p) K _ _ mInst := by
    rw [@Module.natCard_eq_pow_finrank (ZMod p) K _ _ mInst finInst, Nat.card_zmod]
  refine ⟨p, @Module.finrank (ZMod p) K _ _ mInst, hp, ?_, hcard⟩
  by_contra hm
  have hm0 : @Module.finrank (ZMod p) K _ _ mInst = 0 := by omega
  rw [hm0, pow_zero] at hcard
  exact (Nat.ne_of_gt Finite.one_lt_card) hcard

end FiniteStructure

/-! ### 4. `ZMod p`-Linear Structure -/

section ZModLinear

variable {p : ℕ} {K : Type*} [AddCommGroup K] [Module (ZMod p) K] (Q : LeftPreQuasifield K)

/-- Left multiplication by `x : K` as a `ZMod p`-linear endomorphism `K →ₗ[ZMod p] K`. -/
@[expose]
def leftLinearMap (x : K) : K →ₗ[ZMod p] K :=
  (Q.leftAddHom x).toZModLinearMap p

/-- Definitional formula for `LeftPreQuasifield.leftLinearMap`. -/
theorem leftLinearMap_def (x : K) :
    (Q.leftLinearMap x : K →ₗ[ZMod p] K) = (Q.leftAddHom x).toZModLinearMap p :=
  rfl

@[simp, grind =]
theorem leftLinearMap_apply (x y : K) : (Q.leftLinearMap x : K →ₗ[ZMod p] K) y = Q.mul x y :=
  rfl

@[simp, grind =]
theorem leftLinearMap_toAddMonoidHom (x : K) :
    (Q.leftLinearMap x : K →ₗ[ZMod p] K).toAddMonoidHom = Q.leftAddHom x :=
  rfl

/-- Left multiplication by a nonzero element `a : K` as a `ZMod p`-linear automorphism. -/
@[expose]
noncomputable def leftLinearEquiv {a : K} (ha : a ≠ 0) : K ≃ₗ[ZMod p] K :=
  LinearEquiv.ofBijective (Q.leftLinearMap a) (Q.bijective_mul_left ha)

/-- Definitional formula for `LeftPreQuasifield.leftLinearEquiv`. -/
theorem leftLinearEquiv_def {a : K} (ha : a ≠ 0) :
    (Q.leftLinearEquiv ha : K ≃ₗ[ZMod p] K) =
      LinearEquiv.ofBijective (Q.leftLinearMap a) (Q.bijective_mul_left ha) :=
  rfl

@[simp, grind =]
theorem leftLinearEquiv_apply {a : K} (ha : a ≠ 0) (y : K) :
    (Q.leftLinearEquiv ha : K ≃ₗ[ZMod p] K) y = Q.mul a y :=
  rfl

@[simp, grind =]
theorem leftLinearEquiv_toLinearMap {a : K} (ha : a ≠ 0) :
    (Q.leftLinearEquiv ha : K ≃ₗ[ZMod p] K).toLinearMap = Q.leftLinearMap a :=
  rfl

@[simp, grind =]
theorem mul_leftLinearEquiv_symm {a : K} (ha : a ≠ 0) (y : K) :
    Q.mul a ((Q.leftLinearEquiv ha : K ≃ₗ[ZMod p] K).symm y) = y :=
  (Q.leftLinearEquiv ha : K ≃ₗ[ZMod p] K).apply_symm_apply y

@[simp, grind =]
theorem leftLinearEquiv_symm_mul {a : K} (ha : a ≠ 0) (y : K) :
    (Q.leftLinearEquiv ha : K ≃ₗ[ZMod p] K).symm (Q.mul a y) = y :=
  (Q.leftLinearEquiv ha : K ≃ₗ[ZMod p] K).symm_apply_apply y

/-- Difference of two left-multiplication operators `x ↦ Q.mul y₁ x - Q.mul y₂ x` as a
`ZMod p`-linear map. -/
@[expose]
def subMulLinearMap (y₁ y₂ : K) : K →ₗ[ZMod p] K :=
  Q.leftLinearMap y₁ - Q.leftLinearMap y₂

/-- Definitional formula for `LeftPreQuasifield.subMulLinearMap`. -/
theorem subMulLinearMap_def (y₁ y₂ : K) :
    (Q.subMulLinearMap y₁ y₂ : K →ₗ[ZMod p] K) = Q.leftLinearMap y₁ - Q.leftLinearMap y₂ :=
  rfl

@[simp, grind =]
theorem subMulLinearMap_apply (y₁ y₂ x : K) :
    (Q.subMulLinearMap y₁ y₂ : K →ₗ[ZMod p] K) x = Q.mul y₁ x - Q.mul y₂ x :=
  rfl

/-- For distinct `y₁ ≠ y₂`, `Q.subMulLinearMap y₁ y₂` is injective. -/
theorem subMulLinearMap_injective {y₁ y₂ : K} (h : y₁ ≠ y₂) :
    Function.Injective (Q.subMulLinearMap y₁ y₂ : K →ₗ[ZMod p] K) :=
  Q.subMul_injective h

/-- On a finite left pre-quasifield equipped with a `ZMod p`-module structure, the difference map
`x ↦ Q.mul y₁ x - Q.mul y₂ x` for `y₁ ≠ y₂` is a `ZMod p`-linear isomorphism. -/
@[expose]
noncomputable def subMulLinearEquiv [Finite K] {y₁ y₂ : K} (h : y₁ ≠ y₂) : K ≃ₗ[ZMod p] K :=
  LinearEquiv.ofBijective (Q.subMulLinearMap y₁ y₂)
    (Q.subMulLinearMap_injective h).bijective_of_finite

/-- Definitional formula for `LeftPreQuasifield.subMulLinearEquiv`. -/
theorem subMulLinearEquiv_def [Finite K] {y₁ y₂ : K} (h : y₁ ≠ y₂) :
    (Q.subMulLinearEquiv h : K ≃ₗ[ZMod p] K) =
      LinearEquiv.ofBijective (Q.subMulLinearMap y₁ y₂)
        (Q.subMulLinearMap_injective h).bijective_of_finite :=
  rfl

@[simp, grind =]
theorem subMulLinearEquiv_apply [Finite K] {y₁ y₂ : K} (h : y₁ ≠ y₂) (x : K) :
    (Q.subMulLinearEquiv h : K ≃ₗ[ZMod p] K) x = Q.mul y₁ x - Q.mul y₂ x :=
  rfl

@[simp, grind =]
theorem subMulLinearEquiv_toLinearMap [Finite K] {y₁ y₂ : K} (h : y₁ ≠ y₂) :
    (Q.subMulLinearEquiv h : K ≃ₗ[ZMod p] K).toLinearMap = Q.subMulLinearMap y₁ y₂ :=
  rfl

@[simp, grind =]
theorem subMul_subMulLinearEquiv_symm [Finite K] {y₁ y₂ : K} (h : y₁ ≠ y₂) (z : K) :
    Q.mul y₁ ((Q.subMulLinearEquiv h : K ≃ₗ[ZMod p] K).symm z) -
      Q.mul y₂ ((Q.subMulLinearEquiv h : K ≃ₗ[ZMod p] K).symm z) = z :=
  (Q.subMulLinearEquiv h : K ≃ₗ[ZMod p] K).apply_symm_apply z

@[simp, grind =]
theorem subMulLinearEquiv_symm_subMul [Finite K] {y₁ y₂ : K} (h : y₁ ≠ y₂) (x : K) :
    (Q.subMulLinearEquiv h : K ≃ₗ[ZMod p] K).symm (Q.mul y₁ x - Q.mul y₂ x) = x :=
  (Q.subMulLinearEquiv h : K ≃ₗ[ZMod p] K).symm_apply_apply x

end ZModLinear

/-! ### 5. Spread Geometry on `K × K` -/

section Spread

/-- The infinity component `K × {0}` of the spread on `K × K`, as a `ZMod p`-submodule. -/
@[expose]
def spreadInfty (p : ℕ) (K : Type*) [AddCommGroup K] [Module (ZMod p) K] :
    Submodule (ZMod p) (K × K) :=
  Submodule.fst (ZMod p) K K

/-- Definitional formula for `LeftPreQuasifield.spreadInfty`. -/
theorem spreadInfty_def (p : ℕ) (K : Type*) [AddCommGroup K] [Module (ZMod p) K] :
    spreadInfty p K = Submodule.fst (ZMod p) K K :=
  rfl

section SpreadLemmas

variable {p : ℕ} {K : Type*} [AddCommGroup K] [Module (ZMod p) K]

@[simp, grind =]
theorem mem_spreadInfty_iff (v : K × K) : v ∈ spreadInfty p K ↔ v.snd = 0 :=
  Iff.rfl

/-- The `ZMod p`-finrank of `spreadInfty p K` equals `Module.finrank (ZMod p) K`. -/
theorem finrank_spreadInfty :
    Module.finrank (ZMod p) (spreadInfty p K) = Module.finrank (ZMod p) K :=
  (Submodule.fstEquiv (ZMod p) K K).finrank_eq

/-- The finite-slope spread component `{(Q.mul z u, u) | u : K}` in `K × K`, as the range of
`LinearMap.prod (Q.leftLinearMap z) LinearMap.id`. -/
@[expose]
def spreadLine (Q : LeftPreQuasifield K) (z : K) : Submodule (ZMod p) (K × K) :=
  LinearMap.range (LinearMap.prod (Q.leftLinearMap z) LinearMap.id)

/-- Definitional formula for `LeftPreQuasifield.spreadLine`. -/
theorem spreadLine_def (Q : LeftPreQuasifield K) (z : K) :
    (Q.spreadLine z : Submodule (ZMod p) (K × K)) =
      LinearMap.range (LinearMap.prod (Q.leftLinearMap z) LinearMap.id) :=
  rfl

@[simp, grind =]
theorem mem_spreadLine_iff (Q : LeftPreQuasifield K) (z : K) (v : K × K) :
    v ∈ (Q.spreadLine z : Submodule (ZMod p) (K × K)) ↔ v.fst = Q.mul z v.snd := by
  refine ⟨?_, fun hv ↦ ⟨v.snd, Prod.ext hv.symm rfl⟩⟩
  rintro ⟨u, hu⟩
  have h1 : Q.mul z u = v.fst := congrArg Prod.fst hu
  have h2 : u = v.snd := congrArg Prod.snd hu
  rw [← h1, h2]

/-- For `y ≠ 0`, `(x, y)` lies on `Q.spreadLine z` if and only if `Q.rightDiv x y = z`. -/
theorem mem_spreadLine_iff_rightDiv (Q : LeftPreQuasifield K) {x y : K} (hy : y ≠ 0) (z : K) :
    (x, y) ∈ (Q.spreadLine z : Submodule (ZMod p) (K × K)) ↔ Q.rightDiv x y = z := by
  rw [Q.mem_spreadLine_iff, Q.rightDiv_eq_iff hy, eq_comm]

/-- Every finite-slope spread component `Q.spreadLine z` has `ZMod p`-finrank equal to
`Module.finrank (ZMod p) K`. -/
theorem finrank_spreadLine (Q : LeftPreQuasifield K) (z : K) :
    Module.finrank (ZMod p) (Q.spreadLine (p := p) z) = Module.finrank (ZMod p) K := by
  refine LinearMap.finrank_range_of_inj (f := LinearMap.prod (Q.leftLinearMap z) LinearMap.id) ?_
  intro u₁ u₂ hu
  exact congrArg Prod.snd hu

/-- Distinct slopes `z₁ ≠ z₂` define disjoint spread components `Q.spreadLine z₁` and
`Q.spreadLine z₂`. -/
theorem disjoint_spreadLine (Q : LeftPreQuasifield K) {z₁ z₂ : K} (h : z₁ ≠ z₂) :
    Disjoint (Q.spreadLine (p := p) z₁) (Q.spreadLine z₂) := by
  rw [Submodule.disjoint_def]
  rintro ⟨x, y⟩ hx₁ hx₂
  rw [Q.mem_spreadLine_iff] at hx₁ hx₂
  by_cases hy : y = 0
  · subst hy
    simp only [Q.mul_zero] at hx₁
    exact Prod.ext hx₁ rfl
  · exact False.elim (h ((Q.mul_left_inj hy).mp (hx₁.symm.trans hx₂)))

/-- The infinity component `spreadInfty p K` is disjoint from every finite-slope component
`Q.spreadLine z`. -/
theorem disjoint_spreadInfty_spreadLine (Q : LeftPreQuasifield K) (z : K) :
    Disjoint (spreadInfty p K) (Q.spreadLine z) := by
  rw [Submodule.disjoint_def]
  rintro ⟨x, y⟩ hinf hline
  rw [mem_spreadInfty_iff] at hinf
  rw [Q.mem_spreadLine_iff] at hline
  dsimp only at hinf hline
  rw [hinf, Q.mul_zero] at hline
  exact Prod.ext hline hinf

/-- The infinity component `spreadInfty p K` and any finite-slope component `Q.spreadLine z` are
complementary `ZMod p`-submodules of `K × K`. -/
theorem isCompl_spreadInfty_spreadLine (Q : LeftPreQuasifield K) (z : K) :
    IsCompl (spreadInfty p K) (Q.spreadLine z) := by
  refine ⟨Q.disjoint_spreadInfty_spreadLine z, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  rintro ⟨x, y⟩ -
  have hsplit : (x, y) = (x - Q.mul z y, 0) + (Q.mul z y, y) := by
    ext <;> simp [sub_add_cancel]
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · simp
  · simp

/-- On a finite left pre-quasifield, distinct finite-slope components `Q.spreadLine z₁` and
`Q.spreadLine z₂` (`z₁ ≠ z₂`) are complementary `ZMod p`-submodules of `K × K`. -/
theorem isCompl_spreadLine [Finite K] (Q : LeftPreQuasifield K) {z₁ z₂ : K} (h : z₁ ≠ z₂) :
    IsCompl (Q.spreadLine (p := p) z₁) (Q.spreadLine z₂) := by
  refine ⟨Q.disjoint_spreadLine h, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  rintro ⟨x, y⟩ -
  let u : K := (Q.subMulLinearEquiv (p := p) h).symm (x - Q.mul z₂ y)
  have hu : Q.mul z₁ u - Q.mul z₂ u = x - Q.mul z₂ y :=
    Q.subMul_subMulLinearEquiv_symm h (x - Q.mul z₂ y)
  have hsplit : (x, y) = (Q.mul z₁ u, u) + (Q.mul z₂ (y - u), y - u) := by
    ext
    · dsimp only [Prod.fst_add]
      rw [Q.mul_sub, ← add_sub_assoc, add_comm (Q.mul z₁ u) (Q.mul z₂ y),
        add_sub_assoc, hu, add_comm (Q.mul z₂ y), sub_add_cancel]
    · simp [add_sub_cancel]
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · simp
  · simp

/-- Every nonzero vector `(x, y) ≠ (0, 0)` in `K × K` belongs to a unique spread element among
`spreadInfty p K` and `Q.spreadLine z` (`z : K`). -/
theorem existsUnique_spread_of_ne_zero (Q : LeftPreQuasifield K) {v : K × K} (hv : v ≠ 0) :
    ∃! S : Submodule (ZMod p) (K × K),
      (S = spreadInfty p K ∨ ∃ z : K, S = Q.spreadLine z) ∧ v ∈ S := by
  rcases v with ⟨x, y⟩
  by_cases hy : y = 0
  · refine ⟨spreadInfty p K, ⟨Or.inl rfl, by simp [hy]⟩, ?_⟩
    rintro S ⟨rfl | ⟨z, rfl⟩, hvS⟩
    · rfl
    · have hzero : (x, y) = 0 :=
        (Submodule.disjoint_def.mp (Q.disjoint_spreadInfty_spreadLine z)) (x, y)
          ((mem_spreadInfty_iff (p := p) (x, y)).mpr hy) hvS
      exact False.elim (hv hzero)
  · refine ⟨Q.spreadLine (Q.rightDiv x y), ⟨Or.inr ⟨Q.rightDiv x y, rfl⟩, ?_⟩, ?_⟩
    · exact (Q.mem_spreadLine_iff_rightDiv hy (Q.rightDiv x y)).mpr rfl
    · rintro S ⟨rfl | ⟨z, rfl⟩, hvS⟩
      · exact False.elim (hy ((mem_spreadInfty_iff (p := p) (x, y)).mp hvS))
      · rw [(Q.mem_spreadLine_iff_rightDiv hy z).mp hvS]

/-- On any nontrivial left pre-quasifield, `Q.spreadLine` is injective in the slope `z : K`. -/
theorem spreadLine_injective [Nontrivial K] (Q : LeftPreQuasifield K) :
    Function.Injective (Q.spreadLine (p := p)) := by
  intro z₁ z₂ h
  obtain ⟨a, ha⟩ := exists_ne (0 : K)
  have hmem : (Q.mul z₁ a, a) ∈ (Q.spreadLine z₂ : Submodule (ZMod p) (K × K)) := by
    rw [← h]
    exact (Q.mem_spreadLine_iff z₁ (Q.mul z₁ a, a)).mpr rfl
  exact (Q.mul_left_inj ha).mp ((Q.mem_spreadLine_iff z₂ (Q.mul z₁ a, a)).mp hmem)

/-- On any nontrivial left pre-quasifield, `spreadInfty p K` is distinct from every
`Q.spreadLine z`. -/
theorem spreadInfty_ne_spreadLine [Nontrivial K] (Q : LeftPreQuasifield K) (z : K) :
    spreadInfty p K ≠ Q.spreadLine z := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (0 : K)
  have hmem : (Q.mul z a, a) ∈ spreadInfty p K := by
    rw [h]
    exact (Q.mem_spreadLine_iff z (Q.mul z a, a)).mpr rfl
  exact ha ((mem_spreadInfty_iff (p := p) (Q.mul z a, a)).mp hmem)

end SpreadLemmas

end Spread

/-! ### 6. Canonical Models and Non-Associative Frobenius Twist Witnesses -/

section Models

/-- Any field `F` canonically forms a left pre-quasifield under its field multiplication. -/
@[expose]
def ofField (F : Type*) [Field F] : LeftPreQuasifield F where
  mul := (· * ·)
  mul_zero := MulZeroClass.mul_zero
  zero_mul := MulZeroClass.zero_mul
  left_distrib := fun x y z ↦ mul_add x y z
  bijective_mul_right := fun ha ↦ mulRight_bijective₀ _ ha
  bijective_mul_left := fun ha ↦ mulLeft_bijective₀ _ ha

/-- Definitional formula for `LeftPreQuasifield.ofField`. -/
theorem ofField_def (F : Type*) [Field F] :
    ofField F = ⟨(· * ·), MulZeroClass.mul_zero, MulZeroClass.zero_mul,
      fun x y z ↦ mul_add x y z,
      fun ha ↦ mulRight_bijective₀ _ ha, fun ha ↦ mulLeft_bijective₀ _ ha⟩ :=
  rfl

@[simp, grind =]
theorem ofField_mul {F : Type*} [Field F] (x y : F) : (ofField F).mul x y = x * y :=
  rfl

@[simp, grind =]
theorem ofField_rightDiv {F : Type*} [Field F] (x y : F) : (ofField F).rightDiv x y = x / y := by
  by_cases hy : y = 0
  · subst hy
    simp
  · rw [(ofField F).rightDiv_eq_iff hy, ofField_mul, div_mul_cancel₀ x hy]

/-- The **Frobenius twist** left pre-quasifield on a finite field `F` of characteristic `2`,
equipped with multiplication `mul x y = x * y ^ 2`. -/
@[expose]
def frobeniusTwist (F : Type*) [Field F] [CharP F 2] [Finite F] : LeftPreQuasifield F where
  mul x y := x * y ^ 2
  mul_zero x := by simp
  zero_mul x := by simp
  left_distrib x y z := by
    simp only [← frobenius_def (R := F) (p := 2)]
    rw [map_add, mul_add]
  bijective_mul_right := fun {a} ha ↦ mulRight_bijective₀ (a ^ 2) (pow_ne_zero 2 ha)
  bijective_mul_left := fun {a} ha ↦
    (mulLeft_bijective₀ a ha).comp (frobenius_inj F 2).bijective_of_finite

/-- Definitional formula for `LeftPreQuasifield.frobeniusTwist`. -/
theorem frobeniusTwist_def (F : Type*) [Field F] [CharP F 2] [Finite F] :
    (frobeniusTwist F).mul = fun x y ↦ x * y ^ 2 :=
  rfl

@[simp, grind =]
theorem frobeniusTwist_mul {F : Type*} [Field F] [CharP F 2] [Finite F] (x y : F) :
    (frobeniusTwist F).mul x y = x * y ^ 2 :=
  rfl

@[simp, grind =]
theorem frobeniusTwist_rightDiv {F : Type*} [Field F] [CharP F 2] [Finite F] (x y : F) :
    (frobeniusTwist F).rightDiv x y = x / y ^ 2 := by
  by_cases hy : y = 0
  · subst hy
    simp
  · rw [(frobeniusTwist F).rightDiv_eq_iff hy, frobeniusTwist_mul,
      div_mul_cancel₀ x (pow_ne_zero 2 hy)]

/-- On `GaloisField 2 3` (of order `8`), the Frobenius twist multiplication `x * y ^ 2` is
genuinely non-associative, witnessing that a left pre-quasifield need not be a field. -/
theorem exists_non_assoc_frobeniusTwist :
    ∃ x y z : GaloisField 2 3,
      (frobeniusTwist (GaloisField 2 3)).mul
          ((frobeniusTwist (GaloisField 2 3)).mul x y) z ≠
        (frobeniusTwist (GaloisField 2 3)).mul x
          ((frobeniusTwist (GaloisField 2 3)).mul y z) := by
  classical
  have hcard : Nat.card (GaloisField 2 3) = 8 := by
    simpa using GaloisField.card 2 3 (by decide)
  have hex : ∃ z : GaloisField 2 3, z ≠ 0 ∧ z ≠ 1 := by
    by_contra h
    push Not at h
    have : Fintype (GaloisField 2 3) := Fintype.ofFinite _
    have hsub : (Finset.univ : Finset (GaloisField 2 3)) ⊆ {0, 1} := by
      intro z _
      rcases em (z = 0) with rfl | hz0
      · simp
      · simp [h z hz0]
    have hle : Fintype.card (GaloisField 2 3) ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Fintype.card_eq_nat_card, hcard] at hle
    omega
  obtain ⟨z, hz0, hz1⟩ := hex
  refine ⟨1, 1, z, ?_⟩
  simp only [frobeniusTwist_mul, one_pow, mul_one, one_mul]
  intro heq
  have hsq : z ^ 2 = z := by
    apply frobenius_inj (GaloisField 2 3) 2
    change (z ^ 2) ^ 2 = z ^ 2
    exact heq.symm
  have hmul : z * (z - 1) = 0 := by
    rw [_root_.mul_sub, mul_one, ← sq, hsq, sub_self]
  rcases mul_eq_zero.mp hmul with rfl | hsub
  · exact hz0 rfl
  · exact hz1 (sub_eq_zero.mp hsub)

/-- Non-degeneracy witness for right division on the non-associative left pre-quasifield
`frobeniusTwist (GaloisField 2 3)`. -/
theorem exists_rightDiv_ne_zero :
    ∃ x y : GaloisField 2 3, (frobeniusTwist (GaloisField 2 3)).rightDiv x y ≠ 0 :=
  (frobeniusTwist (GaloisField 2 3)).exists_rightDiv_ne_zero_of_nontrivial

/-- Concrete spread-geometry witness on the non-associative left pre-quasifield
`frobeniusTwist (GaloisField 2 3)`: `spreadInfty` and `spreadLine 1` both have `ZMod 2`-finrank
equal to `3`, are complementary in `GaloisField 2 3 × GaloisField 2 3`, and `spreadLine 0` is
disjoint from `spreadLine 1`. -/
theorem exists_spread_witness_frobeniusTwist :
    Module.finrank (ZMod 2) (spreadInfty 2 (GaloisField 2 3)) = 3 ∧
      Module.finrank (ZMod 2)
        ((frobeniusTwist (GaloisField 2 3)).spreadLine (p := 2) 1) = 3 ∧
      IsCompl (spreadInfty 2 (GaloisField 2 3))
        ((frobeniusTwist (GaloisField 2 3)).spreadLine (p := 2) 1) ∧
      Disjoint ((frobeniusTwist (GaloisField 2 3)).spreadLine (p := 2) 0)
        ((frobeniusTwist (GaloisField 2 3)).spreadLine (p := 2) 1) := by
  have hdim : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    GaloisField.finrank 2 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [finrank_spreadInfty, hdim]
  · rw [finrank_spreadLine, hdim]
  · exact (frobeniusTwist (GaloisField 2 3)).isCompl_spreadInfty_spreadLine 1
  · exact (frobeniusTwist (GaloisField 2 3)).disjoint_spreadLine
      (zero_ne_one : (0 : GaloisField 2 3) ≠ 1)

end Models

end LeftPreQuasifield

end PaperLib
