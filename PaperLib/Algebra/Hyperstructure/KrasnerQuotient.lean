module

public import PaperLib.Algebra.Hyperstructure.CosetQuotient
public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import PaperLib.Algebra.Hyperstructure.OrbitHypergroup
public import Mathlib.Algebra.Field.Rat

import Mathlib.Algebra.Ring.Int.Units

/-!
# Krasner Quotient Hyperrings, Sign Quotients `ℤ / ℤˣ ≃ ℕ`, and Two-Element Hyperfields

This module completes Krasner's multiplicative quotient theory on `KrasnerQuotient N` and develops
its canonical concrete realizations on the integers `ℤ` and fields `F` (including `ℚ`):

1. **Quotient Krasner hyperrings, hyperfields, and quotient morphisms**:
   `KrasnerHyperring (KrasnerQuotient N)` for any normal-coset unit subgroup `N ≤ Aˣ` of a ring
   `A`, `CommKrasnerHyperring (KrasnerQuotient N)` over commutative rings, and constructive
   `KrasnerHyperfield (KrasnerQuotient N)` over fields, together with the surjective unital
   inclusion homomorphism `KrasnerQuotient.mkInclHom N` from `DiscreteHyper A` and the
   trivial-coset isomorphism `KrasnerQuotient.botKrasnerEquiv A`.
2. **Commutative-ring bridge to automorphism-orbit canonical hypergroups**:
   equivalence `krasnerOrbitRel_iff_orbitRel` between Krasner's right unit-orbit relation and the
   left `MulAction.orbitRel N B` on a commutative ring `B`, inducing the additive isomorphism
   `KrasnerQuotient.orbitHypergroupEquiv N` onto `MulAction.orbitRel.Quotient N B`.
3. **Sign-quotient Krasner hyperring `ℤ / ℤˣ ≃ NatSignHyper`**:
   explicit coset and distributivity identities in `KrasnerQuotient (⊤ : Subgroup ℤˣ)`
   (`1 + 1 = {mk ⊤ 2, 0}`, `3 * (1 + 1) = {mk ⊤ 6, 0} = 3 + 3`, non-lifting of `mkInclHom ⊤`
   to a good `KrasnerHom`), the Krasner hyperring isomorphism `krasnerQuotientIntTopEquivNat` onto
   `NatSignHyper`, and the resulting `CommKrasnerHyperring NatSignHyper` instance.
4. **Krasner's two-element quotient hyperfield `F / Fˣ` and `ℚ / ℚˣ`**:
   exhaustion `KrasnerQuotient.eq_zero_or_eq_one_of_top` (`q = 0 ∨ q = 1` for every element of
   `KrasnerQuotient (⊤ : Subgroup Fˣ)` over any field `F`), the multivalued sum `1 + 1 = {0, 1}`
   whenever `(1 : F) + 1 ≠ 0` (`KrasnerQuotient.hadd_one_one_top_of_two_ne_zero`, specialized to
   `CharZero` and `ℚ`), and nontrivial witnesses across `CommKrasnerHyperring`,
   `KrasnerHyperfield`, `KrasnerInclHom`, and `KrasnerEquiv`.

## Main declarations
- `KrasnerQuotient.instKrasnerHyperring`, `KrasnerQuotient.instCommKrasnerHyperring`,
  `KrasnerQuotient.instKrasnerHyperfield`: Krasner hyperring, commutative hyperring, and hyperfield
  instances on `KrasnerQuotient N`.
- `KrasnerQuotient.mkInclHom`, `KrasnerQuotient.botKrasnerEquiv`: canonical surjective Krasner
  inclusion homomorphism from `DiscreteHyper A` and Krasner isomorphism at `N = ⊥`.
- `krasnerOrbitRel_iff_orbitRel`, `KrasnerQuotient.orbitHypergroupEquiv`: identification of
  `KrasnerQuotient N` with `MulAction.orbitRel.Quotient N B` over a commutative ring `B`.
- `exists_nontrivial_krasnerOrbitRel_ne`, `krasnerQuotientIntTop_hadd_one_one`,
  `not_exists_krasnerHom_mk_intTop`, `krasnerQuotientIntTop_mul_three_hadd_one_one`,
  `krasnerQuotientIntTop_hadd_three_three`, `krasnerQuotientIntTopEquivNat`,
  `NatSignHyper.instCommKrasnerHyperring`: sign-quotient hyperring `ℤ / ℤˣ ≃ NatSignHyper`
  and induced `CommKrasnerHyperring` structure on `NatSignHyper`.
- `KrasnerQuotient.eq_zero_or_eq_one_of_top`, `KrasnerQuotient.hadd_one_one_top_of_two_ne_zero`,
  `KrasnerQuotient.hadd_one_one_top_of_charZero`, `krasnerQuotientRatTop_hadd_one_one`: Krasner's
  two-element quotient hyperfield `F / Fˣ` and its rational specialization `ℚ / ℚˣ`.
- `exists_multivalued_commKrasnerHyperring`, `exists_multivalued_krasnerHyperfield`,
  `exists_krasnerInclHom_not_good`, `exists_krasnerEquiv`, `exists_not_krasnerEquiv`: nontrivial
  multivalued, morphism-separation, and equivalence witnesses.
-/

@[expose] public section

/-! ### Section 1: Krasner Quotient Hyperrings, Hyperfields, and Quotient Morphisms -/

namespace KrasnerQuotient

section RingQuotient
variable {A : Type*} [Ring A]

/-- For any associative unital ring `A` and any unit subgroup `N : Subgroup Aˣ` satisfying
`IsNormalUnitSubgroup N`, `KrasnerQuotient N` forms a unital `KrasnerHyperring`. -/
instance instKrasnerHyperring (N : Subgroup Aˣ) [IsNormalUnitSubgroup N] :
    KrasnerHyperring (KrasnerQuotient N) where
  mul_hadd := mul_hadd N
  hadd_mul := hadd_mul N

/-- Canonical surjective Krasner inclusion homomorphism from `DiscreteHyper A` onto
`KrasnerQuotient N` for a normal-coset unit subgroup `N ≤ Aˣ`. -/
def mkInclHom (N : Subgroup Aˣ) [IsNormalUnitSubgroup N] :
    KrasnerInclHom (DiscreteHyper A) (KrasnerQuotient N) where
  toHypergroupInclHom := mkAddInclHom N
  map_mul' x y := (mk_mul N x.val y.val).symm

/-- Definitional unfolding of `KrasnerQuotient.mkInclHom`. -/
lemma mkInclHom_def (N : Subgroup Aˣ) [IsNormalUnitSubgroup N] :
    mkInclHom N = ⟨mkAddInclHom N, fun x y ↦ (mk_mul N x.val y.val).symm⟩ := rfl

/-- Evaluation of `KrasnerQuotient.mkInclHom N` on a wrapped element. -/
@[simp, grind =] theorem mkInclHom_apply (N : Subgroup Aˣ) [IsNormalUnitSubgroup N]
    (x : DiscreteHyper A) : mkInclHom N x = mk N x.val := rfl

/-- The canonical Krasner inclusion homomorphism `KrasnerQuotient.mkInclHom N` preserves `1`. -/
theorem mkInclHom_one (N : Subgroup Aˣ) [IsNormalUnitSubgroup N] :
    mkInclHom N (1 : DiscreteHyper A) = 1 := rfl

/-- The canonical Krasner inclusion homomorphism `KrasnerQuotient.mkInclHom N` is surjective. -/
theorem mkInclHom_surjective (N : Subgroup Aˣ) [IsNormalUnitSubgroup N] :
    Function.Surjective (mkInclHom N) :=
  mkAddInclHom_surjective N

end RingQuotient

/-- At the trivial unit subgroup `⊥ : Subgroup Aˣ` of any ring `A`, `KrasnerQuotient ⊥` is
canonically isomorphic as a Krasner hyperring to `DiscreteHyper A`. -/
def botKrasnerEquiv (A : Type*) [Ring A] :
    KrasnerEquiv (KrasnerQuotient (⊥ : Subgroup Aˣ)) (DiscreteHyper A) where
  toHypergroupEquiv := botHypergroupEquiv.symm
  map_mul' := KrasnerQuotient.ind₂ fun x y ↦ by
    rw [mk_mul]
    change botHypergroupEquiv.symm (mk ⊥ (x * y)) =
      botHypergroupEquiv.symm (mk ⊥ x) * botHypergroupEquiv.symm (mk ⊥ y)
    simp only [botHypergroupEquiv_symm_mk, DiscreteHyper.mk_mul]

/-- Forward evaluation of `KrasnerQuotient.botKrasnerEquiv A` on a coset class. -/
@[simp, grind =] theorem botKrasnerEquiv_mk {A : Type*} [Ring A] (x : A) :
    botKrasnerEquiv A (mk (⊥ : Subgroup Aˣ) x) = ⟨x⟩ := rfl

/-- Inverse evaluation of `KrasnerQuotient.botKrasnerEquiv A` on a wrapped element. -/
@[simp, grind =] theorem botKrasnerEquiv_symm_apply {A : Type*} [Ring A] (x : DiscreteHyper A) :
    (botKrasnerEquiv A).symm x = mk (⊥ : Subgroup Aˣ) x.val := rfl

/-- Over any commutative ring `B`, `KrasnerQuotient N` forms a `CommKrasnerHyperring` for every
unit subgroup `N : Subgroup Bˣ`. -/
instance instCommKrasnerHyperring {B : Type*} [CommRing B] (N : Subgroup Bˣ) :
    CommKrasnerHyperring (KrasnerQuotient N) :=
  { instKrasnerHyperring N, instCommMonoidWithZero N with }

/-- Over any field `F`, `KrasnerQuotient N` forms a constructive `KrasnerHyperfield` for every
unit subgroup `N : Subgroup Fˣ`. -/
instance instKrasnerHyperfield {F : Type*} [Field F] (N : Subgroup Fˣ) :
    KrasnerHyperfield (KrasnerQuotient N) :=
  { instCommKrasnerHyperring N, instCommGroupWithZero N with }

end KrasnerQuotient

/-! ### Section 2: Commutative-Ring Bridge to Automorphism-Orbit Canonical Hypergroups -/

section OrbitBridge
open scoped MulAction
variable {B : Type*} [CommRing B] (N : Subgroup Bˣ)

/-- Over a commutative ring `B`, Krasner's right `N`-orbit relation `krasnerOrbitRel N x y`
(`∃ u ∈ N, y = x * u`) coincides with the left `N`-action orbit relation
`(MulAction.orbitRel N B) x y` (`∃ u : N, u • y = x`). -/
theorem krasnerOrbitRel_iff_orbitRel (x y : B) :
    krasnerOrbitRel N x y ↔ (MulAction.orbitRel N B) x y := by
  rw [krasnerOrbitRel_iff, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨u⁻¹, N.inv_mem hu⟩, ?_⟩
    change ((u⁻¹ : Bˣ) : B) * (x * (u : B)) = x
    rw [mul_comm x (u : B), ← mul_assoc, Units.inv_mul, one_mul]
  · rintro ⟨⟨u, hu⟩, hux⟩
    refine ⟨u⁻¹, N.inv_mem hu, ?_⟩
    have hx : ((u : Bˣ) : B) * y = x := hux
    calc
      y = ((u⁻¹ : Bˣ) : B) * (((u : Bˣ) : B) * y) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = x * ((u⁻¹ : Bˣ) : B) := by rw [hx, mul_comm]

/-- Over a commutative ring `B`, the identity map on `B` descends to a canonical hypergroup
isomorphism `KrasnerQuotient N ≃ MulAction.orbitRel.Quotient N B`. -/
def KrasnerQuotient.orbitHypergroupEquiv :
    HypergroupEquiv (KrasnerQuotient N) (MulAction.orbitRel.Quotient N B) where
  toFun := Quotient.lift (MulAction.orbitQuotientMk N) fun x y hxy ↦
    Quotient.sound ((krasnerOrbitRel_iff_orbitRel N x y).mp hxy)
  invFun := Quotient.lift (KrasnerQuotient.mk N) fun x y hxy ↦
    Quotient.sound ((krasnerOrbitRel_iff_orbitRel N x y).mpr hxy)
  left_inv := KrasnerQuotient.ind fun a ↦ rfl
  right_inv q := by obtain ⟨x, rfl⟩ := MulAction.orbitQuotientMk_surjective N q; rfl
  map_zero' := rfl
  image_hadd' := KrasnerQuotient.ind₂ fun x y ↦ by
    let f : KrasnerQuotient N → MulAction.orbitRel.Quotient N B :=
      Quotient.lift (MulAction.orbitQuotientMk N) fun a b hab ↦
        Quotient.sound ((krasnerOrbitRel_iff_orbitRel N a b).mp hab)
    have hf : ∀ z : B, f (KrasnerQuotient.mk N z) = MulAction.orbitQuotientMk N z := fun z ↦ rfl
    change f '' HyperAdd.hadd (KrasnerQuotient.mk N x) (KrasnerQuotient.mk N y) =
      HyperAdd.hadd (f (KrasnerQuotient.mk N x)) (f (KrasnerQuotient.mk N y))
    rw [hf, hf]
    ext q; obtain ⟨z, rfl⟩ := MulAction.orbitQuotientMk_surjective N q
    simp only [Set.mem_image, MulAction.mem_hadd_orbitQuotientMk_iff]; constructor
    · rintro ⟨q₀, hq₀, hqz⟩; revert hq₀ hqz
      refine KrasnerQuotient.ind (fun w hw hwz ↦ ?_) q₀
      rw [hf] at hwz
      rcases KrasnerQuotient.mem_hadd_mk_iff.mp hw with ⟨u, hu, v, hv, rfl⟩
      rcases MulAction.orbitQuotientMk_eq_iff.mp hwz.symm with ⟨⟨r, hr⟩, hrz⟩
      refine ⟨⟨r * u, N.mul_mem hr hu⟩, ⟨r * v, N.mul_mem hr hv⟩, ?_⟩
      have hrz' : (r : B) * (x * (u : B) + y * (v : B)) = z := hrz
      calc
        z = (r : B) * (x * (u : B) + y * (v : B)) := hrz'.symm
        _ = ((r : B) * (u : B)) * x + ((r : B) * (v : B)) * y := by
          rw [mul_add, mul_comm x (u : B), mul_comm y (v : B), mul_assoc, mul_assoc]
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, rfl⟩
      refine ⟨KrasnerQuotient.mk N (x * (u : B) + y * (v : B)),
        KrasnerQuotient.mem_hadd_mk_iff.mpr ⟨u, hu, v, hv, rfl⟩, ?_⟩
      rw [hf]; congr 1
      change x * (u : B) + y * (v : B) = (u : B) * x + (v : B) * y
      rw [mul_comm x (u : B), mul_comm y (v : B)]

/-- Forward evaluation of `KrasnerQuotient.orbitHypergroupEquiv N` on a coset class. -/
@[simp, grind =] theorem KrasnerQuotient.orbitHypergroupEquiv_mk (x : B) :
    KrasnerQuotient.orbitHypergroupEquiv N (KrasnerQuotient.mk N x) =
      MulAction.orbitQuotientMk N x := rfl

/-- Inverse evaluation of `KrasnerQuotient.orbitHypergroupEquiv N` on a left orbit class. -/
@[simp, grind =] theorem KrasnerQuotient.orbitHypergroupEquiv_symm_mk (x : B) :
    (KrasnerQuotient.orbitHypergroupEquiv N).symm (MulAction.orbitQuotientMk N x) =
      KrasnerQuotient.mk N x := rfl

end OrbitBridge

/-! ### Section 3: Sign-Quotient Krasner Hyperring `ℤ / ℤˣ ≃ NatSignHyper` -/

section IntSignQuotient

/-- Non-degeneracy of `krasnerOrbitRel`: on the nontrivial ring `ℤ`, the distinct elements `1` and
`-1` lie in the same `(⊤ : Subgroup ℤˣ)`-orbit (`-1 = 1 * (-1)`). -/
theorem exists_nontrivial_krasnerOrbitRel_ne :
    ∃ (A : Type) (hRing : Ring A),
      Nontrivial A ∧ ∃ (N : @Subgroup Aˣ (@Units.instGroup A hRing.toMonoid)) (x y : A),
        x ≠ y ∧ @krasnerOrbitRel A hRing N x y :=
  ⟨ℤ, inferInstance, inferInstance, ⊤, 1, -1, by decide,
    ⟨-1, Subgroup.mem_top (-1 : ℤˣ), by simp⟩⟩

/-- Two integers represent the same coset in `KrasnerQuotient (⊤ : Subgroup ℤˣ)` if and only if
their `Int.natAbs` values coincide. -/
theorem krasnerQuotientIntTop_mk_eq_iff_natAbs_eq {x y : ℤ} :
    KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) x = KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) y ↔
      x.natAbs = y.natAbs := by
  rw [KrasnerQuotient.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, -, rfl⟩
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  · intro h
    rcases Int.natAbs_eq_natAbs_iff.mp h with rfl | rfl
    · exact ⟨1, Subgroup.mem_top 1, by simp⟩
    · exact ⟨-1, Subgroup.mem_top (-1), by simp⟩

/-- In `KrasnerQuotient (⊤ : Subgroup ℤˣ)`, the class of `2` is nonzero. -/
theorem krasnerQuotientIntTop_mk_two_ne_zero :
    KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) 2 ≠ 0 := by
  rw [Ne, KrasnerQuotient.mk_eq_zero_iff]; decide

/-- In `KrasnerQuotient (⊤ : Subgroup ℤˣ)`, `1 + 1 = {mk ⊤ 2, 0}`. -/
theorem krasnerQuotientIntTop_hadd_one_one :
    HyperAdd.hadd (1 : KrasnerQuotient (⊤ : Subgroup ℤˣ)) 1 =
      {KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) 2, 0} := by
  ext q; refine KrasnerQuotient.ind (fun z ↦ ?_) q
  rw [← KrasnerQuotient.mk_one (⊤ : Subgroup ℤˣ), KrasnerQuotient.mem_hadd_mk_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, KrasnerQuotient.mk_eq_zero_iff,
    krasnerQuotientIntTop_mk_eq_iff_natAbs_eq]
  constructor
  · rintro ⟨u, -, v, -, rfl⟩
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> decide
  · rintro (hz | rfl)
    · rcases Int.natAbs_eq_natAbs_iff.mp hz with rfl | rfl
      · exact ⟨1, Subgroup.mem_top 1, 1, Subgroup.mem_top 1, by decide⟩
      · exact ⟨-1, Subgroup.mem_top (-1), -1, Subgroup.mem_top (-1), by decide⟩
    · exact ⟨1, Subgroup.mem_top 1, -1, Subgroup.mem_top (-1), by decide⟩

/-- In `KrasnerQuotient (⊤ : Subgroup ℤˣ)`, the binary sum `1 + 1` has at least two distinct
elements (`mk ⊤ 2` and `0`). -/
theorem nontrivial_krasnerQuotientIntTop_hadd_one_one :
    (HyperAdd.hadd (1 : KrasnerQuotient (⊤ : Subgroup ℤˣ)) 1).Nontrivial := by
  rw [krasnerQuotientIntTop_hadd_one_one]
  exact ⟨KrasnerQuotient.mk ⊤ 2, by simp, 0, by simp, krasnerQuotientIntTop_mk_two_ne_zero⟩

/-- In `KrasnerQuotient (⊤ : Subgroup ℤˣ)`, `1 + 1` is not a singleton `{q}`. -/
theorem krasnerQuotientIntTop_hadd_one_one_ne_singleton
    (q : KrasnerQuotient (⊤ : Subgroup ℤˣ)) :
    HyperAdd.hadd (1 : KrasnerQuotient (⊤ : Subgroup ℤˣ)) 1 ≠ {q} := fun h ↦ by
  obtain ⟨a, ha, b, hb, hab⟩ := nontrivial_krasnerQuotientIntTop_hadd_one_one
  rw [h, Set.mem_singleton_iff] at ha hb
  exact hab (ha.trans hb.symm)

/-- The canonical Krasner inclusion homomorphism onto `KrasnerQuotient (⊤ : Subgroup ℤˣ)`
does not lift to a good `KrasnerHom`, since `φ '' (1 + 1) = {mk ⊤ 2} ≠ {mk ⊤ 2, 0}`. -/
theorem not_exists_krasnerHom_mk_intTop :
    ¬ ∃ φ : KrasnerHom (DiscreteHyper ℤ) (KrasnerQuotient (⊤ : Subgroup ℤˣ)),
      ∀ x : DiscreteHyper ℤ, φ x = KrasnerQuotient.mkInclHom (⊤ : Subgroup ℤˣ) x := by
  rintro ⟨φ, hφ⟩
  have himg := φ.image_hadd 1 1
  have h11 : HyperAdd.hadd (1 : DiscreteHyper ℤ) 1 = {⟨2⟩} := rfl
  rw [h11, Set.image_singleton, hφ ⟨2⟩, hφ 1] at himg
  simp only [KrasnerQuotient.mkInclHom_apply, DiscreteHyper.val_one,
    KrasnerQuotient.mk_one] at himg
  exact krasnerQuotientIntTop_hadd_one_one_ne_singleton
    (KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) 2) himg.symm

/-- In `KrasnerQuotient (⊤ : Subgroup ℤˣ)`, the class of `6` is nonzero. -/
theorem krasnerQuotientIntTop_mk_six_ne_zero :
    KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) 6 ≠ 0 := by
  rw [Ne, KrasnerQuotient.mk_eq_zero_iff]; decide

/-- Multivalued left distributivity in `ℤ / ℤˣ`: `mk ⊤ 3 * (1 + 1) = {mk ⊤ 6, 0}`. -/
theorem krasnerQuotientIntTop_mul_three_hadd_one_one :
    (KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) 3 * ·) ''
      HyperAdd.hadd (1 : KrasnerQuotient (⊤ : Subgroup ℤˣ)) 1 =
      {KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) 6, 0} := by
  rw [krasnerQuotientIntTop_hadd_one_one, Set.image_pair, KrasnerQuotient.mk_mul, mul_zero]
  rfl

/-- Explicit binary hypersum `mk ⊤ 3 + mk ⊤ 3 = {mk ⊤ 6, 0}` in `ℤ / ℤˣ`. -/
theorem krasnerQuotientIntTop_hadd_three_three :
    HyperAdd.hadd (KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) 3)
      (KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) 3) =
      {KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) 6, 0} := by
  have h := KrasnerQuotient.mul_hadd (⊤ : Subgroup ℤˣ)
    (KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) 3) 1 1
  rwa [mul_one, krasnerQuotientIntTop_mul_three_hadd_one_one, eq_comm] at h

/-- Krasner hyperring isomorphism `KrasnerQuotient (⊤ : Subgroup ℤˣ) ≃ NatSignHyper` sending
`mk ⊤ z` to `⟨z.natAbs⟩` and mapping `x : NatSignHyper` to `mk ⊤ (x.val : ℤ)`. -/
def krasnerQuotientIntTopEquivNat :
    KrasnerEquiv (KrasnerQuotient (⊤ : Subgroup ℤˣ)) NatSignHyper where
  toEquiv :=
    { toFun := Quotient.lift (fun z : ℤ ↦ (⟨z.natAbs⟩ : NatSignHyper)) fun x y hxy ↦
        NatSignHyper.ext
          (krasnerQuotientIntTop_mk_eq_iff_natAbs_eq.mp (Quotient.sound hxy))
      invFun := fun x ↦ KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) (x.val : ℤ)
      left_inv := KrasnerQuotient.ind fun z ↦
        krasnerQuotientIntTop_mk_eq_iff_natAbs_eq.mpr (Int.natAbs_natCast z.natAbs)
      right_inv := fun x ↦ NatSignHyper.ext (Int.natAbs_natCast x.val) }
  map_zero' := rfl
  image_hadd' := KrasnerQuotient.ind₂ fun z₁ z₂ ↦ by
    let f : KrasnerQuotient (⊤ : Subgroup ℤˣ) → NatSignHyper :=
      Quotient.lift (fun z : ℤ ↦ (⟨z.natAbs⟩ : NatSignHyper)) fun x y hxy ↦
        NatSignHyper.ext
          (krasnerQuotientIntTop_mk_eq_iff_natAbs_eq.mp (Quotient.sound hxy))
    have hf : ∀ z : ℤ, f (KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) z) = ⟨z.natAbs⟩ :=
      fun z ↦ rfl
    set m := z₁.natAbs
    set n := z₂.natAbs
    have hz₁ : KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) z₁ =
        KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) (m : ℤ) :=
      krasnerQuotientIntTop_mk_eq_iff_natAbs_eq.mpr (Int.natAbs_natCast m).symm
    have hz₂ : KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) z₂ =
        KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) (n : ℤ) :=
      krasnerQuotientIntTop_mk_eq_iff_natAbs_eq.mpr (Int.natAbs_natCast n).symm
    change f '' HyperAdd.hadd (KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) z₁)
        (KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) z₂) =
      HyperAdd.hadd (f (KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) z₁))
        (f (KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) z₂))
    rw [hz₁, hz₂, hf, hf]
    simp only [Int.natAbs_natCast, NatSignHyper.hadd_mk]
    ext ⟨k⟩
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, NatSignHyper.mk.injEq]
    constructor
    · rintro ⟨q, hq, hqk⟩; revert hq hqk
      refine KrasnerQuotient.ind (fun z hz hzk ↦ ?_) q
      rw [hf, NatSignHyper.mk.injEq] at hzk; subst hzk
      rcases KrasnerQuotient.mem_hadd_mk_iff.mp hz with ⟨u, -, v, -, rfl⟩
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;>
        simp only [Units.val_one, Units.val_neg, mul_one, mul_neg, Nat.dist] <;>
        omega
    · rintro (rfl | rfl)
      · refine ⟨KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) ((m + n : ℕ) : ℤ),
          KrasnerQuotient.mem_hadd_mk_iff.mpr
            ⟨1, Subgroup.mem_top 1, 1, Subgroup.mem_top 1, ?_⟩, ?_⟩
        · simp only [Units.val_one, mul_one, Nat.cast_add]
        · rw [hf]; exact congrArg NatSignHyper.mk (Int.natAbs_natCast (m + n))
      · refine ⟨KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) ((m : ℤ) - (n : ℤ)),
          KrasnerQuotient.mem_hadd_mk_iff.mpr
            ⟨1, Subgroup.mem_top 1, -1, Subgroup.mem_top (-1), ?_⟩, ?_⟩
        · simp only [Units.val_one, Units.val_neg, mul_one, mul_neg, sub_eq_add_neg]
        · rw [hf]; apply congrArg NatSignHyper.mk; rw [Nat.dist]; omega
  map_mul' := KrasnerQuotient.ind₂ fun x y ↦ by
    rw [KrasnerQuotient.mk_mul]
    exact NatSignHyper.ext (Int.natAbs_mul x y)

/-- Forward evaluation of `krasnerQuotientIntTopEquivNat` on a coset class. -/
@[simp, grind =] theorem krasnerQuotientIntTopEquivNat_mk (z : ℤ) :
    krasnerQuotientIntTopEquivNat (KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) z) =
      ⟨z.natAbs⟩ := rfl

/-- Inverse evaluation of `krasnerQuotientIntTopEquivNat` on `NatSignHyper`. -/
@[simp, grind =] theorem krasnerQuotientIntTopEquivNat_symm_apply (x : NatSignHyper) :
    krasnerQuotientIntTopEquivNat.symm x =
      KrasnerQuotient.mk (⊤ : Subgroup ℤˣ) (x.val : ℤ) := rfl

/-- `krasnerQuotientIntTopEquivNat` sends `1` to `1`. -/
theorem krasnerQuotientIntTopEquivNat_one :
    krasnerQuotientIntTopEquivNat 1 = 1 := rfl

namespace NatSignHyper

/-- Commutative unital Krasner hyperring structure on `NatSignHyper`, extending its
`AddCanonicalHypergroup` and `CommMonoidWithZero` instances via
`krasnerQuotientIntTopEquivNat`. -/
instance instCommKrasnerHyperring : CommKrasnerHyperring NatSignHyper where
  mul_hadd x y z := by
    let e := krasnerQuotientIntTopEquivNat
    calc
      (x * ·) '' HyperAdd.hadd y z
          = (x * ·) '' (e '' HyperAdd.hadd (e.symm y) (e.symm z)) := by
            rw [e.image_hadd, e.apply_symm_apply, e.apply_symm_apply]
      _ = e '' ((e.symm x * ·) '' HyperAdd.hadd (e.symm y) (e.symm z)) := by
            rw [Set.image_image, Set.image_image]
            refine Set.image_congr fun q hq ↦ ?_
            rw [e.map_mul, e.apply_symm_apply]
      _ = e '' HyperAdd.hadd (e.symm x * e.symm y) (e.symm x * e.symm z) := by
            rw [NonUnitalKrasnerHyperring.mul_hadd]
      _ = HyperAdd.hadd (x * y) (x * z) := by
            rw [e.image_hadd, e.map_mul, e.map_mul, e.apply_symm_apply, e.apply_symm_apply,
              e.apply_symm_apply]
  hadd_mul x y z := by
    let e := krasnerQuotientIntTopEquivNat
    calc
      (· * z) '' HyperAdd.hadd x y
          = (· * z) '' (e '' HyperAdd.hadd (e.symm x) (e.symm y)) := by
            rw [e.image_hadd, e.apply_symm_apply, e.apply_symm_apply]
      _ = e '' ((· * e.symm z) '' HyperAdd.hadd (e.symm x) (e.symm y)) := by
            rw [Set.image_image, Set.image_image]
            refine Set.image_congr fun q hq ↦ ?_
            rw [e.map_mul, e.apply_symm_apply]
      _ = e '' HyperAdd.hadd (e.symm x * e.symm z) (e.symm y * e.symm z) := by
            rw [NonUnitalKrasnerHyperring.hadd_mul]
      _ = HyperAdd.hadd (x * z) (y * z) := by
            rw [e.image_hadd, e.map_mul, e.map_mul, e.apply_symm_apply, e.apply_symm_apply,
              e.apply_symm_apply]

end NatSignHyper

end IntSignQuotient

/-! ### Section 4: Krasner's Two-Element Quotient Hyperfield `F / Fˣ` and `ℚ / ℚˣ` -/

namespace KrasnerQuotient

section FieldTopQuotient
variable {F : Type*} [Field F]

/-- Every nonzero element `x : F` projects to `1` in `KrasnerQuotient (⊤ : Subgroup Fˣ)`. -/
theorem mk_top_eq_one_of_ne_zero {x : F} (hx : x ≠ 0) :
    mk (⊤ : Subgroup Fˣ) x = 1 := by
  rw [← mk_one (⊤ : Subgroup Fˣ), eq_comm, mk_eq_mk_iff]
  exact ⟨Units.mk0 x hx, Subgroup.mem_top (Units.mk0 x hx), (one_mul x).symm⟩

/-- Over any field `F`, every element of `KrasnerQuotient (⊤ : Subgroup Fˣ)` is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_top (q : KrasnerQuotient (⊤ : Subgroup Fˣ)) :
    q = 0 ∨ q = 1 := by
  refine KrasnerQuotient.ind (fun x ↦ ?_) q
  by_cases hx : x = 0
  · exact .inl (hx ▸ mk_zero (⊤ : Subgroup Fˣ))
  · exact .inr (mk_top_eq_one_of_ne_zero hx)

/-- Over any field `F`, the carrier of `KrasnerQuotient (⊤ : Subgroup Fˣ)` is `{0, 1}`. -/
theorem univ_top_eq_pair :
    (Set.univ : Set (KrasnerQuotient (⊤ : Subgroup Fˣ))) = {0, 1} := by
  ext q; simp [eq_zero_or_eq_one_of_top q]

/-- Over any field `F`, negation on `KrasnerQuotient (⊤ : Subgroup Fˣ)` is the identity. -/
@[simp, grind =] theorem neg_top_eq_self (q : KrasnerQuotient (⊤ : Subgroup Fˣ)) : -q = q := by
  rcases eq_zero_or_eq_one_of_top q with rfl | rfl
  · exact Polygroup.neg_zero
  · rw [← mk_one (⊤ : Subgroup Fˣ), neg_mk]
    exact mk_top_eq_one_of_ne_zero (neg_ne_zero.mpr one_ne_zero)

/-- Over any field `F` with `(1 : F) + 1 ≠ 0`, the binary sum `1 + 1` in Krasner's two-element
quotient hyperfield `KrasnerQuotient (⊤ : Subgroup Fˣ)` equals `{0, 1}`. -/
theorem hadd_one_one_top_of_two_ne_zero (h2 : (1 : F) + 1 ≠ 0) :
    HyperAdd.hadd (1 : KrasnerQuotient (⊤ : Subgroup Fˣ)) 1 = {0, 1} := by
  refine Set.Subset.antisymm (fun q hq ↦ by simpa using eq_zero_or_eq_one_of_top q) ?_
  rintro q (rfl | rfl)
  · have hneg : -(1 : KrasnerQuotient (⊤ : Subgroup Fˣ)) = 1 := neg_top_eq_self 1
    simpa only [hneg] using Polygroup.zero_mem_hadd_neg (1 : KrasnerQuotient (⊤ : Subgroup Fˣ))
  · have hmem : mk (⊤ : Subgroup Fˣ) ((1 : F) + 1) ∈
        HyperAdd.hadd (mk (⊤ : Subgroup Fˣ) 1) (mk (⊤ : Subgroup Fˣ) 1) :=
      mk_add_mem_hadd (⊤ : Subgroup Fˣ) 1 1
    rwa [mk_top_eq_one_of_ne_zero h2, mk_one] at hmem

/-- Over any characteristic-zero field `F`, `1 + 1 = {0, 1}` in
`KrasnerQuotient (⊤ : Subgroup Fˣ)`. -/
theorem hadd_one_one_top_of_charZero [CharZero F] :
    HyperAdd.hadd (1 : KrasnerQuotient (⊤ : Subgroup Fˣ)) 1 = {0, 1} :=
  hadd_one_one_top_of_two_ne_zero (by simp [one_add_one_eq_two])

end FieldTopQuotient

end KrasnerQuotient

section RatQuotientHyperfield

/-- In Krasner's rational quotient hyperfield `ℚ / ℚˣ`, `0 ≠ 1`. -/
theorem krasnerQuotientRatTop_zero_ne_one :
    (0 : KrasnerQuotient (⊤ : Subgroup ℚˣ)) ≠ 1 := zero_ne_one

/-- In Krasner's rational quotient hyperfield `ℚ / ℚˣ`, `1 + 1 = {0, 1}`. -/
theorem krasnerQuotientRatTop_hadd_one_one :
    HyperAdd.hadd (1 : KrasnerQuotient (⊤ : Subgroup ℚˣ)) 1 = {0, 1} :=
  KrasnerQuotient.hadd_one_one_top_of_charZero

/-- Genuine multivaluedness of `1 + 1` in Krasner's quotient hyperfield `ℚ / ℚˣ`. -/
theorem nontrivial_krasnerQuotientRatTop_hadd_one_one :
    (HyperAdd.hadd (1 : KrasnerQuotient (⊤ : Subgroup ℚˣ)) 1).Nontrivial := by
  rw [krasnerQuotientRatTop_hadd_one_one]
  exact ⟨0, by simp, 1, by simp, krasnerQuotientRatTop_zero_ne_one⟩

end RatQuotientHyperfield

/-! ### Section 5: Nontrivial Multivalued, Separation, and Equivalence Witnesses -/

section Witnesses

/-- Nontrivial genuinely multivalued `CommKrasnerHyperring` witness (`NatSignHyper`, where
`1 + 1 = {⟨2⟩, 0}`). -/
theorem exists_multivalued_commKrasnerHyperring :
    ∃ (R : Type) (hR : CommKrasnerHyperring R),
      Nontrivial R ∧ ∃ x y : R, (@HyperAdd.hadd R hR.toHyperAdd x y).Nontrivial :=
  ⟨NatSignHyper, inferInstance, inferInstance, 1, 1, NatSignHyper.nontrivial_hadd_one_one⟩

/-- Nontrivial genuinely multivalued `KrasnerHyperfield` witness (`ℚ / ℚˣ`, where
`1 + 1 = {0, 1}`). -/
theorem exists_multivalued_krasnerHyperfield :
    ∃ (K : Type) (hK : KrasnerHyperfield K),
      Nontrivial K ∧ ∃ x y : K, (@HyperAdd.hadd K hK.toHyperAdd x y).Nontrivial :=
  ⟨KrasnerQuotient (⊤ : Subgroup ℚˣ), inferInstance, inferInstance, 1, 1,
    nontrivial_krasnerQuotientRatTop_hadd_one_one⟩

/-- Nontrivial separation witness between `KrasnerInclHom` and `KrasnerHom`: there exist two
nontrivial commutative Krasner hyperrings and a surjective unital `KrasnerInclHom` between them
that does not arise from any good `KrasnerHom`. -/
theorem exists_krasnerInclHom_not_good :
    ∃ (R S : Type) (hR : CommKrasnerHyperring R) (hS : CommKrasnerHyperring S)
      (f : @KrasnerInclHom R S hR.toHyperAdd hR.toZero hR.toMul
        hS.toHyperAdd hS.toZero hS.toMul),
      Nontrivial R ∧ Nontrivial S ∧ f hR.one = hS.one ∧ Function.Surjective f ∧
        ¬ ∃ φ : @KrasnerHom R S hR.toHyperAdd hR.toZero hR.toMul
            hS.toHyperAdd hS.toZero hS.toMul,
          ∀ x : R, φ x = f x :=
  ⟨DiscreteHyper ℤ, KrasnerQuotient (⊤ : Subgroup ℤˣ), inferInstance, inferInstance,
    KrasnerQuotient.mkInclHom (⊤ : Subgroup ℤˣ), inferInstance, inferInstance, rfl,
    KrasnerQuotient.mkInclHom_surjective (⊤ : Subgroup ℤˣ),
    not_exists_krasnerHom_mk_intTop⟩

/-- Nontrivial `KrasnerEquiv` witness between two genuinely multivalued commutative Krasner
hyperrings (`KrasnerQuotient (⊤ : Subgroup ℤˣ)` and `NatSignHyper`). -/
theorem exists_krasnerEquiv :
    ∃ (R S : Type) (hR : CommKrasnerHyperring R) (hS : CommKrasnerHyperring S),
      Nontrivial R ∧ Nontrivial S ∧
        Nonempty (@KrasnerEquiv R S hR.toHyperAdd hR.toZero hR.toMul
          hS.toHyperAdd hS.toZero hS.toMul) :=
  ⟨KrasnerQuotient (⊤ : Subgroup ℤˣ), NatSignHyper, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨krasnerQuotientIntTopEquivNat⟩⟩

/-- Non-tautology witness for `KrasnerEquiv`: there exist two nontrivial commutative Krasner
hyperrings (`DiscreteHyper ℤ` and `NatSignHyper`) admitting no `KrasnerEquiv` between them. -/
theorem exists_not_krasnerEquiv :
    ∃ (R S : Type) (hR : CommKrasnerHyperring R) (hS : CommKrasnerHyperring S),
      Nontrivial R ∧ Nontrivial S ∧
        IsEmpty (@KrasnerEquiv R S hR.toHyperAdd hR.toZero hR.toMul
          hS.toHyperAdd hS.toZero hS.toMul) := by
  refine ⟨DiscreteHyper ℤ, NatSignHyper, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨fun e ↦ ?_⟩⟩
  obtain ⟨u, hu, v, hv, hne⟩ := NatSignHyper.nontrivial_hadd_one_one
  have himg := e.symm.image_hadd 1 1
  have h11 : HyperAdd.hadd (e.symm 1) (e.symm 1) =
      {⟨(e.symm 1).val + (e.symm 1).val⟩} := rfl
  rw [h11] at himg
  have hu' : e.symm u = ⟨(e.symm 1).val + (e.symm 1).val⟩ :=
    Set.mem_singleton_iff.mp (himg ▸ ⟨u, hu, rfl⟩)
  have hv' : e.symm v = ⟨(e.symm 1).val + (e.symm 1).val⟩ :=
    Set.mem_singleton_iff.mp (himg ▸ ⟨v, hv, rfl⟩)
  exact hne (e.symm.injective (hu'.trans hv'.symm))

end Witnesses

end
