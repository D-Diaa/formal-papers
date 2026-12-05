module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Ideal
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Unipotent Mod-`𝔪` Triviality and Twisted Augmentation Ideals of `ℓ`-Groups

This module establishes the ring-theoretic and ideal-theoretic foundation of the Diamond–Taylor
and Ribet character-switch congruence mechanism over modular group rings `MonoidAlgebra R Δ`
(`R[Δ]`) of `ℓ`-groups `Δ` (F. Diamond and R. Taylor, *Invent. Math.* **115**, 1994, §2 Lemma 1
and §3 Theorem 3; K. A. Ribet, *Invent. Math.* **100**, 1990).

Given a commutative ring `R`, an ideal `𝔪 : Ideal R` whose quotient `R ⧸ 𝔪` is a reduced ring of
prime characteristic `ℓ` (in particular, any maximal ideal `𝔪` with residue field `k = R ⧸ 𝔪` of
characteristic `ℓ`), and a group `Δ` satisfying `IsPGroup ℓ Δ`:

1. Every `ℓ`-power root of unity in `R ⧸ 𝔪` is unipotent (`(x - 1) ^ (ℓ ^ r) = x ^ (ℓ ^ r) - 1`)
   and hence equal to `1`. Consequently, every multiplicative character `χ : Δ →* Rˣ` satisfies
   `Ideal.Quotient.mk 𝔪 (χ g : R) = 1` and `(χ g : R) - 1 ∈ 𝔪` for all `g : Δ`.
2. Each character `χ : Δ →* Rˣ` determines a surjective `χ`-twisted augmentation `R`-algebra
   homomorphism `twistedAug χ : MonoidAlgebra R Δ →ₐ[R] R` sending `single g r` to `r * (χ g : R)`,
   whose kernel `augIdeal χ` is explicitly spanned by `single g 1 - single 1 (χ g : R)` (`g : Δ`).
   Over any nontrivial ring `R`, `augIdeal χ₁ = augIdeal χ₂` holds if and only if `χ₁ = χ₂`.
3. Passing modulo `𝔪`, the combined maximal-augmentation ideals
   `modAugIdeal 𝔪 χ := ker ((Ideal.Quotient.mk 𝔪) ∘ twistedAug χ)` satisfy the exact criterion
   `modAugIdeal 𝔪 χ₁ = modAugIdeal 𝔪 χ₂ ↔ ∀ g : Δ, (χ₁ g : R) - (χ₂ g : R) ∈ 𝔪`. When
   `IsPGroup ℓ Δ` and `CharP (R ⧸ 𝔪) ℓ` (with `R ⧸ 𝔪` reduced), all character ideals collapse to
   the single untwisted augmentation ideal: `modAugIdeal 𝔪 χ = modAugIdeal 𝔪 1`. Moreover, when
   `Δ` is an abelian `ℓ`-group and `𝔪` is maximal, `modAugIdeal 𝔪 1` is the unique prime ideal of
   `MonoidAlgebra R Δ` of residue characteristic `ℓ` contracting to `𝔪`.
4. Concrete `0`-axiom producers inhabit every hypothesis at `(p = 7, ℓ = 3)` over `R = ZMod 9`
   (including the explicit `3`-Sylow quotient `(ZMod 7)ˣ →* Multiplicative (ZMod 3)`) and in
   characteristic `0` over `R = ℤ` at `ℓ = 2`, while `(R = ℤ, ℓ = 3, |Δ| = 2)` proves sharpness of
   the `IsPGroup ℓ Δ` hypothesis.

## Main declarations

* `eq_one_of_pow_prime_pow_eq_one`, `monoidHom_eq_one_of_isPGroup`,
  `char_mod_eq_one_of_isPGroup`, `char_sub_one_mem_of_isPGroup`, `char_sub_char_mem_of_isPGroup`:
  mod-`𝔪` triviality of all `Rˣ`-valued characters of an `ℓ`-group `Δ`.
* `twistedAug`, `trivialAug`, `twistedAug_surjective`, `augGenerator`, `augIdeal`,
  `ker_twistedAug_eq_span`, `quotientAugIdealAlgEquiv`, `augIdeal_eq_iff_char_eq`: `χ`-twisted
  augmentations, explicit kernel span, quotient isomorphism, and integral character faithfulness.
* `modTwistedAug`, `modAugIdeal`, `modAugIdeal_eq_sup`, `comap_algebraMap_modAugIdeal`,
  `isMaximal_modAugIdeal`, `modAugIdeal_eq_iff_forall_sub_mem`, `modAugIdeal_eq_of_isPGroup`,
  `modAugIdeal_eq_trivial`, `eq_modAugIdeal_one_of_comap_eq`: structure, maximality, uniqueness,
  and mod-`𝔪` identity of character augmentation ideals.
* `zmod9OrderThreeChar`, `inertiaQuotientMod7`, `nebentypusMod7Char`, `intSignChar`,
  `modAugIdeal_zmod9OrderThreeChar_eq_trivial`, `modAugIdeal_intSignChar_span_two_eq_trivial`,
  `modAugIdeal_intSignChar_span_three_ne_trivial`: concrete witnesses and coprime-order sharpness.

## Source correspondence

* Companion TeX file:
  `SylowAugmentationIdeal.tex` (`\label{subsec:rll-sylow-augmentation-ideal}`)
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.SylowAugmentationIdeal

/-! ### Part I: Unipotent mod-`𝔪` triviality of `ℓ`-group characters -/

section UnipotentCharacters

/-- Multiplicative monoid homomorphism `Δ →* R` underlying a unit-valued character `χ : Δ →* Rˣ`. -/
def charMonoidHom {R Δ : Type*} [CommRing R] [Group Δ] (χ : Δ →* Rˣ) : Δ →* R :=
  (Units.coeHom R).comp χ

/-- Applying `charMonoidHom χ` coerces `χ g` from `Rˣ` to `R`. -/
@[simp]
theorem charMonoidHom_apply {R Δ : Type*} [CommRing R] [Group Δ]
    (χ : Δ →* Rˣ) (g : Δ) :
    charMonoidHom χ g = (χ g : R) :=
  rfl

/-- `charMonoidHom` sends the trivial character `1 : Δ →* Rˣ` to `1 : Δ →* R`. -/
@[simp]
theorem charMonoidHom_one {R Δ : Type*} [CommRing R] [Group Δ] :
    charMonoidHom (1 : Δ →* Rˣ) = 1 := by
  ext g
  rfl

/-- Reduction of a character `χ : Δ →* Rˣ` modulo an ideal `𝔪 : Ideal R`. -/
def residueCharHom {R Δ : Type*} [CommRing R] [Group Δ]
    (𝔪 : Ideal R) (χ : Δ →* Rˣ) : Δ →* (R ⧸ 𝔪)ˣ :=
  (Units.map (Ideal.Quotient.mk 𝔪).toMonoidHom).comp χ

/-- Underlying quotient value of `residueCharHom 𝔪 χ g`. -/
@[scoped simp]
theorem residueCharHom_val {R Δ : Type*} [CommRing R] [Group Δ]
    (𝔪 : Ideal R) (χ : Δ →* Rˣ) (g : Δ) :
    ((residueCharHom 𝔪 χ g : (R ⧸ 𝔪)ˣ) : R ⧸ 𝔪) = Ideal.Quotient.mk 𝔪 (χ g : R) :=
  rfl

/-- `residueCharHom` preserves the trivial character `1`. -/
@[simp]
theorem residueCharHom_one {R Δ : Type*} [CommRing R] [Group Δ] (𝔪 : Ideal R) :
    residueCharHom 𝔪 (1 : Δ →* Rˣ) = 1 := by
  ext g
  simp only [residueCharHom_val, MonoidHom.one_apply, Units.val_one, map_one]

/-- In any reduced commutative ring `k` of prime characteristic `ℓ`, an element satisfying
`x ^ (ℓ ^ r) = 1` equals `1`. -/
theorem eq_one_of_pow_prime_pow_eq_one {k : Type*} [CommRing k] [IsReduced k]
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {x : k} {r : ℕ} (hx : x ^ (ℓ ^ r) = 1) :
    x = 1 := by
  have hpow : (x - 1) ^ (ℓ ^ r) = 0 := by
    rw [sub_pow_char_pow, hx, one_pow, sub_self]
  have hnil : IsNilpotent (x - 1) := ⟨ℓ ^ r, hpow⟩
  exact sub_eq_zero.mp hnil.eq_zero

/-- Every multiplicative monoid homomorphism from an `ℓ`-group `Δ` into a reduced commutative ring
`k` of prime characteristic `ℓ` is identically `1`. -/
theorem monoidHom_eq_one_of_isPGroup {k Δ : Type*} [CommRing k] [IsReduced k] [Group Δ]
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] (hΔ : IsPGroup ℓ Δ) (φ : Δ →* k) (g : Δ) :
    φ g = 1 := by
  rcases hΔ g with ⟨r, hr⟩
  have hpow : (φ g) ^ (ℓ ^ r) = 1 := by
    rw [← map_pow, hr, map_one]
  exact eq_one_of_pow_prime_pow_eq_one hpow

/-- Every homomorphism from an `ℓ`-group `Δ` into the unit group `kˣ` of a reduced commutative ring
`k` of prime characteristic `ℓ` is trivial. -/
theorem unitsHom_eq_one_of_isPGroup {k Δ : Type*} [CommRing k] [IsReduced k] [Group Δ]
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] (hΔ : IsPGroup ℓ Δ) (ψ : Δ →* kˣ) :
    ψ = 1 := by
  ext g
  exact monoidHom_eq_one_of_isPGroup hΔ ((Units.coeHom k).comp ψ) g

/-- **Fundamental Lemma 1 (Mod-`𝔪` Triviality of `ℓ`-Group Characters)**: if `Δ` is an `ℓ`-group
and `R ⧸ 𝔪` is a reduced ring of prime characteristic `ℓ`, every character `χ : Δ →* Rˣ` satisfies
`Ideal.Quotient.mk 𝔪 (χ g : R) = 1` for all `g : Δ`. -/
theorem char_mod_eq_one_of_isPGroup {R Δ : Type*} [CommRing R] [Group Δ]
    (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime] [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ]
    (hΔ : IsPGroup ℓ Δ) (χ : Δ →* Rˣ) (g : Δ) :
    Ideal.Quotient.mk 𝔪 (χ g : R) = 1 := by
  let φ : Δ →* R ⧸ 𝔪 := (Ideal.Quotient.mk 𝔪).toMonoidHom.comp (charMonoidHom χ)
  exact monoidHom_eq_one_of_isPGroup hΔ φ g

/-- Maximal-ideal specialization of `char_mod_eq_one_of_isPGroup`. -/
theorem char_mod_eq_one_of_isMaximal {R Δ : Type*} [CommRing R] [Group Δ]
    (𝔪 : Ideal R) [𝔪.IsMaximal] {ℓ : ℕ} [Fact ℓ.Prime] [CharP (R ⧸ 𝔪) ℓ]
    (hΔ : IsPGroup ℓ Δ) (χ : Δ →* Rˣ) (g : Δ) :
    Ideal.Quotient.mk 𝔪 (χ g : R) = 1 :=
  char_mod_eq_one_of_isPGroup 𝔪 hΔ χ g

/-- Under `IsPGroup ℓ Δ` and `CharP (R ⧸ 𝔪) ℓ` with `R ⧸ 𝔪` reduced, `residueCharHom 𝔪 χ = 1`. -/
theorem residueCharHom_eq_one_of_isPGroup {R Δ : Type*} [CommRing R] [Group Δ]
    (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime] [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ]
    (hΔ : IsPGroup ℓ Δ) (χ : Δ →* Rˣ) :
    residueCharHom 𝔪 χ = 1 :=
  unitsHom_eq_one_of_isPGroup hΔ (residueCharHom 𝔪 χ)

/-- Every character value `χ g` of an `ℓ`-group `Δ` satisfies `(χ g : R) - 1 ∈ 𝔪` when `R ⧸ 𝔪` is
reduced of prime characteristic `ℓ`. -/
theorem char_sub_one_mem_of_isPGroup {R Δ : Type*} [CommRing R] [Group Δ]
    (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime] [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ]
    (hΔ : IsPGroup ℓ Δ) (χ : Δ →* Rˣ) (g : Δ) :
    (χ g : R) - 1 ∈ 𝔪 := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one,
    char_mod_eq_one_of_isPGroup 𝔪 hΔ χ g, sub_self]

/-- Any two characters `χ₁, χ₂ : Δ →* Rˣ` of an `ℓ`-group `Δ` satisfy
`(χ₁ g : R) - (χ₂ g : R) ∈ 𝔪` when `R ⧸ 𝔪` is reduced of prime characteristic `ℓ`. -/
theorem char_sub_char_mem_of_isPGroup {R Δ : Type*} [CommRing R] [Group Δ]
    (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime] [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ]
    (hΔ : IsPGroup ℓ Δ) (χ₁ χ₂ : Δ →* Rˣ) (g : Δ) :
    (χ₁ g : R) - (χ₂ g : R) ∈ 𝔪 := by
  have h₁ : (χ₁ g : R) - 1 ∈ 𝔪 := char_sub_one_mem_of_isPGroup 𝔪 hΔ χ₁ g
  have h₂ : (χ₂ g : R) - 1 ∈ 𝔪 := char_sub_one_mem_of_isPGroup 𝔪 hΔ χ₂ g
  have hsub : ((χ₁ g : R) - 1) - ((χ₂ g : R) - 1) ∈ 𝔪 := Ideal.sub_mem 𝔪 h₁ h₂
  simpa only [sub_sub_sub_cancel_right] using hsub

end UnipotentCharacters

/-! ### Part II: Twisted augmentation homomorphisms and explicit kernel generation -/

section TwistedAugmentation

variable {R Δ : Type*} [CommRing R] [Group Δ]

/-- The `χ`-twisted augmentation `R`-algebra homomorphism `MonoidAlgebra R Δ →ₐ[R] R` sending
`MonoidAlgebra.single g r` to `r * (χ g : R)`. -/
noncomputable def twistedAug (χ : Δ →* Rˣ) : MonoidAlgebra R Δ →ₐ[R] R :=
  MonoidAlgebra.lift R R Δ (charMonoidHom χ)

/-- Untwisted augmentation `R`-algebra homomorphism `MonoidAlgebra R Δ →ₐ[R] R` (`χ = 1`). -/
noncomputable def trivialAug : MonoidAlgebra R Δ →ₐ[R] R :=
  twistedAug (1 : Δ →* Rˣ)

/-- Evaluation of `twistedAug χ` on `MonoidAlgebra.single g r`. -/
@[simp]
theorem twistedAug_single (χ : Δ →* Rˣ) (g : Δ) (r : R) :
    twistedAug χ (MonoidAlgebra.single g r) = r * (χ g : R) := by
  unfold twistedAug
  rw [MonoidAlgebra.lift_single, charMonoidHom_apply, smul_eq_mul]

/-- Evaluation of `twistedAug χ` on a basis group element `MonoidAlgebra.of R Δ g`. -/
theorem twistedAug_of (χ : Δ →* Rˣ) (g : Δ) :
    twistedAug χ (MonoidAlgebra.of R Δ g) = (χ g : R) := by
  rw [MonoidAlgebra.of_apply, twistedAug_single, one_mul]

/-- Evaluation of `twistedAug χ` on a scalar monomial `MonoidAlgebra.single 1 r`. -/
theorem twistedAug_single_one (χ : Δ →* Rˣ) (r : R) :
    twistedAug χ (MonoidAlgebra.single (1 : Δ) r) = r := by
  rw [twistedAug_single, map_one, Units.val_one, mul_one]

/-- Evaluation of `trivialAug` on `MonoidAlgebra.single g r`. -/
@[simp]
theorem trivialAug_single (g : Δ) (r : R) :
    trivialAug (MonoidAlgebra.single g r) = r := by
  unfold trivialAug
  rw [twistedAug_single, MonoidHom.one_apply, Units.val_one, mul_one]

/-- Evaluation of `trivialAug` on `MonoidAlgebra.of R Δ g`. -/
theorem trivialAug_of (g : Δ) :
    trivialAug (MonoidAlgebra.of R Δ g) = (1 : R) := by
  rw [MonoidAlgebra.of_apply, trivialAug_single]

/-- `twistedAug 1` is definitionally `trivialAug`. -/
theorem twistedAug_one_eq_trivialAug :
    twistedAug (1 : Δ →* Rˣ) = (trivialAug : MonoidAlgebra R Δ →ₐ[R] R) :=
  rfl

/-- Surjectivity of `twistedAug χ`, split by `r ↦ MonoidAlgebra.single 1 r`. -/
theorem twistedAug_surjective (χ : Δ →* Rˣ) :
    Function.Surjective (twistedAug χ) := by
  intro r
  exact ⟨MonoidAlgebra.single (1 : Δ) r, twistedAug_single_one χ r⟩

/-- Surjectivity of `trivialAug`. -/
theorem trivialAug_surjective :
    Function.Surjective (trivialAug : MonoidAlgebra R Δ →ₐ[R] R) :=
  twistedAug_surjective (1 : Δ →* Rˣ)

/-- Canonical `χ`-augmentation generator `[g] - χ(g)[1]` in `MonoidAlgebra R Δ`. -/
noncomputable def augGenerator (χ : Δ →* Rˣ) (g : Δ) : MonoidAlgebra R Δ :=
  MonoidAlgebra.single g (1 : R) - MonoidAlgebra.single (1 : Δ) (χ g : R)

/-- Explicit formula unfolding `augGenerator χ g`. -/
theorem augGenerator_def (χ : Δ →* Rˣ) (g : Δ) :
    augGenerator χ g =
      MonoidAlgebra.single g (1 : R) - MonoidAlgebra.single (1 : Δ) (χ g : R) :=
  rfl

/-- At the identity `1 : Δ`, `augGenerator χ 1 = 0`. -/
@[simp]
theorem augGenerator_one (χ : Δ →* Rˣ) :
    augGenerator χ (1 : Δ) = 0 := by
  rw [augGenerator_def, map_one, Units.val_one, sub_self]

/-- Evaluating `twistedAug χ₂` on `augGenerator χ₁ g` yields `(χ₂ g : R) - (χ₁ g : R)`. -/
@[simp]
theorem twistedAug_augGenerator_other (χ₁ χ₂ : Δ →* Rˣ) (g : Δ) :
    twistedAug χ₂ (augGenerator χ₁ g) = (χ₂ g : R) - (χ₁ g : R) := by
  rw [augGenerator_def, map_sub, twistedAug_single, one_mul, twistedAug_single_one]

/-- Every generator `augGenerator χ g` lies in the kernel of `twistedAug χ`. -/
theorem twistedAug_augGenerator (χ : Δ →* Rˣ) (g : Δ) :
    twistedAug χ (augGenerator χ g) = 0 := by
  rw [twistedAug_augGenerator_other, sub_self]

/-- Factoring `single g r - single 1 (twistedAug χ (single g r))` through `augGenerator χ g`. -/
theorem single_sub_single_one_twistedAug (χ : Δ →* Rˣ) (g : Δ) (r : R) :
    MonoidAlgebra.single g r - MonoidAlgebra.single 1 (twistedAug χ (MonoidAlgebra.single g r)) =
      MonoidAlgebra.single 1 r * augGenerator χ g := by
  rw [augGenerator_def, twistedAug_single, mul_sub, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, one_mul, mul_one, one_mul]

/-- The `χ`-twisted augmentation ideal `ker (twistedAug χ)` of `MonoidAlgebra R Δ`. -/
noncomputable def augIdeal (χ : Δ →* Rˣ) : Ideal (MonoidAlgebra R Δ) :=
  RingHom.ker (twistedAug χ).toRingHom

/-- Two-sidedness of `augIdeal χ` as a ring-homomorphism kernel. -/
scoped instance instIsTwoSidedAugIdeal (χ : Δ →* Rˣ) :
    (augIdeal χ).IsTwoSided :=
  inferInstanceAs (RingHom.ker (twistedAug χ).toRingHom).IsTwoSided

/-- Membership in `augIdeal χ` is equivalent to `twistedAug χ x = 0`. -/
@[scoped simp]
theorem mem_augIdeal_iff (χ : Δ →* Rˣ) (x : MonoidAlgebra R Δ) :
    x ∈ augIdeal χ ↔ twistedAug χ x = 0 :=
  Iff.rfl

/-- Every `augGenerator χ g` belongs to `augIdeal χ`. -/
theorem augGenerator_mem_augIdeal (χ : Δ →* Rˣ) (g : Δ) :
    augGenerator χ g ∈ augIdeal χ :=
  twistedAug_augGenerator χ g

/-- Membership of `augGenerator χ g` in `RingHom.ker (twistedAug χ).toRingHom`. -/
theorem augGenerator_mem_ker_twistedAug (χ : Δ →* Rˣ) (g : Δ) :
    augGenerator χ g ∈ RingHom.ker (twistedAug χ).toRingHom :=
  twistedAug_augGenerator χ g

/-- Every `x : MonoidAlgebra R Δ` differs from `single 1 (twistedAug χ x)` by an element of the
ideal spanned by `{ single g 1 - single 1 (χ g : R) | g : Δ }`. -/
theorem sub_single_one_twistedAug_mem_span (χ : Δ →* Rˣ) (x : MonoidAlgebra R Δ) :
    x - MonoidAlgebra.single 1 (twistedAug χ x) ∈
      Ideal.span { MonoidAlgebra.single g (1 : R) - MonoidAlgebra.single 1 (χ g : R) | g : Δ } := by
  let S : Set (MonoidAlgebra R Δ) :=
    { MonoidAlgebra.single g (1 : R) - MonoidAlgebra.single 1 (χ g : R) | g : Δ }
  refine MonoidAlgebra.induction_on
    (motive := fun y => y - MonoidAlgebra.single 1 (twistedAug χ y) ∈ Ideal.span S) x ?_ ?_ ?_
  · intro g
    rw [MonoidAlgebra.of_apply, twistedAug_single, one_mul]
    exact Ideal.subset_span ⟨g, rfl⟩
  · intro u v hu hv
    have hdecomp :
        (u + v) - MonoidAlgebra.single 1 (twistedAug χ (u + v)) =
          (u - MonoidAlgebra.single 1 (twistedAug χ u)) +
            (v - MonoidAlgebra.single 1 (twistedAug χ v)) := by
      rw [map_add, MonoidAlgebra.single_add]
      abel
    rw [hdecomp]
    exact Ideal.add_mem (Ideal.span S) hu hv
  · intro r u hu
    have hsmul :
        r • u - MonoidAlgebra.single 1 (twistedAug χ (r • u)) =
          MonoidAlgebra.single (1 : Δ) r * (u - MonoidAlgebra.single 1 (twistedAug χ u)) := by
      have hr : ∀ y : MonoidAlgebra R Δ, r • y = MonoidAlgebra.single (1 : Δ) r * y := by
        intro y
        rw [Algebra.smul_def]
        rfl
      rw [map_smul, smul_eq_mul, hr u, mul_sub, MonoidAlgebra.single_mul_single, one_mul]
    rw [hsmul]
    exact Ideal.mul_mem_left (Ideal.span S) (MonoidAlgebra.single (1 : Δ) r) hu

/-- **Explicit Kernel Generation of `twistedAug χ`**: `ker (twistedAug χ)` is generated by the
elements `single g 1 - single 1 (χ g : R)` as `g` ranges over `Δ`. -/
theorem ker_twistedAug_eq_span (χ : Δ →* Rˣ) :
    RingHom.ker (twistedAug χ).toRingHom =
      Ideal.span { MonoidAlgebra.single g (1 : R) - MonoidAlgebra.single 1 (χ g : R) | g : Δ } := by
  apply le_antisymm
  · intro x hx
    have hmem := sub_single_one_twistedAug_mem_span χ x
    have hx0 : twistedAug χ x = 0 := hx
    rwa [hx0, MonoidAlgebra.single_zero, sub_zero] at hmem
  · rw [Ideal.span_le]
    rintro y ⟨g, rfl⟩
    exact twistedAug_augGenerator χ g

/-- Ideal-span presentation of `augIdeal χ`. -/
theorem augIdeal_eq_span (χ : Δ →* Rˣ) :
    augIdeal χ =
      Ideal.span { MonoidAlgebra.single g (1 : R) - MonoidAlgebra.single 1 (χ g : R) | g : Δ } :=
  ker_twistedAug_eq_span χ

/-- Canonical `R`-algebra isomorphism `MonoidAlgebra R Δ ⧸ augIdeal χ ≃ₐ[R] R`. -/
noncomputable def quotientAugIdealAlgEquiv (χ : Δ →* Rˣ) :
    (MonoidAlgebra R Δ ⧸ augIdeal χ) ≃ₐ[R] R :=
  Ideal.quotientKerAlgEquivOfSurjective (twistedAug_surjective χ)

/-- Evaluation of `quotientAugIdealAlgEquiv χ` on a quotient class. -/
@[simp]
theorem quotientAugIdealAlgEquiv_mk (χ : Δ →* Rˣ) (x : MonoidAlgebra R Δ) :
    quotientAugIdealAlgEquiv χ (Ideal.Quotient.mk (augIdeal χ) x) = twistedAug χ x :=
  rfl

/-- Two characters `χ₁, χ₂ : Δ →* Rˣ` have the same integral augmentation ideal in
`MonoidAlgebra R Δ` if and only if `χ₁ = χ₂`. -/
theorem augIdeal_eq_iff_char_eq (χ₁ χ₂ : Δ →* Rˣ) :
    augIdeal χ₁ = augIdeal χ₂ ↔ χ₁ = χ₂ := by
  constructor
  · intro heq
    ext g
    have hmem : augGenerator χ₁ g ∈ augIdeal χ₂ := by
      rw [← heq]
      exact augGenerator_mem_augIdeal χ₁ g
    rw [mem_augIdeal_iff, twistedAug_augGenerator_other, sub_eq_zero] at hmem
    exact hmem.symm
  · intro hχ
    rw [hχ]

end TwistedAugmentation

/-! ### Part III: Mod-`𝔪` augmentation ideals and identity of character ideals -/

section ModAugmentationIdeals

variable {R Δ : Type*} [CommRing R] [Group Δ]

/-- Mod-`𝔪` `χ`-twisted augmentation `R`-algebra homomorphism
`MonoidAlgebra R Δ →ₐ[R] R ⧸ 𝔪`. -/
noncomputable def modTwistedAug (𝔪 : Ideal R) (χ : Δ →* Rˣ) :
    MonoidAlgebra R Δ →ₐ[R] (R ⧸ 𝔪) :=
  (Ideal.Quotient.mkₐ R 𝔪).comp (twistedAug χ)

/-- Evaluation of `modTwistedAug 𝔪 χ` on `x : MonoidAlgebra R Δ`. -/
@[simp]
theorem modTwistedAug_apply (𝔪 : Ideal R) (χ : Δ →* Rˣ) (x : MonoidAlgebra R Δ) :
    modTwistedAug 𝔪 χ x = Ideal.Quotient.mk 𝔪 (twistedAug χ x) :=
  rfl

/-- Underlying `RingHom` of `modTwistedAug 𝔪 χ`. -/
theorem modTwistedAug_toRingHom (𝔪 : Ideal R) (χ : Δ →* Rˣ) :
    (modTwistedAug 𝔪 χ).toRingHom = (Ideal.Quotient.mk 𝔪).comp (twistedAug χ).toRingHom :=
  rfl

/-- Surjectivity of `modTwistedAug 𝔪 χ`. -/
theorem modTwistedAug_surjective (𝔪 : Ideal R) (χ : Δ →* Rˣ) :
    Function.Surjective (modTwistedAug 𝔪 χ) :=
  (Ideal.Quotient.mk_surjective).comp (twistedAug_surjective χ)

/-- Combined maximal-augmentation ideal `ker ((Ideal.Quotient.mk 𝔪) ∘ twistedAug χ)` in
`MonoidAlgebra R Δ`. -/
noncomputable def modAugIdeal (𝔪 : Ideal R) (χ : Δ →* Rˣ) : Ideal (MonoidAlgebra R Δ) :=
  RingHom.ker ((Ideal.Quotient.mk 𝔪).comp (twistedAug χ).toRingHom)

/-- Two-sidedness of `modAugIdeal 𝔪 χ` as a ring-homomorphism kernel. -/
scoped instance instIsTwoSidedModAugIdeal (𝔪 : Ideal R) (χ : Δ →* Rˣ) :
    (modAugIdeal 𝔪 χ).IsTwoSided :=
  inferInstanceAs (RingHom.ker ((Ideal.Quotient.mk 𝔪).comp (twistedAug χ).toRingHom)).IsTwoSided

/-- Membership in `modAugIdeal 𝔪 χ` is equivalent to `twistedAug χ x ∈ 𝔪`. -/
@[scoped simp]
theorem mem_modAugIdeal_iff (𝔪 : Ideal R) (χ : Δ →* Rˣ) (x : MonoidAlgebra R Δ) :
    x ∈ modAugIdeal 𝔪 χ ↔ twistedAug χ x ∈ 𝔪 := by
  rw [modAugIdeal, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Ideal.Quotient.eq_zero_iff_mem]

/-- Inclusion of `augIdeal χ` into `modAugIdeal 𝔪 χ`. -/
theorem augIdeal_le_modAugIdeal (𝔪 : Ideal R) (χ : Δ →* Rˣ) :
    augIdeal χ ≤ modAugIdeal 𝔪 χ := by
  intro x hx
  rw [mem_modAugIdeal_iff, (mem_augIdeal_iff χ x).mp hx]
  exact Ideal.zero_mem 𝔪

/-- Inclusion of `RingHom.ker (twistedAug χ).toRingHom` into `modAugIdeal 𝔪 χ`. -/
theorem ker_twistedAug_le_modAugIdeal (𝔪 : Ideal R) (χ : Δ →* Rˣ) :
    RingHom.ker (twistedAug χ).toRingHom ≤ modAugIdeal 𝔪 χ :=
  augIdeal_le_modAugIdeal 𝔪 χ

/-- Scalar elements `single 1 r` belong to `modAugIdeal 𝔪 χ` if and only if `r ∈ 𝔪`. -/
theorem single_one_mem_modAugIdeal_iff (𝔪 : Ideal R) (χ : Δ →* Rˣ) (r : R) :
    MonoidAlgebra.single (1 : Δ) r ∈ modAugIdeal 𝔪 χ ↔ r ∈ 𝔪 := by
  rw [mem_modAugIdeal_iff, twistedAug_single_one]

/-- Contracting `modAugIdeal 𝔪 χ` along `algebraMap R (MonoidAlgebra R Δ)` recovers `𝔪`. -/
@[scoped simp]
theorem comap_algebraMap_modAugIdeal (𝔪 : Ideal R) (χ : Δ →* Rˣ) :
    Ideal.comap (algebraMap R (MonoidAlgebra R Δ)) (modAugIdeal 𝔪 χ) = 𝔪 := by
  ext r
  rw [Ideal.mem_comap]
  exact single_one_mem_modAugIdeal_iff 𝔪 χ r

/-- Decomposition of `modAugIdeal 𝔪 χ` as `𝔪 · R[Δ] ⊔ augIdeal χ`. -/
theorem modAugIdeal_eq_sup (𝔪 : Ideal R) (χ : Δ →* Rˣ) :
    modAugIdeal 𝔪 χ = Ideal.map (algebraMap R (MonoidAlgebra R Δ)) 𝔪 ⊔ augIdeal χ := by
  apply le_antisymm
  · intro x hx
    rw [mem_modAugIdeal_iff] at hx
    have hscalar :
        MonoidAlgebra.single (1 : Δ) (twistedAug χ x) ∈
          Ideal.map (algebraMap R (MonoidAlgebra R Δ)) 𝔪 := by
      have halg :
          algebraMap R (MonoidAlgebra R Δ) (twistedAug χ x) =
            MonoidAlgebra.single (1 : Δ) (twistedAug χ x) :=
        rfl
      rw [← halg]
      exact Ideal.mem_map_of_mem (algebraMap R (MonoidAlgebra R Δ)) hx
    have hdiff : x - MonoidAlgebra.single (1 : Δ) (twistedAug χ x) ∈ augIdeal χ := by
      rw [mem_augIdeal_iff, map_sub, twistedAug_single_one, sub_self]
    have hsum :
        MonoidAlgebra.single (1 : Δ) (twistedAug χ x) +
          (x - MonoidAlgebra.single (1 : Δ) (twistedAug χ x)) ∈
          Ideal.map (algebraMap R (MonoidAlgebra R Δ)) 𝔪 ⊔ augIdeal χ :=
      Submodule.add_mem_sup hscalar hdiff
    simpa only [add_sub_cancel] using hsum
  · apply sup_le
    · rw [Ideal.map_le_iff_le_comap, comap_algebraMap_modAugIdeal]
    · exact augIdeal_le_modAugIdeal 𝔪 χ

/-- Canonical ring isomorphism `MonoidAlgebra R Δ ⧸ modAugIdeal 𝔪 χ ≃+* R ⧸ 𝔪`. -/
noncomputable def quotientModAugIdealRingEquiv (𝔪 : Ideal R) (χ : Δ →* Rˣ) :
    (MonoidAlgebra R Δ ⧸ modAugIdeal 𝔪 χ) ≃+* (R ⧸ 𝔪) :=
  RingHom.quotientKerEquivOfSurjective
    (f := (Ideal.Quotient.mk 𝔪).comp (twistedAug χ).toRingHom)
    (modTwistedAug_surjective 𝔪 χ)

/-- Evaluation of `quotientModAugIdealRingEquiv 𝔪 χ` on a quotient class. -/
@[simp]
theorem quotientModAugIdealRingEquiv_mk (𝔪 : Ideal R) (χ : Δ →* Rˣ)
    (x : MonoidAlgebra R Δ) :
    quotientModAugIdealRingEquiv 𝔪 χ (Ideal.Quotient.mk (modAugIdeal 𝔪 χ) x) =
      Ideal.Quotient.mk 𝔪 (twistedAug χ x) :=
  rfl

/-- Whenever `𝔪` is maximal in `R`, `modAugIdeal 𝔪 χ` is a maximal two-sided ideal of
`MonoidAlgebra R Δ`. -/
theorem isMaximal_modAugIdeal (𝔪 : Ideal R) [𝔪.IsMaximal] (χ : Δ →* Rˣ) :
    (modAugIdeal 𝔪 χ).IsMaximal := by
  let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  exact RingHom.ker_isMaximal_of_surjective
    ((Ideal.Quotient.mk 𝔪).comp (twistedAug χ).toRingHom)
    (modTwistedAug_surjective 𝔪 χ)

/-- Two characters `χ₁, χ₂` induce the same mod-`𝔪` augmentation ring homomorphism if and only if
their values are pointwise congruent modulo `𝔪`. -/
theorem modTwistedAug_ringHom_eq_iff (𝔪 : Ideal R) (χ₁ χ₂ : Δ →* Rˣ) :
    (Ideal.Quotient.mk 𝔪).comp (twistedAug χ₁).toRingHom =
      (Ideal.Quotient.mk 𝔪).comp (twistedAug χ₂).toRingHom ↔
      ∀ g : Δ, (χ₁ g : R) - (χ₂ g : R) ∈ 𝔪 := by
  constructor
  · intro heq g
    have hg := RingHom.congr_fun heq (MonoidAlgebra.of R Δ g)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      twistedAug_of] at hg
    rwa [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  · intro hcong
    refine RingHom.ext fun x => ?_
    refine MonoidAlgebra.induction_on
      (motive := fun y =>
        ((Ideal.Quotient.mk 𝔪).comp (twistedAug χ₁).toRingHom) y =
          ((Ideal.Quotient.mk 𝔪).comp (twistedAug χ₂).toRingHom) y) x ?_ ?_ ?_
    · intro g
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, twistedAug_of]
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hcong g
    · intro u v hu hv
      simp only [map_add, hu, hv]
    · intro r u hu
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hu ⊢
      rw [AlgHom.map_smul_of_tower, AlgHom.map_smul_of_tower, smul_eq_mul, smul_eq_mul,
        map_mul, map_mul, hu]

/-- **Exact Congruence Criterion for Equality of Mod-`𝔪` Character Ideals**: for any group `Δ` and
ideal `𝔪 : Ideal R`, `modAugIdeal 𝔪 χ₁ = modAugIdeal 𝔪 χ₂` holds if and only if
`∀ g : Δ, (χ₁ g : R) - (χ₂ g : R) ∈ 𝔪`. -/
theorem modAugIdeal_eq_iff_forall_sub_mem (𝔪 : Ideal R) (χ₁ χ₂ : Δ →* Rˣ) :
    modAugIdeal 𝔪 χ₁ = modAugIdeal 𝔪 χ₂ ↔
      ∀ g : Δ, (χ₁ g : R) - (χ₂ g : R) ∈ 𝔪 := by
  constructor
  · intro heq g
    have hmem : augGenerator χ₂ g ∈ modAugIdeal 𝔪 χ₁ := by
      rw [heq]
      exact augIdeal_le_modAugIdeal 𝔪 χ₂ (augGenerator_mem_augIdeal χ₂ g)
    rwa [mem_modAugIdeal_iff, twistedAug_augGenerator_other] at hmem
  · intro hcong
    unfold modAugIdeal
    rw [(modTwistedAug_ringHom_eq_iff 𝔪 χ₁ χ₂).mpr hcong]

/-- **Mod-`𝔪` Equality of Twisted Augmentation Ring Homomorphisms**: when `Δ` is an `ℓ`-group and
`R ⧸ 𝔪` is reduced of prime characteristic `ℓ`, all `χ`-twisted augmentations agree modulo `𝔪`. -/
theorem modTwistedAug_ringHom_eq_of_isPGroup (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ) (χ₁ χ₂ : Δ →* Rˣ) :
    (Ideal.Quotient.mk 𝔪).comp (twistedAug χ₁).toRingHom =
      (Ideal.Quotient.mk 𝔪).comp (twistedAug χ₂).toRingHom :=
  (modTwistedAug_ringHom_eq_iff 𝔪 χ₁ χ₂).mpr (char_sub_char_mem_of_isPGroup 𝔪 hΔ χ₁ χ₂)

/-- `R`-algebra homomorphism form of `modTwistedAug_ringHom_eq_of_isPGroup`. -/
theorem modTwistedAug_eq_of_isPGroup (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ) (χ₁ χ₂ : Δ →* Rˣ) :
    modTwistedAug 𝔪 χ₁ = modTwistedAug 𝔪 χ₂ :=
  AlgHom.ext fun x => RingHom.congr_fun (modTwistedAug_ringHom_eq_of_isPGroup 𝔪 hΔ χ₁ χ₂) x

/-- **Fundamental Lemma 2a (Equality of Mod-`𝔪` Character Ideals)**: when `IsPGroup ℓ Δ` and
`R ⧸ 𝔪` is reduced of prime characteristic `ℓ`, `modAugIdeal 𝔪 χ₁ = modAugIdeal 𝔪 χ₂` for all
characters `χ₁, χ₂ : Δ →* Rˣ`. -/
theorem modAugIdeal_eq_of_isPGroup (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ) (χ₁ χ₂ : Δ →* Rˣ) :
    modAugIdeal 𝔪 χ₁ = modAugIdeal 𝔪 χ₂ :=
  (modAugIdeal_eq_iff_forall_sub_mem 𝔪 χ₁ χ₂).mpr (char_sub_char_mem_of_isPGroup 𝔪 hΔ χ₁ χ₂)

/-- **Fundamental Lemma 2b (`modAugIdeal_eq_trivial`)**: when `IsPGroup ℓ Δ` and `R ⧸ 𝔪` is reduced
of prime characteristic `ℓ`, every character ideal `modAugIdeal 𝔪 χ` coincides with the untwisted
augmentation ideal `modAugIdeal 𝔪 1`. -/
theorem modAugIdeal_eq_trivial (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ) (χ : Δ →* Rˣ) :
    modAugIdeal 𝔪 χ = modAugIdeal 𝔪 1 :=
  modAugIdeal_eq_of_isPGroup 𝔪 hΔ χ 1

end ModAugmentationIdeals

section CommGroupPrimeUniqueness

/-- **Uniqueness of Prime Ideals of `R[Δ]` Above `𝔪` in Residue Characteristic `ℓ`**: for an
abelian `ℓ`-group `Δ`, any prime ideal `𝔓` of `MonoidAlgebra R Δ` with residue characteristic `ℓ`
contracting to a maximal ideal `𝔪` of `R` coincides with `modAugIdeal 𝔪 1`. -/
theorem eq_modAugIdeal_one_of_comap_eq {R Δ : Type*} [CommRing R] [CommGroup Δ]
    (𝔪 : Ideal R) [𝔪.IsMaximal] (𝔓 : Ideal (MonoidAlgebra R Δ)) [𝔓.IsPrime]
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP (MonoidAlgebra R Δ ⧸ 𝔓) ℓ] (hΔ : IsPGroup ℓ Δ)
    (hcomap : Ideal.comap (algebraMap R (MonoidAlgebra R Δ)) 𝔓 = 𝔪) :
    𝔓 = modAugIdeal 𝔪 1 := by
  have hle : modAugIdeal 𝔪 1 ≤ 𝔓 := by
    rw [modAugIdeal_eq_sup]
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap, hcomap]
    · rw [augIdeal_eq_span, Ideal.span_le]
      rintro y ⟨g, rfl⟩
      rw [MonoidHom.one_apply, Units.val_one]
      let φ : Δ →* MonoidAlgebra R Δ ⧸ 𝔓 :=
        (Ideal.Quotient.mk 𝔓).toMonoidHom.comp (MonoidAlgebra.of R Δ)
      have hg : Ideal.Quotient.mk 𝔓 (MonoidAlgebra.single g (1 : R)) = 1 :=
        monoidHom_eq_one_of_isPGroup hΔ φ g
      have h1 : Ideal.Quotient.mk 𝔓 (MonoidAlgebra.single (1 : Δ) (1 : R)) = 1 :=
        map_one (Ideal.Quotient.mk 𝔓)
      change MonoidAlgebra.single g 1 - MonoidAlgebra.single 1 1 ∈ 𝔓
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hg, h1, sub_self]
  exact ((isMaximal_modAugIdeal 𝔪 1).eq_of_le (Ideal.IsPrime.ne_top ‹_›) hle).symm

end CommGroupPrimeUniqueness

/-! ### Part IV: Concrete character producers (`p = 7, ℓ = 3` and `ℓ = 2`) and ideal sharpness -/

section ConcreteCharacterWitnesses

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Transfer of `CharP` across a ring isomorphism `A ≃+* B`. -/
theorem charP_of_ringEquiv {A B : Type*} [Semiring A] [Semiring B]
    (e : A ≃+* B) (p : ℕ) [CharP B p] : CharP A p where
  cast_eq_zero_iff n := by
    rw [← map_eq_zero_iff e.toRingHom e.injective, map_natCast, CharP.cast_eq_zero_iff B p]

/-- `Multiplicative (ZMod 3)` is a `3`-group. -/
theorem isPGroup_mult_zmod3 : IsPGroup 3 (Multiplicative (ZMod 3)) := by
  apply IsPGroup.of_card (n := 1)
  simp [Nat.card_eq_fintype_card]

/-- Reduction homomorphism `ZMod 9 →+* ZMod 3`. -/
def castZMod9To3 : ZMod 9 →+* ZMod 3 :=
  ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)

/-- Explicit kernel `ker castZMod9To3 = Ideal.span {(3 : ZMod 9)}`. -/
theorem ker_castZMod9To3 :
    RingHom.ker castZMod9To3 = Ideal.span {(3 : ZMod 9)} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton']
  revert x
  decide

/-- `Ideal.span {(3 : ZMod 9)}` is a maximal ideal of `ZMod 9`. -/
theorem isMaximal_span_three_zmod9 :
    (Ideal.span {(3 : ZMod 9)}).IsMaximal := by
  rw [← ker_castZMod9To3]
  exact RingHom.ker_isMaximal_of_surjective castZMod9To3
    (ZMod.ringHom_surjective castZMod9To3)

/-- The quotient `ZMod 9 ⧸ Ideal.span {(3 : ZMod 9)}` has characteristic `3`. -/
theorem charP_quotient_span_three_zmod9 :
    CharP (ZMod 9 ⧸ Ideal.span {(3 : ZMod 9)}) 3 := by
  let e : (ZMod 9 ⧸ Ideal.span {(3 : ZMod 9)}) ≃+* ZMod 3 :=
    (Ideal.quotientEquivAlgOfEq ℤ ker_castZMod9To3.symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective castZMod9To3))
  exact charP_of_ringEquiv e 3

/-- The order-`3` unit `4 = 1 + 3` in `(ZMod 9)ˣ` with inverse `7`. -/
def unitFourZMod9 : (ZMod 9)ˣ where
  val := 4
  inv := 7
  val_inv := by decide
  inv_val := by decide

/-- Concrete nontrivial order-`3` character `Multiplicative (ZMod 3) →* (ZMod 9)ˣ` sending
`ofAdd 1` to `4 ∈ (ZMod 9)ˣ`. -/
def zmod9OrderThreeChar : Multiplicative (ZMod 3) →* (ZMod 9)ˣ where
  toFun g := unitFourZMod9 ^ (Multiplicative.toAdd g).val
  map_one' := by decide
  map_mul' a b := by
    revert a b
    decide

/-- Value of `zmod9OrderThreeChar` at the generator `Multiplicative.ofAdd 1`. -/
@[scoped simp]
theorem zmod9OrderThreeChar_ofAdd_one :
    (zmod9OrderThreeChar (Multiplicative.ofAdd (1 : ZMod 3)) : ZMod 9) = 4 := by
  decide

/-- `zmod9OrderThreeChar` is nontrivial in `(ZMod 9)ˣ`. -/
theorem zmod9OrderThreeChar_ne_one :
    zmod9OrderThreeChar ≠ 1 := by
  intro h
  have hval :
      (zmod9OrderThreeChar (Multiplicative.ofAdd (1 : ZMod 3)) : ZMod 9) = 1 := by
    rw [h, MonoidHom.one_apply, Units.val_one]
  rw [zmod9OrderThreeChar_ofAdd_one] at hval
  revert hval
  decide

/-- Unreduced augmentation ideals of `zmod9OrderThreeChar` and `1` are distinct over `ZMod 9`. -/
theorem augIdeal_zmod9OrderThreeChar_ne_trivial :
    augIdeal zmod9OrderThreeChar ≠
      augIdeal (1 : Multiplicative (ZMod 3) →* (ZMod 9)ˣ) :=
  (augIdeal_eq_iff_char_eq zmod9OrderThreeChar 1).not.mpr zmod9OrderThreeChar_ne_one

/-- Modulo `Ideal.span {(3 : ZMod 9)}`, `zmod9OrderThreeChar` reduces identically to `1`. -/
theorem zmod9OrderThreeChar_mod_three_eq_one (g : Multiplicative (ZMod 3)) :
    Ideal.Quotient.mk (Ideal.span {(3 : ZMod 9)}) (zmod9OrderThreeChar g : ZMod 9) = 1 := by
  let _ : (Ideal.span {(3 : ZMod 9)}).IsMaximal := isMaximal_span_three_zmod9
  let _ : CharP (ZMod 9 ⧸ Ideal.span {(3 : ZMod 9)}) 3 := charP_quotient_span_three_zmod9
  exact char_mod_eq_one_of_isMaximal (Ideal.span {(3 : ZMod 9)})
    isPGroup_mult_zmod3 zmod9OrderThreeChar g

/-- Mod-`(3)` character-ideal equality for `zmod9OrderThreeChar` in `ZMod 9[C₃]`. -/
theorem modAugIdeal_zmod9OrderThreeChar_eq_trivial :
    modAugIdeal (Ideal.span {(3 : ZMod 9)}) zmod9OrderThreeChar =
      modAugIdeal (Ideal.span {(3 : ZMod 9)}) 1 := by
  let _ : (Ideal.span {(3 : ZMod 9)}).IsMaximal := isMaximal_span_three_zmod9
  let _ : CharP (ZMod 9 ⧸ Ideal.span {(3 : ZMod 9)}) 3 := charP_quotient_span_three_zmod9
  exact modAugIdeal_eq_trivial (Ideal.span {(3 : ZMod 9)})
    isPGroup_mult_zmod3 zmod9OrderThreeChar

/-- Explicit surjective `3`-Sylow tame-inertia quotient `(ZMod 7)ˣ →* Multiplicative (ZMod 3)` at
auxiliary prime `p = 7` (`p ≡ 1 (mod 3)`), mapping the primitive root `3 ∈ (ZMod 7)ˣ` to
`Multiplicative.ofAdd 1`. -/
def inertiaQuotientMod7 : (ZMod 7)ˣ →* Multiplicative (ZMod 3) where
  toFun u :=
    if (u : ZMod 7) = 1 ∨ (u : ZMod 7) = 6 then Multiplicative.ofAdd 0
    else if (u : ZMod 7) = 2 ∨ (u : ZMod 7) = 5 then Multiplicative.ofAdd 2
    else Multiplicative.ofAdd 1
  map_one' := by decide
  map_mul' a b := by
    revert a b
    decide

/-- Surjectivity of the `3`-Sylow tame-inertia quotient `inertiaQuotientMod7` at `p = 7`. -/
theorem inertiaQuotientMod7_surjective :
    Function.Surjective inertiaQuotientMod7 := by
  intro g
  revert g
  decide

/-- Concrete order-`3` Nebentypus character `(ZMod 7)ˣ →* (ZMod 9)ˣ` at auxiliary prime `p = 7` and
`ℓ = 3`, factoring through `Δ = Multiplicative (ZMod 3)`. -/
def nebentypusMod7Char : (ZMod 7)ˣ →* (ZMod 9)ˣ :=
  zmod9OrderThreeChar.comp inertiaQuotientMod7

/-- `nebentypusMod7Char` is nontrivial on `(ZMod 7)ˣ`, yet trivial modulo `(3)`. -/
theorem nebentypusMod7Char_ne_one_and_mod_three_eq_one :
    nebentypusMod7Char ≠ 1 ∧
      ∀ u : (ZMod 7)ˣ,
        Ideal.Quotient.mk (Ideal.span {(3 : ZMod 9)}) (nebentypusMod7Char u : ZMod 9) = 1 := by
  constructor
  · intro h
    apply zmod9OrderThreeChar_ne_one
    ext g
    rcases inertiaQuotientMod7_surjective g with ⟨u, rfl⟩
    exact congr_arg Units.val (DFunLike.congr_fun h u)
  · intro u
    exact zmod9OrderThreeChar_mod_three_eq_one (inertiaQuotientMod7 u)

/-- `Multiplicative (ZMod 2)` is a `2`-group. -/
theorem isPGroup_mult_zmod2 : IsPGroup 2 (Multiplicative (ZMod 2)) := by
  apply IsPGroup.of_card (n := 1)
  simp [Nat.card_eq_fintype_card]

/-- `Ideal.span {(2 : ℤ)}` is maximal in `ℤ`. -/
theorem isMaximal_span_two_int : (Ideal.span {(2 : ℤ)}).IsMaximal := by
  have hker : RingHom.ker (Int.castRingHom (ZMod 2)) = Ideal.span {(2 : ℤ)} :=
    ZMod.ker_intCastRingHom 2
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective (Int.castRingHom (ZMod 2))
    (ZMod.ringHom_surjective _)

/-- The quotient `ℤ ⧸ Ideal.span {(2 : ℤ)}` has characteristic `2`. -/
theorem charP_quotient_span_two_int :
    CharP (ℤ ⧸ Ideal.span {(2 : ℤ)}) 2 :=
  charP_of_ringEquiv (Int.quotientSpanNatEquivZMod 2) 2

/-- Characteristic-`0` sign character `Multiplicative (ZMod 2) →* ℤˣ` (`ofAdd 1 ↦ -1`). -/
def intSignChar : Multiplicative (ZMod 2) →* ℤˣ where
  toFun g := (-1 : ℤˣ) ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' a b := by
    fin_cases a
    · fin_cases b
      · rfl
      · rfl
    · fin_cases b
      · rfl
      · decide

/-- Value of `intSignChar` at `Multiplicative.ofAdd 1`. -/
@[scoped simp]
theorem intSignChar_ofAdd_one :
    (intSignChar (Multiplicative.ofAdd (1 : ZMod 2)) : ℤ) = -1 := by
  decide

/-- `intSignChar` is nontrivial over the characteristic-`0` integral domain `ℤ`. -/
theorem intSignChar_ne_one : intSignChar ≠ 1 := by
  intro h
  have hval : (intSignChar (Multiplicative.ofAdd (1 : ZMod 2)) : ℤ) = 1 := by
    rw [h, MonoidHom.one_apply, Units.val_one]
  rw [intSignChar_ofAdd_one] at hval
  omega

/-- Over `ℤ`, the integral ideals `augIdeal intSignChar` and `augIdeal 1` are distinct. -/
theorem augIdeal_intSignChar_ne_trivial :
    augIdeal intSignChar ≠ augIdeal (1 : Multiplicative (ZMod 2) →* ℤˣ) :=
  (augIdeal_eq_iff_char_eq intSignChar 1).not.mpr intSignChar_ne_one

/-- Modulo `Ideal.span {(2 : ℤ)}`, `intSignChar` and `1` determine the exact same maximal ideal of
`MonoidAlgebra ℤ (Multiplicative (ZMod 2))`. -/
theorem modAugIdeal_intSignChar_span_two_eq_trivial :
    modAugIdeal (Ideal.span {(2 : ℤ)}) intSignChar =
      modAugIdeal (Ideal.span {(2 : ℤ)}) 1 := by
  let _ : (Ideal.span {(2 : ℤ)}).IsMaximal := isMaximal_span_two_int
  let _ : CharP (ℤ ⧸ Ideal.span {(2 : ℤ)}) 2 := charP_quotient_span_two_int
  exact modAugIdeal_eq_trivial (Ideal.span {(2 : ℤ)}) isPGroup_mult_zmod2 intSignChar

/-- `Ideal.span {(3 : ℤ)}` is maximal in `ℤ` with residue characteristic `3`. -/
theorem isMaximal_span_three_int : (Ideal.span {(3 : ℤ)}).IsMaximal := by
  have hker : RingHom.ker (Int.castRingHom (ZMod 3)) = Ideal.span {(3 : ℤ)} :=
    ZMod.ker_intCastRingHom 3
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective (Int.castRingHom (ZMod 3))
    (ZMod.ringHom_surjective _)

/-- `Multiplicative (ZMod 2)` is NOT a `3`-group (`3 ∤ |Δ| = 2`). -/
theorem not_isPGroup_three_mult_zmod2 :
    ¬ IsPGroup 3 (Multiplicative (ZMod 2)) := by
  have hmod_all : ∀ n : ℕ, (3 ^ n) % 2 = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  intro hP
  rcases hP (Multiplicative.ofAdd (1 : ZMod 2)) with ⟨r, hr⟩
  have hodd : ¬ (2 ∣ 3 ^ r) := by
    have hmod := hmod_all r
    omega
  have hpow :
      (Multiplicative.ofAdd (1 : ZMod 2)) ^ (3 ^ r) =
        Multiplicative.ofAdd ((3 ^ r : ℕ) • (1 : ZMod 2)) :=
    (ofAdd_nsmul (3 ^ r) (1 : ZMod 2)).symm
  rw [hr] at hpow
  have hzero : ((3 ^ r : ℕ) : ZMod 2) = 0 := by
    have hadd : (3 ^ r : ℕ) • (1 : ZMod 2) = 0 :=
      Multiplicative.ofAdd.injective hpow.symm
    simpa only [nsmul_eq_mul, mul_one] using hadd
  exact hodd ((ZMod.natCast_eq_zero_iff (3 ^ r) 2).mp hzero)

/-- **Coprime-Order Sharpness (`3 ∤ |Δ| = 2`)**: modulo `Ideal.span {(3 : ℤ)}`, `intSignChar` and
`1` generate DISTINCT maximal ideals of `MonoidAlgebra ℤ (Multiplicative (ZMod 2))`. -/
theorem modAugIdeal_intSignChar_span_three_ne_trivial :
    modAugIdeal (Ideal.span {(3 : ℤ)}) intSignChar ≠
      modAugIdeal (Ideal.span {(3 : ℤ)}) 1 := by
  rw [ne_eq, modAugIdeal_eq_iff_forall_sub_mem]
  intro hall
  have h := hall (Multiplicative.ofAdd (1 : ZMod 2))
  rw [intSignChar_ofAdd_one, MonoidHom.one_apply, Units.val_one,
    Ideal.mem_span_singleton] at h
  omega

end ConcreteCharacterWitnesses

end NumberTheory.GaloisRepresentations.SylowAugmentationIdeal

end
