module

public import Mathlib.Data.Rat.Cast.Defs
public import TauCeti.Algebra.GroupWithZero.Range

/-!
# Canonical factorization and fraction calculus for `ValueGroup₀`

For a monoid-with-zero homomorphism `f : A →*₀ B` into a group with zero, Mathlib constructs the
subgroup `f.valueGroup ≤ Bˣ` and its zero-adjoined group `ValueGroup₀ f = WithZero f.valueGroup`
together with `ValueGroup₀.restrict₀ f : A →*₀ ValueGroup₀ f` and
`ValueGroup₀.embedding : ValueGroup₀ f →*₀ B`. Building on `TauCeti`'s `ValueGroup₀.embedding_coe`,
this module establishes the canonical `MonoidWithZeroHom` factorization, universal subgroup bound,
multiplicative isomorphism `A ≃* ValueGroup₀ f` for injective homomorphisms out of a group with
zero, and the unconditional fraction calculus for `ValueGroup₀.mk f r s` when `B` is commutative.

## Main declarations

* `MonoidWithZeroHom.ValueGroup₀.embedding_comp_restrict₀`: bundled factorization
  `ValueGroup₀.embedding.comp (ValueGroup₀.restrict₀ f) = f`.
* `MonoidWithZeroHom.ValueGroup₀.embedding_eq_one_iff`: `ValueGroup₀.embedding x = 1 ↔ x = 1`.
* `MonoidWithZeroHom.valueGroup_le_iff`: universal property `f.valueGroup ≤ S` iff every nonzero
  image `Units.mk0 (f a) ha` lies in `S`.
* `MonoidWithZeroHom.ValueGroup₀.equivOfInjective`: multiplicative equivalence
  `A ≃* ValueGroup₀ f` induced by an injective `f : A →*₀ B` between groups with zero.
* `MonoidWithZeroHom.ValueGroup₀.equivOfInjective_def`: unfolding equation for `equivOfInjective`.
* `MonoidWithZeroHom.ValueGroup₀.equivOfInjective_apply`: evaluation of `equivOfInjective` as
  `ValueGroup₀.restrict₀ f`.
* `MonoidWithZeroHom.ValueGroup₀.coe_equivOfInjective`: coercion of `equivOfInjective` to
  `A →*₀ ValueGroup₀ f` equals `ValueGroup₀.restrict₀ f`.
* `MonoidWithZeroHom.ValueGroup₀.embedding_equivOfInjective`:
  `embedding (equivOfInjective hf a) = f a`.
* `MonoidWithZeroHom.ValueGroup₀.apply_equivOfInjective_symm`:
  `f ((equivOfInjective hf).symm x) = ValueGroup₀.embedding x`.
* `MonoidWithZeroHom.ValueGroup₀.embedding_mk`: unconditional evaluation
  `ValueGroup₀.embedding (ValueGroup₀.mk f r s) = f s / f r`.
* `MonoidWithZeroHom.ValueGroup₀.mk_eq_zero_iff`: `ValueGroup₀.mk f r s = 0 ↔ f r = 0 ∨ f s = 0`.
* `MonoidWithZeroHom.ValueGroup₀.mk_one_one`: `ValueGroup₀.mk f 1 1 = 1`.
* `MonoidWithZeroHom.ValueGroup₀.restrict₀_eq_mk`:
  `ValueGroup₀.restrict₀ f a = ValueGroup₀.mk f 1 a`.
* `MonoidWithZeroHom.ValueGroup₀.mk_mul_mk`: multiplication law for `ValueGroup₀.mk`.
* `MonoidWithZeroHom.ValueGroup₀.inv_mk`: inversion law
  `(ValueGroup₀.mk f r s)⁻¹ = ValueGroup₀.mk f s r`.
* `MonoidWithZeroHom.ValueGroup₀.mk_div_mk`: division law for `ValueGroup₀.mk`.
* `MonoidWithZeroHom.ValueGroup₀.mk_pow`: natural-power law for `ValueGroup₀.mk`.
* `MonoidWithZeroHom.ValueGroup₀.mk_mul_cancel_left`: cancellation of a nonzero left factor in
  `ValueGroup₀.mk`.
* `MonoidWithZeroHom.ValueGroup₀.mk_self`: `ValueGroup₀.mk f c c = 1` when `f c ≠ 0`.
* `MonoidWithZeroHom.ValueGroup₀.embedding_mk_intCast_witness`: `[Nontrivial]` non-vacuity witness
  evaluating `ValueGroup₀.mk` along `(Int.castRingHom ℚ).toMonoidWithZeroHom : ℤ →*₀ ℚ`.
-/

public section

namespace MonoidWithZeroHom

section Factorization

variable {A B : Type*} [MonoidWithZero A] [GroupWithZero B]

/-- The subgroup `f.valueGroup ≤ Bˣ` is contained in a subgroup `S ≤ Bˣ` if and only if every
nonzero value `f a` determines a unit in `S`. -/
theorem valueGroup_le_iff (f : A →*₀ B) (S : Subgroup Bˣ) :
    f.valueGroup ≤ S ↔ ∀ (a : A) (ha : f a ≠ 0), Units.mk0 (f a) ha ∈ S := by
  rw [valueGroup_def, Subgroup.closure_le]
  refine ⟨fun h a ha ↦ h ⟨a, Units.val_mk0 ha⟩, ?_⟩
  rintro h u ⟨a, ha⟩
  have ha₀ : f a ≠ 0 := ha.symm ▸ u.ne_zero
  have hu : Units.mk0 (f a) ha₀ = u := Units.ext ha
  exact hu ▸ h a ha₀

namespace ValueGroup₀

/-- Bundled factorization of `f : A →*₀ B` through `ValueGroup₀ f`. -/
@[simp, grind =]
theorem embedding_comp_restrict₀ (f : A →*₀ B) :
    ValueGroup₀.embedding.comp (ValueGroup₀.restrict₀ f) = f := by
  ext a
  exact embedding_restrict₀ a

/-- An element of `ValueGroup₀ f` embeds to `1` in `B` if and only if it is `1`. -/
@[simp, grind =]
theorem embedding_eq_one_iff {f : A →*₀ B} {x : ValueGroup₀ f} :
    ValueGroup₀.embedding x = 1 ↔ x = 1 := by
  rw [← map_one (ValueGroup₀.embedding (f := f)), ValueGroup₀.embedding_inj]

end ValueGroup₀

end Factorization

section EquivOfInjective

namespace ValueGroup₀

variable {A B : Type*} [GroupWithZero A] [GroupWithZero B] {f : A →*₀ B}

/-- An injective monoid-with-zero homomorphism between groups with zero induces a multiplicative
equivalence onto its `ValueGroup₀`. -/
noncomputable def equivOfInjective (hf : Function.Injective f) : A ≃* ValueGroup₀ f :=
  MulEquiv.ofBijective (ValueGroup₀.restrict₀ f)
    ⟨fun _ _ h ↦ hf (ValueGroup₀.restrict₀_inj.mp h), ValueGroup₀.restrict₀_surjective f⟩

/-- Defining equation for `MonoidWithZeroHom.ValueGroup₀.equivOfInjective`. -/
theorem equivOfInjective_def (hf : Function.Injective f) :
    equivOfInjective hf =
      MulEquiv.ofBijective (ValueGroup₀.restrict₀ f)
        ⟨fun _ _ h ↦ hf (ValueGroup₀.restrict₀_inj.mp h), ValueGroup₀.restrict₀_surjective f⟩ := by
  rfl

/-- `MonoidWithZeroHom.ValueGroup₀.equivOfInjective` evaluates as `ValueGroup₀.restrict₀ f`. -/
@[simp, grind =]
theorem equivOfInjective_apply (hf : Function.Injective f) (a : A) :
    equivOfInjective hf a = ValueGroup₀.restrict₀ f a := by
  rfl

/-- Coercing `MonoidWithZeroHom.ValueGroup₀.equivOfInjective` to `A →*₀ ValueGroup₀ f` yields
`ValueGroup₀.restrict₀ f`. -/
@[simp]
theorem coe_equivOfInjective (hf : Function.Injective f) :
    (equivOfInjective hf : A →*₀ ValueGroup₀ f) = ValueGroup₀.restrict₀ f := by
  ext a
  rfl

/-- Applying `ValueGroup₀.embedding` after `equivOfInjective hf` recovers `f`. -/
@[grind =]
theorem embedding_equivOfInjective (hf : Function.Injective f) (a : A) :
    ValueGroup₀.embedding (equivOfInjective hf a) = f a := by
  simp

/-- Applying `f` after `(equivOfInjective hf).symm` equals `ValueGroup₀.embedding`. -/
@[simp, grind =]
theorem apply_equivOfInjective_symm (hf : Function.Injective f) (x : ValueGroup₀ f) :
    f ((equivOfInjective hf).symm x) = ValueGroup₀.embedding x := by
  rw [← embedding_equivOfInjective hf, (equivOfInjective hf).apply_symm_apply]

end ValueGroup₀

end EquivOfInjective

section MkCalculus

namespace ValueGroup₀

variable {A B : Type*} [MonoidWithZero A] [CommGroupWithZero B] (f : A →*₀ B)
  [DecidablePred fun b : B ↦ b = 0]

/-- The canonical embedding `ValueGroup₀ f →*₀ B` sends `ValueGroup₀.mk f r s` unconditionally to
the quotient `f s / f r` in `B` (including when `f r = 0` or `f s = 0`). -/
@[simp, grind =]
theorem embedding_mk (r s : A) :
    ValueGroup₀.embedding (ValueGroup₀.mk f r s) = f s / f r := by
  rcases eq_or_ne (f r) 0 with hr | hr
  · have hmk : ValueGroup₀.mk f r s = 0 := dite_eq_left (.inl hr)
    simp [hmk, hr]
  · rcases eq_or_ne (f s) 0 with hs | hs
    · have hmk : ValueGroup₀.mk f r s = 0 := dite_eq_left (.inr hs)
      simp [hmk, hs]
    · rw [mk_eq_of_ne_zero f r s hr hs, embedding_coe, valueGroup.mk_eq_div]

/-- `ValueGroup₀.mk f r s` vanishes if and only if `f r = 0` or `f s = 0`. -/
@[simp, grind =]
theorem mk_eq_zero_iff (r s : A) :
    ValueGroup₀.mk f r s = 0 ↔ f r = 0 ∨ f s = 0 := by
  rw [← ValueGroup₀.embedding_inj, map_zero, embedding_mk, div_eq_zero_iff, or_comm]

/-- `ValueGroup₀.mk f 1 1` equals `1`. -/
@[simp, grind =]
theorem mk_one_one : ValueGroup₀.mk f 1 1 = 1 := by
  apply ValueGroup₀.embedding_injective
  simp

/-- The corestriction `ValueGroup₀.restrict₀ f a` agrees with the formal fraction
`ValueGroup₀.mk f 1 a`. -/
theorem restrict₀_eq_mk (a : A) :
    ValueGroup₀.restrict₀ f a = ValueGroup₀.mk f 1 a := by
  apply ValueGroup₀.embedding_injective
  simp

/-- Multiplication of formal ratios in `ValueGroup₀ f` multiplies numerators and denominators. -/
@[simp, grind =]
theorem mk_mul_mk (r₁ s₁ r₂ s₂ : A) :
    ValueGroup₀.mk f r₁ s₁ * ValueGroup₀.mk f r₂ s₂ = ValueGroup₀.mk f (r₁ * r₂) (s₁ * s₂) := by
  apply ValueGroup₀.embedding_injective
  simp [div_mul_div_comm]

/-- Inversion of a formal ratio in `ValueGroup₀ f` swaps the two arguments. -/
@[simp, grind =]
theorem inv_mk (r s : A) :
    (ValueGroup₀.mk f r s)⁻¹ = ValueGroup₀.mk f s r := by
  apply ValueGroup₀.embedding_injective
  simp

/-- Division of formal ratios in `ValueGroup₀ f` cross-multiplies arguments. -/
@[simp, grind =]
theorem mk_div_mk (r₁ s₁ r₂ s₂ : A) :
    ValueGroup₀.mk f r₁ s₁ / ValueGroup₀.mk f r₂ s₂ = ValueGroup₀.mk f (r₁ * s₂) (s₁ * r₂) := by
  rw [div_eq_mul_inv, inv_mk, mk_mul_mk]

/-- Natural-number powers of `ValueGroup₀.mk f r s` raise both arguments to the `n`-th power. -/
@[simp, grind =]
theorem mk_pow (r s : A) (n : ℕ) :
    ValueGroup₀.mk f r s ^ n = ValueGroup₀.mk f (r ^ n) (s ^ n) := by
  apply ValueGroup₀.embedding_injective
  simp [div_pow]

/-- Cancelling a common left factor with nonzero image in `ValueGroup₀.mk`. -/
theorem mk_mul_cancel_left {c : A} (hc : f c ≠ 0) (r s : A) :
    ValueGroup₀.mk f (c * r) (c * s) = ValueGroup₀.mk f r s := by
  apply ValueGroup₀.embedding_injective
  simp [mul_div_mul_left _ _ hc]

/-- A formal fraction `ValueGroup₀.mk f c c` with `f c ≠ 0` equals `1`. -/
theorem mk_self {c : A} (hc : f c ≠ 0) :
    ValueGroup₀.mk f c c = 1 := by
  apply ValueGroup₀.embedding_injective
  simp [div_self hc]

end ValueGroup₀

end MkCalculus

section Witness

namespace ValueGroup₀

/-- Non-vacuity witness on the nontrivial canonical cast `(Int.castRingHom ℚ).toMonoidWithZeroHom :
ℤ →*₀ ℚ`: `ValueGroup₀.mk` sends `(2, 3)` to a nonzero element embedding to `3 / 2 : ℚ`, while
sending `(0, 3)` to `0`. -/
theorem embedding_mk_intCast_witness :
    let f : ℤ →*₀ ℚ := (Int.castRingHom ℚ).toMonoidWithZeroHom
    ValueGroup₀.mk f 2 3 ≠ 0 ∧
      ValueGroup₀.embedding (ValueGroup₀.mk f 2 3) = (3 / 2 : ℚ) ∧
      ValueGroup₀.mk f 0 3 = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [ne_eq, mk_eq_zero_iff]
    simp
  · rw [embedding_mk]
    simp
  · rw [mk_eq_zero_iff]
    left
    rfl

end ValueGroup₀

end Witness

end MonoidWithZeroHom
