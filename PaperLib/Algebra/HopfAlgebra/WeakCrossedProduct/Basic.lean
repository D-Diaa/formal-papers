module

public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Algebra.CrossedProduct.Basic

/-!
# Weak Two-Cocycles and Weak Crossed-Product Algebras

Let `G` be a monoid acting by ring endomorphisms on a commutative ring `L` over a commutative
semiring `K` (`[MulSemiringAction G L] [SMulCommClass G K L]`). A normalized **weak `2`-cocycle**
(`PaperLib.Algebra.WeakTwoCocycle G L`) is a map `f : G → G → L` taking values in `L` itself —
rather than only in the unit group `Lˣ` — satisfying `f(1, τ) = 1`, `f(σ, 1) = 1`, and the cocycle
identity `f(σ, τ) * f(σ * τ, ρ) = (σ • f(τ, ρ)) * f(σ, τ * ρ)`.

Unlike unit-valued Galois `2`-cocycles, weak `2`-cocycles may vanish on pairs of group elements and
therefore form a commutative monoid (`CommMonoid`) rather than a group under pointwise
multiplication. Over an integral domain `L` and a group `G`, the set `{σ ∈ G | f(σ, σ⁻¹) ≠ 0}` is a
subgroup `f.inertialSubgroup : Subgroup G` along which `f` is nowhere-vanishing on either side
(`mul_inertial_ne_zero`, `inertial_mul_ne_zero`).

To any normalized weak `2`-cocycle `f` we attach its **weak crossed-product algebra**
`PaperLib.Algebra.WeakCrossedProduct K L G f`, a free left `L`-module with basis `basis K f σ`
(`σ : G`), associative `K`-algebra structure given on monomials by
`(x • u_σ) * (y • u_τ) = (x * (σ • y) * f(σ, τ)) • u_{σ * τ}`, multiplicative identity `u_1`,
coefficient `K`-algebra inclusion `inc K f : L →ₐ[K] WeakCrossedProduct K L G f`, and universal
property `lift`. When `G` is a group, a basis element `u_σ` is a unit in the weak crossed product
if and only if `f(σ, σ⁻¹)` is a unit in `L`. When `G = (L ≃ₐ[K] L)` and `f` is unit-valued,
`WeakCrossedProduct.equivCrossedProduct` identifies `WeakCrossedProduct K L (L ≃ₐ[K] L) f`
canonically with `TauCeti.CrossedProduct (f.toTwoCocycle hf)`.

## Main definitions

* `PaperLib.Algebra.WeakTwoCocycle`: normalized weak `2`-cocycles `G → G → L`, with pointwise
  `CommMonoid`.
* `PaperLib.Algebra.WeakTwoCocycle.IsNonzero`, `PaperLib.Algebra.WeakTwoCocycle.IsUnitValued`,
  `PaperLib.Algebra.WeakTwoCocycle.IsIdempotent`: nonvanishing, unit-valued, and `{0, 1}`-valued
  cocycles.
* `PaperLib.Algebra.WeakTwoCocycle.inertialSubgroup`: the subgroup `{σ ∈ G | f(σ, σ⁻¹) ≠ 0}` over a
  group `G` and integral domain `L`.
* `PaperLib.Algebra.WeakTwoCocycle.comap`, `PaperLib.Algebra.WeakTwoCocycle.restrict`,
  `PaperLib.Algebra.WeakTwoCocycle.ofTwoCocycle`, `PaperLib.Algebra.WeakTwoCocycle.toTwoCocycle`:
  pullback, subgroup restriction, and bridge with `TauCeti.TwoCocycle K L`.
* `PaperLib.Algebra.WeakCrossedProduct`: the associative unital `K`-algebra attached to `f`, with
  left `L`-basis `basis`, coefficient inclusion `inc`, universal map `lift`, basis-unit API
  `basisUnit`, comparison `equivCrossedProduct`, and complex-conjugation idempotent
  `complexConjIdempotent`.

## Main results

* `PaperLib.Algebra.WeakTwoCocycle.mul_inertial_ne_zero`,
  `PaperLib.Algebra.WeakTwoCocycle.inertial_mul_ne_zero`: two-sided nonvanishing along the
  inertial subgroup over an integral domain.
* `PaperLib.Algebra.WeakCrossedProduct.finrank_eq_finrank_mul_card`: rank formula over `K`.
* `PaperLib.Algebra.WeakCrossedProduct.isUnit_basis_iff`: `u_σ` is a unit iff `f(σ, σ⁻¹)` is a
  unit in `L`.

## References

* Darrell E. Haile, *On crossed product algebras arising from weak cocycles*, Journal of Algebra
  (1982), `doi:10.1016/0021-8693(82)90020-5`.
* Susan Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, AMS (1993), `doi:10.1090/cbms/082`.
* José M. Fernández Vilaboa, Ramón González Rodríguez, Ana Belén Rodríguez Raposo, *Preunits and
  weak crossed products*, Journal of Pure and Applied Algebra (2009),
  `doi:10.1016/j.jpaa.2009.04.005`.
-/

public section

universe u v w

namespace PaperLib.Algebra

open TauCeti

/-! ### 1. Normalized weak `2`-cocycles -/

/-- A normalized **weak `2`-cocycle** of a monoid `G` with values in a commutative `G`-ring `L`
is a map `f : G → G → L` normalized by `f(1, τ) = 1` and `f(σ, 1) = 1` and satisfying the cocycle
identity `f(σ, τ) * f(σ * τ, ρ) = (σ • f(τ, ρ)) * f(σ, τ * ρ)` in `L`. -/
@[ext]
structure WeakTwoCocycle (G : Type w) (L : Type v)
    [Monoid G] [CommRing L] [MulSemiringAction G L] where
  /-- The underlying curried function `(σ, τ) ↦ f(σ, τ)`. -/
  toFun : G → G → L
  /-- Left normalization: `f(1, τ) = 1` for all `τ : G`. -/
  map_one_left' : ∀ τ : G, toFun 1 τ = 1
  /-- Right normalization: `f(σ, 1) = 1` for all `σ : G`. -/
  map_one_right' : ∀ σ : G, toFun σ 1 = 1
  /-- Multiplicative `2`-cocycle identity in `L`:
  `f(σ, τ) * f(σ * τ, ρ) = (σ • f(τ, ρ)) * f(σ, τ * ρ)`. -/
  cocycle' : ∀ σ τ ρ : G, toFun σ τ * toFun (σ * τ) ρ = σ • toFun τ ρ * toFun σ (τ * ρ)

namespace WeakTwoCocycle

section Monoid

variable {G : Type w} {L : Type v} [Monoid G] [CommRing L] [MulSemiringAction G L]

@[simp, grind =] theorem toFun_one_left (f : WeakTwoCocycle G L) (τ : G) : f.toFun 1 τ = 1 :=
  f.map_one_left' τ

@[simp, grind =] theorem toFun_one_right (f : WeakTwoCocycle G L) (σ : G) : f.toFun σ 1 = 1 :=
  f.map_one_right' σ

/-- The weak `2`-cocycle identity `f(σ, τ) * f(σ * τ, ρ) = (σ • f(τ, ρ)) * f(σ, τ * ρ)`. -/
theorem cocycle (f : WeakTwoCocycle G L) (σ τ ρ : G) :
    f.toFun σ τ * f.toFun (σ * τ) ρ = σ • f.toFun τ ρ * f.toFun σ (τ * ρ) := f.cocycle' σ τ ρ

/-- Symmetric orientation `(σ • f(τ, ρ)) * f(σ, τ * ρ) = f(σ, τ) * f(σ * τ, ρ)` of `cocycle`. -/
theorem map_toFun_mul_toFun (f : WeakTwoCocycle G L) (σ τ ρ : G) :
    σ • f.toFun τ ρ * f.toFun σ (τ * ρ) = f.toFun σ τ * f.toFun (σ * τ) ρ :=
  (f.cocycle' σ τ ρ).symm

/-- The trivial normalized weak `2`-cocycle, constantly `1`. -/
instance : One (WeakTwoCocycle G L) :=
  ⟨⟨fun _ _ ↦ 1, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩⟩

/-- Pointwise multiplication `(f * g)(σ, τ) = f(σ, τ) * g(σ, τ)` of weak `2`-cocycles. -/
instance : Mul (WeakTwoCocycle G L) where
  mul f g := ⟨fun σ τ ↦ f.toFun σ τ * g.toFun σ τ, fun _ ↦ by simp, fun _ ↦ by simp,
    fun σ τ ρ ↦ by rw [mul_mul_mul_comm, f.cocycle, g.cocycle, smul_mul', mul_mul_mul_comm]⟩

/-- Pointwise natural power `(f ^ n)(σ, τ) = f(σ, τ) ^ n` of a weak `2`-cocycle. -/
instance : Pow (WeakTwoCocycle G L) ℕ where
  pow f n := ⟨fun σ τ ↦ f.toFun σ τ ^ n, fun _ ↦ by simp, fun _ ↦ by simp,
    fun σ τ ρ ↦ by rw [← mul_pow, f.cocycle, mul_pow, smul_pow']⟩

@[simp, grind =] theorem toFun_one (σ τ : G) : (1 : WeakTwoCocycle G L).toFun σ τ = 1 := (rfl)

@[simp, grind =] theorem toFun_mul (f g : WeakTwoCocycle G L) (σ τ : G) :
    (f * g).toFun σ τ = f.toFun σ τ * g.toFun σ τ := (rfl)

@[simp, grind =] theorem toFun_pow (f : WeakTwoCocycle G L) (n : ℕ) (σ τ : G) :
    (f ^ n).toFun σ τ = f.toFun σ τ ^ n := (rfl)

/-- Normalized weak `2`-cocycles form a commutative monoid under pointwise multiplication. -/
instance : CommMonoid (WeakTwoCocycle G L) :=
  Function.Injective.commMonoid WeakTwoCocycle.toFun (fun _ _ h ↦ WeakTwoCocycle.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- A weak `2`-cocycle `f` is **nowhere-zero** (`IsNonzero`) if `f(σ, τ) ≠ 0` for all `σ, τ : G`. -/
def IsNonzero (f : WeakTwoCocycle G L) : Prop := ∀ σ τ : G, f.toFun σ τ ≠ 0

theorem isNonzero_def (f : WeakTwoCocycle G L) :
    f.IsNonzero = (∀ σ τ : G, f.toFun σ τ ≠ 0) := (rfl)

@[grind =] theorem isNonzero_iff (f : WeakTwoCocycle G L) :
    f.IsNonzero ↔ ∀ σ τ : G, f.toFun σ τ ≠ 0 := Iff.rfl

/-- A weak `2`-cocycle `f` is **unit-valued** (`IsUnitValued`) if `IsUnit (f(σ, τ))` for all
`σ, τ : G`. -/
def IsUnitValued (f : WeakTwoCocycle G L) : Prop := ∀ σ τ : G, IsUnit (f.toFun σ τ)

theorem isUnitValued_def (f : WeakTwoCocycle G L) :
    f.IsUnitValued = (∀ σ τ : G, IsUnit (f.toFun σ τ)) := (rfl)

@[grind =] theorem isUnitValued_iff (f : WeakTwoCocycle G L) :
    f.IsUnitValued ↔ ∀ σ τ : G, IsUnit (f.toFun σ τ) := Iff.rfl

/-- A weak `2`-cocycle `f` is **idempotent** (`IsIdempotent`) if every value `f(σ, τ)` is `0` or
`1`. -/
def IsIdempotent (f : WeakTwoCocycle G L) : Prop := ∀ σ τ : G, f.toFun σ τ = 0 ∨ f.toFun σ τ = 1

theorem isIdempotent_def (f : WeakTwoCocycle G L) :
    f.IsIdempotent = (∀ σ τ : G, f.toFun σ τ = 0 ∨ f.toFun σ τ = 1) := (rfl)

theorem isIdempotent_iff (f : WeakTwoCocycle G L) :
    f.IsIdempotent ↔ ∀ σ τ : G, f.toFun σ τ = 0 ∨ f.toFun σ τ = 1 := Iff.rfl

/-- Every value of an idempotent weak `2`-cocycle is `0` or `1`. -/
theorem IsIdempotent.eq_zero_or_one {f : WeakTwoCocycle G L} (hf : f.IsIdempotent) (σ τ : G) :
    f.toFun σ τ = 0 ∨ f.toFun σ τ = 1 := hf σ τ

/-- An idempotent weak `2`-cocycle satisfies `f * f = f`. -/
theorem IsIdempotent.mul_self {f : WeakTwoCocycle G L} (hf : f.IsIdempotent) : f * f = f := by
  ext σ τ; rcases hf σ τ with h | h <;> simp [h]

@[simp] theorem isIdempotent_one : (1 : WeakTwoCocycle G L).IsIdempotent := fun _ _ ↦ Or.inr rfl

@[simp] theorem isUnitValued_one : (1 : WeakTwoCocycle G L).IsUnitValued := fun _ _ ↦ isUnit_one

/-- Pointwise products of unit-valued weak `2`-cocycles are unit-valued. -/
theorem IsUnitValued.mul {f g : WeakTwoCocycle G L}
    (hf : f.IsUnitValued) (hg : g.IsUnitValued) : (f * g).IsUnitValued :=
  fun σ τ ↦ (hf σ τ).mul (hg σ τ)

/-- Pointwise products of idempotent weak `2`-cocycles are idempotent. -/
theorem IsIdempotent.mul {f g : WeakTwoCocycle G L}
    (hf : f.IsIdempotent) (hg : g.IsIdempotent) : (f * g).IsIdempotent := fun σ τ ↦ by
  rcases hf σ τ with h0 | h1
  · exact Or.inl (by simp [h0])
  · exact (hg σ τ).elim (fun g0 ↦ Or.inl (by simp [g0])) fun g1 ↦ Or.inr (by simp [h1, g1])

end Monoid
section Nontrivial
variable {G : Type w} {L : Type v} [Monoid G] [CommRing L] [Nontrivial L] [MulSemiringAction G L]
@[simp] theorem isNonzero_one : (1 : WeakTwoCocycle G L).IsNonzero := fun _ _ ↦ one_ne_zero

/-- Over a nontrivial coefficient ring `L`, every unit-valued weak `2`-cocycle is nowhere-zero. -/
theorem IsUnitValued.isNonzero {f : WeakTwoCocycle G L} (hf : f.IsUnitValued) : f.IsNonzero :=
  fun σ τ ↦ (hf σ τ).ne_zero
end Nontrivial

section NoZeroDivisors
variable {G : Type w} {L : Type v}
  [Monoid G] [CommRing L] [NoZeroDivisors L] [MulSemiringAction G L]
/-- Over a ring without zero divisors, pointwise products of nowhere-zero weak `2`-cocycles are
nowhere-zero. -/
theorem IsNonzero.mul {f g : WeakTwoCocycle G L}
    (hf : f.IsNonzero) (hg : g.IsNonzero) : (f * g).IsNonzero :=
  fun σ τ ↦ mul_ne_zero (hf σ τ) (hg σ τ)
end NoZeroDivisors

section Group
variable {G : Type w} {L : Type v} [Group G] [CommRing L] [MulSemiringAction G L]

private lemma smul_ne_zero_of_ne_zero {σ : G} {x : L} (hx : x ≠ 0) : σ • x ≠ 0 :=
  fun h0 ↦ hx (by rw [← inv_smul_smul σ x, h0, smul_zero])

/-- Over a group `G`, evaluating the cocycle identity at `(σ, σ⁻¹, σ)` yields
`f(σ, σ⁻¹) = σ • f(σ⁻¹, σ)`. -/
theorem toFun_inv_self_eq (f : WeakTwoCocycle G L) (σ : G) :
    f.toFun σ σ⁻¹ = σ • f.toFun σ⁻¹ σ := by
  have h := f.cocycle σ σ⁻¹ σ
  rwa [mul_inv_cancel, inv_mul_cancel, f.toFun_one_left, f.toFun_one_right, mul_one, mul_one] at h

/-- Equivalent inverse-pair symmetry `σ⁻¹ • f(σ, σ⁻¹) = f(σ⁻¹, σ)` over a group `G`. -/
theorem inv_smul_toFun_self_inv (f : WeakTwoCocycle G L) (σ : G) :
    σ⁻¹ • f.toFun σ σ⁻¹ = f.toFun σ⁻¹ σ := by rw [f.toFun_inv_self_eq, inv_smul_smul]

/-- Over a group `G`, `f(σ⁻¹, σ)` is a unit in `L` if and only if `f(σ, σ⁻¹)` is a unit in `L`. -/
theorem isUnit_toFun_inv_self_iff (f : WeakTwoCocycle G L) (σ : G) :
    IsUnit (f.toFun σ⁻¹ σ) ↔ IsUnit (f.toFun σ σ⁻¹) :=
  ⟨fun h ↦ f.toFun_inv_self_eq σ ▸ h.map (MulSemiringAction.toRingHom G L σ),
    fun h ↦ f.inv_smul_toFun_self_inv σ ▸ h.map (MulSemiringAction.toRingHom G L σ⁻¹)⟩

private lemma toFun_right_ne_zero_of_inv_ne_zero (f : WeakTwoCocycle G L) (σ : G) {h : G}
    (hh : f.toFun h h⁻¹ ≠ 0) : f.toFun σ h ≠ 0 := by
  have hcoc := f.cocycle σ h h⁻¹; rw [mul_inv_cancel, f.toFun_one_right, mul_one] at hcoc
  exact left_ne_zero_of_mul (hcoc.symm ▸ smul_ne_zero_of_ne_zero hh)

private lemma toFun_inv_mem_aux (f : WeakTwoCocycle G L) {h : G}
    (hh : f.toFun h h⁻¹ ≠ 0) : f.toFun h⁻¹ (h⁻¹)⁻¹ ≠ 0 := by
  rw [inv_inv, ← f.inv_smul_toFun_self_inv]; exact smul_ne_zero_of_ne_zero hh

private lemma toFun_left_ne_zero_of_inv_ne_zero (f : WeakTwoCocycle G L) {h : G}
    (hh : f.toFun h h⁻¹ ≠ 0) (σ : G) : f.toFun h σ ≠ 0 := by
  have hcoc := f.cocycle h⁻¹ h σ; rw [inv_mul_cancel, f.toFun_one_left, mul_one] at hcoc
  have hsmul : h⁻¹ • f.toFun h σ ≠ 0 :=
    left_ne_zero_of_mul (hcoc ▸ inv_inv h ▸ toFun_inv_mem_aux f hh)
  exact fun h0 ↦ hsmul (by rw [h0, smul_zero])
end Group

section InertialSubgroup
variable {G : Type w} {L : Type v} [Group G] [CommRing L] [IsDomain L] [MulSemiringAction G L]

/-- The **inertial subgroup** `{σ ∈ G | f(σ, σ⁻¹) ≠ 0}` of a normalized weak `2`-cocycle `f`
over a group `G` and an integral domain `L`. -/
def inertialSubgroup (f : WeakTwoCocycle G L) : Subgroup G where
  carrier := {σ : G | f.toFun σ σ⁻¹ ≠ 0}
  one_mem' := by simp
  inv_mem' {h} hh := toFun_inv_mem_aux f hh
  mul_mem' {g h} hg hh := by
    change f.toFun (g * h) (g * h)⁻¹ ≠ 0; rw [mul_inv_rev]
    have hcoc := f.cocycle g h (h⁻¹ * g⁻¹)
    rw [← mul_assoc h h⁻¹ g⁻¹, mul_inv_cancel, one_mul] at hcoc
    exact right_ne_zero_of_mul (hcoc.symm ▸
      mul_ne_zero (smul_ne_zero_of_ne_zero (toFun_left_ne_zero_of_inv_ne_zero f hh _)) hg)

/-- Definitional characterization of the carrier of `WeakTwoCocycle.inertialSubgroup`. -/
theorem inertialSubgroup_def (f : WeakTwoCocycle G L) :
    (f.inertialSubgroup : Set G) = {σ : G | f.toFun σ σ⁻¹ ≠ 0} := (rfl)

@[simp, grind =] theorem mem_inertialSubgroup_iff (f : WeakTwoCocycle G L) {σ : G} :
    σ ∈ f.inertialSubgroup ↔ f.toFun σ σ⁻¹ ≠ 0 := Iff.rfl

/-- Right nonvanishing on `f.inertialSubgroup`: for `h ∈ f.inertialSubgroup` and every `σ : G`,
`f(σ, h) ≠ 0`. -/
theorem mul_inertial_ne_zero (f : WeakTwoCocycle G L) (σ : G) {h : G}
    (hh : h ∈ f.inertialSubgroup) : f.toFun σ h ≠ 0 := toFun_right_ne_zero_of_inv_ne_zero f σ hh

/-- Left nonvanishing on `f.inertialSubgroup`: for `h ∈ f.inertialSubgroup` and every `σ : G`,
`f(h, σ) ≠ 0`. -/
theorem inertial_mul_ne_zero (f : WeakTwoCocycle G L) {h : G}
    (hh : h ∈ f.inertialSubgroup) (σ : G) : f.toFun h σ ≠ 0 :=
  toFun_left_ne_zero_of_inv_ne_zero f hh σ

@[simp] theorem inertialSubgroup_one_eq_top : (1 : WeakTwoCocycle G L).inertialSubgroup = ⊤ := by
  ext; simp

/-- The inertial subgroup of `f` equals `⊤` if and only if `f` is nowhere-zero. -/
theorem inertialSubgroup_eq_top_iff (f : WeakTwoCocycle G L) :
    f.inertialSubgroup = ⊤ ↔ f.IsNonzero :=
  ⟨fun htop σ τ ↦ f.mul_inertial_ne_zero σ (htop ▸ Subgroup.mem_top τ),
    fun hf ↦ by ext σ; simpa using hf σ σ⁻¹⟩

end InertialSubgroup

section Comap

variable {G : Type w} {L : Type v} [Monoid G] [CommRing L] [MulSemiringAction G L]
  {G' : Type*} {M : Type*} [Monoid G'] [CommRing M] [MulSemiringAction G' M]
  {H : Type*} [FunLike H L M] [RingHomClass H L M]

/-- Pull back (**inflate**) a weak `2`-cocycle `f : WeakTwoCocycle G L` along a monoid homomorphism
`φ : G' →* G` and an equivariant ring homomorphism `ι : L →+* M` (`ι (φ g' • x) = g' • ι x`). -/
def comap (φ : G' →* G) (ι : H) (hφ : ∀ g' x, ι (φ g' • x) = g' • ι x)
    (f : WeakTwoCocycle G L) : WeakTwoCocycle G' M where
  toFun σ' τ' := ι (f.toFun (φ σ') (φ τ'))
  map_one_left' _ := by rw [map_one, f.toFun_one_left, map_one]
  map_one_right' _ := by rw [map_one, f.toFun_one_right, map_one]
  cocycle' σ' τ' ρ' := by
    have h := congrArg ι (f.cocycle (φ σ') (φ τ') (φ ρ'))
    rw [← map_mul φ, ← map_mul φ] at h; simpa only [map_mul, hφ] using h

variable (φ : G' →* G) (ι : H) (hφ : ∀ g' x, ι (φ g' • x) = g' • ι x)

@[simp, grind =] theorem comap_toFun (f : WeakTwoCocycle G L) (σ' τ' : G') :
    (f.comap φ ι hφ).toFun σ' τ' = ι (f.toFun (φ σ') (φ τ')) := (rfl)

/-- Definitional unfolding of `WeakTwoCocycle.comap`. -/
theorem comap_def (f : WeakTwoCocycle G L) :
    f.comap φ ι hφ = ⟨fun σ' τ' ↦ ι (f.toFun (φ σ') (φ τ')),
      fun _ ↦ by rw [map_one, f.toFun_one_left, map_one],
      fun _ ↦ by rw [map_one, f.toFun_one_right, map_one],
      fun σ' τ' ρ' ↦ by
        have h := congrArg ι (f.cocycle (φ σ') (φ τ') (φ ρ'))
        rw [← map_mul φ, ← map_mul φ] at h; simpa only [map_mul, hφ] using h⟩ := (rfl)

@[simp] theorem comap_one : (1 : WeakTwoCocycle G L).comap φ ι hφ = 1 := by ext; simp

@[simp] theorem comap_mul (f g : WeakTwoCocycle G L) :
    (f * g).comap φ ι hφ = f.comap φ ι hφ * g.comap φ ι hφ := by ext; simp

@[simp] theorem comap_pow (f : WeakTwoCocycle G L) (n : ℕ) :
    (f ^ n).comap φ ι hφ = f.comap φ ι hφ ^ n := by ext; simp

/-- Pulling back an idempotent weak `2`-cocycle yields an idempotent weak `2`-cocycle. -/
theorem comap_isIdempotent {f : WeakTwoCocycle G L} (hf : f.IsIdempotent) :
    (f.comap φ ι hφ).IsIdempotent := fun σ' τ' ↦
  (hf (φ σ') (φ τ')).elim (fun h0 ↦ Or.inl (by simp [h0])) fun h1 ↦ Or.inr (by simp [h1])

/-- Pulling back a unit-valued weak `2`-cocycle yields a unit-valued weak `2`-cocycle. -/
theorem comap_isUnitValued {f : WeakTwoCocycle G L} (hf : f.IsUnitValued) :
    (f.comap φ ι hφ).IsUnitValued := fun σ' τ' ↦ (hf (φ σ') (φ τ')).map ι

/-- Pulling back a nowhere-zero weak `2`-cocycle along an injective ring homomorphism `ι` yields a
nowhere-zero weak `2`-cocycle. -/
theorem comap_isNonzero (hι : Function.Injective ι) {f : WeakTwoCocycle G L} (hf : f.IsNonzero) :
    (f.comap φ ι hφ).IsNonzero := fun σ' τ' h0 ↦
  hf (φ σ') (φ τ') (hι (by rw [← comap_toFun φ ι hφ, h0, map_zero]))

end Comap

section ComapInertial

variable {G : Type w} {L : Type v} [Group G] [CommRing L] [IsDomain L] [MulSemiringAction G L]
  {G' : Type*} {M : Type*} [Group G'] [CommRing M] [IsDomain M] [MulSemiringAction G' M]
  {H : Type*} [FunLike H L M] [RingHomClass H L M]

/-- When `ι` is injective, `(f.comap φ ι hφ).inertialSubgroup = f.inertialSubgroup.comap φ`. -/
theorem inertialSubgroup_comap (φ : G' →* G) (ι : H) (hφ : ∀ g' x, ι (φ g' • x) = g' • ι x)
    (hι : Function.Injective ι) (f : WeakTwoCocycle G L) :
    (f.comap φ ι hφ).inertialSubgroup = f.inertialSubgroup.comap φ := by
  ext g'
  simp only [mem_inertialSubgroup_iff, Subgroup.mem_comap, comap_toFun, map_inv, ne_eq,
    map_eq_zero_iff ι hι]

end ComapInertial

section Restrict

variable {G : Type w} {L : Type v} [Group G] [CommRing L] [MulSemiringAction G L]

/-- Restrict a weak `2`-cocycle `f : WeakTwoCocycle G L` to a subgroup `M : Subgroup G`. -/
def restrict (M : Subgroup G) (f : WeakTwoCocycle G L) : WeakTwoCocycle M L :=
  f.comap M.subtype (RingHom.id L) (fun _ _ ↦ rfl)

/-- Definitional unfolding of `WeakTwoCocycle.restrict` via `WeakTwoCocycle.comap`. -/
theorem restrict_def (M : Subgroup G) (f : WeakTwoCocycle G L) :
    f.restrict M = f.comap M.subtype (RingHom.id L) (fun _ _ ↦ rfl) := (rfl)

@[simp, grind =] theorem restrict_toFun (M : Subgroup G) (f : WeakTwoCocycle G L) (σ τ : M) :
    (f.restrict M).toFun σ τ = f.toFun σ τ := (rfl)

@[simp] theorem restrict_one (M : Subgroup G) : (1 : WeakTwoCocycle G L).restrict M = 1 :=
  comap_one M.subtype (RingHom.id L) (fun _ _ ↦ rfl)

@[simp] theorem restrict_mul (M : Subgroup G) (f g : WeakTwoCocycle G L) :
    (f * g).restrict M = f.restrict M * g.restrict M :=
  comap_mul M.subtype (RingHom.id L) (fun _ _ ↦ rfl) f g

@[simp] theorem restrict_pow (M : Subgroup G) (f : WeakTwoCocycle G L) (n : ℕ) :
    (f ^ n).restrict M = f.restrict M ^ n :=
  comap_pow M.subtype (RingHom.id L) (fun _ _ ↦ rfl) f n

/-- Restricting an idempotent weak `2`-cocycle to a subgroup `M` preserves idempotency. -/
theorem isIdempotent_restrict (M : Subgroup G) {f : WeakTwoCocycle G L} (hf : f.IsIdempotent) :
    (f.restrict M).IsIdempotent := comap_isIdempotent M.subtype (RingHom.id L) (fun _ _ ↦ rfl) hf

end Restrict

section RestrictInertial

/-- Over an integral domain `L`, the restriction of `f` to its inertial subgroup is nowhere-zero. -/
theorem isNonzero_restrict_inertialSubgroup {G : Type w} {L : Type v}
    [Group G] [CommRing L] [IsDomain L] [MulSemiringAction G L] (f : WeakTwoCocycle G L) :
    (f.restrict f.inertialSubgroup).IsNonzero := fun σ τ ↦ f.mul_inertial_ne_zero σ τ.2

/-- Over a field `L`, the restriction of `f` to its inertial subgroup is unit-valued. -/
theorem isUnitValued_restrict_inertialSubgroup {G : Type w} {L : Type v}
    [Group G] [Field L] [MulSemiringAction G L] (f : WeakTwoCocycle G L) :
    (f.restrict f.inertialSubgroup).IsUnitValued :=
  fun σ τ ↦ IsUnit.mk0 _ (f.mul_inertial_ne_zero σ τ.2)

end RestrictInertial

section TwoCocycleBridge

variable {K : Type u} {L : Type v} [CommSemiring K] [CommRing L] [Algebra K L]

/-- View a Galois `2`-cocycle `c : TwoCocycle K L` normalized by `c(1, 1) = 1` as a normalized
weak `2`-cocycle on `L ≃ₐ[K] L` with values in `L`. -/
def ofTwoCocycle (c : TwoCocycle K L) (hc : c.toFun 1 1 = 1) : WeakTwoCocycle (L ≃ₐ[K] L) L :=
  ⟨fun σ τ ↦ c.toFun σ τ,
    fun _ ↦ by rw [c.toFun_one_left, hc, Units.val_one],
    fun _ ↦ by rw [c.toFun_one_right, hc, Units.val_one, map_one],
    fun σ τ ρ ↦ (c.map_toFun_mul_toFun σ τ ρ).symm⟩

@[simp, grind =] theorem ofTwoCocycle_toFun (c : TwoCocycle K L) (hc : c.toFun 1 1 = 1)
    (σ τ : L ≃ₐ[K] L) : (ofTwoCocycle c hc).toFun σ τ = c.toFun σ τ := (rfl)

theorem ofTwoCocycle_def (c : TwoCocycle K L) (hc : c.toFun 1 1 = 1) :
    ofTwoCocycle c hc = ⟨fun σ τ ↦ c.toFun σ τ,
      fun _ ↦ by rw [c.toFun_one_left, hc, Units.val_one],
      fun _ ↦ by rw [c.toFun_one_right, hc, Units.val_one, map_one],
      fun σ τ ρ ↦ (c.map_toFun_mul_toFun σ τ ρ).symm⟩ := (rfl)

/-- Every weak `2`-cocycle arising from `TwoCocycle K L` is unit-valued. -/
theorem isUnitValued_ofTwoCocycle (c : TwoCocycle K L) (hc : c.toFun 1 1 = 1) :
    (ofTwoCocycle c hc).IsUnitValued := fun σ τ ↦ (c.toFun σ τ).isUnit

@[simp] theorem ofTwoCocycle_one (hc : (1 : TwoCocycle K L).toFun 1 1 = 1) :
    ofTwoCocycle (1 : TwoCocycle K L) hc = 1 := by ext; simp

@[simp] theorem ofTwoCocycle_mul (c d : TwoCocycle K L)
    (hc : c.toFun 1 1 = 1) (hd : d.toFun 1 1 = 1) (hcd : (c * d).toFun 1 1 = 1) :
    ofTwoCocycle (c * d) hcd = ofTwoCocycle c hc * ofTwoCocycle d hd := by ext; simp

/-- Promote a unit-valued weak `2`-cocycle `f : WeakTwoCocycle (L ≃ₐ[K] L) L` to a unit-valued
Galois `2`-cocycle `TwoCocycle K L`. -/
noncomputable def toTwoCocycle (f : WeakTwoCocycle (L ≃ₐ[K] L) L) (hf : f.IsUnitValued) :
    TwoCocycle K L where
  toFun σ τ := (hf σ τ).unit
  isMulCocycle₂ σ τ ρ := Units.ext <| by
    simp only [Units.val_mul, IsUnit.unit_spec, AlgEquiv.smul_units_def, Units.coe_map,
      MonoidHom.coe_ofClass]
    rw [mul_comm (f.toFun (σ * τ) ρ), f.cocycle]; rfl

@[simp, grind =] theorem coe_toTwoCocycle_toFun (f : WeakTwoCocycle (L ≃ₐ[K] L) L)
    (hf : f.IsUnitValued) (σ τ : L ≃ₐ[K] L) :
    ((f.toTwoCocycle hf).toFun σ τ : L) = f.toFun σ τ := (hf σ τ).unit_spec

theorem toTwoCocycle_def (f : WeakTwoCocycle (L ≃ₐ[K] L) L) (hf : f.IsUnitValued)
    (σ τ : L ≃ₐ[K] L) :
    (f.toTwoCocycle hf).toFun σ τ = ((f.isUnitValued_iff.mp hf) σ τ).unit := (rfl)

@[simp] theorem toTwoCocycle_toFun_one_one (f : WeakTwoCocycle (L ≃ₐ[K] L) L)
    (hf : f.IsUnitValued) : (f.toTwoCocycle hf).toFun 1 1 = 1 := Units.ext (by simp)

theorem toTwoCocycle_toFun_one_right (f : WeakTwoCocycle (L ≃ₐ[K] L) L) (hf : f.IsUnitValued)
    (σ : L ≃ₐ[K] L) : (f.toTwoCocycle hf).toFun σ 1 = 1 := Units.ext (by simp)

@[simp] theorem toTwoCocycle_one (h1 : (1 : WeakTwoCocycle (L ≃ₐ[K] L) L).IsUnitValued) :
    (1 : WeakTwoCocycle (L ≃ₐ[K] L) L).toTwoCocycle h1 = 1 :=
  TwoCocycle.ext (funext₂ fun _ _ ↦ Units.ext (by simp))

@[simp] theorem toTwoCocycle_mul (f g : WeakTwoCocycle (L ≃ₐ[K] L) L)
    (hf : f.IsUnitValued) (hg : g.IsUnitValued) (hfg : (f * g).IsUnitValued) :
    (f * g).toTwoCocycle hfg = f.toTwoCocycle hf * g.toTwoCocycle hg :=
  TwoCocycle.ext (funext₂ fun _ _ ↦ Units.ext (by simp))

@[simp] theorem ofTwoCocycle_toTwoCocycle (f : WeakTwoCocycle (L ≃ₐ[K] L) L) (hf : f.IsUnitValued)
    (hc : (f.toTwoCocycle hf).toFun 1 1 = 1) :
    ofTwoCocycle (f.toTwoCocycle hf) hc = f := by ext; simp

@[simp] theorem toTwoCocycle_ofTwoCocycle (c : TwoCocycle K L) (hc : c.toFun 1 1 = 1)
    (hf : (ofTwoCocycle c hc).IsUnitValued) :
    (ofTwoCocycle c hc).toTwoCocycle hf = c :=
  TwoCocycle.ext (funext₂ fun _ _ ↦ Units.ext (by simp))

end TwoCocycleBridge

end WeakTwoCocycle

/-! ### 2. Weak crossed-product algebras (`Algebra.WeakCrossedProduct`) -/

/-- The **weak crossed-product algebra** `(L, G, f)` over `K` attached to a normalized weak
`2`-cocycle `f : WeakTwoCocycle G L`: the free left `L`-module with basis `u_σ` (`σ : G`) and
multiplication `(x • u_σ) * (y • u_τ) = (x * (σ • y) * f(σ, τ)) • u_{σ * τ}`. -/
@[ext]
structure WeakCrossedProduct (K : Type u) (L : Type v) (G : Type w)
    [CommSemiring K] [CommRing L] [Algebra K L] [Monoid G]
    [MulSemiringAction G L] [SMulCommClass G K L] (f : WeakTwoCocycle G L) where
  /-- Construct an element of the weak crossed product from its coordinates in the basis `u_σ`. -/
  ofFinsupp ::
  /-- The coordinates `σ ↦ a_σ` of an element in the basis `u_σ`. -/
  toFinsupp : G →₀ L

namespace WeakCrossedProduct

section Monoid

variable (K : Type u) {L : Type v} {G : Type w}
  [CommSemiring K] [CommRing L] [Algebra K L] [Monoid G]
  [MulSemiringAction G L] [SMulCommClass G K L] (f : WeakTwoCocycle G L)

/-- Coordinatewise additive abelian group structure on `WeakCrossedProduct K L G f`. -/
noncomputable instance : AddCommGroup (WeakCrossedProduct K L G f) :=
  Equiv.addCommGroup ⟨toFinsupp, ofFinsupp, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive equivalence between `WeakCrossedProduct K L G f` and its coordinate module `G →₀ L`. -/
def equivFinsupp : WeakCrossedProduct K L G f ≃+ (G →₀ L) :=
  ⟨⟨toFinsupp, ofFinsupp, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

theorem equivFinsupp_def :
    equivFinsupp K f = ⟨⟨toFinsupp, ofFinsupp, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ := (rfl)

@[simp, grind =] theorem equivFinsupp_apply (a : WeakCrossedProduct K L G f) :
    equivFinsupp K f a = a.toFinsupp := (rfl)

@[simp, grind =] theorem equivFinsupp_symm_apply (x : G →₀ L) :
    (equivFinsupp K f).symm x = ofFinsupp x := (rfl)

/-- Left `L`-module structure on `WeakCrossedProduct K L G f` transported from `G →₀ L`. -/
noncomputable instance : Module L (WeakCrossedProduct K L G f) := (equivFinsupp K f).module L

/-- `K`-module structure on `WeakCrossedProduct K L G f` transported from `G →₀ L`. -/
noncomputable instance : Module K (WeakCrossedProduct K L G f) := (equivFinsupp K f).module K

/-- Scalar tower compatibility between `K`, `L`, and `WeakCrossedProduct K L G f`. -/
instance : IsScalarTower K L (WeakCrossedProduct K L G f) where
  smul_assoc r x a := (equivFinsupp K f).injective (smul_assoc r x a.toFinsupp)

/-- The canonical left `L`-basis `u_σ` (`σ : G`) of `WeakCrossedProduct K L G f`. -/
noncomputable def basis : Module.Basis G L (WeakCrossedProduct K L G f) :=
  .ofRepr ((equivFinsupp K f).linearEquiv L)

theorem basis_def : basis K f = .ofRepr ((equivFinsupp K f).linearEquiv L) := (rfl)

/-- Multiplication on `WeakCrossedProduct K L G f`:
`(∑ x_σ • u_σ) * (∑ y_τ • u_τ) = ∑ (x_σ * (σ • y_τ) * f(σ, τ)) • u_{σ * τ}`. -/
noncomputable instance : Mul (WeakCrossedProduct K L G f) where
  mul a b := ((basis K f).repr a).sum fun σ x ↦ ((basis K f).repr b).sum fun τ y ↦
    (x * (σ • y) * f.toFun σ τ) • basis K f (σ * τ)

/-- The multiplicative identity `1 = u_1` of `WeakCrossedProduct K L G f`. -/
noncomputable instance : One (WeakCrossedProduct K L G f) := ⟨basis K f 1⟩

variable {K f}

theorem mul_def (a b : WeakCrossedProduct K L G f) :
    a * b = ((basis K f).repr a).sum fun σ x ↦ ((basis K f).repr b).sum fun τ y ↦
      (x * (σ • y) * f.toFun σ τ) • basis K f (σ * τ) := (rfl)

theorem one_def : (1 : WeakCrossedProduct K L G f) = basis K f 1 := (rfl)

@[simp] theorem smul_basis_mul_smul_basis (σ τ : G) (x y : L) :
    (x • basis K f σ) * (y • basis K f τ) =
      (x * (σ • y) * f.toFun σ τ) • basis K f (σ * τ) := by simp [mul_def, Finsupp.smul_single]

/-- Additive induction principle along the `L`-basis `basis K f`. -/
@[elab_as_elim]
theorem induction_on {motive : WeakCrossedProduct K L G f → Prop}
    (a : WeakCrossedProduct K L G f) (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul_basis : ∀ (σ : G) (x : L), motive (x • basis K f σ)) : motive a := by
  rw [← (basis K f).repr.symm_apply_apply a]
  induction (basis K f).repr a using Finsupp.induction_linear with
  | zero => simpa using zero
  | add p q hp hq => simpa using add _ _ hp hq
  | single σ x => simpa using smul_basis σ x

/-- Non-unital non-associative ring structure on `WeakCrossedProduct K L G f`. -/
noncomputable instance : NonUnitalNonAssocRing (WeakCrossedProduct K L G f) where
  zero_mul a := by simp [mul_def]
  mul_zero a := by simp [mul_def]
  left_distrib a b d := by
    simp only [mul_def, map_add, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun σ _ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp) fun τ x y ↦ ?_
    simp only [smul_add, mul_add, add_mul, add_smul]
  right_distrib a b d := by
    simp only [mul_def, map_add]
    refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun σ x y ↦ ?_
    simp only [add_mul, add_smul, Finsupp.sum_add]

/-- Associative non-unital ring structure on `WeakCrossedProduct K L G f`, derived from `f.cocycle`.
-/
noncomputable instance : NonUnitalRing (WeakCrossedProduct K L G f) where
  mul_assoc a b d := by
    induction a using induction_on with
    | zero => simp only [zero_mul]
    | add a a' ha ha' => simp only [add_mul, ha, ha']
    | smul_basis σ x =>
    induction b using induction_on with
    | zero => simp only [zero_mul, mul_zero]
    | add b b' hb hb' => simp only [add_mul, mul_add, hb, hb']
    | smul_basis τ y =>
    induction d using induction_on with
    | zero => simp only [mul_zero]
    | add d d' hd hd' => simp only [mul_add, hd, hd']
    | smul_basis ρ z =>
      rw [smul_basis_mul_smul_basis, smul_basis_mul_smul_basis, smul_basis_mul_smul_basis,
        smul_basis_mul_smul_basis, mul_assoc σ τ ρ]
      congr 1; rw [mul_smul σ τ z, smul_mul', smul_mul']
      linear_combination (x * (σ • y) * (σ • (τ • z))) * f.cocycle σ τ ρ

/-- Unital non-associative ring structure on `WeakCrossedProduct K L G f`. -/
noncomputable instance : NonAssocRing (WeakCrossedProduct K L G f) where
  one_mul a := by
    induction a using induction_on with
    | zero => simp only [mul_zero]
    | add a b ha hb => simp only [mul_add, ha, hb]
    | smul_basis σ x =>
      rw [one_def, ← one_smul L (basis K f 1), smul_basis_mul_smul_basis]; simp
  mul_one a := by
    induction a using induction_on with
    | zero => simp only [zero_mul]
    | add a b ha hb => simp only [add_mul, ha, hb]
    | smul_basis σ x =>
      rw [one_def, ← one_smul L (basis K f 1), smul_basis_mul_smul_basis]; simp

/-- Associative unital ring structure on `WeakCrossedProduct K L G f`. -/
noncomputable instance : Ring (WeakCrossedProduct K L G f) where
  __ := (inferInstance : NonUnitalRing (WeakCrossedProduct K L G f))
  __ := (inferInstance : NonAssocRing (WeakCrossedProduct K L G f))

/-- Left `L`-scalar multiplication associates with multiplication in `WeakCrossedProduct K L G f`.
-/
instance : IsScalarTower L (WeakCrossedProduct K L G f) (WeakCrossedProduct K L G f) where
  smul_assoc x a b := by
    simp only [smul_eq_mul]
    induction a using induction_on with
    | zero => simp
    | add a a' ha ha' => simp only [smul_add, add_mul, ha, ha']
    | smul_basis σ y =>
    induction b using induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [mul_add, smul_add, hb, hb']
    | smul_basis τ z => simp only [smul_smul, smul_basis_mul_smul_basis, mul_assoc]

/-- Base-semiring scalars from `K` commute with multiplication in `WeakCrossedProduct K L G f`. -/
instance : SMulCommClass K (WeakCrossedProduct K L G f) (WeakCrossedProduct K L G f) where
  smul_comm r a b := by
    simp only [smul_eq_mul]
    induction a using induction_on with
    | zero => simp
    | add a a' ha ha' => simp only [add_mul, smul_add, ha, ha']
    | smul_basis σ y =>
    induction b using induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [mul_add, smul_add, hb, hb']
    | smul_basis τ z =>
      rw [smul_basis_mul_smul_basis, ← algebraMap_smul L r, smul_smul,
        ← algebraMap_smul L r (z • basis K f τ), smul_smul, smul_basis_mul_smul_basis]
      congr 1
      have hcomm : σ • (algebraMap K L r * z) = algebraMap K L r * (σ • z) := by
        rw [← _root_.Algebra.smul_def, smul_comm σ r z, _root_.Algebra.smul_def]
      rw [hcomm]; ring

/-- `WeakCrossedProduct K L G f` is an associative `K`-algebra. -/
noncomputable instance : Algebra K (WeakCrossedProduct K L G f) :=
  _root_.Algebra.ofModule
    (fun r a b ↦ by rw [← algebraMap_smul L r a, smul_mul_assoc, algebraMap_smul])
    fun r a b ↦ mul_smul_comm r a b

variable (K f) in
/-- The `K`-algebra inclusion `x ↦ x • basis K f 1` of the coefficient ring `L` into
`WeakCrossedProduct K L G f`. -/
noncomputable def inc : L →ₐ[K] WeakCrossedProduct K L G f where
  toFun x := x • basis K f 1
  map_one' := by simp [one_def]
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp [add_smul]
  commutes' r := by
    rw [_root_.Algebra.algebraMap_eq_smul_one (A := WeakCrossedProduct K L G f), one_def,
      algebraMap_smul]

theorem inc_apply (x : L) : inc K f x = x • basis K f 1 := (rfl)

/-- The coefficient inclusion `inc K f` is injective. -/
theorem inc_injective : Function.Injective (inc K f) := fun _ _ h ↦ by
  simpa [inc_apply] using congrArg (fun a ↦ (basis K f).repr a 1) h

/-- Left scalar multiplication by `x : L` equals left multiplication by `inc K f x`. -/
theorem smul_def (x : L) (a : WeakCrossedProduct K L G f) : x • a = inc K f x * a := by
  induction a using induction_on with
  | zero => simp
  | add a b ha hb => simp only [smul_add, mul_add, ha, hb]
  | smul_basis σ y => simp [inc_apply, smul_smul]

@[simp] theorem basis_one : basis K f 1 = 1 := one_def.symm

@[simp] theorem basis_mul_inc (σ : G) (x : L) :
    basis K f σ * inc K f x = inc K f (σ • x) * basis K f σ := by
  rw [← smul_def, inc_apply, ← one_smul L (basis K f σ), smul_basis_mul_smul_basis]; simp

@[simp] theorem basis_mul_basis (σ τ : G) :
    basis K f σ * basis K f τ = inc K f (f.toFun σ τ) * basis K f (σ * τ) := by
  rw [← smul_def, ← one_smul L (basis K f σ), ← one_smul L (basis K f τ),
    smul_basis_mul_smul_basis]; simp

@[simp] theorem repr_mul_inc (a : WeakCrossedProduct K L G f) (x : L) (σ : G) :
    (basis K f).repr (a * inc K f x) σ = (basis K f).repr a σ * (σ • x) := by
  induction a using induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, Finsupp.add_apply, ha, hb]
  | smul_basis τ y =>
    rw [smul_mul_assoc, basis_mul_inc, ← smul_def, smul_smul]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    by_cases h : τ = σ
    · subst h; ring
    · simp [h]

section Lift

variable {R : Type*} [Semiring R] [Algebra K R]

/-- Universal property of `WeakCrossedProduct K L G f`: a `K`-algebra homomorphism `φ : L →ₐ[K] R`
and a map `u : G → R` satisfying `u σ * φ x = φ (σ • x) * u σ`,
`u σ * u τ = φ (f.toFun σ τ) * u (σ * τ)`, and `u 1 = 1` extend uniquely to a `K`-algebra
homomorphism `WeakCrossedProduct K L G f →ₐ[K] R`. -/
noncomputable def lift (φ : L →ₐ[K] R) (u : G → R)
    (hφ : ∀ σ x, u σ * φ x = φ (σ • x) * u σ)
    (hu : ∀ σ τ, u σ * u τ = φ (f.toFun σ τ) * u (σ * τ)) (hu₁ : u 1 = 1) :
    WeakCrossedProduct K L G f →ₐ[K] R :=
  have hsb (σ : G) (x : L) : (Finsupp.lsum K fun σ ↦
      LinearMap.mulRight K (u σ) ∘ₗ φ.toLinearMap) ((basis K f).repr (x • basis K f σ)) =
      φ x * u σ := by simp
  AlgHom.ofLinearMap ((Finsupp.lsum K fun σ ↦ LinearMap.mulRight K (u σ) ∘ₗ φ.toLinearMap) ∘ₗ
      (basis K f).repr.toLinearMap.restrictScalars K)
    (by
      rw [LinearMap.comp_apply, one_def, ← one_smul L (basis K f 1),
        LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, hsb, map_one, hu₁, mul_one])
    fun a b ↦ by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe]
      induction a using induction_on with
      | zero => simp
      | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']
      | smul_basis σ x =>
        induction b using induction_on with
        | zero => simp
        | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']
        | smul_basis τ y =>
          simp only [smul_basis_mul_smul_basis, hsb, map_mul, mul_assoc]
          rw [← hu, ← mul_assoc (φ (σ • y)), ← hφ]; simp only [mul_assoc]

variable (φ : L →ₐ[K] R) (u : G → R) (hφ : ∀ σ x, u σ * φ x = φ (σ • x) * u σ)
  (hu : ∀ σ τ, u σ * u τ = φ (f.toFun σ τ) * u (σ * τ)) (hu₁ : u 1 = 1)

/-- Coordinate formula for `WeakCrossedProduct.lift`. -/
theorem lift_def (a : WeakCrossedProduct K L G f) :
    lift φ u hφ hu hu₁ a = ((basis K f).repr a).sum fun σ x ↦ φ x * u σ := (rfl)

@[simp] theorem lift_smul_basis (σ : G) (x : L) :
    lift φ u hφ hu hu₁ (x • basis K f σ) = φ x * u σ := by simp [lift]

@[simp] theorem lift_basis (σ : G) : lift φ u hφ hu hu₁ (basis K f σ) = u σ := by
  rw [← one_smul L (basis K f σ), lift_smul_basis, map_one, one_mul]

@[simp] theorem lift_inc (x : L) : lift φ u hφ hu hu₁ (inc K f x) = φ x := by
  rw [inc_apply, lift_smul_basis, hu₁, mul_one]

/-- Two `K`-algebra homomorphisms out of `WeakCrossedProduct K L G f` are equal if they agree on
`inc K f` and on `basis K f`. -/
@[ext] theorem algHom_ext {F₁ F₂ : WeakCrossedProduct K L G f →ₐ[K] R}
    (hinc : ∀ x, F₁ (inc K f x) = F₂ (inc K f x))
    (hbasis : ∀ σ, F₁ (basis K f σ) = F₂ (basis K f σ)) : F₁ = F₂ :=
  AlgHom.ext fun a ↦ by
    induction a using induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul_basis σ x => rw [smul_def, map_mul, map_mul, hinc, hbasis]

/-- Uniqueness in the universal property of `WeakCrossedProduct K L G f`. -/
theorem lift_unique (F : WeakCrossedProduct K L G f →ₐ[K] R)
    (hinc : ∀ x, F (inc K f x) = φ x) (hbasis : ∀ σ, F (basis K f σ) = u σ) :
    F = lift φ u hφ hu hu₁ :=
  algHom_ext (fun x ↦ by rw [hinc, lift_inc]) fun σ ↦ by rw [hbasis, lift_basis]

end Lift

/-- Over a nontrivial coefficient ring `L`, `WeakCrossedProduct K L G f` is nontrivial. -/
instance [Nontrivial L] : Nontrivial (WeakCrossedProduct K L G f) :=
  Function.Injective.nontrivial (f := inc K f) inc_injective

/-- `WeakCrossedProduct K L G f` is a free left `L`-module with basis `basis K f`. -/
instance : Module.Free L (WeakCrossedProduct K L G f) := .of_basis (basis K f)

/-- When `G` is finite, `WeakCrossedProduct K L G f` is a finitely generated left `L`-module. -/
instance [Finite G] : Module.Finite L (WeakCrossedProduct K L G f) := .of_basis (basis K f)

/-- When `L` is finitely generated over `K` and `G` is finite, `WeakCrossedProduct K L G f` is a
finitely generated `K`-module. -/
instance [Module.Finite K L] [Finite G] : Module.Finite K (WeakCrossedProduct K L G f) :=
  .trans L (WeakCrossedProduct K L G f)

variable (K f) in
/-- When `K` satisfies `StrongRankCondition` and `L` is free over `K`,
`Module.finrank K (WeakCrossedProduct K L G f) = Module.finrank K L * Nat.card G`. -/
theorem finrank_eq_finrank_mul_card [StrongRankCondition K] [Module.Free K L] :
    Module.finrank K (WeakCrossedProduct K L G f) = Module.finrank K L * Nat.card G := by
  rcases subsingleton_or_nontrivial L with _ | _
  · have : Subsingleton (WeakCrossedProduct K L G f) := (equivFinsupp K f).toEquiv.subsingleton
    simp [Module.finrank_zero_of_subsingleton]
  rw [← Module.finrank_mul_finrank K L, Module.finrank_eq_nat_card_basis (basis K f)]
end Monoid

/-! ### 3. Invertible basis elements over groups -/

section BasisUnit

variable (K : Type u) {L : Type v} {G : Type w}
  [CommSemiring K] [CommRing L] [Algebra K L] [Group G]
  [MulSemiringAction G L] [SMulCommClass G K L] (f : WeakTwoCocycle G L)

private noncomputable def invFactorUnit {σ : G} (hσ : IsUnit (f.toFun σ σ⁻¹)) : Lˣ :=
  Units.map (MulSemiringAction.toRingHom G L σ⁻¹ : L →* L) hσ.unit

private lemma val_invFactorUnit {σ : G} (hσ : IsUnit (f.toFun σ σ⁻¹)) :
    (invFactorUnit f hσ : L) = f.toFun σ⁻¹ σ := by
  change σ⁻¹ • (hσ.unit : L) = f.toFun σ⁻¹ σ; rw [IsUnit.unit_spec, f.inv_smul_toFun_self_inv]

private lemma smul_val_inv_invFactorUnit {σ : G} (hσ : IsUnit (f.toFun σ σ⁻¹)) :
    σ • (↑(invFactorUnit f hσ)⁻¹ : L) = (↑hσ.unit⁻¹ : L) := by
  have hu : Units.map (MulSemiringAction.toRingHom G L σ : L →* L) (invFactorUnit f hσ) =
      hσ.unit := Units.ext <| by
    change σ • (invFactorUnit f hσ : L) = (hσ.unit : L)
    rw [val_invFactorUnit, ← f.toFun_inv_self_eq, IsUnit.unit_spec]
  simpa using congrArg (fun u : Lˣ ↦ (↑u⁻¹ : L)) hu

private lemma basis_mul_inv_smul_basis {σ : G} (hσ : IsUnit (f.toFun σ σ⁻¹)) :
    basis K f σ * ((σ⁻¹ • (↑hσ.unit⁻¹ : L)) • basis K f σ⁻¹) = 1 := by
  rw [← one_smul L (basis K f σ), smul_basis_mul_smul_basis, one_mul, smul_inv_smul,
    IsUnit.val_inv_mul, mul_inv_cancel, one_smul, one_def]

private lemma inv_smul_basis_mul_basis {σ : G} (hσ : IsUnit (f.toFun σ σ⁻¹)) :
    ((σ⁻¹ • (↑hσ.unit⁻¹ : L)) • basis K f σ⁻¹) * basis K f σ = 1 := by
  have hinv : σ⁻¹ • (↑hσ.unit⁻¹ : L) = (↑(invFactorUnit f hσ)⁻¹ : L) := by
    rw [← inv_smul_smul σ (↑(invFactorUnit f hσ)⁻¹ : L), smul_val_inv_invFactorUnit]
  rw [hinv, ← one_smul L (basis K f σ), smul_basis_mul_smul_basis, smul_one, mul_one,
    ← val_invFactorUnit f hσ, Units.inv_mul, inv_mul_cancel, one_smul, one_def]

/-- Over a group `G`, when `hσ : IsUnit (f.toFun σ σ⁻¹)` holds, `basis K f σ` is a two-sided unit
in `WeakCrossedProduct K L G f` with explicit inverse `(σ⁻¹ • ↑hσ.unit⁻¹) • basis K f σ⁻¹`. -/
noncomputable def basisUnit (σ : G) (hσ : IsUnit (f.toFun σ σ⁻¹)) :
    (WeakCrossedProduct K L G f)ˣ :=
  ⟨basis K f σ, (σ⁻¹ • (↑hσ.unit⁻¹ : L)) • basis K f σ⁻¹,
    basis_mul_inv_smul_basis K f hσ, inv_smul_basis_mul_basis K f hσ⟩

@[simp, grind =] theorem val_basisUnit (σ : G) (hσ : IsUnit (f.toFun σ σ⁻¹)) :
    (basisUnit K f σ hσ : WeakCrossedProduct K L G f) = basis K f σ := (rfl)

@[simp, grind =] theorem val_inv_basisUnit (σ : G) (hσ : IsUnit (f.toFun σ σ⁻¹)) :
    (↑(basisUnit K f σ hσ)⁻¹ : WeakCrossedProduct K L G f) =
      (σ⁻¹ • (↑hσ.unit⁻¹ : L)) • basis K f σ⁻¹ := (rfl)

/-- Definitional unfolding of `WeakCrossedProduct.basisUnit`. -/
theorem basisUnit_def (σ : G) (hσ : IsUnit (f.toFun σ σ⁻¹)) :
    basisUnit K f σ hσ =
      ⟨basis K f σ, (σ⁻¹ • (↑hσ.unit⁻¹ : L)) • basis K f σ⁻¹,
        by rw [← val_basisUnit K f σ hσ, ← val_inv_basisUnit K f σ hσ, Units.mul_inv],
        by rw [← val_basisUnit K f σ hσ, ← val_inv_basisUnit K f σ hσ, Units.inv_mul]⟩ :=
  Units.ext (val_basisUnit K f σ hσ)

/-- When `IsUnit (f.toFun σ σ⁻¹)`, `basis K f σ` is a unit in `WeakCrossedProduct K L G f`. -/
theorem isUnit_basis {σ : G} (hσ : IsUnit (f.toFun σ σ⁻¹)) : IsUnit (basis K f σ) :=
  (basisUnit K f σ hσ).isUnit

private lemma repr_basis_mul_one (σ : G) (b : WeakCrossedProduct K L G f) :
    (basis K f).repr (basis K f σ * b) 1 = (σ • (basis K f).repr b σ⁻¹) * f.toFun σ σ⁻¹ := by
  induction b using induction_on with
  | zero => simp
  | add b₁ b₂ hb₁ hb₂ =>
    simp only [mul_add, map_add, Finsupp.add_apply, smul_add, add_mul, hb₁, hb₂]
  | smul_basis τ y =>
    rw [← one_smul L (basis K f σ), smul_basis_mul_smul_basis, one_mul]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    by_cases hτ : τ = σ⁻¹
    · subst hτ; simp
    · have hmul : σ * τ ≠ 1 := fun h1 ↦ hτ (by rw [← inv_mul_cancel_left σ τ, h1, mul_one])
      rw [Finsupp.single_eq_of_ne (Ne.symm hmul), Finsupp.single_eq_of_ne (Ne.symm hτ)]; simp

/-- Over a group `G`, `basis K f σ` is a unit in `WeakCrossedProduct K L G f` iff `f.toFun σ σ⁻¹`
is a unit in `L`. -/
@[simp] theorem isUnit_basis_iff (σ : G) : IsUnit (basis K f σ) ↔ IsUnit (f.toFun σ σ⁻¹) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, isUnit_basis K f⟩
  have h1 : basis K f σ * (↑u⁻¹ : WeakCrossedProduct K L G f) = 1 := by rw [← hu, Units.mul_inv]
  have hcoord := congrArg (fun a ↦ (basis K f).repr a 1) h1
  rw [repr_basis_mul_one, one_def, Module.Basis.repr_self, Finsupp.single_eq_same] at hcoord
  exact IsUnit.of_mul_eq_one_right _ hcoord

end BasisUnit

/-! ### 4. Comparison with `TauCeti.CrossedProduct` for unit-valued weak `2`-cocycles -/

section EquivCrossedProduct

variable {K : Type u} {L : Type v} [CommSemiring K] [CommRing L] [Algebra K L]

private noncomputable def toCrossedProduct
    (f : WeakTwoCocycle (L ≃ₐ[K] L) L) (hf : f.IsUnitValued) :
    WeakCrossedProduct K L (L ≃ₐ[K] L) f →ₐ[K] CrossedProduct (f.toTwoCocycle hf) :=
  lift (CrossedProduct.inc (f.toTwoCocycle hf)) (CrossedProduct.basis (f.toTwoCocycle hf))
    (fun σ x ↦ CrossedProduct.basis_mul_inc σ x)
    (fun σ τ ↦ by rw [CrossedProduct.basis_mul_basis, WeakTwoCocycle.coe_toTwoCocycle_toFun])
    (by
      rw [CrossedProduct.basis_one, WeakTwoCocycle.coe_toTwoCocycle_toFun, f.toFun_one_left,
        map_one])

private noncomputable def fromCrossedProduct
    (f : WeakTwoCocycle (L ≃ₐ[K] L) L) (hf : f.IsUnitValued) :
    CrossedProduct (f.toTwoCocycle hf) →ₐ[K] WeakCrossedProduct K L (L ≃ₐ[K] L) f :=
  CrossedProduct.lift (inc K f) (basis K f)
    (fun σ x ↦ basis_mul_inc σ x)
    (fun σ τ ↦ by rw [basis_mul_basis, WeakTwoCocycle.coe_toTwoCocycle_toFun])
    (by rw [basis_one, WeakTwoCocycle.coe_toTwoCocycle_toFun, f.toFun_one_left, map_one])

/-- Canonical `K`-algebra isomorphism between `WeakCrossedProduct K L (L ≃ₐ[K] L) f` for a
unit-valued weak `2`-cocycle `f` and `TauCeti.CrossedProduct (f.toTwoCocycle hf)`. -/
noncomputable def equivCrossedProduct
    (f : WeakTwoCocycle (L ≃ₐ[K] L) L) (hf : f.IsUnitValued) :
    WeakCrossedProduct K L (L ≃ₐ[K] L) f ≃ₐ[K] CrossedProduct (f.toTwoCocycle hf) :=
  AlgEquiv.ofAlgHom (toCrossedProduct f hf) (fromCrossedProduct f hf)
    (CrossedProduct.algHom_ext (fun _ ↦ by simp [fromCrossedProduct, toCrossedProduct])
      fun _ ↦ by simp [fromCrossedProduct, toCrossedProduct])
    (algHom_ext (fun _ ↦ by simp [fromCrossedProduct, toCrossedProduct])
      fun _ ↦ by simp [fromCrossedProduct, toCrossedProduct])

@[simp] theorem equivCrossedProduct_basis (f : WeakTwoCocycle (L ≃ₐ[K] L) L) (hf : f.IsUnitValued)
    (σ : L ≃ₐ[K] L) :
    equivCrossedProduct f hf (basis K f σ) = CrossedProduct.basis (f.toTwoCocycle hf) σ := by
  change toCrossedProduct f hf _ = _; rw [toCrossedProduct, lift_basis]

@[simp] theorem equivCrossedProduct_inc (f : WeakTwoCocycle (L ≃ₐ[K] L) L) (hf : f.IsUnitValued)
    (x : L) :
    equivCrossedProduct f hf (inc K f x) = CrossedProduct.inc (f.toTwoCocycle hf) x := by
  change toCrossedProduct f hf _ = _; rw [toCrossedProduct, lift_inc]

@[simp] theorem equivCrossedProduct_smul (f : WeakTwoCocycle (L ≃ₐ[K] L) L) (hf : f.IsUnitValued)
    (x : L) (a : WeakCrossedProduct K L (L ≃ₐ[K] L) f) :
    equivCrossedProduct f hf (x • a) = x • equivCrossedProduct f hf a := by
  rw [smul_def, map_mul, equivCrossedProduct_inc, CrossedProduct.smul_def]

@[simp] theorem equivCrossedProduct_symm_basis (f : WeakTwoCocycle (L ≃ₐ[K] L) L)
    (hf : f.IsUnitValued) (σ : L ≃ₐ[K] L) :
    (equivCrossedProduct f hf).symm (CrossedProduct.basis (f.toTwoCocycle hf) σ) = basis K f σ := by
  change fromCrossedProduct f hf _ = _; rw [fromCrossedProduct, CrossedProduct.lift_basis]

@[simp] theorem equivCrossedProduct_symm_inc (f : WeakTwoCocycle (L ≃ₐ[K] L) L)
    (hf : f.IsUnitValued) (x : L) :
    (equivCrossedProduct f hf).symm (CrossedProduct.inc (f.toTwoCocycle hf) x) = inc K f x := by
  change fromCrossedProduct f hf _ = _; rw [fromCrossedProduct, CrossedProduct.lift_inc]

@[simp] theorem equivCrossedProduct_symm_smul (f : WeakTwoCocycle (L ≃ₐ[K] L) L)
    (hf : f.IsUnitValued) (x : L) (a : CrossedProduct (f.toTwoCocycle hf)) :
    (equivCrossedProduct f hf).symm (x • a) = x • (equivCrossedProduct f hf).symm a := by
  rw [CrossedProduct.smul_def, map_mul, equivCrossedProduct_symm_inc, smul_def]

end EquivCrossedProduct
end WeakCrossedProduct

/-! ### 5. Concrete idempotent weak `2`-cocycle witness on `ℂ/ℝ` -/

section ComplexWitness

private lemma complex_conjAe_ne_one : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1 := by
  intro h
  have him := congrArg (fun φ : ℂ ≃ₐ[ℝ] ℂ ↦ (φ Complex.I).im) h
  simp only [Complex.conjAe_coe, Complex.conj_I, Complex.neg_im, Complex.I_im,
    AlgEquiv.one_apply] at him
  norm_num at him

/-- The concrete idempotent weak `2`-cocycle on `ℂ ≃ₐ[ℝ] ℂ` with coefficients in `ℂ` sending
`(σ, τ)` to `1` when `σ = 1` or `τ = 1` and to `0` otherwise (in particular vanishing at
`(Complex.conjAe, Complex.conjAe)`). -/
noncomputable def WeakTwoCocycle.complexConjIdempotent : WeakTwoCocycle (ℂ ≃ₐ[ℝ] ℂ) ℂ where
  toFun σ τ := @ite _ (σ = 1 ∨ τ = 1) (Classical.propDecidable _) 1 0
  map_one_left' _ := by classical simp
  map_one_right' _ := by classical simp
  cocycle' σ τ ρ := by
    classical
    by_cases hσ : σ = 1
    · subst hσ; simp
    · by_cases hτ : τ = 1
      · subst hτ; simp
      · by_cases hρ : ρ = 1
        · subst hρ; simp
        · simp [hσ, hτ, hρ]

theorem WeakTwoCocycle.complexConjIdempotent_toFun (σ τ : ℂ ≃ₐ[ℝ] ℂ) :
    WeakTwoCocycle.complexConjIdempotent.toFun σ τ =
      @ite _ (σ = 1 ∨ τ = 1) (Classical.propDecidable _) 1 0 := (rfl)

/-- `WeakTwoCocycle.complexConjIdempotent` is an idempotent weak `2`-cocycle. -/
theorem WeakTwoCocycle.isIdempotent_complexConjIdempotent :
    WeakTwoCocycle.complexConjIdempotent.IsIdempotent := by
  classical intro σ τ; by_cases h : σ = 1 ∨ τ = 1
  · exact Or.inr (by simp [WeakTwoCocycle.complexConjIdempotent_toFun, h])
  · exact Or.inl (by simp [WeakTwoCocycle.complexConjIdempotent_toFun, h])

@[simp] theorem WeakTwoCocycle.complexConjIdempotent_toFun_conjAe :
    WeakTwoCocycle.complexConjIdempotent.toFun Complex.conjAe Complex.conjAe = 0 := by
  classical simp [WeakTwoCocycle.complexConjIdempotent_toFun, complex_conjAe_ne_one]

@[simp] theorem WeakTwoCocycle.inertialSubgroup_complexConjIdempotent :
    WeakTwoCocycle.complexConjIdempotent.inertialSubgroup = ⊥ := by
  classical ext σ
  simp [WeakTwoCocycle.mem_inertialSubgroup_iff, WeakTwoCocycle.complexConjIdempotent_toFun]

/-- Concrete witness that `WeakCrossedProduct ℝ ℂ (ℂ ≃ₐ[ℝ] ℂ) WeakTwoCocycle.complexConjIdempotent`
is nontrivial, noncommutative, and possesses a nonzero nilpotent basis element
`basis ℝ WeakTwoCocycle.complexConjIdempotent Complex.conjAe` whose square is `0`, separating weak
crossed products from classical Galois crossed products over fields. -/
private theorem WeakCrossedProduct.complexConjIdempotent_nilpotent_witness :
    let e := WeakTwoCocycle.complexConjIdempotent
    let u := WeakCrossedProduct.basis ℝ e Complex.conjAe
    u ≠ 0 ∧ u ^ 2 = 0 ∧
      WeakCrossedProduct.inc ℝ e Complex.I * u ≠ u * WeakCrossedProduct.inc ℝ e Complex.I := by
  refine ⟨(WeakCrossedProduct.basis ℝ WeakTwoCocycle.complexConjIdempotent).ne_zero Complex.conjAe,
    by rw [sq, WeakCrossedProduct.basis_mul_basis,
      WeakTwoCocycle.complexConjIdempotent_toFun_conjAe, map_zero, zero_mul], fun hcomm ↦ ?_⟩
  rw [WeakCrossedProduct.basis_mul_inc] at hcomm
  have hsmul : (Complex.conjAe • Complex.I : ℂ) = -Complex.I := by
    change Complex.conjAe Complex.I = -Complex.I; rw [Complex.conjAe_coe, Complex.conj_I]
  rw [hsmul, ← WeakCrossedProduct.smul_def, ← WeakCrossedProduct.smul_def] at hcomm
  have hcoord := congrArg (fun a ↦
    ((WeakCrossedProduct.basis ℝ WeakTwoCocycle.complexConjIdempotent).repr a
      Complex.conjAe).im) hcomm
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same, Complex.neg_im, Complex.I_im] at hcoord
  norm_num at hcoord

end ComplexWitness
end PaperLib.Algebra
