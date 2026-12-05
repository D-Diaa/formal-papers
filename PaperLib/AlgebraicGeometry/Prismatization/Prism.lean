module

public import PaperLib.AlgebraicGeometry.Prismatization.WittCofree
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-!
# Bhatt–Scholze Prisms, Orientability, and Crystalline Prisms

Following Bhatt and Scholze, a *prism* at a prime `p` is a `δ`-ring `A` together with an
invertible ideal `I ⊆ A` such that `A` is derived `(p, I)`-complete and
`p ∈ I ⊔ Ideal.map (DeltaRing.frobeniusLift p) I`. We establish the inclusion of derived-complete
ideals in the Jacobson radical, bounded `p^∞`-torsion, the structure and orientation uniqueness of
orientable prisms, and crystalline prisms `(A, (p))` (including Witt vectors `𝕎 k` of perfect
`𝔽_p`-algebras).

## Main declarations

* `TauCeti.IsDerivedComplete.le_jacobson_bot`: if `R` is derived `I`-complete, then
  `I ≤ Ideal.jacobson ⊥`.
* `Module.HasBoundedPTorsion`: bounded `p^∞`-torsion predicate `∃ N, M[p^∞] = M[p^N]`, with
  torsion-free/bounded-exponent constructors, equivalence invariance, and `[Nontrivial]` witnesses.
* `Ideal.mem_nonZeroDivisors_iff_invertible_span`: a principal ideal `(d)` is an invertible
  `A`-module if and only if `d ∈ nonZeroDivisors A`.
* `IsPrism`, `IsBoundedPrism`, `IsOrientablePrism`, `IsCrystallinePrism`, `PrismHom`:
  Bhatt–Scholze prisms, bounded/orientable/crystalline specializations, and bundled prism morphisms.
* `isPrism_span_singleton_iff`, `IsPrism.span_singleton_eq_iff_existsUnique_unit_mul`:
  orientable prism criterion via distinguished elements and orientation uniqueness up to `Aˣ`.
* `IsPrism.of_crystalline`, `IsPrism.algebraZModQuotientSpanP`,
  `WittVector.instIsBoundedPrismSpanP`: crystalline prisms `(A, (p))` over `p`-torsion-free derived
  `(p)`-complete `δ`-rings, their `𝔽_p`-algebra Hodge–Tate quotients, and Witt vector prisms `𝕎 k`.
-/

public section

open scoped nonZeroDivisors TensorProduct DeltaRing

namespace TauCeti

/-- If a commutative ring `R` is derived `I`-complete, then `I` is contained in the Jacobson
radical `Ideal.jacobson ⊥` of `R`. -/
theorem IsDerivedComplete.le_jacobson_bot {R : Type*} [CommRing R] {I : Ideal R}
    (h : IsDerivedComplete I R) : I ≤ Ideal.jacobson ⊥ := by
  intro x hx
  rw [Ideal.jacobson_bot, Ring.mem_jacobson_iff]
  intro a
  have hax : -(a * x) ∈ I := I.neg_mem (I.mul_mem_left a hx)
  have hbij := h.bijective hax
  obtain ⟨s, hs⟩ := hbij.2 fun _ ↦ (1 : R)
  have hshift : telescope R (-(a * x)) (fun n ↦ s (n + 1)) = telescope R (-(a * x)) s := by
    ext n
    simpa only [telescope_apply] using (congr_fun hs (n + 1)).trans (congr_fun hs n).symm
  have hs0 : s 0 - -(a * x) * s 0 = 1 := by
    have h0 := congr_fun hs 0
    have h10 : s 1 = s 0 := congr_fun (hbij.1 hshift) 0
    simpa only [telescope_apply, smul_eq_mul, h10] using h0
  exact IsUnit.of_mul_eq_one (s 0) (by linear_combination hs0)

end TauCeti

namespace Module

/-- An additive commutative monoid `M` has *bounded `p^∞`-torsion* if there exists `N : ℕ` such
that every element annihilated by some power `p ^ k` is already annihilated by `p ^ N`. -/
class HasBoundedPTorsion (p : ℕ) (M : Type*) [AddCommMonoid M] : Prop where
  /-- Uniform exponent `N` bounding all `p`-power torsion in `M`. -/
  exists_bound : ∃ N : ℕ, ∀ m : M, (∃ k : ℕ, (p ^ k) • m = 0) → (p ^ N) • m = 0

section HasBoundedPTorsionAPI
variable {p : ℕ} {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- Unfolding characterization of `Module.HasBoundedPTorsion p M`. -/
@[grind =] theorem hasBoundedPTorsion_iff :
    HasBoundedPTorsion p M ↔ ∃ B : ℕ, ∀ m : M, (∃ k : ℕ, (p ^ k) • m = 0) → (p ^ B) • m = 0 :=
  ⟨fun h ↦ h.exists_bound, fun h ↦ ⟨h⟩⟩

/-- Every `Subsingleton` additive monoid has bounded `p^∞`-torsion with bound `0`. -/
instance instHasBoundedPTorsionOfSubsingleton [Subsingleton M] : HasBoundedPTorsion p M :=
  ⟨⟨0, fun _ _ ↦ Subsingleton.elim _ _⟩⟩

/-- If scalar multiplication by `p` has trivial kernel on `M`, then `M` has bounded `p^∞`-torsion
with bound `0`. -/
theorem HasBoundedPTorsion.of_torsionFree (hreg : ∀ m : M, p • m = 0 → m = 0) :
    HasBoundedPTorsion p M := by
  refine ⟨⟨0, fun m ⟨k, hk⟩ ↦ ?_⟩⟩
  rw [pow_zero, one_smul]
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    apply ih
    apply hreg
    rwa [← mul_nsmul, ← pow_succ]

/-- If `(p ^ B) • m = 0` for every `m : M`, then `M` has bounded `p^∞`-torsion with bound `B`. -/
theorem HasBoundedPTorsion.of_pow_nsmul_eq_zero (B : ℕ) (hB : ∀ m : M, (p ^ B) • m = 0) :
    HasBoundedPTorsion p M :=
  ⟨⟨B, fun m _ ↦ hB m⟩⟩

/-- If `p • m = 0` for every `m : M`, then `M` has bounded `p^∞`-torsion with bound `1`. -/
theorem HasBoundedPTorsion.of_nsmul_eq_zero (hp : ∀ m : M, p • m = 0) : HasBoundedPTorsion p M :=
  of_pow_nsmul_eq_zero 1 fun m ↦ by rw [pow_one]; exact hp m

/-- Any semiring of characteristic `p` has bounded `p^∞`-torsion (with bound `1`). -/
theorem HasBoundedPTorsion.of_charP {R : Type*} [Semiring R] [CharP R p] :
    HasBoundedPTorsion p R :=
  of_nsmul_eq_zero fun r ↦ by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-- Bounded `p^∞`-torsion transfers across additive equivalences. -/
theorem HasBoundedPTorsion.congr (e : M ≃+ N) :
    HasBoundedPTorsion p M ↔ HasBoundedPTorsion p N := by
  rw [hasBoundedPTorsion_iff, hasBoundedPTorsion_iff]
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨B, fun n ⟨k, hk⟩ ↦ ?_⟩, fun ⟨B, hB⟩ ↦ ⟨B, fun m ⟨k, hk⟩ ↦ ?_⟩⟩
  · apply e.symm.injective
    rw [map_zero, map_nsmul]
    exact hB (e.symm n) ⟨k, by rw [← map_nsmul, hk, map_zero]⟩
  · apply e.injective
    rw [map_zero, map_nsmul]
    exact hB (e m) ⟨k, by rw [← map_nsmul, hk, map_zero]⟩

/-- Bounded `p^∞`-torsion transfers across `R`-linear equivalences. -/
theorem HasBoundedPTorsion.of_linearEquiv {R M' N' : Type*} [Semiring R] [AddCommMonoid M']
    [AddCommMonoid N'] [Module R M'] [Module R N'] [HasBoundedPTorsion p M'] (e : M' ≃ₗ[R] N') :
    HasBoundedPTorsion p N' :=
  (congr e.toAddEquiv).mp ‹_›

/-- `ℤ` has bounded `p^∞`-torsion for every prime `p`. -/
instance instHasBoundedPTorsionInt (p : ℕ) [Fact p.Prime] : HasBoundedPTorsion p ℤ :=
  HasBoundedPTorsion.of_torsionFree fun m hm ↦ by
    rw [nsmul_eq_mul] at hm
    exact (mul_eq_zero.mp hm).resolve_left (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- `ZMod (p ^ n)` has bounded `p^∞`-torsion with bound `n`. -/
instance instHasBoundedPTorsionZModPow (p n : ℕ) : HasBoundedPTorsion p (ZMod (p ^ n)) :=
  HasBoundedPTorsion.of_pow_nsmul_eq_zero n fun m ↦ by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Positive and negative `[Nontrivial]` witnesses for `Module.HasBoundedPTorsion`: `ZMod (p ^ 2)`
has bounded `p^∞`-torsion, whereas `∀ n : ℕ, ZMod (p ^ (n + 1))` does not. -/
theorem exists_hasBoundedPTorsion_and_not_hasBoundedPTorsion (p : ℕ) [Fact p.Prime] :
    (Nontrivial (ZMod (p ^ 2)) ∧ HasBoundedPTorsion p (ZMod (p ^ 2))) ∧
      (Nontrivial (∀ n : ℕ, ZMod (p ^ (n + 1))) ∧
        ¬ HasBoundedPTorsion p (∀ n : ℕ, ZMod (p ^ (n + 1)))) := by
  have hp : p.Prime := Fact.out
  have : Fact (1 < p ^ 2) := ⟨one_lt_pow₀ hp.one_lt two_ne_zero⟩
  have : Fact (1 < p ^ (0 + 1)) := ⟨by simpa using hp.one_lt⟩
  refine ⟨⟨inferInstance, inferInstance⟩, ⟨⟨fun _ ↦ 1, 0, fun h ↦ ?_⟩, ?_⟩⟩
  · exact one_ne_zero (congr_fun h 0)
  · rw [hasBoundedPTorsion_iff]
    rintro ⟨B, hB⟩
    let x : ∀ n : ℕ, ZMod (p ^ (n + 1)) := fun n ↦ if n = B then 1 else 0
    have hx_tors : ∃ k : ℕ, (p ^ k) • x = 0 := ⟨B + 1, by
      funext i
      by_cases hi : i = B
      · subst hi
        simp only [x, Pi.smul_apply, ↓reduceIte, Pi.zero_apply, nsmul_eq_mul, mul_one]
        exact ZMod.natCast_self (p ^ (i + 1))
      · simp [x, hi]⟩
    have hxB := congr_fun (hB x hx_tors) B
    simp only [x, Pi.smul_apply, ↓reduceIte, Pi.zero_apply, nsmul_eq_mul, mul_one] at hxB
    have hdvd : p ^ (B + 1) ∣ p ^ B := (ZMod.natCast_eq_zero_iff (p ^ B) (p ^ (B + 1))).mp hxB
    exact absurd (Nat.le_of_dvd (pow_pos hp.pos B) hdvd)
      (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self B)))

end HasBoundedPTorsionAPI
end Module

/-- For a commutative ring `A` and `d : A`, the principal ideal `Ideal.span {d}` is an invertible
`A`-module if and only if `d` is a nonzerodivisor in `A`. -/
theorem Ideal.mem_nonZeroDivisors_iff_invertible_span {A : Type*} [CommRing A] {d : A} :
    Module.Invertible A (Ideal.span {d}) ↔ d ∈ A⁰ := by
  have aux (hinv : Module.Invertible A (Ideal.span {d})) {x : A} (hxd : x * d = 0) : x = 0 := by
    let I : Ideal A := Ideal.span {d}
    let e := Module.Invertible.linearEquiv A I
    obtain ⟨S, hS⟩ := TensorProduct.exists_finset (e.symm 1)
    have h1 : (1 : A) = ∑ z ∈ S, z.1 z.2 := by
      have happ := congrArg e hS
      rwa [LinearEquiv.apply_symm_apply, map_sum] at happ
    have hxz : ∀ z : Module.Dual A I × I, x * z.1 z.2 = 0 := fun ⟨f, y, hy⟩ ↦ by
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      have hxy : x • (⟨a * d, hy⟩ : I) = 0 := Subtype.ext <| by
        change x * (a * d) = 0
        rw [show x * (a * d) = a * (x * d) by ring, hxd, mul_zero]
      calc x * f ⟨a * d, hy⟩ = f (x • ⟨a * d, hy⟩) := (f.map_smul x _).symm
        _ = 0 := by rw [hxy, map_zero]
    calc x = x * 1 := (mul_one x).symm
      _ = ∑ z ∈ S, x * z.1 z.2 := by rw [h1, Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero fun z _ ↦ hxz z
  refine ⟨fun hinv ↦ mem_nonZeroDivisors_iff.mpr
    ⟨fun x hdx ↦ aux hinv (mul_comm d x ▸ hdx), fun x hxd ↦ aux hinv hxd⟩, fun hd ↦ ?_⟩
  let f : A →ₗ[A] Ideal.span {d} :=
    LinearMap.toSpanSingleton A (Ideal.span {d}) ⟨d, Ideal.mem_span_singleton_self d⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ sub_eq_zero.mp <|
    (mul_right_mem_nonZeroDivisors_eq_zero_iff hd).mp <| by
      have hval : a * d = b * d := by simpa [f] using congrArg Subtype.val hab
      linear_combination hval
  have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨a, Subtype.ext rfl⟩
  exact Module.Invertible.congr (M := A) (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩)

/-- A *prism* at a prime `p` (in the sense of Bhatt–Scholze) is a `δ`-ring `A` together with an
ideal `I : Ideal A` that is invertible as an `A`-module, such that `A` is derived `(p, I)`-complete
and `(p : A) ∈ I ⊔ Ideal.map (DeltaRing.frobeniusLift p) I`. -/
class IsPrism (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    (I : Ideal A) : Prop where
  /-- The prism ideal `I` is an invertible `A`-module. -/
  invertible : Module.Invertible A I
  /-- The ambient `δ`-ring `A` is derived `(p, I)`-complete. -/
  derivedComplete : TauCeti.IsDerivedComplete (Ideal.span {(p : A)} ⊔ I) A
  /-- The prime `p` lies in `I + φ_A(I) A`. -/
  p_mem : (p : A) ∈ I ⊔ Ideal.map (DeltaRing.frobeniusLift p) I

/-- A *bounded prism* at a prime `p` is a prism `(A, I)` whose Hodge–Tate quotient `A ⧸ I` has
bounded `p^∞`-torsion. -/
class IsBoundedPrism (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    (I : Ideal A) : Prop extends IsPrism p I where
  /-- The Hodge–Tate quotient `A ⧸ I` has bounded `p^∞`-torsion. -/
  boundedPTorsion : Module.HasBoundedPTorsion p (A ⧸ I)

/-- A bundled morphism of prisms `g : (A, I) → (B, J)`: a `δ`-ring homomorphism `g : A →δ[p] B`
carrying `I` into `J`. -/
structure PrismHom (p : ℕ) [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]
    [DeltaRing p A] [DeltaRing p B] (I : Ideal A) (J : Ideal B) extends A →δ[p] B where
  /-- A prism morphism maps the source prism ideal `I` into the target prism ideal `J`. -/
  map_mem' : ∀ ⦃x : A⦄, x ∈ I → toFun x ∈ J

namespace PrismHom

/-- Identity morphism of a prism `(A, I)`. -/
@[expose] protected def id (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    (I : Ideal A) : PrismHom p I I where
  toDeltaRingHom := DeltaRingHom.id p A
  map_mem' _ hx := hx

section API
variable {p : ℕ} [Fact p.Prime] {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [DeltaRing p A] [DeltaRing p B] [DeltaRing p C]
  {I : Ideal A} {J : Ideal B} {K : Ideal C}

/-- Coercion of a bundled prism morphism to a function. -/
instance instFunLike : FunLike (PrismHom p I J) A B where
  coe g := g.toFun
  coe_injective g₁ g₂ h := by cases g₁; cases g₂; congr; exact DFunLike.coe_injective h

/-- `RingHomClass` instance for bundled prism morphisms. -/
instance instRingHomClass : RingHomClass (PrismHom p I J) A B where
  map_mul g := g.map_mul'; map_one g := g.map_one'
  map_add g := g.map_add'; map_zero g := g.map_zero'

/-- The underlying `δ`-ring homomorphism of a prism morphism coerces to the same function. -/
@[simp, grind =] theorem coe_toDeltaRingHom (g : PrismHom p I J) : ⇑g.toDeltaRingHom = g := rfl

/-- Applying the underlying `δ`-ring homomorphism of `g : PrismHom p I J` agrees with `g`. -/
@[simp, grind =] theorem toDeltaRingHom_apply (g : PrismHom p I J) (x : A) :
    g.toDeltaRingHom x = g x := rfl

/-- Two prism morphisms agreeing pointwise on `A` are equal. -/
@[ext] theorem ext {g₁ g₂ : PrismHom p I J} (h : ∀ x : A, g₁ x = g₂ x) : g₁ = g₂ :=
  DFunLike.ext g₁ g₂ h

/-- A prism morphism commutes with `DeltaRing.delta p`. -/
@[simp, grind =] theorem map_delta (g : PrismHom p I J) (x : A) :
    g (DeltaRing.delta p x) = DeltaRing.delta p (g x) := g.map_delta' x

/-- A prism morphism maps elements of `I` into `J`. -/
theorem map_mem (g : PrismHom p I J) {x : A} (hx : x ∈ I) : g x ∈ J := g.map_mem' hx

/-- Ideal-level compatibility `Ideal.map g I ≤ J` for a prism morphism `g`. -/
theorem ideal_map_le (g : PrismHom p I J) : Ideal.map g.toRingHom I ≤ J :=
  Ideal.map_le_iff_le_comap.mpr fun _ hx ↦ g.map_mem hx

/-- The identity prism morphism acts as the identity function. -/
@[simp, grind =] theorem id_apply (x : A) : PrismHom.id p I x = x := rfl

/-- Composition of prism morphisms. -/
@[expose] def comp (g₂ : PrismHom p J K) (g₁ : PrismHom p I J) : PrismHom p I K where
  toDeltaRingHom := g₂.toDeltaRingHom.comp g₁.toDeltaRingHom
  map_mem' _ hx := g₂.map_mem (g₁.map_mem hx)

/-- Pointwise evaluation of a composition of prism morphisms. -/
@[simp, grind =] theorem comp_apply (g₂ : PrismHom p J K) (g₁ : PrismHom p I J) (x : A) :
    g₂.comp g₁ x = g₂ (g₁ x) := rfl

/-- Post-composing a prism morphism with `PrismHom.id` leaves it unchanged. -/
@[simp, grind =] theorem id_comp (g : PrismHom p I J) : (PrismHom.id p J).comp g = g := by ext; rfl

/-- Pre-composing a prism morphism with `PrismHom.id` leaves it unchanged. -/
@[simp, grind =] theorem comp_id (g : PrismHom p I J) : g.comp (PrismHom.id p I) = g := by ext; rfl
end API
end PrismHom

/-- An *orientable prism* `(A, I)` at a prime `p` is a prism whose ideal `I` is principal
(`I.IsPrincipal`). -/
class IsOrientablePrism (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    (I : Ideal A) : Prop extends IsPrism p I where
  /-- Principality of the prism ideal `I`. -/
  isPrincipal : I.IsPrincipal

/-- A *crystalline prism* `(A, I)` at a prime `p` is a prism with `I = Ideal.span {(p : A)}`. -/
class IsCrystallinePrism (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    (I : Ideal A) : Prop extends IsPrism p I where
  /-- Equality of the prism ideal `I` with `(p)`. -/
  eq_span_p : I = Ideal.span {(p : A)}

section PrismIff
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]

/-- Characterization of `IsPrism p I` via invertibility, completeness, and `p ∈ I + φ(I)`. -/
@[grind =] theorem isPrism_iff {I : Ideal A} :
    IsPrism p I ↔ Module.Invertible A I ∧
      TauCeti.IsDerivedComplete (Ideal.span {(p : A)} ⊔ I) A ∧
      (p : A) ∈ I ⊔ Ideal.map (DeltaRing.frobeniusLift p) I :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Characterization of `IsBoundedPrism p I` as a prism with bounded `p^∞`-torsion on `A ⧸ I`. -/
@[grind =] theorem isBoundedPrism_iff {I : Ideal A} :
    IsBoundedPrism p I ↔ IsPrism p I ∧ Module.HasBoundedPTorsion p (A ⧸ I) :=
  ⟨fun h ↦ ⟨h.toIsPrism, h.boundedPTorsion⟩,
    fun ⟨h1, h2⟩ ↦ { toIsPrism := h1, boundedPTorsion := h2 }⟩

/-- **Structure of Orientable Prisms (ii)**: for a derived `(p, d)`-complete `δ`-ring `A` and a
nonzerodivisor `d ∈ A⁰`, `(A, Ideal.span {d})` is a prism if and only if `d` is distinguished
(`DeltaRing.IsDistinguished p d`). -/
theorem isPrism_span_singleton_iff {d : A} (hd_reg : d ∈ A⁰)
    (hcomp : TauCeti.IsDerivedComplete (Ideal.span {(p : A), d}) A) :
    IsPrism p (Ideal.span {d}) ↔ DeltaRing.IsDistinguished p d := by
  have hsup : Ideal.span {(p : A)} ⊔ Ideal.span {d} = Ideal.span {(p : A), d} := by
    rw [Ideal.span_insert]
  have hmap : Ideal.span {d} ⊔ Ideal.map (DeltaRing.frobeniusLift p) (Ideal.span {d}) =
      Ideal.span {d, DeltaRing.frobeniusLift p d} := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_insert]
  have hjac := hcomp.le_jacobson_bot
  have hp_jac : (p : A) ∈ Ideal.jacobson ⊥ := hjac (Ideal.subset_span (by simp))
  have hd_jac : d ∈ Ideal.jacobson ⊥ := hjac (Ideal.subset_span (by simp))
  rw [isPrism_iff, hsup, hmap, ← DeltaRing.isDistinguished_iff_p_mem_span hp_jac hd_jac]
  exact ⟨fun h ↦ h.2.2,
    fun h ↦ ⟨Ideal.mem_nonZeroDivisors_iff_invertible_span.mpr hd_reg, hcomp, h⟩⟩

end PrismIff

namespace IsPrism

section GeneralImplicit
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]

/-- Characterization of `IsOrientablePrism p I` as a prism with a principal ideal `I = (d)`. -/
@[grind =] theorem isOrientablePrism_iff {I : Ideal A} :
    IsOrientablePrism p I ↔ IsPrism p I ∧ ∃ d : A, I = Ideal.span {d} :=
  ⟨fun h ↦ ⟨h.toIsPrism, h.isPrincipal.1.choose, h.isPrincipal.1.choose_spec⟩,
    fun ⟨h1, d, hd⟩ ↦ { toIsPrism := h1, isPrincipal := ⟨⟨d, hd⟩⟩ }⟩

/-- Characterization of `IsCrystallinePrism p I` as a prism with `I = Ideal.span {(p : A)}`. -/
@[grind =] theorem isCrystallinePrism_iff {I : Ideal A} :
    IsCrystallinePrism p I ↔ IsPrism p I ∧ I = Ideal.span {(p : A)} :=
  ⟨fun h ↦ ⟨h.toIsPrism, h.eq_span_p⟩, fun ⟨h1, h2⟩ ↦ { toIsPrism := h1, eq_span_p := h2 }⟩

/-- Every crystalline prism is an orientable prism, with generator `(p : A)`. -/
instance _root_.IsCrystallinePrism.toIsOrientablePrism {I : Ideal A} [h : IsCrystallinePrism p I] :
    IsOrientablePrism p I :=
  { toIsPrism := h.toIsPrism, isPrincipal := ⟨⟨(p : A), h.eq_span_p⟩⟩ }
end GeneralImplicit

/-- In every prism `(A, I)`, `(p : A)` and `I` both lie inside `Ideal.jacobson ⊥`. -/
theorem span_p_sup_le_jacobson (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    (I : Ideal A) [IsPrism p I] : Ideal.span {(p : A)} ⊔ I ≤ Ideal.jacobson ⊥ :=
  (IsPrism.derivedComplete (p := p) (I := I)).le_jacobson_bot

/-- In every prism `(A, I)`, `(p : A)` lies in the Jacobson radical `Ideal.jacobson ⊥` of `A`. -/
theorem natCast_p_mem_jacobson (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    (I : Ideal A) [IsPrism p I] : (p : A) ∈ Ideal.jacobson ⊥ :=
  (le_sup_left.trans (span_p_sup_le_jacobson p I)) (Ideal.mem_span_singleton_self (p : A))

/-- In every prism `(A, I)`, the prism ideal `I` is contained in `Ideal.jacobson ⊥`. -/
theorem le_jacobson (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    (I : Ideal A) [IsPrism p I] : I ≤ Ideal.jacobson ⊥ :=
  le_sup_right.trans (span_p_sup_le_jacobson p I)

section Orientable

/-- Any orientation `d` of an orientable prism `(A, (d))` is a nonzerodivisor in `A`. -/
theorem mem_nonZeroDivisors_of_span (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    {d : A} [IsPrism p (Ideal.span {d})] : d ∈ A⁰ :=
  Ideal.mem_nonZeroDivisors_iff_invertible_span.mp
    (IsPrism.invertible (p := p) (I := Ideal.span {d}))

/-- Any orientation `d` of an orientable prism `(A, (d))` is distinguished in `A`. -/
theorem isDistinguished_of_span (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
    {d : A} [IsPrism p (Ideal.span {d})] : DeltaRing.IsDistinguished p d := by
  have hcomp : TauCeti.IsDerivedComplete (Ideal.span {(p : A), d}) A := by
    rw [Ideal.span_insert]
    exact IsPrism.derivedComplete (p := p) (I := Ideal.span {d})
  exact (isPrism_span_singleton_iff (mem_nonZeroDivisors_of_span p) hcomp).mp ‹_›

/-- **Structure of Orientable Prisms (iii)**: for an orientable prism `(A, (d))`, an element
`d' : A` generates the same ideal `(d') = (d)` if and only if `d' = u * d` for a unique unit
`u : Aˣ`. -/
theorem span_singleton_eq_iff_existsUnique_unit_mul (p : ℕ) [Fact p.Prime] {A : Type*}
    [CommRing A] [DeltaRing p A] {d d' : A} [IsPrism p (Ideal.span {d})] :
    Ideal.span {d'} = Ideal.span {d} ↔ ∃! u : Aˣ, d' = (u : A) * d := by
  have hd_reg : d ∈ A⁰ := mem_nonZeroDivisors_of_span p
  refine ⟨fun hEq ↦ ?_, fun ⟨u, hu, _⟩ ↦ by rw [hu, Ideal.span_singleton_mul_left_unit u.isUnit]⟩
  have hd'_mem : d' ∈ Ideal.span {d} := hEq ▸ Ideal.mem_span_singleton_self d'
  have hd_mem : d ∈ Ideal.span {d'} := hEq.symm ▸ Ideal.mem_span_singleton_self d
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hd'_mem
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hd_mem
  have huv : u * v = 1 := sub_eq_zero.mp <|
    (mul_right_mem_nonZeroDivisors_eq_zero_iff hd_reg).mp (by linear_combination hv)
  obtain ⟨u₀, rfl⟩ := IsUnit.of_mul_eq_one v huv
  refine ⟨u₀, rfl, fun w hw ↦ Units.ext <| sub_eq_zero.mp ?_⟩
  exact (mul_right_mem_nonZeroDivisors_eq_zero_iff hd_reg).mp (by linear_combination -hw)

/-- Any alternative generator `d'` of `(d)` in an orientable prism `(A, (d))` is also a
nonzerodivisor and distinguished in `A`. -/
theorem mem_nonZeroDivisors_and_isDistinguished_of_span_eq (p : ℕ) [Fact p.Prime] {A : Type*}
    [CommRing A] [DeltaRing p A] {d d' : A} [IsPrism p (Ideal.span {d})]
    (hEq : Ideal.span {d'} = Ideal.span {d}) :
    d' ∈ A⁰ ∧ DeltaRing.IsDistinguished p d' := by
  obtain ⟨u, rfl, _⟩ := (span_singleton_eq_iff_existsUnique_unit_mul p).mp hEq
  have hd_reg : d ∈ A⁰ := mem_nonZeroDivisors_of_span p
  have hp_jac : (p : A) ∈ Ideal.jacobson ⊥ := natCast_p_mem_jacobson p (Ideal.span {d})
  have hd_jac : d ∈ Ideal.jacobson ⊥ :=
    le_jacobson p (Ideal.span {d}) (Ideal.mem_span_singleton_self d)
  refine ⟨mul_mem u.isUnit.mem_nonZeroDivisors hd_reg, ?_⟩
  exact (DeltaRing.isDistinguished_mul_of_isUnit_iff hp_jac hd_jac u.isUnit).mpr
    (isDistinguished_of_span p)

end Orientable

section Crystalline
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]

/-- **Crystalline Prisms**: if `A` is a `p`-torsion-free (`IsSMulRegular A (p : A)`) derived
`(p)`-complete `δ`-ring, then `(A, Ideal.span {(p : A)})` is a prism. -/
theorem of_crystalline (hp_reg : IsSMulRegular A (p : A))
    (hcomp : TauCeti.IsDerivedComplete (Ideal.span {(p : A)}) A) :
    IsPrism p (Ideal.span {(p : A)}) := by
  have hp_nzd : (p : A) ∈ A⁰ := mem_nonZeroDivisors_iff.mpr
    ⟨fun x hx ↦ hp_reg (by simpa only [smul_eq_mul, mul_zero] using hx),
     fun x hx ↦ hp_reg (by simpa only [smul_eq_mul, mul_zero, mul_comm x] using hx)⟩
  have hcomp_pair : TauCeti.IsDerivedComplete (Ideal.span {(p : A), (p : A)}) A := by
    simpa only [Set.pair_eq_singleton] using hcomp
  exact (isPrism_span_singleton_iff hp_nzd hcomp_pair).mpr
    (DeltaRing.isDistinguished_natCast_p (hcomp.le_jacobson_bot
      (Ideal.mem_span_singleton_self (p : A))))

/-- Every crystalline prism `(A, Ideal.span {(p : A)})` over a `p`-torsion-free derived
`(p)`-complete `δ`-ring `A` is bounded, orientable, and crystalline. -/
theorem isBoundedPrism_of_crystalline (hp_reg : IsSMulRegular A (p : A))
    (hcomp : TauCeti.IsDerivedComplete (Ideal.span {(p : A)}) A) :
    IsBoundedPrism p (Ideal.span {(p : A)}) ∧
      IsOrientablePrism p (Ideal.span {(p : A)}) ∧
      IsCrystallinePrism p (Ideal.span {(p : A)}) := by
  let inst := of_crystalline hp_reg hcomp
  have hbnd : Module.HasBoundedPTorsion p (A ⧸ Ideal.span {(p : A)}) :=
    Module.HasBoundedPTorsion.of_nsmul_eq_zero fun q ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self (p : A))
  exact ⟨{ toIsPrism := inst, boundedPTorsion := hbnd },
    { toIsPrism := inst, isPrincipal := ⟨⟨(p : A), rfl⟩⟩ },
    { toIsPrism := inst, eq_span_p := rfl }⟩

/-- The Hodge–Tate quotient `A ⧸ I` of any crystalline prism `(A, I)` has characteristic `p`
whenever `A ⧸ I` is nontrivial. -/
theorem _root_.IsCrystallinePrism.charP_quotient {I : Ideal A} [hcrys : IsCrystallinePrism p I]
    [Nontrivial (A ⧸ I)] : CharP (A ⧸ I) p := by
  have hp : p.Prime := Fact.out
  have hp_mem : (p : A) ∈ I := hcrys.eq_span_p ▸ Ideal.mem_span_singleton_self (p : A)
  refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩⟩
  · by_contra hndvd
    obtain ⟨a, b, hab⟩ : IsCoprime (n : ℤ) (p : ℤ) :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd |>.symm.isCoprime
    have hq := congrArg (Int.castRingHom (A ⧸ I)) hab
    have hp0 : ((p : A ⧸ I) : A ⧸ I) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
      exact hp_mem
    simp only [eq_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
      hn, hp0, mul_zero, add_zero] at hq
    exact zero_ne_one hq
  · rw [hk, Nat.cast_mul, ← map_natCast (Ideal.Quotient.mk I),
      Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem, zero_mul]

end Crystalline

/-- Canonical `𝔽_p`-algebra (`Algebra (ZMod p)`) structure on the Hodge–Tate quotient
`A ⧸ Ideal.span {(p : A)}` of a commutative ring `A` (unconditional on nontriviality). -/
@[expose, instance_reducible]
def algebraZModQuotientSpanP (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] :
    Algebra (ZMod p) (A ⧸ Ideal.span {(p : A)}) :=
  have hp0 : ((p : ℕ) : A ⧸ Ideal.span {(p : A)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self (p : A)
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  RingHom.toAlgebra
    { toFun x := x.val
      map_zero' := by simp
      map_one' := by rw [ZMod.val_one, Nat.cast_one]
      map_add' x y := by
        have h := congrArg (Nat.cast (R := A ⧸ Ideal.span {(p : A)}))
          (Nat.mod_add_div (x.val + y.val) p)
        rw [ZMod.val_add]; simpa [Nat.cast_add, Nat.cast_mul, hp0] using h
      map_mul' x y := by
        have h := congrArg (Nat.cast (R := A ⧸ Ideal.span {(p : A)}))
          (Nat.mod_add_div (x.val * y.val) p)
        rw [ZMod.val_mul]; simpa [Nat.cast_add, Nat.cast_mul, hp0] using h }

/-- For any commutative ring `A` and prime `p`, the quotient `A ⧸ Ideal.span {(p : A)}` has
characteristic `p` whenever it is nontrivial. -/
theorem charP_quotient_span_p {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    [Nontrivial (A ⧸ Ideal.span {(p : A)})] : CharP (A ⧸ Ideal.span {(p : A)}) p := by
  have hp : p.Prime := Fact.out
  refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩⟩
  · by_contra hndvd
    obtain ⟨a, b, hab⟩ : IsCoprime (n : ℤ) (p : ℤ) :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd |>.symm.isCoprime
    have hq := congrArg (Int.castRingHom (A ⧸ Ideal.span {(p : A)})) hab
    have hp0 : ((p : A ⧸ Ideal.span {(p : A)}) : A ⧸ Ideal.span {(p : A)}) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self (p : A)
    simp only [eq_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
      hn, hp0, mul_zero, add_zero] at hq
    exact zero_ne_one hq
  · rw [hk, Nat.cast_mul, ← map_natCast (Ideal.Quotient.mk _),
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (p : A)), zero_mul]

end IsPrism

namespace WittVector

/-- For any perfect `𝔽_p`-algebra `k`, `(WittVector p k, Ideal.span {(p : WittVector p k)})` is a
bounded crystalline prism. -/
instance instIsBoundedPrismSpanP (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    [PerfectRing k p] : IsBoundedPrism p (Ideal.span {(p : WittVector p k)}) :=
  (IsPrism.isBoundedPrism_of_crystalline
    (fun x y hxy ↦ sub_eq_zero.mp <| eq_zero_of_p_mul_eq_zero (x - y) <| by
      have h : (p : WittVector p k) * x = (p : WittVector p k) * y := by
        simpa only [smul_eq_mul] using hxy
      linear_combination h)
    TauCeti.IsDerivedComplete.of_isAdicComplete).1

/-- For any perfect `𝔽_p`-algebra `k`, `(WittVector p k, Ideal.span {(p : WittVector p k)})` is a
prism. -/
instance instIsPrismSpanP (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    [PerfectRing k p] : IsPrism p (Ideal.span {(p : WittVector p k)}) :=
  (instIsBoundedPrismSpanP p k).toIsPrism

/-- Positive and negative `[Nontrivial]` witnesses for `IsPrism` on `WittVector p (ZMod p)`:
`Ideal.span {p}` is a bounded crystalline prism, whereas `Ideal.span {p ^ 2}` and `⊥` are not
prisms. -/
theorem exists_isPrism_and_not_isPrism (p : ℕ) [Fact p.Prime] :
    Nontrivial (WittVector p (ZMod p)) ∧
      IsBoundedPrism p (Ideal.span {(p : WittVector p (ZMod p))}) ∧
      ¬ IsPrism p (Ideal.span {(p : WittVector p (ZMod p)) ^ 2}) ∧
      ¬ IsPrism p (⊥ : Ideal (WittVector p (ZMod p))) := by
  let W := WittVector p (ZMod p)
  refine ⟨inferInstance, inferInstance, fun hsq ↦ ?_, fun hbot ↦ ?_⟩
  · have hp_mem := hsq.p_mem
    rw [frobeniusLift_eq_frobenius, Ideal.map_span, Set.image_singleton, frobenius_zmodp,
      sup_idem, Ideal.mem_span_singleton] at hp_mem
    obtain ⟨c, hc⟩ := hp_mem
    have hunit : (p : W) * ((p : W) * c - 1) = 0 := by linear_combination -hc
    have hp_reg : (p : W) ≠ 0 := p_ne_zero p (ZMod p)
    have hpc : (p : W) * c = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hunit).resolve_left hp_reg)
    have h0 := congrArg (constantCoeff (p := p) (R := ZMod p)) hpc
    rw [map_mul, map_one, constantCoeff_apply, coeff_p_zero, zero_mul] at h0
    exact zero_ne_one h0
  · have hp_mem := hbot.p_mem
    rw [Ideal.map_bot, sup_bot_eq, Ideal.mem_bot] at hp_mem
    exact p_ne_zero p (ZMod p) hp_mem

end WittVector
