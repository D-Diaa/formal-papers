module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.AlgebraicGeometry.Properties
public import TauCeti.AlgebraicGeometry.Frobenius.Basic
public import TauCeti.RingTheory.Frobenius.Splitting

import Mathlib.FieldTheory.Finite.Basic

/-!
# Frobenius Splittings of Commutative Rings and Schemes

This module extends `TauCeti.RingTheory.Frobenius.Splitting` and
`TauCeti.AlgebraicGeometry.Frobenius.Basic` with Frobenius splittings of schemes in prime
characteristic `p`, iterated Frobenius base-change retractions on modules, the canonical Cartier
Frobenius splitting on `(ZMod p)[X]`, the section-inverse Frobenius splitting when the absolute
Frobenius is an isomorphism, section-bijective scheme pushforward and compatible-ideal descent, and
`[Nontrivial]` positive and negative ring and scheme witnesses.

## Main declarations

* `TauCeti.IsRingFrobeniusSplit`, `TauCeti.FrobeniusSplitting.congr`,
  `TauCeti.FrobeniusSplitting.iterate_map_pow_mul`, `TauCeti.frobeniusTwistMap`,
  `TauCeti.FrobeniusSplitting.frobeniusTwistRetraction`,
  `TauCeti.FrobeniusSplitting.injective_frobeniusTwistMap`.
* `Polynomial.cartierSplitting`, `Polynomial.isCompatible_cartierSplitting_span_X`,
  `Polynomial.isRingFrobeniusSplit_zmod`,
  `TauCeti.not_isRingFrobeniusSplit_trivSqZeroExt_zmod`,
  `TauCeti.not_isRingFrobeniusSplit_quotient_X_pow_zmod`.
* `AlgebraicGeometry.Scheme.FrobeniusSplitting`, `AlgebraicGeometry.Scheme.IsFrobeniusSplit`,
  `AlgebraicGeometry.Scheme.FrobeniusSplitting.IsCompatiblySplit`,
  `AlgebraicGeometry.Scheme.FrobeniusSplitting.isReduced`,
  `AlgebraicGeometry.Scheme.FrobeniusSplitting.ofIsIsoFrobenius`,
  `AlgebraicGeometry.Scheme.FrobeniusSplitting.pushforward`,
  `AlgebraicGeometry.Scheme.FrobeniusSplitting.isCompatiblySplit_pushforward_comap`.
-/

public section

/-! ### Ring Frobenius Splitting Extensions and Iterated Frobenius Base Change -/

namespace TauCeti

/-- Predicate asserting that a commutative ring `A` admits a `TauCeti.FrobeniusSplitting A p` at the
prime `p`. -/
def IsRingFrobeniusSplit (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime] : Prop :=
  Nonempty (FrobeniusSplitting A p)

/-- Characterization of `TauCeti.IsRingFrobeniusSplit` as nonemptiness of
`TauCeti.FrobeniusSplitting A p`. -/
@[simp, grind =]
theorem isRingFrobeniusSplit_iff (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime] :
    IsRingFrobeniusSplit A p ↔ Nonempty (FrobeniusSplitting A p) := Iff.rfl

/-- Iterating `TauCeti.powRingHom A p hp` `r` times raises elements to the `p ^ r`-th power. -/
@[simp, grind =]
theorem powRingHom_iterate_apply {A : Type*} [CommSemiring A] {p : ℕ} [Fact p.Prime]
    (hp : (p : A) = 0) (r : ℕ) (a : A) :
    (⇑(powRingHom A p hp))^[r] a = a ^ (p ^ r) := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, powRingHom_apply, ih, pow_succ', pow_mul]

section FrobeniusBaseChange

open scoped ChangeOfRings TensorProduct

variable {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]

/-- The `r`-fold Frobenius base-change additive map `x ↦ 1 ⊗ₜ x` from an `A`-module `M` into the
tensor product `A^{(r)} ⊗_A M` along `(TauCeti.powRingHom A p hp) ^ r`. -/
def frobeniusTwistMap (hp : (p : A) = 0) (r : ℕ) (M : Type*) [AddCommMonoid M] [Module A M] :
    M →+ @TensorProduct A _ A M _ _ (Module.compHom A ((powRingHom A p hp) ^ r)) _ where
  toFun x := (1 : A) ⊗ₜ[A, (powRingHom A p hp) ^ r] x
  map_zero' := @TensorProduct.tmul_zero A _ A M _ _
    (Module.compHom A ((powRingHom A p hp) ^ r)) _ 1
  map_add' := @TensorProduct.tmul_add A _ A M _ _
    (Module.compHom A ((powRingHom A p hp) ^ r)) _ 1

/-- Evaluates `TauCeti.frobeniusTwistMap` as `1 ⊗ₜ x`. -/
theorem frobeniusTwistMap_apply (hp : (p : A) = 0) (r : ℕ) (M : Type*) [AddCommMonoid M]
    [Module A M] (x : M) :
    frobeniusTwistMap hp r M x = (1 : A) ⊗ₜ[A, (powRingHom A p hp) ^ r] x := (rfl)

end FrobeniusBaseChange

namespace FrobeniusSplitting

section Basic

variable {A B : Type*} [CommRing A] [CommRing B] {p : ℕ} [Fact p.Prime]

/-- Transport a `TauCeti.FrobeniusSplitting` across a ring isomorphism `e : A ≃+* B`. -/
def congr (e : A ≃+* B) : FrobeniusSplitting A p ≃ FrobeniusSplitting B p where
  toFun σ :=
    { char_eq_zero := by rw [← map_natCast e p, σ.char_eq_zero, map_zero]
      toAddMonoidHom :=
        { toFun := fun b ↦ e (σ (e.symm b))
          map_zero' := by simp
          map_add' := fun x y ↦ by simp [map_add] }
      map_pow_mul' a b := by
        change e (σ (e.symm (a ^ p * b))) = a * e (σ (e.symm b))
        rw [map_mul, map_pow, σ.map_pow_mul, map_mul, e.apply_symm_apply]
      map_one' := by simp }
  invFun τ :=
    { char_eq_zero := by rw [← map_natCast e.symm p, τ.char_eq_zero, map_zero]
      toAddMonoidHom :=
        { toFun := fun a ↦ e.symm (τ (e a))
          map_zero' := by simp
          map_add' := fun x y ↦ by simp [map_add] }
      map_pow_mul' a b := by
        change e.symm (τ (e (a ^ p * b))) = a * e.symm (τ (e b))
        rw [map_mul, map_pow, τ.map_pow_mul, map_mul, e.symm_apply_apply]
      map_one' := by simp }
  left_inv σ := by ext x; change e.symm (e (σ (e.symm (e x)))) = σ x; simp
  right_inv τ := by ext y; change e (e.symm (τ (e (e.symm y)))) = τ y; simp

/-- Evaluates a transported Frobenius splitting `FrobeniusSplitting.congr e σ` at `b`. -/
@[simp, grind =]
theorem congr_apply (e : A ≃+* B) (σ : FrobeniusSplitting A p) (b : B) :
    congr e σ b = e (σ (e.symm b)) := (rfl)

/-- The inverse of `FrobeniusSplitting.congr e` is `FrobeniusSplitting.congr e.symm`. -/
@[simp, grind =]
theorem congr_symm (e : A ≃+* B) : (congr (p := p) e).symm = congr e.symm := (rfl)

variable (σ : FrobeniusSplitting A p)

/-- Iterated Frobenius-linearity: `r`-fold iteration `(⇑σ)^[r]` satisfies
`(⇑σ)^[r] (a ^ (p ^ r) * b) = a * (⇑σ)^[r] b`. -/
@[simp, grind =]
theorem iterate_map_pow_mul (r : ℕ) (a b : A) :
    (⇑σ)^[r] (a ^ (p ^ r) * b) = a * (⇑σ)^[r] b := by
  induction r generalizing a b with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, pow_succ, pow_mul, σ.map_pow_mul, ih,
      Function.iterate_succ_apply]

/-- `r`-fold iteration `(⇑σ)^[r]` fixes `1`. -/
@[grind =]
theorem iterate_map_one (r : ℕ) : (⇑σ)^[r] 1 = 1 :=
  Function.iterate_fixed (map_one σ) r

/-- `r`-fold iteration `(⇑σ)^[r]` retracts the `p ^ r`-th power map. -/
@[simp, grind =]
theorem iterate_apply_pow (r : ℕ) (a : A) : (⇑σ)^[r] (a ^ (p ^ r)) = a := by
  simpa only [mul_one, σ.iterate_map_one] using σ.iterate_map_pow_mul r a 1

private theorem iterate_map_zero (r : ℕ) : (⇑σ)^[r] 0 = 0 :=
  Function.iterate_fixed (map_zero σ) r

private theorem iterate_map_add (r : ℕ) (a b : A) :
    (⇑σ)^[r] (a + b) = (⇑σ)^[r] a + (⇑σ)^[r] b := by
  induction r generalizing a b with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply, map_add, ih, ← Function.iterate_succ_apply,
      ← Function.iterate_succ_apply]

end Basic

section FrobeniusBaseChange

open scoped ChangeOfRings TensorProduct

variable {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] (σ : FrobeniusSplitting A p)

/-- **Additive retraction of `r`-fold Frobenius base change**: given `σ : FrobeniusSplitting A p`,
the balanced pairing `(b, x) ↦ (⇑σ)^[r] b • x` induces an additive retraction `A^{(r)} ⊗_A M →+ M`
of `TauCeti.frobeniusTwistMap`. -/
def frobeniusTwistRetraction (r : ℕ) (M : Type*) [AddCommMonoid M] [Module A M] :
    @TensorProduct A _ A M _ _ (Module.compHom A ((powRingHom A p σ.char_eq_zero) ^ r)) _ →+ M :=
  @TensorProduct.liftAddHom A _ A M M _ _ _
    (Module.compHom A ((powRingHom A p σ.char_eq_zero) ^ r)) _
    { toFun := fun b ↦
        { toFun := fun x ↦ (⇑σ)^[r] b • x, map_zero' := smul_zero _, map_add' := smul_add _ }
      map_zero' := by ext x; simp [σ.iterate_map_zero]
      map_add' := fun b₁ b₂ ↦ by ext x; simp [σ.iterate_map_add, add_smul] }
    fun a b x ↦ by
      change (⇑σ)^[r] ((((powRingHom A p σ.char_eq_zero) ^ r) a) * b) • x =
        (⇑σ)^[r] b • (a • x)
      rw [RingHom.coe_pow, powRingHom_iterate_apply, σ.iterate_map_pow_mul, mul_comm, mul_smul]

/-- Evaluates `FrobeniusSplitting.frobeniusTwistRetraction` on a pure tensor `b ⊗ₜ x`. -/
@[simp, grind =]
theorem frobeniusTwistRetraction_tmul {hp : (p : A) = 0} (r : ℕ) (M : Type*) [AddCommMonoid M]
    [Module A M] (b : A) (x : M) :
    σ.frobeniusTwistRetraction r M (b ⊗ₜ[A, (powRingHom A p hp) ^ r] x) = (⇑σ)^[r] b • x := (rfl)

/-- `frobeniusTwistRetraction` is an explicit additive left inverse to `frobeniusTwistMap`. -/
@[simp, grind =]
theorem frobeniusTwistRetraction_frobeniusTwistMap {hp : (p : A) = 0} (r : ℕ) (M : Type*)
    [AddCommMonoid M] [Module A M] (x : M) :
    σ.frobeniusTwistRetraction r M (frobeniusTwistMap hp r M x) = x := by
  rw [frobeniusTwistMap_apply, frobeniusTwistRetraction_tmul, σ.iterate_map_one, one_smul]

/-- **Split injectivity of `r`-fold Frobenius base change**: if `A` admits a
`TauCeti.FrobeniusSplitting A p`, then for every `A`-module `M` and `r : ℕ`, `x ↦ 1 ⊗ₜ x` into
`A^{(r)} ⊗_A M` along `(TauCeti.powRingHom A p hp) ^ r` is injective. -/
theorem injective_frobeniusTwistMap (r : ℕ) (M : Type*) [AddCommMonoid M] [Module A M]
    (hp : (p : A) = 0 := σ.char_eq_zero) :
    Function.Injective (frobeniusTwistMap hp r M) :=
  Function.LeftInverse.injective (σ.frobeniusTwistRetraction_frobeniusTwistMap r M)

end FrobeniusBaseChange

end FrobeniusSplitting

/-- Ring isomorphisms preserve `TauCeti.IsRingFrobeniusSplit`. -/
theorem IsRingFrobeniusSplit.congr {A B : Type*} [CommRing A] [CommRing B] {p : ℕ} [Fact p.Prime]
    (e : A ≃+* B) : IsRingFrobeniusSplit A p ↔ IsRingFrobeniusSplit B p := by
  rw [isRingFrobeniusSplit_iff, isRingFrobeniusSplit_iff]
  exact (FrobeniusSplitting.congr e).nonempty_congr

end TauCeti

/-! ### Cartier Frobenius Splitting on `𝔽_p[t]` and Ring Non-Vacuity Witnesses -/

namespace Polynomial

private noncomputable def cartierFun (p : ℕ) (g : Polynomial (ZMod p)) : Polynomial (ZMod p) :=
  ∑ m ∈ Finset.range (g.natDegree + 1), monomial m (g.coeff (p * m))

private lemma coeff_cartierFun (p : ℕ) [hp : Fact p.Prime] (g : Polynomial (ZMod p)) (m : ℕ) :
    (cartierFun p g).coeff m = g.coeff (p * m) := by
  rw [cartierFun, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs with hm
  · rfl
  · rw [not_lt] at hm
    have hlt : g.natDegree < p * m := by
      have : 1 * m ≤ p * m := Nat.mul_le_mul_right m hp.out.pos
      omega
    exact (coeff_eq_zero_of_natDegree_lt hlt).symm

/-- **The canonical Cartier Frobenius splitting** `κ` of `(ZMod p)[X]`, sending `∑_j c_j X^j` to
`∑_m c_{p m} X^m`. -/
noncomputable def cartierSplitting (p : ℕ) [hp : Fact p.Prime] :
    TauCeti.FrobeniusSplitting (Polynomial (ZMod p)) p where
  char_eq_zero := CharP.cast_eq_zero (Polynomial (ZMod p)) p
  toAddMonoidHom :=
    { toFun := cartierFun p
      map_zero' := by ext m; simp [coeff_cartierFun]
      map_add' := fun g₁ g₂ ↦ by ext m; simp [coeff_cartierFun] }
  map_pow_mul' f g := by
    have hfrob : frobenius (ZMod p) p = RingHom.id (ZMod p) := by ext c; exact ZMod.pow_card c
    have hfpow : f ^ p = expand (ZMod p) p f := by
      rw [← map_frobenius_expand (R := ZMod p) p f, hfrob, Polynomial.map_id]
    ext m
    change (cartierFun p (f ^ p * g)).coeff m = (f * cartierFun p g).coeff m
    rw [coeff_cartierFun, hfpow, coeff_mul, coeff_mul]
    let emb : ℕ × ℕ ↪ ℕ × ℕ :=
      ⟨fun uv ↦ (p * uv.1, p * uv.2), fun uv₁ uv₂ h ↦ by
        injection h with h₁ h₂
        ext <;> exact mul_right_injective₀ hp.out.ne_zero ‹_›⟩
    have hsub : (Finset.antidiagonal m).map emb ⊆ Finset.antidiagonal (p * m) := by
      intro ij hij
      rcases Finset.mem_map.mp hij with ⟨uv, huv, rfl⟩
      rw [Finset.mem_antidiagonal] at huv ⊢
      change p * uv.1 + p * uv.2 = p * m
      rw [← mul_add, huv]
    have hzero : ∀ ij ∈ Finset.antidiagonal (p * m),
        ij ∉ (Finset.antidiagonal m).map emb →
          (expand (ZMod p) p f).coeff ij.1 * g.coeff ij.2 = 0 := by
      intro ij hij hnot
      have hndvd : ¬ p ∣ ij.1 := by
        rintro ⟨u, hu⟩
        rw [Finset.mem_antidiagonal] at hij
        have hu_le : u ≤ m := Nat.le_of_mul_le_mul_left (by omega : p * u ≤ p * m) hp.out.pos
        have hj2 : ij.2 = p * (m - u) := by
          have : p * u + ij.2 = p * u + p * (m - u) := by
            calc
              p * u + ij.2 = ij.1 + ij.2 := by rw [hu]
              _ = p * m := hij
              _ = p * (u + (m - u)) := by rw [Nat.add_sub_of_le hu_le]
              _ = p * u + p * (m - u) := mul_add p u (m - u)
          omega
        refine hnot (Finset.mem_map.mpr ⟨(u, m - u), ?_, ?_⟩)
        · rw [Finset.mem_antidiagonal]; exact Nat.add_sub_of_le hu_le
        · ext; exacts [hu.symm, hj2.symm]
      rw [coeff_expand hp.out.pos, ite_eq_right hndvd, zero_mul]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_map]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    change (expand (ZMod p) p f).coeff (p * uv.1) * g.coeff (p * uv.2) =
      f.coeff uv.1 * (cartierFun p g).coeff uv.2
    rw [coeff_expand_mul' hp.out.pos, coeff_cartierFun]
  map_one' := by
    ext m
    change (cartierFun p 1).coeff m = (1 : Polynomial (ZMod p)).coeff m
    rw [coeff_cartierFun]
    rcases eq_or_ne m 0 with rfl | hm <;> simp [coeff_one, *, mul_ne_zero hp.out.ne_zero]

/-- The `m`-th coefficient of `Polynomial.cartierSplitting p g` is `g.coeff (p * m)`. -/
@[simp, grind =]
theorem coeff_cartierSplitting (p : ℕ) [Fact p.Prime] (g : Polynomial (ZMod p)) (m : ℕ) :
    (cartierSplitting p g).coeff m = g.coeff (p * m) := coeff_cartierFun p g m

/-- `Polynomial.cartierSplitting p` fixes constant polynomials `C c`. -/
@[simp, grind =]
theorem cartierSplitting_C (p : ℕ) [hp : Fact p.Prime] (c : ZMod p) :
    cartierSplitting p (C c) = C c := by
  ext m
  rw [coeff_cartierSplitting]
  rcases eq_or_ne m 0 with rfl | hm <;> simp [coeff_C, *, mul_ne_zero hp.out.ne_zero]

/-- `Polynomial.cartierSplitting p` sends `monomial (p * m) c` to `monomial m c`. -/
@[simp, grind =]
theorem cartierSplitting_monomial_mul (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (c : ZMod p) :
    cartierSplitting p (monomial (p * m) c) = monomial m c := by
  ext k
  rw [coeff_cartierSplitting, coeff_monomial, coeff_monomial]
  simp only [Finsupp.single_apply, (mul_right_injective₀ hp.out.ne_zero).eq_iff]

/-- `Polynomial.cartierSplitting p` annihilates the indeterminate `X`. -/
@[simp, grind =]
theorem cartierSplitting_X (p : ℕ) [hp : Fact p.Prime] :
    cartierSplitting p X = 0 := by
  ext m
  rw [coeff_cartierSplitting, coeff_zero, coeff_X]
  have hne : p * m ≠ 1 := fun h ↦ hp.out.ne_one (Nat.eq_one_of_mul_eq_one_right h)
  simp [hne.symm]

/-- `Polynomial.cartierSplitting p` compatibly splits the maximal ideal `(X)` of `(ZMod p)[X]`. -/
theorem isCompatible_cartierSplitting_span_X (p : ℕ) [Fact p.Prime] :
    (cartierSplitting p).IsCompatible (Ideal.span {Polynomial.X}) := by
  rw [TauCeti.FrobeniusSplitting.isCompatible_iff]
  intro g hg
  rw [Ideal.mem_span_singleton, X_dvd_iff] at hg ⊢
  rw [coeff_cartierSplitting, mul_zero, hg]

/-- The polynomial ring `(ZMod p)[X]` is nontrivial and admits a ring Frobenius splitting. -/
theorem isRingFrobeniusSplit_zmod (p : ℕ) [Fact p.Prime] :
    Nontrivial (Polynomial (ZMod p)) ∧ TauCeti.IsRingFrobeniusSplit (Polynomial (ZMod p)) p :=
  ⟨inferInstance, ⟨cartierSplitting p⟩⟩

end Polynomial

namespace TauCeti

private lemma not_isReduced_trivSqZeroExt_zmod (p : ℕ) [Fact p.Prime] :
    ¬ IsReduced (TrivSqZeroExt (ZMod p) (ZMod p)) := fun hred ↦ by
  have hnil : IsNilpotent (TrivSqZeroExt.inr (1 : ZMod p) : TrivSqZeroExt (ZMod p) (ZMod p)) :=
    ⟨2, by rw [sq, TrivSqZeroExt.inr_mul_inr]⟩
  exact one_ne_zero (congrArg TrivSqZeroExt.snd hnil.eq_zero)

private lemma notMem_span_X_pow_of_natDegree_lt (p : ℕ) [Fact p.Prime]
    {g : Polynomial (ZMod p)} (hg : g ≠ 0) (hdeg : g.natDegree < p) :
    g ∉ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p} := by
  rw [Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  have hXp0 : (Polynomial.X : Polynomial (ZMod p)) ^ p ≠ 0 :=
    pow_ne_zero p Polynomial.X_ne_zero
  have hq0 : q ≠ 0 := fun h ↦ hg (by rw [hq, h, mul_zero])
  have hd := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_mul hXp0 hq0, Polynomial.natDegree_X_pow] at hd
  omega

private lemma not_isReduced_quotient_X_pow_zmod (p : ℕ) [hp : Fact p.Prime] :
    ¬ IsReduced (Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}) :=
  fun hred ↦ by
    let I := Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}
    have hnil : IsNilpotent (Ideal.Quotient.mk I Polynomial.X) :=
      ⟨p, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl⟩
    exact notMem_span_X_pow_of_natDegree_lt p Polynomial.X_ne_zero
      (by rw [Polynomial.natDegree_X]; exact hp.out.one_lt)
      (Ideal.Quotient.eq_zero_iff_mem.mp hnil.eq_zero)

/-- For every prime `p`, the nontrivial square-zero extension `TrivSqZeroExt (ZMod p) (ZMod p)` is
not reduced and therefore admits no ring Frobenius splitting. -/
theorem not_isRingFrobeniusSplit_trivSqZeroExt_zmod (p : ℕ) [Fact p.Prime] :
    Nontrivial (TrivSqZeroExt (ZMod p) (ZMod p)) ∧
      ¬ IsRingFrobeniusSplit (TrivSqZeroExt (ZMod p) (ZMod p)) p :=
  ⟨inferInstance, fun ⟨σ⟩ ↦ not_isReduced_trivSqZeroExt_zmod p σ.isReduced⟩

/-- For every prime `p`, the nontrivial truncated polynomial ring `(ZMod p)[X] ⧸ (X ^ p)` admits no
ring Frobenius splitting. -/
theorem not_isRingFrobeniusSplit_quotient_X_pow_zmod (p : ℕ) [hp : Fact p.Prime] :
    Nontrivial (Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}) ∧
      ¬ IsRingFrobeniusSplit
        (Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}) p := by
  let I := Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}
  have hnt : Nontrivial (Polynomial (ZMod p) ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
      have h1 : (1 : Polynomial (ZMod p)) ∈ I := by rw [htop]; exact Submodule.mem_top
      exact notMem_span_X_pow_of_natDegree_lt p one_ne_zero
        (by rw [Polynomial.natDegree_one]; exact hp.out.pos) h1
  exact ⟨hnt, fun ⟨σ⟩ ↦ not_isReduced_quotient_X_pow_zmod p σ.isReduced⟩

end TauCeti

/-! ### Scheme Frobenius Splittings, Pushforward, and Scheme Non-Vacuity Witnesses -/

namespace AlgebraicGeometry.Scheme

open CategoryTheory Opposite

universe u

/-- A **Frobenius splitting** of a scheme `X` at a prime `p` assigns to every open subset
`U : X.Opens` a ring Frobenius splitting `app U : TauCeti.FrobeniusSplitting Γ(X, U) p` commuting
with the structure-sheaf restriction maps `Γ(X, U) ⟶ Γ(X, V)` for `V ≤ U`. -/
@[ext]
structure FrobeniusSplitting (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] where
  /-- The ring Frobenius splitting on sections over `U`. -/
  app (U : X.Opens) : TauCeti.FrobeniusSplitting Γ(X, U) p
  /-- Compatibility of `app` with open restriction morphisms `X.presheaf.map (homOfLE h).op`. -/
  map_app' {U V : X.Opens} (h : V ≤ U) (s : Γ(X, U)) :
    X.presheaf.map (homOfLE h).op (app U s) = app V (X.presheaf.map (homOfLE h).op s)

/-- Predicate asserting that a scheme `X` admits a `FrobeniusSplitting` at the prime `p`. -/
def IsFrobeniusSplit (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] : Prop :=
  Nonempty (X.FrobeniusSplitting p)

/-- Characterization of `Scheme.IsFrobeniusSplit` as nonemptiness of `X.FrobeniusSplitting p`. -/
@[simp, grind =]
theorem isFrobeniusSplit_iff (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] :
    X.IsFrobeniusSplit p ↔ Nonempty (X.FrobeniusSplitting p) := Iff.rfl

namespace FrobeniusSplitting

section Basic

variable {X Z : Scheme.{u}} {p : ℕ} [Fact p.Prime]

/-- Naturality of `Scheme.FrobeniusSplitting.app` with respect to open restrictions. -/
@[simp, grind =]
theorem map_app (σ : X.FrobeniusSplitting p) {U V : X.Opens} (h : V ≤ U) (s : Γ(X, U)) :
    X.presheaf.map (homOfLE h).op (σ.app U s) = σ.app V (X.presheaf.map (homOfLE h).op s) :=
  σ.map_app' h s

/-- On any scheme equipped with `σ : X.FrobeniusSplitting p`, `(p : Γ(X, ⊤)) = 0`. -/
theorem char_top_eq_zero (σ : X.FrobeniusSplitting p) : (p : Γ(X, ⊤)) = 0 :=
  (σ.app ⊤).char_eq_zero

/-- On any scheme equipped with `σ : X.FrobeniusSplitting p`, `(p : Γ(X, U)) = 0` on every open
`U : X.Opens`. -/
theorem char_app_eq_zero (σ : X.FrobeniusSplitting p) (U : X.Opens) : (p : Γ(X, U)) = 0 :=
  (σ.app U).char_eq_zero

/-- A family of section ideals `I : ∀ U : X.Opens, Ideal Γ(X, U)` is **compatibly split** by
`σ : X.FrobeniusSplitting p` when `σ.app U` compatibly splits `I U` on every open `U`. -/
def IsCompatiblySplit (σ : X.FrobeniusSplitting p) (I : ∀ U : X.Opens, Ideal Γ(X, U)) : Prop :=
  ∀ U : X.Opens, (σ.app U).IsCompatible (I U)

/-- Characterization of `Scheme.FrobeniusSplitting.IsCompatiblySplit` sectionwise on opens. -/
@[grind =]
theorem isCompatiblySplit_iff (σ : X.FrobeniusSplitting p)
    (I : ∀ U : X.Opens, Ideal Γ(X, U)) :
    σ.IsCompatiblySplit I ↔ ∀ U : X.Opens, (σ.app U).IsCompatible (I U) := Iff.rfl

/-- Every section ideal in a compatibly split family on `X` is radical. -/
theorem IsCompatiblySplit.isRadical {σ : X.FrobeniusSplitting p}
    {I : ∀ U : X.Opens, Ideal Γ(X, U)} (hI : σ.IsCompatiblySplit I) (U : X.Opens) :
    (I U).IsRadical :=
  (hI U).isRadical

private theorem frobenius_appLE_self_eq_pow (hX : (p : Γ(X, ⊤)) = 0)
    (U : X.Opens) (s : Γ(X, U)) :
    (X.frobenius p hX).appLE U U (frobenius_preimage hX U).ge s = (s ^ p : Γ(X, U)) := by
  rw [frobenius_appLE_apply]
  have hid : X.presheaf.map
      (homOfLE ((frobenius_preimage hX U).ge.trans (frobenius_preimage hX U).le)).op =
        𝟙 Γ(X, U) := by
    rw [Subsingleton.elim (homOfLE _) (𝟙 U), op_id, X.presheaf.map_id]
  rw [hid]; rfl

/-- **Explicit bridge to `Scheme.frobenius` (`𝒪_X`-linearity)**: `σ.app U` is `Γ(X, U)`-linear along
`(X.frobenius p hX).appLE U U (frobenius_preimage hX U).ge` (defaulting `hX` to
`σ.char_top_eq_zero`). -/
theorem app_frobenius_appLE_mul (σ : X.FrobeniusSplitting p) (U : X.Opens) (a b : Γ(X, U))
    (hX : (p : Γ(X, ⊤)) = 0 := σ.char_top_eq_zero) :
    σ.app U ((X.frobenius p hX).appLE U U (frobenius_preimage hX U).ge a * b) = a * σ.app U b := by
  rw [frobenius_appLE_self_eq_pow hX U a, (σ.app U).map_pow_mul]

/-- **Explicit bridge to `Scheme.frobenius` (section retraction)**: `σ.app U` is an additive left
inverse to `(X.frobenius p hX).appLE U U (frobenius_preimage hX U).ge` on every open `U`
(defaulting `hX` to `σ.char_top_eq_zero`). -/
theorem app_frobenius_appLE (σ : X.FrobeniusSplitting p) (U : X.Opens) (s : Γ(X, U))
    (hX : (p : Γ(X, ⊤)) = 0 := σ.char_top_eq_zero) :
    σ.app U ((X.frobenius p hX).appLE U U (frobenius_preimage hX U).ge s) = s := by
  rw [frobenius_appLE_self_eq_pow hX U s, (σ.app U).apply_pow]

/-- On global sections, `σ.app ⊤` retracts `(X.frobenius p hX).appTop` (defaulting `hX` to
`σ.char_top_eq_zero`). -/
theorem app_top_frobenius_appTop (σ : X.FrobeniusSplitting p) (s : Γ(X, ⊤))
    (hX : (p : Γ(X, ⊤)) = 0 := σ.char_top_eq_zero) :
    σ.app ⊤ ((X.frobenius p hX).appTop s) = s := by
  rw [frobenius_appTop_apply, (σ.app ⊤).apply_pow]

/-- **Reducedness of Frobenius-split schemes**: for a prime `p`, every scheme `X` admitting a
`FrobeniusSplitting X p` is reduced. -/
theorem isReduced (σ : X.FrobeniusSplitting p) : AlgebraicGeometry.IsReduced X :=
  ⟨fun U ↦ (σ.app U).isReduced⟩

/-- **Canonical Frobenius splitting when `X.frobenius p hX` is an isomorphism**: the sectionwise
inverse of `X.frobenius p hX` forms a `FrobeniusSplitting X p`. -/
noncomputable def ofIsIsoFrobenius (hX : (p : Γ(X, ⊤)) = 0)
    [IsIso (X.frobenius p hX)] : X.FrobeniusSplitting p := by
  have hbij : ∀ U : X.Opens,
      Function.Bijective (TauCeti.powRingHom Γ(X, U) p (natCast_app_eq_zero hX U)) := fun U ↦ by
    have hfun : ⇑(TauCeti.powRingHom Γ(X, U) p (natCast_app_eq_zero hX U)) =
        fun s : Γ(X, U) ↦ s ^ p :=
      funext (TauCeti.powRingHom_apply (natCast_app_eq_zero hX U))
    rw [hfun]
    exact (isIso_frobenius_app_iff hX U).mp inferInstance
  let e : ∀ U : X.Opens, Γ(X, U) ≃+* Γ(X, U) := fun U ↦
    RingEquiv.ofBijective (TauCeti.powRingHom Γ(X, U) p (natCast_app_eq_zero hX U)) (hbij U)
  have he_apply : ∀ (U : X.Opens) (s : Γ(X, U)), e U s = s ^ p := fun U s ↦
    TauCeti.powRingHom_apply (natCast_app_eq_zero hX U) s
  refine
    { app := fun U ↦
        { char_eq_zero := natCast_app_eq_zero hX U
          toAddMonoidHom := (e U).symm.toAddEquiv.toAddMonoidHom
          map_pow_mul' := fun a b ↦ by
            change (e U).symm (a ^ p * b) = a * (e U).symm b
            rw [← he_apply U a, map_mul, (e U).symm_apply_apply]
          map_one' := map_one (e U).symm }
      map_app' := fun hVU s ↦ ?_ }
  refine (e _).injective ?_
  change e _ (X.presheaf.map (homOfLE hVU).op ((e _).symm s)) =
    e _ ((e _).symm (X.presheaf.map (homOfLE hVU).op s))
  rw [he_apply, (e _).apply_symm_apply, ← map_pow, ← he_apply]
  exact congrArg (X.presheaf.map (homOfLE hVU).op) ((e _).apply_symm_apply s)

/-- Raising `(ofIsIsoFrobenius hX).app U s` to the `p`-th power recovers `s`. -/
@[simp, grind =]
theorem pow_app_ofIsIsoFrobenius (hX : (p : Γ(X, ⊤)) = 0) [IsIso (X.frobenius p hX)]
    (U : X.Opens) (s : Γ(X, U)) :
    ((ofIsIsoFrobenius hX).app U s) ^ p = s := by
  have hbij : Function.Bijective (TauCeti.powRingHom Γ(X, U) p (natCast_app_eq_zero hX U)) := by
    have hfun : ⇑(TauCeti.powRingHom Γ(X, U) p (natCast_app_eq_zero hX U)) =
        fun t : Γ(X, U) ↦ t ^ p :=
      funext (TauCeti.powRingHom_apply (natCast_app_eq_zero hX U))
    rw [hfun]
    exact (isIso_frobenius_app_iff hX U).mp inferInstance
  have h := (RingEquiv.ofBijective (TauCeti.powRingHom Γ(X, U) p (natCast_app_eq_zero hX U))
    hbij).apply_symm_apply s
  exact (TauCeti.powRingHom_apply (natCast_app_eq_zero hX U)
    ((ofIsIsoFrobenius hX).app U s)).symm.trans h

/-- **Pushforward of a Frobenius splitting along a section-bijective morphism**: if `f : Z ⟶ X`
induces bijections `f.app U : Γ(X, U) ⟶ Γ(Z, f ⁻¹ᵁ U)` on every open `U : X.Opens`, then any
`σ : Z.FrobeniusSplitting p` pushes forward via `(f.app U)⁻¹ ∘ σ.app (f ⁻¹ᵁ U) ∘ f.app U` to a
`FrobeniusSplitting X p`. -/
noncomputable def pushforward (f : Z ⟶ X) (hbij : ∀ U : X.Opens, Function.Bijective (f.app U))
    (σ : Z.FrobeniusSplitting p) : X.FrobeniusSplitting p where
  app U := (σ.app (f ⁻¹ᵁ U)).congr (RingEquiv.ofBijective (f.app U).hom (hbij U)).symm
  map_app' {U V} hVU s := by
    set eU := RingEquiv.ofBijective (f.app U).hom (hbij U)
    set eV := RingEquiv.ofBijective (f.app V).hom (hbij V)
    refine eV.injective ?_
    have hVU' : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U := fun _ hx ↦ hVU hx
    have hnat : ∀ t : Γ(X, U),
        eV (X.presheaf.map (homOfLE hVU).op t) =
          Z.presheaf.map (homOfLE hVU').op (eU t) := fun t ↦ by
      change (X.presheaf.map (homOfLE hVU).op ≫ f.app V) t =
        (f.app U ≫ Z.presheaf.map (homOfLE hVU').op) t
      rw [Hom.naturality]; congr 3
    change eV (X.presheaf.map (homOfLE hVU).op (eU.symm (σ.app (f ⁻¹ᵁ U) (eU s)))) =
      eV (eV.symm (σ.app (f ⁻¹ᵁ V) (eV (X.presheaf.map (homOfLE hVU).op s))))
    rw [hnat, eU.apply_symm_apply, eV.apply_symm_apply, hnat, σ.map_app]

/-- Intertwining identity for `Scheme.FrobeniusSplitting.pushforward` on sections over `U`. -/
@[simp, grind =]
theorem app_pushforward_apply (f : Z ⟶ X) (hbij : ∀ U : X.Opens, Function.Bijective (f.app U))
    (σ : Z.FrobeniusSplitting p) (U : X.Opens) (s : Γ(X, U)) :
    f.app U ((σ.pushforward f hbij).app U s) = σ.app (f ⁻¹ᵁ U) (f.app U s) :=
  (RingEquiv.ofBijective (f.app U).hom (hbij U)).apply_symm_apply _

/-- **Compatible ideal descent under section-bijective pushforward**: if `σ` compatibly splits a
section-ideal family `I` on `Z`, then `σ.pushforward f hbij` compatibly splits the preimage family
`fun U ↦ (I (f ⁻¹ᵁ U)).comap (f.app U).hom` on `X`. -/
theorem isCompatiblySplit_pushforward_comap (f : Z ⟶ X)
    (hbij : ∀ U : X.Opens, Function.Bijective (f.app U)) (σ : Z.FrobeniusSplitting p)
    {I : ∀ W : Z.Opens, Ideal Γ(Z, W)} (hI : σ.IsCompatiblySplit I) :
    (σ.pushforward f hbij).IsCompatiblySplit (fun U ↦ (I (f ⁻¹ᵁ U)).comap (f.app U).hom) := by
  rw [isCompatiblySplit_iff] at hI ⊢
  intro U
  rw [TauCeti.FrobeniusSplitting.isCompatible_iff]
  intro s hs
  rw [Ideal.mem_comap] at hs ⊢
  change f.app U ((σ.pushforward f hbij).app U s) ∈ I (f ⁻¹ᵁ U)
  rw [app_pushforward_apply]
  exact (TauCeti.FrobeniusSplitting.isCompatible_iff _ _).mp (hI (f ⁻¹ᵁ U)) _ hs

end Basic

end FrobeniusSplitting

/-- Every scheme satisfying `X.IsFrobeniusSplit p` is reduced. -/
theorem IsFrobeniusSplit.isReduced {X : Scheme.{u}} {p : ℕ} [Fact p.Prime]
    (h : X.IsFrobeniusSplit p) : AlgebraicGeometry.IsReduced X :=
  let ⟨σ⟩ := h; σ.isReduced

section SchemeWitnesses

private lemma nontrivial_spec_prod_zmod {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime]
    (φ : R →+* ZMod p) : Nontrivial (Spec (CommRingCat.of (R × ZMod p))) := by
  let f₁ : R × ZMod p →+* ZMod p := φ.comp (RingHom.fst R (ZMod p))
  let f₂ : R × ZMod p →+* ZMod p := RingHom.snd R (ZMod p)
  refine ⟨⟨⟨RingHom.ker f₁, RingHom.ker_isPrime f₁⟩,
    ⟨RingHom.ker f₂, RingHom.ker_isPrime f₂⟩, fun heq ↦ ?_⟩⟩
  have hmem₂ : ((1 : R), (0 : ZMod p)) ∈
      (⟨RingHom.ker f₂, RingHom.ker_isPrime f₂⟩ : PrimeSpectrum (R × ZMod p)).asIdeal := rfl
  rw [← heq] at hmem₂
  have hmem₁ : φ 1 = 0 := hmem₂
  rw [map_one] at hmem₁
  exact one_ne_zero hmem₁

private lemma not_isFrobeniusSplit_spec_prod_zmod_of_not_isReduced {R : Type u} [CommRing R]
    (p : ℕ) [Fact p.Prime] (hR : ¬ _root_.IsReduced R) :
    ¬ (Spec (CommRingCat.of (R × ZMod p))).IsFrobeniusSplit p := by
  rintro ⟨σ⟩
  have hred_prod : _root_.IsReduced (CommRingCat.of (R × ZMod p)) :=
    (AlgebraicGeometry.affine_isReduced_iff _).mp σ.isReduced
  refine hR ⟨fun r ⟨n, hrn⟩ ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    rw [pow_zero] at hrn
    exact @Subsingleton.elim R (subsingleton_of_zero_eq_one hrn.symm) r 0
  · have hnil : IsNilpotent ((r, (0 : ZMod p)) : R × ZMod p) :=
      ⟨n, Prod.ext (by rw [Prod.pow_fst, hrn, Prod.fst_zero]) (zero_pow hn)⟩
    exact congrArg Prod.fst hnil.eq_zero

/-- On `Spec (ZMod p × ZMod p)`, the absolute Frobenius is the identity morphism. -/
theorem frobenius_spec_zmod_prod_eq_id (p : ℕ) [Fact p.Prime] :
    (Spec (CommRingCat.of (ZMod p × ZMod p))).frobenius p
      (by
        have h0 : (p : ZMod p × ZMod p) = 0 :=
          Prod.ext (CharP.cast_eq_zero _ p) (CharP.cast_eq_zero _ p)
        simpa using congr((ΓSpecIso (CommRingCat.of (ZMod p × ZMod p))).inv $h0)) = 𝟙 _ := by
  have h0 : (p : CommRingCat.of (ZMod p × ZMod p)) = 0 :=
    Prod.ext (CharP.cast_eq_zero _ p) (CharP.cast_eq_zero _ p)
  rw [← Spec_map_powRingHom (CommRingCat.of (ZMod p × ZMod p)) h0]
  have hid : CommRingCat.ofHom (TauCeti.powRingHom (CommRingCat.of (ZMod p × ZMod p)) p h0) =
      𝟙 (CommRingCat.of (ZMod p × ZMod p)) :=
    CommRingCat.hom_ext <| RingHom.ext fun ⟨a, b⟩ ↦
      (TauCeti.powRingHom_apply h0 (a, b)).trans (Prod.ext (ZMod.pow_card a) (ZMod.pow_card b))
  rw [hid, Spec.map_id]

/-- The affine scheme `Spec (ZMod p × ZMod p)` is nontrivial, has invertible absolute Frobenius,
and therefore admits a Frobenius splitting. -/
theorem isFrobeniusSplit_spec_zmod_prod (p : ℕ) [Fact p.Prime] :
    Nontrivial (Spec (CommRingCat.of (ZMod p × ZMod p))) ∧
      (Spec (CommRingCat.of (ZMod p × ZMod p))).IsFrobeniusSplit p := by
  refine ⟨nontrivial_spec_prod_zmod p (RingHom.id (ZMod p)), ?_⟩
  have h0 : (p : ZMod p × ZMod p) = 0 :=
    Prod.ext (CharP.cast_eq_zero _ p) (CharP.cast_eq_zero _ p)
  have hX : (p : Γ(Spec (CommRingCat.of (ZMod p × ZMod p)), ⊤)) = 0 := by
    simpa using congr((ΓSpecIso (CommRingCat.of (ZMod p × ZMod p))).inv $h0)
  have hiso : IsIso ((Spec (CommRingCat.of (ZMod p × ZMod p))).frobenius p hX) := by
    rw [frobenius_spec_zmod_prod_eq_id p]; infer_instance
  exact ⟨FrobeniusSplitting.ofIsIsoFrobenius hX⟩

/-- The nontrivial thickened scheme `Spec (TrivSqZeroExt (ZMod p) (ZMod p) × ZMod p)` admits no
Frobenius splitting. -/
theorem not_isFrobeniusSplit_spec_trivSqZeroExt_prod (p : ℕ) [Fact p.Prime] :
    Nontrivial (Spec (CommRingCat.of (TrivSqZeroExt (ZMod p) (ZMod p) × ZMod p))) ∧
      ¬ (Spec (CommRingCat.of (TrivSqZeroExt (ZMod p) (ZMod p) × ZMod p))).IsFrobeniusSplit p := by
  let fstHom : TrivSqZeroExt (ZMod p) (ZMod p) →+* ZMod p :=
    { toFun := TrivSqZeroExt.fst, map_one' := TrivSqZeroExt.fst_one,
      map_mul' := TrivSqZeroExt.fst_mul, map_zero' := TrivSqZeroExt.fst_zero,
      map_add' := TrivSqZeroExt.fst_add }
  exact ⟨nontrivial_spec_prod_zmod p fstHom,
    not_isFrobeniusSplit_spec_prod_zmod_of_not_isReduced p
      (TauCeti.not_isReduced_trivSqZeroExt_zmod p)⟩

/-- The nontrivial thickened scheme `Spec (((ZMod p)[X] ⧸ (X ^ p)) × ZMod p)` admits no Frobenius
splitting. -/
theorem not_isFrobeniusSplit_spec_quotient_X_pow_prod (p : ℕ) [hp : Fact p.Prime] :
    Nontrivial (Spec (CommRingCat.of
      ((Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}) × ZMod p))) ∧
      ¬ (Spec (CommRingCat.of
        ((Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}) ×
          ZMod p))).IsFrobeniusSplit p := by
  let I := Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ p}
  let evalZeroHom : Polynomial (ZMod p) ⧸ I →+* ZMod p :=
    Ideal.Quotient.lift I (Polynomial.evalRingHom 0) fun g hg ↦ by
      rcases Ideal.mem_span_singleton.mp hg with ⟨q, rfl⟩
      simp [hp.out.ne_zero]
  exact ⟨nontrivial_spec_prod_zmod p evalZeroHom,
    not_isFrobeniusSplit_spec_prod_zmod_of_not_isReduced p
      (TauCeti.not_isReduced_quotient_X_pow_zmod p)⟩

end SchemeWitnesses

end AlgebraicGeometry.Scheme
