/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.DedekindDomain.BoundaryValuation
public import PaperLib.RingTheory.EtaleOrder.Conductor

/-!
# Extension-Ring Conductors and Coykendall's Overring Transfer Theorem

This module develops the extension-ring conductor ideal $\mathfrak{f} = (R : S) \subseteq S$ of a
commutative ring $R$ in a commutative $R$-algebra $S$, its bridges to `TauCeti`'s base-ring
annihilator conductor, `PaperLib`'s subalgebra conductor ideal, and `Mathlib`'s monogenic
conductor, quotient-unit power descent modulo $\mathfrak{f}$, and Coykendall's Dedekind overring
transfer theorem. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Extension-ring conductor and conductor bridges** (`Algebra.conductor`,
   `Algebra.le_conductor_iff`, `Algebra.conductor_eq_top_iff`, `Algebra.comap_conductor`,
   `Algebra.conductor_eq_range_conductorIdeal`, `Algebra.conductor_eq_of_range_eq_adjoin`,
   `Algebra.conductor_adjoin_singleton`): $\mathfrak{f} = \{x \in S \mid \forall y \in S,\;
   y x \in \iota_{R,S}(R)\}$ as the largest ideal of $S$ contained in $\iota_{R,S}(R)$, contraction
   identity $\iota_{R,S}^{-1}(\mathfrak{f}) = \mathrm{Ann}_R(S / \iota_{R,S}(R))$ with
   `TauCeti.Algebra.conductor`, identification with `Subalgebra.conductorIdeal` of
   $\iota_{R,S}(R) \subseteq S$, monogenic compatibility with `_root_.conductor`, and nontrivial
   positive and negative witnesses on $\mathbb{Z}$ and $\mathbb{Z} \times \mathbb{Z}$.
2. **Quotient-unit power descent** (`exists_pow_mem_range_algebraMap_of_isCoprime_conductor`): when
   $(S / \mathfrak{f})^\times$ is finite and $\alpha S + \mathfrak{f} = S$, some $m \ge 1$ dividing
   $|(S / \mathfrak{f})^\times|$ satisfies $\alpha^m - 1 \in \mathfrak{f}$ and
   $\alpha^m \in \iota_{R,S}(R)$.
3. **Coykendall's Dedekind overring transfer theorem**
   (`IsHalfFactorialMonoid.exists_irreducible_span_algebraMap_eq_pow_orderOf`,
   `IsHalfFactorialMonoid.orderOf_classGroup_le_two_of_forall_ne_one_exists_prime`,
   `IsHalfFactorialMonoid.card_classGroup_le_two_of_forall_ne_one_exists_prime`,
   `IsHalfFactorialMonoid.overring_of_forall_ne_one_exists_prime`): transferring half-factoriality
   from an integral domain $R$ to an integral Dedekind overring $T \subseteq \mathrm{Frac}(R)$ with
   finite $\mathrm{Cl}(T)$ and finite $(T / \mathfrak{f})^\times$ via Coykendall's boundary
   valuation $\partial_R$, together with an active nontrivial witness on
   $\mathbb{Z} \subseteq \mathbb{Z} \subseteq \mathbb{Q}$.

## Main definitions

- `Algebra.conductor`: extension-ring conductor ideal $\mathfrak{f} = (R : S) \subseteq S$.

## Main results

- `Algebra.conductor_subset_range`, `Algebra.le_conductor_iff`, `Algebra.conductor_eq_top_iff`:
  characterization of `Algebra.conductor R S` as the largest ideal of $S$ inside
  `Set.range (algebraMap R S)` and its surjectivity criterion.
- `Algebra.comap_conductor`, `Algebra.conductor_eq_range_conductorIdeal`,
  `Algebra.conductor_eq_of_range_eq_adjoin`, `Algebra.conductor_adjoin_singleton`: bridges to
  `TauCeti.Algebra.conductor`, `Subalgebra.conductorIdeal`, and `_root_.conductor`.
- `exists_pow_mem_range_algebraMap_of_isCoprime_conductor`: power descent into
  `Set.range (algebraMap R S)` for elements coprime to `Algebra.conductor R S` when
  `(S ⧸ Algebra.conductor R S)ˣ` is finite.
- `IsHalfFactorialMonoid.exists_irreducible_span_algebraMap_eq_pow_orderOf`,
  `IsHalfFactorialMonoid.orderOf_classGroup_le_two_of_forall_ne_one_exists_prime`,
  `IsHalfFactorialMonoid.card_classGroup_le_two_of_forall_ne_one_exists_prime`,
  `IsHalfFactorialMonoid.overring_of_forall_ne_one_exists_prime`: Coykendall's prime-power
  generator descent, class-exponent and class-number bounds $\le 2$, and half-factorial overring
  transfer theorem.

## References

- Jim Coykendall, *On the integral closure of a half-factorial domain*,
  Journal of Pure and Applied Algebra 180 (2003), 25–34, DOI `10.1016/s0022-4049(02)00303-1`.
- Jim Coykendall, *Extensions of Half-Factorial Domains*,
  Lecture Notes in Pure and Applied Mathematics, CRC Press (2005), 46–70,
  DOI `10.1201/9781420028249.ch3`.
- David F. Anderson, Scott T. Chapman, William W. Smith, *Overrings of Half-Factorial Domains*,
  Canadian Mathematical Bulletin 37 (1994), 437–442, DOI `10.4153/cmb-1994-063-2`.
- Alfred Geroldinger, Franz Halter-Koch, *Non-Unique Factorizations*,
  Chapman & Hall/CRC (2006), DOI `10.1201/9781420003208`.
- Robert Gilmer, *Multiplicative Ideal Theory*,
  Queen's Papers in Pure and Applied Mathematics, Queen's University (1968).
-/

public section

section AlgebraConductor

open Algebra Ideal

namespace Algebra

section Conductor

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

variable (R S) in
/-- The extension-ring conductor ideal $\mathfrak{f} = (R : S) := \{x \in S \mid \forall y \in S,\;
y x \in \mathrm{range}(\mathrm{algebraMap}\,R\,S)\}$ of a commutative ring $R$ in a commutative
$R$-algebra $S$. -/
@[expose]
def conductor : Ideal S where
  carrier := {x : S | ∀ y : S, y * x ∈ Set.range (algebraMap R S)}
  add_mem' {a b} ha hb y := by
    rcases ha y with ⟨ra, hra⟩; rcases hb y with ⟨rb, hrb⟩
    exact ⟨ra + rb, by rw [map_add, hra, hrb, mul_add]⟩
  zero_mem' y := ⟨0, by rw [map_zero, mul_zero]⟩
  smul_mem' c {x} hx y := by simpa only [smul_eq_mul, ← mul_assoc] using hx (y * c)

variable (R S) in
/-- Underlying carrier characterization of `Algebra.conductor`. -/
lemma conductor_def :
    (conductor R S : Set S) = {x : S | ∀ y : S, y * x ∈ Set.range (algebraMap R S)} := rfl

/-- Membership characterization for `Algebra.conductor`. -/
@[simp, grind =] lemma mem_conductor_iff {x : S} :
    x ∈ conductor R S ↔ ∀ y : S, y * x ∈ Set.range (algebraMap R S) := Iff.rfl

/-- Every element of `Algebra.conductor R S` lies in the range of `algebraMap R S`. -/
theorem conductor_subset_range : (conductor R S : Set S) ⊆ Set.range (algebraMap R S) :=
  fun _ hx ↦ by simpa only [one_mul] using hx 1

/-- The extension-ring conductor `Algebra.conductor R S` is the largest ideal of $S$ whose
underlying set is contained in `Set.range (algebraMap R S)`. -/
theorem le_conductor_iff (J : Ideal S) :
    J ≤ conductor R S ↔ (J : Set S) ⊆ Set.range (algebraMap R S) :=
  ⟨fun hJ ↦ Set.Subset.trans hJ conductor_subset_range,
    fun hJ _ hx y ↦ hJ (J.mul_mem_left y hx)⟩

/-- The extension-ring conductor `Algebra.conductor R S` equals $\top$ if and only if
`algebraMap R S` is surjective. -/
@[simp] theorem conductor_eq_top_iff :
    conductor R S = ⊤ ↔ Function.Surjective (algebraMap R S) := by
  simp only [Ideal.eq_top_iff_one, mem_conductor_iff, mul_one, Function.Surjective, Set.mem_range]

/-- Contracting `Algebra.conductor R S` along `algebraMap R S` recovers the base-ring
annihilator/colon conductor `TauCeti.Algebra.conductor R S`. -/
@[simp, grind =] theorem comap_conductor :
    (conductor R S).comap (algebraMap R S) = TauCeti.Algebra.conductor R S := by
  ext r
  simp only [Ideal.mem_comap, mem_conductor_iff, TauCeti.Algebra.mem_conductor_iff, Set.mem_range]
  exact forall_congr' fun s ↦ by rw [mul_comm]

/-- `Algebra.conductor R S` coincides with the subalgebra conductor ideal
`Subalgebra.conductorIdeal` of the image subalgebra `(Algebra.ofId R S).range`. -/
theorem conductor_eq_range_conductorIdeal :
    conductor R S = (Algebra.ofId R S).range.conductorIdeal := by
  ext x
  simp only [mem_conductor_iff, Subalgebra.mem_conductorIdeal_iff, AlgHom.mem_range,
    Algebra.ofId_apply, Set.mem_range]
  exact forall_congr' fun y ↦ by rw [mul_comm]

/-- If the image of an intermediate $R$-algebra $A$ in $S$ equals the monogenic $R$-subalgebra
$R[x] \subseteq S$, then `Algebra.conductor A S` coincides with `_root_.conductor R x`. -/
theorem conductor_eq_of_range_eq_adjoin {A : Type*} [CommRing A] [Algebra R A] [Algebra A S]
    [IsScalarTower R A S] {x : S}
    (h : (IsScalarTower.toAlgHom R A S).range = Algebra.adjoin R ({x} : Set S)) :
    conductor A S = _root_.conductor R x := by
  ext a
  simp only [mem_conductor_iff, _root_.mem_conductor_iff]
  exact forall_congr' fun b ↦ by
    rw [mul_comm, ← SetLike.ext_iff.mp h (a * b), AlgHom.mem_range, IsScalarTower.coe_toAlgHom',
      Set.mem_range]

/-- The extension-ring conductor of the monogenic $R$-subalgebra $R[x] \subseteq S$ coincides with
Mathlib's `_root_.conductor R x`. -/
@[simp] theorem conductor_adjoin_singleton (x : S) :
    conductor (Algebra.adjoin R ({x} : Set S)) S = _root_.conductor R x :=
  conductor_eq_of_range_eq_adjoin (Algebra.adjoin R ({x} : Set S)).range_val

end Conductor

section ConductorWitnesses

/-- Positive witness: the extension-ring conductor of $\mathbb{Z}$ in $\mathbb{Z}$ is $\top$. -/
theorem conductor_int_self : conductor ℤ ℤ = ⊤ :=
  conductor_eq_top_iff.mpr Function.surjective_id

/-- Negative witness: the extension-ring conductor of $\mathbb{Z}$ in $\mathbb{Z} \times \mathbb{Z}$
is $\bot$. -/
theorem conductor_int_prod : conductor ℤ (ℤ × ℤ) = ⊥ := by
  have hbot : (Algebra.ofId ℤ (ℤ × ℤ)).range = ⊥ :=
    eq_bot_iff.mpr (by rintro _ ⟨n, rfl⟩; exact Subalgebra.algebraMap_mem ⊥ n)
  rw [conductor_eq_range_conductorIdeal, hbot]
  exact Subalgebra.conductorIdeal_bot_int_prod

/-- Negative witness: the extension-ring conductor of $\mathbb{Z}$ in $\mathbb{Z} \times \mathbb{Z}$
is strictly smaller than $\top$. -/
theorem conductor_int_prod_ne_top : conductor ℤ (ℤ × ℤ) ≠ ⊤ := by
  rw [conductor_int_prod]
  exact bot_ne_top

end ConductorWitnesses

end Algebra

section PowerDescent

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

private lemma isCoprime_conductor_of_isMaximal {P : Ideal S} (hPmax : P.IsMaximal)
    (hP : ¬ Algebra.conductor R S ≤ P) : IsCoprime P (Algebra.conductor R S) :=
  Ideal.isCoprime_iff_sup_eq.mpr <| by_contra fun hne ↦
    hP (le_sup_right.trans (hPmax.eq_of_le hne le_sup_left).symm.le)

/-- For a commutative ring $R$ and a commutative $R$-algebra $S$ with finite quotient unit group
$(S / \mathfrak{f})^\times$ modulo $\mathfrak{f} = \mathrm{Algebra.conductor}\,R\,S$, every
$\alpha \in S$ with $\alpha S$ coprime to $\mathfrak{f}$ admits an integer $m \ge 1$ dividing
$|(S / \mathfrak{f})^\times|$ such that $\alpha^m - 1 \in \mathfrak{f}$ and
$\alpha^m \in \mathrm{range}(\mathrm{algebraMap}\,R\,S)$. -/
theorem exists_pow_mem_range_algebraMap_of_isCoprime_conductor
    [Finite (S ⧸ Algebra.conductor R S)ˣ] {α : S}
    (hcop : IsCoprime (Ideal.span ({α} : Set S)) (Algebra.conductor R S)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ∣ Nat.card (S ⧸ Algebra.conductor R S)ˣ ∧
      α ^ m - 1 ∈ Algebra.conductor R S ∧ α ^ m ∈ Set.range (algebraMap R S) := by
  have h1 : (1 : S) ∈ Ideal.span ({α} : Set S) ⊔ Algebra.conductor R S :=
    (Ideal.isCoprime_iff_sup_eq.mp hcop).symm ▸ Submodule.mem_top
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp h1
  obtain ⟨b, rfl⟩ := mem_span_singleton.mp ha
  have hsub : α * b - 1 = -c := by linear_combination hac
  have hunit : IsUnit (Ideal.Quotient.mk (Algebra.conductor R S) α) := isUnit_iff_exists_inv.mpr
    ⟨Ideal.Quotient.mk (Algebra.conductor R S) b, by
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (Algebra.conductor R S)), Ideal.Quotient.eq]
      exact hsub ▸ (Algebra.conductor R S).neg_mem hc⟩
  let u : (S ⧸ Algebra.conductor R S)ˣ := hunit.unit
  set m := orderOf u
  have hmem_cond : α ^ m - 1 ∈ Algebra.conductor R S := by
    rw [← Ideal.Quotient.eq, map_pow, map_one, ← hunit.unit_spec, ← u.val_pow_eq_pow_val m,
      pow_orderOf_eq_one, Units.val_one]
  obtain ⟨r₀, hr₀⟩ := Algebra.conductor_subset_range hmem_cond
  exact ⟨m, orderOf_pos_iff.mpr (isOfFinOrder_of_finite u), orderOf_dvd_natCard u, hmem_cond,
    ⟨r₀ + 1, by rw [map_add, hr₀, map_one, sub_add_cancel]⟩⟩

end PowerDescent

end AlgebraConductor

section OverringTransfer

open Algebra Ideal IsHalfFactorialMonoid IsDedekindDomain
open scoped nonZeroDivisors

section TransferTheorems

variable {R K : Type*} [CommRing R] [IsDomain R] [IsHalfFactorialMonoid R]
  [Field K] [Algebra R K] [IsFractionRing R K]

private lemma algebraMap_ne_zero_of_injective {A B : Type*} [CommSemiring A] [Semiring B]
    [Algebra A B] (hinj : Function.Injective (algebraMap A B)) {x : A} (hx : x ≠ 0) :
    algebraMap A B x ≠ 0 :=
  fun h0 ↦ hx (hinj (h0.trans (map_zero _).symm))

private lemma boundaryVal_algebraMap_mul_of_irreducible
    {a b : R} (ha : Irreducible a) (hb : Irreducible b) :
    boundaryVal R (algebraMap R K (a * b)) = 2 := by
  rw [map_mul, boundaryVal_mul (mt (IsFractionRing.to_map_eq_zero_iff (K := K)).mp ha.ne_zero)
      (mt (IsFractionRing.to_map_eq_zero_iff (K := K)).mp hb.ne_zero),
    boundaryVal_algebraMap_of_irreducible ha, boundaryVal_algebraMap_of_irreducible hb]
  norm_num

variable {T : Type*} [CommRing T] [Algebra R T] [Algebra T K] [IsScalarTower R T K]
  [Algebra.IsIntegral R T]

omit [Algebra.IsIntegral R T] in
private lemma one_le_boundaryVal_of_isCoprime_conductor [Finite (T ⧸ conductor R T)ˣ]
    (hinj : Function.Injective (algebraMap T K)) {α : T} (hα0 : α ≠ 0) (hαu : ¬ IsUnit α)
    (hcop : IsCoprime (Ideal.span ({α} : Set T)) (conductor R T)) :
    1 ≤ boundaryVal R (algebraMap T K α) := by
  obtain ⟨m, hm1, -, -, ⟨r, hr⟩⟩ := exists_pow_mem_range_algebraMap_of_isCoprime_conductor hcop
  have hαK0 : algebraMap T K α ≠ 0 := algebraMap_ne_zero_of_injective hinj hα0
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact pow_ne_zero m hαK0 (by rw [← map_pow, ← hr, map_zero, map_zero])
  have hαpow : α * α ^ (m - 1) = α ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm1]
  have hru : ¬ IsUnit r := fun hu ↦ hαu <| isUnit_of_mul_isUnit_left
    (hαpow.symm ▸ (hr ▸ hu.map (algebraMap R T)))
  have h1 := one_le_boundaryVal_algebraMap_of_not_isUnit (K := K) hr0 hru
  rw [IsScalarTower.algebraMap_apply R T K, hr, map_pow, boundaryVal_pow hαK0] at h1
  nlinarith

private lemma mul_boundaryVal_eq_of_span_pow_eq_span_algebraMap [IsDomain T]
    (hinj : Function.Injective (algebraMap T K)) {γ : T} (hγ0 : γ ≠ 0) {m : ℕ} {r : R}
    (hspan : Ideal.span ({γ ^ m} : Set T) = Ideal.span ({algebraMap R T r} : Set T)) :
    ↑m * boundaryVal R (algebraMap T K γ) = boundaryVal R (algebraMap R K r) := by
  have hγK0 : algebraMap T K γ ≠ 0 := algebraMap_ne_zero_of_injective hinj hγ0
  have hval := boundaryVal_algebraMap_eq_of_associated_of_isIntegral (R := R) (K := K)
    (Ideal.span_singleton_eq_span_singleton.mp hspan)
  rwa [map_pow, boundaryVal_pow hγK0, ← IsScalarTower.algebraMap_apply R T K] at hval

omit [IsDomain R] [IsHalfFactorialMonoid R] in
private lemma irreducible_of_minimal_pow_span [IsDedekindDomain T]
    (hinj_RT : Function.Injective (algebraMap R T))
    {P : Ideal T} (hPprime : P.IsPrime) (hP0 : P ≠ ⊥)
    {x : T} (hx_irr : Irreducible x)
    (hx_span : Ideal.span ({x} : Set T) = P ^ orderOf (idealClass P))
    {n : ℕ} (hn1 : 1 ≤ n) {c : R}
    (hc_span : Ideal.span ({algebraMap R T c} : Set T) = Ideal.span ({x ^ n} : Set T))
    (hmin : ∀ m : ℕ, 1 ≤ m →
      (∃ b : R, Ideal.span ({algebraMap R T b} : Set T) = Ideal.span ({x ^ m} : Set T)) → n ≤ m) :
    Irreducible c := by
  have hxn0 : x ^ n ≠ 0 := pow_ne_zero n hx_irr.ne_zero
  have hc_assoc := Ideal.span_singleton_eq_span_singleton.mp hc_span
  have hcT0 : algebraMap R T c ≠ 0 := fun h0 ↦ hxn0 (Ideal.span_singleton_eq_bot.mp
    (hc_span.symm.trans (h0 ▸ Ideal.span_singleton_eq_bot.mpr rfl)))
  have hc0 : c ≠ 0 := fun h0 ↦ hcT0 (by rw [h0, map_zero])
  have hxpow : x * x ^ (n - 1) = x ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn1]
  have hcTu : ¬ IsUnit (algebraMap R T c) := fun hu ↦ hx_irr.not_isUnit <|
    isUnit_of_mul_isUnit_left (hxpow.symm ▸ hc_assoc.isUnit_iff.mp hu)
  refine ⟨fun hu ↦ hcTu (hu.map (algebraMap R T)), fun b₁ b₂ hb_mul ↦ ?_⟩
  by_contra! hnot
  rcases hnot with ⟨hb₁u, hb₂u⟩
  have hb₁T0 : algebraMap R T b₁ ≠ 0 :=
    algebraMap_ne_zero_of_injective hinj_RT (left_ne_zero_of_mul (hb_mul ▸ hc0))
  have hb₂T0 : algebraMap R T b₂ ≠ 0 :=
    algebraMap_ne_zero_of_injective hinj_RT (right_ne_zero_of_mul (hb_mul ▸ hc0))
  obtain ⟨m, hm1, hmn, hspan_u⟩ :=
    exists_pos_lt_span_eq_pow_of_mul_span_eq_pow hPprime hP0 hb₁T0
      (mt (isUnit_algebraMap_iff_of_isIntegral hinj_RT b₁).mp hb₁u) hb₂T0
      (mt (isUnit_algebraMap_iff_of_isIntegral hinj_RT b₂).mp hb₂u)
      (by rw [← map_mul, ← hb_mul, hc_span, ← Ideal.span_singleton_pow, hx_span, ← pow_mul])
  exact hmn.not_ge (hmin m hm1
    ⟨b₁, by rw [hspan_u, pow_mul, ← hx_span, Ideal.span_singleton_pow]⟩)

/-- Let $R$ be a half-factorial integral domain with fraction field $K$, and let $T$ be a Dedekind
domain with finite class group $\mathrm{Cl}(T)$ that is an integral $R$-algebra injecting into $K$
with finite conductor quotient unit group $(T / \mathfrak{f})^\times$, where
$\mathfrak{f} = \mathrm{Algebra.conductor}\,R\,T$. For every nonzero prime ideal $P$ of $T$ with
$\mathfrak{f} \not\le P$, there exists an irreducible $\pi \in R$ generating
$P^{\mathrm{orderOf}([P])}$ in $T$ and having radical $P$. -/
theorem IsHalfFactorialMonoid.exists_irreducible_span_algebraMap_eq_pow_orderOf
    [IsDedekindDomain T] [Finite (ClassGroup T)] [Finite (T ⧸ conductor R T)ˣ]
    (hinj : Function.Injective (algebraMap T K))
    {P : Ideal T} (hPprime : P.IsPrime) (hP0 : P ≠ ⊥) (hPcond : ¬ conductor R T ≤ P) :
    ∃ π : R, Irreducible π ∧ Ideal.span ({algebraMap R T π} : Set T) = P ^ orderOf (idealClass P) ∧
      (Ideal.span ({algebraMap R T π} : Set T)).radical = P := by
  classical
  set d := orderOf (idealClass P)
  have hd_pos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
  have hinj_RT := IsFractionRing.algebraMap_injective_of_isScalarTower R T K
  -- Step 1: pick an irreducible generator `x` of `P ^ d` in `T` and descend a power into `R`.
  obtain ⟨x, hx_irr, hx_span⟩ := exists_irreducible_span_eq_pow_orderOf hPprime hP0
  have hcopP := isCoprime_conductor_of_isMaximal (hPprime.isMaximal hP0) hPcond
  obtain ⟨k, hk1, -, -, ⟨c₀, hc₀⟩⟩ :=
    exists_pow_mem_range_algebraMap_of_isCoprime_conductor (hx_span ▸ hcopP.pow_left)
  have hex : ∃ n : ℕ, 1 ≤ n ∧
      ∃ c : R, Ideal.span ({algebraMap R T c} : Set T) = Ideal.span ({x ^ n} : Set T) :=
    ⟨k, hk1, c₀, by rw [hc₀]⟩
  -- Step 2: take the minimal exponent `n ≥ 1`; minimality forces the descended `c ∈ R` irreducible.
  set n := Nat.find hex
  obtain ⟨hn1, c, hc_span⟩ := Nat.find_spec hex
  have hc_irr : Irreducible c :=
    irreducible_of_minimal_pow_span hinj_RT hPprime hP0 hx_irr hx_span hn1 hc_span
      fun m hm1 hb ↦ Nat.find_min' hex ⟨hm1, hb⟩
  -- Step 3: apply Coykendall's boundary valuation to force `n = 1`.
  have hval_xn : (n : ℤ) * boundaryVal R (algebraMap T K x) = 1 := by
    rw [mul_boundaryVal_eq_of_span_pow_eq_span_algebraMap hinj hx_irr.ne_zero hc_span.symm,
      boundaryVal_algebraMap_of_irreducible hc_irr]
  have hn_eq_1 : n = 1 :=
    le_antisymm (by exact_mod_cast Int.le_of_dvd zero_lt_one ⟨_, hval_xn.symm⟩) hn1
  have hspan_final : Ideal.span ({algebraMap R T c} : Set T) = P ^ d := by
    rw [hc_span, (congrArg (x ^ ·) hn_eq_1).trans (pow_one x), hx_span]
  exact ⟨c, hc_irr, hspan_final,
    by rw [hspan_final, Ideal.radical_pow _ hd_pos.ne', hPprime.radical]⟩

private lemma exists_prime_and_irreducible_of_ne_one
    [IsDedekindDomain T] [Finite (ClassGroup T)] [Finite (T ⧸ conductor R T)ˣ]
    (hinj : Function.Injective (algebraMap T K))
    (hprimes : ∀ c : ClassGroup T, c ≠ 1 → ∃ P : Ideal T,
      P.IsPrime ∧ P ≠ ⊥ ∧ ¬ conductor R T ≤ P ∧ idealClass P = c)
    {c : ClassGroup T} (hc : c ≠ 1) :
    ∃ (P : Ideal T) (a : R), P.IsPrime ∧ P ≠ ⊥ ∧ ¬ conductor R T ≤ P ∧ idealClass P = c ∧
      Irreducible a ∧ Ideal.span ({algebraMap R T a} : Set T) = P ^ orderOf c := by
  obtain ⟨P, hPprime, hP0, hPcond, hPclass⟩ := hprimes c hc
  obtain ⟨a, ha_irr, ha_span, -⟩ :=
    exists_irreducible_span_algebraMap_eq_pow_orderOf hinj hPprime hP0 hPcond
  exact ⟨P, a, hPprime, hP0, hPcond, hPclass, ha_irr, hPclass ▸ ha_span⟩

/-- Let $R$ be a half-factorial integral domain with fraction field $K$, and let $T$ be a Dedekind
domain with finite class group $\mathrm{Cl}(T)$ that is an integral $R$-algebra injecting into $K$
with finite $(T / \mathfrak{f})^\times$, where $\mathfrak{f} = \mathrm{Algebra.conductor}\,R\,T$.
If every nontrivial ideal class $c \ne 1$ in $\mathrm{Cl}(T)$ contains a nonzero prime ideal $P$ of
$T$ with $\mathfrak{f} \not\le P$, then every $c \in \mathrm{Cl}(T)$ satisfies
$\mathrm{orderOf}(c) \le 2$. -/
theorem IsHalfFactorialMonoid.orderOf_classGroup_le_two_of_forall_ne_one_exists_prime
    [IsDedekindDomain T] [Finite (ClassGroup T)] [Finite (T ⧸ conductor R T)ˣ]
    (hinj : Function.Injective (algebraMap T K))
    (hprimes : ∀ c : ClassGroup T, c ≠ 1 → ∃ P : Ideal T,
      P.IsPrime ∧ P ≠ ⊥ ∧ ¬ conductor R T ≤ P ∧ idealClass P = c)
    (c : ClassGroup T) : orderOf c ≤ 2 := by
  by_contra! hm2
  set m := orderOf c
  have hc1 : c ≠ 1 := by rintro rfl; exact Nat.not_lt.mpr (by simp [m]) hm2
  -- Step 1: pick primes in `c` and `c⁻¹` with irreducible power generators `a, b ∈ R`.
  obtain ⟨P, a, hPprime, hP0, hPcond, hPclass, ha_irr, ha_span⟩ :=
    exists_prime_and_irreducible_of_ne_one hinj hprimes hc1
  obtain ⟨Q, b, hQprime, hQ0, hQcond, hQclass, hb_irr, hb_span⟩ :=
    exists_prime_and_irreducible_of_ne_one hinj hprimes (inv_ne_one.mpr hc1)
  rw [orderOf_inv] at hb_span
  -- Step 2: write the principal ideal `P * Q = (γ)` and compare boundary valuations of `γ ^ m`
  -- and `a * b`.
  have hPQ0 : P * Q ≠ ⊥ := mul_ne_zero hP0 hQ0
  obtain ⟨γ, hγ_eq : P * Q = Ideal.span ({γ} : Set T)⟩ : (P * Q).IsPrincipal := by
    rw [← idealClass_eq_one_iff hPQ0, idealClass_mul hP0 hQ0, hPclass, hQclass, mul_inv_cancel]
  have hγ0 : γ ≠ 0 := by rintro rfl; exact hPQ0 (hγ_eq.trans Ideal.span_singleton_zero)
  have hγu : ¬ IsUnit γ := fun hu ↦ hPprime.ne_top (top_unique
    ((hγ_eq.trans (Ideal.span_singleton_eq_top.mpr hu)) ▸ (mul_comm P Q ▸ Ideal.mul_le_right)))
  have hγ_ge1 := one_le_boundaryVal_of_isCoprime_conductor hinj hγ0 hγu
    (hγ_eq ▸ IsCoprime.mul_left (isCoprime_conductor_of_isMaximal (hPprime.isMaximal hP0) hPcond)
      (isCoprime_conductor_of_isMaximal (hQprime.isMaximal hQ0) hQcond))
  have hspan_eq : Ideal.span ({γ ^ m} : Set T) = Ideal.span ({algebraMap R T (a * b)} : Set T) := by
    rw [← Ideal.span_singleton_pow, ← hγ_eq, mul_pow, ← ha_span, ← hb_span,
      Ideal.span_singleton_mul_span_singleton, ← map_mul]
  have hval := mul_boundaryVal_eq_of_span_pow_eq_span_algebraMap hinj hγ0 hspan_eq
  rw [boundaryVal_algebraMap_mul_of_irreducible ha_irr hb_irr] at hval
  nlinarith

/-- Let $R$ be a half-factorial integral domain with fraction field $K$, and let $T$ be a Dedekind
domain with finite class group $\mathrm{Cl}(T)$ that is an integral $R$-algebra injecting into $K$
with finite $(T / \mathfrak{f})^\times$, where $\mathfrak{f} = \mathrm{Algebra.conductor}\,R\,T$.
If every nontrivial ideal class $c \ne 1$ in $\mathrm{Cl}(T)$ contains a nonzero prime ideal $P$ of
$T$ with $\mathfrak{f} \not\le P$, then $|\mathrm{Cl}(T)| \le 2$. -/
theorem IsHalfFactorialMonoid.card_classGroup_le_two_of_forall_ne_one_exists_prime
    [IsDedekindDomain T] [Finite (ClassGroup T)] [Finite (T ⧸ conductor R T)ˣ]
    (hinj : Function.Injective (algebraMap T K))
    (hprimes : ∀ c : ClassGroup T, c ≠ 1 → ∃ P : Ideal T,
      P.IsPrime ∧ P ≠ ⊥ ∧ ¬ conductor R T ≤ P ∧ idealClass P = c) :
    Nat.card (ClassGroup T) ≤ 2 := by
  rw [Group.natCard_le_two_iff]
  intro c₁ c₂ hc₁ hc₂
  by_contra hne
  classical
  -- Step 1: every nontrivial class has order 2, so `c₁`, `c₂`, and `c₃ := c₁ * c₂` are nontrivial
  -- classes of order 2 with `c₁ * c₂ * c₃ = 1`.
  have hord2 : ∀ c : ClassGroup T, c ≠ 1 → orderOf c = 2 := fun c hc ↦ by
    have hpos : 0 < orderOf c := orderOf_pos_iff.mpr (isOfFinOrder_of_finite c)
    have hle := orderOf_classGroup_le_two_of_forall_ne_one_exists_prime hinj hprimes c
    have hne1 : orderOf c ≠ 1 := mt orderOf_eq_one_iff.mp hc
    omega
  have hsq : ∀ c : ClassGroup T, c ^ 2 = 1 := fun c ↦
    if hc : c = 1 then by rw [hc, one_pow] else by rw [← hord2 c hc, pow_orderOf_eq_one]
  set c₃ := c₁ * c₂
  have hc₃ : c₃ ≠ 1 := fun h1 ↦ hne <| by
    have h := congrArg (· * c₂) h1
    rwa [mul_assoc, ← sq, hsq c₂, mul_one, one_mul] at h
  -- Step 2: choose prime representatives `P₁, P₂, P₃` and descended irreducibles `a, b, c ∈ R`.
  obtain ⟨P₁, a, -, hP₁0, -, hP₁class, ha_irr, ha_span⟩ :=
    exists_prime_and_irreducible_of_ne_one hinj hprimes hc₁
  obtain ⟨P₂, b, -, hP₂0, -, hP₂class, hb_irr, hb_span⟩ :=
    exists_prime_and_irreducible_of_ne_one hinj hprimes hc₂
  obtain ⟨P₃, c, -, hP₃0, -, hP₃class, hc_irr, hc_span⟩ :=
    exists_prime_and_irreducible_of_ne_one hinj hprimes hc₃
  rw [hord2 c₁ hc₁] at ha_span
  rw [hord2 c₂ hc₂] at hb_span
  rw [hord2 c₃ hc₃] at hc_span
  -- Step 3: write `P₁ * P₂ * P₃ = (α)` and obtain the parity contradiction `2 * ∂_R(α) = 3`.
  have hP123_0 : P₁ * P₂ * P₃ ≠ ⊥ := mul_ne_zero (mul_ne_zero hP₁0 hP₂0) hP₃0
  obtain ⟨α, hα_eq : P₁ * P₂ * P₃ = Ideal.span ({α} : Set T)⟩ : (P₁ * P₂ * P₃).IsPrincipal := by
    rw [← idealClass_eq_one_iff hP123_0, idealClass_mul (mul_ne_zero hP₁0 hP₂0) hP₃0,
      idealClass_mul hP₁0 hP₂0, hP₁class, hP₂class, hP₃class, ← sq]
    exact hsq (c₁ * c₂)
  have hα0 : α ≠ 0 := by rintro rfl; exact hP123_0 (hα_eq.trans Ideal.span_singleton_zero)
  have hspan_eq :
      Ideal.span ({α ^ 2} : Set T) = Ideal.span ({algebraMap R T (a * b * c)} : Set T) := by
    rw [← Ideal.span_singleton_pow, ← hα_eq, mul_pow, mul_pow, ← ha_span, ← hb_span, ← hc_span,
      Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
      ← map_mul, ← map_mul]
  have hval := mul_boundaryVal_eq_of_span_pow_eq_span_algebraMap hinj hα0 hspan_eq
  have hab0 : a * b ≠ 0 := mul_ne_zero ha_irr.ne_zero hb_irr.ne_zero
  rw [map_mul, boundaryVal_mul (mt (IsFractionRing.to_map_eq_zero_iff (K := K)).mp hab0)
      (mt (IsFractionRing.to_map_eq_zero_iff (K := K)).mp hc_irr.ne_zero),
    boundaryVal_algebraMap_mul_of_irreducible ha_irr hb_irr,
    boundaryVal_algebraMap_of_irreducible hc_irr] at hval
  omega

/-- **Coykendall's Dedekind overring transfer theorem**: let $R$ be a half-factorial integral domain
with fraction field $K$, and let $T$ be a Dedekind domain with finite class group $\mathrm{Cl}(T)$
that is an integral $R$-algebra injecting into $K$ with finite $(T / \mathfrak{f})^\times$, where
$\mathfrak{f} = \mathrm{Algebra.conductor}\,R\,T$. If every nontrivial ideal class $c \ne 1$ in
$\mathrm{Cl}(T)$ contains a nonzero prime ideal $P$ of $T$ with $\mathfrak{f} \not\le P$, then $T$
is a half-factorial domain (`IsHalfFactorialMonoid T`). -/
theorem IsHalfFactorialMonoid.overring_of_forall_ne_one_exists_prime
    [IsDedekindDomain T] [Finite (ClassGroup T)] [Finite (T ⧸ conductor R T)ˣ]
    (hinj : Function.Injective (algebraMap T K))
    (hprimes : ∀ c : ClassGroup T, c ≠ 1 → ∃ P : Ideal T,
      P.IsPrime ∧ P ≠ ⊥ ∧ ¬ conductor R T ≤ P ∧ idealClass P = c) :
    IsHalfFactorialMonoid T :=
  isHalfFactorialMonoid_of_card_classGroup_le_two
    (card_classGroup_le_two_of_forall_ne_one_exists_prime hinj hprimes)

end TransferTheorems

section TransferWitness

/-- Active nontrivial witness for `IsHalfFactorialMonoid.overring_of_forall_ne_one_exists_prime`:
$R = T = \mathbb{Z}$ inside $K = \mathbb{Q}$ satisfies all carrier, tower, finiteness, and
prime-class hypotheses nontrivially and transfers `IsHalfFactorialMonoid` to $T$. -/
theorem IsHalfFactorialMonoid.exists_nontrivial_overring_of_forall_ne_one_exists_prime :
    ∃ (R K T : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsHalfFactorialMonoid R)
      (_ : Field K) (_ : Algebra R K) (_ : IsFractionRing R K)
      (_ : CommRing T) (_ : IsDedekindDomain T) (_ : Algebra R T) (_ : Algebra T K)
      (_ : IsScalarTower R T K) (_ : Algebra.IsIntegral R T)
      (_ : Finite (ClassGroup T)) (_ : Finite (T ⧸ conductor R T)ˣ),
      Nontrivial R ∧ Nontrivial T ∧ Function.Injective (algebraMap T K) ∧
      (∀ c : ClassGroup T, c ≠ 1 → ∃ P : Ideal T,
        P.IsPrime ∧ P ≠ ⊥ ∧ ¬ conductor R T ≤ P ∧ idealClass P = c) ∧
      IsHalfFactorialMonoid T := by
  have hsubQ : Subsingleton (ℤ ⧸ conductor ℤ ℤ) := by
    rw [conductor_int_self]
    exact Ideal.Quotient.subsingleton_iff.mpr rfl
  have hfinU : Finite (ℤ ⧸ conductor ℤ ℤ)ˣ := Finite.of_subsingleton
  have hsubCl : Subsingleton (ClassGroup ℤ) :=
    Fintype.card_le_one_iff_subsingleton.mp (card_classGroup_eq_one (R := ℤ)).le
  have hprimes : ∀ c : ClassGroup ℤ, c ≠ 1 → ∃ P : Ideal ℤ,
      P.IsPrime ∧ P ≠ ⊥ ∧ ¬ conductor ℤ ℤ ≤ P ∧ idealClass P = c :=
    fun c hc ↦ absurd (Subsingleton.elim c 1) hc
  exact ⟨ℤ, ℚ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hfinU, inferInstance, inferInstance,
    IsFractionRing.injective ℤ ℚ, hprimes,
    IsHalfFactorialMonoid.overring_of_forall_ne_one_exists_prime
      (R := ℤ) (K := ℚ) (T := ℤ) (IsFractionRing.injective ℤ ℚ) hprimes⟩

end TransferWitness

end OverringTransfer
