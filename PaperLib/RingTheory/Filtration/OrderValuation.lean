/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Filtration.Basic
public import Mathlib.RingTheory.Valuation.Basic

import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Sublevel Valuation Filtrations, Quasi-Monomial Rays, and Order Valuations

This module develops set-theoretic sublevel filtrations, exact valuation strata, and
Boucksom-Hisamoto-Jonsson quasi-monomial ray filtrations, together with `ℕ∞`-valued order
valuations on commutative semirings, their induced multiplicative and associated-graded-integral
valuation ideal filtrations (`Ideal.IsMulFiltration`, `Ideal.IsIntegralAssociatedGraded`), their
canonical equivalence with `AddValuation R ℕ∞` over commutative rings, polynomial trailing-degree
pullbacks, and univariate and bivariate separation witnesses for finite Rees algebra generation
(`Ideal.IsFinitelyGeneratedRees` via `TauCeti.coeffSubalgebra`).

## Main declarations

* `OrderValuation.valuationFiltrationSet`, `OrderValuation.valuationExactStratum`,
  `OrderValuation.quasiMonomialRayValuation`, `OrderValuation.bhjDegreeFiltration`,
  `OrderValuation.rayDegreeFiltration`, `OrderValuation.bhjDegreeFiltration_eq_rayDegreeFiltration`,
  `OrderValuation.bhjDegreeFiltration_diff_succ_eq_rayDegreeFiltration_diff_succ`: sublevel sets,
  exact strata, slope-`k` quasi-monomial ray weights, and bidegree filtration comparisons.
* `OrderValuation.IsOrderValuation`, `OrderValuation.IsDomainOrderValuation`,
  `OrderValuation.valuationIdeal`, `OrderValuation.mem_valuationIdeal_iff`,
  `OrderValuation.instIsMulFiltrationValuationIdeal`,
  `OrderValuation.instIsIntegralAssociatedGradedValuationIdeal`: superadditive and additive order
  valuations on commutative semirings and their valuation ideal filtrations.
* `OrderValuation.instIsDomainOrderValuationAddValuation`,
  `OrderValuation.IsDomainOrderValuation.toAddValuation`,
  `OrderValuation.domainOrderValuationEquivAddValuation`,
  `OrderValuation.trailingDegreeAddValuation`: canonical bridge between domain order valuations and
  `AddValuation R ℕ∞` on commutative rings and trailing-degree pullbacks into `S[X]`.
* `OrderValuation.radicalOrderX`, `OrderValuation.not_isOrderValuation_radicalOrderX`,
  `OrderValuation.prodZeroIndicator`, `OrderValuation.exists_isOrderValuation_not_domain`,
  `OrderValuation.not_isIntegralAssociatedGraded_crossIdeal`,
  `OrderValuation.ordX0Valuation`, `OrderValuation.isFinitelyGeneratedRees_ordX0Valuation`,
  `OrderValuation.shiftX0AlgEquiv`, `OrderValuation.ordShiftedX0Valuation`,
  `OrderValuation.isFinitelyGeneratedRees_ordShiftedX0Valuation`,
  `OrderValuation.centerX0Valuation`,
  `OrderValuation.not_isFinitelyGeneratedRees_centerX0Valuation`: polynomial, product-ring, and
  bivariate divisorial vs. composite center valuation witnesses.
-/

public section

namespace OrderValuation

/-! ### Sublevel filtration sets, exact strata, and quasi-monomial ray filtrations -/

section SublevelAndRayFiltrations

variable {α : Type*}

/-- The threshold-`k` sublevel filtration set `{f : α | k ≤ v f}` of `v : α → ℕ`. -/
def valuationFiltrationSet (v : α → ℕ) (k : ℕ) : Set α := {f : α | k ≤ v f}

/-- Definitional unfolding of `OrderValuation.valuationFiltrationSet`. -/
lemma valuationFiltrationSet_def (v : α → ℕ) (k : ℕ) :
    valuationFiltrationSet v k = {f : α | k ≤ v f} := (rfl)

/-- Membership characterization of `OrderValuation.valuationFiltrationSet`. -/
@[simp, grind =]
lemma mem_valuationFiltrationSet_iff {v : α → ℕ} {k : ℕ} {f : α} :
    f ∈ valuationFiltrationSet v k ↔ k ≤ v f := Iff.rfl

/-- At threshold `0`, `valuationFiltrationSet v 0` is the full set `Set.univ`. -/
@[simp, grind =]
theorem valuationFiltrationSet_zero (v : α → ℕ) : valuationFiltrationSet v 0 = Set.univ := by
  ext f; simp

/-- For any `v : α → ℕ`, `valuationFiltrationSet v` is antitone in `k : ℕ`. -/
theorem valuationFiltrationSet_antitone (v : α → ℕ) : Antitone (valuationFiltrationSet v) :=
  fun _ _ hkl _ hf ↦ le_trans hkl hf

/-- Exact valuation stratum of elements in `valuationFiltrationSet v k` outside level `k + 1`. -/
def valuationExactStratum (v : α → ℕ) (k : ℕ) : Set α :=
  {f : α | f ∈ valuationFiltrationSet v k ∧ f ∉ valuationFiltrationSet v (k + 1)}

/-- Definitional unfolding of `OrderValuation.valuationExactStratum`. -/
lemma valuationExactStratum_def (v : α → ℕ) (k : ℕ) :
    valuationExactStratum v k =
      {f : α | f ∈ valuationFiltrationSet v k ∧ f ∉ valuationFiltrationSet v (k + 1)} := (rfl)

/-- `valuationExactStratum v k` coincides with the set difference of consecutive sublevel sets. -/
theorem valuationExactStratum_eq_diff (v : α → ℕ) (k : ℕ) :
    valuationExactStratum v k =
      valuationFiltrationSet v k \ valuationFiltrationSet v (k + 1) := (rfl)

/-- An element `f : α` lies in `valuationExactStratum v k` if and only if `v f = k`. -/
@[simp, grind =]
theorem mem_valuationExactStratum_iff {v : α → ℕ} {k : ℕ} {f : α} :
    f ∈ valuationExactStratum v k ↔ v f = k := by
  simp only [valuationExactStratum, Set.mem_ofPred_eq, mem_valuationFiltrationSet_iff]; omega

/-- Exact valuation strata of `v : α → ℕ` at distinct thresholds `k ≠ l` are disjoint. -/
theorem disjoint_valuationExactStratum (v : α → ℕ) {k l : ℕ} (hkl : k ≠ l) :
    Disjoint (valuationExactStratum v k) (valuationExactStratum v l) :=
  Set.disjoint_left.mpr fun _ hk hl ↦
    hkl ((mem_valuationExactStratum_iff.mp hk).symm.trans (mem_valuationExactStratum_iff.mp hl))

/-- The family `valuationExactStratum v` of exact valuation strata is pairwise disjoint. -/
theorem pairwise_disjoint_valuationExactStratum (v : α → ℕ) :
    Pairwise fun k l ↦ Disjoint (valuationExactStratum v k) (valuationExactStratum v l) :=
  fun _ _ hkl ↦ disjoint_valuationExactStratum v hkl

/-- Slope-`k` quasi-monomial ray weight `k * ordX f + vE f` associated to `ordX vE : α → ℕ`. -/
def quasiMonomialRayValuation (ordX vE : α → ℕ) (k : ℕ) (f : α) : ℕ := k * ordX f + vE f

/-- Definitional unfolding of `OrderValuation.quasiMonomialRayValuation`. -/
lemma quasiMonomialRayValuation_def (ordX vE : α → ℕ) (k : ℕ) :
    quasiMonomialRayValuation ordX vE k = fun f ↦ k * ordX f + vE f := (rfl)

/-- Pointwise evaluation of `OrderValuation.quasiMonomialRayValuation`. -/
@[simp, grind =]
lemma quasiMonomialRayValuation_apply (ordX vE : α → ℕ) (k : ℕ) (f : α) :
    quasiMonomialRayValuation ordX vE k f = k * ordX f + vE f := (rfl)

/-- At slope `0`, `quasiMonomialRayValuation ordX vE 0` equals `vE`. -/
@[simp, grind =]
theorem quasiMonomialRayValuation_zero (ordX vE : α → ℕ) :
    quasiMonomialRayValuation ordX vE 0 = vE := by ext f; simp

/-- Whenever `ordX f = m`, `k * m + j ≤ quasiMonomialRayValuation ordX vE k f` iff `j ≤ vE f`. -/
theorem le_quasiMonomialRayValuation_iff_of_ordX_eq {ordX vE : α → ℕ} (k : ℕ) {m : ℕ} (j : ℕ)
    {f : α} (hf : ordX f = m) :
    k * m + j ≤ quasiMonomialRayValuation ordX vE k f ↔ j ≤ vE f := by simp [hf]

/-- Boucksom-Hisamoto-Jonsson degree-`m` filtration piece `{f : α | ordX f = m ∧ j ≤ vE f}`. -/
def bhjDegreeFiltration (ordX vE : α → ℕ) (m j : ℕ) : Set α := {f : α | ordX f = m ∧ j ≤ vE f}

/-- Definitional unfolding of `OrderValuation.bhjDegreeFiltration`. -/
lemma bhjDegreeFiltration_def (ordX vE : α → ℕ) (m j : ℕ) :
    bhjDegreeFiltration ordX vE m j = {f : α | ordX f = m ∧ j ≤ vE f} := (rfl)

/-- Membership characterization of `OrderValuation.bhjDegreeFiltration`. -/
@[simp, grind =]
lemma mem_bhjDegreeFiltration_iff {ordX vE : α → ℕ} {m j : ℕ} {f : α} :
    f ∈ bhjDegreeFiltration ordX vE m j ↔ ordX f = m ∧ j ≤ vE f := Iff.rfl

/-- At fixed `m : ℕ`, `bhjDegreeFiltration ordX vE m` is antitone in the threshold `j : ℕ`. -/
theorem bhjDegreeFiltration_antitone (ordX vE : α → ℕ) (m : ℕ) :
    Antitone (bhjDegreeFiltration ordX vE m) := fun _ _ hij _ hf ↦ ⟨hf.1, le_trans hij hf.2⟩

/-- Slope-`k` ray degree-`m` piece `{f : α | ordX f = m ∧ l ≤ quasiMonomialRayValuation ...}`. -/
def rayDegreeFiltration (ordX vE : α → ℕ) (k m l : ℕ) : Set α :=
  {f : α | ordX f = m ∧ l ≤ quasiMonomialRayValuation ordX vE k f}

/-- Definitional unfolding of `OrderValuation.rayDegreeFiltration`. -/
lemma rayDegreeFiltration_def (ordX vE : α → ℕ) (k m l : ℕ) :
    rayDegreeFiltration ordX vE k m l =
      {f : α | ordX f = m ∧ l ≤ quasiMonomialRayValuation ordX vE k f} := (rfl)

/-- Membership characterization of `OrderValuation.rayDegreeFiltration`. -/
@[simp, grind =]
lemma mem_rayDegreeFiltration_iff {ordX vE : α → ℕ} {k m l : ℕ} {f : α} :
    f ∈ rayDegreeFiltration ordX vE k m l ↔ ordX f = m ∧ l ≤ k * ordX f + vE f := Iff.rfl

/-- At fixed slope `k` and degree `m`, `rayDegreeFiltration ordX vE k m` is antitone in `l`. -/
theorem rayDegreeFiltration_antitone (ordX vE : α → ℕ) (k m : ℕ) :
    Antitone (rayDegreeFiltration ordX vE k m) := fun _ _ hll' _ hf ↦ ⟨hf.1, le_trans hll' hf.2⟩

/-- For all `k, m, j : ℕ`, `bhjDegreeFiltration ordX vE m j` equals the ray piece at `k * m + j`. -/
theorem bhjDegreeFiltration_eq_rayDegreeFiltration (ordX vE : α → ℕ) (k m j : ℕ) :
    bhjDegreeFiltration ordX vE m j = rayDegreeFiltration ordX vE k m (k * m + j) := by
  ext f; exact and_congr_right fun hf ↦ (le_quasiMonomialRayValuation_iff_of_ordX_eq k j hf).symm

/-- Successive difference strata of `bhjDegreeFiltration` and `rayDegreeFiltration` coincide at
the shifted threshold `k * m + j`. -/
theorem bhjDegreeFiltration_diff_succ_eq_rayDegreeFiltration_diff_succ (ordX vE : α → ℕ)
    (k m j : ℕ) :
    bhjDegreeFiltration ordX vE m j \ bhjDegreeFiltration ordX vE m (j + 1) =
      rayDegreeFiltration ordX vE k m (k * m + j) \
        rayDegreeFiltration ordX vE k m (k * m + j + 1) := by
  simp only [bhjDegreeFiltration_eq_rayDegreeFiltration _ _ k, Nat.add_assoc]

end SublevelAndRayFiltrations

section SublevelMultiplicativity

variable {α : Type*} [Mul α]

/-- Superadditivity `v f + v g ≤ v (f * g)` carries `valuationFiltrationSet v k` and level `l`
into `valuationFiltrationSet v (k + l)`. -/
theorem mul_mem_valuationFiltrationSet {v : α → ℕ} {k l : ℕ} {f g : α}
    (hf : f ∈ valuationFiltrationSet v k) (hg : g ∈ valuationFiltrationSet v l)
    (hmul : v f + v g ≤ v (f * g)) : f * g ∈ valuationFiltrationSet v (k + l) :=
  le_trans (add_le_add hf hg) hmul

/-- Additivity `v (f * g) = v f + v g` carries `valuationExactStratum v k` and stratum `l` into
`valuationExactStratum v (k + l)`. -/
theorem mul_mem_valuationExactStratum {v : α → ℕ} {k l : ℕ} {f g : α}
    (hf : f ∈ valuationExactStratum v k) (hg : g ∈ valuationExactStratum v l)
    (hmul : v (f * g) = v f + v g) : f * g ∈ valuationExactStratum v (k + l) := by
  rw [mem_valuationExactStratum_iff] at hf hg ⊢; rw [hmul, hf, hg]

end SublevelMultiplicativity

/-! ### Order valuations on commutative semirings and valuation ideals -/

section OrderValuationsSemiring

variable {R : Type*} [CommSemiring R]

/-- Superadditive `ℕ∞`-valued order valuation on a commutative semiring `R`. -/
class IsOrderValuation (v : R → ℕ∞) : Prop where
  /-- Zero has infinite vanishing order `v 0 = ⊤`. -/
  map_zero : v 0 = ⊤
  /-- Unity has vanishing order `v 1 = 0`. -/
  map_one : v 1 = 0
  /-- Ultrametric inequality `min (v f) (v g) ≤ v (f + g)` under addition. -/
  min_le_add : ∀ f g : R, min (v f) (v g) ≤ v (f + g)
  /-- Superadditivity `v f + v g ≤ v (f * g)` under multiplication. -/
  add_le_mul : ∀ f g : R, v f + v g ≤ v (f * g)

/-- Unfolding characterization of `OrderValuation.IsOrderValuation`. -/
@[grind =]
lemma isOrderValuation_iff (v : R → ℕ∞) :
    IsOrderValuation v ↔
      v 0 = ⊤ ∧ v 1 = 0 ∧ (∀ f g : R, min (v f) (v g) ≤ v (f + g)) ∧
        ∀ f g : R, v f + v g ≤ v (f * g) :=
  ⟨fun h ↦ ⟨h.map_zero, h.map_one, h.min_le_add, h.add_le_mul⟩,
    fun ⟨h0, h1, hadd, hmul⟩ ↦ ⟨h0, h1, hadd, hmul⟩⟩

/-- Lower bounds `c ≤ v f` and `c ≤ v g` persist to `c ≤ v (f + g)` for an order valuation `v`. -/
theorem IsOrderValuation.le_add {v : R → ℕ∞} [hv : IsOrderValuation v] {c : ℕ∞} {f g : R}
    (hf : c ≤ v f) (hg : c ≤ v g) : c ≤ v (f + g) :=
  (le_min hf hg).trans (hv.min_le_add f g)

/-- Right multiplication does not decrease an order valuation: `v f ≤ v (f * g)`. -/
theorem IsOrderValuation.le_mul_left {v : R → ℕ∞} [hv : IsOrderValuation v] (f g : R) :
    v f ≤ v (f * g) := le_self_add.trans (hv.add_le_mul f g)

/-- Left multiplication does not decrease an order valuation: `v g ≤ v (f * g)`. -/
theorem IsOrderValuation.le_mul_right {v : R → ℕ∞} [hv : IsOrderValuation v] (f g : R) :
    v g ≤ v (f * g) := le_add_self.trans (hv.add_le_mul f g)

/-- Powers satisfy `n • v f ≤ v (f ^ n)` under any order valuation `v`. -/
theorem IsOrderValuation.nsmul_le_pow {v : R → ℕ∞} [hv : IsOrderValuation v] (f : R) (n : ℕ) :
    n • v f ≤ v (f ^ n) := by
  induction n with
  | zero => simp [hv.map_one]
  | succ n ih =>
    rw [pow_succ, succ_nsmul]; exact (add_le_add ih le_rfl).trans (hv.add_le_mul (f ^ n) f)

/-- Pulling back an order valuation along a semiring homomorphism preserves `IsOrderValuation`. -/
theorem IsOrderValuation.comap {A F : Type*} [CommSemiring A] [FunLike F A R] [RingHomClass F A R]
    {v : R → ℕ∞} [hv : IsOrderValuation v] (φ : F) : IsOrderValuation (fun a ↦ v (φ a)) where
  map_zero := by rw [_root_.map_zero, hv.map_zero]
  map_one := by rw [_root_.map_one, hv.map_one]
  min_le_add a b := by rw [_root_.map_add]; exact hv.min_le_add (φ a) (φ b)
  add_le_mul a b := by rw [_root_.map_mul]; exact hv.add_le_mul (φ a) (φ b)

/-- Invariance of `IsOrderValuation` under composition with a ring equivalence. -/
theorem isOrderValuation_comp_ringEquiv_iff {A : Type*} [CommSemiring A] (e : A ≃+* R)
    (v : R → ℕ∞) : IsOrderValuation (fun a ↦ v (e a)) ↔ IsOrderValuation v :=
  ⟨fun h ↦ by
    simpa only [RingEquiv.apply_symm_apply] using
      IsOrderValuation.comap (v := fun a ↦ v (e a)) (hv := h) e.symm,
    fun h ↦ IsOrderValuation.comap (v := v) (hv := h) e⟩

/-- Additive order valuation on `R` satisfying exact multiplicativity `v (f * g) = v f + v g`. -/
class IsDomainOrderValuation (v : R → ℕ∞) : Prop extends IsOrderValuation v where
  /-- Exact additivity `v (f * g) = v f + v g` on products. -/
  map_mul : ∀ f g : R, v (f * g) = v f + v g

/-- Unfolding characterization of `OrderValuation.IsDomainOrderValuation`. -/
@[grind =]
lemma isDomainOrderValuation_iff (v : R → ℕ∞) :
    IsDomainOrderValuation v ↔ IsOrderValuation v ∧ ∀ f g : R, v (f * g) = v f + v g :=
  ⟨fun h ↦ ⟨h.toIsOrderValuation, h.map_mul⟩,
    fun ⟨hv, hmul⟩ ↦ { toIsOrderValuation := hv, map_mul := hmul }⟩

/-- Powers satisfy `v (f ^ n) = n • v f` under a domain order valuation `v`. -/
theorem IsDomainOrderValuation.map_pow {v : R → ℕ∞} [hv : IsDomainOrderValuation v] (f : R)
    (n : ℕ) : v (f ^ n) = n • v f := by
  induction n with
  | zero => simp [hv.map_one]
  | succ n ih => rw [pow_succ, hv.map_mul, ih, succ_nsmul]

/-- Pulling back a domain order valuation along a semiring homomorphism preserves it. -/
theorem IsDomainOrderValuation.comap {A F : Type*} [CommSemiring A] [FunLike F A R]
    [RingHomClass F A R] {v : R → ℕ∞} [hv : IsDomainOrderValuation v] (φ : F) :
    IsDomainOrderValuation (fun a ↦ v (φ a)) :=
  { IsOrderValuation.comap φ with map_mul := fun a b ↦ by rw [_root_.map_mul, hv.map_mul] }

/-- Invariance of `IsDomainOrderValuation` under composition with a ring equivalence. -/
theorem isDomainOrderValuation_comp_ringEquiv_iff {A : Type*} [CommSemiring A] (e : A ≃+* R)
    (v : R → ℕ∞) : IsDomainOrderValuation (fun a ↦ v (e a)) ↔ IsDomainOrderValuation v :=
  ⟨fun h ↦ by
    simpa only [RingEquiv.apply_symm_apply] using
      IsDomainOrderValuation.comap (v := fun a ↦ v (e a)) (hv := h) e.symm,
    fun h ↦ IsDomainOrderValuation.comap (v := v) (hv := h) e⟩

/-- The degree-`k` valuation ideal of `R` spanned by `{f : R | (k : ℕ∞) ≤ v f}`. -/
def valuationIdeal (v : R → ℕ∞) (k : ℕ) : Ideal R := Ideal.span {f : R | (k : ℕ∞) ≤ v f}

/-- Definitional unfolding of `OrderValuation.valuationIdeal`. -/
lemma valuationIdeal_def (v : R → ℕ∞) (k : ℕ) :
    valuationIdeal v k = Ideal.span {f : R | (k : ℕ∞) ≤ v f} := (rfl)

/-- For any `v : R → ℕ∞`, `valuationIdeal v` is antitone in `k : ℕ`. -/
theorem valuationIdeal_antitone (v : R → ℕ∞) : Antitone (valuationIdeal v) :=
  fun _ _ hk ↦ Ideal.span_mono fun _ (hf : (_ : ℕ∞) ≤ _) ↦ (Nat.cast_le.mpr hk).trans hf

/-- For an order valuation `v : R → ℕ∞`, `f ∈ valuationIdeal v k` iff `(k : ℕ∞) ≤ v f`. -/
@[simp, grind =]
theorem mem_valuationIdeal_iff {v : R → ℕ∞} [hv : IsOrderValuation v] {k : ℕ} {f : R} :
    f ∈ valuationIdeal v k ↔ (k : ℕ∞) ≤ v f := by
  let J : Ideal R :=
    { carrier := {g : R | (k : ℕ∞) ≤ v g}
      add_mem' := fun ha hb ↦ hv.le_add ha hb
      zero_mem' := by simp [hv.map_zero]
      smul_mem' := fun r a ha ↦ ha.trans (by simpa only [smul_eq_mul] using hv.le_mul_right r a) }
  exact ⟨fun hf ↦ (Submodule.span_le.mpr subset_rfl : valuationIdeal v k ≤ J) hf,
    fun hf ↦ Ideal.subset_span hf⟩

/-- At degree `0`, `valuationIdeal v 0` is the unit ideal `⊤` for any order valuation `v`. -/
@[simp, grind =]
theorem valuationIdeal_zero (v : R → ℕ∞) [IsOrderValuation v] : valuationIdeal v 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one, mem_valuationIdeal_iff]; simp

/-- For an order valuation `v`, `f ∈ valuationIdeal v k` and `f ∉ valuationIdeal v (k + 1)` holds
if and only if `v f = k`. -/
theorem mem_valuationIdeal_and_notMem_succ_iff {v : R → ℕ∞} [IsOrderValuation v] {k : ℕ} {f : R} :
    (f ∈ valuationIdeal v k ∧ f ∉ valuationIdeal v (k + 1)) ↔ v f = k := by
  rw [mem_valuationIdeal_iff, mem_valuationIdeal_iff]
  cases hvf : v f with
  | top => simp
  | coe n => norm_cast; omega

/-- When `v f ≠ ⊤`, membership in `valuationIdeal v k` agrees with `valuationFiltrationSet` of the
`ENat.toNat` truncation `fun g ↦ (v g).toNat`. -/
theorem mem_valuationIdeal_iff_mem_valuationFiltrationSet {v : R → ℕ∞} [IsOrderValuation v]
    (k : ℕ) {f : R} (hf : v f ≠ ⊤) :
    f ∈ valuationIdeal v k ↔ f ∈ valuationFiltrationSet (fun g ↦ (v g).toNat) k := by
  rw [mem_valuationIdeal_iff, mem_valuationFiltrationSet_iff, ← ENat.natCast_le_natCast,
    ENat.natCast_toNat hf]

/-- When `v f ≠ ⊤`, belonging to `valuationIdeal v k` outside `valuationIdeal v (k + 1)` agrees
with `valuationExactStratum` of `fun g ↦ (v g).toNat`. -/
theorem mem_valuationIdeal_and_notMem_succ_iff_mem_valuationExactStratum {v : R → ℕ∞}
    [IsOrderValuation v] (k : ℕ) {f : R} (hf : v f ≠ ⊤) :
    (f ∈ valuationIdeal v k ∧ f ∉ valuationIdeal v (k + 1)) ↔
      f ∈ valuationExactStratum (fun g ↦ (v g).toNat) k := by
  rw [valuationExactStratum_def, Set.mem_ofPred_eq,
    mem_valuationIdeal_iff_mem_valuationFiltrationSet k hf,
    mem_valuationIdeal_iff_mem_valuationFiltrationSet (k + 1) hf]

/-- For every order valuation `v : R → ℕ∞`, `valuationIdeal v` is a multiplicative filtration. -/
instance instIsMulFiltrationValuationIdeal {v : R → ℕ∞} [hv : IsOrderValuation v] :
    Ideal.IsMulFiltration (valuationIdeal v) where
  zero_eq_top := valuationIdeal_zero v
  antitone := valuationIdeal_antitone v
  mul_le k l := Submodule.mul_le.mpr fun f hf g hg ↦ by
    rw [mem_valuationIdeal_iff] at hf hg ⊢
    exact (ENat.natCast_add k l).symm ▸ (add_le_add hf hg).trans (hv.add_le_mul f g)

/-- For every order valuation `v : R → ℕ∞`, `valuationIdeal v` is a proper ideal filtration. -/
theorem isProperFiltration_valuationIdeal {v : R → ℕ∞} [hv : IsOrderValuation v] :
    Ideal.IsProperFiltration (valuationIdeal v) := by
  rw [Ideal.isProperFiltration_iff, ne_eq, Ideal.eq_top_iff_one, mem_valuationIdeal_iff, hv.map_one]
  simp

/-- For every domain order valuation `v : R → ℕ∞`, `valuationIdeal v` satisfies
`Ideal.IsIntegralAssociatedGraded`. -/
instance instIsIntegralAssociatedGradedValuationIdeal {v : R → ℕ∞}
    [hv : IsDomainOrderValuation v] : Ideal.IsIntegralAssociatedGraded (valuationIdeal v) where
  one_notMem_one := by rw [mem_valuationIdeal_iff, hv.map_one]; simp
  mul_notMem_add_one {k l f g} hfk hfk1 hgl hgl1 hmul := by
    have hvf : v f = k := mem_valuationIdeal_and_notMem_succ_iff.mp ⟨hfk, hfk1⟩
    have hvg : v g = l := mem_valuationIdeal_and_notMem_succ_iff.mp ⟨hgl, hgl1⟩
    rw [mem_valuationIdeal_iff, hv.map_mul, hvf, hvg, ← ENat.natCast_add] at hmul
    norm_cast at hmul; omega

end OrderValuationsSemiring

/-! ### Additive valuation bridge and trailing-degree pullbacks -/

section AddValuationEquiv

variable {R : Type*} [CommRing R]

/-- Every `v : AddValuation R ℕ∞` on a commutative ring `R` is a domain order valuation. -/
instance instIsDomainOrderValuationAddValuation (v : AddValuation R ℕ∞) :
    IsDomainOrderValuation v where
  map_zero := v.map_zero
  map_one := v.map_one
  min_le_add := v.map_add
  add_le_mul f g := (v.map_mul f g).ge
  map_mul := v.map_mul

/-- Bundled `AddValuation R ℕ∞` associated to a domain order valuation `v : R → ℕ∞`. -/
def IsDomainOrderValuation.toAddValuation (v : R → ℕ∞) [hv : IsDomainOrderValuation v] :
    AddValuation R ℕ∞ :=
  AddValuation.of v hv.map_zero hv.map_one hv.min_le_add hv.map_mul

/-- Definitional unfolding of `OrderValuation.IsDomainOrderValuation.toAddValuation`. -/
lemma IsDomainOrderValuation.toAddValuation_def (v : R → ℕ∞) [hv : IsDomainOrderValuation v] :
    IsDomainOrderValuation.toAddValuation v =
      AddValuation.of v hv.map_zero hv.map_one hv.min_le_add hv.map_mul := (rfl)

/-- Pointwise evaluation of `OrderValuation.IsDomainOrderValuation.toAddValuation`. -/
@[simp, grind =]
lemma IsDomainOrderValuation.toAddValuation_apply (v : R → ℕ∞) [IsDomainOrderValuation v]
    (f : R) : IsDomainOrderValuation.toAddValuation v f = v f := (rfl)

variable (R) in
/-- Canonical equivalence between domain order valuations on `R` and `AddValuation R ℕ∞`. -/
def domainOrderValuationEquivAddValuation :
    {v : R → ℕ∞ // IsDomainOrderValuation v} ≃ AddValuation R ℕ∞ where
  toFun v := @IsDomainOrderValuation.toAddValuation R _ v.1 v.2
  invFun w := ⟨w, inferInstance⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  right_inv _ := AddValuation.ext fun _ ↦ rfl

/-- Forward evaluation of `OrderValuation.domainOrderValuationEquivAddValuation`. -/
@[simp, grind =]
lemma domainOrderValuationEquivAddValuation_apply {v : R → ℕ∞} (hv : IsDomainOrderValuation v)
    (f : R) : domainOrderValuationEquivAddValuation R ⟨v, hv⟩ f = v f := (rfl)

/-- Underlying function of `(OrderValuation.domainOrderValuationEquivAddValuation R).symm w`. -/
@[simp, grind =]
lemma domainOrderValuationEquivAddValuation_symm_coe (w : AddValuation R ℕ∞) :
    ((domainOrderValuationEquivAddValuation R).symm w : R → ℕ∞) = w := (rfl)

end AddValuationEquiv

section TrailingDegreePullback

open Polynomial

/-- Additive valuation on `A` obtained by pulling back `Polynomial.trailingDegree` along any ring
homomorphism `φ : A → S[X]` into a polynomial ring over an integral domain `S`. -/
noncomputable def trailingDegreeAddValuation {A S F : Type*} [CommRing A] [CommRing S] [IsDomain S]
    [FunLike F A S[X]] [RingHomClass F A S[X]] (φ : F) : AddValuation A ℕ∞ :=
  AddValuation.of (fun f ↦ (φ f).trailingDegree) (by simp) (by simp)
    (fun f g ↦ by
      rw [map_add]
      by_cases hpq : φ f + φ g = 0
      · simp [hpq]
      rw [Polynomial.trailingDegree_eq_natTrailingDegree hpq]
      by_contra! hlt
      have hm := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hpq
      rw [Polynomial.coeff_add,
        Polynomial.coeff_eq_zero_of_lt_trailingDegree (hlt.trans_le (min_le_left _ _)),
        Polynomial.coeff_eq_zero_of_lt_trailingDegree (hlt.trans_le (min_le_right _ _))] at hm
      exact hm (add_zero 0))
    (fun f g ↦ by simp [Polynomial.trailingDegree_mul])

/-- Pointwise evaluation of `OrderValuation.trailingDegreeAddValuation`. -/
@[simp, grind =]
lemma trailingDegreeAddValuation_apply {A S F : Type*} [CommRing A] [CommRing S] [IsDomain S]
    [FunLike F A S[X]] [RingHomClass F A S[X]] (φ : F) (f : A) :
    trailingDegreeAddValuation φ f = (φ f).trailingDegree := (rfl)

end TrailingDegreePullback

/-! ### Polynomial, product-ring, and bivariate Rees generation separation witnesses -/

section PolynomialAndBivariateWitnesses

open MvPolynomial
open scoped Polynomial

/-- On `ℚ[X]`, `X ^ 2` lies in `valuationExactStratum Polynomial.natTrailingDegree 2`. -/
theorem X_sq_mem_valuationExactStratum_two :
    (Polynomial.X ^ 2 : ℚ[X]) ∈ valuationExactStratum Polynomial.natTrailingDegree 2 := by
  simp [Polynomial.natTrailingDegree_X_pow]

/-- On `ℚ[X]`, `X + X ^ 2` does not belong to
`valuationFiltrationSet Polynomial.natTrailingDegree 2`. -/
theorem X_add_X_sq_notMem_valuationFiltrationSet :
    (Polynomial.X + Polynomial.X ^ 2 : ℚ[X]) ∉
      valuationFiltrationSet Polynomial.natTrailingDegree 2 := fun h ↦ by
  have hle : (Polynomial.X + Polynomial.X ^ 2 : ℚ[X]).natTrailingDegree ≤ 1 :=
    Polynomial.natTrailingDegree_le_of_ne_zero (by simp)
  have h21 : 2 ≤ 1 := le_trans h hle; omega

/-- On `ℚ[X]`, `X ^ 2` belongs to `bhjDegreeFiltration` at `(2, 1)` for
`(Polynomial.natDegree, Polynomial.natTrailingDegree)`. -/
theorem X_sq_mem_bhjDegreeFiltration :
    (Polynomial.X ^ 2 : ℚ[X]) ∈
      bhjDegreeFiltration Polynomial.natDegree Polynomial.natTrailingDegree 2 1 := by
  simp [Polynomial.natTrailingDegree_X_pow]

/-- On `ℚ[X]`, `X ^ 2 + X ^ 3` does not belong to `bhjDegreeFiltration` at `(3, 3)`. -/
theorem X_sq_add_X_cube_notMem_bhjDegreeFiltration :
    (Polynomial.X ^ 2 + Polynomial.X ^ 3 : ℚ[X]) ∉
      bhjDegreeFiltration Polynomial.natDegree Polynomial.natTrailingDegree 3 3 := fun ⟨_, h⟩ ↦ by
  have hle : (Polynomial.X ^ 2 + Polynomial.X ^ 3 : ℚ[X]).natTrailingDegree ≤ 2 :=
    Polynomial.natTrailingDegree_le_of_ne_zero (by simp)
  have h32 : 3 ≤ 2 := le_trans h hle; omega

/-- On `ℚ[X]`, the quadratic-exponent family `k ↦ (X ^ (k ^ 2))` fails `Ideal.IsMulFiltration`. -/
theorem not_isMulFiltration_span_X_pow_sq :
    ¬ Ideal.IsMulFiltration (fun k : ℕ ↦ Ideal.span ({Polynomial.X ^ (k ^ 2)} : Set ℚ[X])) :=
  fun h ↦ by
    have hx : (Polynomial.X : ℚ[X]) ∈ Ideal.span ({Polynomial.X ^ (1 ^ 2)} : Set ℚ[X]) :=
      Ideal.subset_span (by simp)
    have hmul := Ideal.mem_span_singleton.mp (h.mul_le 1 1 (Submodule.mul_mem_mul hx hx))
    have hdeg := Polynomial.natDegree_le_of_dvd hmul
      (mul_ne_zero Polynomial.X_ne_zero Polynomial.X_ne_zero)
    simp [Polynomial.natDegree_mul Polynomial.X_ne_zero Polynomial.X_ne_zero] at hdeg

/-- Truncated `X`-divisibility indicator on `ℚ[X]` sending `0 ↦ ⊤`, nonzero multiples of `X` to `1`,
and other polynomials to `0`. -/
noncomputable def radicalOrderX (f : ℚ[X]) : ℕ∞ := by
  classical exact if f = 0 then ⊤ else if Polynomial.X ∣ f then 1 else 0

/-- Value of `OrderValuation.radicalOrderX` at `0`. -/
@[simp, grind =]
lemma radicalOrderX_zero : radicalOrderX 0 = ⊤ := by classical simp [radicalOrderX]

/-- On a nonzero multiple of `X`, `OrderValuation.radicalOrderX` evaluates to `1`. -/
lemma radicalOrderX_eq_one_of_dvd {f : ℚ[X]} (hf0 : f ≠ 0) (hdvd : Polynomial.X ∣ f) :
    radicalOrderX f = 1 := by classical simp [radicalOrderX, hf0, hdvd]

/-- On a polynomial not divisible by `X`, `OrderValuation.radicalOrderX` evaluates to `0`. -/
lemma radicalOrderX_eq_zero_of_not_dvd {f : ℚ[X]} (hdvd : ¬ Polynomial.X ∣ f) :
    radicalOrderX f = 0 := by
  have hf0 : f ≠ 0 := fun h ↦ hdvd (h ▸ dvd_zero _)
  classical simp [radicalOrderX, hf0, hdvd]

/-- The truncated `X`-divisibility indicator `radicalOrderX` on `ℚ[X]` fails `IsOrderValuation`. -/
theorem not_isOrderValuation_radicalOrderX : ¬ IsOrderValuation radicalOrderX := fun hv ↦ by
  have h := hv.add_le_mul Polynomial.X Polynomial.X
  have hx1 : radicalOrderX Polynomial.X = 1 :=
    radicalOrderX_eq_one_of_dvd Polynomial.X_ne_zero dvd_rfl
  have hx2 : radicalOrderX (Polynomial.X * Polynomial.X) = 1 :=
    radicalOrderX_eq_one_of_dvd (mul_ne_zero Polynomial.X_ne_zero Polynomial.X_ne_zero)
      (dvd_mul_right _ _)
  rw [hx1, hx2] at h; norm_cast at h

/-- Indicator `ℚ × ℚ → ℕ∞` sending `(0, 0) ↦ ⊤` and nonzero pairs to `0`. -/
def prodZeroIndicator (x : ℚ × ℚ) : ℕ∞ := if x = 0 then ⊤ else 0

/-- Definitional unfolding of `OrderValuation.prodZeroIndicator`. -/
lemma prodZeroIndicator_def (x : ℚ × ℚ) : prodZeroIndicator x = if x = 0 then ⊤ else 0 := (rfl)

/-- Value of `OrderValuation.prodZeroIndicator` at `(0, 0)`. -/
@[simp, grind =]
lemma prodZeroIndicator_zero : prodZeroIndicator 0 = ⊤ := (rfl)

/-- Value of `OrderValuation.prodZeroIndicator` on any nonzero pair `x : ℚ × ℚ`. -/
lemma prodZeroIndicator_of_ne_zero {x : ℚ × ℚ} (hx : x ≠ 0) : prodZeroIndicator x = 0 :=
  ite_eq_right hx

/-- `prodZeroIndicator` is an order valuation on the product ring `ℚ × ℚ`. -/
instance instIsOrderValuationProdZeroIndicator : IsOrderValuation prodZeroIndicator where
  map_zero := rfl
  map_one := ite_eq_right one_ne_zero
  min_le_add x y := by by_cases hx : x = 0 <;> simp [prodZeroIndicator_def, hx]
  add_le_mul x y := by
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [prodZeroIndicator_def, hx, hy]

/-- `prodZeroIndicator` on `ℚ × ℚ` is not a domain order valuation. -/
theorem not_isDomainOrderValuation_prodZeroIndicator :
    ¬ IsDomainOrderValuation prodZeroIndicator := fun h ↦ by
  have hm := h.map_mul (1, 0) (0, 1)
  have h10 : prodZeroIndicator (1, 0) = 0 := prodZeroIndicator_of_ne_zero (by simp)
  have h01 : prodZeroIndicator (0, 1) = 0 := prodZeroIndicator_of_ne_zero (by simp)
  have hprod : ((1, 0) * (0, 1) : ℚ × ℚ) = 0 := by ext <;> simp
  rw [hprod, prodZeroIndicator_zero, h10, h01] at hm; simp at hm

/-- On `ℚ × ℚ`, there exists an order valuation that is not a domain order valuation. -/
theorem exists_isOrderValuation_not_domain :
    ∃ v : ℚ × ℚ → ℕ∞, IsOrderValuation v ∧ ¬ IsDomainOrderValuation v :=
  ⟨prodZeroIndicator, inferInstance, not_isDomainOrderValuation_prodZeroIndicator⟩

/-- On `ℚ[X_0, X_1]`, the adic filtration of `(X_0 * X_1)` fails
`Ideal.IsIntegralAssociatedGraded`. -/
theorem not_isIntegralAssociatedGraded_crossIdeal :
    ¬ Ideal.IsIntegralAssociatedGraded
      (fun k : ℕ ↦ (Ideal.span ({X (0 : Fin 2) * X 1} : Set (MvPolynomial (Fin 2) ℚ))) ^ k) :=
  fun h ↦ by
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 * X 1}
    have hx0 : X 0 ∉ I ^ 1 := fun h0 ↦ by
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp ((pow_one I) ▸ h0)
      simpa using congrArg (aeval (![1, 0] : Fin 2 → ℚ)) hq
    have hx1 : X 1 ∉ I ^ 1 := fun h1 ↦ by
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp ((pow_one I) ▸ h1)
      simpa using congrArg (aeval (![0, 1] : Fin 2 → ℚ)) hq
    exact h.mul_notMem_add_one (k := 0) (l := 0)
      (by simp [Ideal.one_eq_top]) hx0 (by simp [Ideal.one_eq_top]) hx1
      (by rw [Nat.zero_add, pow_one]; exact Ideal.subset_span (Set.mem_singleton _))

/-- Coordinate hyperplane divisorial valuation `ord_{X_0}` on `ℚ[X_0, X_1]`. -/
noncomputable def ordX0Valuation : AddValuation (MvPolynomial (Fin 2) ℚ) ℕ∞ :=
  trailingDegreeAddValuation (finSuccEquiv ℚ 1)

/-- Definitional unfolding of `OrderValuation.ordX0Valuation`. -/
lemma ordX0Valuation_def :
    ordX0Valuation = trailingDegreeAddValuation (finSuccEquiv ℚ 1) := (rfl)

/-- Pointwise evaluation of `OrderValuation.ordX0Valuation`. -/
@[simp, grind =]
lemma ordX0Valuation_apply (f : MvPolynomial (Fin 2) ℚ) :
    ordX0Valuation f = (finSuccEquiv ℚ 1 f).trailingDegree := (rfl)

/-- On `ℚ[X_0, X_1]`, `OrderValuation.ordX0Valuation` is a domain order valuation. -/
theorem isDomainOrderValuation_ordX0Valuation : IsDomainOrderValuation ordX0Valuation :=
  inferInstance

/-- On `ℚ[X_0, X_1]`, the valuation filtration of `OrderValuation.ordX0Valuation` has integral
associated graded multiplication. -/
theorem isIntegralAssociatedGraded_ordX0Valuation :
    Ideal.IsIntegralAssociatedGraded (valuationIdeal ordX0Valuation) :=
  inferInstance

/-- `(k : ℕ∞) ≤ ordX0Valuation f` holds on `ℚ[X_0, X_1]` if and only if `X 0 ^ k ∣ f`. -/
theorem natCast_le_ordX0Valuation_iff (f : MvPolynomial (Fin 2) ℚ) (k : ℕ) :
    (k : ℕ∞) ≤ ordX0Valuation f ↔ X 0 ^ k ∣ f := by
  have htd : (k : ℕ∞) ≤ (finSuccEquiv ℚ 1 f).trailingDegree ↔
      ∀ d < k, (finSuccEquiv ℚ 1 f).coeff d = 0 :=
    ⟨fun h _ hd ↦ Polynomial.coeff_eq_zero_of_lt_trailingDegree ((Nat.cast_lt.mpr hd).trans_le h),
      fun h ↦ by
        by_cases hp : finSuccEquiv ℚ 1 f = 0
        · simp [hp]
        · exact (Polynomial.trailingDegree_eq_natTrailingDegree hp).symm ▸
            Nat.cast_le.mpr (Polynomial.le_natTrailingDegree hp h)⟩
  rw [ordX0Valuation_apply, htd, ← Polynomial.X_pow_dvd_iff]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨(finSuccEquiv ℚ 1).symm q,
    (finSuccEquiv ℚ 1).injective (by simp [hq, finSuccEquiv_X_zero])⟩,
    fun ⟨q, hq⟩ ↦ ⟨finSuccEquiv ℚ 1 q, by simp [hq, finSuccEquiv_X_zero]⟩⟩

/-- The valuation ideals of `ordX0Valuation` coincide with the adic powers of `(X_0)`. -/
theorem valuationIdeal_ordX0Valuation_eq :
    valuationIdeal ordX0Valuation = fun k : ℕ ↦ (Ideal.span {X (0 : Fin 2)}) ^ k := by
  ext k f; rw [mem_valuationIdeal_iff, natCast_le_ordX0Valuation_iff]
  simp [Ideal.span_singleton_pow, Ideal.mem_span_singleton]

/-- The valuation filtration of `ordX0Valuation` on `ℚ[X_0, X_1]` satisfies
`Ideal.IsFinitelyGeneratedRees`. -/
theorem isFinitelyGeneratedRees_ordX0Valuation :
    Ideal.IsFinitelyGeneratedRees (valuationIdeal ordX0Valuation) :=
  valuationIdeal_ordX0Valuation_eq ▸
    Ideal.isFinitelyGeneratedRees_pow_of_fg (Submodule.fg_span_singleton _)

/-- Affine coordinate shift `X_0 ↦ X_0 + 1`, `X_1 ↦ X_1` as a `ℚ`-algebra automorphism. -/
noncomputable def shiftX0AlgEquiv : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  AlgEquiv.ofAlgHom (aeval ![X 0 + 1, X 1]) (aeval ![X 0 - 1, X 1])
    (by ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp)
    (by ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp)

/-- Forward evaluation of `OrderValuation.shiftX0AlgEquiv`. -/
@[simp, grind =]
lemma shiftX0AlgEquiv_apply (f : MvPolynomial (Fin 2) ℚ) :
    shiftX0AlgEquiv f = aeval ![X 0 + 1, X 1] f := (rfl)

/-- Inverse evaluation of `OrderValuation.shiftX0AlgEquiv`. -/
@[simp, grind =]
lemma shiftX0AlgEquiv_symm_apply (f : MvPolynomial (Fin 2) ℚ) :
    shiftX0AlgEquiv.symm f = aeval ![X 0 - 1, X 1] f := (rfl)

/-- Shifted hyperplane divisorial valuation `ord_{X_0 - 1}` on `ℚ[X_0, X_1]`. -/
noncomputable def ordShiftedX0Valuation : AddValuation (MvPolynomial (Fin 2) ℚ) ℕ∞ :=
  ordX0Valuation.comap shiftX0AlgEquiv.toRingHom

/-- Definitional unfolding of `OrderValuation.ordShiftedX0Valuation`. -/
lemma ordShiftedX0Valuation_def :
    ordShiftedX0Valuation = ordX0Valuation.comap shiftX0AlgEquiv.toRingHom := (rfl)

/-- Pointwise evaluation of `OrderValuation.ordShiftedX0Valuation`. -/
@[simp, grind =]
lemma ordShiftedX0Valuation_apply (f : MvPolynomial (Fin 2) ℚ) :
    ordShiftedX0Valuation f = ordX0Valuation (shiftX0AlgEquiv f) := (rfl)

/-- The valuation ideals of `ordShiftedX0Valuation` coincide with the adic powers of `(X_0 - 1)`. -/
theorem valuationIdeal_ordShiftedX0Valuation_eq :
    valuationIdeal ordShiftedX0Valuation = fun k : ℕ ↦ (Ideal.span {X (0 : Fin 2) - 1}) ^ k := by
  have hx : shiftX0AlgEquiv (X 0 - 1) = X 0 := by simp
  ext k f; rw [mem_valuationIdeal_iff, ordShiftedX0Valuation_apply, natCast_le_ordX0Valuation_iff]
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨shiftX0AlgEquiv.symm q,
    shiftX0AlgEquiv.injective (by rw [map_mul, map_pow, hx, shiftX0AlgEquiv.apply_symm_apply, hq])⟩,
    fun ⟨q, hq⟩ ↦ ⟨shiftX0AlgEquiv q, by rw [hq, map_mul, map_pow, hx]⟩⟩

/-- The valuation filtration of `ordShiftedX0Valuation` on `ℚ[X_0, X_1]` satisfies
`Ideal.IsFinitelyGeneratedRees`. -/
theorem isFinitelyGeneratedRees_ordShiftedX0Valuation :
    Ideal.IsFinitelyGeneratedRees (valuationIdeal ordShiftedX0Valuation) :=
  valuationIdeal_ordShiftedX0Valuation_eq ▸
    Ideal.isFinitelyGeneratedRees_pow_of_fg (Submodule.fg_span_singleton _)

/-- Composite additive valuation `f(X_0, X_1) ↦ ord_X(f(0, X))` on `ℚ[X_0, X_1]`. -/
noncomputable def centerX0Valuation : AddValuation (MvPolynomial (Fin 2) ℚ) ℕ∞ :=
  trailingDegreeAddValuation (aeval (![0, Polynomial.X] : Fin 2 → ℚ[X]))

/-- Definitional unfolding of `OrderValuation.centerX0Valuation`. -/
lemma centerX0Valuation_def :
    centerX0Valuation =
      trailingDegreeAddValuation
        (MvPolynomial.aeval (R := ℚ) (![0, Polynomial.X] : Fin 2 → ℚ[X])) := (rfl)

/-- Pointwise evaluation of `OrderValuation.centerX0Valuation`. -/
@[simp, grind =]
lemma centerX0Valuation_apply (f : MvPolynomial (Fin 2) ℚ) :
    centerX0Valuation f = (aeval (![0, Polynomial.X] : Fin 2 → ℚ[X]) f).trailingDegree := (rfl)

private lemma X_dvd_aeval_X_zero_of_mem_valuationIdeal_centerX0 {f : MvPolynomial (Fin 2) ℚ}
    (hf : f ∈ valuationIdeal centerX0Valuation 1) :
    Polynomial.X ∣ aeval (![Polynomial.X, 0] : Fin 2 → ℚ[X]) f := by
  have hc (p : ℚ[X]) : p.coeff 0 = Polynomial.aeval (0 : ℚ) p := by
    simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
  have hev : (aeval (![Polynomial.X, 0] : Fin 2 → ℚ[X]) f).coeff 0 =
      (aeval (![0, Polynomial.X] : Fin 2 → ℚ[X]) f).coeff 0 := by
    rw [hc, hc, ← AlgHom.comp_apply, ← AlgHom.comp_apply]
    refine DFunLike.congr_fun ?_ f
    ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp
  have hle : (1 : ℕ∞) ≤ centerX0Valuation f := mem_valuationIdeal_iff.mp hf
  rw [centerX0Valuation_apply] at hle
  exact Polynomial.X_dvd_iff.mpr (hev.trans (Polynomial.coeff_eq_zero_of_lt_trailingDegree
    (lt_of_lt_of_le (by simp) hle)))

/-- The valuation filtration of `centerX0Valuation` on `ℚ[X_0, X_1]` does not have a finitely
generated Rees algebra (`¬ Ideal.IsFinitelyGeneratedRees`). -/
theorem not_isFinitelyGeneratedRees_centerX0Valuation :
    ¬ Ideal.IsFinitelyGeneratedRees (valuationIdeal centerX0Valuation) := fun hfg ↦ by
  obtain ⟨t, ht, ha⟩ := hfg.exists_finite_adjoin_eq
  let ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ[X] := aeval ![Polynomial.X, 0]
  let N : ℕ := (∑ P ∈ ht.toFinset, P.natDegree) + 2
  have hmon : Polynomial.monomial N (X 0) ∈ Algebra.adjoin (MvPolynomial (Fin 2) ℚ) t := by
    rw [ha, TauCeti.monomial_mem_coeffSubalgebra_iff, mem_valuationIdeal_iff]; simp
  have hprop : (∀ k ≥ 1, Polynomial.X ∣ ψ ((Polynomial.monomial N (X 0)).coeff k)) ∧
      ∀ k ≥ N, Polynomial.X ^ 2 ∣ ψ ((Polynomial.monomial N (X 0)).coeff k) := by
    refine Algebra.adjoin_induction (fun P hP ↦ ?_) (fun r ↦ ?_) (fun _ _ _ _ hP hQ ↦ ?_)
      (fun _ _ _ _ hP hQ ↦ ?_) hmon
    · have hPt : P ∈ TauCeti.coeffSubalgebra (valuationIdeal centerX0Valuation) :=
        ha ▸ Algebra.subset_adjoin hP
      refine ⟨fun k hk ↦ X_dvd_aeval_X_zero_of_mem_valuationIdeal_centerX0
        ((Ideal.IsMulFiltration.antitone (F := valuationIdeal centerX0Valuation)) hk
          (TauCeti.mem_coeffSubalgebra_iff.mp hPt k)), fun k hk ↦ ?_⟩
      have hdeg : P.natDegree < k :=
        (Nat.lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (ht.mem_toFinset.mpr hP)) (by omega)).trans_le hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, map_zero]; exact dvd_zero _
    · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩ <;>
        simp [Polynomial.algebraMap_eq, Polynomial.coeff_C_of_ne_zero (by omega : k ≠ 0)]
    · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩ <;> rw [Polynomial.coeff_add, map_add]
      exacts [dvd_add (hP.1 k hk) (hQ.1 k hk), dvd_add (hP.2 k hk) (hQ.2 k hk)]
    · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩ <;> rw [Polynomial.coeff_mul, map_sum] <;>
        refine Finset.dvd_sum fun ij hij ↦ ?_ <;> rcases ij with ⟨i, j⟩ <;>
        have hij' := Finset.mem_antidiagonal.mp hij <;> rw [map_mul]
      · rcases eq_or_ne i 0 with rfl | hi
        exacts [dvd_mul_of_dvd_right (hQ.1 j (by omega)) _,
          dvd_mul_of_dvd_left (hP.1 i (by omega)) _]
      · rcases eq_or_ne i 0 with rfl | hi
        · exact dvd_mul_of_dvd_right (hQ.2 j (by omega)) _
        rcases eq_or_ne j 0 with rfl | hj
        exacts [dvd_mul_of_dvd_left (hP.2 i (by omega)) _,
          sq (Polynomial.X : ℚ[X]) ▸ mul_dvd_mul (hP.1 i (by omega)) (hQ.1 j (by omega))]
  have hdvd := hprop.2 N le_rfl
  rw [Polynomial.coeff_monomial_same, (by simp [ψ] : ψ (X 0) = Polynomial.X)] at hdvd
  simpa using Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero

end PolynomialAndBivariateWitnesses

end OrderValuation
