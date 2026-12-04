module

public import PaperLib.RingTheory.OreLocalization.LeftOreDomain
public import PaperLib.RingTheory.WeylAlgebra.CharP
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Left Ore Domain Property of the First Weyl Algebra and Finite Left-Ideal Intersections

This module establishes that the first Weyl algebra `WeylAlgebra R Unit` over any field or integral
domain `R` (of arbitrary characteristic) is a noncommutative left Ore domain (`IsLeftOreDomain`),
and proves the finite intersection theorem for nonzero left ideals in an arbitrary left Ore domain:

- **PBW total-degree filtration (`WeylAlgebra.pbwTotalDegreeLE`)**: over any commutative ring `R`,
  `WeylAlgebra.pbwTotalDegreeLE R N` is defined as the `R`-span of the PBW monomials
  `X R () ^ i * D R () ^ j` with `i + j ≤ N`, characterized exactly by vanishing of `pbwCoeff w i j`
  for `N < i + j` (`WeylAlgebra.mem_pbwTotalDegreeLE_iff`), shown to be monotone, exhaustive,
  shifted by `+ 1` under left multiplication by `X R ()` or `D R ()`, and multiplicative
  (`WeylAlgebra.mul_mem_pbwTotalDegreeLE`).
- **Dimension counting (`WeylAlgebra.finrank_pbwTotalDegreeLE`)**: restricting `pbwBasisUnit`
  yields a finite `R`-basis `WeylAlgebra.pbwTotalDegreeLEBasis` indexed by
  `{p : ℕ × ℕ // p.1 + p.2 ≤ N}` of cardinality `(N + 1) * (N + 2) / 2`, giving
  `Module.finrank K (pbwTotalDegreeLE K N) = (N + 1) * (N + 2) / 2` over any field `K`.
- **Left Ore domain property (`WeylAlgebra.instIsLeftOreDomainUnit`,
  `WeylAlgebra.isLeftOreDomain_unit_of_isDomain`)**: for nonzero `a, b ∈ pbwTotalDegreeLE K d`,
  setting `N = 3 * d` makes the `K`-linear map `(u, v) ↦ u * a - v * b` from
  `pbwTotalDegreeLE K N × pbwTotalDegreeLE K N` to `pbwTotalDegreeLE K (N + d)` strictly
  dimension-decreasing (`2 * ((N + 1) * (N + 2) / 2) > (N + d + 1) * (N + d + 2) / 2`), yielding
  nonzero `u, v` with `u * a = v * b` via `WeylAlgebra.isDomain_unit`. Clearing denominators over
  `FractionRing R` extends `IsLeftOreDomain (WeylAlgebra R Unit)` to every integral domain `R`.
- **Finite left-ideal intersections (`IsLeftOreDomain.exists_ne_zero_mem_iInf_finset`)**: in any
  left Ore domain `R` (`[Semiring R] [IsLeftOreDomain R]`), every finite family of nonzero left
  ideals has nonzero intersection.
- **Concrete witnesses**: noncommutativity `D ℚ () * X ℚ () ≠ X ℚ () * D ℚ ()`, the explicit
  left Ore identity `D ℚ () ^ 2 * X ℚ () = (X ℚ () * D ℚ () + 2) * D ℚ ()`, and instantiations
  for `WeylAlgebra ℤ Unit` and `WeylAlgebra (ZMod 2) Unit`.

## Main declarations

- `WeylAlgebra.pbwTotalDegreeLE`, `WeylAlgebra.pbwTotalDegreeLE_def`,
  `WeylAlgebra.mem_pbwTotalDegreeLE_iff`, `WeylAlgebra.pbwTotalDegreeLE_mono`,
  `WeylAlgebra.exists_mem_pbwTotalDegreeLE`, `WeylAlgebra.X_mul_mem_pbwTotalDegreeLE`,
  `WeylAlgebra.D_mul_mem_pbwTotalDegreeLE`, `WeylAlgebra.mul_mem_pbwTotalDegreeLE`:
  characteristic-free PBW total-degree filtration and multiplicativity over any `[CommRing R]`.
- `WeylAlgebra.pbwTotalDegreeIndexEquiv`, `WeylAlgebra.instFintypePbwTotalDegreeIndex`,
  `WeylAlgebra.card_pbwTotalDegreeIndex`, `WeylAlgebra.pbwTotalDegreeLEBasis`,
  `WeylAlgebra.instModuleFinitePbwTotalDegreeLE`, `WeylAlgebra.finrank_pbwTotalDegreeLE`:
  triangular index cardinality `(N + 1) * (N + 2) / 2`, restricted PBW basis, and vector-space
  dimension formula.
- `WeylAlgebra.exists_mul_eq_unit`, `WeylAlgebra.instIsLeftOreDomainUnit`,
  `WeylAlgebra.isLeftOreDomain_unit_of_isDomain`: left Ore property for `WeylAlgebra K Unit`
  over any field `K` and `WeylAlgebra R Unit` over any integral domain `R`.
- `IsLeftOreDomain.exists_ne_zero_mem_inf`, `IsLeftOreDomain.exists_ne_zero_mem_iInf_finset`,
  `IsLeftOreDomain.exists_ne_zero_mem_iInf`, `IsLeftOreDomain.iInf_finset_ne_bot`,
  `IsLeftOreDomain.iInf_ne_bot`: finite intersection theorems for nonzero left ideals.
- `WeylAlgebra.D_mul_X_ne_X_mul_D_rat`, `WeylAlgebra.left_ore_relation_X_D_rat`,
  `WeylAlgebra.exists_ne_zero_mem_inf_X_D_rat`, `WeylAlgebra.isLeftOreDomain_int_unit`,
  `WeylAlgebra.isLeftOreDomain_zmod_two_unit`, `WeylAlgebra.exists_noncomm_isLeftOreDomain`:
  noncommutativity, explicit left Ore, and finite-intersection witnesses.
-/

@[expose] public section

namespace WeylAlgebra

/-! ### 1. Characteristic-free PBW total-degree filtration on `WeylAlgebra R Unit` -/

section TotalDegreeFiltration

variable (R : Type*) [CommRing R]

/-- The `N`-th PBW total-degree filtration step `pbwTotalDegreeLE R N` of `WeylAlgebra R Unit`
over a commutative ring `R`, defined as the `R`-span of PBW monomials `X^i * D^j` with
`i + j ≤ N`. -/
noncomputable def pbwTotalDegreeLE (N : ℕ) : Submodule R (WeylAlgebra R Unit) :=
  Submodule.span R ((pbwBasisUnit R) '' {p : ℕ × ℕ | p.1 + p.2 ≤ N})

/-- Definitional expansion of `WeylAlgebra.pbwTotalDegreeLE`. -/
theorem pbwTotalDegreeLE_def (N : ℕ) :
    pbwTotalDegreeLE R N = Submodule.span R ((pbwBasisUnit R) '' {p : ℕ × ℕ | p.1 + p.2 ≤ N}) :=
  rfl

variable {R}

/-- Every PBW basis element `pbwBasisUnit R p` with `p.1 + p.2 ≤ N` belongs to
`pbwTotalDegreeLE R N`. -/
theorem pbwBasisUnit_mem_pbwTotalDegreeLE {p : ℕ × ℕ} {N : ℕ} (hp : p.1 + p.2 ≤ N) :
    pbwBasisUnit R p ∈ pbwTotalDegreeLE R N :=
  Submodule.subset_span ⟨p, hp, rfl⟩

/-- Characterization of `WeylAlgebra.pbwTotalDegreeLE`: an element `w : WeylAlgebra R Unit` lies
in `pbwTotalDegreeLE R N` if and only if all PBW coefficients `pbwCoeff w i j` with `N < i + j`
vanish. -/
@[simp, grind =]
theorem mem_pbwTotalDegreeLE_iff {N : ℕ} {w : WeylAlgebra R Unit} :
    w ∈ pbwTotalDegreeLE R N ↔ ∀ i j : ℕ, N < i + j → pbwCoeff w i j = 0 := by
  constructor
  · intro hw
    rw [pbwTotalDegreeLE_def] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨p, hp, rfl⟩
      intro i j hij
      rw [pbwBasisUnit_apply, pbwCoeff_X_pow_mul_D_pow]
      have hne : ¬(i = p.1 ∧ j = p.2) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hp (not_le_of_gt hij)
      simp [hne]
    | zero =>
      intro i j _
      exact pbwCoeff_zero i j
    | add x y _ _ ihx ihy =>
      intro i j hij
      rw [pbwCoeff_add, ihx i j hij, ihy i j hij, add_zero]
    | smul r x _ ih =>
      intro i j hij
      rw [pbwCoeff_smul, ih i j hij, mul_zero]
  · intro hw
    rw [← sum_pbwCoeff_eq w, pbwTotalDegreeLE_def]
    refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ _ ?_
    have hne : pbwCoeff w p.1 p.2 ≠ 0 := by
      simpa [pbwCoeffFinsupp_apply] using Finsupp.mem_support_iff.mp hp
    have hdeg : p.1 + p.2 ≤ N := by
      by_contra hgt
      exact hne (hw p.1 p.2 (lt_of_not_ge hgt))
    rw [← pbwBasisUnit_apply R p]
    exact Submodule.subset_span ⟨p, hdeg, rfl⟩

/-- Monotonicity of `pbwTotalDegreeLE R` in the degree bound `N`. -/
@[gcongr, mono]
theorem pbwTotalDegreeLE_mono {M N : ℕ} (h : M ≤ N) :
    pbwTotalDegreeLE R M ≤ pbwTotalDegreeLE R N := by
  intro w hw
  rw [mem_pbwTotalDegreeLE_iff] at hw ⊢
  intro i j hij
  exact hw i j (lt_of_le_of_lt h hij)

/-- Every element of `WeylAlgebra R Unit` belongs to `pbwTotalDegreeLE R N` for some `N : ℕ`. -/
theorem exists_mem_pbwTotalDegreeLE (w : WeylAlgebra R Unit) :
    ∃ N : ℕ, w ∈ pbwTotalDegreeLE R N := by
  classical
  refine ⟨(pbwCoeffFinsupp w).support.sup fun p ↦ p.1 + p.2, ?_⟩
  rw [mem_pbwTotalDegreeLE_iff]
  intro i j hij
  by_contra hne
  have hmem : (i, j) ∈ (pbwCoeffFinsupp w).support := by
    simpa [pbwCoeffFinsupp_apply] using hne
  have hle : i + j ≤ (pbwCoeffFinsupp w).support.sup fun p ↦ p.1 + p.2 :=
    Finset.le_sup (f := fun p : ℕ × ℕ ↦ p.1 + p.2) hmem
  exact absurd hle (not_le_of_gt hij)

/-- Left multiplication by `X R ()` raises the PBW total-degree bound by at most `1`. -/
theorem X_mul_mem_pbwTotalDegreeLE {N : ℕ} {w : WeylAlgebra R Unit}
    (hw : w ∈ pbwTotalDegreeLE R N) :
    X R () * w ∈ pbwTotalDegreeLE R (N + 1) := by
  rw [mem_pbwTotalDegreeLE_iff] at hw ⊢
  intro i j hij
  rw [pbwCoeff_X_mul]
  split_ifs with hi0
  · rfl
  · exact hw (i - 1) j (by omega)

/-- Left multiplication by `D R ()` raises the PBW total-degree bound by at most `1`. -/
theorem D_mul_mem_pbwTotalDegreeLE {N : ℕ} {w : WeylAlgebra R Unit}
    (hw : w ∈ pbwTotalDegreeLE R N) :
    D R () * w ∈ pbwTotalDegreeLE R (N + 1) := by
  rw [mem_pbwTotalDegreeLE_iff] at hw ⊢
  intro i j hij
  rw [pbwCoeff_D_mul, pbwCoeff_mul_D]
  have h1 : (if j = 0 then (0 : R) else pbwCoeff w i (j - 1)) = 0 := by
    split_ifs with hj0
    · rfl
    · exact hw i (j - 1) (by omega)
  have h2 : pbwCoeff w (i + 1) j = 0 := hw (i + 1) j (by omega)
  rw [h1, h2, mul_zero, add_zero]

private lemma X_pow_mul_mem_pbwTotalDegreeLE (m : ℕ) {d : ℕ} {w : WeylAlgebra R Unit}
    (hw : w ∈ pbwTotalDegreeLE R d) :
    X R () ^ m * w ∈ pbwTotalDegreeLE R (m + d) := by
  induction m with
  | zero => simpa using hw
  | succ m ih =>
    rw [pow_succ', mul_assoc, add_assoc, add_comm 1 d, ← add_assoc]
    exact X_mul_mem_pbwTotalDegreeLE ih

private lemma D_pow_mul_mem_pbwTotalDegreeLE (m : ℕ) {d : ℕ} {w : WeylAlgebra R Unit}
    (hw : w ∈ pbwTotalDegreeLE R d) :
    D R () ^ m * w ∈ pbwTotalDegreeLE R (m + d) := by
  induction m with
  | zero => simpa using hw
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    exact pbwTotalDegreeLE_mono (by omega) (D_mul_mem_pbwTotalDegreeLE ih)

/-- Over any commutative ring `R`, `pbwTotalDegreeLE R` is a multiplicative filtration:
`u ∈ pbwTotalDegreeLE R N` and `v ∈ pbwTotalDegreeLE R d` imply
`u * v ∈ pbwTotalDegreeLE R (N + d)`. -/
theorem mul_mem_pbwTotalDegreeLE {N d : ℕ} {u v : WeylAlgebra R Unit}
    (hu : u ∈ pbwTotalDegreeLE R N) (hv : v ∈ pbwTotalDegreeLE R d) :
    u * v ∈ pbwTotalDegreeLE R (N + d) := by
  rw [pbwTotalDegreeLE_def] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨p, hp, rfl⟩
    have hdeg : p.1 + p.2 ≤ N := hp
    rw [pbwBasisUnit_apply, mul_assoc]
    have hD : D R () ^ p.2 * v ∈ pbwTotalDegreeLE R (p.2 + d) :=
      D_pow_mul_mem_pbwTotalDegreeLE p.2 hv
    have hXD : X R () ^ p.1 * (D R () ^ p.2 * v) ∈ pbwTotalDegreeLE R (p.1 + (p.2 + d)) :=
      X_pow_mul_mem_pbwTotalDegreeLE p.1 hD
    exact pbwTotalDegreeLE_mono (by omega) hXD
  | zero =>
    rw [zero_mul]
    exact zero_mem _
  | add x y _ _ ihx ihy =>
    rw [add_mul]
    exact add_mem ihx ihy
  | smul r x _ ih =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r ih

end TotalDegreeFiltration

/-! ### 2. Restricted PBW basis and dimension counting -/

section PBWDimension

/-- Explicit equivalence between `{p : ℕ × ℕ // p.1 + p.2 ≤ N}` and the triangular dependent sum
`Σ i : Fin (N + 1), Fin (N + 1 - i.1)`. -/
def pbwTotalDegreeIndexEquiv (N : ℕ) :
    {p : ℕ × ℕ // p.1 + p.2 ≤ N} ≃ Σ i : Fin (N + 1), Fin (N + 1 - i.1) where
  toFun p :=
    ⟨⟨p.1.1, Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ _) p.2)⟩,
      ⟨p.1.2, Nat.lt_sub_of_add_lt (Nat.lt_succ_of_le (add_comm p.1.1 p.1.2 ▸ p.2))⟩⟩
  invFun q := ⟨(q.1.1, q.2.1), by have h1 := q.1.isLt; have h2 := q.2.isLt; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- First coordinate projection of `pbwTotalDegreeIndexEquiv N`. -/
@[simp, grind =]
theorem pbwTotalDegreeIndexEquiv_fst (N : ℕ) (p : {p : ℕ × ℕ // p.1 + p.2 ≤ N}) :
    ((pbwTotalDegreeIndexEquiv N p).1 : ℕ) = p.1.1 :=
  rfl

/-- Second coordinate projection of `pbwTotalDegreeIndexEquiv N`. -/
@[simp, grind =]
theorem pbwTotalDegreeIndexEquiv_snd (N : ℕ) (p : {p : ℕ × ℕ // p.1 + p.2 ≤ N}) :
    ((pbwTotalDegreeIndexEquiv N p).2 : ℕ) = p.1.2 :=
  rfl

/-- Underlying pair of `(pbwTotalDegreeIndexEquiv N).symm q`. -/
@[simp, grind =]
theorem pbwTotalDegreeIndexEquiv_symm_coe (N : ℕ)
    (q : Σ i : Fin (N + 1), Fin (N + 1 - i.1)) :
    ((pbwTotalDegreeIndexEquiv N).symm q : ℕ × ℕ) = (q.1.1, q.2.1) :=
  rfl

/-- Scoped `Fintype` instance on `{p : ℕ × ℕ // p.1 + p.2 ≤ N}`. -/
scoped instance instFintypePbwTotalDegreeIndex (N : ℕ) :
    Fintype {p : ℕ × ℕ // p.1 + p.2 ≤ N} :=
  Fintype.ofEquiv _ (pbwTotalDegreeIndexEquiv N).symm

private lemma sum_range_succ_sub (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (N + 1 - i) = (N + 1) * (N + 2) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero]
    have hshift :
        ∑ i ∈ Finset.range (N + 1), (N + 1 + 1 - (i + 1)) =
          ∑ i ∈ Finset.range (N + 1), (N + 1 - i) :=
      Finset.sum_congr rfl fun i _ ↦ Nat.succ_sub_succ_eq_sub (N + 1) i
    rw [hshift, ih]
    have heven : 2 ∣ (N + 1) * (N + 2) := (Nat.even_mul_succ_self (N + 1)).two_dvd
    have heven' : 2 ∣ (N + 2) * (N + 3) := (Nat.even_mul_succ_self (N + 2)).two_dvd
    have h1 : 2 * ((N + 1) * (N + 2) / 2) = (N + 1) * (N + 2) := Nat.mul_div_cancel' heven
    have h2 : 2 * ((N + 2) * (N + 3) / 2) = (N + 2) * (N + 3) := Nat.mul_div_cancel' heven'
    have hmul : 2 * ((N + 1) * (N + 2) / 2 + (N + 2)) = 2 * ((N + 2) * (N + 3) / 2) := by
      rw [mul_add, h1, h2]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) hmul

/-- The number of PBW index pairs `(i, j) : ℕ × ℕ` with `i + j ≤ N` equals
`(N + 1) * (N + 2) / 2`. -/
theorem card_pbwTotalDegreeIndex (N : ℕ) :
    Fintype.card {p : ℕ × ℕ // p.1 + p.2 ≤ N} = (N + 1) * (N + 2) / 2 := by
  rw [Fintype.card_congr (pbwTotalDegreeIndexEquiv N), Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range]
  exact sum_range_succ_sub N

/-- Free `R`-basis of `pbwTotalDegreeLE R N` consisting of the PBW monomials `X^i * D^j` with
`i + j ≤ N`. -/
noncomputable def pbwTotalDegreeLEBasis (R : Type*) [CommRing R] (N : ℕ) :
    Module.Basis {p : ℕ × ℕ // p.1 + p.2 ≤ N} R (pbwTotalDegreeLE R N) :=
  let v : {p : ℕ × ℕ // p.1 + p.2 ≤ N} → WeylAlgebra R Unit := fun p ↦ pbwBasisUnit R p.1
  have hli : LinearIndependent R v :=
    (pbwBasisUnit R).linearIndependent.comp Subtype.val Subtype.val_injective
  have hrange : Submodule.span R (Set.range v) = pbwTotalDegreeLE R N := by
    rw [pbwTotalDegreeLE_def]
    congr 1
    ext w
    simp [v]
  (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hrange)

/-- Definitional expansion of `WeylAlgebra.pbwTotalDegreeLEBasis`. -/
theorem pbwTotalDegreeLEBasis_def (R : Type*) [CommRing R] (N : ℕ) :
    pbwTotalDegreeLEBasis R N =
      (Module.Basis.span ((pbwBasisUnit R).linearIndependent.comp Subtype.val
          Subtype.val_injective)).map
        (LinearEquiv.ofEq _ _ (by
          rw [pbwTotalDegreeLE_def]
          congr 1
          ext w
          simp)) :=
  rfl

/-- Evaluating `pbwTotalDegreeLEBasis R N` at `p` coerces in `WeylAlgebra R Unit` to
`X R () ^ p.1.1 * D R () ^ p.1.2`. -/
@[simp, grind =]
theorem coe_pbwTotalDegreeLEBasis_apply (R : Type*) [CommRing R] (N : ℕ)
    (p : {p : ℕ × ℕ // p.1 + p.2 ≤ N}) :
    (pbwTotalDegreeLEBasis R N p : WeylAlgebra R Unit) = X R () ^ p.1.1 * D R () ^ p.1.2 := by
  rw [pbwTotalDegreeLEBasis_def, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply]
  have hval : ((Module.Basis.span ((pbwBasisUnit R).linearIndependent.comp Subtype.val
      Subtype.val_injective) p : Submodule.span R (Set.range fun q : {q : ℕ × ℕ // q.1 + q.2 ≤ N} ↦
      pbwBasisUnit R q.1)) : WeylAlgebra R Unit) = pbwBasisUnit R p.1 :=
    Module.Basis.coe_span_apply _ p
  exact hval.trans (pbwBasisUnit_apply R p.1)

/-- Each total-degree filtration step `pbwTotalDegreeLE R N` is a finitely generated free
`R`-module. -/
instance instModuleFinitePbwTotalDegreeLE (R : Type*) [CommRing R] (N : ℕ) :
    Module.Finite R (pbwTotalDegreeLE R N) :=
  Module.Finite.of_basis (pbwTotalDegreeLEBasis R N)

/-- Over any field `K`, the vector space `pbwTotalDegreeLE K N` has dimension
`(N + 1) * (N + 2) / 2`. -/
theorem finrank_pbwTotalDegreeLE (K : Type*) [Field K] (N : ℕ) :
    Module.finrank K (pbwTotalDegreeLE K N) = (N + 1) * (N + 2) / 2 := by
  rw [Module.finrank_eq_card_basis (pbwTotalDegreeLEBasis K N), card_pbwTotalDegreeIndex]

end PBWDimension

/-! ### 3. Left Ore property of `WeylAlgebra K Unit` and `WeylAlgebra R Unit` -/

section LeftOreWeyl

private lemma two_mul_tri_gt_tri_add (d : ℕ) :
    (3 * d + d + 1) * (3 * d + d + 2) / 2 < 2 * ((3 * d + 1) * (3 * d + 2) / 2) := by
  have heven : 2 ∣ (3 * d + 1) * (3 * d + 2) := (Nat.even_mul_succ_self (3 * d + 1)).two_dvd
  have hL : 2 * ((3 * d + 1) * (3 * d + 2) / 2) = (3 * d + 1) * (3 * d + 2) :=
    Nat.mul_div_cancel' heven
  have hR : 2 * ((3 * d + d + 1) * (3 * d + d + 2) / 2) ≤ (3 * d + d + 1) * (3 * d + d + 2) :=
    Nat.mul_div_le _ 2
  have hstrict : (3 * d + d + 1) * (3 * d + d + 2) < 2 * ((3 * d + 1) * (3 * d + 2)) := by
    nlinarith
  omega

/-- Over any field `K` (of arbitrary characteristic), any two nonzero elements
`a, b : WeylAlgebra K Unit` admit nonzero left multipliers `u, v : WeylAlgebra K Unit` such that
`u * a = v * b`. -/
theorem exists_mul_eq_unit {K : Type*} [Field K] {a b : WeylAlgebra K Unit}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u v : WeylAlgebra K Unit, u ≠ 0 ∧ v ≠ 0 ∧ u * a = v * b := by
  obtain ⟨da, hda⟩ := exists_mem_pbwTotalDegreeLE a
  obtain ⟨db, hdb⟩ := exists_mem_pbwTotalDegreeLE b
  let d : ℕ := max da db
  have ha_mem : a ∈ pbwTotalDegreeLE K d := pbwTotalDegreeLE_mono (le_max_left da db) hda
  have hb_mem : b ∈ pbwTotalDegreeLE K d := pbwTotalDegreeLE_mono (le_max_right da db) hdb
  let N : ℕ := 3 * d
  let Φ : pbwTotalDegreeLE K N × pbwTotalDegreeLE K N →ₗ[K] pbwTotalDegreeLE K (N + d) :=
    { toFun := fun p ↦
        ⟨(p.1 : WeylAlgebra K Unit) * a - (p.2 : WeylAlgebra K Unit) * b,
          sub_mem (mul_mem_pbwTotalDegreeLE p.1.2 ha_mem)
            (mul_mem_pbwTotalDegreeLE p.2.2 hb_mem)⟩
      map_add' := fun p q ↦ by
        ext
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_mul]
        abel
      map_smul' := fun c p ↦ by
        ext
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_mul_assoc, smul_sub,
          RingHom.id_apply] }
  have hfin_lt :
      Module.finrank K (pbwTotalDegreeLE K (N + d)) <
        Module.finrank K (pbwTotalDegreeLE K N × pbwTotalDegreeLE K N) := by
    rw [Module.finrank_prod, finrank_pbwTotalDegreeLE, finrank_pbwTotalDegreeLE, ← two_mul]
    exact two_mul_tri_gt_tri_add d
  have hker : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfin_lt
  obtain ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hmem_ker, huv_ne⟩ := (Submodule.ne_bot_iff _).mp hker
  have hsub : u * a - v * b = 0 := congrArg Subtype.val hmem_ker
  have heq : u * a = v * b := sub_eq_zero.mp hsub
  have hdom : IsDomain (WeylAlgebra K Unit) := isDomain_unit K
  have hu0 : u ≠ 0 := by
    intro hu_eq
    have hv0 : v ≠ 0 := fun hv_eq ↦ huv_ne (Prod.ext (Subtype.ext hu_eq) (Subtype.ext hv_eq))
    rw [hu_eq, zero_mul] at heq
    exact mul_ne_zero hv0 hb heq.symm
  have hv0 : v ≠ 0 := by
    intro hv_eq
    rw [hv_eq, zero_mul] at heq
    exact mul_ne_zero hu0 ha heq
  exact ⟨u, v, hu0, hv0, heq⟩

/-- Over any field `K` (of arbitrary characteristic), the first Weyl algebra `WeylAlgebra K Unit`
is a left Ore domain (`IsLeftOreDomain`). -/
instance instIsLeftOreDomainUnit (K : Type*) [Field K] :
    IsLeftOreDomain (WeylAlgebra K Unit) :=
  { isDomain_unit K with
    exists_mul_eq := fun _ _ ha hb ↦ exists_mul_eq_unit ha hb }

private noncomputable def toFractionWeyl (R : Type*) [CommRing R] :
    WeylAlgebra R Unit →ₐ[R] WeylAlgebra (FractionRing R) Unit :=
  WeylAlgebra.lift R
    ⟨(X (FractionRing R), D (FractionRing R)), isWeylPair_X_D (FractionRing R) Unit⟩

private lemma toFractionWeyl_X (R : Type*) [CommRing R] :
    toFractionWeyl R (X R ()) = X (FractionRing R) () :=
  lift_X _ ()

private lemma toFractionWeyl_D (R : Type*) [CommRing R] :
    toFractionWeyl R (D R ()) = D (FractionRing R) () :=
  lift_D _ ()

private lemma pbwCoeff_toFractionWeyl {R : Type*} [CommRing R]
    (w : WeylAlgebra R Unit) (i j : ℕ) :
    pbwCoeff (toFractionWeyl R w) i j = algebraMap R (FractionRing R) (pbwCoeff w i j) := by
  classical
  let f : WeylAlgebra R Unit →ₐ[R] WeylAlgebra (FractionRing R) Unit := toFractionWeyl R
  have hsum :
      f w = ∑ p ∈ (pbwCoeffFinsupp w).support,
        algebraMap R (FractionRing R) (pbwCoeff w p.1 p.2) •
          (X (FractionRing R) () ^ p.1 * D (FractionRing R) () ^ p.2) := by
    conv_lhs => rw [← sum_pbwCoeff_eq w, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, map_mul, map_pow, map_pow, toFractionWeyl_X, toFractionWeyl_D,
      algebraMap_smul]
  rw [show toFractionWeyl R w = f w from rfl, hsum, pbwCoeff_finset_sum]
  simp only [pbwCoeff_smul, pbwCoeff_X_pow_mul_D_pow]
  by_cases hmem : (i, j) ∈ (pbwCoeffFinsupp w).support
  · rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro b _ hbne
      have hne : ¬(i = b.1 ∧ j = b.2) := fun ⟨h1, h2⟩ ↦ hbne (Prod.ext h1.symm h2.symm)
      simp [hne]
    · intro hnot
      exact (hnot hmem).elim
  · have hzero : pbwCoeff w i j = 0 := by
      simpa [pbwCoeffFinsupp_apply] using Finsupp.notMem_support_iff.mp hmem
    rw [hzero, map_zero, Finset.sum_eq_zero]
    intro b hb
    have hne : ¬(i = b.1 ∧ j = b.2) := fun ⟨h1, h2⟩ ↦ hmem (by rwa [h1, h2])
    simp [hne]

private lemma toFractionWeyl_injective (R : Type*) [CommRing R] :
    Function.Injective (toFractionWeyl R) := by
  intro u v huv
  apply pbwCoeff_ext
  intro i j
  have hcoeff := congrArg (fun w ↦ pbwCoeff w i j) huv
  rw [pbwCoeff_toFractionWeyl, pbwCoeff_toFractionWeyl] at hcoeff
  exact IsFractionRing.injective R (FractionRing R) hcoeff

private lemma exists_preimage_smul_toFractionWeyl {R : Type*} [CommRing R]
    (s : nonZeroDivisors R) (q : WeylAlgebra (FractionRing R) Unit)
    (hq : ∀ p ∈ (pbwCoeffFinsupp q).support,
      IsLocalization.IsInteger R ((s : R) • pbwCoeff q p.1 p.2)) :
    ∃ u : WeylAlgebra R Unit, toFractionWeyl R u = (s : R) • q := by
  classical
  choose c hc using hq
  let supp := (pbwCoeffFinsupp q).support
  let u : WeylAlgebra R Unit :=
    ∑ p ∈ supp.attach, c p.1 p.2 • (X R () ^ p.1.1 * D R () ^ p.1.2)
  refine ⟨u, ?_⟩
  have hfu : toFractionWeyl R u =
      ∑ p ∈ supp.attach, (algebraMap R (FractionRing R) (c p.1 p.2)) •
        (X (FractionRing R) () ^ p.1.1 * D (FractionRing R) () ^ p.1.2) := by
    simp only [u, map_sum, map_smul, map_mul, map_pow, toFractionWeyl_X, toFractionWeyl_D,
      algebraMap_smul]
  rw [hfu]
  conv_rhs =>
    rw [← sum_pbwCoeff_eq q, Finset.smul_sum, ← Finset.sum_attach (s := supp)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  calc
    algebraMap R (FractionRing R) (c p.1 p.2) •
        (X (FractionRing R) () ^ p.1.1 * D (FractionRing R) () ^ p.1.2)
      = ((s : R) • q.pbwCoeff p.1.1 p.1.2) •
          (X (FractionRing R) () ^ p.1.1 * D (FractionRing R) () ^ p.1.2) := by
          rw [hc p.1 p.2]
    _ = (algebraMap R (FractionRing R) (s : R) * q.pbwCoeff p.1.1 p.1.2) •
          (X (FractionRing R) () ^ p.1.1 * D (FractionRing R) () ^ p.1.2) := by
          rw [Algebra.smul_def (s : R) (q.pbwCoeff p.1.1 p.1.2)]
    _ = algebraMap R (FractionRing R) (s : R) • (q.pbwCoeff p.1.1 p.1.2 •
          (X (FractionRing R) () ^ p.1.1 * D (FractionRing R) () ^ p.1.2)) := by
          rw [mul_smul]
    _ = (s : R) • (q.pbwCoeff p.1.1 p.1.2 •
          (X (FractionRing R) () ^ p.1.1 * D (FractionRing R) () ^ p.1.2)) := by
          rw [algebraMap_smul]

/-- Over any integral domain `R` (of arbitrary characteristic), the first Weyl algebra
`WeylAlgebra R Unit` is a left Ore domain (`IsLeftOreDomain`). -/
theorem isLeftOreDomain_unit_of_isDomain {R : Type*} [CommRing R] [IsDomain R] :
    IsLeftOreDomain (WeylAlgebra R Unit) := by
  have hdom : IsDomain (WeylAlgebra R Unit) := isDomain_unit R
  refine isLeftOreDomain_iff_exists_mul_eq.mpr fun a b ha hb ↦ ?_
  let K := FractionRing R
  have hinj := toFractionWeyl_injective R
  have hfa : toFractionWeyl R a ≠ 0 := by
    rwa [ne_eq, ← map_zero (toFractionWeyl R), hinj.eq_iff]
  have hfb : toFractionWeyl R b ≠ 0 := by
    rwa [ne_eq, ← map_zero (toFractionWeyl R), hinj.eq_iff]
  obtain ⟨u', v', hu', hv', huv'⟩ := exists_mul_eq_unit hfa hfb
  classical
  let coeffs : Finset K :=
    ((pbwCoeffFinsupp u').support.image fun p ↦ pbwCoeff u' p.1 p.2) ∪
      ((pbwCoeffFinsupp v').support.image fun p ↦ pbwCoeff v' p.1 p.2)
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) coeffs
  have hsu' : ∀ p ∈ (pbwCoeffFinsupp u').support,
      IsLocalization.IsInteger R ((s : R) • pbwCoeff u' p.1 p.2) :=
    fun p hp ↦ hs _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  have hsv' : ∀ p ∈ (pbwCoeffFinsupp v').support,
      IsLocalization.IsInteger R ((s : R) • pbwCoeff v' p.1 p.2) :=
    fun p hp ↦ hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  obtain ⟨u, hu_eq⟩ := exists_preimage_smul_toFractionWeyl s u' hsu'
  obtain ⟨v, hv_eq⟩ := exists_preimage_smul_toFractionWeyl s v' hsv'
  have hs0 : algebraMap R K (s : R) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
  have hsmul_u' : (s : R) • u' ≠ 0 := by
    rw [← algebraMap_smul K (s : R) u', ne_eq, smul_eq_zero]
    exact not_or.mpr ⟨hs0, hu'⟩
  have hsmul_v' : (s : R) • v' ≠ 0 := by
    rw [← algebraMap_smul K (s : R) v', ne_eq, smul_eq_zero]
    exact not_or.mpr ⟨hs0, hv'⟩
  have hu0 : u ≠ 0 := fun h0 ↦ hsmul_u' (by rw [← hu_eq, h0, map_zero])
  have hv0 : v ≠ 0 := fun h0 ↦ hsmul_v' (by rw [← hv_eq, h0, map_zero])
  refine ⟨u, v, hu0, hv0, hinj ?_⟩
  rw [map_mul, map_mul, hu_eq, hv_eq, smul_mul_assoc, smul_mul_assoc, huv']

end LeftOreWeyl

end WeylAlgebra

/-! ### 4. Finite intersection theorem for nonzero left ideals in a left Ore domain -/

namespace IsLeftOreDomain

section FiniteIntersection

variable {R : Type*} [Semiring R] [IsLeftOreDomain R]

/-- In any left Ore domain `R`, the intersection `I ⊓ J` of two left ideals each containing a
nonzero element also contains a nonzero element. -/
theorem exists_ne_zero_mem_inf {I J : Submodule R R}
    (hI : ∃ x ∈ I, x ≠ 0) (hJ : ∃ y ∈ J, y ≠ 0) :
    ∃ z ∈ I ⊓ J, z ≠ 0 := by
  have hdom : IsDomain R := IsLeftOreDomain.isDomain ‹_›
  rcases hI with ⟨x, hxI, hx0⟩
  rcases hJ with ⟨y, hyJ, hy0⟩
  obtain ⟨u, v, hu0, _, huv⟩ := IsLeftOreDomain.exists_mul_eq hx0 hy0
  refine ⟨u * x, ⟨I.smul_mem u hxI, ?_⟩, mul_ne_zero hu0 hx0⟩
  rw [huv]
  exact J.smul_mem v hyJ

/-- **Finite intersection theorem for nonzero left ideals**: in any left Ore domain `R`, if a
finite family `{I i | i ∈ s}` of left ideals each contains a nonzero element, then their
intersection `⨅ i ∈ s, I i` contains a nonzero element. -/
theorem exists_ne_zero_mem_iInf_finset {ι : Type*} (s : Finset ι) (I : ι → Submodule R R)
    (hI : ∀ i ∈ s, ∃ r ∈ I i, r ≠ 0) :
    ∃ r ∈ ⨅ i ∈ s, I i, r ≠ 0 := by
  classical
  have hdom : IsDomain R := IsLeftOreDomain.isDomain ‹_›
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_, one_ne_zero⟩
    simp
  | insert a s ha ih =>
    have ha_mem : ∃ x ∈ I a, x ≠ 0 := hI a (Finset.mem_insert_self a s)
    have hs_mem : ∃ y ∈ ⨅ i ∈ s, I i, y ≠ 0 :=
      ih fun i hi ↦ hI i (Finset.mem_insert_of_mem hi)
    obtain ⟨r, hr, hr0⟩ := exists_ne_zero_mem_inf ha_mem hs_mem
    refine ⟨r, ?_, hr0⟩
    simpa [Finset.iInf_insert] using hr

/-- Every `[Finite ι]`-indexed family of left ideals with nonzero elements in a left Ore domain `R`
has a nonzero element in its intersection `⨅ i : ι, I i`. -/
theorem exists_ne_zero_mem_iInf {ι : Type*} [Finite ι] (I : ι → Submodule R R)
    (hI : ∀ i : ι, ∃ r ∈ I i, r ≠ 0) :
    ∃ r ∈ ⨅ i : ι, I i, r ≠ 0 := by
  have hft : Fintype ι := Fintype.ofFinite ι
  obtain ⟨r, hr, hr0⟩ :=
    exists_ne_zero_mem_iInf_finset (Finset.univ : Finset ι) I fun i _ ↦ hI i
  refine ⟨r, ?_, hr0⟩
  simpa using hr

/-- Lattice form of the finite intersection theorem: in any left Ore domain `R`, a `Finset`-indexed
infimum of nonzero left ideals is nonzero. -/
theorem iInf_finset_ne_bot {ι : Type*} (s : Finset ι) (I : ι → Submodule R R)
    (hI : ∀ i ∈ s, I i ≠ ⊥) :
    (⨅ i ∈ s, I i) ≠ ⊥ := by
  refine (Submodule.ne_bot_iff _).mpr ?_
  exact exists_ne_zero_mem_iInf_finset s I fun i hi ↦ (Submodule.ne_bot_iff _).mp (hI i hi)

/-- In any left Ore domain `R`, a `[Finite ι]`-indexed infimum of nonzero left ideals is
nonzero. -/
theorem iInf_ne_bot {ι : Type*} [Finite ι] (I : ι → Submodule R R) (hI : ∀ i : ι, I i ≠ ⊥) :
    (⨅ i : ι, I i) ≠ ⊥ := by
  refine (Submodule.ne_bot_iff _).mpr ?_
  exact exists_ne_zero_mem_iInf I fun i ↦ (Submodule.ne_bot_iff _).mp (hI i)

end FiniteIntersection

end IsLeftOreDomain

/-! ### 5. Noncommutativity and explicit left Ore witnesses over `ℚ`, `ℤ`, and `ZMod 2` -/

namespace WeylAlgebra

/-- The first Weyl algebra `WeylAlgebra ℚ Unit` is noncommutative:
`D ℚ () * X ℚ () ≠ X ℚ () * D ℚ ()`. -/
theorem D_mul_X_ne_X_mul_D_rat :
    D ℚ () * X ℚ () ≠ X ℚ () * D ℚ () := by
  intro hcomm
  rw [D_mul_X_self ()] at hcomm
  exact one_ne_zero (add_eq_left.mp hcomm)

/-- Explicit left Ore relation between the noncommuting generators `X ℚ ()` and `D ℚ ()` in
`WeylAlgebra ℚ Unit`: both `D ℚ () ^ 2` and `X ℚ () * D ℚ () + 2` are nonzero and satisfy
`D ℚ () ^ 2 * X ℚ () = (X ℚ () * D ℚ () + 2) * D ℚ ()`. -/
theorem left_ore_relation_X_D_rat :
    D ℚ () ^ 2 ≠ 0 ∧
      X ℚ () * D ℚ () + 2 ≠ 0 ∧
      D ℚ () ^ 2 * X ℚ () = (X ℚ () * D ℚ () + 2) * D ℚ () := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hcoeff := congrArg (fun w ↦ pbwCoeff w 0 2) h0
    have h1 : D ℚ () ^ 2 = X ℚ () ^ 0 * D ℚ () ^ 2 := by simp
    rw [h1, pbwCoeff_X_pow_mul_D_pow, pbwCoeff_zero] at hcoeff
    simp at hcoeff
  · intro h0
    have hcoeff := congrArg (fun w ↦ pbwCoeff w 1 1) h0
    have hxd : X ℚ () * D ℚ () = X ℚ () ^ 1 * D ℚ () ^ 1 := by simp
    have h2 : (2 : WeylAlgebra ℚ Unit) = algebraMap ℚ (WeylAlgebra ℚ Unit) 2 :=
      (map_ofNat (algebraMap ℚ (WeylAlgebra ℚ Unit)) 2).symm
    rw [pbwCoeff_add, hxd, pbwCoeff_X_pow_mul_D_pow, h2, pbwCoeff_algebraMap, pbwCoeff_zero]
      at hcoeff
    simp at hcoeff
  · rw [D_pow_mul_X_self () 2]
    have h2 : (2 : ℕ) • D ℚ () ^ (2 - 1) = 2 * D ℚ () := by
      rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, two_nsmul, two_mul]
    rw [h2, add_mul, sq, mul_assoc]

/-- Explicit nonzero element in the intersection of the principal left ideals generated by
`X ℚ ()` and `D ℚ ()` in `WeylAlgebra ℚ Unit`. -/
theorem exists_ne_zero_mem_inf_X_D_rat :
    ∃ z ∈ Submodule.span (WeylAlgebra ℚ Unit) {X ℚ ()} ⊓
        Submodule.span (WeylAlgebra ℚ Unit) {D ℚ ()}, z ≠ 0 :=
  IsLeftOreDomain.exists_ne_zero_mem_inf
    ⟨X ℚ (), Submodule.mem_span_singleton_self _, fun h0 ↦ by
      have hc := congrArg (fun w ↦ pbwCoeff w 1 0) h0
      have h1 : X ℚ () = X ℚ () ^ 1 * D ℚ () ^ 0 := by simp
      rw [h1, pbwCoeff_X_pow_mul_D_pow, pbwCoeff_zero] at hc
      simp at hc⟩
    ⟨D ℚ (), Submodule.mem_span_singleton_self _, fun h0 ↦ by
      have hc := congrArg (fun w ↦ pbwCoeff w 0 1) h0
      have h1 : D ℚ () = X ℚ () ^ 0 * D ℚ () ^ 1 := by simp
      rw [h1, pbwCoeff_X_pow_mul_D_pow, pbwCoeff_zero] at hc
      simp at hc⟩

/-- The integral first Weyl algebra `WeylAlgebra ℤ Unit` is a left Ore domain. -/
theorem isLeftOreDomain_int_unit : IsLeftOreDomain (WeylAlgebra ℤ Unit) :=
  isLeftOreDomain_unit_of_isDomain

/-- The characteristic-`2` first Weyl algebra `WeylAlgebra (ZMod 2) Unit` is a left Ore domain. -/
theorem isLeftOreDomain_zmod_two_unit : IsLeftOreDomain (WeylAlgebra (ZMod 2) Unit) :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  inferInstance

/-- Non-vacuity witness showing that genuinely noncommutative left Ore domains exist, witnessed
by `WeylAlgebra ℚ Unit`. -/
theorem exists_noncomm_isLeftOreDomain :
    ∃ (R : Type) (_ : Ring R), IsLeftOreDomain R ∧ ∃ x y : R, x * y ≠ y * x :=
  ⟨WeylAlgebra ℚ Unit, inferInstance, inferInstance, D ℚ (), X ℚ (), D_mul_X_ne_X_mul_D_rat⟩

end WeylAlgebra
