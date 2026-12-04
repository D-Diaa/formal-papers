module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ArtinianFlatLift
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffAlgebra
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.AlgebraicGeometry.ModuliCurveK3.BirkhoffPowerLimit.TowerLift

/-!
# Universal Quadric Matrix and Birkhoff Tower Algebra Relations

This module constructs the universal quadric multiplication matrix associated to Birkhoff
structure constants and establishes the localization injectivity, degree-bound / reversal, and
`IsBirkhoffConst` verification lemmas for Artinian Birkhoff deformation towers:

1. **Universal quadric multiplication matrix**: `BirkhoffSec2Idx`, `card_birkhoffSec2Idx`,
   `birkhoffSec1`, `birkhoffQuadMat`, functoriality `birkhoffQuadMat_map`, degree vanishing
   `birkhoffSec1_mul_coeff_eq_zero`, and `exists_submatrix_det_ne_zero_of_le_rank`.
2. **Birkhoff tower algebra relations**: `birkhoffTower_loc1_inj`, `birkhoffTower_deg_rev`,
   and `birkhoffTower_isBirkhoffConst`.

## Main declarations

* `AlgebraicGeometry.BirkhoffSec2Idx`, `AlgebraicGeometry.card_birkhoffSec2Idx`,
  `AlgebraicGeometry.nontrivial_birkhoffSec2Idx`: basis index set for `H⁰(C, 𝒪(2))`, its
  cardinality `2d + 1 - g`, and its nontriviality witness for `2 ≤ r`.
* `AlgebraicGeometry.birkhoffSec1Coord`, `AlgebraicGeometry.birkhoffSec1`: standard `𝒪(1)`
  sections in `BirkhoffAlg hr c hc` and their evaluation/base-change lemmas.
* `AlgebraicGeometry.birkhoffQuadMat`, `AlgebraicGeometry.birkhoffQuadMat_mk`,
  `AlgebraicGeometry.birkhoffQuadMat_map`, `AlgebraicGeometry.birkhoffSec1_mul_coeff_eq_zero`:
  universal quadric multiplication matrix, base-change functoriality, and higher-degree
  coefficient vanishing.
* `AlgebraicGeometry.exists_submatrix_det_ne_zero_of_le_rank`: extraction of a nonsingular
  `m × m` submatrix from any matrix over a field of rank `≥ m`.
* `AlgebraicGeometry.birkhoffTower_loc1_inj`, `AlgebraicGeometry.birkhoffTower_deg_rev`,
  `AlgebraicGeometry.birkhoffTower_isBirkhoffConst`: chart-1 localization injectivity, degree
  bounds with polynomial reversal, and `IsBirkhoffConst` verification from glued free bases.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section UniversalQuadricMatrix

/-- Index set for the Birkhoff--Grothendieck basis `{t ^ m * b_l : w_l + m ≤ 2}` of
`H⁰(C, 𝒪(2))`. -/
abbrev BirkhoffSec2Idx (r s : ℕ) :=
  { p : Fin (khoslaDegree r s) × Fin 3 // birkhoffWeight r s p.1 + p.2.val ≤ 2 }

/-- Cardinality of `BirkhoffSec2Idx r s`, matching `h⁰(C, 𝒪(2)) = 2d + 1 - g`. -/
theorem card_birkhoffSec2Idx {r s : ℕ} (hr : 2 ≤ r) :
    Fintype.card (BirkhoffSec2Idx r s) = 2 * khoslaDegree r s + 1 - khoslaGenus r s := by
  classical
  have hcard : Fintype.card (BirkhoffSec2Idx r s) =
      ∑ l : Fin (khoslaDegree r s),
        (Finset.univ.filter fun m : Fin 3 ↦ birkhoffWeight r s l + m.val ≤ 2).card := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun p : Fin (khoslaDegree r s) × Fin 3 ↦
          birkhoffWeight r s p.1 + p.2.val ≤ 2) =
        (Finset.univ.sigma fun l : Fin (khoslaDegree r s) ↦
          Finset.univ.filter fun m : Fin 3 ↦ birkhoffWeight r s l + m.val ≤ 2).map
          ⟨fun x ↦ (x.1, x.2), fun a b h ↦ by
            cases a; cases b; cases h; rfl⟩ := by
      ext ⟨l, m⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
      exact ⟨fun h ↦ ⟨⟨l, m⟩, h, rfl⟩,
        fun ⟨⟨l', m'⟩, h, heq⟩ ↦ by cases heq; exact h⟩
    rw [heq, Finset.card_map, Finset.card_sigma]
  rw [hcard]
  have hterm : ∀ l : Fin (khoslaDegree r s),
      (Finset.univ.filter fun m : Fin 3 ↦ birkhoffWeight r s l + m.val ≤ 2).card =
        3 - birkhoffWeight r s l := fun l ↦ by
    have hle : birkhoffWeight r s l ≤ 3 := birkhoffWeight_le_three l
    have hcases : birkhoffWeight r s l = 0 ∨ birkhoffWeight r s l = 1 ∨
        birkhoffWeight r s l = 2 ∨ birkhoffWeight r s l = 3 := by omega
    rcases hcases with h | h | h | h <;> rw [h] <;> decide
  simp_rw [hterm]
  have hsum_add : (∑ l : Fin (khoslaDegree r s), (3 - birkhoffWeight r s l)) +
      (∑ l : Fin (khoslaDegree r s), birkhoffWeight r s l) = 3 * khoslaDegree r s := by
    rw [← Finset.sum_add_distrib]
    trans ∑ _l : Fin (khoslaDegree r s), 3
    · refine Finset.sum_congr rfl fun l _ ↦ Nat.sub_add_cancel (birkhoffWeight_le_three l)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hw_sum := sum_birkhoffWeight (s := s) hr
  have hd : khoslaDegree r s = r * s + r := rfl
  have hg : khoslaGenus r s = r * s + s := rfl
  have hpos : 1 ≤ khoslaDegree r s + khoslaGenus r s := by omega
  omega

/-- For `2 ≤ r`, the `𝒪(2)` Birkhoff basis index set `BirkhoffSec2Idx r s` has cardinality at
least `5` and is therefore nontrivial. -/
theorem nontrivial_birkhoffSec2Idx {r s : ℕ} (hr : 2 ≤ r) :
    Nontrivial (BirkhoffSec2Idx r s) := by
  classical
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [card_birkhoffSec2Idx hr]
  have hd : khoslaDegree r s = r * s + r := rfl
  have hg : khoslaGenus r s = r * s + s := rfl
  have hrs : s ≤ r * s := Nat.le_mul_of_pos_left s (by omega)
  omega

/-- Birkhoff--Grothendieck `R[X]`-coordinates of the `a`-th standard section of `𝒪(1)`:
`s_0 = 1`, `s_a = b_a` for `1 ≤ a < r`, and `s_r = t`. -/
noncomputable def birkhoffSec1Coord {R : Type*} [CommRing R] {r s : ℕ}
    (a : Fin (r + 1)) (l : Fin (khoslaDegree r s)) : R[X] :=
  if a.val = r then
    if l.val = 0 then Polynomial.X else 0
  else
    if l.val = a.val then 1 else 0

/-- The `a`-th standard section of `𝒪(1)` in `BirkhoffAlg hr c hc`. -/
noncomputable def birkhoffSec1 {R : Type*} [CommRing R] {r s : ℕ} (hr : 2 ≤ r)
    (c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X])
    (hc : IsBirkhoffConst r s c) (a : Fin (r + 1)) : BirkhoffAlg hr c hc :=
  ⟨birkhoffSec1Coord a⟩

/-- The last standard `𝒪(1)` section `s_r` equals the polynomial indeterminate `birkhoffT`. -/
@[simp]
theorem birkhoffSec1_last {R : Type*} [CommRing R] {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) :
    birkhoffSec1 hr c hc (Fin.last r) = birkhoffT hr hc :=
  BirkhoffAlg.ext fun l ↦ by
    change birkhoffSec1Coord (Fin.last r) l = (birkhoffT hr hc).coord l
    have hT : (birkhoffT hr hc).coord l = if l.val = 0 then Polynomial.X else 0 :=
      BirkhoffAlg.algebraMap_poly_coord Polynomial.X l
    rw [hT]
    simp [birkhoffSec1Coord]

/-- The zeroth standard `𝒪(1)` section `s_0` equals `1`. -/
@[simp]
theorem birkhoffSec1_zero {R : Type*} [CommRing R] {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) :
    birkhoffSec1 hr c hc 0 = 1 :=
  BirkhoffAlg.ext fun l ↦ by
    rw [BirkhoffAlg.one_coord]
    change birkhoffSec1Coord (0 : Fin (r + 1)) l = if l.val = 0 then 1 else 0
    have hr0 : (0 : ℕ) ≠ r := by omega
    simp only [birkhoffSec1Coord, Fin.val_zero, hr0, ↓reduceIte]
    rfl

/-- For `j : Fin (r - 1)`, the `(j + 1)`-st standard `𝒪(1)` section equals `birkhoffGen` at
`j + 1`. -/
@[simp]
theorem birkhoffSec1_succ_lt {R : Type*} [CommRing R] {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) (j : Fin (r - 1)) :
    birkhoffSec1 hr c hc ⟨j.val + 1, by have := j.isLt; omega⟩ =
      birkhoffGen hr hc ⟨j.val + 1, by
        change j.val + 1 < r * s + r
        have := j.isLt; have := Nat.zero_le (r * s); omega⟩ :=
  BirkhoffAlg.ext fun l ↦ by
    rw [birkhoffGen_coord]
    change birkhoffSec1Coord ⟨j.val + 1, by have := j.isLt; omega⟩ l =
      if l = ⟨j.val + 1, by
        change j.val + 1 < r * s + r
        have := j.isLt; have := Nat.zero_le (r * s); omega⟩ then 1 else 0
    have hne_r : (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin (r + 1)).val ≠ r := by
      have := j.isLt; dsimp only; omega
    simp only [birkhoffSec1Coord, hne_r, ↓reduceIte]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Fin.ext h1) h2
    · exact absurd (congrArg Fin.val h2) h1
    · rfl

/-- Base change along `φ : R →+* S` maps each standard `𝒪(1)` section to the corresponding
section over `S`. -/
@[simp]
theorem birkhoffSec1_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) (a : Fin (r + 1)) :
    birkhoffAlgMap hr hc φ (birkhoffSec1 hr c hc a) =
      birkhoffSec1 hr (birkhoffMapConst φ c) (hc.map φ) a := by
  refine BirkhoffAlg.ext fun l ↦ ?_
  rw [birkhoffAlgMap_coord]
  change (birkhoffSec1Coord a l).map φ = birkhoffSec1Coord a l
  dsimp only [birkhoffSec1Coord]
  split_ifs <;> simp

/-- Universal quadric multiplication matrix `Sym²(R^{r+1}) → H⁰(C, 𝒪(2))` associated to
Birkhoff structure constants `c`. -/
noncomputable def birkhoffQuadMat {R : Type*} [CommRing R] {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) :
    Matrix (Sym2 (Fin (r + 1))) (BirkhoffSec2Idx r s) R :=
  fun q p ↦
    Sym2.lift
      ⟨fun a b ↦
        ((birkhoffSec1 hr c hc a * birkhoffSec1 hr c hc b).coord p.1.1).coeff p.1.2.val,
       fun a b ↦ by dsimp only; rw [mul_comm]⟩ q

/-- Entry of `birkhoffQuadMat` at `s(a, b)` and `p` as the `p.1.2`-th coefficient of the
`p.1.1`-th coordinate of `s_a * s_b`. -/
@[simp]
theorem birkhoffQuadMat_mk {R : Type*} [CommRing R] {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) (a b : Fin (r + 1)) (p : BirkhoffSec2Idx r s) :
    birkhoffQuadMat hr hc s(a, b) p =
      ((birkhoffSec1 hr c hc a * birkhoffSec1 hr c hc b).coord p.1.1).coeff p.1.2.val :=
  rfl

/-- The universal quadric multiplication matrix commutes with base change along `φ : R →+* S`. -/
@[simp]
theorem birkhoffQuadMat_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) :
    (birkhoffQuadMat hr hc).map φ = birkhoffQuadMat hr (hc.map φ) := by
  ext q p
  induction q using Sym2.ind with
  | _ a b =>
    simp only [Matrix.map_apply, birkhoffQuadMat_mk]
    rw [← Polynomial.coeff_map, ← birkhoffAlgMap_coord φ, map_mul,
      birkhoffSec1_map φ hr hc a, birkhoffSec1_map φ hr hc b]

/-- Products of two standard `𝒪(1)` sections have vanishing `t ^ m * b_l` coefficient whenever
`w_l + m > 2`. -/
theorem birkhoffSec1_mul_coeff_eq_zero {R : Type*} [CommRing R] {r s : ℕ} (hr : 2 ≤ r)
    {c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X]}
    (hc : IsBirkhoffConst r s c) (a b : Fin (r + 1)) (l : Fin (khoslaDegree r s))
    (m : ℕ) (hm : 2 < birkhoffWeight r s l + m) :
    ((birkhoffSec1 hr c hc a * birkhoffSec1 hr c hc b).coord l).coeff m = 0 := by
  have hd_gt : r ≤ khoslaDegree r s := by
    change r ≤ r * s + r; omega
  have hsec_eq : ∀ x : Fin (r + 1),
      (x.val = r ∧ birkhoffSec1 hr c hc x = birkhoffT hr hc) ∨
      ∃ hx : x.val < khoslaDegree r s,
        x.val < r ∧ birkhoffWeight r s ⟨x.val, hx⟩ ≤ 1 ∧
        birkhoffSec1 hr c hc x = birkhoffGen hr hc ⟨x.val, hx⟩ := fun x ↦ by
    by_cases hxr : x.val = r
    · left
      have hx_eq : x = Fin.last r := Fin.ext hxr
      rw [hx_eq]
      exact ⟨rfl, birkhoffSec1_last hr hc⟩
    · right
      have hlt : x.val < r := by have := x.isLt; omega
      have hlt_d : x.val < khoslaDegree r s := lt_of_lt_of_le hlt hd_gt
      refine ⟨hlt_d, hlt, ?_, ?_⟩
      · by_cases hx0 : x.val = 0
        · have heq : (⟨x.val, hlt_d⟩ : Fin (khoslaDegree r s)) =
              ⟨0, khoslaDegree_pos hr⟩ := Fin.ext hx0
          rw [heq, birkhoffWeight_zero (khoslaDegree_pos hr)]; omega
        · have hj : x.val - 1 < r - 1 := by omega
          have heq : (⟨x.val, hlt_d⟩ : Fin (khoslaDegree r s)) =
              ⟨(⟨x.val - 1, hj⟩ : Fin (r - 1)).val + 1, by dsimp only; omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [heq, birkhoffWeight_one_block ⟨x.val - 1, hj⟩]
      · refine BirkhoffAlg.ext fun u ↦ ?_
        rw [birkhoffGen_coord]
        change birkhoffSec1Coord x u = if u = ⟨x.val, hlt_d⟩ then 1 else 0
        simp only [birkhoffSec1Coord, hxr, ↓reduceIte]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (Fin.ext h1) h2
        · exact absurd (congrArg Fin.val h2) h1
        · rfl
  have hmul_T : ∀ (u : Fin (khoslaDegree r s)),
      (birkhoffT hr hc * birkhoffGen hr hc u).coord l =
        if l = u then Polynomial.X else 0 := fun u ↦ by
    have hT : birkhoffT hr hc = algebraMap R[X] (BirkhoffAlg hr c hc) Polynomial.X := rfl
    rw [hT, birkhoffPoly_mul_coord, birkhoffGen_coord]
    split_ifs <;> simp
  rcases hsec_eq a with ⟨_, haT⟩ | ⟨ha_d, _, hwa, haG⟩ <;>
    rcases hsec_eq b with ⟨_, hbT⟩ | ⟨hb_d, _, hwb, hbG⟩
  · rw [haT, hbT]
    have hT2 : (birkhoffT hr hc * birkhoffT hr hc).coord l =
        if l.val = 0 then Polynomial.X ^ 2 else 0 := by
      have hT : birkhoffT hr hc = algebraMap R[X] (BirkhoffAlg hr c hc) Polynomial.X := rfl
      rw [hT, ← map_mul, ← sq, BirkhoffAlg.algebraMap_poly_coord]
    rw [hT2]
    split_ifs with hl0
    · have hl_eq : l = ⟨0, khoslaDegree_pos hr⟩ := Fin.ext hl0
      rw [hl_eq, birkhoffWeight_zero (khoslaDegree_pos hr)] at hm
      rw [Polynomial.coeff_X_pow]
      have hne : m ≠ 2 := by omega
      simp [hne]
    · simp
  · rw [haT, hbG, hmul_T]
    split_ifs with hbl
    · subst hbl
      rw [Polynomial.coeff_X]
      split_ifs with h1
      · omega
      · rfl
    · simp
  · rw [haG, hbT, mul_comm, hmul_T]
    split_ifs with hal
    · subst hal
      rw [Polynomial.coeff_X]
      split_ifs with h1
      · omega
      · rfl
    · simp
  · rw [haG, hbG, birkhoffGen_mul, BirkhoffAlg.sum_coord]
    have hcoord : (∑ u : Fin (khoslaDegree r s),
        (algebraMap R[X] (BirkhoffAlg hr c hc) (c ⟨a.val, ha_d⟩ ⟨b.val, hb_d⟩ u) *
          birkhoffGen hr hc u).coord l) = c ⟨a.val, ha_d⟩ ⟨b.val, hb_d⟩ l := by
      rw [Finset.sum_eq_single l]
      · rw [birkhoffPoly_mul_coord, birkhoffGen_coord]
        split_ifs with h
        · simp
        · exact absurd rfl h
      · intro u _ hul
        rw [birkhoffPoly_mul_coord, birkhoffGen_coord]
        split_ifs with h
        · exact absurd h.symm hul
        · simp
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hcoord]
    by_cases hlt : birkhoffWeight r s ⟨a.val, ha_d⟩ + birkhoffWeight r s ⟨b.val, hb_d⟩ <
        birkhoffWeight r s l
    · rw [(hc.1 _ _ l).1 hlt, Polynomial.coeff_zero]
    · have hdeg := (hc.1 ⟨a.val, ha_d⟩ ⟨b.val, hb_d⟩ l).2 (by omega)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Extraction of a nonsingular `m × m` submatrix from any matrix over a field of rank `≥ m`. -/
theorem exists_submatrix_det_ne_zero_of_le_rank {k : Type*} [Field k]
    {α β : Type*} [Finite α] [Fintype β] {M : Matrix α β k} {m : ℕ} (hm : m ≤ M.rank) :
    ∃ (rows : Fin m → α) (cols : Fin m → β), (M.submatrix rows cols).det ≠ 0 := by
  classical
  obtain ⟨S, hS_sub, hS_span, hS_li⟩ := exists_linearIndependent k (Set.range M.row)
  have hS_fin : S.Finite := (Set.finite_range M.row).subset hS_sub
  let _ : Fintype S := hS_fin.fintype
  have hS_card : m ≤ Fintype.card S := by
    have hcard : Module.finrank k (Submodule.span k (Set.range ((↑) : S → β → k))) =
        Fintype.card S := finrank_span_eq_card hS_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hS_span,
      ← Matrix.rank_eq_finrank_span_row] at hcard
    omega
  let eS : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let pickS : Fin m → S := fun i ↦ eS ⟨i.val, lt_of_lt_of_le i.isLt hS_card⟩
  have hpickS_inj : Function.Injective pickS := fun i j hij ↦
    Fin.ext (congrArg (fun x : Fin (Fintype.card S) ↦ x.val) (eS.injective hij))
  have hmem_range : ∀ i : Fin m, (pickS i).1 ∈ Set.range M.row := fun i ↦
    hS_sub (pickS i).2
  choose rows hrows using hmem_range
  let N : Matrix (Fin m) β k := M.submatrix rows id
  have hN_row_li : LinearIndependent k N.row := by
    have hN_eq : N.row = fun i : Fin m ↦ (pickS i).1 := funext hrows
    rw [hN_eq]
    exact hS_li.comp pickS hpickS_inj
  have hN_rank : N.rank = m := by
    simpa [Fintype.card_fin] using hN_row_li.rank_matrix
  obtain ⟨S', hS'_sub, hS'_span, hS'_li⟩ :=
    exists_linearIndependent k (Set.range N.transpose.row)
  have hS'_fin : S'.Finite := (Set.finite_range N.transpose.row).subset hS'_sub
  let _ : Fintype S' := hS'_fin.fintype
  have hS'_card : m ≤ Fintype.card S' := by
    have hcard : Module.finrank k (Submodule.span k (Set.range ((↑) : S' → Fin m → k))) =
        Fintype.card S' := finrank_span_eq_card hS'_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hS'_span,
      ← Matrix.rank_eq_finrank_span_row, Matrix.rank_transpose, hN_rank] at hcard
    omega
  let eS' : Fin (Fintype.card S') ≃ S' := (Fintype.equivFin S').symm
  let pickS' : Fin m → S' := fun j ↦ eS' ⟨j.val, lt_of_lt_of_le j.isLt hS'_card⟩
  have hpickS'_inj : Function.Injective pickS' := fun i j hij ↦
    Fin.ext (congrArg (fun x : Fin (Fintype.card S') ↦ x.val) (eS'.injective hij))
  have hmem_range' : ∀ j : Fin m, (pickS' j).1 ∈ Set.range N.transpose.row := fun j ↦
    hS'_sub (pickS' j).2
  choose cols hcols using hmem_range'
  refine ⟨rows, cols, ?_⟩
  have hcol_li : LinearIndependent k (M.submatrix rows cols).col := by
    have heq : (M.submatrix rows cols).col = fun j : Fin m ↦ (pickS' j).1 :=
      funext fun j ↦ by
        rw [← hcols j]
        rfl
    rw [heq]
    exact hS'_li.comp pickS' hpickS'_inj
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hcol_li)).ne_zero

end UniversalQuadricMatrix

section BirkhoffTowerAlgebra

/-- Localization away from `yZero` is injective on `TruncPoly P n ⧸ I₁` whenever it admits a
free `(TruncPoly k n)[X]`-basis with respect to `yZero`. -/
theorem birkhoffTower_loc1_inj {k : Type*} [Field k] {r s : ℕ}
    (n : ℕ) (yZero : MvPolynomial (Fin r) k) (I₁ : Ideal (TruncPoly (MvPolynomial (Fin r) k) n))
    (b₁ : Fin (khoslaDegree r s) → TruncPoly (MvPolynomial (Fin r) k) n ⧸ I₁)
    (hfree₁ : ∀ y : TruncPoly (MvPolynomial (Fin r) k) n ⧸ I₁,
      ∃! q : Fin (khoslaDegree r s) → (TruncPoly k n)[X],
        y = ∑ l : Fin (khoslaDegree r s),
          Polynomial.eval₂RingHom ((Ideal.Quotient.mk I₁).comp (truncMap MvPolynomial.C n))
            (Ideal.Quotient.mk I₁ (truncC _ n yZero)) (q l) * b₁ l) :
    Function.Injective
      (Ideal.quotientMap
        (Ideal.map
          (truncMap (algebraMap (MvPolynomial (Fin r) k) (Localization.Away yZero)) n) I₁)
        (truncMap (algebraMap (MvPolynomial (Fin r) k) (Localization.Away yZero)) n)
        Ideal.le_comap_map) := by
  let P := MvPolynomial (Fin r) k
  let L₁ := Localization.Away yZero
  let loc₁ := Ideal.quotientMap
    (Ideal.map (truncMap (algebraMap P L₁) n) I₁)
    (truncMap (algebraMap P L₁) n) Ideal.le_comap_map
  let sc₁ := (Ideal.Quotient.mk I₁).comp (truncMap MvPolynomial.C n)
  let T₁ := Ideal.Quotient.mk I₁ (truncC P n yZero)
  intro x y hxy
  have hsub : loc₁ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  suffices h0 : x - y = 0 from sub_eq_zero.mp h0
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (x - y)
  rw [← hf] at hsub ⊢
  have hmem :
      truncMap (algebraMap P L₁) n f ∈ Ideal.map (truncMap (algebraMap P L₁) n) I₁ :=
    Ideal.Quotient.eq_zero_iff_mem.mp hsub
  let _ : Algebra (TruncPoly P n) (TruncPoly L₁ n) := (truncMap (algebraMap P L₁) n).toAlgebra
  have _ := isLocalization_truncPoly_away yZero n
  obtain ⟨K, hK⟩ := mem_ideal_map_of_isLocalization_away (truncC P n yZero) I₁ f hmem
  have hpow0 : T₁ ^ K * Ideal.Quotient.mk I₁ f = 0 := by
    rw [show T₁ ^ K * Ideal.Quotient.mk I₁ f =
        Ideal.Quotient.mk I₁ (truncC P n yZero ^ K * f) by
      simp [T₁, map_mul, map_pow]]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hK
  obtain ⟨q, hq, _⟩ := hfree₁ (Ideal.Quotient.mk I₁ f)
  have hqK : (0 : TruncPoly P n ⧸ I₁) =
      ∑ l : Fin (khoslaDegree r s),
        Polynomial.eval₂RingHom sc₁ T₁ (Polynomial.X ^ K * q l) * b₁ l := by
    rw [← hpow0, hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hX : Polynomial.eval₂RingHom sc₁ T₁ (Polynomial.X : (TruncPoly k n)[X]) = T₁ :=
      Polynomial.eval₂_X sc₁ T₁
    simp only [map_mul, map_pow, hX]; ring
  have hzero : (0 : TruncPoly P n ⧸ I₁) =
      ∑ l : Fin (khoslaDegree r s),
        Polynomial.eval₂RingHom sc₁ T₁ (0 : (TruncPoly k n)[X]) * b₁ l := by simp
  obtain ⟨_, _, hu⟩ := hfree₁ 0
  have hXmul : ∀ l, Polynomial.X ^ K * q l = 0 := fun l ↦
    congrFun ((hu _ hqK).trans (hu _ hzero).symm) l
  have hq0 : ∀ l, q l = 0 := fun l ↦ by
    ext u
    have hc := congrArg (fun p : (TruncPoly k n)[X] ↦ p.coeff (K + u)) (hXmul l)
    simpa [Polynomial.coeff_X_pow_mul'] using hc
  rw [hq]
  simp only [hq0, map_zero, zero_mul, Finset.sum_const_zero]

/-- From glued Birkhoff bases `b₀` and `b₁` with `loc₁ (b₁ l) = loc₁ T₁ ^ w_l * glue₀ (b₀ l)`,
deduces the Birkhoff degree bounds on `c₀` and the reversal identity `c₁ = birkhoffRevConst c₀`. -/
theorem birkhoffTower_deg_rev {R Q₀ Q₁ Q₀₁ : Type*}
    [CommRing R] [CommRing Q₀] [CommRing Q₁] [CommRing Q₀₁] {r s : ℕ}
    (sc₀ : R →+* Q₀) (sc₁ : R →+* Q₁) (T₀ : Q₀) (T₁ : Q₁)
    (glue₀ : Q₀ →+* Q₀₁) (loc₁ : Q₁ →+* Q₀₁)
    (hloc₁_inj : Function.Injective loc₁)
    (hT_inv : glue₀ T₀ * loc₁ T₁ = 1)
    (hglue_sc : ∀ a : R, glue₀ (sc₀ a) = loc₁ (sc₁ a))
    (b₀ : Fin (khoslaDegree r s) → Q₀) (b₁ : Fin (khoslaDegree r s) → Q₁)
    (hglue_b : ∀ l, loc₁ (b₁ l) = loc₁ T₁ ^ (birkhoffWeight r s l) * glue₀ (b₀ l))
    (hfree₁ : ∀ y : Q₁, ∃! q : Fin (khoslaDegree r s) → R[X],
      y = ∑ l : Fin (khoslaDegree r s), Polynomial.eval₂RingHom sc₁ T₁ (q l) * b₁ l)
    (c₀ c₁ :
      Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X])
    (hmul₀ : ∀ i j, b₀ i * b₀ j =
      ∑ l, Polynomial.eval₂RingHom sc₀ T₀ (c₀ i j l) * b₀ l)
    (hmul₁ : ∀ i j, b₁ i * b₁ j =
      ∑ l, Polynomial.eval₂RingHom sc₁ T₁ (c₁ i j l) * b₁ l) :
    ∀ i j l,
      (birkhoffWeight r s i + birkhoffWeight r s j < birkhoffWeight r s l → c₀ i j l = 0) ∧
      (birkhoffWeight r s l ≤ birkhoffWeight r s i + birkhoffWeight r s j →
        (c₀ i j l).natDegree ≤
          birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l) ∧
      c₁ i j l = birkhoffRevConst c₀ i j l := by
  intro i j
  let d := khoslaDegree r s
  let t₁ : Q₀₁ := loc₁ T₁
  let t₀ : Q₀₁ := glue₀ T₀
  have ht10 : t₁ * t₀ = 1 := by rw [mul_comm]; exact hT_inv
  let M : ℕ :=
    (Finset.univ.sup fun l : Fin d ↦ birkhoffWeight r s l + (c₀ i j l).natDegree) +
      birkhoffWeight r s i + birkhoffWeight r s j
  let rhs : Fin d → R[X] := fun l ↦
    ∑ u ∈ Finset.range ((c₀ i j l).natDegree + 1),
      Polynomial.monomial
        (M + birkhoffWeight r s i + birkhoffWeight r s j - u - birkhoffWeight r s l)
        ((c₀ i j l).coeff u)
  have hpoly_eq : ∀ l, Polynomial.X ^ M * c₁ i j l = rhs l := by
    have hloc_eq : loc₁ (∑ l : Fin d,
        Polynomial.eval₂RingHom sc₁ T₁ (Polynomial.X ^ M * c₁ i j l) * b₁ l) =
        loc₁ (∑ l : Fin d, Polynomial.eval₂RingHom sc₁ T₁ (rhs l) * b₁ l) := by
      have hLHS : loc₁ (∑ l : Fin d,
          Polynomial.eval₂RingHom sc₁ T₁ (Polynomial.X ^ M * c₁ i j l) * b₁ l) =
          t₁ ^ M * loc₁ (b₁ i * b₁ j) := by
        rw [hmul₁ i j, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hX : Polynomial.eval₂RingHom sc₁ T₁ (Polynomial.X : R[X]) = T₁ :=
          Polynomial.eval₂_X sc₁ T₁
        simp only [map_mul, map_pow, hX]
        change
          t₁ ^ M * loc₁ (Polynomial.eval₂RingHom sc₁ T₁ (c₁ i j l)) * loc₁ (b₁ l) =
          t₁ ^ M * (loc₁ (Polynomial.eval₂RingHom sc₁ T₁ (c₁ i j l)) * loc₁ (b₁ l))
        ring
      have hRHS : t₁ ^ M * loc₁ (b₁ i * b₁ j) =
          loc₁ (∑ l : Fin d, Polynomial.eval₂RingHom sc₁ T₁ (rhs l) * b₁ l) := by
        rw [map_mul, hglue_b i, hglue_b j]
        have h1 : t₁ ^ M * ((t₁ ^ birkhoffWeight r s i * glue₀ (b₀ i)) *
              (t₁ ^ birkhoffWeight r s j * glue₀ (b₀ j))) =
            t₁ ^ (M + birkhoffWeight r s i + birkhoffWeight r s j) *
              glue₀ (b₀ i * b₀ j) := by
          rw [map_mul, pow_add, pow_add]; ring
        rw [h1, hmul₀ i j, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_mul, map_mul, aeval_eq_sum_range_of_le sc₀ T₀ (c₀ i j l) le_rfl,
          map_sum, Finset.sum_mul, Finset.mul_sum]
        dsimp only [rhs]
        rw [map_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hu_le : u ≤ (c₀ i j l).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        have hsup : birkhoffWeight r s l + (c₀ i j l).natDegree ≤
            M - (birkhoffWeight r s i + birkhoffWeight r s j) := by
          have := Finset.le_sup
            (f := fun l : Fin d ↦ birkhoffWeight r s l + (c₀ i j l).natDegree)
            (Finset.mem_univ l)
          omega
        rw [map_mul, map_pow, hglue_sc]
        change t₁ ^ (M + birkhoffWeight r s i + birkhoffWeight r s j) *
            (loc₁ (sc₁ ((c₀ i j l).coeff u)) * t₀ ^ u * glue₀ (b₀ l)) =
          loc₁ ((Polynomial.monomial
            (M + birkhoffWeight r s i + birkhoffWeight r s j - u - birkhoffWeight r s l)
            ((c₀ i j l).coeff u)).eval₂ sc₁ T₁) * loc₁ (b₁ l)
        rw [Polynomial.eval₂_monomial, map_mul, map_pow, hglue_b l]
        have hpow : t₁ ^ (M + birkhoffWeight r s i + birkhoffWeight r s j) * t₀ ^ u =
            t₁ ^ (M + birkhoffWeight r s i + birkhoffWeight r s j - u - birkhoffWeight r s l) *
              t₁ ^ birkhoffWeight r s l := by
          calc t₁ ^ (M + birkhoffWeight r s i + birkhoffWeight r s j) * t₀ ^ u
              = (t₁ ^ (M + birkhoffWeight r s i + birkhoffWeight r s j - u) * t₁ ^ u) *
                  t₀ ^ u := by
                rw [← pow_add, Nat.sub_add_cancel (by omega)]
            _ = t₁ ^ (M + birkhoffWeight r s i + birkhoffWeight r s j - u) *
                  (t₁ * t₀) ^ u := by
                rw [mul_pow]; ring
            _ = t₁ ^ (M + birkhoffWeight r s i + birkhoffWeight r s j - u) := by
                rw [ht10, one_pow, mul_one]
            _ = t₁ ^ (M + birkhoffWeight r s i + birkhoffWeight r s j - u -
                    birkhoffWeight r s l) *
                  t₁ ^ birkhoffWeight r s l := by
                rw [← pow_add, Nat.sub_add_cancel (by omega)]
        calc t₁ ^ (M + birkhoffWeight r s i + birkhoffWeight r s j) *
              (loc₁ (sc₁ ((c₀ i j l).coeff u)) * t₀ ^ u * glue₀ (b₀ l))
            = loc₁ (sc₁ ((c₀ i j l).coeff u)) *
                (t₁ ^ (M + birkhoffWeight r s i + birkhoffWeight r s j) * t₀ ^ u) *
                  glue₀ (b₀ l) := by ring
          _ = loc₁ (sc₁ ((c₀ i j l).coeff u)) *
                (t₁ ^ (M + birkhoffWeight r s i + birkhoffWeight r s j - u -
                    birkhoffWeight r s l) *
                  t₁ ^ birkhoffWeight r s l) * glue₀ (b₀ l) := by rw [hpow]
          _ = _ := by ring
      rw [hLHS, hRHS]
    have hsum_eq := hloc₁_inj hloc_eq
    obtain ⟨_, _, hu⟩ :=
      hfree₁ (∑ l : Fin d, Polynomial.eval₂RingHom sc₁ T₁ (rhs l) * b₁ l)
    exact fun l ↦ congrFun ((hu _ hsum_eq.symm).trans (hu _ rfl).symm) l
  intro l
  have hsup : birkhoffWeight r s l + (c₀ i j l).natDegree ≤
      M - (birkhoffWeight r s i + birkhoffWeight r s j) := by
    have := Finset.le_sup
      (f := fun l : Fin d ↦ birkhoffWeight r s l + (c₀ i j l).natDegree) (Finset.mem_univ l)
    omega
  have hcoeff_zero : ∀ u,
      birkhoffWeight r s i + birkhoffWeight r s j < u + birkhoffWeight r s l →
        (c₀ i j l).coeff u = 0 := fun u hu ↦ by
    by_cases hu_deg : u ≤ (c₀ i j l).natDegree
    · let K := M + birkhoffWeight r s i + birkhoffWeight r s j - u - birkhoffWeight r s l
      have h1 := congrArg (fun p : R[X] ↦ p.coeff K) (hpoly_eq l)
      rw [Polynomial.coeff_X_pow_mul'] at h1
      have hnot : ¬ M ≤ K := by omega
      simp only [hnot, ↓reduceIte] at h1
      dsimp only [rhs] at h1
      rw [polynomial_finset_sum_coeff, Finset.sum_eq_single u] at h1
      · simp only [K, Polynomial.coeff_monomial_apply, ↓reduceIte] at h1
        exact h1.symm
      · intro v hv hvu
        have hv_le : v ≤ (c₀ i j l).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
        have hne : M + birkhoffWeight r s i + birkhoffWeight r s j - v - birkhoffWeight r s l ≠
            K := by omega
        simp [hne]
      · intro hnot'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hu_deg)) hnot'
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hlt_zero : birkhoffWeight r s i + birkhoffWeight r s j < birkhoffWeight r s l →
      c₀ i j l = 0 := fun hlt ↦ by ext u; exact hcoeff_zero u (by omega)
  have hle_deg : birkhoffWeight r s l ≤ birkhoffWeight r s i + birkhoffWeight r s j →
      (c₀ i j l).natDegree ≤
        birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l := fun hle ↦
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun u hu ↦ hcoeff_zero u (by omega)
  refine ⟨hlt_zero, hle_deg, ?_⟩
  ext a
  have h1 := congrArg (fun p : R[X] ↦ p.coeff (M + a)) (hpoly_eq l)
  rw [Polynomial.coeff_X_pow_mul'] at h1
  have hMa : M ≤ M + a := Nat.le_add_right M a
  simp only [hMa, ↓reduceIte, Nat.add_sub_cancel_left] at h1
  rw [h1]
  dsimp only [rhs]
  rw [polynomial_finset_sum_coeff]
  by_cases hle : birkhoffWeight r s l ≤ birkhoffWeight r s i + birkhoffWeight r s j
  · rw [birkhoffRevConst_of_le c₀ hle, polyRev_coeff]
    by_cases ha : a ≤ birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l
    · simp only [ha, ↓reduceIte]
      by_cases hda :
          birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l - a ≤
            (c₀ i j l).natDegree
      · rw [Finset.sum_eq_single
          (birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l - a)]
        · have hexp :
              M + birkhoffWeight r s i + birkhoffWeight r s j -
                (birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l - a) -
                birkhoffWeight r s l = M + a := by omega
          simp [hexp]
        · intro v hv hvne
          have hv_le : v ≤ (c₀ i j l).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
          have hne : M + birkhoffWeight r s i + birkhoffWeight r s j - v - birkhoffWeight r s l ≠
              M + a := by omega
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hda)) hnot
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hv_le : v ≤ (c₀ i j l).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
        have hne : M + birkhoffWeight r s i + birkhoffWeight r s j - v - birkhoffWeight r s l ≠
            M + a := by omega
        simp [hne]
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hv_le : v ≤ (c₀ i j l).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      have hne : M + birkhoffWeight r s i + birkhoffWeight r s j - v - birkhoffWeight r s l ≠
          M + a := by omega
      simp [hne]
  · have hgt : birkhoffWeight r s i + birkhoffWeight r s j < birkhoffWeight r s l := by omega
    rw [birkhoffRevConst_of_gt c₀ hgt, Polynomial.coeff_zero, hlt_zero hgt]
    simp

/-- Verification of `IsBirkhoffConst r s c` for the structure constants of a free `R[X]`-basis
`b` of a commutative ring `Q` satisfying the Birkhoff degree bounds. -/
theorem birkhoffTower_isBirkhoffConst {R Q : Type*} [CommRing R] [CommRing Q]
    {r s : ℕ} (hr : 2 ≤ r) (sc : R →+* Q) (T : Q) (b : Fin (khoslaDegree r s) → Q)
    (hb0 : b ⟨0, khoslaDegree_pos hr⟩ = 1)
    (hfree : ∀ x : Q, ∃! p : Fin (khoslaDegree r s) → R[X],
      x = ∑ l : Fin (khoslaDegree r s), Polynomial.eval₂RingHom sc T (p l) * b l)
    (c : Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → Fin (khoslaDegree r s) → R[X])
    (hmul : ∀ i j, b i * b j =
      ∑ l : Fin (khoslaDegree r s), Polynomial.eval₂RingHom sc T (c i j l) * b l)
    (hdeg : ∀ i j l,
      (birkhoffWeight r s i + birkhoffWeight r s j < birkhoffWeight r s l → c i j l = 0) ∧
      (birkhoffWeight r s l ≤ birkhoffWeight r s i + birkhoffWeight r s j →
        (c i j l).natDegree ≤
          birkhoffWeight r s i + birkhoffWeight r s j - birkhoffWeight r s l)) :
    IsBirkhoffConst r s c := by
  let d := khoslaDegree r s
  refine ⟨hdeg, ?_, ?_, ?_⟩
  · intro i j l hi0
    have hi_eq : i = ⟨0, khoslaDegree_pos hr⟩ := Fin.ext hi0
    subst hi_eq
    have h1 : b ⟨0, khoslaDegree_pos hr⟩ * b j =
        ∑ u : Fin d, Polynomial.eval₂RingHom sc T (if j = u then 1 else 0) * b u := by
      rw [hb0, one_mul, Finset.sum_eq_single j]
      · simp only [↓reduceIte, map_one, one_mul]
      · intro u _ huj; simp only [huj.symm, ↓reduceIte, map_zero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    obtain ⟨_, _, hu⟩ := hfree (b ⟨0, khoslaDegree_pos hr⟩ * b j)
    exact congrFun ((hu _ (hmul _ j)).trans (hu _ h1).symm) l
  · intro i j l
    have hcomm : b i * b j = ∑ u : Fin d, Polynomial.eval₂RingHom sc T (c j i u) * b u := by
      rw [mul_comm, hmul j i]
    obtain ⟨_, _, hu⟩ := hfree (b i * b j)
    exact congrFun ((hu _ (hmul i j)).trans (hu _ hcomm).symm) l
  · intro i j u v
    have hL : (b i * b j) * b u =
        ∑ a : Fin d, Polynomial.eval₂RingHom sc T (∑ l : Fin d, c i j l * c l u a) * b a := by
      rw [hmul i j, Finset.sum_mul]
      trans ∑ l : Fin d, ∑ a : Fin d, Polynomial.eval₂RingHom sc T (c i j l * c l u a) * b a
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [mul_assoc, hmul l u, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_mul]; ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_sum, Finset.sum_mul]
    have hR : (b i * b j) * b u =
        ∑ a : Fin d, Polynomial.eval₂RingHom sc T (∑ l : Fin d, c i l a * c j u l) * b a := by
      rw [mul_assoc, hmul j u, Finset.mul_sum]
      trans ∑ l : Fin d, ∑ a : Fin d, Polynomial.eval₂RingHom sc T (c i l a * c j u l) * b a
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        calc b i * (Polynomial.eval₂RingHom sc T (c j u l) * b l)
            = Polynomial.eval₂RingHom sc T (c j u l) * (b i * b l) := by ring
          _ = Polynomial.eval₂RingHom sc T (c j u l) *
                ∑ a : Fin d, Polynomial.eval₂RingHom sc T (c i l a) * b a := by rw [hmul i l]
          _ = ∑ a : Fin d, Polynomial.eval₂RingHom sc T (c i l a * c j u l) * b a := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [map_mul]; ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_sum, Finset.sum_mul]
    obtain ⟨_, _, hu⟩ := hfree ((b i * b j) * b u)
    exact congrFun ((hu _ hL).trans (hu _ hR).symm) v

end BirkhoffTowerAlgebra

end AlgebraicGeometry
