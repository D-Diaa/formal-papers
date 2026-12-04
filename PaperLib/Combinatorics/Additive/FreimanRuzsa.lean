module

public import PaperLib.Combinatorics.Additive.Bohr
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Data.ZMod.Basic
import PaperLib.NumberTheory.GeometryOfNumbers.LatticeCounting
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.NumberTheory.Bertrand
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Generalized Arithmetic Progressions and Ruzsa's Freiman–Ruzsa Structure Theorem

This module develops canonical generalized arithmetic progressions and proves Ruzsa's
Freiman–Ruzsa structure theorem on $\mathbb{Z}$ under standard Lean axioms:

* Canonical generalized arithmetic progressions (`Finset.generalizedAP`), properness
  (`Finset.IsProperGAP`), and symmetric generalized arithmetic progressions
  (`Finset.symmGeneralizedAP`), with membership, cardinality, padding, and witness APIs.
* Ruzsa's modeling lemma (`Finset.exists_addFreimanIso_zmod`): every finite $A \subseteq \mathbb{Z}$
  admits a subset $A_1 \subseteq A$ of size $\ge |A|/s$ that is Freiman $s$-isomorphic to a subset
  of $\mathbb{Z}/N\mathbb{Z}$ for any $N > 2 |s A - s A|$.
* Extraction of large proper symmetric GAPs inside Bohr sets of $\mathbb{Z}/N\mathbb{Z}$
  (`AddChar.exists_proper_symmGeneralizedAP_subset_bohrFinset`) via Minkowski's second theorem.
* Properness reduction for symmetric GAPs in $\mathbb{Z}$
  (`Finset.exists_proper_symmGeneralizedAP_superset`) via quotient lattices, Cassels bases,
  Henk lattice-point counting, and Minkowski's second theorem.
* Ruzsa's Freiman–Ruzsa structure theorem on $\mathbb{Z}$
  (`Finset.exists_proper_generalizedAP_of_card_add_self_le` and fixed-rank form
  `Finset.exists_proper_generalizedAP_fixed_rank_of_card_add_self_le`).
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Finset

/-! ### 1. Canonical Generalized Arithmetic Progressions -/

section GeneralizedAP

/-- A generalized arithmetic progression (GAP) of rank `d`, base point `x₀`, step vector `v`,
and side lengths `L` in an additive commutative monoid `G`:
`{x₀ + ∑ i : Fin d, c i • v i | ∀ i, c i < L i}`. -/
def generalizedAP {G : Type*} [AddCommMonoid G] [DecidableEq G] {d : ℕ}
    (x₀ : G) (v : Fin d → G) (L : Fin d → ℕ) : Finset G :=
  (Fintype.piFinset fun i : Fin d ↦ Finset.range (L i)).image fun c ↦ x₀ + ∑ i, c i • v i

/-- A generalized arithmetic progression `generalizedAP x₀ v L` is proper when all `∏ i, L i`
canonical linear combinations `x₀ + ∑ i, c i • v i` (`0 ≤ c i < L i`) are pairwise distinct. -/
def IsProperGAP {G : Type*} [AddCommMonoid G] {d : ℕ}
    (x₀ : G) (v : Fin d → G) (L : Fin d → ℕ) : Prop :=
  Function.Injective fun c : Fintype.piFinset (fun i : Fin d ↦ Finset.range (L i)) ↦
    x₀ + ∑ i, c.1 i • v i

/-- Definitional unfolding of `Finset.generalizedAP`. -/
theorem generalizedAP_def {G : Type*} [AddCommMonoid G] [DecidableEq G] {d : ℕ}
    (x₀ : G) (v : Fin d → G) (L : Fin d → ℕ) :
    generalizedAP x₀ v L =
      (Fintype.piFinset fun i : Fin d ↦ Finset.range (L i)).image fun c ↦ x₀ + ∑ i, c i • v i := by
  rw [generalizedAP]

/-- Definitional unfolding of `Finset.IsProperGAP`. -/
theorem isProperGAP_def {G : Type*} [AddCommMonoid G] {d : ℕ}
    (x₀ : G) (v : Fin d → G) (L : Fin d → ℕ) :
    IsProperGAP x₀ v L =
      Function.Injective fun c : Fintype.piFinset (fun i : Fin d ↦ Finset.range (L i)) ↦
        x₀ + ∑ i, c.1 i • v i := by
  rw [IsProperGAP]

/-- Membership characterization for `Finset.generalizedAP`. -/
@[simp, grind =]
theorem mem_generalizedAP_iff {G : Type*} [AddCommMonoid G] [DecidableEq G] {d : ℕ}
    {x₀ y : G} {v : Fin d → G} {L : Fin d → ℕ} :
    y ∈ generalizedAP x₀ v L ↔ ∃ c : Fin d → ℕ, (∀ i, c i < L i) ∧ x₀ + ∑ i, c i • v i = y := by
  simp [generalizedAP_def, Fintype.mem_piFinset]

/-- Elementwise characterization of `Finset.IsProperGAP`. -/
@[simp, grind =]
theorem isProperGAP_iff {G : Type*} [AddCommMonoid G] {d : ℕ}
    {x₀ : G} {v : Fin d → G} {L : Fin d → ℕ} :
    IsProperGAP x₀ v L ↔
      ∀ c₁ c₂ : Fin d → ℕ, (∀ i, c₁ i < L i) → (∀ i, c₂ i < L i) →
        x₀ + ∑ i, c₁ i • v i = x₀ + ∑ i, c₂ i • v i → c₁ = c₂ := by
  rw [isProperGAP_def]
  constructor
  · intro hinj c₁ c₂ hc₁ hc₂ heq
    have h1 : c₁ ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (L i)) := by
      simpa [Fintype.mem_piFinset] using hc₁
    have h2 : c₂ ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (L i)) := by
      simpa [Fintype.mem_piFinset] using hc₂
    exact congrArg Subtype.val (@hinj ⟨c₁, h1⟩ ⟨c₂, h2⟩ heq)
  · intro h ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
    simp only [Fintype.mem_piFinset, Finset.mem_range] at hc₁ hc₂
    exact Subtype.ext (h c₁ c₂ hc₁ hc₂ heq)

/-- A zero-dimensional generalized arithmetic progression is the singleton `{x₀}`. -/
@[simp, grind =]
theorem generalizedAP_zero_dim {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (x₀ : G) (v : Fin 0 → G) (L : Fin 0 → ℕ) :
    generalizedAP x₀ v L = {x₀} := by
  ext y
  simp only [mem_generalizedAP_iff, Finset.mem_singleton, IsEmpty.forall_iff, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, true_and, exists_const, eq_comm]

/-- A zero-dimensional generalized arithmetic progression is always proper. -/
theorem isProperGAP_zero_dim {G : Type*} [AddCommMonoid G]
    (x₀ : G) (v : Fin 0 → G) (L : Fin 0 → ℕ) :
    IsProperGAP x₀ v L := by
  rw [isProperGAP_iff]
  intro c₁ c₂ _ _ _
  ext i
  exact Fin.elim0 i

/-- If any side length vanishes, the generalized arithmetic progression is empty. -/
theorem generalizedAP_eq_empty_of_zero {G : Type*} [AddCommMonoid G] [DecidableEq G] {d : ℕ}
    (x₀ : G) (v : Fin d → G) {L : Fin d → ℕ} {i : Fin d} (hL : L i = 0) :
    generalizedAP x₀ v L = ∅ := by
  ext y
  simp only [mem_generalizedAP_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro c hc _
  have := hc i
  omega

/-- A generalized arithmetic progression is empty if and only if some side length is zero. -/
theorem generalizedAP_eq_empty_iff {G : Type*} [AddCommMonoid G] [DecidableEq G] {d : ℕ}
    (x₀ : G) (v : Fin d → G) (L : Fin d → ℕ) :
    generalizedAP x₀ v L = ∅ ↔ ∃ i, L i = 0 := by
  constructor
  · intro hempty
    by_contra hall
    push Not at hall
    have hmem : x₀ ∈ generalizedAP x₀ v L := by
      rw [mem_generalizedAP_iff]
      exact ⟨fun _ ↦ 0, fun i ↦ Nat.pos_of_ne_zero (hall i), by simp⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  · rintro ⟨i, hi⟩
    exact generalizedAP_eq_empty_of_zero x₀ v hi

/-- If every side length is positive, the base point `x₀` belongs to `generalizedAP x₀ v L`. -/
theorem base_mem_generalizedAP {G : Type*} [AddCommMonoid G] [DecidableEq G] {d : ℕ}
    (x₀ : G) (v : Fin d → G) {L : Fin d → ℕ} (hL : ∀ i, 0 < L i) :
    x₀ ∈ generalizedAP x₀ v L := by
  rw [mem_generalizedAP_iff]
  exact ⟨fun _ ↦ 0, hL, by simp⟩

/-- If every side length is positive, `0` belongs to `generalizedAP 0 v L`. -/
theorem zero_mem_generalizedAP_zero {G : Type*} [AddCommMonoid G] [DecidableEq G] {d : ℕ}
    (v : Fin d → G) {L : Fin d → ℕ} (hL : ∀ i, 0 < L i) :
    (0 : G) ∈ generalizedAP (0 : G) v L :=
  base_mem_generalizedAP 0 v hL

/-- The cardinality of a generalized arithmetic progression is at most the product of its side
lengths. -/
theorem card_generalizedAP_le_prod {G : Type*} [AddCommMonoid G] [DecidableEq G] {d : ℕ}
    (x₀ : G) (v : Fin d → G) (L : Fin d → ℕ) :
    #(generalizedAP x₀ v L) ≤ ∏ i, L i := by
  rw [generalizedAP_def]
  calc
    #((Fintype.piFinset fun i : Fin d ↦ Finset.range (L i)).image fun c ↦ x₀ + ∑ i, c i • v i) ≤
        #(Fintype.piFinset fun i : Fin d ↦ Finset.range (L i)) := Finset.card_image_le
    _ = ∏ i, L i := by simp

/-- A proper generalized arithmetic progression has cardinality equal to the product of its side
lengths. -/
theorem card_generalizedAP_eq_prod_of_isProperGAP {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {d : ℕ} {x₀ : G} {v : Fin d → G} {L : Fin d → ℕ} (hprop : IsProperGAP x₀ v L) :
    #(generalizedAP x₀ v L) = ∏ i, L i := by
  rw [generalizedAP_def, Finset.card_image_of_injOn]
  · simp
  · intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hc₁ hc₂
    exact isProperGAP_iff.mp hprop c₁ c₂ hc₁ hc₂ heq

/-- A generalized arithmetic progression is proper if and only if its cardinality equals the product
of its side lengths. -/
theorem isProperGAP_iff_card_eq_prod {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {d : ℕ} {x₀ : G} {v : Fin d → G} {L : Fin d → ℕ} :
    IsProperGAP x₀ v L ↔ #(generalizedAP x₀ v L) = ∏ i, L i := by
  constructor
  · exact card_generalizedAP_eq_prod_of_isProperGAP
  · intro hcard
    rw [generalizedAP_def] at hcard
    have hinj :
        Set.InjOn (fun c : Fin d → ℕ ↦ x₀ + ∑ i, c i • v i)
          (Fintype.piFinset fun i : Fin d ↦ Finset.range (L i)) := by
      rw [← Finset.card_image_iff]
      simpa using hcard
    rw [isProperGAP_iff]
    intro c₁ c₂ hc₁ hc₂ heq
    exact hinj (by simpa [Fintype.mem_piFinset] using hc₁)
      (by simpa [Fintype.mem_piFinset] using hc₂) heq

/-- Concrete witness of a proper 2-dimensional GAP in `ℤ` of dimensions `(3, 2)` and size `6`. -/
theorem isProperGAP_twoDim_int :
    IsProperGAP (0 : ℤ) ![1, 3] ![3, 2] ∧ #(generalizedAP (0 : ℤ) ![1, 3] ![3, 2]) = 6 := by
  have hprop : IsProperGAP (0 : ℤ) ![1, 3] ![3, 2] := by
    rw [isProperGAP_iff]
    intro c₁ c₂ hc₁ hc₂ heq
    have h10 := hc₁ 0
    have h11 := hc₁ 1
    have h20 := hc₂ 0
    have h21 := hc₂ 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, nsmul_eq_mul,
      mul_one, zero_add] at heq h10 h11 h20 h21
    ext i
    fin_cases i <;> dsimp <;> omega
  exact ⟨hprop, by simpa using card_generalizedAP_eq_prod_of_isProperGAP hprop⟩

/-- Concrete witness of a non-proper 2-dimensional GAP in `ℤ` of dimensions `(2, 2)` and
size `3`. -/
theorem not_isProperGAP_twoDim_int :
    ¬ IsProperGAP (0 : ℤ) ![1, 1] ![2, 2] ∧ #(generalizedAP (0 : ℤ) ![1, 1] ![2, 2]) = 3 := by
  have hnot : ¬ IsProperGAP (0 : ℤ) ![1, 1] ![2, 2] := by
    rw [isProperGAP_iff]
    push Not
    refine ⟨![1, 0], ![0, 1], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
    · simp [Fin.sum_univ_two]
    · intro h
      have := congrFun h 0
      simp at this
  have hcard : #(generalizedAP (0 : ℤ) ![1, 1] ![2, 2]) = 3 := by
    have heq : generalizedAP (0 : ℤ) ![1, 1] ![2, 2] = {0, 1, 2} := by
      ext z
      rw [mem_generalizedAP_iff]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, nsmul_eq_mul,
        mul_one, zero_add, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨c, hc, rfl⟩
        have h0 := hc 0
        have h1 := hc 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        omega
      · rintro (rfl | rfl | rfl)
        · exact ⟨![0, 0], fun i ↦ by fin_cases i <;> decide, by simp⟩
        · exact ⟨![1, 0], fun i ↦ by fin_cases i <;> decide, by simp⟩
        · exact ⟨![1, 1], fun i ↦ by fin_cases i <;> decide, by simp⟩
    rw [heq]
    decide
  exact ⟨hnot, hcard⟩

/-- Symmetric generalized arithmetic progression
`{-∑ i, M i • v i + ∑ i, c i • v i | 0 ≤ c i ≤ 2 M i}`, representing
`{∑ i, z i • v i | |z i| ≤ M i}` in an additive commutative group `G`. -/
def symmGeneralizedAP {G : Type*} [AddCommGroup G] [DecidableEq G] {d : ℕ}
    (v : Fin d → G) (M : Fin d → ℕ) : Finset G :=
  generalizedAP (-(∑ i, (M i : ℤ) • v i)) v (fun i ↦ 2 * M i + 1)

/-- Definitional unfolding of `Finset.symmGeneralizedAP`. -/
theorem symmGeneralizedAP_def {G : Type*} [AddCommGroup G] [DecidableEq G] {d : ℕ}
    (v : Fin d → G) (M : Fin d → ℕ) :
    symmGeneralizedAP v M =
      generalizedAP (-(∑ i, (M i : ℤ) • v i)) v (fun i ↦ 2 * M i + 1) := by
  rw [symmGeneralizedAP]

/-- Membership in `Finset.symmGeneralizedAP` via symmetric integer coefficients `|z i| ≤ M i`. -/
@[simp, grind =]
theorem mem_symmGeneralizedAP_iff {G : Type*} [AddCommGroup G] [DecidableEq G] {d : ℕ}
    {y : G} {v : Fin d → G} {M : Fin d → ℕ} :
    y ∈ symmGeneralizedAP v M ↔
      ∃ z : Fin d → ℤ, (∀ i, -(M i : ℤ) ≤ z i ∧ z i ≤ M i) ∧ ∑ i, z i • v i = y := by
  rw [symmGeneralizedAP_def, mem_generalizedAP_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i ↦ (c i : ℤ) - (M i : ℤ), fun i ↦ ?_, ?_⟩
    · have := hc i
      dsimp only
      omega
    · simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul]
      abel
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun i ↦ (z i + M i).toNat, fun i ↦ ?_, ?_⟩
    · have h1 := (hz i).1
      have h2 := (hz i).2
      dsimp only
      omega
    · have hcast : ∀ i, (((z i + M i).toNat : ℕ) : ℤ) = z i + M i := fun i ↦ by
        have := (hz i).1
        omega
      have hsum :
          ∑ i, ((z i + M i).toNat : ℕ) • v i = ∑ i, z i • v i + ∑ i, (M i : ℤ) • v i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← natCast_zsmul, hcast i, add_smul]
      rw [hsum]
      abel

/-- Zero belongs to every symmetric generalized arithmetic progression. -/
theorem zero_mem_symmGeneralizedAP {G : Type*} [AddCommGroup G] [DecidableEq G] {d : ℕ}
    (v : Fin d → G) (M : Fin d → ℕ) :
    (0 : G) ∈ symmGeneralizedAP v M := by
  rw [mem_symmGeneralizedAP_iff]
  exact ⟨0, fun i ↦ by simp, by simp⟩

/-- A symmetric generalized arithmetic progression is proper if and only if no nonzero integer
vector `z` with `|z i| ≤ 2 * M i` satisfies `∑ i, z i • v i = 0`. -/
theorem isProperGAP_symmGeneralizedAP_iff {G : Type*} [AddCommGroup G] {d : ℕ}
    {v : Fin d → G} {M : Fin d → ℕ} :
    IsProperGAP (-(∑ i, (M i : ℤ) • v i)) v (fun i ↦ 2 * M i + 1) ↔
      ∀ z : Fin d → ℤ, (∀ i, -(2 * (M i : ℤ)) ≤ z i ∧ z i ≤ 2 * (M i : ℤ)) →
        ∑ i, z i • v i = 0 → z = 0 := by
  rw [isProperGAP_iff]
  constructor
  · intro hprop z hz hsum
    let c₁ : Fin d → ℕ := fun i ↦ if 0 ≤ z i then (z i).toNat else 0
    let c₂ : Fin d → ℕ := fun i ↦ if 0 ≤ z i then 0 else (-z i).toNat
    have hc₁ : ∀ i, c₁ i < 2 * M i + 1 := fun i ↦ by
      have := (hz i).1; have := (hz i).2; dsimp [c₁]; split_ifs <;> omega
    have hc₂ : ∀ i, c₂ i < 2 * M i + 1 := fun i ↦ by
      have := (hz i).1; have := (hz i).2; dsimp [c₂]; split_ifs <;> omega
    have hdiff : ∀ i, ((c₁ i : ℤ) - (c₂ i : ℤ)) = z i := fun i ↦ by
      dsimp [c₁, c₂]; split_ifs <;> omega
    have heq :
        -(∑ i, (M i : ℤ) • v i) + ∑ i, c₁ i • v i =
          -(∑ i, (M i : ℤ) • v i) + ∑ i, c₂ i • v i := by
      congr 1
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      have : ∀ i, c₁ i • v i - c₂ i • v i = z i • v i := fun i ↦ by
        rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul, hdiff i]
      simp_rw [this, hsum]
    have hc := hprop c₁ c₂ hc₁ hc₂ heq
    ext i
    have hci := congrFun hc i
    have hd := hdiff i
    change z i = 0
    omega
  · intro hzero c₁ c₂ hc₁ hc₂ heq
    have hsum : ∑ i, ((c₁ i : ℤ) - (c₂ i : ℤ)) • v i = 0 := by
      have h1 : ∑ i, c₁ i • v i = ∑ i, c₂ i • v i := add_left_cancel heq
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
      convert h1 using 2 with i _
      rw [sub_smul, natCast_zsmul, natCast_zsmul]
    have hz : ∀ i, -(2 * (M i : ℤ)) ≤ (c₁ i : ℤ) - (c₂ i : ℤ) ∧
        (c₁ i : ℤ) - (c₂ i : ℤ) ≤ 2 * (M i : ℤ) := fun i ↦ by
      have := hc₁ i; have := hc₂ i; omega
    have h0 := hzero (fun i ↦ (c₁ i : ℤ) - (c₂ i : ℤ)) hz hsum
    ext i
    have hzi : (c₁ i : ℤ) - (c₂ i : ℤ) = 0 := congrFun h0 i
    omega

/-- Translating a generalized arithmetic progression preserves properness. -/
theorem isProperGAP_translate {G : Type*} [AddCommGroup G] {d : ℕ}
    {x₀ y₀ : G} {v : Fin d → G} {L : Fin d → ℕ}
    (hprop : IsProperGAP x₀ v L) : IsProperGAP y₀ v L := by
  rw [isProperGAP_iff] at hprop ⊢
  intro c₁ c₂ hc₁ hc₂ heq
  apply hprop c₁ c₂ hc₁ hc₂
  have hsum : ∑ i, c₁ i • v i = ∑ i, c₂ i • v i := add_left_cancel heq
  rw [hsum]

/-- Padding a generalized arithmetic progression from rank `r` to rank `d ≥ r` with trivial steps
of length `1` preserves both the underlying set and properness. -/
theorem exists_pad_generalizedAP {G : Type*} [AddCommMonoid G] [DecidableEq G] {r d : ℕ}
    (hrd : r ≤ d) (x₀ : G) (v : Fin r → G) (L : Fin r → ℕ) :
    ∃ (v' : Fin d → G) (L' : Fin d → ℕ),
      generalizedAP x₀ v' L' = generalizedAP x₀ v L ∧
      (IsProperGAP x₀ v L → IsProperGAP x₀ v' L') := by
  let v' : Fin d → G := fun i ↦ if h : i.1 < r then v ⟨i.1, h⟩ else 0
  let L' : Fin d → ℕ := fun i ↦ if h : i.1 < r then L ⟨i.1, h⟩ else 1
  have hsum_eq : ∀ c : Fin d → ℕ,
      ∑ i : Fin d, c i • v' i = ∑ j : Fin r, c (Fin.castLE hrd j) • v j := by
    intro c
    have hsum : ∑ i : Fin d, c i • v' i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < r), c i • v' i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [v', hi]
    rw [hsum]
    symm
    refine Finset.sum_nbij (fun j : Fin r ↦ Fin.castLE hrd j) ?_ ?_ ?_ ?_
    · intro j _; simp [j.isLt]
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _; simp [v', j.isLt]
  refine ⟨v', L', ?_, ?_⟩
  · ext y
    simp only [mem_generalizedAP_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun j ↦ c (Fin.castLE hrd j), fun j ↦ ?_, ?_⟩
      · simpa [L', j.isLt] using hc (Fin.castLE hrd j)
      · rw [hsum_eq]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i ↦ if h : i.1 < r then c ⟨i.1, h⟩ else 0, fun i ↦ ?_, ?_⟩
      · dsimp only [L']
        split_ifs with h
        · exact hc ⟨i.1, h⟩
        · decide
      · rw [hsum_eq]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [j.isLt]
  · intro hprop
    rw [isProperGAP_iff] at hprop ⊢
    intro c₁ c₂ hc₁ hc₂ heq
    rw [hsum_eq, hsum_eq] at heq
    have hrest := hprop (fun j ↦ c₁ (Fin.castLE hrd j)) (fun j ↦ c₂ (Fin.castLE hrd j))
      (fun j ↦ by simpa [L', j.isLt] using hc₁ (Fin.castLE hrd j))
      (fun j ↦ by simpa [L', j.isLt] using hc₂ (Fin.castLE hrd j)) heq
    ext i
    by_cases hi : i.1 < r
    · exact congrFun hrest ⟨i.1, hi⟩
    · have h1 : c₁ i < 1 := by simpa [L', hi] using hc₁ i
      have h2 : c₂ i < 1 := by simpa [L', hi] using hc₂ i
      omega

end GeneralizedAP

/-! ### 2. Ruzsa's Modeling Lemma -/

section RuzsaModeling

private lemma mem_nsmul_of_multiset {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} {t : Multiset G} (htA : ∀ ⦃x⦄, x ∈ t → x ∈ (A : Set G)) :
    t.sum ∈ (Multiset.card t) • A := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ∈ A := htA (Multiset.mem_cons_self a s)
    have hs : ∀ ⦃x⦄, x ∈ s → x ∈ (A : Set G) := fun x hx ↦ htA (Multiset.mem_cons_of_mem hx)
    rw [Multiset.sum_cons, Multiset.card_cons, succ_nsmul']
    exact Finset.add_mem_add ha (ih hs)

private lemma nsmul_mem_nsmul_self {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A : Finset G} {a : G} (ha : a ∈ A) (k : ℕ) : k • a ∈ k • A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul', succ_nsmul']
    exact Finset.add_mem_add ha ih

/-- **Ruzsa's modeling lemma**: for every nonempty finite subset `A ⊆ ℤ`, every order `s ≥ 1`,
and every modulus `N > 2 * #(s • A - s • A)`, there exist a subset `A₁ ⊆ A` with
`#A ≤ s * #A₁` and a map `φ : ℤ → ZMod N` which is an additive Freiman `s`-isomorphism from
`A₁` onto `A₁.image φ`. -/
theorem exists_addFreimanIso_zmod {A : Finset ℤ} (hA : A.Nonempty) {s : ℕ} (hs : 1 ≤ s)
    {N : ℕ} (hN : 2 * #(s • A - s • A) < N) :
    ∃ (A₁ : Finset ℤ) (φ : ℤ → ZMod N),
      A₁ ⊆ A ∧ #A ≤ s * #A₁ ∧
      IsAddFreimanIso s (A₁ : Set ℤ) ((A₁.image φ : Finset (ZMod N)) : Set (ZMod N)) φ := by
  classical
  set D : Finset ℤ := s • A - s • A
  have hD_pos : 1 ≤ #D := by
    rcases hA with ⟨a₀, ha₀⟩
    have hsa : s • a₀ ∈ s • A := nsmul_mem_nsmul_self ha₀ s
    exact Finset.card_pos.mpr ⟨0, Finset.mem_sub.mpr ⟨s • a₀, hsa, s • a₀, hsa, sub_self _⟩⟩
  have hN_pos : 0 < N := by omega
  let M : ℕ := D.sup Int.natAbs + 1
  obtain ⟨q, hqM, hq_prime⟩ := Nat.exists_infinite_primes (max M (N + 1))
  have hq_gt_D : ∀ d ∈ D, d.natAbs < q := fun d hd ↦ by
    have h1 : d.natAbs ≤ D.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hd
    have h2 : M ≤ max M (N + 1) := le_max_left _ _
    omega
  have hq_gt_one : 1 < q := hq_prime.one_lt
  have : Fact q.Prime := ⟨hq_prime⟩
  let U : Finset (ZMod q) := Finset.univ.erase 0
  have hU_card : #U = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  let badZ : Finset (ZMod q) :=
    U.filter fun r ↦ N ∣ r.val ∨ N ∣ (q - r.val)
  have hbadZ_card : #badZ ≤ 2 * ((q - 1) / N) := by
    let P₁ : Finset (ZMod q) := U.filter fun r ↦ N ∣ r.val
    let P₂ : Finset (ZMod q) := U.filter fun r ↦ N ∣ (q - r.val)
    have hsub : badZ ⊆ P₁ ∪ P₂ := by
      intro r hr
      simp only [badZ, P₁, P₂, Finset.mem_filter, Finset.mem_union] at hr ⊢
      rcases hr.2 with h1 | h2
      · exact Or.inl ⟨hr.1, h1⟩
      · exact Or.inr ⟨hr.1, h2⟩
    have hP₁ : #P₁ ≤ (q - 1) / N := by
      let f : ZMod q → ℕ := fun r ↦ r.val / N
      have hmaps : ∀ r ∈ P₁, f r ∈ Finset.Icc 1 ((q - 1) / N) := by
        intro r hr
        simp only [P₁, U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hr
        rw [Finset.mem_Icc]
        have hr_pos : 0 < r.val := Nat.pos_of_ne_zero fun h0 ↦ hr.1 ((ZMod.val_eq_zero r).mp h0)
        have hr_lt : r.val ≤ q - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt r)
        rcases hr.2 with ⟨k, hk⟩
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; omega
        refine ⟨?_, Nat.div_le_div_right hr_lt⟩
        simp only [f, hk, Nat.mul_div_cancel_left _ hN_pos]
        exact hk_pos
      have hinj : Set.InjOn f (P₁ : Set (ZMod q)) := by
        intro r₁ hr₁ r₂ hr₂ hfeq
        simp only [Finset.mem_coe, P₁, Finset.mem_filter] at hr₁ hr₂
        have hv : r₁.val = r₂.val := by
          have h1 := Nat.mul_div_cancel' hr₁.2
          have h2 := Nat.mul_div_cancel' hr₂.2
          dsimp only [f] at hfeq
          rw [← h1, ← h2, hfeq]
        exact ZMod.val_injective q hv
      calc #P₁ ≤ #(Finset.Icc 1 ((q - 1) / N)) := Finset.card_le_card_of_injOn f hmaps hinj
        _ = (q - 1) / N := by simp
    have hP₂ : #P₂ ≤ (q - 1) / N := by
      let g : ZMod q → ℕ := fun r ↦ (q - r.val) / N
      have hmaps : ∀ r ∈ P₂, g r ∈ Finset.Icc 1 ((q - 1) / N) := by
        intro r hr
        simp only [P₂, U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hr
        rw [Finset.mem_Icc]
        have hr_pos : 0 < r.val := Nat.pos_of_ne_zero fun h0 ↦ hr.1 ((ZMod.val_eq_zero r).mp h0)
        have hr_lt : r.val < q := ZMod.val_lt r
        have hsub_pos : 0 < q - r.val := by omega
        have hsub_le : q - r.val ≤ q - 1 := by omega
        rcases hr.2 with ⟨k, hk⟩
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; omega
        refine ⟨?_, Nat.div_le_div_right hsub_le⟩
        simp only [g, hk, Nat.mul_div_cancel_left _ hN_pos]
        exact hk_pos
      have hinj : Set.InjOn g (P₂ : Set (ZMod q)) := by
        intro r₁ hr₁ r₂ hr₂ hgeq
        simp only [Finset.mem_coe, P₂, Finset.mem_filter] at hr₁ hr₂
        have hlt₁ : r₁.val < q := ZMod.val_lt r₁
        have hlt₂ : r₂.val < q := ZMod.val_lt r₂
        have hv : q - r₁.val = q - r₂.val := by
          have h1 := Nat.mul_div_cancel' hr₁.2
          have h2 := Nat.mul_div_cancel' hr₂.2
          dsimp only [g] at hgeq
          rw [← h1, ← h2, hgeq]
        exact ZMod.val_injective q (by omega)
      calc #P₂ ≤ #(Finset.Icc 1 ((q - 1) / N)) := Finset.card_le_card_of_injOn g hmaps hinj
        _ = (q - 1) / N := by simp
    calc #badZ ≤ #(P₁ ∪ P₂) := Finset.card_le_card hsub
      _ ≤ #P₁ + #P₂ := Finset.card_union_le P₁ P₂
      _ ≤ 2 * ((q - 1) / N) := by omega
  let badLam : Finset (ZMod q) :=
    (D.erase 0).biUnion fun d ↦ U.filter fun lam ↦ lam * (d : ZMod q) ∈ badZ
  have hbadLam_lt : #badLam < #U := by
    have hcard_each : ∀ d ∈ D.erase 0,
        #(U.filter fun lam ↦ lam * (d : ZMod q) ∈ badZ) ≤ #badZ := by
      intro d hd
      have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
      have hdD : d ∈ D := (Finset.mem_erase.mp hd).2
      have hdz_ne : (d : ZMod q) ≠ 0 := by
        intro hzero
        have hdvd : (q : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d q).mp hzero
        have habs_dvd : q ∣ d.natAbs := Int.natCast_dvd.mp hdvd
        have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
        have hle := Nat.le_of_dvd hpos habs_dvd
        have hlt := hq_gt_D d hdD
        omega
      refine Finset.card_le_card_of_injOn (fun lam ↦ lam * (d : ZMod q)) ?_ ?_
      · intro lam hlam
        exact (Finset.mem_filter.mp hlam).2
      · intro lam₁ _ lam₂ _ heq
        change lam₁ * (d : ZMod q) = lam₂ * (d : ZMod q) at heq
        have hsub0 : (lam₁ - lam₂) * (d : ZMod q) = 0 := by rw [sub_mul, heq, sub_self]
        have hdvd : q ∣ (lam₁ - lam₂).val * (d : ZMod q).val := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val]
          exact hsub0
        rcases hq_prime.dvd_mul.mp hdvd with h1 | h2
        · have hzero : lam₁ - lam₂ = 0 := by
            rw [← ZMod.natCast_zmod_val (lam₁ - lam₂), ZMod.natCast_eq_zero_iff]
            exact h1
          exact sub_eq_zero.mp hzero
        · exfalso
          apply hdz_ne
          rw [← ZMod.natCast_zmod_val (d : ZMod q), ZMod.natCast_eq_zero_iff]
          exact h2
    have hbound : #badLam ≤ #(D.erase 0) * (2 * ((q - 1) / N)) := by
      calc #badLam ≤ ∑ d ∈ D.erase 0, #(U.filter fun lam ↦ lam * (d : ZMod q) ∈ badZ) :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ D.erase 0, (2 * ((q - 1) / N)) :=
            Finset.sum_le_sum fun d hd ↦ (hcard_each d hd).trans hbadZ_card
        _ = #(D.erase 0) * (2 * ((q - 1) / N)) := by simp
    have hDe_le : #(D.erase 0) ≤ #D := Finset.card_erase_le
    have hmul : #(D.erase 0) * (2 * ((q - 1) / N)) < q - 1 := by
      have h1 : #(D.erase 0) * (2 * ((q - 1) / N)) ≤ (2 * #D) * ((q - 1) / N) := by
        calc #(D.erase 0) * (2 * ((q - 1) / N))
            ≤ #D * (2 * ((q - 1) / N)) := Nat.mul_le_mul_right _ hDe_le
          _ = (2 * #D) * ((q - 1) / N) := by ring
      have h2 : N * ((q - 1) / N) ≤ q - 1 := Nat.mul_div_le (q - 1) N
      have hdiv_pos : 0 < (q - 1) / N := by
        have hqN : N ≤ q - 1 := by
          have : N + 1 ≤ max M (N + 1) := le_max_right _ _
          omega
        exact Nat.div_pos hqN hN_pos
      have h3 : (2 * #D) * ((q - 1) / N) < N * ((q - 1) / N) :=
        Nat.mul_lt_mul_of_pos_right hN hdiv_pos
      omega
    rw [hU_card]
    exact lt_of_le_of_lt hbound hmul
  have hex_good : ∃ lam ∈ U, lam ∉ badLam := by
    by_contra hall
    push Not at hall
    have hsub : U ⊆ badLam := fun x hx ↦ hall x hx
    exact (not_le_of_gt hbadLam_lt) (Finset.card_le_card hsub)
  obtain ⟨lam, hlamU, hlam_good⟩ := hex_good
  have hlam_ne : lam ≠ 0 := (Finset.mem_erase.mp hlamU).1
  let pi : ℤ → ℕ := fun a ↦ (lam * (a : ZMod q)).val
  let bucket : ℤ → Fin s := fun a ↦
    ⟨(s * pi a) / q, by
      have hlt : pi a < q := ZMod.val_lt _
      have hspos : 0 < s := by omega
      have hmul : s * pi a < q * s := by
        rw [mul_comm q s]; exact Nat.mul_lt_mul_of_pos_left hlt hspos
      exact Nat.div_lt_of_lt_mul hmul⟩
  have hpig : ∃ j : Fin s, #A ≤ s * #(A.filter fun a ↦ bucket a = j) := by
    by_contra hall
    push Not at hall
    have hsum_card : ∑ j : Fin s, #(A.filter fun a ↦ bucket a = j) = #A := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun ⟨_, ha, _⟩ ↦ ha, fun ha ↦ ⟨bucket a, ha, rfl⟩⟩
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        exact hij ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
    have hstrict : s * ∑ j : Fin s, #(A.filter fun a ↦ bucket a = j) < s * #A := by
      calc s * ∑ j : Fin s, #(A.filter fun a ↦ bucket a = j)
          = ∑ j : Fin s, s * #(A.filter fun a ↦ bucket a = j) := Finset.mul_sum _ _ _
        _ < ∑ _j : Fin s, #A :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j _ ↦ hall j
        _ = s * #A := by simp
    rw [hsum_card] at hstrict
    exact lt_irrefl _ hstrict
  obtain ⟨j₀, hj₀⟩ := hpig
  let A₁ : Finset ℤ := A.filter fun a ↦ bucket a = j₀
  let φ : ℤ → ZMod N := fun a ↦ ((pi a : ℤ) : ZMod N)
  have hA₁_sub : A₁ ⊆ A := Finset.filter_subset _ _
  have hpi_spread : ∀ t₁ t₂ : Multiset ℤ,
      (∀ ⦃x⦄, x ∈ t₁ → x ∈ (A₁ : Set ℤ)) →
      (∀ ⦃x⦄, x ∈ t₂ → x ∈ (A₁ : Set ℤ)) →
      Multiset.card t₁ = s → Multiset.card t₂ = s →
      |((t₁.map (fun a ↦ (pi a : ℤ))).sum - (t₂.map (fun a ↦ (pi a : ℤ))).sum)| < (q : ℤ) := by
    intro t₁ t₂ ht₁ ht₂ hc₁ hc₂
    have hlo : ∀ t : Multiset ℤ, (∀ ⦃x⦄, x ∈ t → x ∈ (A₁ : Set ℤ)) →
        (Multiset.card t : ℤ) * ((j₀.1 : ℤ) * (q : ℤ)) ≤
          (s : ℤ) * (t.map (fun a ↦ (pi a : ℤ))).sum := by
      intro t ht
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a u ih =>
        have ha : a ∈ A₁ := ht (Multiset.mem_cons_self a u)
        have hba : (s * pi a) / q = j₀.1 := congrArg Fin.val (Finset.mem_filter.mp ha).2
        have h1 : j₀.1 * q ≤ s * pi a := by
          rw [← hba, mul_comm]
          exact Nat.mul_div_le (s * pi a) q
        have h1z : (j₀.1 : ℤ) * (q : ℤ) ≤ (s : ℤ) * (pi a : ℤ) := by exact_mod_cast h1
        have ih' := ih (fun x hx ↦ ht (Multiset.mem_cons_of_mem hx))
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add,
          Nat.cast_one]
        linarith
    have hhi : ∀ t : Multiset ℤ, (∀ ⦃x⦄, x ∈ t → x ∈ (A₁ : Set ℤ)) →
        (s : ℤ) * (t.map (fun a ↦ (pi a : ℤ))).sum <
          (Multiset.card t : ℤ) * (((j₀.1 : ℤ) + 1) * (q : ℤ)) ∨ Multiset.card t = 0 := by
      intro t ht
      induction t using Multiset.induction_on with
      | empty => exact Or.inr rfl
      | cons a u ih =>
        left
        have ha : a ∈ A₁ := ht (Multiset.mem_cons_self a u)
        have hba : (s * pi a) / q = j₀.1 := congrArg Fin.val (Finset.mem_filter.mp ha).2
        have h1 : s * pi a < (j₀.1 + 1) * q := by
          have := Nat.lt_div_mul_add (a := s * pi a) (b := q) (by omega)
          rw [hba] at this
          linarith
        have h1z : (s : ℤ) * (pi a : ℤ) < ((j₀.1 : ℤ) + 1) * (q : ℤ) := by exact_mod_cast h1
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add,
          Nat.cast_one]
        rcases ih (fun x hx ↦ ht (Multiset.mem_cons_of_mem hx)) with ih_lt | ih0
        · linarith
        · have hu0 : u = 0 := Multiset.card_eq_zero.mp ih0
          subst hu0
          simp only [Multiset.card_zero, Nat.cast_zero, zero_add, one_mul, Multiset.map_zero,
            Multiset.sum_zero, add_zero]
          exact h1z
    have hlo1 := hlo t₁ ht₁
    have hlo2 := hlo t₂ ht₂
    have hhi1 : (s : ℤ) * (t₁.map (fun a ↦ (pi a : ℤ))).sum <
        (s : ℤ) * (((j₀.1 : ℤ) + 1) * (q : ℤ)) := by
      rcases hhi t₁ ht₁ with h | h0
      · rwa [hc₁] at h
      · omega
    have hhi2 : (s : ℤ) * (t₂.map (fun a ↦ (pi a : ℤ))).sum <
        (s : ℤ) * (((j₀.1 : ℤ) + 1) * (q : ℤ)) := by
      rcases hhi t₂ ht₂ with h | h0
      · rwa [hc₂] at h
      · omega
    rw [hc₁] at hlo1
    rw [hc₂] at hlo2
    have hsz : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hs
    rw [abs_lt]
    constructor <;> nlinarith
  have hfreiman_equiv : ∀ ⦃t₁ t₂ : Multiset ℤ⦄,
      (∀ ⦃x⦄, x ∈ t₁ → x ∈ (A₁ : Set ℤ)) →
      (∀ ⦃x⦄, x ∈ t₂ → x ∈ (A₁ : Set ℤ)) →
      Multiset.card t₁ = s → Multiset.card t₂ = s →
      ((t₁.map φ).sum = (t₂.map φ).sum ↔ t₁.sum = t₂.sum) := by
    intro t₁ t₂ ht₁ ht₂ hc₁ hc₂
    let z : ℤ := (t₁.map (fun a ↦ (pi a : ℤ))).sum - (t₂.map (fun a ↦ (pi a : ℤ))).sum
    have hz_lt : |z| < (q : ℤ) := hpi_spread t₁ t₂ ht₁ ht₂ hc₁ hc₂
    have hz_natAbs_lt : z.natAbs < q := by
      have hcast : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
      have : (z.natAbs : ℤ) < (q : ℤ) := hcast ▸ hz_lt
      exact_mod_cast this
    have hz_modq : (z : ZMod q) = lam * ((t₁.sum - t₂.sum : ℤ) : ZMod q) := by
      have hcast : ∀ t : Multiset ℤ,
          (((t.map (fun a ↦ (pi a : ℤ))).sum : ℤ) : ZMod q) = lam * (t.sum : ZMod q) := by
        intro t
        induction t using Multiset.induction_on with
        | empty => simp
        | cons a u ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Int.cast_add, ih, mul_add]
          congr 1
          simp [pi]
      simp only [z, Int.cast_sub, hcast t₁, hcast t₂, mul_sub]
    have hz_modN : (z : ZMod N) = (t₁.map φ).sum - (t₂.map φ).sum := by
      have hcast : ∀ t : Multiset ℤ,
          (((t.map (fun a ↦ (pi a : ℤ))).sum : ℤ) : ZMod N) = (t.map φ).sum := by
        intro t
        induction t using Multiset.induction_on with
        | empty => simp
        | cons a u ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Int.cast_add, ih, φ]
      simp only [z, Int.cast_sub, hcast t₁, hcast t₂]
    constructor
    · intro hφeq
      by_contra hne
      set d : ℤ := t₁.sum - t₂.sum
      have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
      have hdD : d ∈ D := by
        have h1 : t₁.sum ∈ s • A := by
          rw [← hc₁]
          exact mem_nsmul_of_multiset fun x hx ↦ hA₁_sub (ht₁ hx)
        have h2 : t₂.sum ∈ s • A := by
          rw [← hc₂]
          exact mem_nsmul_of_multiset fun x hx ↦ hA₁_sub (ht₂ hx)
        exact Finset.mem_sub.mpr ⟨t₁.sum, h1, t₂.sum, h2, rfl⟩
      have hdz_ne : (d : ZMod q) ≠ 0 := by
        intro hzero
        have hdvd : (q : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d q).mp hzero
        have habs_dvd : q ∣ d.natAbs := Int.natCast_dvd.mp hdvd
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hd0) habs_dvd
        have hlt := hq_gt_D d hdD
        omega
      have hz0_ne : (z : ZMod q) ≠ 0 := by
        rw [hz_modq]
        intro hmul0
        have hdvd : q ∣ lam.val * (d : ZMod q).val := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val]
          exact hmul0
        rcases hq_prime.dvd_mul.mp hdvd with h1 | h2
        · exact hlam_ne (by rw [← ZMod.natCast_zmod_val lam, ZMod.natCast_eq_zero_iff]; exact h1)
        · exact hdz_ne (by
            rw [← ZMod.natCast_zmod_val (d : ZMod q), ZMod.natCast_eq_zero_iff]; exact h2)
      have hz_ne : z ≠ 0 := fun h0 ↦ hz0_ne (by simp [h0])
      have hNdvd : (N : ℤ) ∣ z := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hz_modN, hφeq, sub_self]
      have hN_abs : N ∣ z.natAbs := Int.natCast_dvd.mp hNdvd
      have hlam_bad : lam ∈ badLam := by
        rw [Finset.mem_biUnion]
        refine ⟨d, Finset.mem_erase.mpr ⟨hd0, hdD⟩, Finset.mem_filter.mpr ⟨hlamU, ?_⟩⟩
        rw [← hz_modq]
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hz0_ne, Finset.mem_univ _⟩, ?_⟩
        set k : ℕ := z.natAbs
        rcases lt_or_gt_of_ne hz_ne with hz_neg | hz_pos
        · right
          have hzn : z = -(k : ℤ) := by omega
          have heq : (z : ZMod q) = ((q - k : ℕ) : ZMod q) := by
            calc (z : ZMod q) = -((k : ℕ) : ZMod q) := by rw [hzn, Int.cast_neg, Int.cast_natCast]
              _ = (q : ZMod q) - (k : ZMod q) := by rw [ZMod.natCast_self, zero_sub]
              _ = ((q - k : ℕ) : ZMod q) := by rw [Nat.cast_sub hz_natAbs_lt.le]
          have hval : (z : ZMod q).val = q - k := by
            rw [heq, ZMod.val_natCast_of_lt (by omega)]
          rw [hval, Nat.sub_sub_self hz_natAbs_lt.le]
          exact hN_abs
        · left
          have hzp : z = (k : ℤ) := by omega
          have hval : (z : ZMod q).val = k := by
            calc (z : ZMod q).val = ((k : ℕ) : ZMod q).val := by rw [hzp, Int.cast_natCast]
              _ = k := ZMod.val_natCast_of_lt hz_natAbs_lt
          rw [hval]
          exact hN_abs
      exact hlam_good hlam_bad
    · intro hsum_eq
      have hz_modq0 : (z : ZMod q) = 0 := by
        rw [hz_modq, hsum_eq, sub_self, Int.cast_zero, mul_zero]
      have hqdvd : (q : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp hz_modq0
      have hz0 : z = 0 := by
        rcases hqdvd with ⟨k, hk⟩
        have hk0 : k = 0 := by
          by_contra hk_ne
          have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
          have h2 : (q : ℤ) ≤ |z| := by
            rw [hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
            nlinarith
          linarith
        simp [hk, hk0]
      have : (t₁.map φ).sum - (t₂.map φ).sum = 0 := by rw [← hz_modN, hz0, Int.cast_zero]
      exact sub_eq_zero.mp this
  refine ⟨A₁, φ, hA₁_sub, hj₀, ?_⟩
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro a ha
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem φ ha)
    · intro a ha b hb hφab
      have heq := (hfreiman_equiv
        (t₁ := Multiset.replicate s a) (t₂ := Multiset.replicate s b)
        (fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; exact ha)
        (fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; exact hb)
        (Multiset.card_replicate s a) (Multiset.card_replicate s b)).mp (by
          simp [Multiset.map_replicate, hφab])
      simp only [Multiset.sum_replicate, nsmul_eq_mul] at heq
      have hsz : (s : ℤ) ≠ 0 := by omega
      exact mul_left_cancel₀ hsz heq
    · intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨a, ha, rfl⟩
      exact ⟨a, Finset.mem_coe.mpr ha, rfl⟩
  · intro t₁ t₂ ht₁ ht₂ hc₁ hc₂
    exact hfreiman_equiv ht₁ ht₂ hc₁ hc₂

end RuzsaModeling

end Finset

namespace AddChar

/-! ### 3. Proper Symmetric GAPs Inside Bohr Sets of `ZMod N` -/

section BohrToGAP

private lemma exists_freq_of_addChar_zmod {N : ℕ} [NeZero N] (ψ : AddChar (ZMod N) ℂ) :
    ∃ ξ : ℤ, ∀ x : ℤ,
      ψ (x : ZMod N) = Complex.exp (2 * Real.pi * Complex.I * ((ξ * x : ℤ) : ℝ) / N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hpow : (ψ 1) ^ N = 1 := by
    rw [← map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero_eq_one]
  have hnorm : ‖ψ 1‖ = 1 := by
    have h1 : ‖ψ 1‖ ^ N = 1 := by rw [← norm_pow, hpow, norm_one]
    have hnn : 0 ≤ ‖ψ 1‖ := norm_nonneg _
    have hN0 : N ≠ 0 := NeZero.ne N
    exact (pow_eq_one_iff_of_nonneg hnn hN0).mp h1
  have hrep : ψ 1 = Complex.exp ((Complex.arg (ψ 1) : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (ψ 1)
    rw [hnorm] at this
    simpa using this.symm
  have hexp1 : Complex.exp ((N : ℂ) * ((Complex.arg (ψ 1) : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, ← hrep, hpow]
  obtain ⟨ξ, hξ⟩ := Complex.exp_eq_one_iff.mp hexp1
  have harg : (Complex.arg (ψ 1) : ℂ) * Complex.I =
      2 * Real.pi * Complex.I * (ξ : ℂ) / (N : ℂ) := by
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    apply mul_left_cancel₀ hNc
    rw [hξ, mul_div_cancel₀ _ hNc]
    ring
  refine ⟨ξ, fun x ↦ ?_⟩
  have hzsmul : ψ (x : ZMod N) = (ψ 1) ^ x := by
    have : (x : ZMod N) = x • (1 : ZMod N) := by simp
    rw [this, map_zsmul_eq_zpow]
  rw [hzsmul, hrep, ← Complex.exp_int_mul, harg]
  congr 1
  push_cast
  ring

private lemma norm_exp_sub_one_le_sqrt_two {t : ℝ} (ht : |t| ≤ 1 / 4) :
    ‖Complex.exp (2 * Real.pi * Complex.I * t) - 1‖ ≤ Real.sqrt 2 := by
  set θ : ℝ := 2 * Real.pi * t
  have harg : 2 * Real.pi * Complex.I * (t : ℂ) = (θ : ℂ) * Complex.I := by
    simp only [θ]; push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hre : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).re =
      Real.cos θ - 1 := by
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).im = Real.sin θ := by
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hsq : ‖Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1‖ ^ 2 ≤ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hcos : 0 ≤ Real.cos θ := by
      apply Real.cos_nonneg_of_mem_Icc
      rw [abs_le] at ht
      have hpi : 0 < Real.pi := Real.pi_pos
      constructor <;> dsimp only [θ] <;> nlinarith
    nlinarith
  calc ‖Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1‖
      = Real.sqrt (‖Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hsq

/-- **Bohr sets in `ZMod N` contain large proper symmetric GAPs**: for every `N ≥ 1` and every
character spectrum `Γ : Finset (AddChar (ZMod N) ℂ)` of size `r = #Γ`, `bohrFinset Γ √2` contains
a proper symmetric generalized arithmetic progression of rank `r + 1` and cardinality at least
`N / (4 * (r + 1)) ^ (r + 1)`. -/
theorem exists_proper_symmGeneralizedAP_subset_bohrFinset {N : ℕ} [NeZero N]
    (Γ : Finset (AddChar (ZMod N) ℂ)) :
    ∃ (v : Fin (#Γ + 1) → ZMod N) (M : Fin (#Γ + 1) → ℕ),
      Finset.IsProperGAP (-(∑ i, (M i : ℤ) • v i)) v (fun i ↦ 2 * M i + 1) ∧
      Finset.symmGeneralizedAP v M ⊆ bohrFinset Γ (Real.sqrt 2) ∧
      (N : ℝ) / (4 * ((#Γ + 1 : ℕ) : ℝ)) ^ (#Γ + 1) ≤ (#(Finset.symmGeneralizedAP v M) : ℝ) := by
  classical
  set r : ℕ := #Γ
  set d : ℕ := r + 1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hd_pos : 0 < d := Nat.succ_pos r
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  let eΓ : Fin r ≃ Γ := (Fintype.equivFinOfCardEq (Fintype.card_coe Γ)).symm
  have hfreq : ∀ j : Fin r, ∃ ξ : ℤ, ∀ x : ℤ,
      (eΓ j).1 (x : ZMod N) =
        Complex.exp (2 * Real.pi * Complex.I * ((ξ * x : ℤ) : ℝ) / N) :=
    fun j ↦ exists_freq_of_addChar_zmod (eΓ j).1
  choose ξ hξ using hfreq
  let u : Fin d → (Fin d → ℝ) := fun i k ↦
    if i.1 = 0 then
      if hk : k.1 = 0 then (1 : ℝ) / N else (ξ ⟨k.1 - 1, by omega⟩ : ℝ) / N
    else
      if i = k then 1 else 0
  have hM_tri : (Matrix.of u).IsUpperTriangular := by
    intro i k hki
    have hlt : k.1 < i.1 := hki
    have hi0 : i.1 ≠ 0 := by omega
    have hik : i ≠ k := ne_of_gt hki
    simp only [Matrix.of_apply, u, hi0, ↓reduceIte, hik]
  have hM_diag : ∀ i : Fin d, (Matrix.of u) i i = if i.1 = 0 then (1 : ℝ) / N else 1 := by
    intro i
    by_cases hi : i.1 = 0
    · simp only [Matrix.of_apply, u, hi, ↓reduceIte, ↓reduceDIte]
    · simp only [Matrix.of_apply, u, hi, ↓reduceIte]
  have hM_det : (Matrix.of u).det = (1 : ℝ) / N := by
    rw [Matrix.det_of_isUpperTriangular hM_tri]
    have h0 : (Finset.univ : Finset (Fin d)) = insert ⟨0, hd_pos⟩ (Finset.univ.erase ⟨0, hd_pos⟩) :=
      (Finset.insert_erase (Finset.mem_univ _)).symm
    rw [h0, Finset.prod_insert (Finset.notMem_erase _ _)]
    have hdiag0 : (Matrix.of u) ⟨0, hd_pos⟩ ⟨0, hd_pos⟩ = (1 : ℝ) / N := by simp [hM_diag]
    have hrest : ∏ i ∈ Finset.univ.erase (⟨0, hd_pos⟩ : Fin d), (Matrix.of u) i i = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hne : i.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      simp [hM_diag, hne]
    rw [hdiag0, hrest, mul_one]
  have hdet_ne : (Matrix.of u).det ≠ 0 := by rw [hM_det]; positivity
  have hu_li : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvec : (Matrix.of u).transpose.mulVec c = 0 := by
      ext k
      have hk := congrFun hc k
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_apply,
        mul_comm] using hk
    have hdetT : (Matrix.of u).transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hzero := Matrix.eq_zero_of_mulVec_eq_zero hdetT hvec
    intro i
    exact congrFun hzero i
  have hbR_card : Fintype.card (Fin d) = Module.finrank ℝ (Fin d → ℝ) := by simp
  let bR : Module.Basis (Fin d) ℝ (Fin d → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hu_li hbR_card
  have hbR_apply : ∀ i : Fin d, bR i = u i := fun i ↦ by simp [bR]
  let Λ : Submodule ℤ (Fin d → ℝ) := Submodule.span ℤ (Set.range bR)
  have hΛ_disc : DiscreteTopology Λ := inferInstance
  have hΛ_lat : IsZLattice ℝ Λ := inferInstance
  let vΛ : Fin d → Λ := fun i ↦ ⟨bR i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hvΛ_li : LinearIndependent ℤ vΛ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcR : ∑ i : Fin d, (c i : ℝ) • bR i = 0 := by
      have h1 := congrArg Subtype.val hc
      simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, vΛ,
        ← Int.cast_smul_eq_zsmul ℝ] using h1
    have h0 := (Fintype.linearIndependent_iff.mp bR.linearIndependent) (fun i ↦ (c i : ℝ)) hcR
    intro i
    exact Int.cast_eq_zero.mp (h0 i)
  have hvΛ_span : ⊤ ≤ Submodule.span ℤ (Set.range vΛ) := by
    intro x _
    have hx : (x : Fin d → ℝ) ∈ Submodule.span ℤ (Set.range bR) := x.2
    rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
    rcases hx with ⟨c, hc⟩
    refine ⟨c, Subtype.ext ?_⟩
    simpa [vΛ] using hc
  let bZ : Module.Basis (Fin d) ℤ Λ := Module.Basis.mk hvΛ_li hvΛ_span
  have hbZ_coe : ∀ i : Fin d, ((bZ i : Λ) : Fin d → ℝ) = u i := fun i ↦ by
    simp [bZ, vΛ, hbR_apply]
  have hcov : ZLattice.covolume Λ MeasureTheory.volume = (1 : ℝ) / N := by
    rw [ZLattice.covolume_eq_det Λ bZ]
    have hmat : Matrix.of (Subtype.val ∘ ⇑bZ) = Matrix.of u := by
      ext i k
      simp [Function.comp_def, hbZ_coe]
    rw [hmat, hM_det, abs_of_pos (by positivity)]
  have hqtr : (0 : ℝ) < 1 / 4 := by norm_num
  let K : ConvexBody (Fin d → ℝ) := ConvexBody.closedBall (0 : Fin d → ℝ) _ hqtr.le
  have hK_int : (0 : Fin d → ℝ) ∈ interior (K : Set (Fin d → ℝ)) :=
    ConvexBody.zero_mem_interior_closedBall_of_pos hqtr
  have hK_symm : ∀ x ∈ K, -x ∈ K := fun _ hx ↦ ConvexBody.neg_mem_closedBall hqtr.le hx
  have hK_vol : MeasureTheory.volume.real (K : Set (Fin d → ℝ)) = ((1 : ℝ) / 2) ^ d := by
    have hK_eq : (K : Set (Fin d → ℝ)) =
        Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) := by
      ext x
      simp only [K, ConvexBody.coe_closedBall, Metric.mem_closedBall, dist_zero_right,
        pi_norm_le_iff_of_nonneg hqtr.le, Real.norm_eq_abs, abs_le, Set.mem_pi, Set.mem_univ,
        Set.mem_Icc, true_implies]
    rw [hK_eq, MeasureTheory.Measure.real_def, MeasureTheory.volume_pi,
      MeasureTheory.Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add]
    have h12 : (1 : ℝ) / 4 + 1 / 4 = 1 / 2 := by norm_num
    simp only [h12, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow
      (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact ENNReal.toReal_ofReal (by positivity)
  have hmink :
      (∏ i : Fin (Module.finrank ℝ (Fin d → ℝ)), ZLattice.successiveMin Λ K i) *
          ((1 : ℝ) / 2) ^ d ≤
        (2 : ℝ) ^ d * ((1 : ℝ) / N) := by
    have h0 :=
      ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume Λ MeasureTheory.volume
        hK_symm
    have hfinrank : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
    calc (∏ i, ZLattice.successiveMin Λ K i) * ((1 : ℝ) / 2) ^ d
        = (∏ i, ZLattice.successiveMin Λ K i) * MeasureTheory.volume.real (K : Set (Fin d → ℝ)) :=
          by rw [hK_vol]
      _ ≤ (2 : ℝ) ^ Module.finrank ℝ (Fin d → ℝ) * ZLattice.covolume Λ MeasureTheory.volume := h0
      _ = (2 : ℝ) ^ d * ((1 : ℝ) / N) := by rw [hfinrank, hcov]
  have hfinrank : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  obtain ⟨a_raw, ha_li_raw, ha_prop_raw⟩ :=
    ZLattice.exists_linearIndependent_gauge_eq_successiveMin Λ hK_int
  let eFin : Fin d ≃ Fin (Module.finrank ℝ (Fin d → ℝ)) := finCongr hfinrank.symm
  let a : Fin d → (Fin d → ℝ) := fun i ↦ a_raw (eFin i)
  let lam : Fin d → ℝ := fun i ↦ ZLattice.successiveMin Λ K (eFin i)
  have ha_li : LinearIndependent ℝ a := ha_li_raw.comp eFin eFin.injective
  have ha_mem : ∀ i : Fin d, a i ∈ Λ := fun i ↦ (ha_prop_raw (eFin i)).1
  have ha_gauge : ∀ i : Fin d, gauge (K : Set (Fin d → ℝ)) (a i) = lam i :=
    fun i ↦ (ha_prop_raw (eFin i)).2
  have hlam_pos : ∀ i : Fin d, 0 < lam i := fun i ↦ ZLattice.successiveMin_pos Λ hK_int (eFin i)
  have hprod_lam : (∏ i : Fin d, lam i) ≤ (4 : ℝ) ^ d / N := by
    have hprod_eq : (∏ i : Fin d, lam i) = ∏ i : Fin (Module.finrank ℝ (Fin d → ℝ)),
        ZLattice.successiveMin Λ K i :=
      Fintype.prod_equiv eFin lam (ZLattice.successiveMin Λ K) fun _ ↦ rfl
    rw [hprod_eq]
    have hhalf_pos : (0 : ℝ) < ((1 : ℝ) / 2) ^ d := by positivity
    have h4 : (2 : ℝ) ^ d * ((1 : ℝ) / N) / ((1 : ℝ) / 2) ^ d = (4 : ℝ) ^ d / N := by
      have : (4 : ℝ) ^ d = (2 : ℝ) ^ d / ((1 : ℝ) / 2) ^ d := by
        rw [← div_pow]; norm_num
      rw [this]; ring
    rw [← h4, le_div_iff₀ hhalf_pos]
    exact hmink
  let vInt : Fin d → ℤ := fun i ↦ bZ.repr ⟨a i, ha_mem i⟩ ⟨0, hd_pos⟩
  let mInt : Fin d → Fin r → ℤ := fun i j ↦ bZ.repr ⟨a i, ha_mem i⟩ ⟨j.1 + 1, by omega⟩
  have ha_sum_u : ∀ i : Fin d, a i = ∑ l : Fin d, (bZ.repr ⟨a i, ha_mem i⟩ l : ℝ) • u l := by
    intro i
    have h1 := (bZ.sum_repr ⟨a i, ha_mem i⟩).symm
    have h2 : a i = ∑ l : Fin d, bZ.repr ⟨a i, ha_mem i⟩ l • ((bZ l : Λ) : Fin d → ℝ) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val h1
    refine h2.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [hbZ_coe l, ← Int.cast_smul_eq_zsmul ℝ]
  have ha_coord0 : ∀ i : Fin d, a i ⟨0, hd_pos⟩ = (vInt i : ℝ) / N := by
    intro i
    rw [ha_sum_u i, Finset.sum_apply]
    have h0 := (Finset.insert_erase (Finset.mem_univ (⟨0, hd_pos⟩ : Fin d))).symm
    rw [h0, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hrest : ∑ l ∈ Finset.univ.erase (⟨0, hd_pos⟩ : Fin d),
        ((bZ.repr ⟨a i, ha_mem i⟩ l : ℝ) • u l) ⟨0, hd_pos⟩ = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hl0 : l.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hl).1 (Fin.ext h)
      have hlne : l ≠ ⟨0, hd_pos⟩ := (Finset.mem_erase.mp hl).1
      simp only [Pi.smul_apply, smul_eq_mul, u, hl0, hlne, ↓reduceIte, mul_zero]
    rw [hrest, add_zero]
    simp [vInt, u, div_eq_mul_inv]
  have ha_coord_succ : ∀ (i : Fin d) (j : Fin r),
      a i ⟨j.1 + 1, by omega⟩ = (ξ j : ℝ) * (vInt i : ℝ) / N + (mInt i j : ℝ) := by
    intro i j
    rw [ha_sum_u i, Finset.sum_apply]
    let k0 : Fin d := ⟨0, hd_pos⟩
    let kj : Fin d := ⟨j.1 + 1, by omega⟩
    have hne0j : k0 ≠ kj := by intro h; have := congrArg Fin.val h; simp [k0, kj] at this
    have h0 := (Finset.insert_erase (Finset.mem_univ k0)).symm
    rw [h0, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hkj_mem : kj ∈ Finset.univ.erase k0 :=
      Finset.mem_erase.mpr ⟨hne0j.symm, Finset.mem_univ _⟩
    have h1 := (Finset.insert_erase hkj_mem).symm
    rw [h1, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hrest : ∑ l ∈ (Finset.univ.erase k0).erase kj,
        ((bZ.repr ⟨a i, ha_mem i⟩ l : ℝ) • u l) kj = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hlkj : l ≠ kj := (Finset.mem_erase.mp hl).1
      have hlk0 : l ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have hl0 : l.1 ≠ 0 := fun h ↦ hlk0 (Fin.ext h)
      simp only [Pi.smul_apply, smul_eq_mul, u, hl0, hlkj, ↓reduceIte, mul_zero]
    rw [hrest, add_zero]
    have hterm0 : ((bZ.repr ⟨a i, ha_mem i⟩ k0 : ℝ) • u k0) kj =
        (ξ j : ℝ) * (vInt i : ℝ) / N := by
      simp only [Pi.smul_apply, smul_eq_mul, u, k0, kj, ↓reduceIte, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, vInt]
      ring
    have htermj : ((bZ.repr ⟨a i, ha_mem i⟩ kj : ℝ) • u kj) kj = (mInt i j : ℝ) := by
      simp only [Pi.smul_apply, smul_eq_mul, u, kj, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, mul_one, mInt]
    rw [hterm0, htermj]
  let v : Fin d → ZMod N := fun i ↦ (vInt i : ZMod N)
  let M : Fin d → ℕ := fun i ↦ ⌊1 / ((d : ℝ) * lam i)⌋₊
  have hK_abs : Absorbent ℝ (K : Set (Fin d → ℝ)) :=
    absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hK_int)
  have hw_mem_K : ∀ z : Fin d → ℤ, (∀ i, -(M i : ℤ) ≤ z i ∧ z i ≤ M i) →
      ∑ i : Fin d, z i • a i ∈ Metric.closedBall (0 : Fin d → ℝ) (1 / 4) := by
    intro z hz
    have h1 : gauge (K : Set (Fin d → ℝ)) (∑ i : Fin d, z i • a i) ≤ 1 := by
      calc gauge (K : Set (Fin d → ℝ)) (∑ i : Fin d, z i • a i)
          ≤ ∑ i : Fin d, gauge (K : Set (Fin d → ℝ)) (z i • a i) :=
            gauge_sum_le K.convex hK_abs Finset.univ fun i ↦ z i • a i
        _ = ∑ i : Fin d, |(z i : ℝ)| * lam i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hbal : Balanced ℝ (K : Set (Fin d → ℝ)) :=
              (balanced_iff_neg_mem K.convex).mpr hK_symm
            rw [← Int.cast_smul_eq_zsmul ℝ, gauge_smul hbal, Real.norm_eq_abs, ha_gauge i]
        _ ≤ ∑ _i : Fin d, (1 : ℝ) / d := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hlami : 0 < lam i := hlam_pos i
            have habs : |(z i : ℝ)| ≤ (M i : ℝ) := by
              rw [abs_le]
              exact ⟨by exact_mod_cast (hz i).1, by exact_mod_cast (hz i).2⟩
            have hMle : (M i : ℝ) ≤ 1 / ((d : ℝ) * lam i) := Nat.floor_le (by positivity)
            calc |(z i : ℝ)| * lam i ≤ (1 / ((d : ℝ) * lam i)) * lam i :=
                  mul_le_mul_of_nonneg_right (habs.trans hMle) hlami.le
              _ = 1 / d := by field_simp [hlami.ne']
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hd_real_pos.ne']
    have hmem : ∑ i : Fin d, z i • a i ∈ (K : Set (Fin d → ℝ)) := by
      rw [← K.isClosed.closure_eq]
      exact (gauge_le_one_iff_mem_closure K.convex (mem_interior_iff_mem_nhds.mp hK_int)).mp h1
    simpa [K, ConvexBody.coe_closedBall] using hmem
  have hprop : Finset.IsProperGAP (-(∑ i, (M i : ℤ) • v i)) v (fun i ↦ 2 * M i + 1) := by
    rw [Finset.isProperGAP_iff]
    intro c₁ c₂ hc₁ hc₂ heq
    let z₁ : Fin d → ℤ := fun i ↦ (c₁ i : ℤ) - (M i : ℤ)
    let z₂ : Fin d → ℤ := fun i ↦ (c₂ i : ℤ) - (M i : ℤ)
    have hz₁ : ∀ i, -(M i : ℤ) ≤ z₁ i ∧ z₁ i ≤ M i := fun i ↦ by
      have := hc₁ i; dsimp only [z₁]; omega
    have hz₂ : ∀ i, -(M i : ℤ) ≤ z₂ i ∧ z₂ i ≤ M i := fun i ↦ by
      have := hc₂ i; dsimp only [z₂]; omega
    have hw₁ := hw_mem_K z₁ hz₁
    have hw₂ := hw_mem_K z₂ hz₂
    let w : Fin d → ℝ := (∑ i, z₁ i • a i) - (∑ i, z₂ i • a i)
    have hw_eq : w = ∑ i, (z₁ i - z₂ i) • a i := by
      simp only [w, ← Finset.sum_sub_distrib, sub_smul]
    have hw_abs : ∀ k : Fin d, |w k| ≤ 1 / 2 := by
      intro k
      have h1 : |(∑ i, z₁ i • a i) k| ≤ 1 / 4 := by
        have := (pi_norm_le_iff_of_nonneg hqtr.le).mp (mem_closedBall_zero_iff.mp hw₁) k
        simpa [Real.norm_eq_abs] using this
      have h2 : |(∑ i, z₂ i • a i) k| ≤ 1 / 4 := by
        have := (pi_norm_le_iff_of_nonneg hqtr.le).mp (mem_closedBall_zero_iff.mp hw₂) k
        simpa [Real.norm_eq_abs] using this
      calc |w k| = |(∑ i, z₁ i • a i) k - (∑ i, z₂ i • a i) k| := rfl
        _ ≤ |(∑ i, z₁ i • a i) k| + |(∑ i, z₂ i • a i) k| := abs_sub _ _
        _ ≤ 1 / 4 + 1 / 4 := add_le_add h1 h2
        _ = 1 / 2 := by norm_num
    have hsum_zmod : ((∑ i : Fin d, (z₁ i - z₂ i) * vInt i : ℤ) : ZMod N) = 0 := by
      have h1 : ∑ i : Fin d, c₁ i • v i = ∑ i : Fin d, c₂ i • v i := add_left_cancel heq
      have h2 : ∑ i : Fin d, (z₁ i - z₂ i) • v i = 0 := by
        rw [← sub_eq_zero] at h1
        rw [← Finset.sum_sub_distrib] at h1
        convert h1 using 2 with i _
        have hdiff : z₁ i - z₂ i = (c₁ i : ℤ) - (c₂ i : ℤ) := by dsimp [z₁, z₂]; ring
        rw [hdiff, sub_smul, natCast_zsmul, natCast_zsmul]
      rw [Int.cast_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h2
      simp [v, zsmul_eq_mul]
    have hNdvd : (N : ℤ) ∣ ∑ i : Fin d, (z₁ i - z₂ i) * vInt i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hsum_zmod
    rcases hNdvd with ⟨q0, hq0⟩
    have hw0_eq : w ⟨0, hd_pos⟩ = (q0 : ℝ) := by
      rw [hw_eq, Finset.sum_apply]
      have hterm : ∑ i : Fin d, ((z₁ i - z₂ i) • a i) ⟨0, hd_pos⟩ =
          ((∑ i : Fin d, (z₁ i - z₂ i) * vInt i : ℤ) : ℝ) / N := by
        simp only [Pi.smul_apply, zsmul_eq_mul, ha_coord0, Int.cast_sum, Int.cast_mul,
          Finset.sum_div, mul_div_assoc]
      rw [hterm, hq0, Int.cast_mul, Int.cast_natCast]
      field_simp [hNpos.ne']
    have hq0_zero : q0 = 0 := by
      have hle := hw_abs ⟨0, hd_pos⟩
      rw [hw0_eq] at hle
      have : |(q0 : ℝ)| < 1 := lt_of_le_of_lt hle (by norm_num)
      have hz : |q0| < 1 := by exact_mod_cast this
      rw [abs_lt] at hz
      omega
    have hsum_int : ∑ i : Fin d, (z₁ i - z₂ i) * vInt i = 0 := by rw [hq0, hq0_zero, mul_zero]
    have hw_zero : w = 0 := by
      ext k
      by_cases hk0 : k.1 = 0
      · have hkeq : k = ⟨0, hd_pos⟩ := Fin.ext hk0
        rw [hkeq, hw0_eq, hq0_zero, Int.cast_zero, Pi.zero_apply]
      · let j : Fin r := ⟨k.1 - 1, by omega⟩
        have hkeq : k = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have hwk : w k = ((∑ i : Fin d, (z₁ i - z₂ i) * mInt i j : ℤ) : ℝ) := by
          rw [hkeq, hw_eq, Finset.sum_apply]
          simp only [Pi.smul_apply, zsmul_eq_mul, ha_coord_succ, mul_add, Finset.sum_add_distrib]
          have hfirst : ∑ i : Fin d, ((z₁ i - z₂ i : ℤ) : ℝ) * ((ξ j : ℝ) * (vInt i : ℝ) / N) =
              0 := by
            have hfac : ∑ i : Fin d, ((z₁ i - z₂ i : ℤ) : ℝ) * ((ξ j : ℝ) * (vInt i : ℝ) / N) =
                ((ξ j : ℝ) / N) * ((∑ i : Fin d, (z₁ i - z₂ i) * vInt i : ℤ) : ℝ) := by
              rw [Int.cast_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Int.cast_mul]; ring
            rw [hfac, hsum_int, Int.cast_zero, mul_zero]
          rw [hfirst, zero_add, Int.cast_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [Int.cast_mul]
        have hle := hw_abs k
        rw [hwk] at hle
        have hlt : |(∑ i : Fin d, (z₁ i - z₂ i) * mInt i j : ℤ)| < 1 := by
          have : |((∑ i : Fin d, (z₁ i - z₂ i) * mInt i j : ℤ) : ℝ)| < 1 :=
            lt_of_le_of_lt hle (by norm_num)
          exact_mod_cast this
        rw [abs_lt] at hlt
        have hzero_int : ∑ i : Fin d, (z₁ i - z₂ i) * mInt i j = 0 := by omega
        rw [hwk, hzero_int, Int.cast_zero, Pi.zero_apply]
    have hsumR_zero : ∑ i : Fin d, ((z₁ i - z₂ i : ℤ) : ℝ) • a i = 0 := by
      have h1 : ∑ i : Fin d, (z₁ i - z₂ i) • a i = 0 := hw_eq ▸ hw_zero
      convert h1 using 2 with i _
      exact Int.cast_smul_eq_zsmul ℝ (z₁ i - z₂ i) (a i)
    have hcoeff := (Fintype.linearIndependent_iff.mp ha_li) (fun i ↦ ((z₁ i - z₂ i : ℤ) : ℝ))
      hsumR_zero
    ext i
    have hi : ((z₁ i - z₂ i : ℤ) : ℝ) = 0 := hcoeff i
    have hiz : z₁ i = z₂ i := sub_eq_zero.mp (Int.cast_eq_zero.mp hi)
    dsimp only [z₁, z₂] at hiz
    omega
  refine ⟨v, M, hprop, ?_, ?_⟩
  · intro y hy
    rw [Finset.mem_symmGeneralizedAP_iff] at hy
    rcases hy with ⟨z, hz, rfl⟩
    rw [mem_bohrFinset_iff]
    intro ψ hψ
    let j : Fin r := eΓ.symm ⟨ψ, hψ⟩
    have hψ_eq : (eΓ j).1 = ψ := by simp [j]
    have hw := hw_mem_K z hz
    have hwk : |(∑ i : Fin d, z i • a i) ⟨j.1 + 1, by omega⟩| ≤ 1 / 4 := by
      have hnorm : ‖∑ i : Fin d, z i • a i‖ ≤ 1 / 4 := mem_closedBall_zero_iff.mp hw
      have hcoord := (pi_norm_le_iff_of_nonneg hqtr.le).mp hnorm ⟨j.1 + 1, by omega⟩
      simpa [Real.norm_eq_abs] using hcoord
    set xInt : ℤ := ∑ i : Fin d, z i * vInt i
    set mSum : ℤ := ∑ i : Fin d, z i * mInt i j
    have hy_eq : ∑ i : Fin d, z i • v i = (xInt : ZMod N) := by
      simp [xInt, v, zsmul_eq_mul]
    have hcoord : (∑ i : Fin d, z i • a i) ⟨j.1 + 1, by omega⟩ =
        ((ξ j * xInt : ℤ) : ℝ) / N + (mSum : ℝ) := by
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, zsmul_eq_mul, ha_coord_succ, mul_add, Finset.sum_add_distrib]
      congr 1
      · simp only [xInt, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      · simp only [mSum, Int.cast_sum, Int.cast_mul]
    rw [hy_eq, ← hψ_eq, hξ j xInt]
    set t : ℝ := ((ξ j * xInt : ℤ) : ℝ) / N + (mSum : ℝ)
    have ht : |t| ≤ 1 / 4 := hcoord ▸ hwk
    have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * ((ξ j * xInt : ℤ) : ℝ) / N) =
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
      symm
      have hdiff : 2 * Real.pi * Complex.I * (t : ℂ) =
          2 * Real.pi * Complex.I * ((ξ j * xInt : ℤ) : ℝ) / N +
            (mSum : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [t]; push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp_eq]
    exact norm_exp_sub_one_le_sqrt_two ht
  · have hcard : (#(Finset.symmGeneralizedAP v M) : ℝ) = ∏ i : Fin d, (2 * (M i : ℝ) + 1) := by
      rw [Finset.symmGeneralizedAP_def, Finset.card_generalizedAP_eq_prod_of_isProperGAP hprop,
        Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
    rw [hcard]
    have hprod_pos : 0 < ∏ i : Fin d, lam i := Finset.prod_pos fun i _ ↦ hlam_pos i
    have hdiv_le : (N : ℝ) / (4 : ℝ) ^ d ≤ 1 / ∏ i : Fin d, lam i := by
      rw [div_le_div_iff₀ (by positivity) hprod_pos, one_mul, mul_comm]
      exact (le_div_iff₀ hNpos).mp hprod_lam
    calc (N : ℝ) / (4 * (d : ℝ)) ^ d
        = (1 / (d : ℝ) ^ d) * ((N : ℝ) / (4 : ℝ) ^ d) := by rw [mul_pow]; ring
      _ ≤ (1 / (d : ℝ) ^ d) * (1 / ∏ i : Fin d, lam i) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = ∏ i : Fin d, (1 / ((d : ℝ) * lam i)) := by
          rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_mul_distrib,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring
      _ ≤ ∏ i : Fin d, (2 * (M i : ℝ) + 1) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
          · have := hlam_pos i; positivity
          · have hlt : 1 / ((d : ℝ) * lam i) < (M i : ℝ) + 1 := Nat.lt_floor_add_one _
            linarith [show (0 : ℝ) ≤ (M i : ℝ) by positivity]

end BohrToGAP

end AddChar

