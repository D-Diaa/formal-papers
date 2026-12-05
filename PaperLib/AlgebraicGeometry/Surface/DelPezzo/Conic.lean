module

public import PaperLib.AlgebraicGeometry.Surface.RealDelPezzo
public import Mathlib.Data.Sym.Sym2

import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Int.MulPred

/-!
# Del Pezzo Conic Bundle Classes, $15$-Type Enumeration, Reducible Fibers, and Pencil Uniqueness

A conic bundle class in the del Pezzo hyperbolic lattice
$\mathbb{I}_{1, r} = \mathbb{Z} \times (\mathrm{Fin}\,r \to \mathbb{Z})$ is an isotropic vector
$C \in \mathbb{I}_{1, r}$ with $B_r(C, C) = 0$ and anticanonical degree $B_r(C, -K_r) = 2$.
For $0 \le r \le 8$, Cauchy--Schwarz bounds restrict $C = (d, a)$ to $1 \le d \le 11$
($1 \le d \le 5$ for $r \le 7$), partitioning the conic bundle set $\mathcal{C}(r)$ into the $15$
classical Manin--Dolgachev multiplicity types with exact cardinalities
$0, 1, 2, 3, 5, 10, 27, 126, 2160$.

This module establishes the general del Pezzo conic-class theory on top of
`PaperLib.AlgebraicGeometry.Surface.RealDelPezzo` and
`PaperLib.AlgebraicGeometry.Surface.DelPezzo.Classification`:

1. **Conic set, coordinate sums, and sharp degree bounds**: `delPezzoConicSet`,
   `sum_and_sum_sq_of_isDelPezzoConicClass`, `quadratic_le_zero_of_isDelPezzoConicClass`,
   `degree_bounds_of_isDelPezzoConicClass` ($1 \le d \le 11$ for $r \le 8$),
   `degree_bounds_of_isDelPezzoConicClass_of_le_seven` ($1 \le d \le 5$ for $r \le 7$), and the
   degree-$1$ classification `eq_hyperplane_sub_exceptional_of_isDelPezzoConicClass`.
2. **Disjoint two-level slice enumeration and exact counts**: `delPezzoBiSupportSlice`,
   `delPezzoConicFinset` ($0 \le r \le 8$), `coe_delPezzoConicFinset`, `finite_delPezzoConicSet`,
   `card_delPezzoConicFinset`, `ncard_delPezzoConicSet_eq`, `ncard_delPezzoConicSet_table`, and
   non-vacuity witnesses (`isEmpty_delPezzoConicSet_zero`, `nontrivial_delPezzoConicSet`).
3. **Reducible fiber pairing criterion and standard-pencil decompositions**:
   `isDelPezzoMinusOne_sub_iff_of_isDelPezzoConicClass`,
   `delPezzoForm_left_sub_eq_one_of_isDelPezzoConicClass`, `standardConicDecomp`, mutual
   orthogonality of distinct fibers `delPezzoForm_eq_zero_of_mem_standardConicDecomp`, and the
   exact $r - 1$ classification of unordered $(-1)$-curve decompositions of $H_r - E_{r, 0}$.
4. **Exceptional $(r - 2)$-tuple pencil uniqueness**:
   `isDelPezzoConicClass_standard_exceptional_iff`, proving uniformly for all $r \ge 2$ that
   $H_r - E_{r, 0}$ and $H_r - E_{r, 1}$ are the sole conic classes orthogonal to
   $E_{r, 2}, \dots, E_{r, r - 1}$.

## Main declarations

* `AlgebraicGeometry.delPezzoConicSet`, `AlgebraicGeometry.delPezzoBiSupportSlice`,
  `AlgebraicGeometry.delPezzoConicFinset`, `AlgebraicGeometry.standardConicDecomp`.
* `AlgebraicGeometry.sum_and_sum_sq_of_isDelPezzoConicClass`,
  `AlgebraicGeometry.quadratic_le_zero_of_isDelPezzoConicClass`,
  `AlgebraicGeometry.degree_bounds_of_isDelPezzoConicClass`,
  `AlgebraicGeometry.degree_bounds_of_isDelPezzoConicClass_of_le_seven`,
  `AlgebraicGeometry.eq_hyperplane_sub_exceptional_of_isDelPezzoConicClass`.
* `AlgebraicGeometry.coe_delPezzoConicFinset`, `AlgebraicGeometry.mem_delPezzoConicFinset_iff`,
  `AlgebraicGeometry.finite_delPezzoConicSet`, `AlgebraicGeometry.card_delPezzoConicFinset`,
  `AlgebraicGeometry.ncard_delPezzoConicSet_eq`, `AlgebraicGeometry.ncard_delPezzoConicSet_table`,
  `AlgebraicGeometry.isEmpty_delPezzoConicSet_zero`,
  `AlgebraicGeometry.nontrivial_delPezzoConicSet`.
* `AlgebraicGeometry.isDelPezzoMinusOne_sub_iff_of_isDelPezzoConicClass`,
  `AlgebraicGeometry.delPezzoForm_left_sub_eq_one_of_isDelPezzoConicClass`,
  `AlgebraicGeometry.isDelPezzoMinusOne_of_mem_standardConicDecomp`,
  `AlgebraicGeometry.delPezzoForm_eq_zero_of_mem_standardConicDecomp`,
  `AlgebraicGeometry.mem_standardConicDecomp_iff_of_sum_eq`,
  `AlgebraicGeometry.ncard_standardConicDecomp_set_eq`,
  `AlgebraicGeometry.isDelPezzoConicClass_standard_exceptional_iff`.
-/

@[expose] public section

namespace AlgebraicGeometry

/-! ### 1. Conic bundle set, coordinate sums, and degree bounds -/

section ConicSetAndBounds

/-- The set $\mathcal{C}(r)$ of conic bundle classes in $\mathbb{I}_{1, r}$. -/
def delPezzoConicSet (r : ℕ) : Set (ℤ × (Fin r → ℤ)) := {C | IsDelPezzoConicClass r C}

/-- Definitional unfolding of `delPezzoConicSet r`. -/
theorem delPezzoConicSet_def (r : ℕ) :
    delPezzoConicSet r = {C | IsDelPezzoConicClass r C} := rfl

/-- Membership criterion for `delPezzoConicSet r`. -/
@[simp, grind =] theorem mem_delPezzoConicSet_iff {r : ℕ} {C : ℤ × (Fin r → ℤ)} :
    C ∈ delPezzoConicSet r ↔ IsDelPezzoConicClass r C := Iff.rfl

/-- Coordinate sums $\sum_i a(i) = 2 - 3 d$ and $\sum_i a(i)^2 = d^2$ for a conic bundle class
$(d, a) \in \mathcal{C}(r)$. -/
theorem sum_and_sum_sq_of_isDelPezzoConicClass {r : ℕ} {d : ℤ} {a : Fin r → ℤ}
    (hC : IsDelPezzoConicClass r (d, a)) :
    (∑ i : Fin r, a i = 2 - 3 * d) ∧ (∑ i : Fin r, a i ^ 2 = d ^ 2) := by
  have hcan := hC.map_canonical
  have hself := hC.1
  simp only [delPezzoForm_apply, delPezzoCanonical_fst, delPezzoCanonical_snd_apply, one_mul,
    ← sq] at hcan hself
  exact ⟨by omega, by omega⟩

/-- Quadratic Cauchy--Schwarz inequality $(9 - r) d^2 - 12 d + 4 \le 0$ for
$(d, a) \in \mathcal{C}(r)$. -/
theorem quadratic_le_zero_of_isDelPezzoConicClass {r : ℕ} {d : ℤ} {a : Fin r → ℤ}
    (hC : IsDelPezzoConicClass r (d, a)) :
    (9 - (r : ℤ)) * d ^ 2 - 12 * d + 4 ≤ 0 := by
  obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoConicClass hC
  have hcs := sq_sum_le_card_mul_sum_sq a
  rw [hs1, hs2] at hcs
  linarith

/-- For $r \le 8$, every conic bundle class $(d, a) \in \mathcal{C}(r)$ satisfies
$1 \le d \le 11$. -/
theorem degree_bounds_of_isDelPezzoConicClass {r : ℕ} (hr : r ≤ 8) {d : ℤ} {a : Fin r → ℤ}
    (hC : IsDelPezzoConicClass r (d, a)) : 1 ≤ d ∧ d ≤ 11 := by
  have hq := quadratic_le_zero_of_isDelPezzoConicClass hC
  have hr8 : (r : ℤ) ≤ 8 := by exact_mod_cast hr
  have hbase : d ^ 2 - 12 * d + 4 ≤ 0 := by
    linarith [mul_nonneg (show 0 ≤ 8 - (r : ℤ) by omega) (sq_nonneg d)]
  exact ⟨by nlinarith, by nlinarith⟩

/-- For $r \le 7$, every conic bundle class $(d, a) \in \mathcal{C}(r)$ satisfies
$1 \le d \le 5$. -/
theorem degree_bounds_of_isDelPezzoConicClass_of_le_seven {r : ℕ} (hr : r ≤ 7) {d : ℤ}
    {a : Fin r → ℤ} (hC : IsDelPezzoConicClass r (d, a)) : 1 ≤ d ∧ d ≤ 5 := by
  have hq := quadratic_le_zero_of_isDelPezzoConicClass hC
  have hr7 : (r : ℤ) ≤ 7 := by exact_mod_cast hr
  have hbase : 2 * d ^ 2 - 12 * d + 4 ≤ 0 := by
    linarith [mul_nonneg (show 0 ≤ 7 - (r : ℤ) by omega) (sq_nonneg d)]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma zero_le_mul_add_one (z : ℤ) : 0 ≤ z * (z + 1) := by
  simpa using Int.zero_le_mul_sub_units (-1) z

private lemma mul_add_one_eq_zero_iff (z : ℤ) : z * (z + 1) = 0 ↔ z = 0 ∨ z = -1 := by
  rw [mul_eq_zero]; omega

private lemma sum_shift_mul_add_one {r : ℕ} {a : Fin r → ℤ} (c : ℤ) :
    ∑ i : Fin r, (a i + c) * (a i + c + 1) =
      (∑ i : Fin r, a i ^ 2) + (2 * c + 1) * (∑ i : Fin r, a i) +
        (r : ℤ) * (c ^ 2 + c) := by
  simp only [show ∀ i : Fin r, (a i + c) * (a i + c + 1) =
      a i ^ 2 + (2 * c + 1) * a i + (c ^ 2 + c) by intro i; ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- Every degree-$1$ conic bundle class in $\mathbb{I}_{1, r}$ has the form $H_r - E_{r, i}$
for some $i \in \mathrm{Fin}\,r$. -/
theorem eq_hyperplane_sub_exceptional_of_isDelPezzoConicClass {r : ℕ} {d : ℤ}
    {a : Fin r → ℤ} (hC : IsDelPezzoConicClass r (d, a)) (hd : d = 1) :
    ∃ i : Fin r, (d, a) = delPezzoHyperplane r - delPezzoExceptional r i := by
  subst hd
  obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoConicClass hC
  have hsum0 : ∑ i : Fin r, a i * (a i + 1) = 0 := by
    simpa [hs1, hs2] using sum_shift_mul_add_one (a := a) 0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ zero_le_mul_add_one (a i)).mp hsum0
  obtain ⟨i, hi_ne⟩ : ∃ i : Fin r, a i ≠ 0 := by
    by_contra! h0; have := Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ h0 i; omega
  have hai : a i = -1 := by
    rcases (mul_add_one_eq_zero_iff (a i)).mp (hall i (Finset.mem_univ i)) with h0 | h1 <;>
      [exact (hi_ne h0).elim; exact h1]
  have hrest0 : ∑ j ∈ Finset.univ.erase i, a j ^ 2 = 0 := by
    have hrest : ∑ j ∈ Finset.univ.erase i, a j ^ 2 + a i ^ 2 = 1 := by
      simpa [Finset.sum_erase_add _ _ (Finset.mem_univ i)] using hs2
    rw [hai] at hrest; omega
  have hall_rest := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (a j)).mp hrest0
  refine ⟨i, Prod.ext (by simp) (funext fun j ↦ ?_)⟩
  by_cases hji : j = i
  · subst hji; simp [hai]
  · have hj0 : a j = 0 := sq_eq_zero_iff.mp
      (hall_rest j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
    simp [hj0, hji]

end ConicSetAndBounds

/-! ### 2. Two-level slice enumeration and exact conic counts for $0 \le r \le 8$ -/

section EnumerationAndCounts

/-- Two-level powerset-slice finset of classes
$(d, c + \varepsilon_1 \mathbf{1}_s + \varepsilon_2 \mathbf{1}_t)$ where
$s, t \subseteq \mathrm{Fin}\,r$ are disjoint with $|s| = k_1$ and $|t| = k_2$. -/
def delPezzoBiSupportSlice (r k₁ k₂ : ℕ) (d c ε₁ ε₂ : ℤ) :
    Finset (ℤ × (Fin r → ℤ)) :=
  ((Finset.univ : Finset (Fin r)).powersetCard k₁).biUnion fun s ↦
    ((Finset.univ \ s).powersetCard k₂).image fun t ↦
      (d, fun i ↦ c + (if i ∈ s then ε₁ else 0) + if i ∈ t then ε₂ else 0)

/-- Definitional unfolding of `delPezzoBiSupportSlice`. -/
theorem delPezzoBiSupportSlice_def (r k₁ k₂ : ℕ) (d c ε₁ ε₂ : ℤ) :
    delPezzoBiSupportSlice r k₁ k₂ d c ε₁ ε₂ =
      ((Finset.univ : Finset (Fin r)).powersetCard k₁).biUnion fun s ↦
        ((Finset.univ \ s).powersetCard k₂).image fun t ↦
          (d, fun i ↦ c + (if i ∈ s then ε₁ else 0) + if i ∈ t then ε₂ else 0) := rfl

private lemma mem_delPezzoSupportSlice_iff {r k : ℕ} {d c ε : ℤ} {v : ℤ × (Fin r → ℤ)} :
    v ∈ delPezzoSupportSlice r k d c ε ↔
      ∃ s ∈ (Finset.univ : Finset (Fin r)).powersetCard k,
        v = (d, fun i ↦ c + if i ∈ s then ε else 0) := by
  change v ∈ ((Finset.univ : Finset (Fin r)).powersetCard k).image
    (fun s ↦ (d, fun i ↦ c + if i ∈ s then ε else 0)) ↔ _
  simp only [Finset.mem_image, eq_comm]

private lemma mem_delPezzoPointedSlice_iff {r k : ℕ} {d ε : ℤ} {v : ℤ × (Fin r → ℤ)} :
    v ∈ delPezzoPointedSlice r k d ε ↔
      ∃ s ∈ (Finset.univ : Finset (Fin r)).powersetCard k,
        ∃ j ∈ s, v = (d, fun i ↦ (if i ∈ s then ε else 0) + if i = j then ε else 0) := by
  change v ∈ ((Finset.univ : Finset (Fin r)).powersetCard k).biUnion (fun s ↦
    s.image fun j ↦ (d, fun i ↦ (if i ∈ s then ε else 0) + if i = j then ε else 0)) ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_image, eq_comm]

private lemma exists_erase_eq_two_of_sum_eq_two {r : ℕ} {b : Fin r → ℤ}
    (hsum2 : ∑ i : Fin r, b i * (b i + 1) = 2) :
    ∃ j : Fin r, (b j = 1 ∨ b j = -2) ∧
      ∀ i ∈ Finset.univ.erase j, b i = 0 ∨ b i = -1 := by
  obtain ⟨j, hjne⟩ : ∃ j : Fin r, b j * (b j + 1) ≠ 0 := by
    by_contra! hall0; have := Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ hall0 i; omega
  have hj2 : 2 ≤ b j * (b j + 1) := by
    rcases le_or_gt (b j) (-2) with hz | hz; · nlinarith
    · have : b j ≠ 0 ∧ b j ≠ -1 := ⟨fun h ↦ hjne (by simp [h]), fun h ↦ hjne (by simp [h])⟩
      have : 1 ≤ b j := by omega
      nlinarith
  have hrest : ∑ i ∈ Finset.univ.erase j, b i * (b i + 1) + b j * (b j + 1) = 2 := by
    simpa [Finset.sum_erase_add _ _ (Finset.mem_univ j)] using hsum2
  have hrest_nn : 0 ≤ ∑ i ∈ Finset.univ.erase j, b i * (b i + 1) :=
    Finset.sum_nonneg fun i _ ↦ zero_le_mul_add_one (b i)
  have hjeq2 : b j * (b j + 1) = 2 := by omega
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    zero_le_mul_add_one (b i)).mp (by omega : ∑ i ∈ Finset.univ.erase j, b i * (b i + 1) = 0)
  have hfac : (b j - 1) * (b j + 2) = 0 := by linear_combination hjeq2
  exact ⟨j, by rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega,
    fun i hi ↦ (mul_add_one_eq_zero_iff (b i)).mp (hall i hi)⟩

private lemma zero_one_neg_one_of_sum_sq_eq_four {r : ℕ} {b : Fin r → ℤ}
    (hs1 : ∑ i : Fin r, b i = 0) (hs2 : ∑ i : Fin r, b i ^ 2 = 4) :
    ∀ i : Fin r, b i = 0 ∨ b i = 1 ∨ b i = -1 := by
  intro i; by_contra! hne
  have hge4 : 4 ≤ b i ^ 2 := by
    rcases le_or_gt (b i) (-2) with h | h; · nlinarith
    · have : 2 ≤ b i := by omega
      nlinarith
  have hrest : ∑ j ∈ Finset.univ.erase i, b j ^ 2 + b i ^ 2 = 4 := by
    simpa [Finset.sum_erase_add _ _ (Finset.mem_univ i)] using hs2
  have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, b j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (b j)
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (b j)).mp
    (by omega : ∑ j ∈ Finset.univ.erase i, b j ^ 2 = 0)
  have hsum : ∑ j : Fin r, b j = b i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Finset.sum_eq_zero fun j hj ↦ sq_eq_zero_iff.mp (hall0 j hj), add_zero]
  omega

private lemma mem_supportSlice_of_sum {r k : ℕ} {d c ε : ℤ} (hε : ε = -1 ∨ ε = 1)
    {a : Fin r → ℤ}
    (hs1 : ε * (∑ i : Fin r, a i + (r : ℤ) * c) = (k : ℤ))
    (hs2 : ∑ i : Fin r, a i ^ 2 + 2 * c * (∑ i : Fin r, a i) + (r : ℤ) * c ^ 2 = (k : ℤ)) :
    (d, a) ∈ delPezzoSupportSlice r k d (-c) ε := by
  let b : Fin r → ℤ := fun i ↦ -ε * (a i + c)
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  have hb1 : ∑ i : Fin r, b i = -(k : ℤ) := by
    rw [show ∑ i : Fin r, b i = -ε * (∑ i : Fin r, a i + (r : ℤ) * c) by
      simp only [b, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]]; linear_combination -hs1
  have hb2 : ∑ i : Fin r, b i ^ 2 = (k : ℤ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ show b i ^ 2 = a i ^ 2 + 2 * c * a i + c ^ 2 by
      dsimp [b]; linear_combination (a i + c) ^ 2 * hε2, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, hs2]
  have hsum0 : ∑ i : Fin r, b i * (b i + 1) = 0 := by
    have := sum_shift_mul_add_one (a := b) 0; simp only [add_zero, hb1, hb2] at this; omega
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ zero_le_mul_add_one (b i)).mp hsum0
  let s : Finset (Fin r) := Finset.univ.filter fun i ↦ b i = -1
  have hb_eq : ∀ i : Fin r, b i = if i ∈ s then -1 else 0 := fun i ↦ by
    rcases (mul_add_one_eq_zero_iff (b i)).mp (hall i (Finset.mem_univ i)) with h0 | hm1 <;>
      simp [s, *]
  have hcard : s.card = k := by
    have : ∑ i : Fin r, b i = -(s.card : ℤ) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hb_eq i]; simp
    omega
  refine mem_delPezzoSupportSlice_iff.mpr ⟨s,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hcard⟩, Prod.ext rfl (funext fun i ↦ ?_)⟩
  have hi := hb_eq i; dsimp [b] at hi
  rcases hε with rfl | rfl <;> (by_cases his : i ∈ s <;> simp [his] at hi ⊢ <;> omega)

private lemma mem_pointedSlice_of_sum_conic {r k : ℕ} (hr : r ≤ k + 3) {d : ℤ}
    {a : Fin r → ℤ} (hs1 : ∑ i : Fin r, a i = -((k : ℤ) + 2))
    (hs2 : ∑ i : Fin r, a i ^ 2 = (k : ℤ) + 4) :
    (d, a) ∈ delPezzoPointedSlice r (k + 1) d (-1) := by
  have hsum2 : ∑ i : Fin r, a i * (a i + 1) = 2 := by
    have := sum_shift_mul_add_one (a := a) 0; simp only [add_zero, hs1, hs2] at this; omega
  obtain ⟨j, haj_cases, hall_erase⟩ := exists_erase_eq_two_of_sum_eq_two hsum2
  have hrest_sum : ∑ i ∈ Finset.univ.erase j, a i + a j = -((k : ℤ) + 2) := by
    simpa [Finset.sum_erase_add _ _ (Finset.mem_univ j)] using hs1
  rcases haj_cases with haj1 | hajm2
  · exfalso
    have hlb : -(((Finset.univ.erase j).card : ℤ)) ≤ ∑ i ∈ Finset.univ.erase j, a i := by
      simpa using Finset.sum_le_sum fun i (hi : i ∈ Finset.univ.erase j) ↦
        show (-1 : ℤ) ≤ a i by rcases hall_erase i hi with h0 | hm1 <;> omega
    have hce : (Finset.univ.erase j).card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    have := Nat.succ_le_of_lt (Fin.pos j); omega
  · let s : Finset (Fin r) := insert j (Finset.univ.filter fun i ↦ a i = -1)
    have hjs : j ∈ s := Finset.mem_insert_self j _
    have ha_eq : ∀ i : Fin r,
        a i = (if i ∈ s then -1 else 0) + if i = j then -1 else 0 := fun i ↦ by
      by_cases hij : i = j; · subst hij; simp [hjs, hajm2]
      · rcases hall_erase i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) with h0 | hm1 <;>
          simp [s, *]
    have hcard : s.card = k + 1 := by
      have : ∑ i : Fin r, a i = -((s.card : ℤ) + 1) := by
        rw [Finset.sum_congr rfl fun i _ ↦ ha_eq i, Finset.sum_add_distrib]; simp; omega
      omega
    exact mem_delPezzoPointedSlice_iff.mpr
      ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hcard⟩,
        j, hjs, Prod.ext rfl (funext fun i ↦ ha_eq i)⟩

private lemma mem_biSupportSlice_of_indicator {r k₁ k₂ : ℕ} {d c ε₁ ε₂ : ℤ}
    {a : Fin r → ℤ} {s t : Finset (Fin r)} (hd : Disjoint s t)
    (hs : s.card = k₁) (ht : t.card = k₂)
    (ha : ∀ i : Fin r, a i = c + (if i ∈ s then ε₁ else 0) + if i ∈ t then ε₂ else 0) :
    (d, a) ∈ delPezzoBiSupportSlice r k₁ k₂ d c ε₁ ε₂ := by
  rw [delPezzoBiSupportSlice_def]
  refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩,
    Finset.mem_image.mpr ⟨t, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_sdiff.mpr ⟨Finset.subset_univ t, hd.symm⟩, ht⟩,
      Prod.ext rfl (funext fun i ↦ (ha i).symm)⟩⟩

private lemma shift_partition_of_sum_eq_zero {r : ℕ} {a : Fin r → ℤ} (c : ℤ)
    (hsum0 : ∑ i : Fin r, (a i + c) * (a i + c + 1) = 0) :
    ∃ s t : Finset (Fin r),
      Disjoint s t ∧ s ∪ t = Finset.univ ∧ s.card + t.card = r ∧
        (∀ i ∈ s, a i = -c - 1) ∧ (∀ i ∈ t, a i = -c) ∧
        ∑ i : Fin r, a i = -(c + 1) * (s.card : ℤ) - c * (t.card : ℤ) := by
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    zero_le_mul_add_one (a i + c)).mp hsum0
  let s := Finset.univ.filter fun i : Fin r ↦ a i = -c - 1
  let t := Finset.univ.filter fun i : Fin r ↦ a i = -c
  have hst : Disjoint s t := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [s, t, Finset.mem_filter] at h1 h2; omega
  have hunion : s ∪ t = Finset.univ := by
    ext i
    simp only [s, t, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases (mul_add_one_eq_zero_iff (a i + c)).mp (hall i (Finset.mem_univ i)) with h0 | hm1
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have hcard : s.card + t.card = r := by
    rw [← Finset.card_union_of_disjoint hst, hunion, Finset.card_fin]
  have hsum : ∑ i : Fin r, a i = -(c + 1) * (s.card : ℤ) - c * (t.card : ℤ) := by
    rw [← hunion, Finset.sum_union hst,
      Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2,
      Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2]; simp; ring
  exact ⟨s, t, hst, hunion, hcard, fun _ hi ↦ (Finset.mem_filter.mp hi).2,
    fun _ hi ↦ (Finset.mem_filter.mp hi).2, hsum⟩

private lemma erase_partition_of_sum_eq_two {r : ℕ} {a : Fin r → ℤ} (c : ℤ)
    (hsum2 : ∑ i : Fin r, (a i + c) * (a i + c + 1) = 2) :
    ∃ j : Fin r, ∃ s t : Finset (Fin r),
      j ∉ s ∧ j ∉ t ∧ Disjoint s t ∧ s ∪ t = Finset.univ.erase j ∧
        s.card + t.card = r - 1 ∧
        (a j = 1 - c ∨ a j = -c - 2) ∧
        (∀ i ∈ s, a i = -c - 1) ∧ (∀ i ∈ t, a i = -c) ∧
        ∑ i : Fin r, a i = a j - (c + 1) * (s.card : ℤ) - c * (t.card : ℤ) := by
  obtain ⟨j, hj, hall⟩ := exists_erase_eq_two_of_sum_eq_two (b := fun i ↦ a i + c) hsum2
  let s := (Finset.univ.erase j).filter fun i ↦ a i = -c - 1
  let t := (Finset.univ.erase j).filter fun i ↦ a i = -c
  have hst : Disjoint s t := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [s, t, Finset.mem_filter] at h1 h2; omega
  have hunion : s ∪ t = Finset.univ.erase j := by
    ext i; simp only [s, t, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ by
      rcases hall i hi with h0 | hm1
      · exact Or.inr ⟨hi, by omega⟩
      · exact Or.inl ⟨hi, by omega⟩⟩
  have hc : s.card + t.card = r - 1 := by
    rw [← Finset.card_union_of_disjoint hst, hunion, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_fin]
  have hsum : ∑ i : Fin r, a i = a j - (c + 1) * (s.card : ℤ) - c * (t.card : ℤ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← hunion, Finset.sum_union hst,
      Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2,
      Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2]; simp; ring
  exact ⟨j, s, t, by simp [s], by simp [t], hst, hunion, hc,
    by rcases hj with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)],
    fun _ hi ↦ (Finset.mem_filter.mp hi).2, fun _ hi ↦ (Finset.mem_filter.mp hi).2, hsum⟩

private lemma pairings_of_mem_supportSlice {r k : ℕ} {d c ε : ℤ} {v : ℤ × (Fin r → ℤ)}
    (hv : v ∈ delPezzoSupportSlice r k d c ε) :
    v.1 = d ∧
      delPezzoForm r v v = d ^ 2 - (r : ℤ) * c ^ 2 - (k : ℤ) * (2 * c * ε + ε ^ 2) ∧
      delPezzoForm r (delPezzoCanonical r) v = -3 * d - (r : ℤ) * c - (k : ℤ) * ε ∧
      ∀ i : Fin r, v.2 i = c ∨ v.2 i = c + ε := by
  rcases mem_delPezzoSupportSlice_iff.mp hv with ⟨s, hs, rfl⟩
  have hsc := (Finset.mem_powersetCard.mp hs).2
  have hterm : ∀ i : Fin r, (c + if i ∈ s then ε else 0) * (c + if i ∈ s then ε else 0) =
      c ^ 2 + if i ∈ s then 2 * c * ε + ε ^ 2 else 0 := fun _ ↦ by split_ifs <;> ring
  refine ⟨rfl, by simp only [delPezzoForm_apply, Finset.sum_congr rfl fun i _ ↦ hterm i,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.sum_ite_mem,
    Finset.univ_inter, hsc]; ring,
    by simp only [delPezzoForm_apply, delPezzoCanonical_fst, delPezzoCanonical_snd_apply, one_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.sum_ite_mem,
      Finset.univ_inter, hsc]; ring,
    fun i ↦ by by_cases his : i ∈ s <;> simp [his]⟩

private lemma pairings_of_mem_pointedSlice {r k : ℕ} {d ε : ℤ} {v : ℤ × (Fin r → ℤ)}
    (hv : v ∈ delPezzoPointedSlice r k d ε) :
    v.1 = d ∧ delPezzoForm r v v = d ^ 2 - ((k : ℤ) + 3) * ε ^ 2 ∧
      delPezzoForm r (delPezzoCanonical r) v = -3 * d - ((k : ℤ) + 1) * ε := by
  rcases mem_delPezzoPointedSlice_iff.mp hv with ⟨s, hs, j, hjs, rfl⟩
  have hsc := (Finset.mem_powersetCard.mp hs).2
  have hterm : ∀ i : Fin r, ((if i ∈ s then ε else 0) + if i = j then ε else 0) *
      ((if i ∈ s then ε else 0) + if i = j then ε else 0) =
      (if i ∈ s then ε ^ 2 else 0) + if i = j then 3 * ε ^ 2 else 0 := fun i ↦ by
    by_cases hij : i = j; · subst hij; simp [hjs]; ring
    · by_cases his : i ∈ s <;> simp [hij, his]; ring
  exact ⟨rfl, by simp only [delPezzoForm_apply, Finset.sum_congr rfl fun i _ ↦ hterm i,
    Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hsc,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring,
    by simp only [delPezzoForm_apply, delPezzoCanonical_fst, delPezzoCanonical_snd_apply, one_mul,
      Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hsc,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring⟩

private lemma pairings_of_mem_biSupportSlice {r k₁ k₂ : ℕ} {d c ε₁ ε₂ : ℤ}
    {v : ℤ × (Fin r → ℤ)} (hv : v ∈ delPezzoBiSupportSlice r k₁ k₂ d c ε₁ ε₂) :
    v.1 = d ∧
      delPezzoForm r v v = d ^ 2 - (r : ℤ) * c ^ 2 -
        (k₁ : ℤ) * (2 * c * ε₁ + ε₁ ^ 2) - (k₂ : ℤ) * (2 * c * ε₂ + ε₂ ^ 2) ∧
      delPezzoForm r (delPezzoCanonical r) v =
        -3 * d - (r : ℤ) * c - (k₁ : ℤ) * ε₁ - (k₂ : ℤ) * ε₂ ∧
      (∀ i : Fin r, v.2 i = c ∨ v.2 i = c + ε₁ ∨ v.2 i = c + ε₂) ∧
      (0 < k₁ → ∃ i : Fin r, v.2 i = c + ε₁) := by
  rw [delPezzoBiSupportSlice_def] at hv
  rcases Finset.mem_biUnion.mp hv with ⟨s, hs, ht_img⟩
  rcases Finset.mem_image.mp ht_img with ⟨t, ht, rfl⟩
  have hsc := (Finset.mem_powersetCard.mp hs).2
  have htc := (Finset.mem_powersetCard.mp ht).2
  have hst : Disjoint s t := (Finset.subset_sdiff.mp (Finset.mem_powersetCard.mp ht).1).2.symm
  have hterm : ∀ i : Fin r,
      (c + (if i ∈ s then ε₁ else 0) + if i ∈ t then ε₂ else 0) *
        (c + (if i ∈ s then ε₁ else 0) + if i ∈ t then ε₂ else 0) =
      c ^ 2 + (if i ∈ s then 2 * c * ε₁ + ε₁ ^ 2 else 0) +
        if i ∈ t then 2 * c * ε₂ + ε₂ ^ 2 else 0 := fun i ↦ by
    by_cases his : i ∈ s
    · have hit : i ∉ t := Finset.disjoint_left.mp hst his
      simp [his, hit]; ring
    · by_cases hit : i ∈ t <;> simp [his, hit] <;> ring
  refine ⟨rfl, by simp only [delPezzoForm_apply, Finset.sum_congr rfl fun i _ ↦ hterm i,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.sum_ite_mem,
    Finset.univ_inter, hsc, htc]; ring,
    by simp only [delPezzoForm_apply, delPezzoCanonical_fst, delPezzoCanonical_snd_apply, one_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.sum_ite_mem,
      Finset.univ_inter, hsc, htc]; ring,
    fun i ↦ by
      by_cases his : i ∈ s
      · have hit : i ∉ t := Finset.disjoint_left.mp hst his
        simp [his, hit]
      · by_cases hit : i ∈ t <;> simp [his, hit],
    fun hk₁ ↦ by
      obtain ⟨i, his⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      have hit : i ∉ t := Finset.disjoint_left.mp hst his
      exact ⟨i, by simp [his, hit]⟩⟩

private def conicSliceGate8 {r : ℕ} (t : Finset (ℤ × (Fin r → ℤ))) :
    Finset (ℤ × (Fin r → ℤ)) :=
  ((Finset.univ : Finset (Fin r)).powersetCard 8).biUnion fun _ ↦ t

private lemma conicSliceGate8_def {r : ℕ} (t : Finset (ℤ × (Fin r → ℤ))) :
    conicSliceGate8 t =
      ((Finset.univ : Finset (Fin r)).powersetCard 8).biUnion fun _ ↦ t := rfl

private lemma card_conicSliceGate8 {r : ℕ} (hr : r ≤ 8) (t : Finset (ℤ × (Fin r → ℤ))) :
    (conicSliceGate8 t).card = r.choose 8 * t.card := by
  rcases lt_or_eq_of_le hr with hlt | rfl
  · simp [conicSliceGate8, Finset.powersetCard_eq_empty.mpr (by simp [hlt] :
      (Finset.univ : Finset (Fin r)).card < 8), Nat.choose_eq_zero_of_lt hlt]
  · have hp8 : ((Finset.univ : Finset (Fin 8)).powersetCard 8) = {Finset.univ} := by
      ext s; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hs ↦ Finset.eq_univ_of_card s (by simpa using hs),
        fun hs ↦ by subst hs; simp⟩
    simp [conicSliceGate8, hp8]

private lemma r_eq_eight_of_mem_conicSliceGate8 {r : ℕ} (hr : r ≤ 8)
    {t : Finset (ℤ × (Fin r → ℤ))} {v : ℤ × (Fin r → ℤ)}
    (hv : v ∈ conicSliceGate8 t) : r = 8 ∧ v ∈ t := by
  rcases Finset.mem_biUnion.mp hv with ⟨u, hu, hvt⟩
  have h1 := (Finset.mem_powersetCard.mp hu).2
  have h2 := Finset.card_le_univ u; rw [Fintype.card_fin] at h2; exact ⟨by omega, hvt⟩

private lemma mem_conicSliceGate8_of_eq_eight {r : ℕ} (hr8 : r = 8)
    {t : Finset (ℤ × (Fin r → ℤ))} {v : ℤ × (Fin r → ℤ)} (hvt : v ∈ t) :
    v ∈ conicSliceGate8 t :=
  Finset.mem_biUnion.mpr ⟨Finset.univ,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hr8]⟩, hvt⟩

private lemma card_supportSlice {r k : ℕ} (d c ε : ℤ) (hε : ε ≠ 0) :
    (delPezzoSupportSlice r k d c ε).card = r.choose k := by
  refine (Finset.card_image_of_injective _ fun s t hst ↦ ?_).trans
    (by simp [Finset.card_powersetCard])
  ext i
  have h : c + (if i ∈ s then ε else 0) = c + if i ∈ t then ε else 0 :=
    congr_fun (Prod.mk.inj hst).2 i
  by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;> simp [his, hit, hε] at h ⊢

private lemma card_pointedSlice {r k : ℕ} (d ε : ℤ) (hε : ε = -1 ∨ ε = 1) :
    (delPezzoPointedSlice r (k + 1) d ε).card = (k + 1) * r.choose (k + 1) := by
  refine (Finset.card_biUnion fun s₁ _ s₂ _ hne ↦ ?_).trans ?_
  · change Disjoint _ _; rw [Finset.disjoint_left]; intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨j₂, hj₂, hv⟩
    apply hne; ext i
    have hi : (if i ∈ s₂ then ε else 0) + (if i = j₂ then ε else 0) =
        (if i ∈ s₁ then ε else 0) + if i = j₁ then ε else 0 :=
      congr_fun (Prod.mk.inj hv).2 i
    constructor <;> intro his <;> by_contra hnot <;>
      by_cases h1 : i = j₁ <;> by_cases h2 : i = j₂ <;>
      (try subst h1) <;> (try subst h2) <;>
      first | exact hnot hj₁ | exact hnot hj₂ |
        (rcases hε with rfl | rfl <;> simp_all)
  · have hsub : ∀ s ∈ (Finset.univ : Finset (Fin r)).powersetCard (k + 1),
        (s.image fun j ↦
          (d, fun i ↦ (if i ∈ s then ε else 0) + if i = j then ε else 0)).card =
          k + 1 := fun s hs ↦ by
      rw [Finset.card_image_of_injective _ fun j₁ j₂ hj ↦ ?_,
        (Finset.mem_powersetCard.mp hs).2]
      have h : (if j₁ ∈ s then ε else 0) + (if j₁ = j₁ then ε else 0) =
          (if j₁ ∈ s then ε else 0) + if j₁ = j₂ then ε else 0 :=
        congr_fun (Prod.mk.inj hj).2 j₁
      by_contra hne; rcases hε with rfl | rfl <;> simp [hne] at h
    rw [Finset.sum_congr rfl hsub, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
      smul_eq_mul, mul_comm]

private lemma card_biSupportSlice {r k₁ k₂ : ℕ} (d c ε₁ ε₂ : ℤ)
    (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (hε₁₂ : ε₁ ≠ ε₂) :
    (delPezzoBiSupportSlice r k₁ k₂ d c ε₁ ε₂).card =
      r.choose k₁ * (r - k₁).choose k₂ := by
  rw [delPezzoBiSupportSlice_def, Finset.card_biUnion]
  · have hsub : ∀ s ∈ (Finset.univ : Finset (Fin r)).powersetCard k₁,
        (((Finset.univ \ s).powersetCard k₂).image fun t ↦
          (d, fun i ↦ c + (if i ∈ s then ε₁ else 0) + if i ∈ t then ε₂ else 0)).card =
          (r - k₁).choose k₂ := fun s hs ↦ by
      rw [Finset.card_image_of_injOn, Finset.card_powersetCard,
        Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_fin,
        (Finset.mem_powersetCard.mp hs).2]
      intro t₁ _ t₂ _ h; ext i
      have hi : c + (if i ∈ s then ε₁ else 0) + (if i ∈ t₁ then ε₂ else 0) =
          c + (if i ∈ s then ε₁ else 0) + (if i ∈ t₂ then ε₂ else 0) :=
        congr_fun (Prod.mk.inj h).2 i
      by_cases hit₁ : i ∈ t₁ <;> by_cases hit₂ : i ∈ t₂ <;> simp [hit₁, hit₂, hε₂] at hi ⊢
    rw [Finset.sum_congr rfl hsub, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
      smul_eq_mul]
  · intro s₁ _ s₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨t₂, ht₂, hv⟩
    have hd₁ : Disjoint s₁ t₁ := (Finset.subset_sdiff.mp (Finset.mem_powersetCard.mp ht₁).1).2.symm
    have hd₂ : Disjoint s₂ t₂ := (Finset.subset_sdiff.mp (Finset.mem_powersetCard.mp ht₂).1).2.symm
    apply hne; ext i
    have hi : c + (if i ∈ s₂ then ε₁ else 0) + (if i ∈ t₂ then ε₂ else 0) =
        c + (if i ∈ s₁ then ε₁ else 0) + (if i ∈ t₁ then ε₂ else 0) :=
      congr_fun (Prod.mk.inj hv).2 i
    constructor <;> intro his
    · have hit₁ := Finset.disjoint_left.mp hd₁ his
      by_contra hns₂; by_cases hit₂ : i ∈ t₂ <;> simp [his, hit₁, hns₂, hit₂] at hi <;> omega
    · have hit₂ := Finset.disjoint_left.mp hd₂ his
      by_contra hns₁; by_cases hit₁ : i ∈ t₁ <;> simp [his, hit₂, hns₁, hit₁] at hi <;> omega

private def conicGate8Body (r : ℕ) : Finset (ℤ × (Fin r → ℤ)) :=
  delPezzoBiSupportSlice r 1 3 5 (-1) (-2) (-1) ∪
    delPezzoBiSupportSlice r 2 2 6 (-2) (-1) 1 ∪
    delPezzoBiSupportSlice r 4 1 7 (-2) (-1) 1 ∪
    delPezzoBiSupportSlice r 1 1 7 (-2) (-2) (-1) ∪
    delPezzoSupportSlice r 1 8 (-3) 2 ∪
    delPezzoBiSupportSlice r 1 3 8 (-3) (-1) 1 ∪
    delPezzoBiSupportSlice r 2 1 9 (-3) (-1) 1 ∪
    delPezzoSupportSlice r 4 10 (-3) (-1) ∪
    delPezzoSupportSlice r 1 11 (-4) 1

private lemma conicGate8Body_def (r : ℕ) :
    conicGate8Body r =
      delPezzoBiSupportSlice r 1 3 5 (-1) (-2) (-1) ∪
        delPezzoBiSupportSlice r 2 2 6 (-2) (-1) 1 ∪
        delPezzoBiSupportSlice r 4 1 7 (-2) (-1) 1 ∪
        delPezzoBiSupportSlice r 1 1 7 (-2) (-2) (-1) ∪
        delPezzoSupportSlice r 1 8 (-3) 2 ∪
        delPezzoBiSupportSlice r 1 3 8 (-3) (-1) 1 ∪
        delPezzoBiSupportSlice r 2 1 9 (-3) (-1) 1 ∪
        delPezzoSupportSlice r 4 10 (-3) (-1) ∪
        delPezzoSupportSlice r 1 11 (-4) 1 := rfl

attribute [irreducible] delPezzoBiSupportSlice conicSliceGate8 conicGate8Body

/-- Explicit finite set of conic bundle classes in $\mathbb{I}_{1, r}$ for $0 \le r \le 8$,
partitioned into the $15$ Manin--Dolgachev multiplicity types across degrees $1 \le d \le 11$. -/
def delPezzoConicFinset (r : ℕ) : Finset (ℤ × (Fin r → ℤ)) :=
  delPezzoSupportSlice r 1 1 0 (-1) ∪
    delPezzoSupportSlice r 4 2 0 (-1) ∪
    delPezzoPointedSlice r 6 3 (-1) ∪
    delPezzoBiSupportSlice r 3 4 4 0 (-2) (-1) ∪
    delPezzoBiSupportSlice r 1 7 4 0 (-3) (-1) ∪
    delPezzoBiSupportSlice r 6 1 5 0 (-2) (-1) ∪
    (((Finset.univ : Finset (Fin r)).powersetCard 8).biUnion fun _ ↦
      delPezzoBiSupportSlice r 1 3 5 (-1) (-2) (-1) ∪
        delPezzoBiSupportSlice r 2 2 6 (-2) (-1) 1 ∪
        delPezzoBiSupportSlice r 4 1 7 (-2) (-1) 1 ∪
        delPezzoBiSupportSlice r 1 1 7 (-2) (-2) (-1) ∪
        delPezzoSupportSlice r 1 8 (-3) 2 ∪
        delPezzoBiSupportSlice r 1 3 8 (-3) (-1) 1 ∪
        delPezzoBiSupportSlice r 2 1 9 (-3) (-1) 1 ∪
        delPezzoSupportSlice r 4 10 (-3) (-1) ∪
        delPezzoSupportSlice r 1 11 (-4) 1)

/-- Definitional unfolding of `delPezzoConicFinset r`. -/
theorem delPezzoConicFinset_def (r : ℕ) :
    delPezzoConicFinset r =
      delPezzoSupportSlice r 1 1 0 (-1) ∪
        delPezzoSupportSlice r 4 2 0 (-1) ∪
        delPezzoPointedSlice r 6 3 (-1) ∪
        delPezzoBiSupportSlice r 3 4 4 0 (-2) (-1) ∪
        delPezzoBiSupportSlice r 1 7 4 0 (-3) (-1) ∪
        delPezzoBiSupportSlice r 6 1 5 0 (-2) (-1) ∪
        (((Finset.univ : Finset (Fin r)).powersetCard 8).biUnion fun _ ↦
          delPezzoBiSupportSlice r 1 3 5 (-1) (-2) (-1) ∪
            delPezzoBiSupportSlice r 2 2 6 (-2) (-1) 1 ∪
            delPezzoBiSupportSlice r 4 1 7 (-2) (-1) 1 ∪
            delPezzoBiSupportSlice r 1 1 7 (-2) (-2) (-1) ∪
            delPezzoSupportSlice r 1 8 (-3) 2 ∪
            delPezzoBiSupportSlice r 1 3 8 (-3) (-1) 1 ∪
            delPezzoBiSupportSlice r 2 1 9 (-3) (-1) 1 ∪
            delPezzoSupportSlice r 4 10 (-3) (-1) ∪
            delPezzoSupportSlice r 1 11 (-4) 1) := rfl

private lemma mem_biSupport_of_erase_left {r k₁ : ℕ} {d c ε₁ ε₂ : ℤ} {a : Fin r → ℤ}
    {j : Fin r} {s t : Finset (Fin r)} (hjs : j ∉ s) (hst : Disjoint s t)
    (hunion : s ∪ t = Finset.univ.erase j) (hs : s.card = k₁)
    (hj : a j = c + ε₂) (has : ∀ i ∈ s, a i = c + ε₁) (hat : ∀ i ∈ t, a i = c) :
    (d, a) ∈ delPezzoBiSupportSlice r k₁ 1 d c ε₁ ε₂ := by
  refine mem_biSupportSlice_of_indicator (s := s) (t := {j})
    (Finset.disjoint_singleton_right.mpr hjs) hs (Finset.card_singleton j) fun i ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [hjs, hj]
  · rcases Finset.mem_union.mp (hunion ▸ Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) with h | h
    · simp [h, hij, has i h]
    · simp [Finset.disjoint_left.mp hst.symm h, hij, hat i h]

private lemma mem_biSupport_of_erase_right {r k₂ : ℕ} {d c ε₁ ε₂ : ℤ}
    {a : Fin r → ℤ} {j : Fin r} {s t : Finset (Fin r)} (hjs : j ∉ s) (hst : Disjoint s t)
    (hunion : s ∪ t = Finset.univ.erase j) (hs : s.card = k₂)
    (hj : a j = c + ε₁) (has : ∀ i ∈ s, a i = c + ε₂) (hat : ∀ i ∈ t, a i = c) :
    (d, a) ∈ delPezzoBiSupportSlice r 1 k₂ d c ε₁ ε₂ := by
  refine mem_biSupportSlice_of_indicator (s := {j}) (t := s)
    (Finset.disjoint_singleton_left.mpr hjs) (Finset.card_singleton j) hs fun i ↦ ?_
  by_cases hij : i = j
  · subst hij; simp [hjs, hj]
  · rcases Finset.mem_union.mp (hunion ▸ Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) with h | h
    · simp [hij, h, has i h]
    · simp [hij, Finset.disjoint_left.mp hst.symm h, hat i h]

private lemma mem_biSupport_or_neg_three {r k₁ k₂ : ℕ} (hr : r ≤ 8) (d : ℤ)
    {a : Fin r → ℤ} (hb : ∑ i : Fin r, (a i + 1) * (a i + 1 + 1) = 2 * (r : ℤ) - 14)
    (hk : k₁ + k₂ = 7) (hs1 : ∑ i : Fin r, a i = -(2 * (k₁ : ℤ) + (k₂ : ℤ))) :
    (d, a) ∈ delPezzoBiSupportSlice r k₁ k₂ d 0 (-2) (-1) ∨
      (r = 8 ∧ ∃ (j : Fin r) (s t : Finset (Fin r)),
        j ∉ s ∧ j ∉ t ∧ Disjoint s t ∧ s ∪ t = Finset.univ.erase j ∧
          s.card + t.card = 7 ∧ a j = -3 ∧ (∀ i ∈ s, a i = -2) ∧
          (∀ i ∈ t, a i = -1) ∧
          ∑ i : Fin r, a i = -3 - 2 * (s.card : ℤ) - (t.card : ℤ)) := by
  have hb_nn : 0 ≤ ∑ i : Fin r, (a i + 1) * (a i + 1 + 1) :=
    Finset.sum_nonneg fun i _ ↦ zero_le_mul_add_one (a i + 1)
  rcases show r = 7 ∨ r = 8 by omega with rfl | rfl
  · obtain ⟨s, t, hst, hunion, hcard, hs, ht, hsum⟩ :=
      shift_partition_of_sum_eq_zero (r := 7) (a := a) 1 (by omega)
    rw [hs1] at hsum
    refine Or.inl (mem_biSupportSlice_of_indicator hst (by omega) (by omega) fun i ↦ ?_)
    by_cases his : i ∈ s
    · simp [his, Finset.disjoint_left.mp hst his, hs i his]
    · have hit : i ∈ t := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ i)).resolve_left his
      simp [his, hit, ht i hit]
  · obtain ⟨j, s, t, hjs, hjt, hst, hunion, hcard, hj, hs, ht, hsum⟩ :=
      erase_partition_of_sum_eq_two (r := 8) (a := a) 1 (by omega)
    rw [hs1] at hsum
    rcases hj with hj0 | hjm3
    · refine Or.inl (mem_biSupportSlice_of_indicator hst (by omega) (by omega) fun i ↦ ?_)
      by_cases hij : i = j
      · subst hij; simp [hjs, hjt, hj0]
      · rcases Finset.mem_union.mp
            (hunion ▸ Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) with h | h
        · simp [h, Finset.disjoint_left.mp hst h, hs i h]
        · simp [Finset.disjoint_left.mp hst.symm h, h, ht i h]
    · exact Or.inr ⟨rfl, j, s, t, hjs, hjt, hst, hunion, by omega, by omega, hs, ht, by omega⟩

private lemma mem_conicDeg4_of_sum {r : ℕ} (hr : r ≤ 8) {a : Fin r → ℤ}
    (hs1 : ∑ i : Fin r, a i = -10) (hs2 : ∑ i : Fin r, a i ^ 2 = 16) :
    ((4 : ℤ), a) ∈ delPezzoBiSupportSlice r 3 4 4 0 (-2) (-1) ∨
      ((4 : ℤ), a) ∈ delPezzoBiSupportSlice r 1 7 4 0 (-3) (-1) := by
  have hb : ∑ i : Fin r, (a i + 1) * (a i + 1 + 1) = 2 * (r : ℤ) - 14 := by
    rw [sum_shift_mul_add_one, hs1, hs2]; ring
  rcases mem_biSupport_or_neg_three hr 4 hb (k₁ := 3) (k₂ := 4) rfl (by omega) with
    h4a | ⟨hr8, j, s, t, hjs, hjt, hst, hunion, hcard, hj, hs, ht, hsum⟩
  · exact Or.inl h4a
  · have hs0 : s.card = 0 := by omega
    refine Or.inr (mem_biSupport_of_erase_right hjt hst.symm (Finset.union_comm s t ▸ hunion)
      (by omega) (by omega) (fun i hi ↦ by have := ht i hi; omega)
      (fun i hi ↦ absurd hi (by rw [Finset.card_eq_zero.mp hs0]; exact Finset.notMem_empty i)))

private lemma mem_conicDeg5_of_sum {r : ℕ} (hr : r ≤ 8) {a : Fin r → ℤ}
    (hs1 : ∑ i : Fin r, a i = -13) (hs2 : ∑ i : Fin r, a i ^ 2 = 25) :
    ((5 : ℤ), a) ∈ delPezzoBiSupportSlice r 6 1 5 0 (-2) (-1) ∨
      ((5 : ℤ), a) ∈ conicSliceGate8 (delPezzoBiSupportSlice r 1 3 5 (-1) (-2) (-1)) := by
  have hb : ∑ i : Fin r, (a i + 1) * (a i + 1 + 1) = 2 * (r : ℤ) - 14 := by
    rw [sum_shift_mul_add_one, hs1, hs2]; ring
  rcases mem_biSupport_or_neg_three hr 5 hb (k₁ := 6) (k₂ := 1) rfl (by omega) with
    h5a | ⟨hr8, j, s, t, hjs, hjt, hst, hunion, hcard, hj, hs, ht, hsum⟩
  · exact Or.inl h5a
  · exact Or.inr (mem_conicSliceGate8_of_eq_eight hr8
      (mem_biSupport_of_erase_right hjs hst hunion (by omega) (by omega)
        (fun i hi ↦ by have := hs i hi; omega) (fun i hi ↦ by have := ht i hi; omega)))

private lemma mem_conicDeg6_of_sum {a : Fin 8 → ℤ}
    (hs1 : ∑ i : Fin 8, a i = -16) (hs2 : ∑ i : Fin 8, a i ^ 2 = 36) :
    ((6 : ℤ), a) ∈ delPezzoBiSupportSlice 8 2 2 6 (-2) (-1) 1 := by
  let b : Fin 8 → ℤ := fun i ↦ a i + 2
  have hb1 : ∑ i : Fin 8, b i = 0 := by
    simp only [b, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hs1]
    ring
  have hb2 : ∑ i : Fin 8, b i ^ 2 = 4 := by
    simp only [b, show ∀ i : Fin 8, (a i + 2) ^ 2 = a i ^ 2 + 4 * a i + 4 by intro i; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      hs1, hs2]; ring
  have hb_vals := zero_one_neg_one_of_sum_sq_eq_four hb1 hb2
  let s := Finset.univ.filter fun i : Fin 8 ↦ b i = -1
  let t := Finset.univ.filter fun i : Fin 8 ↦ b i = 1
  have hst : Disjoint s t := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [s, t, Finset.mem_filter] at h1 h2; omega
  have hbe : ∀ i : Fin 8, b i = (if i ∈ s then -1 else 0) + if i ∈ t then 1 else 0 := fun i ↦ by
    rcases hb_vals i with h0 | h1 | hm1 <;> simp [s, t, *]
  have hsum_st : -(s.card : ℤ) + (t.card : ℤ) = 0 := by
    rw [← hb1, Finset.sum_congr rfl fun i _ ↦ hbe i, Finset.sum_add_distrib]; simp
  have hsq_st : (s.card : ℤ) + (t.card : ℤ) = 4 := by
    rw [← hb2, Finset.sum_congr rfl fun i _ ↦ show b i ^ 2 =
        (if i ∈ s then (1 : ℤ) else 0) + if i ∈ t then 1 else 0 by
      rw [hbe i]; by_cases his : i ∈ s
      · simp [his, Finset.disjoint_left.mp hst his]
      · by_cases hit : i ∈ t <;> simp [his, hit], Finset.sum_add_distrib]; simp
  refine mem_biSupportSlice_of_indicator hst (by omega) (by omega) fun i ↦ ?_
  have := hbe i; dsimp [b] at this; omega

private lemma mem_conicDeg7_of_sum {a : Fin 8 → ℤ}
    (hs1 : ∑ i : Fin 8, a i = -19) (hs2 : ∑ i : Fin 8, a i ^ 2 = 49) :
    ((7 : ℤ), a) ∈ delPezzoBiSupportSlice 8 4 1 7 (-2) (-1) 1 ∨
      ((7 : ℤ), a) ∈ delPezzoBiSupportSlice 8 1 1 7 (-2) (-2) (-1) := by
  obtain ⟨j, s, t, hjs, hjt, hst, hunion, hcard, hj, hs, ht, hsum⟩ :=
    erase_partition_of_sum_eq_two (r := 8) (a := a) 2 (by
      rw [sum_shift_mul_add_one, hs1, hs2]; ring)
  rw [hs1] at hsum
  rcases hj with hj1 | hjm4
  · exact Or.inl (mem_biSupport_of_erase_left hjs hst hunion (by omega) (by omega)
      (fun i hi ↦ by have := hs i hi; omega) (fun i hi ↦ by have := ht i hi; omega))
  · exact Or.inr (mem_biSupport_of_erase_right hjs hst hunion (by omega) (by omega)
      (fun i hi ↦ by have := hs i hi; omega) (fun i hi ↦ by have := ht i hi; omega))

private lemma mem_conicDeg8_of_sum {a : Fin 8 → ℤ}
    (hs1 : ∑ i : Fin 8, a i = -22) (hs2 : ∑ i : Fin 8, a i ^ 2 = 64) :
    ((8 : ℤ), a) ∈ delPezzoSupportSlice 8 1 8 (-3) 2 ∨
      ((8 : ℤ), a) ∈ delPezzoBiSupportSlice 8 1 3 8 (-3) (-1) 1 := by
  obtain ⟨j, s, t, hjs, hjt, hst, hunion, hcard, hj, hs, ht, hsum⟩ :=
    erase_partition_of_sum_eq_two (r := 8) (a := a) 2 (by
      rw [sum_shift_mul_add_one, hs1, hs2]; ring)
  rw [hs1] at hsum
  rcases hj with hj1 | hjm4
  · refine Or.inl (mem_delPezzoSupportSlice_iff.mpr ⟨{j},
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton j⟩,
      Prod.ext rfl (funext fun i ↦ ?_)⟩)
    by_cases hij : i = j
    · subst hij; simp; omega
    · have ht0 : t = ∅ := Finset.card_eq_zero.mp (by omega)
      have his : i ∈ s := (Finset.mem_union.mp
        (hunion ▸ Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)).resolve_right (by simp [ht0])
      simp [hij, hs i his]
  · exact Or.inr (mem_biSupport_of_erase_right hjt hst.symm
      (Finset.union_comm s t ▸ hunion) (by omega) (by omega)
      (fun i hi ↦ by have := ht i hi; omega) (fun i hi ↦ by have := hs i hi; omega))

private lemma mem_conicDeg9_of_sum {a : Fin 8 → ℤ}
    (hs1 : ∑ i : Fin 8, a i = -25) (hs2 : ∑ i : Fin 8, a i ^ 2 = 81) :
    ((9 : ℤ), a) ∈ delPezzoBiSupportSlice 8 2 1 9 (-3) (-1) 1 := by
  obtain ⟨j, s, t, hjs, hjt, hst, hunion, hcard, hj, hs, ht, hsum⟩ :=
    erase_partition_of_sum_eq_two (r := 8) (a := a) 3 (by
      rw [sum_shift_mul_add_one, hs1, hs2]; ring)
  rw [hs1] at hsum
  rcases hj with hj2 | hjm5
  · exact mem_biSupport_of_erase_left hjs hst hunion (by omega) (by omega)
      (fun i hi ↦ by have := hs i hi; omega) (fun i hi ↦ by have := ht i hi; omega)
  · exfalso; omega

private lemma isDelPezzoConicClass_of_pairings {r : ℕ} {v : ℤ × (Fin r → ℤ)}
    (h0 : delPezzoForm r v v = 0) (hc : delPezzoForm r (delPezzoCanonical r) v = -2) :
    delPezzoForm r v v = 0 ∧ delPezzoForm r v (delPezzoAnticanonical r) = 2 := by
  rw [delPezzoAnticanonical_eq_neg_canonical, map_neg,
    delPezzoForm_comm r v (delPezzoCanonical r), hc]
  exact ⟨h0, by norm_num⟩

private lemma isConic_of_mem_supportSlice {r k : ℕ} {d c ε : ℤ} {v : ℤ × (Fin r → ℤ)}
    (hv : v ∈ delPezzoSupportSlice r k d c ε)
    (h0 : d ^ 2 - (r : ℤ) * c ^ 2 - (k : ℤ) * (2 * c * ε + ε ^ 2) = 0)
    (hc : -3 * d - (r : ℤ) * c - (k : ℤ) * ε = -2) :
    delPezzoForm r v v = 0 ∧ delPezzoForm r v (delPezzoAnticanonical r) = 2 := by
  obtain ⟨_, hs, hcan, _⟩ := pairings_of_mem_supportSlice hv
  exact isDelPezzoConicClass_of_pairings (by omega) (by omega)

private lemma isConic_of_mem_biSupportSlice {r k₁ k₂ : ℕ} {d c ε₁ ε₂ : ℤ}
    {v : ℤ × (Fin r → ℤ)} (hv : v ∈ delPezzoBiSupportSlice r k₁ k₂ d c ε₁ ε₂)
    (h0 : d ^ 2 - (r : ℤ) * c ^ 2 - (k₁ : ℤ) * (2 * c * ε₁ + ε₁ ^ 2) -
      (k₂ : ℤ) * (2 * c * ε₂ + ε₂ ^ 2) = 0)
    (hc : -3 * d - (r : ℤ) * c - (k₁ : ℤ) * ε₁ - (k₂ : ℤ) * ε₂ = -2) :
    delPezzoForm r v v = 0 ∧ delPezzoForm r v (delPezzoAnticanonical r) = 2 := by
  obtain ⟨_, hs, hcan, _⟩ := pairings_of_mem_biSupportSlice hv
  exact isDelPezzoConicClass_of_pairings (by omega) (by omega)

/-- For $0 \le r \le 8$, `(delPezzoConicFinset r : Set _)` equals `delPezzoConicSet r`. -/
@[simp, grind =] theorem coe_delPezzoConicFinset {r : ℕ} (hr : r ≤ 8) :
    (delPezzoConicFinset r : Set (ℤ × (Fin r → ℤ))) = delPezzoConicSet r := by
  ext C
  simp only [Finset.mem_coe, mem_delPezzoConicSet_iff, isDelPezzoConicClass_iff,
    delPezzoConicFinset_def, ← conicSliceGate8_def, ← conicGate8Body_def,
    Finset.mem_union, or_assoc]
  refine ⟨?_, fun hC ↦ ?_⟩
  · rintro (h | h | h | h | h | h | h8)
    · exact isConic_of_mem_supportSlice h (by ring) (by ring)
    · exact isConic_of_mem_supportSlice h (by ring) (by ring)
    · obtain ⟨_, hs, hc⟩ := pairings_of_mem_pointedSlice h
      exact isDelPezzoConicClass_of_pairings (by omega) (by omega)
    · exact isConic_of_mem_biSupportSlice h (by ring) (by ring)
    · exact isConic_of_mem_biSupportSlice h (by ring) (by ring)
    · exact isConic_of_mem_biSupportSlice h (by ring) (by ring)
    · obtain ⟨rfl, hmem⟩ := r_eq_eight_of_mem_conicSliceGate8 hr h8
      simp only [conicGate8Body_def, Finset.mem_union] at hmem
      rcases hmem with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;>
        first
        | exact isConic_of_mem_biSupportSlice h (by ring) (by ring)
        | exact isConic_of_mem_supportSlice h (by ring) (by ring)
  · rcases C with ⟨d, a⟩
    have hCc : IsDelPezzoConicClass r (d, a) := hC
    obtain ⟨hd1, hd11⟩ := degree_bounds_of_isDelPezzoConicClass hr hCc
    obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoConicClass hCc
    by_cases hd5 : d ≤ 5
    · interval_cases d
      · have h := mem_supportSlice_of_sum (r := r) (k := 1) (d := 1) (c := 0) (ε := -1)
          (Or.inl rfl) (a := a) (by omega) (by omega)
        rw [neg_zero] at h; simp [h]
      · have h := mem_supportSlice_of_sum (r := r) (k := 4) (d := 2) (c := 0) (ε := -1)
          (Or.inl rfl) (a := a) (by omega) (by omega)
        rw [neg_zero] at h; simp [h]
      · have h := mem_pointedSlice_of_sum_conic (k := 5) (a := a) (d := 3) (by omega)
          (by omega) (by omega)
        simp [h]
      · rcases mem_conicDeg4_of_sum hr hs1 hs2 with h | h <;> simp [h]
      · rcases mem_conicDeg5_of_sum hr hs1 hs2 with h | h
        · simp [h]
        · obtain ⟨rfl, ht⟩ := r_eq_eight_of_mem_conicSliceGate8 hr h
          have hg : ((5 : ℤ), a) ∈ conicSliceGate8 (conicGate8Body 8) :=
            mem_conicSliceGate8_of_eq_eight rfl (by simp [conicGate8Body_def, ht])
          simp [hg]
    · have hr8 : r = 8 := by
        by_contra hne
        have := (degree_bounds_of_isDelPezzoConicClass_of_le_seven (by omega) hCc).2; omega
      subst hr8
      suffices ((d, a) ∈ conicGate8Body 8) by
        simp [mem_conicSliceGate8_of_eq_eight rfl this]
      simp only [conicGate8Body_def, Finset.mem_union]
      interval_cases d
      · simp [mem_conicDeg6_of_sum hs1 hs2]
      · rcases mem_conicDeg7_of_sum (a := a) (by omega) (by omega) with h | h <;> simp [h]
      · rcases mem_conicDeg8_of_sum (a := a) (by omega) (by omega) with h | h <;> simp [h]
      · simp [mem_conicDeg9_of_sum (a := a) (by omega) (by omega)]
      · have h := mem_supportSlice_of_sum (r := 8) (k := 4) (d := 10) (c := 3) (ε := -1)
          (Or.inl rfl) (a := a) (by omega) (by omega)
        simp [h]
      · have h := mem_supportSlice_of_sum (r := 8) (k := 1) (d := 11) (c := 4) (ε := 1)
          (Or.inr rfl) (a := a) (by omega) (by omega)
        simp [h]

/-- For $0 \le r \le 8$, membership in `delPezzoConicFinset r` characterizes
`IsDelPezzoConicClass r`. -/
@[simp, grind =] theorem mem_delPezzoConicFinset_iff {r : ℕ} (hr : r ≤ 8)
    {C : ℤ × (Fin r → ℤ)} : C ∈ delPezzoConicFinset r ↔ IsDelPezzoConicClass r C := by
  rw [← Finset.mem_coe, coe_delPezzoConicFinset hr, mem_delPezzoConicSet_iff]

/-- For $0 \le r \le 8$, the set $\mathcal{C}(r)$ of conic bundle classes is finite. -/
theorem finite_delPezzoConicSet {r : ℕ} (hr : r ≤ 8) : (delPezzoConicSet r).Finite := by
  rw [← coe_delPezzoConicFinset hr]; exact Finset.finite_toSet _

private lemma disjoint_biSupportSlice_of_notMem {r k₁ k₂ k₁' k₂' : ℕ}
    {d c ε₁ ε₂ d' c' ε₁' ε₂' : ℤ} (hk : 0 < k₁')
    (hne : c' + ε₁' ≠ c ∧ c' + ε₁' ≠ c + ε₁ ∧ c' + ε₁' ≠ c + ε₂) :
    Disjoint (delPezzoBiSupportSlice r k₁ k₂ d c ε₁ ε₂)
      (delPezzoBiSupportSlice r k₁' k₂' d' c' ε₁' ε₂') := by
  refine Finset.disjoint_left.mpr fun x hxa hxb ↦ ?_
  obtain ⟨_, _, _, hvals, _⟩ := pairings_of_mem_biSupportSlice hxa
  obtain ⟨_, _, _, _, hex⟩ := pairings_of_mem_biSupportSlice hxb
  obtain ⟨i, hi⟩ := hex hk; rcases hvals i with h | h | h <;> omega

private lemma disjoint_supportSlice_biSupportSlice {r k k₁' k₂' : ℕ}
    {d c ε d' c' ε₁' ε₂' : ℤ} (hk : 0 < k₁')
    (hne : c' + ε₁' ≠ c ∧ c' + ε₁' ≠ c + ε) :
    Disjoint (delPezzoSupportSlice r k d c ε)
      (delPezzoBiSupportSlice r k₁' k₂' d' c' ε₁' ε₂') := by
  refine Finset.disjoint_left.mpr fun x hxa hxb ↦ ?_
  obtain ⟨_, _, _, hvals⟩ := pairings_of_mem_supportSlice hxa
  obtain ⟨_, _, _, _, hex⟩ := pairings_of_mem_biSupportSlice hxb
  obtain ⟨i, hi⟩ := hex hk; rcases hvals i with h | h <;> omega

private lemma card_foldl_union_of_fst_lt {α : Type*} [DecidableEq α]
    (init : Finset (ℤ × α)) (L : List (ℤ × Finset (ℤ × α)))
    (hinit : ∀ p ∈ L, ∀ x ∈ init, x.1 < p.1)
    (hL : (L.map Prod.fst).Pairwise (· < ·))
    (hmem : ∀ p ∈ L, ∀ x ∈ p.2, x.1 = p.1) :
    (L.foldl (fun acc p ↦ acc ∪ p.2) init).card =
      init.card + (L.map fun p ↦ p.2.card).sum := by
  induction L generalizing init with
  | nil => simp
  | cons p L ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.pairwise_cons] at hL ⊢
    have hdisj : Disjoint init p.2 := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      have := hinit p (List.mem_cons_self ..) x hx₁
      have := hmem p (List.mem_cons_self ..) x hx₂; omega
    have hinit' : ∀ q ∈ L, ∀ x ∈ init ∪ p.2, x.1 < q.1 := fun q hq x hx ↦ by
      have hpq : p.1 < q.1 := hL.1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
      rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · exact hinit q (List.mem_cons_of_mem p hq) x hx₁
      · have := hmem p (List.mem_cons_self ..) x hx₂; omega
    rw [ih (init ∪ p.2) hinit' hL.2 (fun q hq ↦ hmem q (List.mem_cons_of_mem p hq)),
      Finset.card_union_of_disjoint hdisj]; ring

private lemma card_gate8_conic : (conicGate8Body 8).card = 1570 := by
  have hd7 : Disjoint (delPezzoBiSupportSlice 8 4 1 7 (-2) (-1) 1)
      (delPezzoBiSupportSlice 8 1 1 7 (-2) (-2) (-1)) :=
    disjoint_biSupportSlice_of_notMem (by decide) (by omega)
  have hd8 : Disjoint (delPezzoSupportSlice 8 1 8 (-3) 2)
      (delPezzoBiSupportSlice 8 1 3 8 (-3) (-1) 1) :=
    disjoint_supportSlice_biSupportSlice (by decide) (by omega)
  let L : List (ℤ × Finset (ℤ × (Fin 8 → ℤ))) :=
    [(5, delPezzoBiSupportSlice 8 1 3 5 (-1) (-2) (-1)),
     (6, delPezzoBiSupportSlice 8 2 2 6 (-2) (-1) 1),
     (7, delPezzoBiSupportSlice 8 4 1 7 (-2) (-1) 1 ∪
        delPezzoBiSupportSlice 8 1 1 7 (-2) (-2) (-1)),
     (8, delPezzoSupportSlice 8 1 8 (-3) 2 ∪
        delPezzoBiSupportSlice 8 1 3 8 (-3) (-1) 1),
     (9, delPezzoBiSupportSlice 8 2 1 9 (-3) (-1) 1),
     (10, delPezzoSupportSlice 8 4 10 (-3) (-1)),
     (11, delPezzoSupportSlice 8 1 11 (-4) 1)]
  have hfold := card_foldl_union_of_fst_lt ∅ L
    (fun _ _ _ h ↦ False.elim (Finset.notMem_empty _ h)) (by decide) (fun p hp x hx ↦ by
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (pairings_of_mem_biSupportSlice hx).1
      · exact (pairings_of_mem_biSupportSlice hx).1
      · rcases Finset.mem_union.mp hx with h | h <;> exact (pairings_of_mem_biSupportSlice h).1
      · rcases Finset.mem_union.mp hx with h | h
        · exact (pairings_of_mem_supportSlice h).1
        · exact (pairings_of_mem_biSupportSlice h).1
      · exact (pairings_of_mem_biSupportSlice hx).1
      · exact (pairings_of_mem_supportSlice hx).1
      · exact (pairings_of_mem_supportSlice hx).1)
  rw [show conicGate8Body 8 = L.foldl (fun acc p ↦ acc ∪ p.2) ∅ from by
    simp only [conicGate8Body_def, L, List.foldl_cons, List.foldl_nil,
      Finset.empty_union, Finset.union_assoc], hfold, Finset.card_empty, zero_add]
  have hne1 : (-2 : ℤ) ≠ -1 := by decide
  have hne2 : (-1 : ℤ) ≠ 1 := by decide
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finset.card_union_of_disjoint hd7, Finset.card_union_of_disjoint hd8,
    card_biSupportSlice (r := 8) (k₁ := 1) (k₂ := 3) 5 (-1) (-2) (-1) (by decide) (by decide) hne1,
    card_biSupportSlice (r := 8) (k₁ := 2) (k₂ := 2) 6 (-2) (-1) 1 (by decide) (by decide) hne2,
    card_biSupportSlice (r := 8) (k₁ := 4) (k₂ := 1) 7 (-2) (-1) 1 (by decide) (by decide) hne2,
    card_biSupportSlice (r := 8) (k₁ := 1) (k₂ := 1) 7 (-2) (-2) (-1) (by decide) (by decide) hne1,
    card_supportSlice (r := 8) (k := 1) 8 (-3) 2 (by decide),
    card_biSupportSlice (r := 8) (k₁ := 1) (k₂ := 3) 8 (-3) (-1) 1 (by decide) (by decide) hne2,
    card_biSupportSlice (r := 8) (k₁ := 2) (k₂ := 1) 9 (-3) (-1) 1 (by decide) (by decide) hne2,
    card_supportSlice (r := 8) (k := 4) 10 (-3) (-1) (by decide),
    card_supportSlice (r := 8) (k := 1) 11 (-4) 1 (by decide)]
  decide

/-- Closed-form cardinality of `delPezzoConicFinset r` for $0 \le r \le 8$. -/
theorem card_delPezzoConicFinset {r : ℕ} (hr : r ≤ 8) :
    (delPezzoConicFinset r).card =
      r + r.choose 4 + 6 * r.choose 6 +
        r.choose 3 * (r - 3).choose 4 + r.choose 1 * (r - 1).choose 7 +
        r.choose 6 * (r - 6).choose 1 + 1570 * r.choose 8 := by
  let S₄ := delPezzoBiSupportSlice r 3 4 4 0 (-2) (-1) ∪
    delPezzoBiSupportSlice r 1 7 4 0 (-3) (-1)
  let S₅a := delPezzoBiSupportSlice r 6 1 5 0 (-2) (-1)
  let S_gate := conicSliceGate8 (conicGate8Body r)
  have hd₄ : Disjoint (delPezzoBiSupportSlice r 3 4 4 0 (-2) (-1))
      (delPezzoBiSupportSlice r 1 7 4 0 (-3) (-1)) :=
    disjoint_biSupportSlice_of_notMem (by decide) (by omega)
  have hgate_prop : ∀ x ∈ S_gate,
      5 ≤ x.1 ∧ (x.1 = 5 → x ∈ delPezzoBiSupportSlice r 1 3 5 (-1) (-2) (-1)) := by
    intro x hxg
    obtain ⟨rfl, hmem⟩ := r_eq_eight_of_mem_conicSliceGate8 hr hxg
    simp only [conicGate8Body_def, Finset.mem_union] at hmem
    rcases hmem with ((((((((h5b | h) | h) | h) | h) | h) | h) | h) | h)
    · exact ⟨by have := (pairings_of_mem_biSupportSlice h5b).1; omega, fun _ ↦ h5b⟩
    · have := (pairings_of_mem_biSupportSlice h).1; exact ⟨by omega, fun _ ↦ by omega⟩
    · have := (pairings_of_mem_biSupportSlice h).1; exact ⟨by omega, fun _ ↦ by omega⟩
    · have := (pairings_of_mem_biSupportSlice h).1; exact ⟨by omega, fun _ ↦ by omega⟩
    · have := (pairings_of_mem_supportSlice h).1; exact ⟨by omega, fun _ ↦ by omega⟩
    · have := (pairings_of_mem_biSupportSlice h).1; exact ⟨by omega, fun _ ↦ by omega⟩
    · have := (pairings_of_mem_biSupportSlice h).1; exact ⟨by omega, fun _ ↦ by omega⟩
    · have := (pairings_of_mem_supportSlice h).1; exact ⟨by omega, fun _ ↦ by omega⟩
    · have := (pairings_of_mem_supportSlice h).1; exact ⟨by omega, fun _ ↦ by omega⟩
  have hd_S₅a_gate : Disjoint S₅a S_gate := Finset.disjoint_left.mpr fun x hxa hxg ↦ by
    have h5b := (hgate_prop x hxg).2 (pairings_of_mem_biSupportSlice hxa).1
    exact Finset.disjoint_left.mp
      (disjoint_biSupportSlice_of_notMem (by decide) (by omega) :
        Disjoint S₅a (delPezzoBiSupportSlice r 1 3 5 (-1) (-2) (-1))) hxa h5b
  let L : List (ℤ × Finset (ℤ × (Fin r → ℤ))) :=
    [(1, delPezzoSupportSlice r 1 1 0 (-1)),
     (2, delPezzoSupportSlice r 4 2 0 (-1)),
     (3, delPezzoPointedSlice r 6 3 (-1)),
     (4, S₄),
     (5, S₅a)]
  have hL_mem : ∀ p ∈ L, ∀ x ∈ p.2, x.1 = p.1 := fun p hp x hx ↦ by
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (pairings_of_mem_supportSlice hx).1
    · exact (pairings_of_mem_supportSlice hx).1
    · exact (pairings_of_mem_pointedSlice hx).1
    · rcases Finset.mem_union.mp hx with h | h <;> exact (pairings_of_mem_biSupportSlice h).1
    · exact (pairings_of_mem_biSupportSlice hx).1
  have hfold := card_foldl_union_of_fst_lt ∅ L
    (fun _ _ _ h ↦ False.elim (Finset.notMem_empty _ h)) (by simp [L]) hL_mem
  have hL_eq : L.foldl (fun acc p ↦ acc ∪ p.2) ∅ ∪ S_gate = delPezzoConicFinset r := by
    rw [delPezzoConicFinset_def]
    simp only [L, S₄, S₅a, S_gate, conicSliceGate8_def, conicGate8Body_def,
      List.foldl_cons, List.foldl_nil, Finset.empty_union, Finset.union_assoc]
  have hd_left_gate : Disjoint (L.foldl (fun acc p ↦ acc ∪ p.2) ∅) S_gate := by
    refine Finset.disjoint_left.mpr fun x hxL hxg ↦ ?_
    have hg5 : 5 ≤ x.1 := (hgate_prop x hxg).1
    simp only [L, S₄, S₅a, List.foldl_cons, List.foldl_nil, Finset.empty_union,
      Finset.mem_union] at hxL
    rcases hxL with (((h | h) | h) | (h | h)) | h5a
    · have := (pairings_of_mem_supportSlice h).1; omega
    · have := (pairings_of_mem_supportSlice h).1; omega
    · have := (pairings_of_mem_pointedSlice h).1; omega
    · have := (pairings_of_mem_biSupportSlice h).1; omega
    · have := (pairings_of_mem_biSupportSlice h).1; omega
    · exact Finset.disjoint_left.mp hd_S₅a_gate h5a hxg
  have hc_gate : S_gate.card = 1570 * r.choose 8 := by
    rw [show S_gate = conicSliceGate8 (conicGate8Body r) from rfl, card_conicSliceGate8 hr]
    rcases lt_or_eq_of_le hr with hlt | rfl
    · rw [Nat.choose_eq_zero_of_lt hlt, zero_mul, mul_zero]
    · rw [card_gate8_conic, mul_comm]
  rw [← hL_eq, Finset.card_union_of_disjoint hd_left_gate, hfold, Finset.card_empty, zero_add,
    hc_gate]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [Finset.card_union_of_disjoint hd₄,
    card_supportSlice (r := r) (k := 1) 1 0 (-1) (by decide),
    card_supportSlice (r := r) (k := 4) 2 0 (-1) (by decide),
    card_pointedSlice (r := r) (k := 5) 3 (-1) (Or.inl rfl),
    card_biSupportSlice (r := r) (k₁ := 3) (k₂ := 4) 4 0 (-2) (-1)
      (by decide) (by decide) (by decide),
    card_biSupportSlice (r := r) (k₁ := 1) (k₂ := 7) 4 0 (-3) (-1)
      (by decide) (by decide) (by decide),
    card_biSupportSlice (r := r) (k₁ := 6) (k₂ := 1) 5 0 (-2) (-1)
      (by decide) (by decide) (by decide),
    Nat.choose_one_right]
  ring

/-- Exact `Set.ncard` formula for $\mathcal{C}(r)$ across $0 \le r \le 8$. -/
theorem ncard_delPezzoConicSet_eq {r : ℕ} (hr : r ≤ 8) :
    (delPezzoConicSet r).ncard =
      r + r.choose 4 + 6 * r.choose 6 +
        r.choose 3 * (r - 3).choose 4 + r.choose 1 * (r - 1).choose 7 +
        r.choose 6 * (r - 6).choose 1 + 1570 * r.choose 8 := by
  rw [← coe_delPezzoConicFinset hr, Set.ncard_coe_finset, card_delPezzoConicFinset hr]

/-- Exact conic bundle class counts $0, 1, 2, 3, 5, 10, 27, 126, 2160$ for $r = 0, \dots, 8$. -/
theorem ncard_delPezzoConicSet_table :
    (delPezzoConicSet 0).ncard = 0 ∧ (delPezzoConicSet 1).ncard = 1 ∧
    (delPezzoConicSet 2).ncard = 2 ∧ (delPezzoConicSet 3).ncard = 3 ∧
    (delPezzoConicSet 4).ncard = 5 ∧ (delPezzoConicSet 5).ncard = 10 ∧
    (delPezzoConicSet 6).ncard = 27 ∧ (delPezzoConicSet 7).ncard = 126 ∧
    (delPezzoConicSet 8).ncard = 2160 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [ncard_delPezzoConicSet_eq (by decide)]; decide)

/-- Non-vacuity witness: there are no conic bundle classes in $\mathbb{I}_{1, 0}$. -/
theorem isEmpty_delPezzoConicSet_zero : IsEmpty (delPezzoConicSet 0) :=
  ⟨fun ⟨C, hC⟩ ↦ by
    have hq := quadratic_le_zero_of_isDelPezzoConicClass (d := C.1) (a := C.2) hC
    have hpos : (0 : ℤ) < (3 * C.1 - 2) ^ 2 := sq_pos_of_ne_zero (by omega)
    push_cast at hq; nlinarith⟩

/-- Non-vacuity witness: for every $r \ge 2$, $\mathcal{C}(r)$ is nontrivial (witnessed by
$H_r - E_{r, 0} \ne H_r - E_{r, 1}$). -/
theorem nontrivial_delPezzoConicSet {r : ℕ} (hr : 2 ≤ r) : Nontrivial (delPezzoConicSet r) :=
  ⟨⟨⟨delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩,
      isDelPezzoConicClass_hyperplane_sub_exceptional r ⟨0, by omega⟩⟩,
    ⟨delPezzoHyperplane r - delPezzoExceptional r ⟨1, by omega⟩,
      isDelPezzoConicClass_hyperplane_sub_exceptional r ⟨1, by omega⟩⟩,
    fun h ↦ by
      have h0 := congr_fun (congrArg (fun x : delPezzoConicSet r ↦ x.1.2) h) ⟨0, by omega⟩
      simp at h0⟩⟩

end EnumerationAndCounts

/-! ### 3. Reducible fiber pairing criterion and standard-pencil decompositions -/

section ReducibleFibersAndPencilDecomp

/-- For a conic bundle class $C$ and a $(-1)$-class $\ell$, the complement $C - \ell$ is a
$(-1)$-class if and only if $B_r(C, \ell) = 0$. -/
theorem isDelPezzoMinusOne_sub_iff_of_isDelPezzoConicClass {r : ℕ}
    {C ℓ : ℤ × (Fin r → ℤ)} (hC : IsDelPezzoConicClass r C)
    (hℓ : IsDelPezzoMinusOne r ℓ) :
    IsDelPezzoMinusOne r (C - ℓ) ↔ delPezzoForm r C ℓ = 0 := by
  have hsymm : delPezzoForm r ℓ C = delPezzoForm r C ℓ := delPezzoForm_comm r ℓ C
  have hself : delPezzoForm r (C - ℓ) (C - ℓ) = -2 * delPezzoForm r C ℓ - 1 := by
    simp only [map_sub, LinearMap.sub_apply, hC.1, hℓ.1, hsymm]; ring
  have hcan : delPezzoForm r (delPezzoCanonical r) (C - ℓ) = -1 := by
    simp only [map_sub, hC.map_canonical, hℓ.2]; norm_num
  rw [isDelPezzoMinusOne_iff, hself, hcan]
  omega

/-- When a $(-1)$-class $\ell$ is orthogonal to a class $C$ ($B_r(C, \ell) = 0$), the pairing of
$\ell$ with $C - \ell$ equals $1$ (in particular, the two components of a reducible fiber of a
conic bundle class intersect with multiplicity $1$). -/
theorem delPezzoForm_left_sub_eq_one_of_isDelPezzoConicClass {r : ℕ}
    {C ℓ : ℤ × (Fin r → ℤ)} (hℓ : IsDelPezzoMinusOne r ℓ) (hpair : delPezzoForm r C ℓ = 0) :
    delPezzoForm r ℓ (C - ℓ) = 1 := by
  have hsymm : delPezzoForm r ℓ C = delPezzoForm r C ℓ := delPezzoForm_comm r ℓ C
  rw [map_sub, hsymm, hpair, hℓ.1]; norm_num

/-- Standard reducible conic decomposition
$\{E_{r, j},\, H_r - E_{r, 0} - E_{r, j}\}$ of the pencil $H_r - E_{r, 0}$ for
$j \in \mathrm{Fin}\,r$. -/
def standardConicDecomp (r : ℕ) (j : Fin r) : Sym2 (ℤ × (Fin r → ℤ)) :=
  s(delPezzoExceptional r j,
    delPezzoHyperplane r - delPezzoExceptional r ⟨0, j.pos⟩ - delPezzoExceptional r j)

/-- Definitional unfolding of `standardConicDecomp r j`. -/
theorem standardConicDecomp_def (r : ℕ) (j : Fin r) :
    standardConicDecomp r j =
      s(delPezzoExceptional r j,
        delPezzoHyperplane r - delPezzoExceptional r ⟨0, j.pos⟩ -
          delPezzoExceptional r j) := rfl

/-- The map `standardConicDecomp r` is injective on `Fin r`. -/
theorem injective_standardConicDecomp (r : ℕ) : Function.Injective (standardConicDecomp r) := by
  intro j₁ j₂ h
  rw [standardConicDecomp_def, standardConicDecomp_def, Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · have := congr_fun (congrArg Prod.snd h1) j₁
    by_contra hne
    simp [hne] at this
  · have := congrArg Prod.fst h1
    simp at this

/-- For every $j \in \mathrm{Fin}\,r$ with $j \ne 0$, both components of
`standardConicDecomp r j` are Castelnuovo $(-1)$-classes. -/
theorem isDelPezzoMinusOne_of_mem_standardConicDecomp {r : ℕ} {j : Fin r} (hj : j.val ≠ 0)
    {ℓ : ℤ × (Fin r → ℤ)} (hℓ : ℓ ∈ standardConicDecomp r j) :
    IsDelPezzoMinusOne r ℓ := by
  rw [standardConicDecomp_def, Sym2.mem_iff] at hℓ
  rcases hℓ with rfl | rfl
  · exact isDelPezzoMinusOne_exceptional r j
  · have hC := isDelPezzoConicClass_hyperplane_sub_exceptional r ⟨0, j.pos⟩
    have hj0 : j ≠ ⟨0, j.pos⟩ := fun h ↦ hj (congrArg Fin.val h)
    have hpair : delPezzoForm r (delPezzoHyperplane r - delPezzoExceptional r ⟨0, j.pos⟩)
        (delPezzoExceptional r j) = 0 := by
      simp only [map_sub, LinearMap.sub_apply, delPezzoForm_hyperplane_exceptional,
        delPezzoForm_exceptional_exceptional, hj0.symm, ↓reduceIte, sub_self]
    exact (isDelPezzoMinusOne_sub_iff_of_isDelPezzoConicClass hC
      (isDelPezzoMinusOne_exceptional r j)).mpr hpair

/-- The two components of `standardConicDecomp r j` sum to $H_r - E_{r, 0}$. -/
@[simp] theorem sum_standardConicDecomp {r : ℕ} (j : Fin r) :
    (standardConicDecomp r j).lift ⟨(· + ·), fun _ _ ↦ add_comm _ _⟩ =
      delPezzoHyperplane r - delPezzoExceptional r ⟨0, j.pos⟩ := by
  rw [standardConicDecomp_def, Sym2.lift_mk]
  exact add_sub_cancel _ _

/-- Distinct reducible fibers `standardConicDecomp r j₁` and `standardConicDecomp r j₂`
($j_1 \ne j_2$, $j_1, j_2 \ne 0$) are mutually orthogonal under $B_r$. -/
theorem delPezzoForm_eq_zero_of_mem_standardConicDecomp {r : ℕ} {j₁ j₂ : Fin r}
    (hj₁ : j₁.val ≠ 0) (hj₂ : j₂.val ≠ 0) (hne : j₁ ≠ j₂)
    {ℓ₁ ℓ₂ : ℤ × (Fin r → ℤ)}
    (h₁ : ℓ₁ ∈ standardConicDecomp r j₁) (h₂ : ℓ₂ ∈ standardConicDecomp r j₂) :
    delPezzoForm r ℓ₁ ℓ₂ = 0 := by
  have hj₁0 : j₁ ≠ ⟨0, j₁.pos⟩ := fun h ↦ hj₁ (congrArg Fin.val h)
  have hj₂0 : j₂ ≠ ⟨0, j₂.pos⟩ := fun h ↦ hj₂ (congrArg Fin.val h)
  rw [standardConicDecomp_def, Sym2.mem_iff] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · simp only [delPezzoForm_exceptional_exceptional, hne, ↓reduceIte]
  · simp only [map_sub, delPezzoForm_exceptional_hyperplane,
      delPezzoForm_exceptional_exceptional, hne, hj₁0, ↓reduceIte, sub_self]
  · simp only [map_sub, LinearMap.sub_apply, delPezzoForm_hyperplane_exceptional,
      delPezzoForm_exceptional_exceptional, hne, hj₂0.symm, ↓reduceIte, sub_self]
  · simp only [map_sub, LinearMap.sub_apply, delPezzoForm_hyperplane_self,
      delPezzoForm_hyperplane_exceptional, delPezzoForm_exceptional_hyperplane,
      delPezzoForm_exceptional_exceptional, hne, hj₁0, hj₂0.symm, ↓reduceIte]; norm_num

private lemma standardConicDecomp_of_add_eq {r : ℕ} {i₀ : Fin r}
    {ℓ₁ ℓ₂ : ℤ × (Fin r → ℤ)} (h₁ : IsDelPezzoMinusOne r ℓ₁)
    (h₂ : IsDelPezzoMinusOne r ℓ₂)
    (hsum : ℓ₁ + ℓ₂ = delPezzoHyperplane r - delPezzoExceptional r i₀) :
    ∃ j : Fin r, j ≠ i₀ ∧
      s(ℓ₁, ℓ₂) = s(delPezzoExceptional r j,
        delPezzoHyperplane r - delPezzoExceptional r i₀ - delPezzoExceptional r j) := by
  rcases ℓ₁ with ⟨d₁, a₁⟩
  rcases ℓ₂ with ⟨d₂, a₂⟩
  obtain ⟨hs1₁, hs2₁⟩ := sum_and_sum_sq_of_isDelPezzoMinusOne h₁
  obtain ⟨hs1₂, hs2₂⟩ := sum_and_sum_sq_of_isDelPezzoMinusOne h₂
  have hd_sum : d₁ + d₂ = 1 := congrArg Prod.fst hsum
  have ha_sum : ∀ i : Fin r,
      a₁ i + a₂ i = -(Pi.single i₀ (1 : ℤ) : Fin r → ℤ) i := fun i ↦ by
    simpa [delPezzoHyperplane_def, delPezzoExceptional_def] using
      congr_fun (congrArg Prod.snd hsum) i
  have hsq_diff : ∑ i : Fin r, a₂ i ^ 2 - ∑ i : Fin r, a₁ i ^ 2 = 2 * a₁ i₀ + 1 := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : ∑ i ∈ Finset.univ.erase i₀, (a₂ i ^ 2 - a₁ i ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have := ha_sum i; simp [hne] at this
        rw [show a₂ i = -a₁ i by omega]; ring
    have hi₀ := ha_sum i₀; simp at hi₀
    rw [h0, add_zero, show a₂ i₀ = -1 - a₁ i₀ by omega]; ring
  have hai₀ : a₁ i₀ = -d₁ := by
    have : d₂ = 1 - d₁ := by omega
    rw [hs2₁, hs2₂, this] at hsq_diff; linarith
  have hrest_sq : ∑ i ∈ Finset.univ.erase i₀, a₁ i ^ 2 = 1 := by
    have hfull := Finset.add_sum_erase (Finset.univ : Finset (Fin r))
      (fun i ↦ a₁ i ^ 2) (Finset.mem_univ i₀)
    rw [hs2₁, hai₀] at hfull; linarith
  obtain ⟨j, hj_mem, hj_ne⟩ : ∃ j ∈ Finset.univ.erase i₀, a₁ j ^ 2 ≠ 0 := by
    by_contra! h0; have := Finset.sum_eq_zero h0; omega
  have hji₀ : j ≠ i₀ := (Finset.mem_erase.mp hj_mem).1
  have haj_sq : a₁ j ^ 2 = 1 := by
    have := Finset.single_le_sum (fun i _ ↦ sq_nonneg (a₁ i)) hj_mem
    have : 0 < a₁ j ^ 2 := sq_pos_of_ne_zero (fun h : a₁ j = 0 ↦ hj_ne (by simp [h]))
    omega
  have ha_rest : ∀ i : Fin r, i ≠ i₀ → i ≠ j → a₁ i = 0 := fun i hi0 hij ↦ by
    have hsplit := Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ a₁ i ^ 2) hj_mem
    have hrest2_0 : ∑ k ∈ (Finset.univ.erase i₀).erase j, a₁ k ^ 2 = 0 := by
      rw [hrest_sq, haj_sq] at hsplit; omega
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sq_nonneg (a₁ k)).mp hrest2_0 i (Finset.mem_erase.mpr
        ⟨hij, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩⟩))
  have hsum_eq : ∑ i : Fin r, a₁ i = a₁ i₀ + a₁ j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ hj_mem,
      Finset.sum_eq_zero (fun i hi ↦ ha_rest i
        (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        (Finset.mem_erase.mp hi).1), add_zero]
  have haj_cases : a₁ j = 1 ∨ a₁ j = -1 := by
    have : (a₁ j - 1) * (a₁ j + 1) = 0 := by linear_combination haj_sq
    rcases mul_eq_zero.mp this with h | h <;> omega
  have hℓ₂_sub : (d₂, a₂) =
      (delPezzoHyperplane r - delPezzoExceptional r i₀) - (d₁, a₁) :=
    eq_sub_of_add_eq' hsum
  refine ⟨j, hji₀, ?_⟩
  rcases haj_cases with haj1 | hajm1
  · have hd₁0 : d₁ = 0 := by omega
    have hℓ₁ : (d₁, a₁) = delPezzoExceptional r j :=
      Prod.ext hd₁0 (funext fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp [haj1]
        · by_cases hii₀ : i = i₀
          · subst hii₀; simp [hij, hai₀, hd₁0]
          · simp [hij, ha_rest i hii₀ hij])
    rw [hℓ₁, hℓ₂_sub, hℓ₁]
  · have hd₁1 : d₁ = 1 := by omega
    have hℓ₁ : (d₁, a₁) =
        delPezzoHyperplane r - delPezzoExceptional r i₀ - delPezzoExceptional r j :=
      Prod.ext (by simp [hd₁1]) (funext fun i ↦ by
        by_cases hii₀ : i = i₀
        · subst hii₀; simp [hai₀, hd₁1, hji₀.symm]
        · by_cases hij : i = j
          · subst hij; simp [hii₀, hajm1]
          · simp [hii₀, hij, ha_rest i hii₀ hij])
    rw [hℓ₁, hℓ₂_sub, hℓ₁, sub_sub_cancel, Sym2.eq_swap]

/-- Exhaustiveness of `standardConicDecomp`: an unordered pair $p \in \mathrm{Sym}^2(M_r)$
consists of Castelnuovo $(-1)$-classes summing to $H_r - E_{r, 0}$ if and only if
$p = \mathrm{standardConicDecomp}(r, j)$ for some $j \in \mathrm{Fin}\,r$ with $j \ne 0$. -/
theorem mem_standardConicDecomp_iff_of_sum_eq {r : ℕ} (hr : 1 ≤ r)
    {p : Sym2 (ℤ × (Fin r → ℤ))} :
    ((∀ ℓ ∈ p, IsDelPezzoMinusOne r ℓ) ∧
        p.lift ⟨(· + ·), fun _ _ ↦ add_comm _ _⟩ =
          delPezzoHyperplane r - delPezzoExceptional r ⟨0, hr⟩) ↔
      ∃ j : Fin r, j.val ≠ 0 ∧ p = standardConicDecomp r j := by
  refine ⟨fun ⟨hm, hsum⟩ ↦ ?_, ?_⟩
  · induction p using Sym2.ind with | h ℓ₁ ℓ₂ =>
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Sym2.lift_mk] at hm hsum
    obtain ⟨j, hji₀, hp⟩ := standardConicDecomp_of_add_eq hm.1 hm.2 hsum
    exact ⟨j, fun h0 ↦ hji₀ (Fin.ext h0), hp⟩
  · rintro ⟨j, hj0, rfl⟩
    exact ⟨fun ℓ hℓ ↦ isDelPezzoMinusOne_of_mem_standardConicDecomp hj0 hℓ,
      sum_standardConicDecomp j⟩

/-- For every $r \ge 1$, the standard conic pencil $H_r - E_{r, 0}$ admits exactly $r - 1$
unordered decompositions into two Castelnuovo $(-1)$-classes. -/
theorem ncard_standardConicDecomp_set_eq {r : ℕ} (hr : 1 ≤ r) :
    ({p : Sym2 (ℤ × (Fin r → ℤ)) | (∀ ℓ ∈ p, IsDelPezzoMinusOne r ℓ) ∧
        p.lift ⟨(· + ·), fun _ _ ↦ add_comm _ _⟩ =
          delPezzoHyperplane r - delPezzoExceptional r ⟨0, hr⟩}).ncard = r - 1 := by
  let F : Finset (Sym2 (ℤ × (Fin r → ℤ))) :=
    ((Finset.univ : Finset (Fin r)).filter fun j ↦ j.val ≠ 0).image (standardConicDecomp r)
  have hcoe : (F : Set (Sym2 (ℤ × (Fin r → ℤ)))) =
      {p : Sym2 (ℤ × (Fin r → ℤ)) | (∀ ℓ ∈ p, IsDelPezzoMinusOne r ℓ) ∧
        p.lift ⟨(· + ·), fun _ _ ↦ add_comm _ _⟩ =
          delPezzoHyperplane r - delPezzoExceptional r ⟨0, hr⟩} := by
    ext p
    rw [Finset.mem_coe, Set.mem_ofPred_eq, mem_standardConicDecomp_iff_of_sum_eq hr]
    simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hp⟩ ↦ ⟨j, hj, hp.symm⟩,
      fun ⟨j, hj, hp⟩ ↦ ⟨j, hj, hp.symm⟩⟩
  rw [← hcoe, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (injective_standardConicDecomp r)]
  have hfilt : ((Finset.univ : Finset (Fin r)).filter fun j ↦ j.val ≠ 0) =
      Finset.univ.erase ⟨0, hr⟩ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun hj ↦ ⟨fun h ↦ hj (congrArg Fin.val h), trivial⟩,
      fun ⟨hj, _⟩ h0 ↦ hj (Fin.ext h0)⟩
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

end ReducibleFibersAndPencilDecomp

/-! ### 4. Conic classes containing an exceptional $(r - 2)$-tuple -/

section ExceptionalPencilUniqueness

/-- Uniform exceptional $(r - 2)$-tuple pencil uniqueness (all $r \ge 2$):
a conic bundle class $C \in \mathcal{C}(r)$ satisfies $C - E_{r, i} \in \mathcal{E}(r)$
for every $i \ge 2$ (equivalently $B_r(C, E_{r, i}) = 0$ for all $i \ge 2$) if and only if
$C = H_r - E_{r, 0}$ or $C = H_r - E_{r, 1}$. -/
theorem isDelPezzoConicClass_standard_exceptional_iff {r : ℕ} (hr : 2 ≤ r)
    (C : ℤ × (Fin r → ℤ)) :
    (IsDelPezzoConicClass r C ∧
        ∀ i : Fin r, 2 ≤ i.val → IsDelPezzoMinusOne r (C - delPezzoExceptional r i)) ↔
      (C = delPezzoHyperplane r - delPezzoExceptional r ⟨0, by omega⟩ ∨
        C = delPezzoHyperplane r - delPezzoExceptional r ⟨1, by omega⟩) := by
  refine ⟨fun ⟨hC, hsub⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases C with ⟨d, a⟩
    have ha_zero : ∀ i : Fin r, 2 ≤ i.val → a i = 0 := fun i hi ↦ by
      have hpair := (isDelPezzoMinusOne_sub_iff_of_isDelPezzoConicClass hC
        (isDelPezzoMinusOne_exceptional r i)).mp (hsub i hi)
      simpa [delPezzoForm_apply, Pi.single_apply] using hpair
    obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoConicClass hC
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
      have := congrArg Fin.val h; simp [i₀, i₁] at this
    have hsplit_sum : ∀ f : Fin r → ℤ, (∀ i : Fin r, 2 ≤ i.val → f i = 0) →
        ∑ i : Fin r, f i = f i₀ + f i₁ := fun f hf ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩),
        Finset.sum_eq_zero (fun i hi ↦ hf i (by
          have h1 := (Finset.mem_erase.mp hi).1
          have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          have h1v : i.val ≠ 1 := fun hv ↦ h1 (Fin.ext hv)
          have h0v : i.val ≠ 0 := fun hv ↦ h2 (Fin.ext hv)
          omega)), add_zero]
    have ha01_sum : a i₀ + a i₁ = 2 - 3 * d := by
      rw [← hsplit_sum a ha_zero, hs1]
    have ha01_sq : a i₀ ^ 2 + a i₁ ^ 2 = d ^ 2 := by
      rw [← hsplit_sum (fun i ↦ a i ^ 2) (fun i hi ↦ by rw [ha_zero i hi]; simp), hs2]
    have hcs2 : (a i₀ + a i₁) ^ 2 ≤ 2 * (a i₀ ^ 2 + a i₁ ^ 2) := by
      nlinarith [sq_nonneg (a i₀ - a i₁)]
    rw [ha01_sum, ha01_sq] at hcs2
    have hd1 : d = 1 := by nlinarith
    obtain ⟨k, hk⟩ := eq_hyperplane_sub_exceptional_of_isDelPezzoConicClass hC hd1
    have hlt2 : k.val < 2 := by
      by_contra hge
      have h0 := ha_zero k (by omega)
      have h1 := congr_fun (congrArg Prod.snd hk) k
      simp [h0] at h1
    rcases show k = i₀ ∨ k = i₁ by
        rcases show k.val = 0 ∨ k.val = 1 by omega with h | h <;>
          [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)] with rfl | rfl
    · exact Or.inl hk
    · exact Or.inr hk
  · have hback : ∀ k : Fin r, k.val < 2 →
        IsDelPezzoConicClass r (delPezzoHyperplane r - delPezzoExceptional r k) ∧
        ∀ i : Fin r, 2 ≤ i.val → IsDelPezzoMinusOne r
          (delPezzoHyperplane r - delPezzoExceptional r k - delPezzoExceptional r i) :=
      fun k hk ↦ ⟨isDelPezzoConicClass_hyperplane_sub_exceptional r k, fun i hi ↦ by
        refine (isDelPezzoMinusOne_sub_iff_of_isDelPezzoConicClass
          (isDelPezzoConicClass_hyperplane_sub_exceptional r k)
          (isDelPezzoMinusOne_exceptional r i)).mpr ?_
        have hne : k ≠ i := fun heq ↦ by subst heq; omega
        simp only [map_sub, LinearMap.sub_apply, delPezzoForm_hyperplane_exceptional,
          delPezzoForm_exceptional_exceptional, hne, ↓reduceIte, sub_self]⟩
    rcases h with rfl | rfl
    · exact hback ⟨0, by omega⟩ (by simp)
    · exact hback ⟨1, by omega⟩ (by simp)

end ExceptionalPencilUniqueness

end AlgebraicGeometry
