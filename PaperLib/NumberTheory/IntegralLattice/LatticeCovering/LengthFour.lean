module

public import PaperLib.NumberTheory.IntegralLattice.LatticeCovering.Minimal

import Mathlib.Tactic.NormNum

/-!
# Classification of Minimal Lattice Coverings of Length at Most Four

This module classifies all minimal lattice coverings of $\mathbb{Z}^2$ of length $k \le 4$ up to
permutation of their components:
1. Length $k = 1$: the trivial covering $\{\mathbb{Z}^2\}$.
2. Length $k = 2$: none exist.
3. Length $k = 3$: a unique minimal covering of three index-$2$ lattices.
4. Length $k = 4$: four minimal coverings, three with indices $(2, 2, 4, 4)$ (up to order) and one
   with indices $(3, 3, 3, 3)$.

## Main declarations

* `NumberTheory.LatticeCovering.coveringOne`, `coveringThree`, `coveringFourA`,
  `coveringFourB`, `coveringFourC`, `coveringFourD`: the six canonical minimal coverings of
  $\mathbb{Z}^2$ of length $\le 4$.
* `NumberTheory.LatticeCovering.isMinimalLatticeCovering_coveringOne`,
  `isMinimalLatticeCovering_coveringThree`, `isMinimalLatticeCovering_coveringFourA`,
  `isMinimalLatticeCovering_coveringFourB`, `isMinimalLatticeCovering_coveringFourC`,
  `isMinimalLatticeCovering_coveringFourD`: minimality of all six canonical coverings.
* `NumberTheory.LatticeCovering.not_isMinimalLatticeCovering_two`: no minimal lattice covering
  has length $2$.
* `NumberTheory.LatticeCovering.eq_coveringThree_of_isMinimalLatticeCovering`: every minimal
  lattice covering of length $3$ is a permutation of `coveringThree`.
* `NumberTheory.LatticeCovering.eq_coveringFour_of_isMinimalLatticeCovering`: every minimal
  lattice covering of length $4$ is a permutation of `coveringFourA`, `coveringFourB`,
  `coveringFourC`, or `coveringFourD`.
-/

@[expose] public section

namespace NumberTheory.LatticeCovering

open Matrix

/-! ### Helper bridges between column-generated lattices and congruence lattices -/

private lemma mem_spanCols_iff_exists (a b c d : ℤ) (v : Fin 2 → ℤ) :
    v ∈ spanCols a b c d ↔ ∃ x y : ℤ, x * a + y * c = v 0 ∧ x * b + y * d = v 1 := by
  rw [mem_spanCols_iff]
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨x, y, by simp [mul_comm], by simp [mul_comm]⟩
  · rintro ⟨x, y, h0, h1⟩
    refine ⟨x, y, ?_⟩
    ext i
    fin_cases i
    · simpa [mul_comm] using h0
    · simpa [mul_comm] using h1

private lemma not_mem_spanCols {a b c d u v : ℤ}
    (h : ∀ x y : ℤ, ¬ (x * a + y * c = u ∧ x * b + y * d = v)) :
    ![u, v] ∉ spanCols a b c d := by
  rw [mem_spanCols_iff_exists]
  rintro ⟨x, y, h0, h1⟩
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at h0 h1
  exact h x y ⟨h0, h1⟩

private lemma mem_spanCols_witness {a b c d u v : ℤ} (x y : ℤ)
    (h0 : x * a + y * c = u) (h1 : x * b + y * d = v) :
    ![u, v] ∈ spanCols a b c d := by
  rw [mem_spanCols_iff_exists]
  exact ⟨x, y, by simpa using h0, by simpa using h1⟩

private lemma spanCols_one_left_eq_modLattice (b : ℤ) (m : ℕ) :
    spanCols 1 b 0 m = modLattice (-b) 1 m := by
  ext v
  rw [mem_spanCols_iff_exists, mem_modLattice_iff_dvd]
  constructor
  · rintro ⟨x, y, hx, hy⟩
    simp only [mul_one] at hx hy
    have hx0 : x = v 0 := by linarith
    refine ⟨y, ?_⟩
    subst hx0
    linarith
  · rintro ⟨k, hk⟩
    exact ⟨v 0, k, by ring, by linarith⟩

private lemma spanCols_diag_right_eq_modLattice (m : ℕ) :
    spanCols m 0 0 1 = modLattice 1 0 m := by
  ext v
  rw [mem_spanCols_iff_exists, mem_modLattice_iff_dvd]
  constructor
  · rintro ⟨x, y, hx, hy⟩
    simp only [mul_one] at hx hy
    have hy1 : y = v 1 := by linarith
    refine ⟨x, ?_⟩
    subst hy1
    linarith
  · rintro ⟨k, hk⟩
    exact ⟨k, v 1, by linarith, by ring⟩

private lemma spanCols_two_one_zero_two_eq_modLattice :
    spanCols 2 1 0 2 = modLattice 1 (-2) 4 := by
  ext v
  rw [mem_spanCols_iff_exists, mem_modLattice_iff_dvd]
  constructor
  · rintro ⟨x, y, hx, hy⟩
    simp only [mul_one] at hx hy
    have hx0 : x * 2 = v 0 := by linarith
    have hy1 : x + y * 2 = v 1 := by linarith
    refine ⟨-y, ?_⟩
    simp only [one_mul, neg_mul, Nat.cast_ofNat]
    linarith
  · rintro ⟨k, hk⟩
    simp only [one_mul, neg_mul, Nat.cast_ofNat] at hk
    refine ⟨2 * k + v 1, -k, ?_, ?_⟩
    · linarith
    · ring

private lemma not_mem_of_det_pm_one {K : AddSubgroup (Fin 2 → ℤ)} (hK : K ≠ ⊤)
    {a b c d : ℤ} (hab : ![a, b] ∈ K) (hdet : (a * d - b * c).natAbs = 1) :
    ![c, d] ∉ K := by
  intro hcd
  apply hK
  rw [eq_top_iff, ← spanCols_eq_top_of_natAbs_det_eq_one hdet]
  intro w hw
  rw [mem_spanCols_iff] at hw
  rcases hw with ⟨r, s, rfl⟩
  exact K.add_mem (K.zsmul_mem hab r) (K.zsmul_mem hcd s)

private lemma le_spanCols_of_mem {a b c d : ℤ} {K : AddSubgroup (Fin 2 → ℤ)}
    (hab : ![a, b] ∈ K) (hcd : ![c, d] ∈ K) :
    spanCols a b c d ≤ K := by
  intro w hw
  rw [mem_spanCols_iff] at hw
  rcases hw with ⟨r, s, rfl⟩
  exact K.add_mem (K.zsmul_mem hab r) (K.zsmul_mem hcd s)

private lemma eq_top_of_unit_basis {K : AddSubgroup (Fin 2 → ℤ)}
    (h10 : ![1, 0] ∈ K) (h01 : ![0, 1] ∈ K) : K = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ by
    have htop := spanCols_eq_top_of_natAbs_det_eq_one (a := 1) (b := 0) (c := 0) (d := 1)
      (by decide)
    exact le_spanCols_of_mem h10 h01 (htop ▸ trivial)

private lemma sub_mem_vec {K : AddSubgroup (Fin 2 → ℤ)} {a b c d e f : ℤ}
    (hab : ![a, b] ∈ K) (hcd : ![c, d] ∈ K) (h0 : a - c = e) (h1 : b - d = f) :
    ![e, f] ∈ K := by
  have heq : (![e, f] : Fin 2 → ℤ) = ![a, b] - ![c, d] := by
    ext i
    fin_cases i
    · simpa using h0.symm
    · simpa using h1.symm
  rw [heq]
  exact K.sub_mem hab hcd

private lemma add_mem_vec {K : AddSubgroup (Fin 2 → ℤ)} {a b c d e f : ℤ}
    (hab : ![a, b] ∈ K) (hcd : ![c, d] ∈ K) (h0 : a + c = e) (h1 : b + d = f) :
    ![e, f] ∈ K := by
  have heq : (![e, f] : Fin 2 → ℤ) = ![a, b] + ![c, d] := by
    ext i
    fin_cases i
    · simpa using h0.symm
    · simpa using h1.symm
  rw [heq]
  exact K.add_mem hab hcd

private lemma zsmul_sub_mem_vec {K : AddSubgroup (Fin 2 → ℤ)} (k : ℤ) {a b c d e f : ℤ}
    (hab : ![a, b] ∈ K) (hcd : ![c, d] ∈ K) (h0 : k * a - c = e) (h1 : k * b - d = f) :
    ![e, f] ∈ K := by
  have heq : (![e, f] : Fin 2 → ℤ) = k • ![a, b] - ![c, d] := by
    ext i
    fin_cases i
    · simpa using h0.symm
    · simpa using h1.symm
  rw [heq]
  exact K.sub_mem (K.zsmul_mem hab k) hcd

private lemma sub_zsmul_mem_vec {K : AddSubgroup (Fin 2 → ℤ)} {a b c d e f : ℤ} (k : ℤ)
    (hab : ![a, b] ∈ K) (hcd : ![c, d] ∈ K) (h0 : a - k * c = e) (h1 : b - k * d = f) :
    ![e, f] ∈ K := by
  have heq : (![e, f] : Fin 2 → ℤ) = ![a, b] - k • ![c, d] := by
    ext i
    fin_cases i
    · simpa using h0.symm
    · simpa using h1.symm
  rw [heq]
  exact K.sub_mem hab (K.zsmul_mem hcd k)

private lemma forall_fin_three (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma forall_fin_four (P : Fin 4 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma exists_fin_three (P : Fin 3 → Prop) :
    (∃ i : Fin 3, P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

private lemma exists_fin_four (P : Fin 4 → Prop) :
    (∃ i : Fin 4, P i) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))
  · rintro (h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

private lemma exists_mem_fin_three {L : Fin 3 → AddSubgroup (Fin 2 → ℤ)} {x : Fin 2 → ℤ}
    (h : x ∈ L 0 ∨ x ∈ L 1 ∨ x ∈ L 2) : ∃ i ∈ Finset.univ, x ∈ L i := by
  obtain ⟨i, hi⟩ := (exists_fin_three fun j ↦ x ∈ L j).mpr h
  exact ⟨i, Finset.mem_univ i, hi⟩

private lemma exists_mem_fin_four {L : Fin 4 → AddSubgroup (Fin 2 → ℤ)} {x : Fin 2 → ℤ}
    (h : x ∈ L 0 ∨ x ∈ L 1 ∨ x ∈ L 2 ∨ x ∈ L 3) : ∃ i ∈ Finset.univ, x ∈ L i := by
  obtain ⟨i, hi⟩ := (exists_fin_four fun j ↦ x ∈ L j).mpr h
  exact ⟨i, Finset.mem_univ i, hi⟩

private lemma mem_three_or_of_covering {L : Fin 3 → AddSubgroup (Fin 2 → ℤ)}
    (h : IsLatticeCovering Finset.univ L) (x : Fin 2 → ℤ) :
    x ∈ L 0 ∨ x ∈ L 1 ∨ x ∈ L 2 := by
  obtain ⟨i, _, hx⟩ := h.exists_mem x
  exact (exists_fin_three fun j ↦ x ∈ L j).mp ⟨i, hx⟩

private lemma mem_four_or_of_covering {L : Fin 4 → AddSubgroup (Fin 2 → ℤ)}
    (h : IsLatticeCovering Finset.univ L) (x : Fin 2 → ℤ) :
    x ∈ L 0 ∨ x ∈ L 1 ∨ x ∈ L 2 ∨ x ∈ L 3 := by
  obtain ⟨i, _, hx⟩ := h.exists_mem x
  exact (exists_fin_four fun j ↦ x ∈ L j).mp ⟨i, hx⟩

private lemma spanCols_le_closure_diff {n : ℕ} {L : Fin n → AddSubgroup (Fin 2 → ℤ)}
    (i : Fin n) (a b c d u₀ u₁ v₀ v₁ : ℤ)
    (ha : ![a, b] ∈ spanCols u₀ u₁ v₀ v₁) (hc : ![c, d] ∈ spanCols u₀ u₁ v₀ v₁)
    (hu_in : ![u₀, u₁] ∈ L i) (hv_in : ![v₀, v₁] ∈ L i)
    (hu_out : ∀ j : Fin n, j ≠ i → ![u₀, u₁] ∉ L j)
    (hv_out : ∀ j : Fin n, j ≠ i → ![v₀, v₁] ∉ L j) :
    spanCols a b c d ≤
      AddSubgroup.closure
        {x : Fin 2 → ℤ | x ∈ L i ∧ ∀ j ∈ (Finset.univ : Finset (Fin n)), j ≠ i → x ∉ L j} := by
  refine (le_spanCols_of_mem ha hc).trans (le_spanCols_of_mem ?_ ?_)
  · exact AddSubgroup.subset_closure ⟨hu_in, fun j _ hji ↦ hu_out j hji⟩
  · exact AddSubgroup.subset_closure ⟨hv_in, fun j _ hji ↦ hv_out j hji⟩

private lemma not_mem_fin {n : ℕ} {L : Fin n → AddSubgroup (Fin 2 → ℤ)} {i : Fin n} {u v : ℤ}
    (h : ∀ j : Fin n, j ≠ i → ∃ a b c d : ℤ,
      L j = spanCols a b c d ∧ ∀ x y : ℤ, ¬ (x * a + y * c = u ∧ x * b + y * d = v)) :
    ∀ j : Fin n, j ≠ i → ![u, v] ∉ L j := by
  intro j hj
  obtain ⟨a, b, c, d, hLj, hxy⟩ := h j hj
  rw [hLj]
  exact not_mem_spanCols hxy

private lemma spanCols_le_closure_diff_one_left {n : ℕ} {L : Fin n → AddSubgroup (Fin 2 → ℤ)}
    (i : Fin n) (m : ℤ) (hLi : L i = spanCols 1 0 0 m)
    (hout : ∀ j : Fin n, j ≠ i → ∃ a b c d : ℤ, L j = spanCols a b c d ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = 1 ∧ x * b + y * d = 0)) ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = 1 ∧ x * b + y * d = m))) :
    spanCols 1 0 0 m ≤
      AddSubgroup.closure
        {x : Fin 2 → ℤ | x ∈ L i ∧ ∀ j ∈ (Finset.univ : Finset (Fin n)), j ≠ i → x ∉ L j} :=
  spanCols_le_closure_diff i 1 0 0 m 1 0 1 m
    (mem_spanCols_witness 1 0 (by norm_num) (by norm_num))
    (mem_spanCols_witness (-1) 1 (by norm_num) (by norm_num))
    (hLi ▸ mem_spanCols_witness 1 0 (by norm_num) (by norm_num))
    (hLi ▸ mem_spanCols_witness 1 1 (by norm_num) (by norm_num))
    (not_mem_fin fun j hj ↦
      let ⟨a, b, c, d, hLj, h0, _⟩ := hout j hj
      ⟨a, b, c, d, hLj, h0⟩)
    (not_mem_fin fun j hj ↦
      let ⟨a, b, c, d, hLj, _, hm⟩ := hout j hj
      ⟨a, b, c, d, hLj, hm⟩)

private lemma spanCols_le_closure_diff_diag_right {n : ℕ} {L : Fin n → AddSubgroup (Fin 2 → ℤ)}
    (i : Fin n) (m : ℤ) (hLi : L i = spanCols m 0 0 1)
    (hout : ∀ j : Fin n, j ≠ i → ∃ a b c d : ℤ, L j = spanCols a b c d ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = 0 ∧ x * b + y * d = 1)) ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = m ∧ x * b + y * d = 1))) :
    spanCols m 0 0 1 ≤
      AddSubgroup.closure
        {x : Fin 2 → ℤ | x ∈ L i ∧ ∀ j ∈ (Finset.univ : Finset (Fin n)), j ≠ i → x ∉ L j} :=
  spanCols_le_closure_diff i m 0 0 1 0 1 m 1
    (mem_spanCols_witness (-1) 1 (by norm_num) (by norm_num))
    (mem_spanCols_witness 1 0 (by norm_num) (by norm_num))
    (hLi ▸ mem_spanCols_witness 0 1 (by norm_num) (by norm_num))
    (hLi ▸ mem_spanCols_witness 1 1 (by norm_num) (by norm_num))
    (not_mem_fin fun j hj ↦
      let ⟨a, b, c, d, hLj, h0, _⟩ := hout j hj
      ⟨a, b, c, d, hLj, h0⟩)
    (not_mem_fin fun j hj ↦
      let ⟨a, b, c, d, hLj, _, hm⟩ := hout j hj
      ⟨a, b, c, d, hLj, hm⟩)

private lemma spanCols_le_closure_diff_shift {n : ℕ} {L : Fin n → AddSubgroup (Fin 2 → ℤ)}
    (i : Fin n) (b m : ℤ) (hLi : L i = spanCols 1 b 0 m)
    (hout : ∀ j : Fin n, j ≠ i → ∃ a b' c d : ℤ, L j = spanCols a b' c d ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = 1 ∧ x * b' + y * d = b)) ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = 1 ∧ x * b' + y * d = b - m))) :
    spanCols 1 b 0 m ≤
      AddSubgroup.closure
        {x : Fin 2 → ℤ | x ∈ L i ∧ ∀ j ∈ (Finset.univ : Finset (Fin n)), j ≠ i → x ∉ L j} :=
  spanCols_le_closure_diff i 1 b 0 m 1 b 1 (b - m)
    (mem_spanCols_witness 1 0 (by norm_num) (by norm_num))
    (mem_spanCols_witness 1 (-1) (by norm_num) (by norm_num))
    (hLi ▸ mem_spanCols_witness 1 0 (by norm_num) (by norm_num))
    (hLi ▸ mem_spanCols_witness 1 (-1) (by norm_num) (by ring))
    (not_mem_fin fun j hj ↦
      let ⟨a, b', c, d, hLj, h0, _⟩ := hout j hj
      ⟨a, b', c, d, hLj, h0⟩)
    (not_mem_fin fun j hj ↦
      let ⟨a, b', c, d, hLj, _, hm⟩ := hout j hj
      ⟨a, b', c, d, hLj, hm⟩)

/-! ### The six canonical minimal lattice coverings of length at most $4$ -/

/-- The unique minimal lattice covering of $\mathbb{Z}^2$ of length $1$, consisting of
$\mathbb{Z}^2$ itself. -/
def coveringOne : Fin 1 → AddSubgroup (Fin 2 → ℤ) :=
  fun _ ↦ spanCols 1 0 0 1

/-- The unique minimal lattice covering of $\mathbb{Z}^2$ of length $3$ (up to permutation),
consisting of the three index-$2$ sublattices. -/
def coveringThree : Fin 3 → AddSubgroup (Fin 2 → ℤ) :=
  ![spanCols 1 0 0 2, spanCols 2 0 0 1, spanCols 1 1 0 2]

/-- The first minimal lattice covering of $\mathbb{Z}^2$ of length $4$, with indices
$(2, 4, 2, 4)$. -/
def coveringFourA : Fin 4 → AddSubgroup (Fin 2 → ℤ) :=
  ![spanCols 1 0 0 2, spanCols 4 0 0 1, spanCols 1 1 0 2, spanCols 2 1 0 2]

/-- The second minimal lattice covering of $\mathbb{Z}^2$ of length $4$, with indices
$(4, 2, 2, 4)$. -/
def coveringFourB : Fin 4 → AddSubgroup (Fin 2 → ℤ) :=
  ![spanCols 1 0 0 4, spanCols 2 0 0 1, spanCols 1 1 0 2, spanCols 1 2 0 4]

/-- The third minimal lattice covering of $\mathbb{Z}^2$ of length $4$, with indices
$(2, 2, 4, 4)$. -/
def coveringFourC : Fin 4 → AddSubgroup (Fin 2 → ℤ) :=
  ![spanCols 1 0 0 2, spanCols 2 0 0 1, spanCols 1 1 0 4, spanCols 1 3 0 4]

/-- The fourth minimal lattice covering of $\mathbb{Z}^2$ of length $4$, with indices
$(3, 3, 3, 3)$. -/
def coveringFourD : Fin 4 → AddSubgroup (Fin 2 → ℤ) :=
  ![spanCols 1 0 0 3, spanCols 3 0 0 1, spanCols 1 1 0 3, spanCols 1 2 0 3]

@[simp]
theorem coveringOne_zero : coveringOne 0 = ⊤ :=
  spanCols_eq_top_of_natAbs_det_eq_one (by decide)

theorem isMinimalLatticeCovering_coveringOne :
    IsMinimalLatticeCovering Finset.univ coveringOne := by
  refine ⟨⟨fun i _ ↦ ?_, fun x ↦ ⟨0, Finset.mem_univ 0, ?_⟩⟩,
    fun i _ M _ hMlt K' hK'i _ hcov ↦ ?_⟩
  · fin_cases i
    change (coveringOne 0).FiniteIndex
    rw [coveringOne_zero]
    infer_instance
  · simp [coveringOne_zero]
  · fin_cases i
    obtain ⟨x, hx⟩ : ∃ x : Fin 2 → ℤ, x ∉ M := by
      by_contra hnot
      push Not at hnot
      exact hMlt.ne ((eq_top_iff.mpr fun x _ ↦ hnot x).trans coveringOne_zero.symm)
    obtain ⟨j, _, hxj⟩ := hcov.exists_mem x
    fin_cases j
    rw [hK'i] at hxj
    exact hx hxj

private lemma isLatticeCovering_coveringThree :
    IsLatticeCovering Finset.univ coveringThree := by
  have h0 : coveringThree 0 = modLattice 0 1 2 := spanCols_one_left_eq_modLattice 0 2
  have h1 : coveringThree 1 = modLattice 1 0 2 := spanCols_diag_right_eq_modLattice 2
  have h2 : coveringThree 2 = modLattice (-1) 1 2 := spanCols_one_left_eq_modLattice 1 2
  refine ⟨fun i _ ↦ ?_, fun x ↦ exists_mem_fin_three ?_⟩
  · refine forall_fin_three (fun j ↦ (coveringThree j).FiniteIndex) ?_ ?_ ?_ i
    · rw [h0]; exact finiteIndex_modLattice 0 1 (by decide)
    · rw [h1]; exact finiteIndex_modLattice 1 0 (by decide)
    · rw [h2]; exact finiteIndex_modLattice (-1) 1 (by decide)
  · rw [h0, h1, h2]
    simp only [Fin.isValue, mem_modLattice_iff_dvd, zero_mul, one_mul,
      zero_add, add_zero, Nat.cast_ofNat, neg_mul]
    omega

private lemma isMinimalLatticeCovering_three_std {L : Fin 3 → AddSubgroup (Fin 2 → ℤ)}
    (hcov : IsLatticeCovering Finset.univ L) (m₀ m₁ b₂ m₂ : ℤ)
    (h0 : L 0 = spanCols 1 0 0 m₀) (h1 : L 1 = spanCols m₁ 0 0 1)
    (h2 : L 2 = spanCols 1 b₂ 0 m₂)
    (c0 : ∀ j : Fin 3, j ≠ 0 → ∃ a b c d : ℤ, L j = spanCols a b c d ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = 1 ∧ x * b + y * d = 0)) ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = 1 ∧ x * b + y * d = m₀)))
    (c1 : ∀ j : Fin 3, j ≠ 1 → ∃ a b c d : ℤ, L j = spanCols a b c d ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = 0 ∧ x * b + y * d = 1)) ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = m₁ ∧ x * b + y * d = 1)))
    (c2 : ∀ j : Fin 3, j ≠ 2 → ∃ a b' c d : ℤ, L j = spanCols a b' c d ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = 1 ∧ x * b' + y * d = b₂)) ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = 1 ∧ x * b' + y * d = b₂ - m₂))) :
    IsMinimalLatticeCovering Finset.univ L :=
  isMinimalLatticeCovering_of_closure_diff hcov fun i _ ↦
    forall_fin_three
      (fun r ↦ L r ≤ AddSubgroup.closure
        {x : Fin 2 → ℤ | x ∈ L r ∧ ∀ j ∈ (Finset.univ : Finset (Fin 3)), j ≠ r → x ∉ L j})
      (h0.le.trans (spanCols_le_closure_diff_one_left 0 m₀ h0 c0))
      (h1.le.trans (spanCols_le_closure_diff_diag_right 1 m₁ h1 c1))
      (h2.le.trans (spanCols_le_closure_diff_shift 2 b₂ m₂ h2 c2)) i

private lemma isMinimalLatticeCovering_four_std {L : Fin 4 → AddSubgroup (Fin 2 → ℤ)}
    (hcov : IsLatticeCovering Finset.univ L) (m₀ m₁ b₂ m₂ b₃ m₃ : ℤ)
    (h0 : L 0 = spanCols 1 0 0 m₀) (h1 : L 1 = spanCols m₁ 0 0 1)
    (h2 : L 2 = spanCols 1 b₂ 0 m₂) (h3 : L 3 = spanCols 1 b₃ 0 m₃)
    (c0 : ∀ j : Fin 4, j ≠ 0 → ∃ a b c d : ℤ, L j = spanCols a b c d ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = 1 ∧ x * b + y * d = 0)) ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = 1 ∧ x * b + y * d = m₀)))
    (c1 : ∀ j : Fin 4, j ≠ 1 → ∃ a b c d : ℤ, L j = spanCols a b c d ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = 0 ∧ x * b + y * d = 1)) ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = m₁ ∧ x * b + y * d = 1)))
    (c2 : ∀ j : Fin 4, j ≠ 2 → ∃ a b' c d : ℤ, L j = spanCols a b' c d ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = 1 ∧ x * b' + y * d = b₂)) ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = 1 ∧ x * b' + y * d = b₂ - m₂)))
    (c3 : ∀ j : Fin 4, j ≠ 3 → ∃ a b' c d : ℤ, L j = spanCols a b' c d ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = 1 ∧ x * b' + y * d = b₃)) ∧
      (∀ x y : ℤ, ¬ (x * a + y * c = 1 ∧ x * b' + y * d = b₃ - m₃))) :
    IsMinimalLatticeCovering Finset.univ L :=
  isMinimalLatticeCovering_of_closure_diff hcov fun i _ ↦
    forall_fin_four
      (fun r ↦ L r ≤ AddSubgroup.closure
        {x : Fin 2 → ℤ | x ∈ L r ∧ ∀ j ∈ (Finset.univ : Finset (Fin 4)), j ≠ r → x ∉ L j})
      (h0.le.trans (spanCols_le_closure_diff_one_left 0 m₀ h0 c0))
      (h1.le.trans (spanCols_le_closure_diff_diag_right 1 m₁ h1 c1))
      (h2.le.trans (spanCols_le_closure_diff_shift 2 b₂ m₂ h2 c2))
      (h3.le.trans (spanCols_le_closure_diff_shift 3 b₃ m₃ h3 c3)) i

private lemma nmw {a b c d u₀ u₁ v₀ v₁ : ℤ}
    (h1 : ∀ x y : ℤ, x * a + y * c = u₀ → x * b + y * d = u₁ → False)
    (h2 : ∀ x y : ℤ, x * a + y * c = v₀ → x * b + y * d = v₁ → False) :
    ∃ a' b' c' d' : ℤ, spanCols a b c d = spanCols a' b' c' d' ∧
      (∀ x y : ℤ, ¬ (x * a' + y * c' = u₀ ∧ x * b' + y * d' = u₁)) ∧
      (∀ x y : ℤ, ¬ (x * a' + y * c' = v₀ ∧ x * b' + y * d' = v₁)) :=
  ⟨a, b, c, d, rfl, fun x y ⟨hx, hy⟩ ↦ h1 x y hx hy, fun x y ⟨hx, hy⟩ ↦ h2 x y hx hy⟩

theorem isMinimalLatticeCovering_coveringThree :
    IsMinimalLatticeCovering Finset.univ coveringThree :=
  isMinimalLatticeCovering_three_std isLatticeCovering_coveringThree 2 2 1 2 rfl rfl rfl
    (fun j h ↦ by fin_cases j <;> first | exact absurd rfl h | exact nmw (by omega) (by omega))
    (fun j h ↦ by fin_cases j <;> first | exact absurd rfl h | exact nmw (by omega) (by omega))
    (fun j h ↦ by fin_cases j <;> first | exact absurd rfl h | exact nmw (by omega) (by omega))

theorem index_coveringThree (i : Fin 3) : (coveringThree i).index = 2 := by
  fin_cases i
  · exact index_spanCols (by decide)
  · exact index_spanCols (by decide)
  · exact index_spanCols (by decide)

theorem isLatticeCovering_coveringFourA :
    IsLatticeCovering Finset.univ coveringFourA := by
  have h0 : coveringFourA 0 = modLattice 0 1 2 := spanCols_one_left_eq_modLattice 0 2
  have h1 : coveringFourA 1 = modLattice 1 0 4 := spanCols_diag_right_eq_modLattice 4
  have h2 : coveringFourA 2 = modLattice (-1) 1 2 := spanCols_one_left_eq_modLattice 1 2
  have h3 : coveringFourA 3 = modLattice 1 (-2) 4 := spanCols_two_one_zero_two_eq_modLattice
  refine ⟨fun i _ ↦ ?_, fun x ↦ exists_mem_fin_four ?_⟩
  · refine forall_fin_four (fun j ↦ (coveringFourA j).FiniteIndex) ?_ ?_ ?_ ?_ i
    · rw [h0]; exact finiteIndex_modLattice 0 1 (by decide)
    · rw [h1]; exact finiteIndex_modLattice 1 0 (by decide)
    · rw [h2]; exact finiteIndex_modLattice (-1) 1 (by decide)
    · rw [h3]; exact finiteIndex_modLattice 1 (-2) (by decide)
  · rw [h0, h1, h2, h3]
    simp only [Fin.isValue, mem_modLattice_iff_dvd, zero_mul, one_mul,
      zero_add, add_zero, Nat.cast_ofNat, neg_mul]
    omega

theorem isMinimalLatticeCovering_coveringFourA :
    IsMinimalLatticeCovering Finset.univ coveringFourA :=
  isMinimalLatticeCovering_of_closure_diff isLatticeCovering_coveringFourA fun i _ ↦
    forall_fin_four
      (fun r ↦ coveringFourA r ≤ AddSubgroup.closure
        {x : Fin 2 → ℤ | x ∈ coveringFourA r ∧
          ∀ j ∈ (Finset.univ : Finset (Fin 4)), j ≠ r → x ∉ coveringFourA j})
      (spanCols_le_closure_diff_one_left 0 2 rfl fun j hj ↦ by
        fin_cases j <;> first | exact absurd rfl hj |
          exact ⟨_, _, _, _, rfl, fun x y ⟨hx, hy⟩ ↦ by omega, fun x y ⟨hx, hy⟩ ↦ by omega⟩)
      (spanCols_le_closure_diff_diag_right 1 4 rfl fun j hj ↦ by
        fin_cases j <;> first | exact absurd rfl hj |
          exact ⟨_, _, _, _, rfl, fun x y ⟨hx, hy⟩ ↦ by omega, fun x y ⟨hx, hy⟩ ↦ by omega⟩)
      (spanCols_le_closure_diff_shift 2 1 2 rfl fun j hj ↦ by
        fin_cases j <;> first | exact absurd rfl hj |
          exact ⟨_, _, _, _, rfl, fun x y ⟨hx, hy⟩ ↦ by omega, fun x y ⟨hx, hy⟩ ↦ by omega⟩)
      (spanCols_le_closure_diff 3 2 1 0 2 2 1 2 3
        (mem_spanCols_witness 1 0 (by norm_num) (by norm_num))
        (mem_spanCols_witness (-1) 1 (by norm_num) (by norm_num))
        (mem_spanCols_witness 1 0 (by norm_num) (by norm_num))
        (mem_spanCols_witness 1 1 (by norm_num) (by norm_num))
        (not_mem_fin fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj |
          exact ⟨_, _, _, _, rfl, fun x y ⟨hx, hy⟩ ↦ by omega⟩)
        (not_mem_fin fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj |
          exact ⟨_, _, _, _, rfl, fun x y ⟨hx, hy⟩ ↦ by omega⟩)) i

theorem isLatticeCovering_coveringFourB :
    IsLatticeCovering Finset.univ coveringFourB := by
  have h0 : coveringFourB 0 = modLattice 0 1 4 := spanCols_one_left_eq_modLattice 0 4
  have h1 : coveringFourB 1 = modLattice 1 0 2 := spanCols_diag_right_eq_modLattice 2
  have h2 : coveringFourB 2 = modLattice (-1) 1 2 := spanCols_one_left_eq_modLattice 1 2
  have h3 : coveringFourB 3 = modLattice (-2) 1 4 := spanCols_one_left_eq_modLattice 2 4
  refine ⟨fun i _ ↦ ?_, fun x ↦ exists_mem_fin_four ?_⟩
  · refine forall_fin_four (fun j ↦ (coveringFourB j).FiniteIndex) ?_ ?_ ?_ ?_ i
    · rw [h0]; exact finiteIndex_modLattice 0 1 (by decide)
    · rw [h1]; exact finiteIndex_modLattice 1 0 (by decide)
    · rw [h2]; exact finiteIndex_modLattice (-1) 1 (by decide)
    · rw [h3]; exact finiteIndex_modLattice (-2) 1 (by decide)
  · rw [h0, h1, h2, h3]
    simp only [Fin.isValue, mem_modLattice_iff_dvd, zero_mul, one_mul,
      zero_add, add_zero, Nat.cast_ofNat, neg_mul]
    omega

theorem isMinimalLatticeCovering_coveringFourB :
    IsMinimalLatticeCovering Finset.univ coveringFourB :=
  isMinimalLatticeCovering_four_std isLatticeCovering_coveringFourB 4 2 1 2 2 4 rfl rfl rfl rfl
    (fun j h ↦ by fin_cases j <;> first | exact absurd rfl h | exact nmw (by omega) (by omega))
    (fun j h ↦ by fin_cases j <;> first | exact absurd rfl h | exact nmw (by omega) (by omega))
    (fun j h ↦ by fin_cases j <;> first | exact absurd rfl h | exact nmw (by omega) (by omega))
    (fun j h ↦ by fin_cases j <;> first | exact absurd rfl h | exact nmw (by omega) (by omega))

theorem isLatticeCovering_coveringFourC :
    IsLatticeCovering Finset.univ coveringFourC := by
  have h0 : coveringFourC 0 = modLattice 0 1 2 := spanCols_one_left_eq_modLattice 0 2
  have h1 : coveringFourC 1 = modLattice 1 0 2 := spanCols_diag_right_eq_modLattice 2
  have h2 : coveringFourC 2 = modLattice (-1) 1 4 := spanCols_one_left_eq_modLattice 1 4
  have h3 : coveringFourC 3 = modLattice (-3) 1 4 := spanCols_one_left_eq_modLattice 3 4
  refine ⟨fun i _ ↦ ?_, fun x ↦ exists_mem_fin_four ?_⟩
  · refine forall_fin_four (fun j ↦ (coveringFourC j).FiniteIndex) ?_ ?_ ?_ ?_ i
    · rw [h0]; exact finiteIndex_modLattice 0 1 (by decide)
    · rw [h1]; exact finiteIndex_modLattice 1 0 (by decide)
    · rw [h2]; exact finiteIndex_modLattice (-1) 1 (by decide)
    · rw [h3]; exact finiteIndex_modLattice (-3) 1 (by decide)
  · rw [h0, h1, h2, h3]
    simp only [Fin.isValue, mem_modLattice_iff_dvd, zero_mul, one_mul,
      zero_add, add_zero, Nat.cast_ofNat, neg_mul]
    omega

theorem isMinimalLatticeCovering_coveringFourC :
    IsMinimalLatticeCovering Finset.univ coveringFourC :=
  isMinimalLatticeCovering_four_std isLatticeCovering_coveringFourC 2 2 1 4 3 4 rfl rfl rfl rfl
    (fun j h ↦ by fin_cases j <;> first | exact absurd rfl h | exact nmw (by omega) (by omega))
    (fun j h ↦ by fin_cases j <;> first | exact absurd rfl h | exact nmw (by omega) (by omega))
    (fun j h ↦ by fin_cases j <;> first | exact absurd rfl h | exact nmw (by omega) (by omega))
    (fun j h ↦ by fin_cases j <;> first | exact absurd rfl h | exact nmw (by omega) (by omega))

theorem isLatticeCovering_coveringFourD :
    IsLatticeCovering Finset.univ coveringFourD := by
  have h0 : coveringFourD 0 = modLattice 0 1 3 := spanCols_one_left_eq_modLattice 0 3
  have h1 : coveringFourD 1 = modLattice 1 0 3 := spanCols_diag_right_eq_modLattice 3
  have h2 : coveringFourD 2 = modLattice (-1) 1 3 := spanCols_one_left_eq_modLattice 1 3
  have h3 : coveringFourD 3 = modLattice (-2) 1 3 := spanCols_one_left_eq_modLattice 2 3
  refine ⟨fun i _ ↦ ?_, fun x ↦ exists_mem_fin_four ?_⟩
  · refine forall_fin_four (fun j ↦ (coveringFourD j).FiniteIndex) ?_ ?_ ?_ ?_ i
    · rw [h0]; exact finiteIndex_modLattice 0 1 (by decide)
    · rw [h1]; exact finiteIndex_modLattice 1 0 (by decide)
    · rw [h2]; exact finiteIndex_modLattice (-1) 1 (by decide)
    · rw [h3]; exact finiteIndex_modLattice (-2) 1 (by decide)
  · rw [h0, h1, h2, h3]
    simp only [Fin.isValue, mem_modLattice_iff_dvd, zero_mul, one_mul,
      zero_add, add_zero, Nat.cast_ofNat, neg_mul]
    have h0m : x 0 % 3 = 0 ∨ x 0 % 3 = 1 ∨ x 0 % 3 = 2 := by omega
    have h1m : x 1 % 3 = 0 ∨ x 1 % 3 = 1 ∨ x 1 % 3 = 2 := by omega
    rcases h0m with h0m | h0m | h0m <;> rcases h1m with h1m | h1m | h1m <;> omega

theorem isMinimalLatticeCovering_coveringFourD :
    IsMinimalLatticeCovering Finset.univ coveringFourD :=
  isMinimalLatticeCovering_four_std isLatticeCovering_coveringFourD 3 3 1 3 2 3 rfl rfl rfl rfl
    (fun j h ↦ by fin_cases j <;> first | exact absurd rfl h | exact nmw (by omega) (by omega))
    (fun j h ↦ by fin_cases j <;> first | exact absurd rfl h | exact nmw (by omega) (by omega))
    (fun j h ↦ by fin_cases j <;> first | exact absurd rfl h | exact nmw (by omega) (by omega))
    (fun j h ↦ by fin_cases j <;> first | exact absurd rfl h | exact nmw (by omega) (by omega))

theorem index_coveringFourA :
    (coveringFourA 0).index = 2 ∧ (coveringFourA 1).index = 4 ∧
      (coveringFourA 2).index = 2 ∧ (coveringFourA 3).index = 4 := by
  refine ⟨index_spanCols (by decide), index_spanCols (by decide),
    index_spanCols (by decide), index_spanCols (by decide)⟩

theorem index_coveringFourB :
    (coveringFourB 0).index = 4 ∧ (coveringFourB 1).index = 2 ∧
      (coveringFourB 2).index = 2 ∧ (coveringFourB 3).index = 4 := by
  refine ⟨index_spanCols (by decide), index_spanCols (by decide),
    index_spanCols (by decide), index_spanCols (by decide)⟩

theorem index_coveringFourC :
    (coveringFourC 0).index = 2 ∧ (coveringFourC 1).index = 2 ∧
      (coveringFourC 2).index = 4 ∧ (coveringFourC 3).index = 4 := by
  refine ⟨index_spanCols (by decide), index_spanCols (by decide),
    index_spanCols (by decide), index_spanCols (by decide)⟩

theorem index_coveringFourD (i : Fin 4) : (coveringFourD i).index = 3 := by
  fin_cases i
  · exact index_spanCols (by decide)
  · exact index_spanCols (by decide)
  · exact index_spanCols (by decide)
  · exact index_spanCols (by decide)

private lemma coveringFourD_ne_of_lt {i j : Fin 4} (hij : i < j) :
    coveringFourD i ≠ coveringFourD j := by
  fin_cases i <;> fin_cases j
  all_goals first | exact absurd hij (by decide) | (intro heq; dsimp at heq)
  · have hmem : ![1, 0] ∈ coveringFourD 0 :=
      mem_spanCols_witness 1 0 (by norm_num) (by norm_num)
    rw [heq] at hmem
    exact not_mem_spanCols (fun x y ⟨hx, hy⟩ ↦ by omega) hmem
  · have hmem : ![1, 0] ∈ coveringFourD 0 :=
      mem_spanCols_witness 1 0 (by norm_num) (by norm_num)
    rw [heq] at hmem
    exact not_mem_spanCols (fun x y ⟨hx, hy⟩ ↦ by omega) hmem
  · have hmem : ![1, 0] ∈ coveringFourD 0 :=
      mem_spanCols_witness 1 0 (by norm_num) (by norm_num)
    rw [heq] at hmem
    exact not_mem_spanCols (fun x y ⟨hx, hy⟩ ↦ by omega) hmem
  · have hmem : ![0, 1] ∈ coveringFourD 1 :=
      mem_spanCols_witness 0 1 (by norm_num) (by norm_num)
    rw [heq] at hmem
    exact not_mem_spanCols (fun x y ⟨hx, hy⟩ ↦ by omega) hmem
  · have hmem : ![0, 1] ∈ coveringFourD 1 :=
      mem_spanCols_witness 0 1 (by norm_num) (by norm_num)
    rw [heq] at hmem
    exact not_mem_spanCols (fun x y ⟨hx, hy⟩ ↦ by omega) hmem
  · have hmem : ![1, 1] ∈ coveringFourD 2 :=
      mem_spanCols_witness 1 0 (by norm_num) (by norm_num)
    rw [heq] at hmem
    exact not_mem_spanCols (fun x y ⟨hx, hy⟩ ↦ by omega) hmem

theorem coveringFourD_injective : Function.Injective coveringFourD := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (coveringFourD_ne_of_lt hlt)
  · rfl
  · exact absurd hij.symm (coveringFourD_ne_of_lt hgt)

/-! ### Classification of minimal lattice coverings of length $2$, $3$, and $4$ -/

/-- No minimal lattice covering of $\mathbb{Z}^2$ has length $2$. -/
theorem not_isMinimalLatticeCovering_two {L : Fin 2 → AddSubgroup (Fin 2 → ℤ)}
    (h : IsMinimalLatticeCovering Finset.univ L) :
    False := by
  have hne0 : L 0 ≠ ⊤ := h.ne_top_of_one_lt_card (by decide) (Finset.mem_univ 0)
  have hne1 : L 1 ≠ ⊤ := h.ne_top_of_one_lt_card (by decide) (Finset.mem_univ 1)
  have he1 : ![1, 0] ∈ L 0 ∨ ![1, 0] ∈ L 1 := by
    obtain ⟨i, _, hi⟩ := h.1.exists_mem ![1, 0]
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  rcases he1 with h10 | h10
  · have h01 : ![0, 1] ∈ L 1 := by
      have hn0 : ![0, 1] ∉ L 0 := not_mem_of_det_pm_one hne0 h10 (by decide)
      obtain ⟨i, _, hi⟩ := h.1.exists_mem ![0, 1]
      fin_cases i
      · exact absurd hi hn0
      · exact hi
    have h11_0 : ![1, 1] ∉ L 0 := not_mem_of_det_pm_one hne0 h10 (by decide)
    have h11_1 : ![1, 1] ∉ L 1 := not_mem_of_det_pm_one hne1 h01 (by decide)
    obtain ⟨i, _, hi⟩ := h.1.exists_mem ![1, 1]
    fin_cases i
    · exact h11_0 hi
    · exact h11_1 hi
  · have h01 : ![0, 1] ∈ L 0 := by
      have hn1 : ![0, 1] ∉ L 1 := not_mem_of_det_pm_one hne1 h10 (by decide)
      obtain ⟨i, _, hi⟩ := h.1.exists_mem ![0, 1]
      fin_cases i
      · exact hi
      · exact absurd hi hn1
    have h11_0 : ![1, 1] ∉ L 0 := not_mem_of_det_pm_one hne0 h01 (by decide)
    have h11_1 : ![1, 1] ∉ L 1 := not_mem_of_det_pm_one hne1 h10 (by decide)
    obtain ⟨i, _, hi⟩ := h.1.exists_mem ![1, 1]
    fin_cases i
    · exact h11_0 hi
    · exact h11_1 hi

private lemma eq_coveringThree_of_normalized {M : Fin 3 → AddSubgroup (Fin 2 → ℤ)}
    (hM : IsMinimalLatticeCovering Finset.univ M)
    (h10 : ![1, 0] ∈ M 0) (h01 : ![0, 1] ∈ M 1) (h11 : ![1, 1] ∈ M 2) :
    M = coveringThree := by
  have hne0 : M 0 ≠ ⊤ := hM.ne_top_of_one_lt_card (by decide) (Finset.mem_univ 0)
  have hne1 : M 1 ≠ ⊤ := hM.ne_top_of_one_lt_card (by decide) (Finset.mem_univ 1)
  have hne2 : M 2 ≠ ⊤ := hM.ne_top_of_one_lt_card (by decide) (Finset.mem_univ 2)
  have h1m1 : ![1, -1] ∈ M 2 := by
    rcases mem_three_or_of_covering hM.1 ![1, -1] with h | h | h
    · exact absurd h (not_mem_of_det_pm_one hne0 h10 (by decide))
    · exact absurd h (not_mem_of_det_pm_one hne1 h01 (by decide))
    · exact h
  have h21 : ![2, 1] ∈ M 1 := by
    rcases mem_three_or_of_covering hM.1 ![2, 1] with h | h | h
    · exact absurd h (not_mem_of_det_pm_one hne0 h10 (by decide))
    · exact h
    · exact absurd h (not_mem_of_det_pm_one hne2 h11 (by decide))
  have h12 : ![1, 2] ∈ M 0 := by
    rcases mem_three_or_of_covering hM.1 ![1, 2] with h | h | h
    · exact h
    · exact absurd h (not_mem_of_det_pm_one hne1 h01 (by decide))
    · exact absurd h (not_mem_of_det_pm_one hne2 h11 (by decide))
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin 3)), coveringThree i ≤ M i := by
    intro i _
    refine forall_fin_three (fun j ↦ coveringThree j ≤ M j) ?_ ?_ ?_ i
    · exact le_spanCols_of_mem h10 (sub_mem_vec h12 h10 (by norm_num) (by norm_num))
    · exact le_spanCols_of_mem (sub_mem_vec h21 h01 (by norm_num) (by norm_num)) h01
    · exact le_spanCols_of_mem h11 (sub_mem_vec h11 h1m1 (by norm_num) (by norm_num))
  ext i x
  rw [eq_of_le_of_isMinimalLatticeCovering hM isLatticeCovering_coveringThree hle i
    (Finset.mem_univ i)]

/-- Every minimal lattice covering of $\mathbb{Z}^2$ of length $3$ is a permutation of
`coveringThree`. -/
theorem eq_coveringThree_of_isMinimalLatticeCovering {L : Fin 3 → AddSubgroup (Fin 2 → ℤ)}
    (h : IsMinimalLatticeCovering Finset.univ L) :
    ∃ σ : Fin 3 ≃ Fin 3, ∀ i, L (σ i) = coveringThree i := by
  have hne : ∀ i : Fin 3, L i ≠ ⊤ := fun i ↦ h.ne_top_of_one_lt_card (by decide) (Finset.mem_univ i)
  obtain ⟨i₀, _, hi₀⟩ := h.1.exists_mem ![1, 0]
  obtain ⟨i₁, _, hi₁⟩ := h.1.exists_mem ![0, 1]
  obtain ⟨i₂, _, hi₂⟩ := h.1.exists_mem ![1, 1]
  have h01 : i₀ ≠ i₁ := by
    rintro rfl
    exact not_mem_of_det_pm_one (hne i₀) hi₀ (by decide) hi₁
  have h02 : i₀ ≠ i₂ := by
    rintro rfl
    exact not_mem_of_det_pm_one (hne i₀) hi₀ (by decide) hi₂
  have h12 : i₁ ≠ i₂ := by
    rintro rfl
    exact not_mem_of_det_pm_one (hne i₁) hi₁ (by decide) hi₂
  let f : Fin 3 → Fin 3 := ![i₀, i₁, i₂]
  have hinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f, h01, h02, h12, h01.symm, h02.symm, h12.symm] at hab ⊢
  let σ : Fin 3 ≃ Fin 3 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hminM : IsMinimalLatticeCovering Finset.univ (fun i ↦ L (σ i)) := by
    refine h.equiv σ.symm (by ext x; simp) (fun i ↦ ?_)
    simp
  have hMeq := eq_coveringThree_of_normalized hminM
    (by simpa [σ, f] using hi₀) (by simpa [σ, f] using hi₁) (by simpa [σ, f] using hi₂)
  exact ⟨σ, fun i ↦ SetLike.ext' (congrFun (congrArg (fun g x ↦ (g x : Set (Fin 2 → ℤ))) hMeq) i)⟩

private lemma absurd_of_three_sub_coveringFour {M : Fin 4 → AddSubgroup (Fin 2 → ℤ)}
    (hM : IsMinimalLatticeCovering Finset.univ M)
    (i0 i1 i2 idrop : Fin 4)
    (h0 : coveringThree 0 ≤ M i0) (h1 : coveringThree 1 ≤ M i1) (h2 : coveringThree 2 ≤ M i2)
    (hcov_erase : ∀ r : Fin 3, ![i0, i1, i2] r ∈ (Finset.univ : Finset (Fin 4)).erase idrop) :
    False := by
  refine hM.not_covering_erase (Finset.mem_univ idrop)
    ⟨fun i hi ↦ hM.1.finiteIndex (Finset.mem_of_mem_erase hi), fun x ↦ ?_⟩
  obtain ⟨r, _, hxr⟩ := isLatticeCovering_coveringThree.exists_mem x
  refine ⟨![i0, i1, i2] r, hcov_erase r, ?_⟩
  fin_cases r
  · exact h0 hxr
  · exact h1 hxr
  · exact h2 hxr

private lemma eq_coveringFour_of_case1 {M : Fin 4 → AddSubgroup (Fin 2 → ℤ)}
    (hM : IsMinimalLatticeCovering Finset.univ M)
    (h10 : ![1, 0] ∈ M 0) (h01 : ![0, 1] ∈ M 1) (h11 : ![1, 1] ∈ M 2) (h1m1 : ![1, -1] ∈ M 2) :
    M = coveringFourA ∨ M = coveringFourB := by
  have hne0 : M 0 ≠ ⊤ := hM.ne_top_of_one_lt_card (by decide) (Finset.mem_univ 0)
  have hne1 : M 1 ≠ ⊤ := hM.ne_top_of_one_lt_card (by decide) (Finset.mem_univ 1)
  have hne2 : M 2 ≠ ⊤ := hM.ne_top_of_one_lt_card (by decide) (Finset.mem_univ 2)
  have hne3 : M 3 ≠ ⊤ := hM.ne_top_of_one_lt_card (by decide) (Finset.mem_univ 3)
  have hM2_le : coveringThree 2 ≤ M 2 :=
    le_spanCols_of_mem h11 (sub_mem_vec h11 h1m1 (by norm_num) (by norm_num))
  have hM2_eq : M 2 = spanCols 1 1 0 2 :=
    (eq_of_le_of_prime_index hM2_le (by rw [index_coveringThree 2]; decide) hne2).symm
  have h21 : ![2, 1] ∈ M 1 ∨ ![2, 1] ∈ M 3 := by
    rcases mem_four_or_of_covering hM.1 ![2, 1] with h | h | h | h
    · exact absurd h (not_mem_of_det_pm_one hne0 h10 (by decide))
    · exact Or.inl h
    · exact absurd h (not_mem_of_det_pm_one hne2 h11 (by decide))
    · exact Or.inr h
  rcases h21 with h21 | h21
  · have hM1_le : coveringThree 1 ≤ M 1 :=
      le_spanCols_of_mem (sub_mem_vec h21 h01 (by norm_num) (by norm_num)) h01
    have h12 : ![1, 2] ∈ M 0 ∨ ![1, 2] ∈ M 3 := by
      rcases mem_four_or_of_covering hM.1 ![1, 2] with h | h | h | h
      · exact Or.inl h
      · exact absurd h (not_mem_of_det_pm_one hne1 h01 (by decide))
      · exact absurd h (not_mem_of_det_pm_one hne2 h11 (by decide))
      · exact Or.inr h
    rcases h12 with h12 | h12
    · have hM0_le : coveringThree 0 ≤ M 0 :=
        le_spanCols_of_mem h10 (sub_mem_vec h12 h10 (by norm_num) (by norm_num))
      exact absurd (absurd_of_three_sub_coveringFour hM 0 1 2 3 hM0_le hM1_le hM2_le
        (fun r ↦ by fin_cases r <;> decide)) False.elim
    · have h1m2 : ![1, -2] ∈ M 3 := by
        rcases mem_four_or_of_covering hM.1 ![1, -2] with h | h | h | h
        · have hM0_le : coveringThree 0 ≤ M 0 :=
            le_spanCols_of_mem h10 (sub_mem_vec h10 h (by norm_num) (by norm_num))
          exact absurd (absurd_of_three_sub_coveringFour hM 0 1 2 3 hM0_le hM1_le hM2_le
            (fun r ↦ by fin_cases r <;> decide)) False.elim
        · exact absurd h (not_mem_of_det_pm_one hne1 h01 (by decide))
        · exact absurd h (hM2_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        · exact h
      have h14 : ![1, 4] ∈ M 0 := by
        rcases mem_four_or_of_covering hM.1 ![1, 4] with h | h | h | h
        · exact h
        · exact absurd h (not_mem_of_det_pm_one hne1 h01 (by decide))
        · exact absurd h (hM2_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        · have h02 : ![0, 2] ∈ M 3 := sub_mem_vec h h12 (by norm_num) (by norm_num)
          have h10' : ![1, 0] ∈ M 3 := sub_mem_vec h12 h02 (by norm_num) (by norm_num)
          exact absurd (absurd_of_three_sub_coveringFour hM 3 1 2 0
            (le_spanCols_of_mem h10' h02) hM1_le hM2_le
            (fun r ↦ by fin_cases r <;> decide)) False.elim
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin 4)), coveringFourB i ≤ M i := by
        intro i _
        refine forall_fin_four (fun j ↦ coveringFourB j ≤ M j) ?_ ?_ ?_ ?_ i
        · exact le_spanCols_of_mem h10 (sub_mem_vec h14 h10 (by norm_num) (by norm_num))
        · exact hM1_le
        · exact hM2_le
        · exact le_spanCols_of_mem h12 (sub_mem_vec h12 h1m2 (by norm_num) (by norm_num))
      refine Or.inr ?_
      ext i x
      rw [eq_of_le_of_isMinimalLatticeCovering hM isLatticeCovering_coveringFourB hle i
        (Finset.mem_univ i)]
  · have hm21 : ![-2, 1] ∈ M 1 ∨ ![-2, 1] ∈ M 3 := by
      rcases mem_four_or_of_covering hM.1 ![-2, 1] with h | h | h | h
      · exact absurd h (not_mem_of_det_pm_one hne0 h10 (by decide))
      · exact Or.inl h
      · exact absurd h (hM2_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
      · exact Or.inr h
    rcases hm21 with hm21 | hm21
    · have hM1_le : coveringThree 1 ≤ M 1 :=
        le_spanCols_of_mem (sub_mem_vec h01 hm21 (by norm_num) (by norm_num)) h01
      have h12_1m2 : ![1, 2] ∈ M 0 ∨ ![1, -2] ∈ M 0 := by
        by_contra hneither
        push Not at hneither
        have h12_3 : ![1, 2] ∈ M 3 := by
          rcases mem_four_or_of_covering hM.1 ![1, 2] with h | h | h | h
          · exact absurd h hneither.1
          · exact absurd h (not_mem_of_det_pm_one hne1 h01 (by decide))
          · exact absurd h (not_mem_of_det_pm_one hne2 h11 (by decide))
          · exact h
        have h1m2_3 : ![1, -2] ∈ M 3 := by
          rcases mem_four_or_of_covering hM.1 ![1, -2] with h | h | h | h
          · exact absurd h hneither.2
          · exact absurd h (not_mem_of_det_pm_one hne1 h01 (by decide))
          · exact absurd h (hM2_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
          · exact h
        have h04_3 : ![0, 4] ∈ M 3 := sub_mem_vec h12_3 h1m2_3 (by norm_num) (by norm_num)
        have h05_3 : ![0, 5] ∈ M 3 := sub_zsmul_mem_vec 2 h21 h1m2_3 (by norm_num) (by norm_num)
        have h01_3 : ![0, 1] ∈ M 3 := sub_mem_vec h05_3 h04_3 (by norm_num) (by norm_num)
        have h10_3 : ![1, 0] ∈ M 3 := sub_zsmul_mem_vec 2 h12_3 h01_3 (by norm_num) (by norm_num)
        exact hne3 (eq_top_of_unit_basis h10_3 h01_3)
      have hM0_le : coveringThree 0 ≤ M 0 := by
        rcases h12_1m2 with h12 | h1m2
        · exact le_spanCols_of_mem h10 (sub_mem_vec h12 h10 (by norm_num) (by norm_num))
        · exact le_spanCols_of_mem h10 (sub_mem_vec h10 h1m2 (by norm_num) (by norm_num))
      exact absurd (absurd_of_three_sub_coveringFour hM 0 1 2 3 hM0_le hM1_le hM2_le
        (fun r ↦ by fin_cases r <;> decide)) False.elim
    · have h02_3 : ![0, 2] ∈ M 3 := add_mem_vec h21 hm21 (by norm_num) (by norm_num)
      have h1m2_0 : ![1, -2] ∈ M 0 := by
        rcases mem_four_or_of_covering hM.1 ![1, -2] with h | h | h | h
        · exact h
        · exact absurd h (not_mem_of_det_pm_one hne1 h01 (by decide))
        · exact absurd h (hM2_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        · have h10_3 : ![1, 0] ∈ M 3 := add_mem_vec h h02_3 (by norm_num) (by norm_num)
          have h01_3 : ![0, 1] ∈ M 3 := sub_zsmul_mem_vec 2 h21 h10_3 (by norm_num) (by norm_num)
          exact absurd (eq_top_of_unit_basis h10_3 h01_3) hne3
      have hM0_le : coveringThree 0 ≤ M 0 :=
        le_spanCols_of_mem h10 (sub_mem_vec h10 h1m2_0 (by norm_num) (by norm_num))
      have h41 : ![4, 1] ∈ M 1 := by
        rcases mem_four_or_of_covering hM.1 ![4, 1] with h | h | h | h
        · exact absurd h (not_mem_of_det_pm_one hne0 h10 (by decide))
        · exact h
        · exact absurd h (hM2_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        · have h20 : ![2, 0] ∈ M 3 := sub_mem_vec h h21 (by norm_num) (by norm_num)
          have h01' : ![0, 1] ∈ M 3 := sub_mem_vec h21 h20 (by norm_num) (by norm_num)
          exact absurd (absurd_of_three_sub_coveringFour hM 0 3 2 1
            hM0_le (le_spanCols_of_mem h20 h01') hM2_le
            (fun r ↦ by fin_cases r <;> decide)) False.elim
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin 4)), coveringFourA i ≤ M i := by
        intro i _
        refine forall_fin_four (fun j ↦ coveringFourA j ≤ M j) ?_ ?_ ?_ ?_ i
        · exact hM0_le
        · exact le_spanCols_of_mem (sub_mem_vec h41 h01 (by norm_num) (by norm_num)) h01
        · exact hM2_le
        · exact le_spanCols_of_mem h21 h02_3
      refine Or.inl ?_
      ext i x
      rw [eq_of_le_of_isMinimalLatticeCovering hM isLatticeCovering_coveringFourA hle i
        (Finset.mem_univ i)]

private lemma eq_coveringFour_of_case2 {M : Fin 4 → AddSubgroup (Fin 2 → ℤ)}
    (hM : IsMinimalLatticeCovering Finset.univ M)
    (h10 : ![1, 0] ∈ M 0) (h01 : ![0, 1] ∈ M 1) (h11 : ![1, 1] ∈ M 2) (h1m1 : ![1, -1] ∈ M 3) :
    M = coveringFourC ∨ M = coveringFourD := by
  have hne0 : M 0 ≠ ⊤ := hM.ne_top_of_one_lt_card (by decide) (Finset.mem_univ 0)
  have hne1 : M 1 ≠ ⊤ := hM.ne_top_of_one_lt_card (by decide) (Finset.mem_univ 1)
  have hne2 : M 2 ≠ ⊤ := hM.ne_top_of_one_lt_card (by decide) (Finset.mem_univ 2)
  have hne3 : M 3 ≠ ⊤ := hM.ne_top_of_one_lt_card (by decide) (Finset.mem_univ 3)
  have h21 : ![2, 1] ∈ M 1 ∨ ![2, 1] ∈ M 3 := by
    rcases mem_four_or_of_covering hM.1 ![2, 1] with h | h | h | h
    · exact absurd h (not_mem_of_det_pm_one hne0 h10 (by decide))
    · exact Or.inl h
    · exact absurd h (not_mem_of_det_pm_one hne2 h11 (by decide))
    · exact Or.inr h
  rcases h21 with h21 | h21
  · have hM1_le : coveringThree 1 ≤ M 1 :=
      le_spanCols_of_mem (sub_mem_vec h21 h01 (by norm_num) (by norm_num)) h01
    have hM1_eq : M 1 = spanCols 2 0 0 1 :=
      (eq_of_le_of_prime_index hM1_le (by rw [index_coveringThree 1]; decide) hne1).symm
    have h12 : ![1, 2] ∈ M 0 ∨ ![1, 2] ∈ M 3 := by
      rcases mem_four_or_of_covering hM.1 ![1, 2] with h | h | h | h
      · exact Or.inl h
      · exact absurd h (not_mem_of_det_pm_one hne1 h01 (by decide))
      · exact absurd h (not_mem_of_det_pm_one hne2 h11 (by decide))
      · exact Or.inr h
    rcases h12 with h12 | h12
    · have hM0_le : coveringThree 0 ≤ M 0 :=
        le_spanCols_of_mem h10 (sub_mem_vec h12 h10 (by norm_num) (by norm_num))
      have h31 : ![3, 1] ∈ M 3 := by
        rcases mem_four_or_of_covering hM.1 ![3, 1] with h | h | h | h
        · exact absurd h (not_mem_of_det_pm_one hne0 h10 (by decide))
        · exact absurd h (hM1_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        · have h02 : ![0, 2] ∈ M 2 := zsmul_sub_mem_vec 3 h11 h (by norm_num) (by norm_num)
          exact absurd (absurd_of_three_sub_coveringFour hM 0 1 2 3
            hM0_le hM1_le (le_spanCols_of_mem h11 h02)
            (fun r ↦ by fin_cases r <;> decide)) False.elim
        · exact h
      have h3m1 : ![3, -1] ∈ M 2 := by
        rcases mem_four_or_of_covering hM.1 ![3, -1] with h | h | h | h
        · exact absurd h (not_mem_of_det_pm_one hne0 h10 (by decide))
        · exact absurd h (hM1_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        · exact h
        · have h02 : ![0, 2] ∈ M 3 := sub_zsmul_mem_vec 3 h h1m1 (by norm_num) (by norm_num)
          have h11' : ![1, 1] ∈ M 3 := add_mem_vec h1m1 h02 (by norm_num) (by norm_num)
          exact absurd (absurd_of_three_sub_coveringFour hM 0 1 3 2
            hM0_le hM1_le (le_spanCols_of_mem h11' h02)
            (fun r ↦ by fin_cases r <;> decide)) False.elim
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin 4)), coveringFourC i ≤ M i := by
        intro i _
        refine forall_fin_four (fun j ↦ coveringFourC j ≤ M j) ?_ ?_ ?_ ?_ i
        · exact hM0_le
        · exact hM1_le
        · exact le_spanCols_of_mem h11 (zsmul_sub_mem_vec 3 h11 h3m1 (by norm_num) (by norm_num))
        · have h13 : ![1, 3] ∈ M 3 := sub_zsmul_mem_vec 2 h31 h1m1 (by norm_num) (by norm_num)
          exact le_spanCols_of_mem h13 (sub_mem_vec h13 h1m1 (by norm_num) (by norm_num))
      refine Or.inl ?_
      ext i x
      rw [eq_of_le_of_isMinimalLatticeCovering hM isLatticeCovering_coveringFourC hle i
        (Finset.mem_univ i)]
    · have hM3_le : spanCols 1 (-1) 0 3 ≤ M 3 :=
        le_spanCols_of_mem h1m1 (sub_mem_vec h12 h1m1 (by norm_num) (by norm_num))
      have hM3_eq : M 3 = spanCols 1 (-1) 0 3 :=
        (eq_of_le_of_prime_index hM3_le
          (by rw [index_spanCols (by decide)]; decide) hne3).symm
      have h31 : ![3, 1] ∈ M 2 := by
        rcases mem_four_or_of_covering hM.1 ![3, 1] with h | h | h | h
        · exact absurd h (not_mem_of_det_pm_one hne0 h10 (by decide))
        · exact absurd h (hM1_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        · exact h
        · exact absurd h (hM3_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
      have hM2_le : coveringThree 2 ≤ M 2 :=
        le_spanCols_of_mem h11 (zsmul_sub_mem_vec 3 h11 h31 (by norm_num) (by norm_num))
      have hM2_eq : M 2 = spanCols 1 1 0 2 :=
        (eq_of_le_of_prime_index hM2_le (by rw [index_coveringThree 2]; decide) hne2).symm
      have h32 : ![3, 2] ∈ M 0 := by
        rcases mem_four_or_of_covering hM.1 ![3, 2] with h | h | h | h
        · exact h
        · exact absurd h (hM1_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        · exact absurd h (hM2_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        · exact absurd h (hM3_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
      have hM0_le : coveringThree 0 ≤ M 0 :=
        le_spanCols_of_mem h10 (sub_zsmul_mem_vec 3 h32 h10 (by norm_num) (by norm_num))
      exact absurd (absurd_of_three_sub_coveringFour hM 0 1 2 3 hM0_le hM1_le hM2_le
        (fun r ↦ by fin_cases r <;> decide)) False.elim
  · have h03_3 : ![0, 3] ∈ M 3 := sub_zsmul_mem_vec 2 h21 h1m1 (by norm_num) (by norm_num)
    have hM3_le : spanCols 1 (-1) 0 3 ≤ M 3 := le_spanCols_of_mem h1m1 h03_3
    have hM3_eq : M 3 = spanCols 1 (-1) 0 3 :=
      (eq_of_le_of_prime_index hM3_le
        (by rw [index_spanCols (by decide)]; decide) hne3).symm
    have h31 : ![3, 1] ∈ M 1 ∨ ![3, 1] ∈ M 2 := by
      rcases mem_four_or_of_covering hM.1 ![3, 1] with h | h | h | h
      · exact absurd h (not_mem_of_det_pm_one hne0 h10 (by decide))
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h (hM3_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
    rcases h31 with h31 | h31
    · have hM1_le : coveringFourD 1 ≤ M 1 :=
        le_spanCols_of_mem (sub_mem_vec h31 h01 (by norm_num) (by norm_num)) h01
      have hM1_eq : M 1 = spanCols 3 0 0 1 :=
        (eq_of_le_of_prime_index hM1_le (by rw [index_coveringFourD 1]; decide) hne1).symm
      have h41 : ![4, 1] ∈ M 2 := by
        rcases mem_four_or_of_covering hM.1 ![4, 1] with h | h | h | h
        · exact absurd h (not_mem_of_det_pm_one hne0 h10 (by decide))
        · exact absurd h (hM1_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        · exact h
        · exact absurd h (hM3_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
      have hM2_le : coveringFourD 2 ≤ M 2 :=
        le_spanCols_of_mem h11 (zsmul_sub_mem_vec 4 h11 h41 (by norm_num) (by norm_num))
      have hM2_eq : M 2 = spanCols 1 1 0 3 :=
        (eq_of_le_of_prime_index hM2_le (by rw [index_coveringFourD 2]; decide) hne2).symm
      have h13 : ![1, 3] ∈ M 0 := by
        rcases mem_four_or_of_covering hM.1 ![1, 3] with h | h | h | h
        · exact h
        · exact absurd h (hM1_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        · exact absurd h (hM2_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        · exact absurd h (hM3_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin 4)), coveringFourD i ≤ M i := by
        intro i _
        refine forall_fin_four (fun j ↦ coveringFourD j ≤ M j) ?_ ?_ ?_ ?_ i
        · exact le_spanCols_of_mem h10 (sub_mem_vec h13 h10 (by norm_num) (by norm_num))
        · exact hM1_le
        · exact hM2_le
        · exact le_spanCols_of_mem (add_mem_vec h1m1 h03_3 (by norm_num) (by norm_num)) h03_3
      refine Or.inr ?_
      ext i x
      rw [eq_of_le_of_isMinimalLatticeCovering hM isLatticeCovering_coveringFourD hle i
        (Finset.mem_univ i)]
    · have hM2_le : coveringThree 2 ≤ M 2 :=
        le_spanCols_of_mem h11 (zsmul_sub_mem_vec 3 h11 h31 (by norm_num) (by norm_num))
      have hM2_eq : M 2 = spanCols 1 1 0 2 :=
        (eq_of_le_of_prime_index hM2_le (by rw [index_coveringThree 2]; decide) hne2).symm
      have h23 : ![2, 3] ∈ M 0 ∨ ![2, 3] ∈ M 1 := by
        rcases mem_four_or_of_covering hM.1 ![2, 3] with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h (hM2_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        · exact absurd h (hM3_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
      rcases h23 with h23 | h23
      · have hM0_le : coveringFourD 0 ≤ M 0 :=
          le_spanCols_of_mem h10 (sub_zsmul_mem_vec 2 h23 h10 (by norm_num) (by norm_num))
        have hM0_eq : M 0 = spanCols 1 0 0 3 :=
          (eq_of_le_of_prime_index hM0_le (by rw [index_coveringFourD 0]; decide) hne0).symm
        have h32 : ![3, 2] ∈ M 1 := by
          rcases mem_four_or_of_covering hM.1 ![3, 2] with h | h | h | h
          · exact absurd h (hM0_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
          · exact h
          · exact absurd h (hM2_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
          · exact absurd h (hM3_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        have hM1_le : coveringFourD 1 ≤ M 1 :=
          le_spanCols_of_mem (sub_zsmul_mem_vec 2 h32 h01 (by norm_num) (by norm_num)) h01
        have hM1_eq : M 1 = spanCols 3 0 0 1 :=
          (eq_of_le_of_prime_index hM1_le (by rw [index_coveringFourD 1]; decide) hne1).symm
        exfalso
        rcases mem_four_or_of_covering hM.1 ![1, 4] with h | h | h | h
        · exact absurd h (hM0_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        · exact absurd h (hM1_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        · exact absurd h (hM2_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        · exact absurd h (hM3_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
      · have hM1_le : coveringThree 1 ≤ M 1 :=
          le_spanCols_of_mem (sub_zsmul_mem_vec 3 h23 h01 (by norm_num) (by norm_num)) h01
        have hM1_eq : M 1 = spanCols 2 0 0 1 :=
          (eq_of_le_of_prime_index hM1_le (by rw [index_coveringThree 1]; decide) hne1).symm
        have h32 : ![3, 2] ∈ M 0 := by
          rcases mem_four_or_of_covering hM.1 ![3, 2] with h | h | h | h
          · exact h
          · exact absurd h (hM1_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
          · exact absurd h (hM2_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
          · exact absurd h (hM3_eq ▸ not_mem_spanCols fun x y ⟨h0, h1⟩ ↦ by omega)
        have hM0_le : coveringThree 0 ≤ M 0 :=
          le_spanCols_of_mem h10 (sub_zsmul_mem_vec 3 h32 h10 (by norm_num) (by norm_num))
        exact absurd (absurd_of_three_sub_coveringFour hM 0 1 2 3 hM0_le hM1_le hM2_le
          (fun r ↦ by fin_cases r <;> decide)) False.elim

/-- Every minimal lattice covering of $\mathbb{Z}^2$ of length $4$ is a permutation of
`coveringFourA`, `coveringFourB`, `coveringFourC`, or `coveringFourD`. -/
theorem eq_coveringFour_of_isMinimalLatticeCovering {L : Fin 4 → AddSubgroup (Fin 2 → ℤ)}
    (h : IsMinimalLatticeCovering Finset.univ L) :
    ∃ σ : Fin 4 ≃ Fin 4,
      (∀ i, L (σ i) = coveringFourA i) ∨
      (∀ i, L (σ i) = coveringFourB i) ∨
      (∀ i, L (σ i) = coveringFourC i) ∨
      (∀ i, L (σ i) = coveringFourD i) := by
  have hne : ∀ i : Fin 4, L i ≠ ⊤ := fun i ↦ h.ne_top_of_one_lt_card (by decide) (Finset.mem_univ i)
  obtain ⟨i₀, _, hi₀⟩ := h.1.exists_mem ![1, 0]
  obtain ⟨i₁, _, hi₁⟩ := h.1.exists_mem ![0, 1]
  obtain ⟨i₂, _, hi₂⟩ := h.1.exists_mem ![1, 1]
  have h01 : i₀ ≠ i₁ := by
    rintro rfl
    exact not_mem_of_det_pm_one (hne i₀) hi₀ (by decide) hi₁
  have h02 : i₀ ≠ i₂ := by
    rintro rfl
    exact not_mem_of_det_pm_one (hne i₀) hi₀ (by decide) hi₂
  have h12 : i₁ ≠ i₂ := by
    rintro rfl
    exact not_mem_of_det_pm_one (hne i₁) hi₁ (by decide) hi₂
  have hrem : ∃ i₃ : Fin 4, i₃ ∉ ({i₀, i₁, i₂} : Finset (Fin 4)) := by
    by_contra hnot
    push Not at hnot
    have hsub : (Finset.univ : Finset (Fin 4)) ⊆ {i₀, i₁, i₂} := fun x _ ↦ hnot x
    have hcard : 4 ≤ ({i₀, i₁, i₂} : Finset (Fin 4)).card :=
      (by decide : 4 ≤ (Finset.univ : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
    have hcard3 : ({i₀, i₁, i₂} : Finset (Fin 4)).card ≤ 3 := by
      refine (Finset.card_insert_le _ _).trans ?_
      exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))
    omega
  obtain ⟨i₃, hi₃⟩ := hrem
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi₃
  rcases hi₃ with ⟨h30, h31, h32⟩
  let f : Fin 4 → Fin 4 := ![i₀, i₁, i₂, i₃]
  have hinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [f, h01, h02, h12, h30, h31, h32,
        h01.symm, h02.symm, h12.symm, Ne.symm h30, Ne.symm h31, Ne.symm h32] at hab ⊢
  let σ : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  let M : Fin 4 → AddSubgroup (Fin 2 → ℤ) := fun i ↦ L (σ i)
  have hminM : IsMinimalLatticeCovering Finset.univ M := by
    refine h.equiv σ.symm (by ext x; simp) (fun i ↦ ?_)
    simp [M]
  have h10M : ![1, 0] ∈ M 0 := by simpa [M, σ, f] using hi₀
  have h01M : ![0, 1] ∈ M 1 := by simpa [M, σ, f] using hi₁
  have h11M : ![1, 1] ∈ M 2 := by simpa [M, σ, f] using hi₂
  have h1m1 : ![1, -1] ∈ M 2 ∨ ![1, -1] ∈ M 3 := by
    rcases mem_four_or_of_covering hminM.1 ![1, -1] with h' | h' | h' | h'
    · exact absurd h' (not_mem_of_det_pm_one (hne (σ 0)) h10M (by decide))
    · exact absurd h' (not_mem_of_det_pm_one (hne (σ 1)) h01M (by decide))
    · exact Or.inl h'
    · exact Or.inr h'
  refine ⟨σ, ?_⟩
  rcases h1m1 with h1m1 | h1m1
  · rcases eq_coveringFour_of_case1 hminM h10M h01M h11M h1m1 with hA | hB
    · exact Or.inl fun i ↦
        SetLike.ext' (congrFun (congrArg (fun g x ↦ (g x : Set (Fin 2 → ℤ))) hA) i)
    · exact Or.inr (Or.inl fun i ↦
        SetLike.ext' (congrFun (congrArg (fun g x ↦ (g x : Set (Fin 2 → ℤ))) hB) i))
  · rcases eq_coveringFour_of_case2 hminM h10M h01M h11M h1m1 with hC | hD
    · exact Or.inr (Or.inr (Or.inl fun i ↦
        SetLike.ext' (congrFun (congrArg (fun g x ↦ (g x : Set (Fin 2 → ℤ))) hC) i)))
    · exact Or.inr (Or.inr (Or.inr fun i ↦
        SetLike.ext' (congrFun (congrArg (fun g x ↦ (g x : Set (Fin 2 → ℤ))) hD) i)))

end NumberTheory.LatticeCovering
