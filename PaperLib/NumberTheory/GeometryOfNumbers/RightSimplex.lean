module

public import PaperLib.NumberTheory.GeometryOfNumbers.OrthantSimplexDensity
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Anisotropic Right Simplices, Lattice-Point Slicing, and Reciprocal-Sum Envelopes

Anisotropic real right simplices `T(a) = {x ∈ ℝ_{\ge 0}^n | ∑ i, x i / a i ≤ 1}`, integer
lattice-point counts `P_n(a)`, the falling-factorial defect `p_q(v) = (v - 1)^q - (v)_q`, Yau's
polynomial `g_n(a)`, hyperplane slicing along the last coordinate, the truncated root-lifting
inequality, and the minimum-intercept product envelope `Φ_d(z)` under `∑ i, A_i⁻¹ ≤ 1`.

## Main declarations

- `rightSimplex`, `volume_rightSimplex`, `volume_real_rightSimplex`.
- `nonnegRightSimplexLattice`, `posRightSimplexLattice`, `posRightSimplexCount`,
  `posRightSimplexCount_pos_iff`, `posRightSimplexCount_comp_equiv`, `posRightSimplexCount_mono`,
  `card_nonnegRightSimplexLattice_shift`, `card_weightedNatSimplex_eq_posRightSimplexCount`,
  `posRightSimplexCount_const`, `factorial_mul_posRightSimplexCount_const_le`,
  `factorial_mul_posRightSimplexCount_const_eq_iff`.
- `fallingDefectPoly`, `fallingDefect`, `natDegree_fallingDefectPoly_le`,
  `coeff_fallingDefectPoly_sub_one`, `fallingDefect_three`, `yauPoly`, `yauPoly_const`.
- `lastSliceCutoff`, `lastSliceMax`, `sliceIntercepts`,
  `posRightSimplexCount_succ_eq_sum_slices`, `posRightSimplexCount_sliceIntercepts_pos`,
  `one_lt_sliceIntercepts`.
- `truncated_power_sum_lt`, `truncated_root_lifting_lt`.
- `fixedMinEnvelope`, `fixedMinEnvelope_le_prod_sub_one`,
  `prod_sub_one_eq_fixedMinEnvelope_iff_of_le`, `prod_sub_one_eq_fixedMinEnvelope_iff_of_ge`.
-/

@[expose] public section

open Finset MeasureTheory Polynomial Set
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Anisotropic Right Simplices and Their Volume -/

/-- Anisotropic right simplex `{x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i / a i ≤ 1}`. -/
def rightSimplex (n : ℕ) (a : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i / a i ≤ 1}

theorem rightSimplex_def (n : ℕ) (a : Fin n → ℝ) :
    rightSimplex n a = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i / a i ≤ 1} := rfl

@[simp, grind =] theorem mem_rightSimplex_iff {n : ℕ} {a : Fin n → ℝ} {x : Fin n → ℝ} :
    x ∈ rightSimplex n a ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i / a i ≤ 1 := Iff.rfl

/-- For positive `a`, `rightSimplex n a` is the diagonal linear image of `orthantSimplex n 1`. -/
theorem rightSimplex_eq_image_orthantSimplex {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    rightSimplex n a = Matrix.toLin' (Matrix.diagonal a) '' orthantSimplex n 1 := by
  ext x; simp only [mem_rightSimplex_iff, Set.mem_image, mem_orthantSimplex_iff]
  refine ⟨fun ⟨hx0, hxsum⟩ ↦ ⟨fun i ↦ x i / a i, ⟨fun i ↦ div_nonneg (hx0 i) (ha i).le, hxsum⟩,
      by ext i; simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal,
        mul_div_cancel₀ _ (ha i).ne']⟩, ?_⟩
  rintro ⟨y, ⟨hy0, hysum⟩, rfl⟩
  refine ⟨fun i ↦ by
      simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal]; exact mul_nonneg (ha i).le (hy0 i),
    (Finset.sum_congr rfl fun i _ ↦ ?_).le.trans hysum⟩
  simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal, mul_div_cancel_left₀ _ (ha i).ne']

/-- Every anisotropic right simplex with positive intercepts is compact. -/
theorem isCompact_rightSimplex {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    IsCompact (rightSimplex n a) :=
  rightSimplex_eq_image_orthantSimplex ha ▸
    (isCompact_orthantSimplex n 1).image (LinearMap.continuous_of_finiteDimensional _)

/-- Every anisotropic right simplex with positive intercepts is measurable. -/
theorem measurableSet_rightSimplex {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    MeasurableSet (rightSimplex n a) := (isCompact_rightSimplex ha).isClosed.measurableSet

/-- Exact Lebesgue measure `(∏ i, a i) / n!` of `rightSimplex n a` for positive `a`. -/
theorem volume_rightSimplex {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    volume (rightSimplex n a) = ENNReal.ofReal ((∏ i, a i) / (Nat.factorial n : ℝ)) := by
  rw [rightSimplex_eq_image_orthantSimplex ha,
    Measure.addHaar_image_linearMap volume (Matrix.toLin' (Matrix.diagonal a)) (orthantSimplex n 1),
    LinearMap.det_toLin', Matrix.det_diagonal, abs_of_pos (Finset.prod_pos fun i _ ↦ ha i),
    volume_orthantSimplex n zero_le_one, one_pow,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ (ha i).le), mul_one_div]

/-- Real-valued Lebesgue volume `(∏ i, a i) / n!` of `rightSimplex n a` for positive `a`. -/
theorem volume_real_rightSimplex {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    volume.real (rightSimplex n a) = (∏ i, a i) / (Nat.factorial n : ℝ) := by
  rw [Measure.real, volume_rightSimplex ha,
    ENNReal.toReal_ofReal (div_nonneg (Finset.prod_nonneg fun i _ ↦ (ha i).le) (Nat.cast_nonneg _))]

/-! ### 2. Nonnegative and Strictly Positive Lattice Points in Right Simplices -/

/-- Finite set of nonnegative integer points `m : Fin n → ℕ` in `rightSimplex n a`. -/
noncomputable def nonnegRightSimplexLattice (n : ℕ) (a : Fin n → ℝ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i : Fin n ↦ Finset.Iic ⌊a i⌋₊).filter fun m ↦ ∑ i, (m i : ℝ) / a i ≤ 1

theorem nonnegRightSimplexLattice_def (n : ℕ) (a : Fin n → ℝ) :
    nonnegRightSimplexLattice n a = (Fintype.piFinset fun i : Fin n ↦ Finset.Iic ⌊a i⌋₊).filter
      fun m ↦ ∑ i, (m i : ℝ) / a i ≤ 1 := rfl

@[simp, grind =] theorem mem_nonnegRightSimplexLattice_iff {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {m : Fin n → ℕ} :
    m ∈ nonnegRightSimplexLattice n a ↔ ∑ i, (m i : ℝ) / a i ≤ 1 := by
  rw [nonnegRightSimplexLattice_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_Iic.mpr <| (Nat.le_floor_iff (ha i).le).mpr <|
    (div_le_one (ha i)).mp <| (Finset.single_le_sum (f := fun j ↦ (m j : ℝ) / a j)
      (fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (ha j).le) (Finset.mem_univ i)).trans h, h⟩⟩

/-- Finite set of strictly positive integer points `m` (`∀ i, 1 ≤ m i`) in `rightSimplex n a`. -/
noncomputable def posRightSimplexLattice (n : ℕ) (a : Fin n → ℝ) : Finset (Fin n → ℕ) :=
  (nonnegRightSimplexLattice n a).filter fun m ↦ ∀ i, 1 ≤ m i

theorem posRightSimplexLattice_def (n : ℕ) (a : Fin n → ℝ) :
    posRightSimplexLattice n a = (nonnegRightSimplexLattice n a).filter fun m ↦ ∀ i, 1 ≤ m i := rfl

@[simp, grind =] theorem mem_posRightSimplexLattice_iff {n : ℕ} {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) {m : Fin n → ℕ} :
    m ∈ posRightSimplexLattice n a ↔ (∀ i, 1 ≤ m i) ∧ ∑ i, (m i : ℝ) / a i ≤ 1 := by
  rw [posRightSimplexLattice_def, Finset.mem_filter, mem_nonnegRightSimplexLattice_iff ha, and_comm]

/-- The number `P_n(a)` of strictly positive integer points in `rightSimplex n a`. -/
noncomputable def posRightSimplexCount (n : ℕ) (a : Fin n → ℝ) : ℕ := #(posRightSimplexLattice n a)

theorem posRightSimplexCount_def (n : ℕ) (a : Fin n → ℝ) :
    posRightSimplexCount n a = #(posRightSimplexLattice n a) := rfl

/-- For positive intercepts `a`, `P_n(a) > 0` if and only if `∑ i, (a i)⁻¹ ≤ 1`. -/
theorem posRightSimplexCount_pos_iff {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    0 < posRightSimplexCount n a ↔ ∑ i, (a i)⁻¹ ≤ 1 := by
  rw [posRightSimplexCount_def, Finset.card_pos]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hsum ↦ ⟨fun _ ↦ 1,
    (mem_posRightSimplexLattice_iff ha).mpr ⟨fun _ ↦ le_rfl, by simpa [one_div] using hsum⟩⟩⟩
  rw [mem_posRightSimplexLattice_iff ha] at hm
  exact (Finset.sum_le_sum fun i _ ↦ by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm.1 i) (ha i).le).trans hm.2

/-- `posRightSimplexCount` is invariant under coordinate permutations. -/
theorem posRightSimplexCount_comp_equiv {n : ℕ} (σ : Equiv.Perm (Fin n)) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) : posRightSimplexCount n (a ∘ σ) = posRightSimplexCount n a := by
  have haσ : ∀ i, 0 < (a ∘ σ) i := fun i ↦ ha (σ i)
  rw [posRightSimplexCount_def, posRightSimplexCount_def]
  refine Finset.card_bij (fun m _ i ↦ m (σ.symm i)) (fun m hm ↦ ?_)
    (fun _ _ _ _ heq ↦ by ext j; simpa using congrFun heq (σ j)) (fun m hm ↦ ?_)
  · rw [mem_posRightSimplexLattice_iff haσ] at hm; rw [mem_posRightSimplexLattice_iff ha]
    exact ⟨fun i ↦ hm.1 (σ.symm i), (Fintype.sum_equiv σ.symm _
      (fun j ↦ (m j : ℝ) / a (σ j)) fun _ ↦ by simp).le.trans hm.2⟩
  · rw [mem_posRightSimplexLattice_iff ha] at hm
    refine ⟨fun i ↦ m (σ i), (mem_posRightSimplexLattice_iff haσ).mpr ⟨fun i ↦ hm.1 (σ i),
      by simpa [Function.comp_apply] using
        (Fintype.sum_equiv σ _ (fun j ↦ (m j : ℝ) / a j) fun _ ↦ rfl).le.trans hm.2⟩,
      by ext i; simp⟩

/-- Increasing positive intercepts cannot decrease `posRightSimplexCount`. -/
theorem posRightSimplexCount_mono {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hab : ∀ i, a i ≤ b i) : posRightSimplexCount n a ≤ posRightSimplexCount n b := by
  rw [posRightSimplexCount_def, posRightSimplexCount_def]
  refine Finset.card_le_card fun m hm ↦ ?_
  rw [mem_posRightSimplexLattice_iff ha] at hm
  rw [mem_posRightSimplexLattice_iff fun i ↦ (ha i).trans_le (hab i)]
  exact ⟨hm.1, (Finset.sum_le_sum fun i _ ↦
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (ha i) (hab i)).trans hm.2⟩

/-- Unit-shift identity: when `σ = ∑ i, (a i)⁻¹ < 1`, shifting `m ↦ m + 1` identifies
`nonnegRightSimplexLattice n (fun i ↦ (1 - σ) * a i)` with `posRightSimplexLattice n a`. -/
theorem card_nonnegRightSimplexLattice_shift {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hσ : ∑ i, (a i)⁻¹ < 1) :
    #(nonnegRightSimplexLattice n (fun i ↦ (1 - ∑ j, (a j)⁻¹) * a i)) =
      posRightSimplexCount n a := by
  set c : ℝ := 1 - ∑ j, (a j)⁻¹; have hc : 0 < c := sub_pos.mpr hσ
  have hac : ∀ i, 0 < c * a i := fun i ↦ mul_pos hc (ha i)
  rw [posRightSimplexCount_def]
  refine Finset.card_bij (fun m _ i ↦ m i + 1) (fun m hm ↦ ?_)
    (fun _ _ _ _ heq ↦ by ext i; have := congrFun heq i; omega) (fun m hm ↦ ?_)
  · rw [mem_nonnegRightSimplexLattice_iff hac] at hm; rw [mem_posRightSimplexLattice_iff ha]
    have hsum : ∑ i, ((m i + 1 : ℕ) : ℝ) / a i = (∑ i, (m i : ℝ) / a i) + ∑ i, (a i)⁻¹ := by
      simp only [Nat.cast_add, Nat.cast_one, add_div, Finset.sum_add_distrib, one_div]
    have hmul := mul_le_mul_of_nonneg_left hm hc.le; rw [mul_one, Finset.mul_sum] at hmul
    have : ∑ i, (m i : ℝ) / a i ≤ c := (Finset.sum_congr rfl fun i _ ↦ by
      rw [← mul_div_assoc, mul_div_mul_left _ _ hc.ne']).le.trans hmul
    exact ⟨fun _ ↦ Nat.succ_le_succ (Nat.zero_le _), by linarith⟩
  · rw [mem_posRightSimplexLattice_iff ha] at hm
    refine ⟨fun i ↦ m i - 1, (mem_nonnegRightSimplexLattice_iff hac).mpr ?_,
      by ext i; exact Nat.sub_add_cancel (hm.1 i)⟩
    have hsub : ∑ i, ((m i - 1 : ℕ) : ℝ) / a i = (∑ i, (m i : ℝ) / a i) - ∑ i, (a i)⁻¹ := by
      simp only [Nat.cast_sub (hm.1 _), Nat.cast_one, sub_div, Finset.sum_sub_distrib, one_div]
    have hdiv := div_le_div_of_nonneg_right (by linarith [hm.2] :
      ∑ i, ((m i - 1 : ℕ) : ℝ) / a i ≤ c) hc.le
    rw [div_self hc.ne', Finset.sum_div] at hdiv
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [div_div, mul_comm (a i) c]).le.trans hdiv

/-- Weighted nonnegative lattice count: for `w i > 0` and `0 ≤ L`, the number of `m : Fin n → ℕ`
with `∑ i, w i * m i ≤ L` equals `posRightSimplexCount n (fun i ↦ (L + ∑ j, w j) / w i)`. -/
theorem card_weightedNatSimplex_eq_posRightSimplexCount {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) {L : ℝ} (hL : 0 ≤ L) (hn : 0 < n) :
    #((Fintype.piFinset fun i : Fin n ↦ Finset.Iic ⌊L / w i⌋₊).filter
        fun m ↦ ∑ i, w i * (m i : ℝ) ≤ L) =
      posRightSimplexCount n (fun i ↦ (L + ∑ j, w j) / w i) := by
  set S : ℝ := ∑ j, w j
  have hLS : 0 < L + S := add_pos_of_nonneg_of_pos hL
    (Finset.sum_pos (fun i _ ↦ hw i) (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)))
  have ha : ∀ i, 0 < (L + S) / w i := fun i ↦ div_pos hLS (hw i)
  have hrew : ∀ m : Fin n → ℕ, ∑ i, ((m i + 1 : ℕ) : ℝ) / ((L + S) / w i) =
      ((∑ i, w i * (m i : ℝ)) + S) / (L + S) := fun m ↦ by
    rw [add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; field_simp [(hw i).ne', hLS.ne']
  rw [posRightSimplexCount_def]
  refine Finset.card_bij (fun m _ i ↦ m i + 1) (fun m hm ↦ ?_)
    (fun _ _ _ _ heq ↦ by ext i; have := congrFun heq i; omega) (fun m hm ↦ ?_)
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic] at hm
    exact (mem_posRightSimplexLattice_iff ha).mpr
      ⟨fun _ ↦ Nat.succ_le_succ (Nat.zero_le _), by rw [hrew, div_le_one hLS]; linarith [hm.2]⟩
  · rw [mem_posRightSimplexLattice_iff ha] at hm
    have hinv : (fun i ↦ m i - 1 + 1) = m := by ext i; exact Nat.sub_add_cancel (hm.1 i)
    have hsum_le : ∑ i, w i * ((m i - 1 : ℕ) : ℝ) ≤ L := by
      have h2 := hm.2; rw [← hinv, hrew, div_le_one hLS] at h2; linarith
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
    refine ⟨fun i ↦ m i - 1, ⟨fun i ↦ (Nat.le_floor_iff (div_nonneg hL (hw i).le)).mpr ?_,
      hsum_le⟩, hinv⟩
    rw [le_div_iff₀ (hw i), mul_comm]
    exact (Finset.single_le_sum (f := fun j ↦ w j * ((m j - 1 : ℕ) : ℝ))
      (fun j _ ↦ mul_nonneg (hw j).le (Nat.cast_nonneg _)) (Finset.mem_univ i)).trans hsum_le

/-- Equal-intercept count: for `0 < c`, `P_n(c, ..., c) = ⌊c⌋₊.choose n`. -/
theorem posRightSimplexCount_const (n : ℕ) {c : ℝ} (hc : 0 < c) :
    posRightSimplexCount n (fun _ ↦ c) = Nat.choose ⌊c⌋₊ n := by
  have hset : posRightSimplexLattice n (fun _ ↦ c) = posOrthantSimplexLattice n c := by
    ext m; rw [mem_posRightSimplexLattice_iff (fun _ ↦ hc), mem_posOrthantSimplexLattice_iff,
      ← Finset.sum_div, div_le_one hc, and_comm]
  rw [posRightSimplexCount_def, hset, card_posOrthantSimplexLattice_eq]
  by_cases hnc : (n : ℝ) ≤ c
  · rw [card_orthantSimplexLattice_eq_choose n (sub_nonneg.mpr hnc)]
    have := Nat.floor_sub_natCast c n; have : n ≤ ⌊c⌋₊ := (Nat.le_floor_iff hc.le).mpr hnc
    rw [show ⌊c - (n : ℝ)⌋₊ + n = ⌊c⌋₊ by omega]
  · push Not at hnc
    rw [orthantSimplexLattice_eq_empty_of_lt_zero (sub_neg.mpr hnc), Finset.card_empty]
    exact (Nat.choose_eq_zero_of_lt ((Nat.floor_lt hc.le).mpr hnc)).symm

/-- Real falling-factorial upper bound (`1 ≤ n`, `n - 1 ≤ c`, `0 < c`). -/
theorem factorial_mul_posRightSimplexCount_const_le {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc0 : 0 < c)
    (hc : (n : ℝ) - 1 ≤ c) :
    (Nat.factorial n : ℝ) * (posRightSimplexCount n (fun _ ↦ c) : ℝ) ≤
      (descPochhammer ℝ n).eval c := by
  rw [posRightSimplexCount_const n hc0, ← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose, ← descPochhammer_eval_eq_descFactorial (R := ℝ)]
  have h1 : n - 1 ≤ ⌊c⌋₊ :=
    (Nat.le_floor_iff hc0.le).mpr (by rw [Nat.cast_sub hn, Nat.cast_one]; exact hc)
  exact monotoneOn_descPochhammer_eval n
    (by simpa [Nat.cast_sub hn] using (Nat.cast_le (α := ℝ)).mpr h1) hc (Nat.floor_le hc0.le)

/-- For `1 ≤ n` and `n ≤ c`, `n! * P_n(c, ..., c) = (descPochhammer ℝ n).eval c` iff `c ∈ ℕ`. -/
theorem factorial_mul_posRightSimplexCount_const_eq_iff {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc : (n : ℝ) ≤ c) :
    (Nat.factorial n : ℝ) * (posRightSimplexCount n (fun _ ↦ c) : ℝ) =
      (descPochhammer ℝ n).eval c ↔ ∃ N : ℕ, n ≤ N ∧ c = N := by
  have hc0 : 0 < c := lt_of_lt_of_le (by exact_mod_cast hn) hc
  rw [posRightSimplexCount_const n hc0, ← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose, ← descPochhammer_eval_eq_descFactorial (R := ℝ)]
  refine ⟨fun heq ↦ ?_, fun ⟨N, _, hN⟩ ↦ by subst hN; rw [Nat.floor_natCast]⟩
  have hn_le_fl : n ≤ ⌊c⌋₊ := (Nat.le_floor_iff hc0.le).mpr hc
  refine ⟨⌊c⌋₊, hn_le_fl, ?_⟩; by_contra hne
  have hlt : (⌊c⌋₊ : ℝ) < c := lt_of_le_of_ne (Nat.floor_le hc0.le) (Ne.symm hne)
  rw [descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_prod_range] at heq
  refine (Finset.prod_lt_prod_of_nonempty₀ (fun j hj ↦ ?_) (fun _ _ ↦ by linarith)
    (Finset.nonempty_range_iff.mpr (by omega))).ne heq
  have : (j : ℝ) < (⌊c⌋₊ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Finset.mem_range.mp hj) hn_le_fl
  linarith

/-! ### 3. Falling-Factorial Defect Polynomial and Yau's Polynomial -/

/-- The falling-factorial defect polynomial `p_q(X) = (X - 1)^q - descPochhammer ℝ q`. -/
noncomputable def fallingDefectPoly (q : ℕ) : ℝ[X] := (Polynomial.X - 1) ^ q - descPochhammer ℝ q

theorem fallingDefectPoly_def (q : ℕ) :
    fallingDefectPoly q = (Polynomial.X - 1) ^ q - descPochhammer ℝ q := rfl

/-- The evaluation `p_q(v) = (v - 1)^q - (v)_q` of the falling-factorial defect polynomial. -/
noncomputable def fallingDefect (q : ℕ) (v : ℝ) : ℝ := (v - 1) ^ q - (descPochhammer ℝ q).eval v

theorem fallingDefect_def (q : ℕ) (v : ℝ) :
    fallingDefect q v = (v - 1) ^ q - (descPochhammer ℝ q).eval v := rfl

@[simp, grind =] theorem eval_fallingDefectPoly (q : ℕ) (v : ℝ) :
    (fallingDefectPoly q).eval v = fallingDefect q v := by
  simp [fallingDefectPoly_def, fallingDefect_def]

/-- Exact formula `p_3(v) = v - 1` in dimension `3`. -/
theorem fallingDefect_three (v : ℝ) : fallingDefect 3 v = v - 1 := by
  rw [fallingDefect_def, descPochhammer_eval_eq_prod_range]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, one_mul, sub_zero]; ring

private theorem coeff_X_sub_one_pow_sub_one (q : ℕ) (hq : 1 ≤ q) :
    ((Polynomial.X - (1 : ℝ[X])) ^ q).coeff (q - 1) = -(q : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0); rw [Nat.succ_sub_one]
  induction k with
  | zero => simp
  | succ k ih =>
    have h1C : (1 : ℝ[X]) = Polynomial.C (1 : ℝ) := (Polynomial.C_1).symm
    rw [pow_succ, h1C, Polynomial.coeff_mul_X_sub_C]
    have hlead : ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ (k + 1)).coeff (k + 1) = 1 := by
      have hc := ((Polynomial.monic_X_sub_C (1 : ℝ)).pow (k + 1)).coeff_natDegree
      rwa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hc
    rw [← h1C] at hlead; rw [← h1C, ih (by omega), hlead, one_mul]; push_cast; ring

private theorem coeff_descPochhammer_sub_one (q : ℕ) (hq : 1 ≤ q) :
    (descPochhammer ℝ q).coeff (q - 1) = -((q : ℝ) * ((q : ℝ) - 1) / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0); rw [Nat.succ_sub_one]
  induction k with
  | zero => simp [descPochhammer_one]
  | succ k ih =>
    rw [descPochhammer_succ_right, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_X_sub_C]
    have hlead : (descPochhammer ℝ (k + 1)).coeff (k + 1) = 1 := by
      have hc := (monic_descPochhammer (R := ℝ) (k + 1)).coeff_natDegree
      rwa [descPochhammer_natDegree (R := ℝ) (k + 1)] at hc
    rw [ih (by omega), hlead]; push_cast; ring

/-- For `1 ≤ q`, `fallingDefectPoly q` has degree at most `q - 1`. -/
theorem natDegree_fallingDefectPoly_le {q : ℕ} (hq : 1 ≤ q) :
    (fallingDefectPoly q).natDegree ≤ q - 1 := by
  have h1C : (1 : ℝ[X]) = Polynomial.C (1 : ℝ) := (Polynomial.C_1).symm
  have h1_deg : ((Polynomial.X - (1 : ℝ[X])) ^ q).natDegree = q := by
    rw [h1C, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have h2_deg : (descPochhammer ℝ q).natDegree = q := descPochhammer_natDegree ℝ q
  rw [fallingDefectPoly_def]
  have hle := (Polynomial.natDegree_sub_le ((Polynomial.X - (1 : ℝ[X])) ^ q)
    (descPochhammer ℝ q)).trans (by rw [h1_deg, h2_deg, max_self])
  by_cases hzero : (Polynomial.X - (1 : ℝ[X])) ^ q - descPochhammer ℝ q = 0
  · simp [hzero]
  · have hcoeff1 : ((Polynomial.X - (1 : ℝ[X])) ^ q).coeff q = 1 := by
      have hm : ((Polynomial.X - (1 : ℝ[X])) ^ q).Monic := by
        rw [h1C]; exact (Polynomial.monic_X_sub_C (1 : ℝ)).pow q
      have hc := hm.coeff_natDegree; rwa [h1_deg] at hc
    have hcoeff2 : (descPochhammer ℝ q).coeff q = 1 := by
      have hc := (monic_descPochhammer ℝ q).coeff_natDegree; rwa [h2_deg] at hc
    have hne : ((Polynomial.X - (1 : ℝ[X])) ^ q - descPochhammer ℝ q).natDegree ≠ q := fun heq ↦ by
      have := Polynomial.leadingCoeff_ne_zero.mpr hzero
      rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub, hcoeff1, hcoeff2, sub_self] at this
      exact this rfl
    omega

/-- Coefficient of `X ^ (q - 1)` in `fallingDefectPoly q` for `1 ≤ q`: `q * (q - 3) / 2`. -/
theorem coeff_fallingDefectPoly_sub_one {q : ℕ} (hq : 1 ≤ q) :
    (fallingDefectPoly q).coeff (q - 1) = (q : ℝ) * ((q : ℝ) - 3) / 2 := by
  rw [fallingDefectPoly_def, Polynomial.coeff_sub, coeff_X_sub_one_pow_sub_one q hq,
    coeff_descPochhammer_sub_one q hq]; ring

/-- Yau's polynomial `g_n(a) = ∏ i, (a i - 1) - p_n(a_{n - 1})` for `n ≥ 1`, and `1` for `n = 0`. -/
noncomputable def yauPoly : ∀ (n : ℕ), (Fin n → ℝ) → ℝ
  | 0, _ => 1
  | d + 1, a => (∏ i : Fin (d + 1), (a i - 1)) - fallingDefect (d + 1) (a (Fin.last d))

@[simp, grind =] theorem yauPoly_zero (a : Fin 0 → ℝ) : yauPoly 0 a = 1 := rfl

@[simp, grind =] theorem yauPoly_succ (d : ℕ) (a : Fin (d + 1) → ℝ) :
    yauPoly (d + 1) a =
      (∏ i : Fin (d + 1), (a i - 1)) - fallingDefect (d + 1) (a (Fin.last d)) := rfl

/-- Explicit formula for `yauPoly n a` for any positive dimension `0 < n`. -/
theorem yauPoly_of_pos {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    yauPoly n a =
      (∏ i : Fin n, (a i - 1)) - fallingDefect n (a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  cases n with | zero => exact absurd hn (lt_irrefl 0) | succ _ => rfl

/-- On equal intercepts `fun _ ↦ c`, Yau's polynomial equals `(descPochhammer ℝ (d + 1)).eval c`. -/
theorem yauPoly_const (d : ℕ) (c : ℝ) :
    yauPoly (d + 1) (fun _ ↦ c) = (descPochhammer ℝ (d + 1)).eval c := by
  rw [yauPoly_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, fallingDefect_def]; ring

/-- Equal-intercept evaluation of `yauPoly n` for arbitrary positive dimension `0 < n`. -/
theorem yauPoly_const_of_pos {n : ℕ} (hn : 0 < n) (c : ℝ) :
    yauPoly n (fun _ ↦ c) = (descPochhammer ℝ n).eval c := by
  cases n with | zero => exact absurd hn (lt_irrefl 0) | succ d => exact yauPoly_const d c

/-! ### 4. Hyperplane Slicing Along the Last Coordinate -/

/-- Real last-coordinate slice cutoff `τ(a) = a_d * (1 - ∑_{i < d} a_i⁻¹)`. -/
noncomputable def lastSliceCutoff {d : ℕ} (a : Fin (d + 1) → ℝ) : ℝ :=
  a (Fin.last d) * (1 - ∑ i : Fin d, (a i.castSucc)⁻¹)

theorem lastSliceCutoff_def {d : ℕ} (a : Fin (d + 1) → ℝ) :
    lastSliceCutoff a = a (Fin.last d) * (1 - ∑ i : Fin d, (a i.castSucc)⁻¹) := rfl

/-- Maximum nonempty slice index `M(a) = ⌊lastSliceCutoff a⌋₊` along the last coordinate. -/
noncomputable def lastSliceMax {d : ℕ} (a : Fin (d + 1) → ℝ) : ℕ := ⌊lastSliceCutoff a⌋₊

theorem lastSliceMax_def {d : ℕ} (a : Fin (d + 1) → ℝ) :
    lastSliceMax a = ⌊lastSliceCutoff a⌋₊ := rfl

/-- The `d`-dimensional intercepts `a_i * (1 - k / a_d)` of the slice `x_d = k`. -/
noncomputable def sliceIntercepts {d : ℕ} (a : Fin (d + 1) → ℝ) (k : ℕ) : Fin d → ℝ :=
  fun i ↦ a i.castSucc * (1 - (k : ℝ) / a (Fin.last d))

theorem sliceIntercepts_def {d : ℕ} (a : Fin (d + 1) → ℝ) (k : ℕ) :
    sliceIntercepts a k = fun i ↦ a i.castSucc * (1 - (k : ℝ) / a (Fin.last d)) := rfl

@[simp, grind =] theorem sliceIntercepts_apply {d : ℕ} (a : Fin (d + 1) → ℝ) (k : ℕ) (i : Fin d) :
    sliceIntercepts a k i = a i.castSucc * (1 - (k : ℝ) / a (Fin.last d)) := rfl

/-- For `1 ≤ d`, positive `a`, and `P_{d+1}(a) > 0`, `1 ≤ lastSliceCutoff a < a_d`. -/
theorem one_le_lastSliceCutoff_and_lt {d : ℕ} (hd : 1 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (hpos : 0 < posRightSimplexCount (d + 1) a) :
    1 ≤ lastSliceCutoff a ∧ lastSliceCutoff a < a (Fin.last d) := by
  have hsum : ∑ i : Fin (d + 1), (a i)⁻¹ ≤ 1 := (posRightSimplexCount_pos_iff ha).mp hpos
  rw [Fin.sum_univ_castSucc] at hsum
  have had : 0 < a (Fin.last d) := ha (Fin.last d)
  have hrest : 0 < ∑ i : Fin d, (a i.castSucc)⁻¹ := Finset.sum_pos
    (fun i _ ↦ inv_pos.mpr (ha i.castSucc)) (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd))
  refine ⟨?_, by rw [lastSliceCutoff_def]; nlinarith⟩
  have h2 := mul_le_mul_of_nonneg_left (by linarith :
    (a (Fin.last d))⁻¹ ≤ 1 - ∑ i : Fin d, (a i.castSucc)⁻¹) had.le
  rwa [mul_inv_cancel₀ had.ne', ← lastSliceCutoff_def] at h2

/-- For `1 ≤ d`, positive `a`, and `P_{d+1}(a) > 0`, `1 ≤ lastSliceMax a < a_d`. -/
theorem one_le_lastSliceMax_and_lt {d : ℕ} (hd : 1 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (hpos : 0 < posRightSimplexCount (d + 1) a) :
    1 ≤ lastSliceMax a ∧ (lastSliceMax a : ℝ) < a (Fin.last d) := by
  obtain ⟨h1, h2⟩ := one_le_lastSliceCutoff_and_lt hd ha hpos
  exact ⟨(Nat.le_floor_iff (by linarith)).mpr (by simpa using h1),
    lt_of_le_of_lt (Nat.floor_le (by linarith)) h2⟩

/-- For `k ≤ lastSliceMax a`, slice intercepts are positive with reciprocal sum at most `1`. -/
theorem sliceIntercepts_pos_and_inv_sum_le_one {d : ℕ} (hd : 1 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (hpos : 0 < posRightSimplexCount (d + 1) a)
    {k : ℕ} (hk : k ≤ lastSliceMax a) :
    (∀ i, 0 < sliceIntercepts a k i) ∧ ∑ i : Fin d, (sliceIntercepts a k i)⁻¹ ≤ 1 := by
  obtain ⟨h1, h2⟩ := one_le_lastSliceCutoff_and_lt hd ha hpos
  have had : 0 < a (Fin.last d) := ha (Fin.last d)
  have hk_tau : (k : ℝ) ≤ lastSliceCutoff a :=
    (Nat.cast_le (α := ℝ)).mpr hk |>.trans (Nat.floor_le (by linarith))
  have hfac : 0 < 1 - (k : ℝ) / a (Fin.last d) :=
    sub_pos.mpr ((div_lt_one had).mpr (hk_tau.trans_lt h2))
  refine ⟨fun i ↦ mul_pos (ha i.castSucc) hfac, ?_⟩
  rw [show ∑ i : Fin d, (sliceIntercepts a k i)⁻¹ =
      (∑ i : Fin d, (a i.castSucc)⁻¹) / (1 - (k : ℝ) / a (Fin.last d)) by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sliceIntercepts_apply, mul_inv, ← div_eq_mul_inv],
    div_le_one hfac]
  have : (k : ℝ) / a (Fin.last d) ≤ 1 - ∑ i : Fin d, (a i.castSucc)⁻¹ := by
    rw [div_le_iff₀ had, mul_comm]; exact hk_tau
  linarith

/-- Every slice `k ≤ lastSliceMax a` has strictly positive lattice-point count `P_d > 0`. -/
theorem posRightSimplexCount_sliceIntercepts_pos {d : ℕ} (hd : 1 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (hpos : 0 < posRightSimplexCount (d + 1) a)
    {k : ℕ} (hk : k ≤ lastSliceMax a) : 0 < posRightSimplexCount d (sliceIntercepts a k) := by
  obtain ⟨hsi_pos, hsi_sum⟩ := sliceIntercepts_pos_and_inv_sum_le_one hd ha hpos hk
  exact (posRightSimplexCount_pos_iff hsi_pos).mpr hsi_sum

/-- For `2 ≤ d` and `k ≤ lastSliceMax a`, every slice intercept strictly exceeds `1`. -/
theorem one_lt_sliceIntercepts {d : ℕ} (hd : 2 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (hpos : 0 < posRightSimplexCount (d + 1) a)
    {k : ℕ} (hk : k ≤ lastSliceMax a) (i : Fin d) : 1 < sliceIntercepts a k i := by
  obtain ⟨hsi_pos, hsi_sum⟩ := sliceIntercepts_pos_and_inv_sum_le_one (by omega) ha hpos hk
  have herase : 0 < ∑ j ∈ univ.erase i, (sliceIntercepts a k j)⁻¹ := Finset.sum_pos
    (fun j _ ↦ inv_pos.mpr (hsi_pos j)) (by
      rw [← card_pos, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega)
  have hsplit : (sliceIntercepts a k i)⁻¹ + ∑ j ∈ univ.erase i, (sliceIntercepts a k j)⁻¹ ≤ 1 := by
    rwa [add_sum_erase univ (fun j ↦ (sliceIntercepts a k j)⁻¹) (mem_univ i)]
  exact (inv_lt_one_iff₀.mp (by linarith)).resolve_left (not_le.mpr (hsi_pos i))

/-- Hyperplane slicing decomposition: `P_{d+1}(a)` equals the sum of `P_d(sliceIntercepts a k)`
over `k ∈ Finset.Icc 1 (lastSliceMax a)`. -/
theorem posRightSimplexCount_succ_eq_sum_slices {d : ℕ} (hd : 1 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (hpos : 0 < posRightSimplexCount (d + 1) a) :
    posRightSimplexCount (d + 1) a =
      ∑ k ∈ Finset.Icc 1 (lastSliceMax a), posRightSimplexCount d (sliceIntercepts a k) := by
  obtain ⟨h1, h2⟩ := one_le_lastSliceCutoff_and_lt hd ha hpos
  have had : 0 < a (Fin.last d) := ha (Fin.last d)
  let snoc (k : ℕ) (g : Fin d → ℕ) : Fin (d + 1) → ℕ := Fin.snoc g k
  have hsnoc_inj : ∀ k, Function.Injective (snoc k) := fun k _ _ h ↦ by
    ext i; simpa [snoc] using congrFun h i.castSucc
  have hdiv_eq : ∀ (k : ℕ) (g : Fin d → ℕ), ∑ i : Fin d, (g i : ℝ) / sliceIntercepts a k i =
      (∑ i : Fin d, (g i : ℝ) / a i.castSucc) / (1 - (k : ℝ) / a (Fin.last d)) := fun k g ↦ by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sliceIntercepts_apply, div_mul_eq_div_div]
  have hbi : posRightSimplexLattice (d + 1) a = (Finset.Icc 1 (lastSliceMax a)).biUnion fun k ↦
      (posRightSimplexLattice d (sliceIntercepts a k)).image (snoc k) := by
    ext m; rw [mem_posRightSimplexLattice_iff ha, Finset.mem_biUnion]; constructor
    · intro ⟨hm1, hmsum⟩; rw [Fin.sum_univ_castSucc] at hmsum
      have hrest : ∑ i : Fin d, (a i.castSucc)⁻¹ ≤ ∑ i : Fin d, (m i.castSucc : ℝ) / a i.castSucc :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [← one_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hm1 i.castSucc) (ha i.castSucc).le
      have hmd_tau : (m (Fin.last d) : ℝ) ≤ lastSliceCutoff a := by
        rw [lastSliceCutoff_def]
        exact (div_le_iff₀ had).mp (by linarith) |>.trans_eq (mul_comm _ _)
      have hmd_M : m (Fin.last d) ≤ lastSliceMax a := (Nat.le_floor_iff (by linarith)).mpr hmd_tau
      refine ⟨m (Fin.last d), Finset.mem_Icc.mpr ⟨hm1 (Fin.last d), hmd_M⟩,
        Finset.mem_image.mpr ⟨Fin.init m, ?_, Fin.snoc_init_self m⟩⟩
      rw [mem_posRightSimplexLattice_iff
        (sliceIntercepts_pos_and_inv_sum_le_one hd ha hpos hmd_M).1]
      have hfac : 0 < 1 - (m (Fin.last d) : ℝ) / a (Fin.last d) :=
        sub_pos.mpr ((div_lt_one had).mpr (hmd_tau.trans_lt h2))
      exact ⟨fun i ↦ hm1 i.castSucc,
        by rw [hdiv_eq, div_le_one hfac]; simpa [Fin.init_def] using by linarith⟩
    · rintro ⟨k, hk, hmem⟩
      rw [Finset.mem_Icc] at hk; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hmem
      rw [mem_posRightSimplexLattice_iff
        (sliceIntercepts_pos_and_inv_sum_le_one hd ha hpos hk.2).1] at hg
      have hk_tau := (Nat.cast_le (α := ℝ)).mpr hk.2 |>.trans (Nat.floor_le (by linarith))
      have hfac : 0 < 1 - (k : ℝ) / a (Fin.last d) :=
        sub_pos.mpr ((div_lt_one had).mpr (hk_tau.trans_lt h2))
      refine ⟨fun i ↦ Fin.lastCases (by simpa [snoc] using hk.1)
        (fun j ↦ by simpa [snoc] using hg.1 j) i, ?_⟩
      rw [Fin.sum_univ_castSucc]; simp only [snoc, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hdiv_eq, div_le_one hfac] at hg; linarith [hg.2]
  have hdisj : ((Finset.Icc 1 (lastSliceMax a) : Set ℕ)).PairwiseDisjoint
      fun k ↦ (posRightSimplexLattice d (sliceIntercepts a k)).image (snoc k) := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro m hm₁ hm₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hm₁; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hm₂
    exact hne (by simpa [snoc] using congrFun heq (Fin.last d) : k₂ = k₁).symm
  rw [posRightSimplexCount_def, hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.card_image_of_injective _ (hsnoc_inj k), posRightSimplexCount_def]

/-! ### 5. Truncated Power-Sum and Root-Lifting Inequality -/

private theorem sum_range_sq_and_id_real (N : ℕ) :
    (∑ r ∈ Finset.range N, (r : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6) ∧
      ∑ r ∈ Finset.range N, (r : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, sum_range_succ, ih.1, ih.2]; push_cast; constructor <;> ring

private theorem full_power_sum_base_two {t : ℝ} (ht : 1 < t) :
    (3 : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (t - (k : ℝ)) ^ 2 < (t - 1) * t ^ 2 := by
  set N : ℕ := ⌊t⌋₊; set β : ℝ := t - (N : ℝ)
  have hN1 : 1 ≤ N := (Nat.le_floor_iff (by linarith)).mpr (by simpa using ht.le)
  have hβ0 : 0 ≤ β := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hβ1 : β < 1 := by linarith [Nat.lt_floor_add_one t]
  have hbij : ∑ k ∈ Finset.Icc 1 N, (t - (k : ℝ)) ^ 2 = ∑ r ∈ Finset.range N, ((r : ℝ) + β) ^ 2 :=
    Finset.sum_bij (fun k _ ↦ N - k)
      (fun _ hk ↦ by rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega))
      (fun _ hk₁ _ hk₂ _ ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun r hr ↦ by
        rw [Finset.mem_range] at hr
        exact ⟨N - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ hk ↦ by rw [Finset.mem_Icc] at hk; congr 1; simp only [β, Nat.cast_sub hk.2]; ring)
  obtain ⟨hsq, hid⟩ := sum_range_sq_and_id_real N
  have hsum : ∑ k ∈ Finset.Icc 1 N, (t - (k : ℝ)) ^ 2 =
      (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 +
        2 * β * ((N : ℝ) * ((N : ℝ) - 1) / 2) + (N : ℝ) * β ^ 2 := by
    rw [hbij]; simp_rw [add_sq, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
      show ∀ r : ℕ, 2 * (r : ℝ) * β = (2 * β) * (r : ℝ) by intro; ring, ← mul_sum, hsq, hid]
  have hdiff : (t - 1) * t ^ 2 - 3 * ∑ k ∈ Finset.Icc 1 N, (t - (k : ℝ)) ^ 2 =
      β ^ 3 + β * ((N : ℝ) - β) + (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    rw [hsum, show t = (N : ℝ) + β by ring]; ring
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  by_cases hN2 : 2 ≤ N
  · have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    nlinarith [pow_nonneg hβ0 3, mul_nonneg hβ0 (by linarith : 0 ≤ (N : ℝ) - β)]
  · have : (N : ℝ) = 1 := by exact_mod_cast (by omega : N = 1)
    have hβp : 0 < β := by linarith
    nlinarith [pow_pos hβp 3, mul_pos hβp (by linarith : 0 < (N : ℝ) - β)]

private noncomputable def powerSumGap (m : ℕ) (t : ℝ) : ℝ :=
  (t - 1) * t ^ m - ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (t - (k : ℝ)) ^ m

private def powerSumGapFixed (m N : ℕ) (t : ℝ) : ℝ :=
  (t - 1) * t ^ m - ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 N, (t - (k : ℝ)) ^ m

private theorem powerSumGap_eq_fixed_of_Ico {m N : ℕ} {t : ℝ} (hlo : (N : ℝ) ≤ t)
    (hhi : t < (N : ℝ) + 1) : powerSumGap m t = powerSumGapFixed m N t := by
  simp [powerSumGap, powerSumGapFixed,
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg N) hlo)).mpr ⟨hlo, hhi⟩]

private theorem powerSumGap_at_nat_succ (m : ℕ) (hm : 1 ≤ m) (N : ℕ) :
    powerSumGap m ((N + 1 : ℕ) : ℝ) = powerSumGapFixed m N ((N + 1 : ℕ) : ℝ) := by
  simp only [powerSumGap, powerSumGapFixed, Nat.floor_natCast]
  rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), sub_self, zero_pow (by omega : m ≠ 0), zero_add]

private theorem hasDerivAt_powerSumGapFixed (m N : ℕ) (t : ℝ) :
    HasDerivAt (powerSumGapFixed (m + 1) N)
      (t ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * (t - 1) * t ^ m -
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 N, (t - (k : ℝ)) ^ m) t := by
  unfold powerSumGapFixed
  have h1 : HasDerivAt (fun u : ℝ ↦ (u - 1) * u ^ (m + 1))
      (1 * t ^ (m + 1) + (t - 1) * (((m + 1 : ℕ) : ℝ) * t ^ m)) t :=
    ((hasDerivAt_id t).sub_const 1).mul (hasDerivAt_pow (m + 1) t)
  have h2 : HasDerivAt (fun u : ℝ ↦ ∑ k ∈ Finset.Icc 1 N, (u - (k : ℝ)) ^ (m + 1))
      (∑ k ∈ Finset.Icc 1 N, ((m + 1 : ℕ) : ℝ) * (t - (k : ℝ)) ^ m) t :=
    HasDerivAt.fun_sum fun k _ ↦ by
      simpa using ((hasDerivAt_id t).sub_const (k : ℝ)).fun_pow (m + 1)
  convert h1.sub (h2.const_mul ((m + 2 : ℕ) : ℝ)) using 1; rw [← Finset.mul_sum]; ring

private theorem powerSumGap_pos (m : ℕ) (hm : 2 ≤ m) {t : ℝ} (ht : 1 < t) :
    0 < powerSumGap m t := by
  induction m, hm using Nat.le_induction generalizing t with
  | base => simpa [powerSumGap, sub_pos] using full_power_sum_base_two ht
  | succ m hm ih =>
    have hmono : ∀ N : ℕ, 1 ≤ N →
        StrictMonoOn (powerSumGapFixed (m + 1) N) (Set.Icc (N : ℝ) ((N : ℝ) + 1)) := fun N hN ↦ by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (by unfold powerSumGapFixed; fun_prop : Continuous _).continuousOn fun u hu ↦ ?_
      rw [interior_Icc] at hu; rw [(hasDerivAt_powerSumGapFixed m N u).deriv]
      have hu1 : 1 < u := lt_of_le_of_lt (by exact_mod_cast hN) hu.1
      have hgap := ih hu1; rw [powerSumGap_eq_fixed_of_Ico hu.1.le hu.2] at hgap
      unfold powerSumGapFixed at hgap
      rw [show u ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * (u - 1) * u ^ m -
          ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 N, (u - (k : ℝ)) ^ m =
        u ^ m + ((m + 2 : ℕ) : ℝ) *
          ((u - 1) * u ^ m - ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 N, (u - (k : ℝ)) ^ m) by
        push_cast; ring]
      nlinarith [pow_pos (by linarith : 0 < u) m, hgap]
    have hstep_pos : ∀ K : ℕ, 1 ≤ K → {u : ℝ} → (K : ℝ) < u → u ≤ (K : ℝ) + 1 →
        powerSumGap (m + 1) (K : ℝ) < powerSumGapFixed (m + 1) K u := fun K hK {_} hKu huK ↦ by
      simpa [← powerSumGap_eq_fixed_of_Ico le_rfl (by linarith : (K : ℝ) < (K : ℝ) + 1)] using
        hmono K hK (Set.left_mem_Icc.mpr (by linarith)) ⟨hKu.le, huK⟩ hKu
    have hnat : ∀ N : ℕ, 1 ≤ N → 0 ≤ powerSumGap (m + 1) (N : ℝ) := fun N hN ↦ by
      induction N, hN using Nat.le_induction with
      | base => simp [powerSumGap]
      | succ N hN ihN =>
        rw [powerSumGap_at_nat_succ (m + 1) (by omega) N]
        linarith [hstep_pos N hN (u := ((N + 1 : ℕ) : ℝ)) (by push_cast; linarith)
          (by push_cast; linarith)]
    set N : ℕ := ⌊t⌋₊
    have hN1 : 1 ≤ N := (Nat.le_floor_iff (by linarith)).mpr (by simpa using ht.le)
    have hlo : (N : ℝ) ≤ t := Nat.floor_le (by linarith)
    by_cases heq : (N : ℝ) = t
    · have hN2 : 2 ≤ N := by
        by_contra hlt2; have : (N : ℝ) = 1 := by exact_mod_cast (by omega : N = 1)
        linarith
      obtain ⟨K, hNK⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      rw [← heq, hNK, powerSumGap_at_nat_succ (m + 1) (by omega) K]
      linarith [hnat K (by omega), hstep_pos K (by omega) (u := ((K + 1 : ℕ) : ℝ))
        (by push_cast; linarith) (by push_cast; linarith)]
    · rw [powerSumGap_eq_fixed_of_Ico hlo (Nat.lt_floor_add_one t)]
      linarith [hnat N hN1,
        hstep_pos N hN1 (lt_of_le_of_ne hlo heq) (Nat.lt_floor_add_one t).le]

/-- Truncated power-sum inequality: for `2 ≤ d`, `1 < t`, and `M < t`,
`(d + 1) * ∑ k ∈ Icc 1 M, (t - k)^d < (t - 1) * t^d`. -/
theorem truncated_power_sum_lt {d M : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 1 < t) (hMt : (M : ℝ) < t) :
    ((d + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 M, (t - (k : ℝ)) ^ d < (t - 1) * t ^ d := by
  have hfull :
      ((d + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (t - (k : ℝ)) ^ d < (t - 1) * t ^ d := by
    have := powerSumGap_pos d hd ht; unfold powerSumGap at this; linarith
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right ((Nat.le_floor_iff (by linarith)).mpr hMt.le)) fun k hk _ ↦ ?_)
    (Nat.cast_nonneg _)).trans_lt hfull
  rw [Finset.mem_Icc] at hk
  have := (Nat.cast_le (α := ℝ)).mpr hk.2 |>.trans (Nat.floor_le (by linarith))
  exact pow_nonneg (by linarith) d

/-- Truncated root-lifting inequality: for `2 ≤ d`, `1 < t`, `1 ≤ M < t`, and roots
`0 ≤ ρ h ≤ t - M` (`h : Fin d`),
`(d + 1) * ∑ k ∈ Icc 1 M, ∏ h, (t - k - ρ h) < (t - 1) * ∏ h, (t - ρ h)`. -/
theorem truncated_root_lifting_lt {d M : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 1 < t)
    (hM1 : 1 ≤ M) (hMt : (M : ℝ) < t) {ρ : Fin d → ℝ}
    (hρ0 : ∀ h, 0 ≤ ρ h) (hρx : ∀ h, ρ h ≤ t - (M : ℝ)) :
    ((d + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 M, ∏ h : Fin d, (t - (k : ℝ) - ρ h) <
      (t - 1) * ∏ h : Fin d, (t - ρ h) := by
  have hstep : ∀ (j : ℕ) (_ : j ≤ d),
      ((d + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 M,
        ((t - (k : ℝ)) ^ (d - j) * ∏ h : Fin d, if h.1 < j then (t - (k : ℝ) - ρ h) else 1) <
      (t - 1) * (t ^ (d - j) * ∏ h : Fin d, if h.1 < j then (t - ρ h) else 1) := by
    intro j hj; induction j with
    | zero => simpa using truncated_power_sum_lt hd ht hMt
    | succ j ih =>
      let h₀ : Fin d := ⟨j, hj⟩
      have hfac_pos : 0 < 1 - ρ h₀ / t := by
        rw [sub_pos, div_lt_one (by linarith)]
        have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
        linarith [hρx h₀]
      have hsplit : ∀ u : ℝ, u ≠ 0 → u ^ (d - (j + 1)) *
            (∏ h : Fin d, if h.1 < j + 1 then (u - ρ h) else 1) =
          (1 - ρ h₀ / u) * (u ^ (d - j) * ∏ h : Fin d, if h.1 < j then (u - ρ h) else 1) := by
        intro u hu
        have hp : (∏ h : Fin d, if h.1 < j + 1 then (u - ρ h) else 1) =
            (u - ρ h₀) * ∏ h : Fin d, if h.1 < j then (u - ρ h) else 1 := by
          rw [← mul_prod_erase univ _ (mem_univ h₀), ← mul_prod_erase univ _ (mem_univ h₀)]
          simp only [h₀, Nat.lt_succ_self, ↓reduceIte, lt_irrefl, one_mul]; congr 1
          refine prod_congr rfl fun h hh ↦ ?_
          have : h.1 ≠ j := fun heq ↦ (mem_erase.mp hh).1 (Fin.ext heq)
          simp [show h.1 < j + 1 ↔ h.1 < j by omega]
        rw [hp, show u ^ (d - j) = u ^ (d - (j + 1)) * u by
          rw [← pow_succ, show d - (j + 1) + 1 = d - j by omega]]
        field_simp [hu]
      have hlhs : ∑ k ∈ Finset.Icc 1 M, ((t - (k : ℝ)) ^ (d - (j + 1)) *
            ∏ h : Fin d, if h.1 < j + 1 then (t - (k : ℝ) - ρ h) else 1) ≤
          (1 - ρ h₀ / t) * ∑ k ∈ Finset.Icc 1 M, ((t - (k : ℝ)) ^ (d - j) *
            ∏ h : Fin d, if h.1 < j then (t - (k : ℝ) - ρ h) else 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        have hk_le : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk.2
        have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        have huk : 0 < t - (k : ℝ) := by linarith
        rw [hsplit (t - (k : ℝ)) huk.ne']
        refine mul_le_mul_of_nonneg_right
          (by linarith [div_le_div_of_nonneg_left (hρ0 h₀) huk (by linarith : t - (k : ℝ) ≤ t)])
          (mul_nonneg (pow_nonneg huk.le _) (Finset.prod_nonneg fun h _ ↦ ?_))
        split_ifs
        · linarith [hρx h]
        · exact zero_le_one
      have hrhs :
          (t - 1) * (t ^ (d - (j + 1)) * ∏ h : Fin d, if h.1 < j + 1 then (t - ρ h) else 1) =
          (1 - ρ h₀ / t) *
            ((t - 1) * (t ^ (d - j) * ∏ h : Fin d, if h.1 < j then (t - ρ h) else 1)) := by
        rw [hsplit t (by linarith)]; ring
      rw [hrhs]
      linarith [mul_le_mul_of_nonneg_left hlhs (Nat.cast_nonneg (α := ℝ) (d + 1)),
        mul_lt_mul_of_pos_left (ih (Nat.le_of_lt hj)) hfac_pos]
  simpa using hstep d le_rfl

/-! ### 6. Minimum-Intercept Envelope Under a Reciprocal-Sum Constraint -/

/-- The sharp minimum-intercept product envelope `Φ_d(z)` for `∏ i : Fin d, (A i - 1)` subject to
`A i ≥ z > 1`, `A (Fin.last _) = z`, and `∑ i, (A i)⁻¹ ≤ 1`. -/
noncomputable def fixedMinEnvelope (d : ℕ) (z : ℝ) : ℝ :=
  if z ≤ (d : ℝ) then (1 + ((d : ℝ) - 2) * z) ^ (d - 1) / (z - 1) ^ (d - 2) else (z - 1) ^ d

theorem fixedMinEnvelope_def (d : ℕ) (z : ℝ) :
    fixedMinEnvelope d z = if z ≤ (d : ℝ) then
      (1 + ((d : ℝ) - 2) * z) ^ (d - 1) / (z - 1) ^ (d - 2) else (z - 1) ^ d := rfl

/-- Evaluation of `fixedMinEnvelope d z` in the low regime `z ≤ d`. -/
theorem fixedMinEnvelope_of_le {d : ℕ} {z : ℝ} (hz : z ≤ (d : ℝ)) :
    fixedMinEnvelope d z = (1 + ((d : ℝ) - 2) * z) ^ (d - 1) / (z - 1) ^ (d - 2) := by
  rw [fixedMinEnvelope_def, ite_eq_left_iff]; exact fun h ↦ absurd hz h

/-- Evaluation of `fixedMinEnvelope d z` in the high regime `d ≤ z` (`2 ≤ d`). -/
theorem fixedMinEnvelope_of_ge {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz : (d : ℝ) ≤ z) :
    fixedMinEnvelope d z = (z - 1) ^ d := by
  rw [fixedMinEnvelope_def]; split_ifs with hle
  · have hzd : z = (d : ℝ) := le_antisymm hle hz; subst hzd
    have hd1 : (d : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    rw [show 1 + ((d : ℝ) - 2) * (d : ℝ) = ((d : ℝ) - 1) ^ 2 by ring, ← pow_mul,
      div_eq_iff (pow_ne_zero _ hd1), ← pow_add]; congr 1; omega
  · rfl

private noncomputable def recipLog (y : ℝ) : ℝ := Real.log ((1 - y) / y)

private theorem hasDerivAt_recipLog {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasDerivAt recipLog (-(1 / (y * (1 - y)))) y := by
  unfold recipLog; have h1y : 0 < 1 - y := sub_pos.mpr hy1
  have hnum : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
  have hdiv : HasDerivAt (fun u : ℝ ↦ (1 - u) / u) (((-1) * y - (1 - y) * 1) / y ^ 2) y :=
    hnum.div (hasDerivAt_id y) hy0.ne'
  convert hdiv.log (div_pos h1y hy0).ne' using 1; field_simp [hy0.ne', h1y.ne']; ring

private theorem strictAntiOn_recipLog : StrictAntiOn recipLog (Set.Ioo (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun _ hy ↦ (hasDerivAt_recipLog hy.1 hy.2).continuousAt.continuousWithinAt) fun y hy ↦ ?_
  rw [interior_Ioo] at hy; rw [(hasDerivAt_recipLog hy.1 hy.2).deriv]
  linarith [div_pos one_pos (mul_pos hy.1 (sub_pos.mpr hy.2))]

private theorem strictConvexOn_recipLog : StrictConvexOn ℝ (Set.Ioc (0 : ℝ) (1 / 2)) recipLog := by
  have hmono : StrictMonoOn (deriv recipLog) (interior (Set.Ioc (0 : ℝ) (1 / 2))) := by
    rw [interior_Ioc]; intro a ha b hb hab
    have ha1 : a < 1 := ha.2.trans (by norm_num); have hb1 : b < 1 := hb.2.trans (by norm_num)
    rw [(hasDerivAt_recipLog ha.1 ha1).deriv, (hasDerivAt_recipLog hb.1 hb1).deriv]
    have hprod : a * (1 - a) < b * (1 - b) := by
      have : b * (1 - b) - a * (1 - a) = (b - a) * (1 - a - b) := by ring
      linarith [mul_pos (by linarith : 0 < b - a) (by linarith [ha.2, hb.2] : 0 < 1 - a - b)]
    linarith [one_div_lt_one_div_of_lt (mul_pos ha.1 (sub_pos.mpr ha1)) hprod]
  exact hmono.strictConvexOn_of_deriv (convex_Ioc 0 (1 / 2)) fun _ hy ↦
    (hasDerivAt_recipLog hy.1 (hy.2.trans_lt (by norm_num))).continuousAt.continuousWithinAt

private theorem strictConvexOn_recipLog_sum_eq_iff {m : ℕ} (hm : 1 ≤ m) {y : Fin m → ℝ}
    (hy : ∀ i, y i ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    let ybar : ℝ := (∑ i : Fin m, y i) / (m : ℝ)
    (m : ℝ) * recipLog ybar ≤ ∑ i : Fin m, recipLog (y i) ∧
      ((m : ℝ) * recipLog ybar = ∑ i : Fin m, recipLog (y i) ↔ ∀ i, y i = ybar) := by
  intro ybar
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hw1 : ∑ _i : Fin m, (m : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
  have hybar_eq : ∑ i : Fin m, (m : ℝ)⁻¹ • y i = ybar := by
    simp only [ybar, smul_eq_mul, ← mul_sum, div_eq_inv_mul]
  have hj := strictConvexOn_recipLog.convexOn.map_sum_le
    (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) hw1 (fun i _ ↦ hy i)
  rw [hybar_eq] at hj; simp only [smul_eq_mul, ← mul_sum] at hj
  have hle : (m : ℝ) * recipLog ybar ≤ ∑ i : Fin m, recipLog (y i) := by
    have := mul_le_mul_of_nonneg_left hj hm_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at this
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hall ↦ by
    simp [hall, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]⟩⟩
  by_contra hnot; push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
  have hpair : ∃ i ∈ (univ : Finset (Fin m)), ∃ j ∈ (univ : Finset (Fin m)), y i ≠ y j := by
    by_contra hall_eq; push Not at hall_eq
    have hc : ∀ j : Fin m, y j = y i₀ := fun j ↦ hall_eq j (mem_univ _) i₀ (mem_univ _)
    exact hi₀ (by
      simp only [ybar, hc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hm_pos.ne'] : ybar = y i₀).symm
  obtain ⟨i, hi, j, hj', hij⟩ := hpair
  have hst := strictConvexOn_recipLog.map_sum_lt
    (fun _ _ ↦ inv_pos.mpr hm_pos) hw1 (fun k _ ↦ hy k) ⟨i, hi, j, hj', hij⟩
  rw [hybar_eq] at hst; simp only [smul_eq_mul, ← mul_sum] at hst
  have := mul_lt_mul_of_pos_left hst hm_pos
  rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at this; exact this.ne heq

private theorem recip_sum_low_regime_aux {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : 1 < z)
    {A : Fin (m + 1) → ℝ} (hA_ge : ∀ i, z ≤ A i) (hlast : A (Fin.last m) = z)
    (hsum : ∑ i, (A i)⁻¹ ≤ 1) :
    (((1 + ((m : ℝ) - 1) * z) / (z - 1)) ^ m ≤ ∏ i : Fin m, (A i.castSucc - 1)) ∧
      (∏ i : Fin m, (A i.castSucc - 1) = ((1 + ((m : ℝ) - 1) * z) / (z - 1)) ^ m ↔
        ∀ i : Fin m, A i.castSucc = z * (m : ℝ) / (z - 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hz0 : 0 < z := by linarith
  have hz1 : 0 < z - 1 := by linarith
  let y : Fin m → ℝ := fun i ↦ (A i.castSucc)⁻¹
  have hy_pos : ∀ i, 0 < y i := fun i ↦ inv_pos.mpr (hz0.trans_le (hA_ge i.castSucc))
  have hsum_y : ∑ i : Fin m, y i ≤ 1 - z⁻¹ := by rw [Fin.sum_univ_castSucc, hlast] at hsum; linarith
  have hy_mem : ∀ i, y i ∈ Set.Ioc (0 : ℝ) (1 / 2) := fun i ↦ ⟨hy_pos i, by
    linarith [inv_anti₀ hz0 (hA_ge i.castSucc),
      (single_le_sum (fun j _ ↦ (hy_pos j).le) (mem_univ i)).trans hsum_y]⟩
  set ybar : ℝ := (∑ i : Fin m, y i) / (m : ℝ); set ystar : ℝ := (1 - z⁻¹) / (m : ℝ)
  have hybar_pos : 0 < ybar := div_pos (Finset.sum_pos (fun i _ ↦ hy_pos i)
    (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))) hm_pos
  have hybar_le : ybar ≤ ystar := div_le_div_of_nonneg_right hsum_y hm_pos.le
  have hystar_lt : ystar < 1 := by
    rw [div_lt_one hm_pos]; have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith [inv_pos.mpr hz0]
  have hratio : (1 - ystar) / ystar = (1 + ((m : ℝ) - 1) * z) / (z - 1) := by
    have : ystar = (z - 1) / ((m : ℝ) * z) := by
      simp only [ystar]; field_simp [hz0.ne', hm_pos.ne']
    rw [this]; field_simp [hz0.ne', hz1.ne', hm_pos.ne']; ring
  have hnum_pos : 0 < 1 + ((m : ℝ) - 1) * z := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hprod_pos : ∀ i : Fin m, 0 < A i.castSucc - 1 := fun i ↦ by linarith [hA_ge i.castSucc]
  have hlog_prod : Real.log (∏ i : Fin m, (A i.castSucc - 1)) = ∑ i : Fin m, recipLog (y i) := by
    rw [Real.log_prod fun i _ ↦ (hprod_pos i).ne']
    exact sum_congr rfl fun i _ ↦ by
      have hAi : 0 < A i.castSucc := hz0.trans_le (hA_ge i.castSucc)
      rw [recipLog, show A i.castSucc - 1 = (1 - y i) / y i by simp only [y]; field_simp [hAi.ne']]
  have hlog_lhs :
      Real.log (((1 + ((m : ℝ) - 1) * z) / (z - 1)) ^ m) = (m : ℝ) * recipLog ystar := by
    rw [Real.log_pow, recipLog, hratio]
  obtain ⟨hj_le, hj_eq⟩ := strictConvexOn_recipLog_sum_eq_iff hm hy_mem
  have hanti : recipLog ystar ≤ recipLog ybar :=
    strictAntiOn_recipLog.antitoneOn ⟨hybar_pos, hybar_le.trans_lt hystar_lt⟩
      ⟨hybar_pos.trans_le hybar_le, hystar_lt⟩ hybar_le
  have hlog_le := (mul_le_mul_of_nonneg_left hanti hm_pos.le).trans hj_le
  have hpow_le : ((1 + ((m : ℝ) - 1) * z) / (z - 1)) ^ m ≤ ∏ i : Fin m, (A i.castSucc - 1) := by
    rw [← Real.exp_le_exp, ← hlog_lhs, ← hlog_prod] at hlog_le
    rwa [Real.exp_log (pow_pos (div_pos hnum_pos hz1) m),
      Real.exp_log (prod_pos fun i _ ↦ hprod_pos i)] at hlog_le
  refine ⟨hpow_le, ⟨fun heq ↦ ?_, fun hall ↦ ?_⟩⟩
  · have hlog_eq : ∑ i : Fin m, recipLog (y i) = (m : ℝ) * recipLog ystar := by
      rw [← hlog_prod, heq, hlog_lhs]
    have hbar_eq : recipLog ybar = recipLog ystar :=
      mul_left_cancel₀ hm_pos.ne' (by linarith [mul_le_mul_of_nonneg_left hanti hm_pos.le])
    have hybar_eq : ybar = ystar := by
      by_contra hne; have hlt := lt_of_le_of_ne hybar_le hne
      exact (strictAntiOn_recipLog ⟨hybar_pos, hlt.trans hystar_lt⟩
        ⟨hybar_pos.trans hlt, hystar_lt⟩ hlt).ne' hbar_eq
    have hy_all := hj_eq.mp (by rw [hbar_eq, ← hlog_eq])
    intro i; have hyi : (A i.castSucc)⁻¹ = ystar := (hy_all i).trans hybar_eq
    rw [← inv_inv (A i.castSucc), hyi]; simp only [ystar]
    field_simp [hz0.ne', hz1.ne', hm_pos.ne']
  · simp_rw [show ∀ i : Fin m, A i.castSucc - 1 = (1 + ((m : ℝ) - 1) * z) / (z - 1) from
      fun i ↦ by rw [hall i]; field_simp [hz1.ne']; ring]
    rw [prod_const, card_univ, Fintype.card_fin]

/-- Minimum-intercept product envelope: for `2 ≤ d`, `1 < z`, and `A : Fin d → ℝ` satisfying
`A i ≥ z` for all `i`, `A ⟨d - 1, _⟩ = z`, and `∑ i, (A i)⁻¹ ≤ 1`, one has
`fixedMinEnvelope d z ≤ ∏ i, (A i - 1)`. -/
theorem fixedMinEnvelope_le_prod_sub_one {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz : 1 < z)
    {A : Fin d → ℝ} (hA_ge : ∀ i, z ≤ A i)
    (hA_last : A ⟨d - 1, by omega⟩ = z) (hsum : ∑ i, (A i)⁻¹ ≤ 1) :
    fixedMinEnvelope d z ≤ ∏ i : Fin d, (A i - 1) := by
  by_cases hzd : (d : ℝ) ≤ z
  · rw [fixedMinEnvelope_of_ge hd hzd,
      show (z - 1) ^ d = ∏ _i : Fin d, (z - 1) by rw [prod_const, card_univ, Fintype.card_fin]]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) (fun i _ ↦ by linarith [hA_ge i])
  · push Not at hzd; rw [fixedMinEnvelope_of_le hzd.le]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hm : 1 ≤ m := by omega
    have hz1 : 0 < z - 1 := by linarith
    rw [Fin.prod_univ_castSucc, show A (Fin.last m) = z from hA_last]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (recip_sum_low_regime_aux hm hz hA_ge hA_last hsum).1 hz1.le)
    rw [div_pow, show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega,
      show ((m + 1 : ℕ) : ℝ) - 2 = (m : ℝ) - 1 by push_cast; ring,
      show (z - 1) ^ m = (z - 1) ^ (m - 1) * (z - 1) by rw [← pow_succ, Nat.sub_add_cancel hm]]
    exact le_of_eq (by field_simp [hz1.ne'])

/-- Exact equality characterization in `fixedMinEnvelope_le_prod_sub_one` for `1 < z ≤ d`. -/
theorem prod_sub_one_eq_fixedMinEnvelope_iff_of_le {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz : 1 < z)
    (hzd : z ≤ (d : ℝ)) {A : Fin d → ℝ} (hA_ge : ∀ i, z ≤ A i)
    (hA_last : A ⟨d - 1, by omega⟩ = z) (hsum : ∑ i, (A i)⁻¹ ≤ 1) :
    ∏ i : Fin d, (A i - 1) = fixedMinEnvelope d z ↔
      ∀ i : Fin d, i.1 < d - 1 → A i = z * ((d : ℝ) - 1) / (z - 1) := by
  rw [fixedMinEnvelope_of_le hzd]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hm : 1 ≤ m := by omega
  have hz1 : 0 < z - 1 := by linarith
  rw [Fin.prod_univ_castSucc, show A (Fin.last m) = z from hA_last,
    show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega,
    show ((m + 1 : ℕ) : ℝ) - 2 = (m : ℝ) - 1 by push_cast; ring,
    show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring]
  have hprod_iff : (∏ i : Fin m, (A i.castSucc - 1)) * (z - 1) =
        (1 + ((m : ℝ) - 1) * z) ^ m / (z - 1) ^ (m - 1) ↔
      ∏ i : Fin m, (A i.castSucc - 1) = ((1 + ((m : ℝ) - 1) * z) / (z - 1)) ^ m := by
    rw [div_pow, show (z - 1) ^ m = (z - 1) ^ (m - 1) * (z - 1) by
      rw [← pow_succ, Nat.sub_add_cancel hm]]
    exact ⟨fun h ↦ mul_right_cancel₀ hz1.ne' (by rw [h]; field_simp [hz1.ne']),
      fun h ↦ by rw [h]; field_simp [hz1.ne']⟩
  rw [hprod_iff, (recip_sum_low_regime_aux hm hz hA_ge hA_last hsum).2]
  exact ⟨fun hall i hi ↦ hall ⟨i.1, by omega⟩, fun hall i ↦ hall i.castSucc (by simp)⟩

/-- Exact equality characterization in `fixedMinEnvelope_le_prod_sub_one` for `d ≤ z`. -/
theorem prod_sub_one_eq_fixedMinEnvelope_iff_of_ge {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz : 1 < z)
    (hzd : (d : ℝ) ≤ z) {A : Fin d → ℝ} (hA_ge : ∀ i, z ≤ A i) :
    ∏ i : Fin d, (A i - 1) = fixedMinEnvelope d z ↔ ∀ i : Fin d, A i = z := by
  rw [fixedMinEnvelope_of_ge hd hzd]
  have hz1 : 0 < z - 1 := by linarith
  refine ⟨fun heq i ↦ ?_, fun hall ↦ by simp [hall, prod_const, card_univ, Fintype.card_fin]⟩
  by_contra hne
  have hprod_lt : ∏ _j : Fin d, (z - 1) < ∏ j : Fin d, (A j - 1) :=
    Finset.prod_lt_prod₀ (fun _ _ ↦ hz1) (fun j _ ↦ by linarith [hA_ge j])
      ⟨i, mem_univ i, sub_lt_sub_right (lt_of_le_of_ne (hA_ge i) (Ne.symm hne)) 1⟩
  rw [prod_const, card_univ, Fintype.card_fin] at hprod_lt; exact hprod_lt.ne' heq

/-! ### 7. Non-Vacuity Witnesses -/

/-- Positive and negative witnesses for `posRightSimplexCount`: `(3, 3, 3)` has count `1` whereas
`(2, 2, 2)` has count `0`. -/
theorem posRightSimplexCount_three_witnesses :
    posRightSimplexCount 3 (fun _ : Fin 3 ↦ (3 : ℝ)) = 1 ∧
      posRightSimplexCount 3 (fun _ : Fin 3 ↦ (2 : ℝ)) = 0 := by
  rw [posRightSimplexCount_const 3 (by norm_num), posRightSimplexCount_const 3 (by norm_num)]
  norm_num

/-- Sharpness witnesses for `fixedMinEnvelope`: equality at `(3, 3, 3)` (`Φ_3(3) = 8`) and strict
inequality at `(6, 6, 2)` (`Φ_3(2) = 9 < 25`). -/
theorem fixedMinEnvelope_three_witnesses :
    (fixedMinEnvelope 3 (3 : ℝ) = 8 ∧
        ∏ _i : Fin 3, ((3 : ℝ) - 1) = fixedMinEnvelope 3 (3 : ℝ)) ∧
      fixedMinEnvelope 3 (2 : ℝ) < ∏ i : Fin 3, ((![(6 : ℝ), 6, 2] i) - 1) := by
  rw [fixedMinEnvelope_of_ge (by decide) (by norm_num), fixedMinEnvelope_of_le (by norm_num)]
  simp [Fin.prod_univ_three]; norm_num

end MeasureTheory
