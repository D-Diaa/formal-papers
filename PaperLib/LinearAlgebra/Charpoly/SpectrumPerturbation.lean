module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.LocalField.NormedField

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-!
# Simple-Spectrum Matrix Perturbations and Nonreal Spectral Maxima

This module develops quantitative nonarchimedean simple-spectrum matrix diagonalization,
Archimedean openness of simple-spectrum and separated block-diagonal conjugations over `ℂ`,
and persistence of nonreal maximum-modulus roots for real polynomials together with
transcendental phase rotations:

1. **Polynomial coefficient sup norm and ultrametric characteristic-polynomial perturbation**:
   over any seminormed ring `R`, `Polynomial.coeffSupNorm f` is `max_{0 ≤ i ≤ deg f} ‖f.coeff i‖`.
   Over an ultrametric normed commutative ring with `‖1‖ = 1`, `coeffSupNorm` is submultiplicative
   and ultrametric, yielding `Matrix.coeffSupNorm_charpoly_sub_le_of_one_le_norm` and
   `Matrix.one_le_norm_of_det_eq_one_ultrametric`.
2. **Quantitative nonarchimedean simple-spectrum diagonalization**:
   for an injective tuple `a : ι → K` (`2 ≤ Fintype.card ι`, `1 ≤ ‖Matrix.diagonal a‖`) over a
   complete ultrametric nontrivially normed field `K` (and any nonarchimedean local field via
   `TauCeti.normalizedNormedField K`), every matrix `C'` within
   `Matrix.diagPerturbRadius ε (Matrix.diagonal a)` of `Matrix.diagonal a` is conjugate over `K`
   to `Matrix.diagonal a'` with `‖w - 1‖ < ε`, `‖w⁻¹ - 1‖ < ε`, and `‖a' j - a j‖ < ε`
   (`Matrix.exists_conj_diagonal_of_norm_sub_lt_ultrametric`,
   `Matrix.exists_conj_diagonal_of_norm_sub_lt_nonarchimedean`).
3. **Archimedean simple-spectrum and block-diagonal conjugation openness (`ℂ`)**:
   via the inverse function theorem on exponential conjugation, every simple-spectrum diagonal
   matrix over `ℂ` has a neighborhood of nearby conjugates
   (`Matrix.isOpen_simpleSpectrum_conj_nhds`),
   and every separated block-diagonal matrix `fromBlocks (of fun _ _ ↦ μ₀) 0 0 Θ` with
   `IsUnit (Θ - μ₀ • 1)` has a `δ`-ball of nearby block-diagonal conjugates
   (`Matrix.exists_conj_fromBlocks_of_norm_sub_lt`).
4. **Nonreal maximum-modulus roots and transcendental rotations**:
   if every maximum-modulus complex root of a monic real polynomial `P` of degree `d ≥ 2` is
   nonreal, then the same holds on an open `coeffSupNorm`-ball of monic degree-`d` real
   polynomials (`Polynomial.exists_ball_forall_maxModulus_root_not_real`), yielding at least two
   distinct maximum-modulus complex roots
   (`Polynomial.exists_two_maxModulus_roots_of_forall_im_ne_zero`). Moreover, there exists `ξ > 0`
   avoiding integer multiples of `π` on nonzero integer polynomials without constant term
   (`Real.exists_pos_transcendental_over_rat_pi`), forcing nonreal unit exponentials for
   odd-weight phases (`Complex.exp_I_sum_im_ne_zero_of_transcendental`).

## Main declarations

- `Polynomial.coeffSupNorm`, `Polynomial.coeffSupNorm_def`, `Polynomial.coeffSupNorm_nonneg`,
  `Polynomial.norm_coeff_le_coeffSupNorm`, `Polynomial.coeffSupNorm_le_iff`,
  `Polynomial.coeffSupNorm_zero`, `Polynomial.coeffSupNorm_C`, `Polynomial.coeffSupNorm_neg`,
  `Polynomial.coeffSupNorm_add_le_max`, `Polynomial.coeffSupNorm_sub_le_max`,
  `Polynomial.coeffSupNorm_mul_le`, `Polynomial.norm_eval_le_coeffSupNorm_mul_pow`
- `Matrix.minOffDiagSep`, `Matrix.minOffDiagSep_def`, `Matrix.minOffDiagSep_nonneg`,
  `Matrix.minOffDiagSep_of_subsingleton`, `Matrix.minOffDiagSep_le`,
  `Matrix.le_minOffDiagSep_iff`, `Matrix.minOffDiagSep_pos_iff`
- `Matrix.diagPerturbRadius`, `Matrix.diagPerturbRadius_def`, `Matrix.diagPerturbRadius_pos`
- `Matrix.coeffSupNorm_charpoly_sub_le_of_one_le_norm`,
  `Matrix.one_le_norm_of_det_eq_one_ultrametric`
- `Matrix.exists_conj_diagonal_of_norm_sub_lt_ultrametric`,
  `Matrix.exists_conj_diagonal_of_norm_sub_lt_nonarchimedean`
- `Matrix.isOpen_simpleSpectrum_conj_nhds`, `Matrix.exists_conj_fromBlocks_of_norm_sub_lt`
- `Polynomial.exists_ball_forall_maxModulus_root_not_real`,
  `Polynomial.exists_two_maxModulus_roots_of_forall_im_ne_zero`
- `Real.exists_pos_transcendental_over_rat_pi`, `Complex.exp_I_sum_im_ne_zero_of_transcendental`
-/

public section

open Polynomial

/-! ### 1. Polynomial Coefficient Sup Norm and Ultrametric Estimates -/

namespace Polynomial

section Seminormed

variable {R : Type*} [SeminormedRing R]

/-- The coefficient supremum norm `max_{0 ≤ i ≤ deg f} ‖f.coeff i‖` of a polynomial over a
seminormed ring. -/
@[expose]
noncomputable def coeffSupNorm (f : R[X]) : ℝ :=
  (Finset.range (f.natDegree + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ ‖f.coeff i‖)

/-- Defining formula for `Polynomial.coeffSupNorm`. -/
theorem coeffSupNorm_def (f : R[X]) :
    f.coeffSupNorm =
      (Finset.range (f.natDegree + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ ‖f.coeff i‖) :=
  rfl

/-- `Polynomial.coeffSupNorm` is nonnegative. -/
theorem coeffSupNorm_nonneg (f : R[X]) : 0 ≤ f.coeffSupNorm :=
  (norm_nonneg (f.coeff 0)).trans
    (Finset.le_sup' (fun i ↦ ‖f.coeff i‖) (Finset.mem_range.mpr (Nat.zero_lt_succ _)))

/-- Every coefficient norm of `f` is bounded by `f.coeffSupNorm`. -/
theorem norm_coeff_le_coeffSupNorm (f : R[X]) (i : ℕ) : ‖f.coeff i‖ ≤ f.coeffSupNorm := by
  by_cases hi : i < f.natDegree + 1
  · exact Finset.le_sup' (fun k ↦ ‖f.coeff k‖) (Finset.mem_range.mpr hi)
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (Nat.le_of_not_lt hi)), norm_zero]
    exact coeffSupNorm_nonneg f

/-- `f.coeffSupNorm ≤ r` holds iff every coefficient of `f` has norm at most `r`. -/
theorem coeffSupNorm_le_iff {f : R[X]} {r : ℝ} :
    f.coeffSupNorm ≤ r ↔ ∀ i, ‖f.coeff i‖ ≤ r :=
  ⟨fun h i ↦ (norm_coeff_le_coeffSupNorm f i).trans h,
    fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩

@[simp, grind =]
theorem coeffSupNorm_zero : (0 : R[X]).coeffSupNorm = 0 := by simp [coeffSupNorm_def]

@[simp, grind =]
theorem coeffSupNorm_C (a : R) : (C a).coeffSupNorm = ‖a‖ := by simp [coeffSupNorm_def]

@[simp, grind =]
theorem coeffSupNorm_neg (f : R[X]) : (-f).coeffSupNorm = f.coeffSupNorm := by
  refine le_antisymm (coeffSupNorm_le_iff.mpr fun i ↦ ?_) (coeffSupNorm_le_iff.mpr fun i ↦ ?_)
  · simpa [coeff_neg, norm_neg] using norm_coeff_le_coeffSupNorm f i
  · simpa [coeff_neg, norm_neg] using norm_coeff_le_coeffSupNorm (-f) i

end Seminormed

section Ultrametric

variable {R : Type*} [SeminormedRing R] [IsUltrametricDist R]

/-- Ultrametric triangle inequality for `Polynomial.coeffSupNorm` under addition. -/
theorem coeffSupNorm_add_le_max (f g : R[X]) :
    (f + g).coeffSupNorm ≤ max f.coeffSupNorm g.coeffSupNorm := by
  rw [coeffSupNorm_le_iff]
  intro i
  rw [coeff_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (norm_coeff_le_coeffSupNorm f i) (norm_coeff_le_coeffSupNorm g i))

/-- Ultrametric triangle inequality for `Polynomial.coeffSupNorm` under subtraction. -/
theorem coeffSupNorm_sub_le_max (f g : R[X]) :
    (f - g).coeffSupNorm ≤ max f.coeffSupNorm g.coeffSupNorm := by
  simpa [sub_eq_add_neg, coeffSupNorm_neg] using coeffSupNorm_add_le_max f (-g)

private theorem coeffSupNorm_sum_le_of_forall_le {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ s, (f i).coeffSupNorm ≤ M) :
    (∑ i ∈ s, f i).coeffSupNorm ≤ M := by
  rw [coeffSupNorm_le_iff]
  intro k
  rw [show (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k from map_sum (lcoeff R k) f s]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM fun i hi ↦
    (norm_coeff_le_coeffSupNorm (f i) k).trans (hf i hi)

/-- Over an ultrametric seminormed ring, `Polynomial.coeffSupNorm` is submultiplicative. -/
theorem coeffSupNorm_mul_le (f g : R[X]) :
    (f * g).coeffSupNorm ≤ f.coeffSupNorm * g.coeffSupNorm := by
  have h0 : 0 ≤ f.coeffSupNorm * g.coeffSupNorm :=
    mul_nonneg (coeffSupNorm_nonneg f) (coeffSupNorm_nonneg g)
  rw [coeffSupNorm_le_iff]
  intro k
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun p _ ↦
    (norm_mul_le _ _).trans (mul_le_mul (norm_coeff_le_coeffSupNorm f p.1)
      (norm_coeff_le_coeffSupNorm g p.2) (norm_nonneg _) (coeffSupNorm_nonneg f))

/-- Over an ultrametric seminormed ring, evaluating `f` of degree `≤ d` at `x` with `‖x‖ ≤ M`
(`1 ≤ M`) satisfies `‖f.eval x‖ ≤ f.coeffSupNorm * M ^ d`. -/
theorem norm_eval_le_coeffSupNorm_mul_pow {f : R[X]} {x : R} {M : ℝ} {d : ℕ}
    (hM : 1 ≤ M) (hx : ‖x‖ ≤ M) (hd : f.natDegree ≤ d) :
    ‖f.eval x‖ ≤ f.coeffSupNorm * M ^ d := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hmul_pow : ∀ (c : R) (k : ℕ), ‖c * x ^ k‖ ≤ ‖c‖ * ‖x‖ ^ k := fun c k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      calc ‖c * x ^ (m + 1)‖
          = ‖c * x ^ m * x‖ := by rw [pow_succ, mul_assoc]
        _ ≤ ‖c * x ^ m‖ * ‖x‖ := norm_mul_le _ _
        _ ≤ (‖c‖ * ‖x‖ ^ m) * ‖x‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg x)
        _ = ‖c‖ * ‖x‖ ^ (m + 1) := by rw [pow_succ, mul_assoc]
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (coeffSupNorm_nonneg f) (pow_nonneg hM0 d)) fun k hk ↦ ?_
  have hkd : k ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hd
  calc ‖f.coeff k * x ^ k‖
      ≤ ‖f.coeff k‖ * ‖x‖ ^ k := hmul_pow (f.coeff k) k
    _ ≤ f.coeffSupNorm * M ^ k :=
        mul_le_mul (norm_coeff_le_coeffSupNorm f k) (pow_le_pow_left₀ (norm_nonneg x) hx k)
          (pow_nonneg (norm_nonneg x) k) (coeffSupNorm_nonneg f)
    _ ≤ f.coeffSupNorm * M ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM hkd) (coeffSupNorm_nonneg f)

end Ultrametric

end Polynomial

/-! ### 2. Off-Diagonal Separation and Ultrametric Characteristic-Polynomial Perturbation -/

namespace Matrix

section OffDiagSep

variable {ι K : Type*} [Fintype ι] [SeminormedAddCommGroup K]

/-- Minimum pairwise distance `min_{i ≠ j} ‖a i - a j‖` between distinct entries of `a : ι → K`,
set to `0` when `ι` is subsingleton. -/
@[expose]
noncomputable def minOffDiagSep (a : ι → K) : ℝ :=
  let _ := Classical.decEq ι
  if h : (Finset.univ.offDiag : Finset (ι × ι)).Nonempty then
    Finset.univ.offDiag.inf' h (fun p ↦ ‖a p.1 - a p.2‖)
  else 0

/-- Defining formula for `Matrix.minOffDiagSep`. -/
theorem minOffDiagSep_def (a : ι → K) :
    minOffDiagSep a =
      let _ := Classical.decEq ι
      if h : (Finset.univ.offDiag : Finset (ι × ι)).Nonempty then
        Finset.univ.offDiag.inf' h (fun p ↦ ‖a p.1 - a p.2‖)
      else 0 := rfl

/-- `Matrix.minOffDiagSep` is always nonnegative. -/
theorem minOffDiagSep_nonneg (a : ι → K) : 0 ≤ minOffDiagSep a := by
  classical
  rw [minOffDiagSep_def]
  split_ifs with h
  · exact Finset.le_inf' _ _ fun _ _ ↦ norm_nonneg _
  · exact le_rfl

/-- On a subsingleton index type, `Matrix.minOffDiagSep` vanishes. -/
@[simp, grind =]
theorem minOffDiagSep_of_subsingleton [Subsingleton ι] (a : ι → K) : minOffDiagSep a = 0 := by
  classical
  rw [minOffDiagSep_def]
  split_ifs with h
  · obtain ⟨⟨i, j⟩, hij⟩ := h
    exact ((Finset.mem_offDiag.mp hij).2.2 (Subsingleton.elim i j)).elim
  · rfl

/-- For any distinct indices `i ≠ j`, `minOffDiagSep a ≤ ‖a i - a j‖`. -/
theorem minOffDiagSep_le (a : ι → K) {i j : ι} (hij : i ≠ j) :
    minOffDiagSep a ≤ ‖a i - a j‖ := by
  classical
  have hmem : (i, j) ∈ (Finset.univ.offDiag : Finset (ι × ι)) :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
  rw [minOffDiagSep_def]
  split_ifs with h
  · exact Finset.inf'_le (fun p : ι × ι ↦ ‖a p.1 - a p.2‖) hmem
  · exact (h ⟨(i, j), hmem⟩).elim

/-- On a nontrivial index type, `r ≤ minOffDiagSep a` holds iff `r ≤ ‖a i - a j‖` for `i ≠ j`. -/
theorem le_minOffDiagSep_iff [Nontrivial ι] (a : ι → K) {r : ℝ} :
    r ≤ minOffDiagSep a ↔ ∀ i j, i ≠ j → r ≤ ‖a i - a j‖ := by
  classical
  obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne ι
  have hne : (Finset.univ.offDiag : Finset (ι × ι)).Nonempty :=
    ⟨(i₀, j₀), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij₀⟩⟩
  rw [minOffDiagSep_def, dite_eq_left hne, Finset.le_inf'_iff]
  exact ⟨fun h' i j hij ↦
    h' (i, j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩),
    fun h' ⟨i, j⟩ hp ↦ h' i j (Finset.mem_offDiag.mp hp).2.2⟩

open scoped Matrix.Norms.Elementwise in
/-- Quantitative perturbation radius around `C` at tolerance `ε > 0`, defined under the elementwise
supremum norm as `min ((1 / 100) * minOffDiagSep C.diag) (ε ^ n * ‖C‖ ^ (1 - 2 n^2 - n))`. -/
@[expose]
noncomputable def diagPerturbRadius (ε : ℝ) (C : Matrix ι ι K) : ℝ :=
  min ((1 / 100 : ℝ) * minOffDiagSep C.diag)
    (ε ^ Fintype.card ι * ‖C‖ ^ (1 - 2 * (Fintype.card ι : ℤ) ^ 2 - (Fintype.card ι : ℤ)))

open scoped Matrix.Norms.Elementwise in
/-- Defining formula for `Matrix.diagPerturbRadius`. -/
theorem diagPerturbRadius_def (ε : ℝ) (C : Matrix ι ι K) :
    diagPerturbRadius ε C =
      min ((1 / 100 : ℝ) * minOffDiagSep C.diag)
        (ε ^ Fintype.card ι * ‖C‖ ^ (1 - 2 * (Fintype.card ι : ℤ) ^ 2 - (Fintype.card ι : ℤ))) :=
  rfl

end OffDiagSep

section OffDiagSepNormed

variable {ι K : Type*} [Fintype ι] [NormedAddCommGroup K]

/-- Over a normed additive group and nontrivial index type, `0 < minOffDiagSep a` iff `a` is
injective. -/
theorem minOffDiagSep_pos_iff [Nontrivial ι] (a : ι → K) :
    0 < minOffDiagSep a ↔ Function.Injective a := by
  classical
  obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne ι
  have hne : (Finset.univ.offDiag : Finset (ι × ι)).Nonempty :=
    ⟨(i₀, j₀), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij₀⟩⟩
  rw [minOffDiagSep_def, dite_eq_left hne, Finset.lt_inf'_iff]
  refine ⟨fun h' i j hij ↦ ?_, fun hinj ⟨i, j⟩ hp ↦
    norm_sub_pos_iff.mpr fun heq ↦ (Finset.mem_offDiag.mp hp).2.2 (hinj heq)⟩
  by_contra hne'
  have hpos := h' (i, j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne'⟩)
  simp [hij] at hpos

open scoped Matrix.Norms.Elementwise in
/-- Positivity of `Matrix.diagPerturbRadius` when `C` has injective diagonal, positive norm, and
`ε > 0` on a nontrivial index type. -/
theorem diagPerturbRadius_pos [Nontrivial ι]
    {ε : ℝ} {C : Matrix ι ι K} (hε : 0 < ε) (hC : 0 < ‖C‖) (hinj : Function.Injective C.diag) :
    0 < diagPerturbRadius ε C :=
  lt_min (mul_pos (by norm_num) ((minOffDiagSep_pos_iff C.diag).mpr hinj))
    (mul_pos (pow_pos hε _) (zpow_pos hC _))

end OffDiagSepNormed

section UltrametricCharpoly

open scoped Matrix.Norms.Elementwise

private theorem coeffSupNorm_finset_prod_le {ι R : Type*} [NormedCommRing R] [NormOneClass R]
    [IsUltrametricDist R] {s : Finset ι} {f : ι → R[X]} {M : ℝ}
    (hM : 1 ≤ M) (hf : ∀ i ∈ s, (f i).coeffSupNorm ≤ M) :
    (∏ i ∈ s, f i).coeffSupNorm ≤ M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, ← Polynomial.C_1,
      Polynomial.coeffSupNorm_C, norm_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact (Polynomial.coeffSupNorm_mul_le _ _).trans <|
      mul_le_mul (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (Polynomial.coeffSupNorm_nonneg _) (zero_le_one.trans hM)

private theorem coeffSupNorm_finset_prod_sub_le {ι R : Type*} [NormedCommRing R] [NormOneClass R]
    [IsUltrametricDist R] {s : Finset ι} {f g : ι → R[X]} {M D : ℝ}
    (hM : 1 ≤ M) (hD : 0 ≤ D)
    (hf : ∀ i ∈ s, (f i).coeffSupNorm ≤ M) (hg : ∀ i ∈ s, (g i).coeffSupNorm ≤ M)
    (hfg : ∀ i ∈ s, (f i - g i).coeffSupNorm ≤ D) :
    ((∏ i ∈ s, f i) - (∏ i ∈ s, g i)).coeffSupNorm ≤ D * M ^ (s.card - 1) := by
  classical
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  induction s using Finset.induction_on with
  | empty => simpa using hD
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Nat.add_sub_cancel]
    have hsplit : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by ring
    rw [hsplit]
    refine (Polynomial.coeffSupNorm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.coeffSupNorm_mul_le _ _).trans <|
        mul_le_mul (hfg a (Finset.mem_insert_self a s))
          (coeffSupNorm_finset_prod_le hM fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (Polynomial.coeffSupNorm_nonneg _) hD
    · by_cases hs : s = ∅
      · subst hs; simpa using hD
      · have hpos : 1 ≤ s.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
        have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
        calc (g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)).coeffSupNorm
            ≤ (g a).coeffSupNorm * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i).coeffSupNorm :=
              Polynomial.coeffSupNorm_mul_le _ _
          _ ≤ M * (D * M ^ (s.card - 1)) :=
              mul_le_mul (hg a (Finset.mem_insert_self a s)) hih
                (Polynomial.coeffSupNorm_nonneg _) hM0
          _ = D * (M * M ^ (s.card - 1)) := by ring
          _ = D * M ^ s.card := by rw [← pow_succ', Nat.sub_add_cancel hpos]

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [NormedCommRing R] [NormOneClass R]
  [IsUltrametricDist R]

omit [IsUltrametricDist R] in
private theorem coeffSupNorm_charmatrix_le {C : Matrix ι ι R} {M : ℝ}
    (h1 : 1 ≤ M) (hC : ‖C‖ ≤ M) (i j : ι) :
    (charmatrix C i j).coeffSupNorm ≤ M := by
  have hM0 : 0 ≤ M := zero_le_one.trans h1
  by_cases hij : i = j
  · subst hij
    rw [charmatrix_apply_eq, Polynomial.coeffSupNorm_le_iff]
    intro k
    rcases k with _ | _ | k
    · simpa using (Matrix.norm_apply_le_norm C (i := i) (j := i)).trans hC
    · simpa using h1
    · simp [Polynomial.coeff_X, hM0]
  · rw [charmatrix_apply_ne _ _ _ hij, Polynomial.coeffSupNorm_neg, Polynomial.coeffSupNorm_C]
    exact (Matrix.norm_apply_le_norm C).trans hC

/-- **Ultrametric characteristic-polynomial perturbation bound.** Over an ultrametric normed
commutative ring with `‖1‖ = 1`, if `1 ≤ ‖C‖` and `‖C - C'‖ ≤ ‖C‖` (under the elementwise sup
norm), then `(C.charpoly - C'.charpoly).coeffSupNorm ≤ ‖C - C'‖ * ‖C‖ ^ (Fintype.card ι - 1)`. -/
theorem coeffSupNorm_charpoly_sub_le_of_one_le_norm {C C' : Matrix ι ι R}
    (hC : 1 ≤ ‖C‖) (hdiff : ‖C - C'‖ ≤ ‖C‖) :
    (C.charpoly - C'.charpoly).coeffSupNorm ≤ ‖C - C'‖ * ‖C‖ ^ (Fintype.card ι - 1) := by
  have hC0 : 0 ≤ ‖C‖ := zero_le_one.trans hC
  have hC'_le : ‖C'‖ ≤ ‖C‖ := (Matrix.norm_le_iff hC0).mpr fun i j ↦ by
    have heq : C' i j = C i j + -((C - C') i j) := by simp
    rw [heq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans <|
      max_le (Matrix.norm_apply_le_norm C)
        ((norm_neg _).le.trans ((Matrix.norm_apply_le_norm (C - C')).trans hdiff))
  have hchar_sub : ∀ i j, (charmatrix C i j - charmatrix C' i j).coeffSupNorm ≤ ‖C - C'‖ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hsub : charmatrix C i i - charmatrix C' i i = -Polynomial.C ((C - C') i i) := by
        simp [charmatrix_apply_eq]
      rw [hsub, Polynomial.coeffSupNorm_neg, Polynomial.coeffSupNorm_C]
      exact Matrix.norm_apply_le_norm (C - C')
    · have hsub : charmatrix C i j - charmatrix C' i j = -Polynomial.C ((C - C') i j) := by
        simp [charmatrix_apply_ne _ _ _ hij]; ring
      rw [hsub, Polynomial.coeffSupNorm_neg, Polynomial.coeffSupNorm_C]
      exact Matrix.norm_apply_le_norm (C - C')
  rw [Matrix.charpoly, Matrix.charpoly, Matrix.det_apply, Matrix.det_apply,
    ← Finset.sum_sub_distrib]
  refine Polynomial.coeffSupNorm_sum_le_of_forall_le
    (mul_nonneg (norm_nonneg _) (pow_nonneg hC0 _)) fun σ _ ↦ ?_
  rw [← smul_sub]
  have hsign : (Equiv.Perm.sign σ • ((∏ i, charmatrix C (σ i) i) -
      ∏ i, charmatrix C' (σ i) i)).coeffSupNorm =
      ((∏ i, charmatrix C (σ i) i) - ∏ i, charmatrix C' (σ i) i).coeffSupNorm := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul]
    · rw [h, Units.neg_smul, one_smul, Polynomial.coeffSupNorm_neg]
  rw [hsign]
  simpa [Finset.card_univ] using coeffSupNorm_finset_prod_sub_le (s := Finset.univ)
    (f := fun i ↦ charmatrix C (σ i) i) (g := fun i ↦ charmatrix C' (σ i) i)
    hC (norm_nonneg _) (fun i _ ↦ coeffSupNorm_charmatrix_le hC le_rfl _ _)
    (fun i _ ↦ coeffSupNorm_charmatrix_le hC hC'_le _ _) (fun i _ ↦ hchar_sub _ _)

/-- Over an ultrametric normed commutative ring with `‖1‖ = 1`, every unimodular matrix on a
nonempty finite index set has elementwise norm at least `1`. -/
theorem one_le_norm_of_det_eq_one_ultrametric [Nonempty ι] {C : Matrix ι ι R} (hdet : C.det = 1) :
    1 ≤ ‖C‖ := by
  have hprod_le : ∀ (s : Finset ι) (f : ι → R), (∀ i ∈ s, ‖f i‖ ≤ ‖C‖) →
      ‖∏ i ∈ s, f i‖ ≤ ‖C‖ ^ s.card := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact (norm_mul_le _ _).trans <|
        mul_le_mul (hf a (Finset.mem_insert_self a s))
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (norm_nonneg _) (norm_nonneg C)
  have h1 : (1 : ℝ) ≤ ‖C‖ ^ Fintype.card ι := by
    calc (1 : ℝ) = ‖(1 : R)‖ := norm_one.symm
      _ = ‖C.det‖ := by rw [hdet]
      _ = ‖∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i : ι, C (σ i) i‖ := by rw [Matrix.det_apply]
      _ ≤ ‖C‖ ^ Fintype.card ι := by
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (norm_nonneg C) _)
            fun σ _ ↦ ?_
          have hs : ‖Equiv.Perm.sign σ • ∏ i : ι, C (σ i) i‖ = ‖∏ i : ι, C (σ i) i‖ := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hs]
          simpa [Finset.card_univ] using hprod_le Finset.univ (fun i ↦ C (σ i) i)
            fun i _ ↦ Matrix.norm_apply_le_norm C
  by_contra hlt
  push Not at hlt
  exact (pow_lt_one₀ (norm_nonneg C) hlt Fintype.card_ne_zero).not_ge h1

end UltrametricCharpoly

/-! ### 3. Quantitative Nonarchimedean Simple-Spectrum Diagonalization -/

section NonarchimedeanPerturb

open scoped Matrix.Norms.Elementwise

private lemma norm_mulVec_le_ultrametric {ι K : Type*} [Fintype ι]
    [NormedCommRing K] [IsUltrametricDist K] (A : Matrix ι ι K) (v : ι → K) :
    ‖A *ᵥ v‖ ≤ ‖A‖ * ‖v‖ := by
  have h0 : 0 ≤ ‖A‖ * ‖v‖ := mul_nonneg (norm_nonneg A) (norm_nonneg v)
  refine (pi_norm_le_iff_of_nonneg h0).mpr fun i ↦
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun j _ ↦
      (norm_mul_le _ _).trans (mul_le_mul (Matrix.norm_apply_le_norm A) (norm_le_pi_norm v j)
        (norm_nonneg _) (norm_nonneg _))

private lemma norm_mul_le_ultrametric {ι K : Type*} [Fintype ι]
    [NormedCommRing K] [IsUltrametricDist K] (A B : Matrix ι ι K) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have h0 : 0 ≤ ‖A‖ * ‖B‖ := mul_nonneg (norm_nonneg A) (norm_nonneg B)
  refine (Matrix.norm_le_iff h0).mpr fun i j ↦
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun k _ ↦
      (norm_mul_le _ _).trans (mul_le_mul (Matrix.norm_apply_le_norm A)
        (Matrix.norm_apply_le_norm B) (norm_nonneg _) (norm_nonneg _))

private lemma exists_unit_norm_eigenvector {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [NormedField K] {M : Matrix ι ι K} {μ : K} (hroot : M.charpoly.IsRoot μ) :
    ∃ v : ι → K, ‖v‖ = 1 ∧ M *ᵥ v = μ • v := by
  have hdet0 : (μ • (1 : Matrix ι ι K) - M).det = 0 := by
    have hsc : Matrix.scalar ι μ = μ • (1 : Matrix ι ι K) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, hsc] at hroot
    exact hroot
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hne : Nonempty ι := let ⟨i, _⟩ := Function.ne_iff.mp hu0; ⟨i⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : ι ↦ ‖u i‖₊)
  have hu_norm : ‖u‖ = ‖u i₀‖ := by
    rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hi₀]; rfl
  have hui₀ : u i₀ ≠ 0 := norm_pos_iff.mp (hu_norm ▸ norm_pos_iff.mpr hu0)
  refine ⟨(u i₀)⁻¹ • u, ?_, ?_⟩
  · rw [norm_smul, norm_inv, hu_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hui₀)]
  · have hMu : M *ᵥ u = μ • u := by
      have hsub : (μ • (1 : Matrix ι ι K)) *ᵥ u - M *ᵥ u = 0 := by
        simpa [Matrix.sub_mulVec] using hu
      simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using (sub_eq_zero.mp hsub).symm
    rw [Matrix.mulVec_smul, hMu, smul_comm]

private lemma isUnit_and_inv_sub_one_lt_ultrametric {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [NormedField K] [IsUltrametricDist K] {W : Matrix ι ι K} {ε : ℝ}
    (hε1 : ε < 1) (hW : ‖W - 1‖ < ε) :
    ∃ w : Matrix.GeneralLinearGroup ι K, w.1 = W ∧ ‖(w⁻¹).1 - 1‖ < ε := by
  have hW1 : ‖W - 1‖ < 1 := hW.trans hε1
  have hinj : ∀ x : ι → K, W *ᵥ x = 0 → x = 0 := by
    intro x hx
    by_contra hx0
    have hx_eq : x = -((W - 1) *ᵥ x) := by simp [Matrix.sub_mulVec, Matrix.one_mulVec, hx]
    have hle : ‖x‖ ≤ ‖W - 1‖ * ‖x‖ :=
      (congrArg norm hx_eq).trans_le ((norm_neg _).le.trans (norm_mulVec_le_ultrametric _ _))
    linarith [mul_lt_mul_of_pos_right hW1 (norm_pos_iff.mpr hx0)]
  have hunit : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).mpr <| isUnit_iff_ne_zero.mpr fun hd0 ↦
    let ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0; hx0 (hinj x hx)
  let w : Matrix.GeneralLinearGroup ι K := hunit.unit
  have hw1 : w.1 = W := rfl
  have hinv_eq : (w⁻¹).1 - 1 = -((W - 1) * (w⁻¹).1) := by
    calc (w⁻¹).1 - 1 = (w⁻¹).1 - W * (w⁻¹).1 := by rw [← hw1, w.mul_inv]
      _ = -((W - 1) * (w⁻¹).1) := by rw [sub_mul, one_mul, neg_sub]
  have hinv_le : ‖(w⁻¹).1‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hmax : ‖(w⁻¹).1‖ ≤ max (1 : ℝ) ‖(W - 1) * (w⁻¹).1‖ :=
      (Matrix.norm_le_iff (le_max_of_le_left zero_le_one)).mpr fun i j ↦ by
        have hij : (w⁻¹).1 i j = (1 : Matrix ι ι K) i j + -(((W - 1) * (w⁻¹).1) i j) := by
          have := congrFun (congrFun hinv_eq i) j; simp at this ⊢; linear_combination this
        rw [hij]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
        · simpa using (Matrix.norm_apply_le_norm (1 : Matrix ι ι K) (i := i) (j := j))
        · rw [norm_neg]; exact Matrix.norm_apply_le_norm _
    have h2 : ‖(W - 1) * (w⁻¹).1‖ < ‖(w⁻¹).1‖ :=
      (norm_mul_le_ultrametric _ _).trans_lt
        ((mul_lt_mul_of_pos_right hW1 (zero_lt_one.trans hgt)).trans_eq (one_mul _))
    exact (max_lt hgt h2).not_ge hmax
  refine ⟨w, hw1, ?_⟩
  rw [hinv_eq, norm_neg]
  exact (norm_mul_le_ultrametric _ _).trans_lt <|
    (mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)).trans_lt (by simpa using hW)

private lemma exists_roots_in_base_field_ultrametric {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {a : ι → K} {C' : Matrix ι ι K} {ε : ℝ}
    (hn : 2 ≤ Fintype.card ι) (ha : Function.Injective a)
    (hC : 1 ≤ ‖Matrix.diagonal a‖) (hε0 : 0 < ε) (hε_sep : ε < (1 / 2 : ℝ) * minOffDiagSep a)
    (hC' : ‖Matrix.diagonal a - C'‖ < diagPerturbRadius ε (Matrix.diagonal a)) :
    ∃ a' : ι → K, (∀ i, C'.charpoly.IsRoot (a' i)) ∧ ∀ i, ‖a' i - a i‖ < ε := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let D : Matrix ι ι K := Matrix.diagonal a
  have hsep_pos : 0 < minOffDiagSep a := (minOffDiagSep_pos_iff a).mpr ha
  have hsep_le : minOffDiagSep a ≤ ‖D‖ := by
    obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne ι
    calc minOffDiagSep a ≤ ‖a i₀ - a j₀‖ := minOffDiagSep_le a hij₀
      _ ≤ max ‖a i₀‖ ‖a j₀‖ := by
          simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max (a i₀) (-a j₀)
      _ ≤ ‖D‖ := max_le
          (by simpa [D] using Matrix.norm_apply_le_norm D (i := i₀) (j := i₀))
          (by simpa [D] using Matrix.norm_apply_le_norm D (i := j₀) (j := j₀))
  have hdiff_lt_sep : ‖D - C'‖ < (1 / 100 : ℝ) * minOffDiagSep a := by
    simpa [D] using lt_of_lt_of_le hC' (min_le_left _ _)
  have hdiff_lt_pow : ‖D - C'‖ <
      ε ^ Fintype.card ι * ‖D‖ ^ (1 - 2 * (Fintype.card ι : ℤ) ^ 2 - (Fintype.card ι : ℤ)) :=
    lt_of_lt_of_le hC' (min_le_right _ _)
  have hchar_sub :
      (D.charpoly - C'.charpoly).coeffSupNorm ≤ ‖D - C'‖ * ‖D‖ ^ (Fintype.card ι - 1) :=
    coeffSupNorm_charpoly_sub_le_of_one_le_norm hC (by linarith)
  have heval_lt : ∀ i : ι, ‖C'.charpoly.eval (a i)‖ < ε ^ Fintype.card ι := by
    intro i
    have hDi : D.charpoly.eval (a i) = 0 := by
      rw [Matrix.charpoly_diagonal, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hdeg : (D.charpoly - C'.charpoly).natDegree ≤ Fintype.card ι :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (Matrix.charpoly_natDegree_eq_dim D).le (Matrix.charpoly_natDegree_eq_dim C').le)
    have hai : ‖a i‖ ≤ ‖D‖ := by simpa [D] using Matrix.norm_apply_le_norm D (i := i) (j := i)
    have hbound : ‖C'.charpoly.eval (a i)‖ ≤
        ‖D - C'‖ * ‖D‖ ^ (Fintype.card ι - 1) * ‖D‖ ^ Fintype.card ι := by
      rw [show C'.charpoly.eval (a i) = -((D.charpoly - C'.charpoly).eval (a i)) by simp [hDi],
        norm_neg]
      exact (Polynomial.norm_eval_le_coeffSupNorm_mul_pow hC hai hdeg).trans
        (mul_le_mul_of_nonneg_right hchar_sub (pow_nonneg (zero_le_one.trans hC) _))
    have hDpos : 0 < ‖D‖ := lt_of_lt_of_le zero_lt_one hC
    have hexp_le :
        ‖D‖ ^ (1 - 2 * (Fintype.card ι : ℤ) ^ 2 - (Fintype.card ι : ℤ)) *
          ‖D‖ ^ (Fintype.card ι - 1) * ‖D‖ ^ Fintype.card ι ≤ 1 := by
      have h1 : (‖D‖ ^ (Fintype.card ι - 1) : ℝ) = ‖D‖ ^ ((Fintype.card ι : ℤ) - 1) := by
        rw [← zpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]
      rw [h1, ← zpow_natCast ‖D‖, ← zpow_add₀ hDpos.ne', ← zpow_add₀ hDpos.ne']
      exact zpow_le_one_of_nonpos₀ hC (by have : (2 : ℤ) ≤ Fintype.card ι := by exact_mod_cast hn
                                          nlinarith)
    calc ‖C'.charpoly.eval (a i)‖
        ≤ ‖D - C'‖ * (‖D‖ ^ (Fintype.card ι - 1) * ‖D‖ ^ Fintype.card ι) := by linarith
      _ < (ε ^ Fintype.card ι *
            ‖D‖ ^ (1 - 2 * (Fintype.card ι : ℤ) ^ 2 - (Fintype.card ι : ℤ))) *
          (‖D‖ ^ (Fintype.card ι - 1) * ‖D‖ ^ Fintype.card ι) :=
          mul_lt_mul_of_pos_right hdiff_lt_pow (mul_pos (pow_pos hDpos _) (pow_pos hDpos _))
      _ ≤ ε ^ Fintype.card ι * 1 := by
          rw [mul_assoc, ← mul_assoc (‖D‖ ^ _)]
          exact mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hε0.le _)
      _ = ε ^ Fintype.card ι := mul_one _
  -- Step A: Pass to the splitting field `L` of `C'.charpoly` with the unique spectral norm.
  let L := C'.charpoly.SplittingField
  let _ : NormedField L := spectralNorm.normedField K L
  have hL_ultra : IsUltrametricDist L :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  have hL_ext : ∀ x : K, ‖algebraMap K L x‖ = ‖x‖ := fun x ↦ spectralNorm_extends x
  let pL : L[X] := C'.charpoly.map (algebraMap K L)
  have hpL_monic : pL.Monic := (Matrix.charpoly_monic C').map _
  have hpL_splits : pL.Splits := Polynomial.SplittingField.splits C'.charpoly
  have hpL_card : pL.roots.card = Fintype.card ι := by
    rw [Polynomial.splits_iff_card_roots.mp hpL_splits,
      (Matrix.charpoly_monic C').natDegree_map, Matrix.charpoly_natDegree_eq_dim]
  have hpL_eq_prod : pL = (pL.roots.map fun r ↦ X - Polynomial.C r).prod := by
    simpa [hpL_monic.leadingCoeff] using hpL_splits.eq_prod_roots
  have hnorm_mprod : ∀ s : Multiset L, ‖s.prod‖ = (s.map norm).prod := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih => simp [ih]
  have hex_root_L : ∀ i : ι, ∃ α ∈ pL.roots, ‖α - algebraMap K L (a i)‖ < ε := by
    intro i
    by_contra hno
    push Not at hno
    have hev : pL.eval (algebraMap K L (a i)) =
        (pL.roots.map fun r ↦ algebraMap K L (a i) - r).prod := by
      conv_lhs => rw [hpL_eq_prod]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun r _ ↦ by simp
    have hprod_ge : ε ^ Fintype.card ι ≤ ‖pL.eval (algebraMap K L (a i))‖ := by
      rw [hev, hnorm_mprod, Multiset.map_map, ← hpL_card]
      have hge : ∀ s : Multiset L, (∀ r ∈ s, ε ≤ ‖algebraMap K L (a i) - r‖) →
          ε ^ s.card ≤ (s.map fun r ↦ ‖algebraMap K L (a i) - r‖).prod := fun s ↦ by
        induction s using Multiset.induction_on with
        | empty => simp
        | cons x s ih =>
          intro hs
          rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
          exact mul_le_mul (hs x (Multiset.mem_cons_self x s))
            (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))
            (pow_nonneg hε0.le _) (norm_nonneg _)
      exact hge pL.roots fun r hr ↦ by simpa [norm_sub_rev] using hno r hr
    have hnorm_eq : ‖pL.eval (algebraMap K L (a i))‖ = ‖C'.charpoly.eval (a i)‖ := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hL_ext]
    linarith [heval_lt i]
  choose α hα_mem hα_dist using hex_root_L
  have hball_disj : ∀ i j, i ≠ j → ∀ r : L, ‖r - algebraMap K L (a i)‖ < ε →
      ¬ ‖r - algebraMap K L (a j)‖ < ε := by
    intro i j hij r hri hrj
    have hsep_ij : minOffDiagSep a ≤ ‖a i - a j‖ := minOffDiagSep_le a hij
    have hlt : ‖algebraMap K L (a i) - algebraMap K L (a j)‖ < ε := by
      rw [show algebraMap K L (a i) - algebraMap K L (a j) =
          (algebraMap K L (a i) - r) + (r - algebraMap K L (a j)) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (by simpa [norm_sub_rev] using hri) hrj)
    rw [← map_sub, hL_ext] at hlt; linarith
  have hα_inj : Function.Injective α := fun i j hij ↦ by
    by_contra hne; exact hball_disj i j hne (α i) (hα_dist i) (hij ▸ hα_dist j)
  have hroots_eq : pL.roots = (Finset.univ.image α).val := by
    refine (Multiset.eq_of_le_of_card_le
      ((Multiset.le_iff_subset (Finset.univ.image α).nodup).mpr fun r hr ↦ ?_) ?_).symm
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr; exact hα_mem i
    · change (Finset.univ.image α).card ≥ pL.roots.card
      rw [Finset.card_image_of_injective _ hα_inj, Finset.card_univ, hpL_card]
  have hsep_poly : C'.charpoly.Separable :=
    (Polynomial.separable_map (algebraMap K L)).mp
      ((Polynomial.nodup_roots_iff_of_splits hpL_monic.ne_zero hpL_splits).mp
        (hroots_eq ▸ (Finset.univ.image α).nodup))
  have : IsGalois K L := IsGalois.of_separable_splitting_field hsep_poly
  have hfixed : ∀ i : ι, α i ∈ Set.range (algebraMap K L) := by
    intro i
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    let f : AbsoluteValue L ℝ :=
      { toFun := fun x ↦ ‖σ x‖
        map_mul' := fun x y ↦ by rw [map_mul, norm_mul]
        nonneg' := fun _ ↦ norm_nonneg _
        eq_zero' := fun x ↦ by rw [norm_eq_zero, map_eq_zero_iff σ σ.injective]
        add_le' := fun x y ↦ by rw [map_add]; exact norm_add_le _ _ }
    have hσ_norm : ∀ x : L, ‖σ x‖ = ‖x‖ := fun x ↦
      spectralNorm_unique_field_norm_ext (f := f)
        (fun k ↦ by change ‖σ (algebraMap K L k)‖ = ‖k‖; rw [σ.commutes, hL_ext]) x
    have hσ_root : σ (α i) ∈ pL.roots := by
      rw [Polynomial.mem_roots hpL_monic.ne_zero, Polynomial.IsRoot.def]
      have hroot_i : pL.eval (α i) = 0 := (Polynomial.mem_roots hpL_monic.ne_zero).mp (hα_mem i)
      have heq : pL.eval (σ (α i)) = σ (pL.eval (α i)) := by
        simpa [pL] using Polynomial.aeval_algHom_apply σ.toAlgHom (α i) C'.charpoly
      rw [heq, hroot_i, map_zero]
    have hσ_dist : ‖σ (α i) - algebraMap K L (a i)‖ < ε := by
      rw [show σ (α i) - algebraMap K L (a i) = σ (α i - algebraMap K L (a i)) by
        rw [map_sub, σ.commutes], hσ_norm]
      exact hα_dist i
    rw [hroots_eq, Finset.mem_val, Finset.mem_image] at hσ_root
    obtain ⟨j, -, hj⟩ := hσ_root
    by_cases hij : j = i
    · rw [← hj, hij]
    · exact (hball_disj j i hij (σ (α i)) (hj ▸ hα_dist j) hσ_dist).elim
  choose a' ha' using hfixed
  refine ⟨a', fun i ↦ ?_, fun i ↦ by rw [← hL_ext, map_sub, ha' i]; exact hα_dist i⟩
  have hroot_L : pL.eval (algebraMap K L (a' i)) = 0 :=
    ha' i ▸ (Polynomial.mem_roots hpL_monic.ne_zero).mp (hα_mem i)
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at hroot_L
  exact (algebraMap K L).injective (by simpa using hroot_L)

/-- **Quantitative ultrametric simple-spectrum diagonalization.** Let `K` be a complete ultrametric
nontrivially normed field, `ι` a finite index set with `2 ≤ Fintype.card ι`, `a : ι → K` injective
with `1 ≤ ‖Matrix.diagonal a‖`, and `0 < ε < 1` with `ε < (1 / 2) * Matrix.minOffDiagSep a`. Every
matrix `C' : Matrix ι ι K` with `‖Matrix.diagonal a - C'‖ < diagPerturbRadius ε (Matrix.diagonal a)`
is conjugate over `K` to `Matrix.diagonal a'` with `a'` injective, `‖w - 1‖ < ε`, `‖w⁻¹ - 1‖ < ε`,
and `‖a' j - a j‖ < ε` for all `j`. -/
theorem exists_conj_diagonal_of_norm_sub_lt_ultrametric {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    {a : ι → K} {C' : Matrix ι ι K} {ε : ℝ}
    (hn : 2 ≤ Fintype.card ι) (ha : Function.Injective a)
    (hC : 1 ≤ ‖Matrix.diagonal a‖) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε_sep : ε < (1 / 2 : ℝ) * minOffDiagSep a)
    (hC' : ‖Matrix.diagonal a - C'‖ < diagPerturbRadius ε (Matrix.diagonal a)) :
    ∃ (w : Matrix.GeneralLinearGroup ι K) (a' : ι → K),
      Function.Injective a' ∧
      C' = w.1 * Matrix.diagonal a' * (w⁻¹).1 ∧
      ‖w.1 - 1‖ < ε ∧
      ‖(w⁻¹).1 - 1‖ < ε ∧
      ∀ j, ‖a' j - a j‖ < ε := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let D : Matrix ι ι K := Matrix.diagonal a
  have hsep_pos : 0 < minOffDiagSep a := (minOffDiagSep_pos_iff a).mpr ha
  obtain ⟨a', ha'_root, ha'_dist⟩ :=
    exists_roots_in_base_field_ultrametric hn ha hC hε0 hε_sep hC'
  have ha'_sep : ∀ i j, i ≠ j → minOffDiagSep a ≤ ‖a i - a' j‖ := fun i j hij ↦ by
    have hij_ge := minOffDiagSep_le a hij
    have hne : ‖a i - a j‖ ≠ ‖a j - a' j‖ := by
      have : ‖a j - a' j‖ < ε := by simpa [norm_sub_rev] using ha'_dist j
      linarith
    rw [show a i - a' j = (a i - a j) + (a j - a' j) by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne]
    exact le_max_of_le_left hij_ge
  have ha'_inj : Function.Injective a' := fun i j hij ↦ by
    by_contra hne
    have hge := ha'_sep i j hne; rw [← hij] at hge
    have : ‖a i - a' i‖ < ε := by simpa [norm_sub_rev] using ha'_dist i
    linarith
  have hdiff_lt_sep : ‖D - C'‖ < (1 / 100 : ℝ) * minOffDiagSep a := by
    simpa [D] using lt_of_lt_of_le hC' (min_le_left _ _)
  have hdiff_div_lt_ε : ‖D - C'‖ / minOffDiagSep a < ε := by
    rw [div_lt_iff₀ hsep_pos]
    have hpow_le : ‖D‖ ^ (1 - 2 * (Fintype.card ι : ℤ) ^ 2 - (Fintype.card ι : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ hC (by have : (2 : ℤ) ≤ Fintype.card ι := by exact_mod_cast hn
                                    nlinarith)
    calc ‖D - C'‖
        < ε ^ Fintype.card ι *
            ‖D‖ ^ (1 - 2 * (Fintype.card ι : ℤ) ^ 2 - (Fintype.card ι : ℤ)) :=
          lt_of_lt_of_le hC' (min_le_right _ _)
      _ ≤ ε ^ Fintype.card ι * 1 := mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hε0.le _)
      _ = ε ^ Fintype.card ι := mul_one _
      _ ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1.le hn
      _ < ε * minOffDiagSep a := by nlinarith
  have hex_col : ∀ j : ι, ∃ u : ι → K, C' *ᵥ u = a' j • u ∧ u j = 1 ∧
      ∀ i, i ≠ j → ‖u i‖ < ε := by
    intro j
    obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_norm_eigenvector (ha'_root j)
    have hoff : ∀ i, i ≠ j → ‖v i‖ ≤ ‖D - C'‖ / minOffDiagSep a := fun i hij ↦ by
      have hvec : (D - a' j • 1) *ᵥ v = (D - C') *ᵥ v := by
        simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hv_eig]
      have hcoord : (a i - a' j) * v i = ((D - C') *ᵥ v) i := by
        have h := congrFun hvec i
        simpa [D, Matrix.sub_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec, sub_mul] using h
      have hle_rhs : ‖a i - a' j‖ * ‖v i‖ ≤ ‖D - C'‖ := by
        rw [← norm_mul, hcoord]
        exact (norm_le_pi_norm _ i).trans
          ((norm_mulVec_le_ultrametric (D - C') v).trans (by rw [hv_norm, mul_one]))
      rw [le_div_iff₀ hsep_pos, mul_comm]
      exact (mul_le_mul_of_nonneg_right (ha'_sep i j hij) (norm_nonneg (v i))).trans hle_rhs
    have hvj_norm : ‖v j‖ = 1 := by
      refine le_antisymm (by simpa [hv_norm] using norm_le_pi_norm v j) ?_
      by_contra hlt; push Not at hlt
      have hv_lt : ‖v‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr fun i ↦ by
        by_cases hij : i = j
        · rwa [hij]
        · exact (hoff i hij).trans_lt (by rw [div_lt_one hsep_pos]; linarith)
      linarith
    have hvj_ne : v j ≠ 0 := norm_ne_zero_iff.mp (by rw [hvj_norm]; exact one_ne_zero)
    refine ⟨(v j)⁻¹ • v, by rw [Matrix.mulVec_smul, hv_eig, smul_comm],
      by simp [inv_mul_cancel₀ hvj_ne], fun i hij ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, hvj_norm, inv_one, one_mul]
    exact (hoff i hij).trans_lt hdiff_div_lt_ε
  choose u hu_eig hu_diag hu_off using hex_col
  let W : Matrix ι ι K := Matrix.of fun i j ↦ u j i
  have hW_sub : ‖W - 1‖ < ε := (Matrix.norm_lt_iff hε0).mpr fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa [W, hu_diag i] using hε0
    · simpa [W, Matrix.one_apply_ne hij] using hu_off j i hij
  obtain ⟨w, hw1, hwinv⟩ := isUnit_and_inv_sub_one_lt_ultrametric hε1 hW_sub
  have hCW : C' * W = W * Matrix.diagonal a' := by
    ext i j
    have h1 : (C' * W) i j = (C' *ᵥ u j) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, W]
    rw [h1, hu_eig j]; simp [Matrix.mul_diagonal, W, mul_comm]
  refine ⟨w, a', ha'_inj, ?_, hw1 ▸ hW_sub, hwinv, ha'_dist⟩
  calc C' = C' * (w.1 * (w⁻¹).1) := by rw [w.mul_inv, mul_one]
    _ = (C' * w.1) * (w⁻¹).1 := (Matrix.mul_assoc _ _ _).symm
    _ = (w.1 * Matrix.diagonal a') * (w⁻¹).1 := by rw [hw1, hCW]

/-- **Quantitative nonarchimedean local field simple-spectrum diagonalization.** Specialization of
`Matrix.exists_conj_diagonal_of_norm_sub_lt_ultrametric` to any nonarchimedean local field `K`
equipped with `TauCeti.normalizedNormedField K`. -/
theorem exists_conj_diagonal_of_norm_sub_lt_nonarchimedean
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → K} {C' : Matrix ι ι K} {ε : ℝ} :
    let _ := TauCeti.normalizedNormedField K
    2 ≤ Fintype.card ι → Function.Injective a → 1 ≤ ‖Matrix.diagonal a‖ →
    0 < ε → ε < 1 → ε < (1 / 2 : ℝ) * minOffDiagSep a →
    ‖Matrix.diagonal a - C'‖ < diagPerturbRadius ε (Matrix.diagonal a) →
    ∃ (w : Matrix.GeneralLinearGroup ι K) (a' : ι → K),
      Function.Injective a' ∧ C' = w.1 * Matrix.diagonal a' * (w⁻¹).1 ∧
      ‖w.1 - 1‖ < ε ∧ ‖(w⁻¹).1 - 1‖ < ε ∧ ∀ j, ‖a' j - a j‖ < ε := by
  let _ := TauCeti.normalizedNontriviallyNormedField K
  have _ := TauCeti.normalizedNormedField_completeSpace K
  have _ := TauCeti.normalizedNormedField_isUltrametricDist K
  exact exists_conj_diagonal_of_norm_sub_lt_ultrametric

end NonarchimedeanPerturb

/-! ### 4. Archimedean Openness of Simple-Spectrum and Block-Diagonal Conjugations (`ℂ`) -/

section ArchimedeanPerturb

open scoped Matrix.Norms.L2Operator

private noncomputable instance instL2OpNormedAlgebraRat {ι : Type*} [Fintype ι] [DecidableEq ι] :
    NormedAlgebra ℚ (Matrix ι ι ℂ) where
  norm_smul_le q A := by
    rw [← Rat.cast_smul_eq_qsmul ℂ q A]
    have hq : ‖(q : ℂ)‖ = ‖q‖ := by
      simpa using norm_algebraMap' ℂ q
    rw [← hq]
    exact norm_smul_le (q : ℂ) A

private lemma hasStrictFDerivAt_exp_conj_zero {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (D : 𝔸) :
    HasStrictFDerivAt (fun p : 𝔸 × 𝔸 ↦ NormedSpace.exp p.1 * p.2 * NormedSpace.exp (-p.1))
      ((((ContinuousLinearMap.mul ℂ 𝔸).flip D).comp (ContinuousLinearMap.fst ℂ 𝔸 𝔸) +
        ContinuousLinearMap.snd ℂ 𝔸 𝔸) -
        ((ContinuousLinearMap.mul ℂ 𝔸 D).comp (ContinuousLinearMap.fst ℂ 𝔸 𝔸)))
      (0, D) := by
  have hexp0 : HasStrictFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℂ] 𝔸) 0 :=
    hasStrictFDerivAt_exp_zero
  have h1 : HasStrictFDerivAt (fun p : 𝔸 × 𝔸 ↦ NormedSpace.exp p.1)
      (ContinuousLinearMap.fst ℂ 𝔸 𝔸) (0, D) := by
    have h := hexp0.comp (0, D) (ContinuousLinearMap.fst ℂ 𝔸 𝔸).hasStrictFDerivAt
    have hclm : (1 : 𝔸 →L[ℂ] 𝔸).comp (ContinuousLinearMap.fst ℂ 𝔸 𝔸) =
        ContinuousLinearMap.fst ℂ 𝔸 𝔸 := ContinuousLinearMap.ext fun _ ↦ rfl
    simpa [hclm] using h
  have h2 : HasStrictFDerivAt (fun p : 𝔸 × 𝔸 ↦ p.2)
      (ContinuousLinearMap.snd ℂ 𝔸 𝔸) (0, D) :=
    (ContinuousLinearMap.snd ℂ 𝔸 𝔸).hasStrictFDerivAt
  have h3 : HasStrictFDerivAt (fun p : 𝔸 × 𝔸 ↦ NormedSpace.exp (-p.1))
      (-ContinuousLinearMap.fst ℂ 𝔸 𝔸) (0, D) := by
    have h0 : (-ContinuousLinearMap.fst ℂ 𝔸 𝔸) (0, D) = 0 := by simp
    have h := (h0 ▸ hexp0).comp (0, D) (-ContinuousLinearMap.fst ℂ 𝔸 𝔸).hasStrictFDerivAt
    have hclm : (1 : 𝔸 →L[ℂ] 𝔸).comp (-ContinuousLinearMap.fst ℂ 𝔸 𝔸) =
        -ContinuousLinearMap.fst ℂ 𝔸 𝔸 := ContinuousLinearMap.ext fun _ ↦ rfl
    simpa [hclm] using h
  have h12 : HasStrictFDerivAt (fun p : 𝔸 × 𝔸 ↦ NormedSpace.exp p.1 * p.2)
      (((ContinuousLinearMap.mul ℂ 𝔸).flip D).comp (ContinuousLinearMap.fst ℂ 𝔸 𝔸) +
        ContinuousLinearMap.snd ℂ 𝔸 𝔸) (0, D) := by
    convert h1.mul' h2 using 1
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp [NormedSpace.exp_zero, add_comm]
  convert h12.mul' h3 using 1
  refine ContinuousLinearMap.ext fun p ↦ ?_
  simp [NormedSpace.exp_zero]; abel

private noncomputable def expUnitMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) : Matrix.GeneralLinearGroup ι ℂ where
  val := NormedSpace.exp X
  inv := NormedSpace.exp (-X)
  val_inv := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right rfl), add_neg_cancel,
      NormedSpace.exp_zero]
  inv_val := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
      NormedSpace.exp_zero]

/-- **Archimedean openness of simple-spectrum conjugation.** For an injective tuple `d : ι → ℂ`
and `ε > 0`, the set of matrices conjugate to `Matrix.diagonal d'` via `w : GL ι ℂ` with
`‖w - 1‖ < ε`, `‖w⁻¹ - 1‖ < ε`, and `‖d' i - d i‖ < ε` (under the `L2Operator` norm) is a
neighborhood of `Matrix.diagonal d`. -/
theorem isOpen_simpleSpectrum_conj_nhds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℂ} (hd : Function.Injective d) {ε : ℝ} (hε : 0 < ε) :
    {M : Matrix ι ι ℂ | ∃ (w : Matrix.GeneralLinearGroup ι ℂ) (d' : ι → ℂ),
      ‖w.1 - 1‖ < ε ∧ ‖(w⁻¹).1 - 1‖ < ε ∧ (∀ i, ‖d' i - d i‖ < ε) ∧
      M = w.1 * Matrix.diagonal d' * (w⁻¹).1} ∈ nhds (Matrix.diagonal d) := by
  let Off := {p : ι × ι // p.1 ≠ p.2} → ℂ
  let offLin : Off →ₗ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun u ↦ Matrix.of fun i j ↦ if h : i ≠ j then u ⟨(i, j), h⟩ else 0
      map_add' := fun u v ↦ by ext i j; by_cases h : i = j <;> simp [h]; rfl
      map_smul' := fun c u ↦ by ext i j; by_cases h : i = j <;> simp [h]; rfl }
  let diagLin : (ι → ℂ) →ₗ[ℂ] Matrix ι ι ℂ :=
    { toFun := Matrix.diagonal
      map_add' := fun u v ↦ (Matrix.diagonal_add u v).symm
      map_smul' := fun c u ↦ Matrix.diagonal_smul c u }
  let pairCLM : Off × (ι → ℂ) →L[ℂ] Matrix ι ι ℂ × Matrix ι ι ℂ :=
    (offLin.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℂ Off (ι → ℂ))).prod
      (diagLin.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℂ Off (ι → ℂ)))
  have hp₀ : pairCLM (0, d) = (0, Matrix.diagonal d) := by
    simp [pairCLM, map_zero, diagLin]
  let F : Off × (ι → ℂ) → Matrix ι ι ℂ :=
    fun p ↦ NormedSpace.exp (offLin p.1) * Matrix.diagonal p.2 * NormedSpace.exp (-offLin p.1)
  have hF_deriv : HasStrictFDerivAt F
      (((((ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ)).flip (Matrix.diagonal d)).comp
          (ContinuousLinearMap.fst ℂ _ _) + ContinuousLinearMap.snd ℂ _ _) -
        ((ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ) (Matrix.diagonal d)).comp
          (ContinuousLinearMap.fst ℂ _ _))).comp pairCLM) (0, d) :=
    (hp₀ ▸ hasStrictFDerivAt_exp_conj_zero (Matrix.diagonal d)).comp (0, d)
      pairCLM.hasStrictFDerivAt
  let L_equiv : (Off × (ι → ℂ)) ≃ₗ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun p ↦ offLin p.1 * Matrix.diagonal d + Matrix.diagonal p.2 -
        Matrix.diagonal d * offLin p.1
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Matrix.add_mul, Matrix.mul_add]
        rw [show Matrix.diagonal (p.2 + q.2) = Matrix.diagonal p.2 + Matrix.diagonal q.2 from
          (Matrix.diagonal_add p.2 q.2).symm]
        abel
      map_smul' := fun c p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.diagonal_smul, smul_add, smul_sub, RingHom.id_apply]
      invFun := fun M ↦ (fun ⟨(i, j), _⟩ ↦ M i j / (d j - d i), fun i ↦ M i i)
      left_inv := fun ⟨u, v⟩ ↦ by
        refine Prod.ext ?_ ?_
        · ext ⟨⟨i, j⟩, hij⟩
          have hij' : i ≠ j := hij
          have hne : d j - d i ≠ 0 := sub_ne_zero.mpr fun h ↦ hij' (hd h).symm
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
            Matrix.diagonal_apply_ne _ hij', add_zero, offLin, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.of_apply, dite_eq_left hij']
          field_simp [hne]
        · ext i; simp [offLin, Matrix.mul_diagonal, Matrix.diagonal_mul]
      right_inv := fun M ↦ by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [offLin, Matrix.mul_diagonal, Matrix.diagonal_mul]
        · have hne : d j - d i ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (hd h).symm
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
            Matrix.diagonal_apply_ne _ hij, add_zero, offLin, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.of_apply, dite_eq_left hij]
          field_simp [hne] }
  let L_cle : (Off × (ι → ℂ)) ≃L[ℂ] Matrix ι ι ℂ := L_equiv.toContinuousLinearEquiv
  have hF_cle : HasStrictFDerivAt F (L_cle : Off × (ι → ℂ) →L[ℂ] Matrix ι ι ℂ) (0, d) := by
    convert hF_deriv using 1
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp [L_cle, L_equiv, pairCLM, diagLin]
  have hF0 : F (0, d) = Matrix.diagonal d := by simp [F, map_zero, NormedSpace.exp_zero]
  have hmap : Filter.map F (nhds (0, d)) = nhds (Matrix.diagonal d) :=
    hF0 ▸ hF_cle.map_nhds_eq_of_equiv
  rw [← hmap, Filter.mem_map]
  have hcont_off : Continuous (fun p : Off × (ι → ℂ) ↦ offLin p.1) :=
    offLin.toContinuousLinearMap.continuous.comp continuous_fst
  let U : Set (Off × (ι → ℂ)) :=
    {p | ‖NormedSpace.exp (offLin p.1) - 1‖ < ε} ∩
      ({p | ‖NormedSpace.exp (-offLin p.1) - 1‖ < ε} ∩
        ⋂ i : ι, {p | ‖p.2 i - d i‖ < ε})
  have hU_open : IsOpen U :=
    (isOpen_lt ((NormedSpace.exp_continuous.comp hcont_off).sub continuous_const).norm
        continuous_const).inter <|
      (isOpen_lt ((NormedSpace.exp_continuous.comp hcont_off.neg).sub continuous_const).norm
          continuous_const).inter <|
        isOpen_iInter_of_finite fun i ↦
          isOpen_lt (((continuous_apply i).comp continuous_snd).sub continuous_const).norm
            continuous_const
  have hU_mem : (0, d) ∈ U := by simp [U, map_zero, NormedSpace.exp_zero, hε]
  refine Filter.mem_of_superset (hU_open.mem_nhds hU_mem) fun p hp ↦ ?_
  exact ⟨expUnitMatrix (offLin p.1), p.2, hp.1, hp.2.1,
    fun i ↦ Set.mem_iInter.mp hp.2.2 i, rfl⟩

/-- **Block-diagonal simple-eigenvalue separation over `ℂ`.** If
`D = Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ μ₀) 0 0 Θ` with `IsUnit (Θ - μ₀ • 1)`, then
for every `ε > 0` there exists `δ > 0` such that every matrix `M` within `δ` of `D` (in the
`L2Operator` norm) is conjugate to `Matrix.fromBlocks (Matrix.of fun _ _ ↦ μ₂) 0 0 Θ'` via
`h₀ : GL (Unit ⊕ ι) ℂ` with `‖h₀ - 1‖ < ε`, `‖h₀⁻¹ - 1‖ < ε`, `‖μ₂ - μ₀‖ < ε`, and
`‖Θ' - Θ‖ < ε`. -/
theorem exists_conj_fromBlocks_of_norm_sub_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ₀ : ℂ} {Θ : Matrix ι ι ℂ} (hsep : IsUnit (Θ - μ₀ • (1 : Matrix ι ι ℂ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ M : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ,
      ‖M - Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ μ₀) 0 0 Θ‖ < δ →
      ∃ (h₀ : Matrix.GeneralLinearGroup (Unit ⊕ ι) ℂ) (μ₂ : ℂ) (Θ' : Matrix ι ι ℂ),
        ‖h₀.1 - 1‖ < ε ∧ ‖(h₀⁻¹).1 - 1‖ < ε ∧ ‖μ₂ - μ₀‖ < ε ∧ ‖Θ' - Θ‖ < ε ∧
        M = h₀.1 * Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ μ₂) 0 0 Θ' * (h₀⁻¹).1 := by
  let D : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
    Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ μ₀) 0 0 Θ
  let E := Matrix Unit ι ℂ × Matrix ι Unit ℂ × ℂ × Matrix ι ι ℂ
  let offBlock : Matrix Unit ι ℂ × Matrix ι Unit ℂ →ₗ[ℂ] Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
    { toFun := fun p ↦ Matrix.fromBlocks 0 p.1 p.2 0
      map_add' := fun p q ↦ by simp [Matrix.fromBlocks_add]
      map_smul' := fun c p ↦ by simp [Matrix.fromBlocks_smul] }
  let diagBlock : ℂ × Matrix ι ι ℂ →ₗ[ℂ] Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
    { toFun := fun p ↦ Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ p.1) 0 0 p.2
      map_add' := fun p q ↦ by ext (⟨⟩ | i) (⟨⟩ | j) <;> simp
      map_smul' := fun c p ↦ by ext (⟨⟩ | i) (⟨⟩ | j) <;> simp }
  let fst2 : E →L[ℂ] Matrix Unit ι ℂ × Matrix ι Unit ℂ :=
    (ContinuousLinearMap.fst ℂ _ _).prod
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))
  let snd2 : E →L[ℂ] ℂ × Matrix ι ι ℂ :=
    (ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)
  let pairCLM : E →L[ℂ] Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ × Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
    (offBlock.toContinuousLinearMap.comp fst2).prod (diagBlock.toContinuousLinearMap.comp snd2)
  let p₀ : E := (0, 0, μ₀, Θ)
  have hp₀ : pairCLM p₀ = (0, D) := Prod.ext
    (by ext (⟨⟩ | i) (⟨⟩ | j) <;> rfl) (by ext (⟨⟩ | i) (⟨⟩ | j) <;> rfl)
  let F : E → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
    fun p ↦ NormedSpace.exp (offBlock (p.1, p.2.1)) *
      diagBlock (p.2.2.1, p.2.2.2) * NormedSpace.exp (-offBlock (p.1, p.2.1))
  have hF_deriv : HasStrictFDerivAt F
      (((((ContinuousLinearMap.mul ℂ (Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ)).flip D).comp
          (ContinuousLinearMap.fst ℂ _ _) + ContinuousLinearMap.snd ℂ _ _) -
        ((ContinuousLinearMap.mul ℂ (Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) D).comp
          (ContinuousLinearMap.fst ℂ _ _))).comp pairCLM) p₀ :=
    (hp₀ ▸ hasStrictFDerivAt_exp_conj_zero D).comp p₀ pairCLM.hasStrictFDerivAt
  let U := hsep.unit
  have hU_val : U.1 = Θ - μ₀ • (1 : Matrix ι ι ℂ) := rfl
  have hmul_left : ∀ u : Matrix Unit ι ℂ,
      (Matrix.of fun (_ _ : Unit) ↦ μ₀) * u = u * (μ₀ • (1 : Matrix ι ι ℂ)) := fun u ↦ by
    ext ⟨⟩ j; simp [Matrix.mul_apply, Matrix.one_apply, mul_comm]
  have hmul_right : ∀ v : Matrix ι Unit ℂ,
      v * (Matrix.of fun (_ _ : Unit) ↦ μ₀) = (μ₀ • (1 : Matrix ι ι ℂ)) * v := fun v ↦ by
    ext i ⟨⟩; simp [Matrix.mul_apply, Matrix.one_apply, mul_comm]
  have hL_formula : ∀ p : E,
      offBlock (p.1, p.2.1) * D + diagBlock (p.2.2.1, p.2.2.2) - D * offBlock (p.1, p.2.1) =
        Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ p.2.2.1)
          (p.1 * U.1) (-(U.1 * p.2.1)) p.2.2.2 := fun ⟨u, v, μ, B⟩ ↦ by
    simp only [offBlock, diagBlock, D, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_add_neg,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, Matrix.fromBlocks_add,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, neg_zero]
    congr 1
    · rw [hmul_left u, ← sub_eq_add_neg, ← Matrix.mul_sub, hU_val]
    · rw [hmul_right v, hU_val, Matrix.sub_mul, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm]
  let L_equiv : E ≃ₗ[ℂ] Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
    { toFun := fun p ↦
        Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ p.2.2.1)
          (p.1 * U.1) (-(U.1 * p.2.1)) p.2.2.2
      map_add' := fun ⟨u₁, v₁, μ₁, B₁⟩ ⟨u₂, v₂, μ₂, B₂⟩ ↦ by
        change Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ μ₁ + μ₂)
            ((u₁ + u₂) * U.1) (-(U.1 * (v₁ + v₂))) (B₁ + B₂) = _
        ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [Matrix.add_mul, Matrix.mul_add]; ring
      map_smul' := fun c ⟨u, v, μ, B⟩ ↦ by
        change Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ c * μ)
            ((c • u) * U.1) (-(U.1 * (c • v))) (c • B) = _
        ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [Matrix.smul_mul, Matrix.mul_smul]
      invFun := fun M ↦ (M.toBlocks₁₂ * (U⁻¹).1, -((U⁻¹).1 * M.toBlocks₂₁),
        M.toBlocks₁₁ () (), M.toBlocks₂₂)
      left_inv := fun ⟨u, v, μ, B⟩ ↦ by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · simp [Matrix.mul_assoc]
        · simp [Matrix.mul_neg, ← Matrix.mul_assoc]
        · simp
        · simp
      right_inv := fun M ↦ by
        have h11 : Matrix.of (fun (_ _ : Unit) ↦ M.toBlocks₁₁ () ()) = M.toBlocks₁₁ := by
          ext ⟨⟩ ⟨⟩; rfl
        have h12 : M.toBlocks₁₂ * (U⁻¹).1 * U.1 = M.toBlocks₁₂ := by
          rw [Matrix.mul_assoc, U.inv_mul, Matrix.mul_one]
        have h21 : -(U.1 * -((U⁻¹).1 * M.toBlocks₂₁)) = M.toBlocks₂₁ := by
          rw [Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, U.mul_inv, Matrix.one_mul]
        simpa [h11, h12, h21] using Matrix.fromBlocks_toBlocks M }
  let L_cle : E ≃L[ℂ] Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ := L_equiv.toContinuousLinearEquiv
  have hF_cle : HasStrictFDerivAt F (L_cle : E →L[ℂ] Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) p₀ := by
    convert hF_deriv using 1
    refine ContinuousLinearMap.ext fun p ↦ ?_
    exact (hL_formula p).symm
  have hF0 : F p₀ = D := by simp [F, p₀, offBlock, diagBlock, D, NormedSpace.exp_zero]
  have hmap : Filter.map F (nhds p₀) = nhds D := hF0 ▸ hF_cle.map_nhds_eq_of_equiv
  let S : Set (Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ) :=
    {M | ∃ (h₀ : Matrix.GeneralLinearGroup (Unit ⊕ ι) ℂ) (μ₂ : ℂ) (Θ' : Matrix ι ι ℂ),
      ‖h₀.1 - 1‖ < ε ∧ ‖(h₀⁻¹).1 - 1‖ < ε ∧ ‖μ₂ - μ₀‖ < ε ∧ ‖Θ' - Θ‖ < ε ∧
      M = h₀.1 * Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ μ₂) 0 0 Θ' * (h₀⁻¹).1}
  have hS_nhds : S ∈ nhds D := by
    rw [← hmap, Filter.mem_map]
    have hcont_off : Continuous (fun p : E ↦ offBlock (p.1, p.2.1)) :=
      offBlock.toContinuousLinearMap.continuous.comp fst2.continuous
    let W : Set E :=
      {p | ‖NormedSpace.exp (offBlock (p.1, p.2.1)) - 1‖ < ε} ∩
        ({p | ‖NormedSpace.exp (-offBlock (p.1, p.2.1)) - 1‖ < ε} ∩
          ({p | ‖p.2.2.1 - μ₀‖ < ε} ∩ {p | ‖p.2.2.2 - Θ‖ < ε}))
    have hW_open : IsOpen W :=
      (isOpen_lt ((NormedSpace.exp_continuous.comp hcont_off).sub continuous_const).norm
          continuous_const).inter <|
        (isOpen_lt ((NormedSpace.exp_continuous.comp hcont_off.neg).sub continuous_const).norm
            continuous_const).inter <|
          (isOpen_lt ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
              continuous_const).norm continuous_const).inter <|
            isOpen_lt ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
              continuous_const).norm continuous_const
    have hW_mem : p₀ ∈ W := by simp [W, p₀, offBlock, NormedSpace.exp_zero, hε]
    refine Filter.mem_of_superset (hW_open.mem_nhds hW_mem) fun p hp ↦ ?_
    exact ⟨expUnitMatrix (offBlock (p.1, p.2.1)), p.2.2.1, p.2.2.2,
      hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hS_nhds
  exact ⟨δ, hδ, fun M hM ↦ hball (by simpa [Metric.mem_ball, dist_eq_norm] using hM)⟩

end ArchimedeanPerturb

end Matrix

/-! ### 5. Nonreal Maximum-Modulus Roots of Real Polynomials and Transcendental Rotations -/

namespace Polynomial

section NonrealMaxModulus

private lemma norm_eval_complex_sub_le {P Q : ℝ[X]} {d : ℕ}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) (z : ℂ) :
    ‖(Q.map Complex.ofRealHom).eval z - (P.map Complex.ofRealHom).eval z‖ ≤
      ((d + 1 : ℕ) : ℝ) * (Q - P).coeffSupNorm * (max 1 ‖z‖) ^ d := by
  have hsub_map : (Q.map Complex.ofRealHom).eval z - (P.map Complex.ofRealHom).eval z =
      ((Q - P).map Complex.ofRealHom).eval z := by simp
  rw [hsub_map]
  have hdeg : ((Q - P).map Complex.ofRealHom).natDegree ≤ d :=
    (Polynomial.natDegree_map_le (f := Complex.ofRealHom)).trans
      ((Polynomial.natDegree_sub_le _ _).trans (max_le hQ hP))
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  calc ‖∑ i ∈ Finset.range (d + 1), ((Q - P).map Complex.ofRealHom).coeff i * z ^ i‖
      ≤ ∑ i ∈ Finset.range (d + 1), ‖((Q - P).map Complex.ofRealHom).coeff i * z ^ i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (d + 1), (Q - P).coeffSupNorm * (max 1 ‖z‖) ^ d := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, Polynomial.coeff_map, Complex.ofRealHom_eq_coe, Complex.norm_real, norm_pow]
        calc ‖(Q - P).coeff i‖ * ‖z‖ ^ i
            ≤ (Q - P).coeffSupNorm * (max 1 ‖z‖) ^ i :=
              mul_le_mul (Polynomial.norm_coeff_le_coeffSupNorm (Q - P) i)
                (pow_le_pow_left₀ (norm_nonneg z) (le_max_right _ _) i)
                (pow_nonneg (norm_nonneg z) i) (Polynomial.coeffSupNorm_nonneg _)
          _ ≤ (Q - P).coeffSupNorm * (max 1 ‖z‖) ^ d :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) hid)
                (Polynomial.coeffSupNorm_nonneg _)
    _ = ((d + 1 : ℕ) : ℝ) * (Q - P).coeffSupNorm * (max 1 ‖z‖) ^ d := by
        simp [Finset.sum_const, mul_assoc]

private lemma norm_root_le_one_add_coeffSupNorm {Q : ℝ[X]} (hQ : Q.Monic)
    {z : ℂ} (hz : (Q.map Complex.ofRealHom).IsRoot z) :
    ‖z‖ ≤ 1 + Q.coeffSupNorm := by
  by_cases hz1 : ‖z‖ ≤ 1
  · linarith [Polynomial.coeffSupNorm_nonneg Q]
  · push Not at hz1
    set d := Q.natDegree
    have hQm : (Q.map Complex.ofRealHom).Monic := hQ.map Complex.ofRealHom
    have hQd : (Q.map Complex.ofRealHom).natDegree = d := hQ.natDegree_map Complex.ofRealHom
    have hcoeff_d : (Q.map Complex.ofRealHom).coeff d = 1 := hQd ▸ hQm.coeff_natDegree
    have heval0 : (Q.map Complex.ofRealHom).eval z = 0 := hz
    rw [Polynomial.eval_eq_sum_range, hQd, Finset.sum_range_succ, hcoeff_d, one_mul] at heval0
    have hzd : z ^ d = -∑ i ∈ Finset.range d, (Q.map Complex.ofRealHom).coeff i * z ^ i :=
      eq_neg_of_add_eq_zero_right heval0
    have hnorm_zd : ‖z‖ ^ d ≤ Q.coeffSupNorm * ∑ i ∈ Finset.range d, ‖z‖ ^ i := by
      calc ‖z‖ ^ d = ‖z ^ d‖ := (norm_pow z d).symm
        _ = ‖∑ i ∈ Finset.range d, (Q.map Complex.ofRealHom).coeff i * z ^ i‖ := by
            rw [hzd, norm_neg]
        _ ≤ ∑ i ∈ Finset.range d, ‖(Q.map Complex.ofRealHom).coeff i * z ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range d, Q.coeffSupNorm * ‖z‖ ^ i := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul, Polynomial.coeff_map, Complex.ofRealHom_eq_coe, Complex.norm_real,
              norm_pow]
            exact mul_le_mul_of_nonneg_right (Polynomial.norm_coeff_le_coeffSupNorm Q i)
              (pow_nonneg (norm_nonneg z) i)
        _ = Q.coeffSupNorm * ∑ i ∈ Finset.range d, ‖z‖ ^ i := (Finset.mul_sum _ _ _).symm
    have hgeom : (‖z‖ - 1) * ∑ i ∈ Finset.range d, ‖z‖ ^ i = ‖z‖ ^ d - 1 := by
      rw [mul_comm]; exact geom_sum_mul ‖z‖ d
    have hmul : (‖z‖ - 1) * ‖z‖ ^ d ≤ Q.coeffSupNorm * (‖z‖ ^ d - 1) := by
      calc (‖z‖ - 1) * ‖z‖ ^ d
          ≤ (‖z‖ - 1) * (Q.coeffSupNorm * ∑ i ∈ Finset.range d, ‖z‖ ^ i) :=
            mul_le_mul_of_nonneg_left hnorm_zd (sub_pos.mpr hz1).le
        _ = Q.coeffSupNorm * ((‖z‖ - 1) * ∑ i ∈ Finset.range d, ‖z‖ ^ i) := by ring
        _ = Q.coeffSupNorm * (‖z‖ ^ d - 1) := by rw [hgeom]
    have hle : (‖z‖ - 1) * ‖z‖ ^ d ≤ Q.coeffSupNorm * ‖z‖ ^ d :=
      hmul.trans (mul_le_mul_of_nonneg_left (by linarith) (Polynomial.coeffSupNorm_nonneg Q))
    linarith [le_of_mul_le_mul_right hle (pow_pos (zero_lt_one.trans hz1) d)]

private lemma exists_maxModulus_root_complex {P : ℝ[X]} (hP : P.Monic) (hd : 1 ≤ P.natDegree) :
    ∃ z : ℂ, (P.map Complex.ofRealHom).IsRoot z ∧
      ∀ w : ℂ, (P.map Complex.ofRealHom).IsRoot w → ‖w‖ ≤ ‖z‖ := by
  let pC := P.map Complex.ofRealHom
  have hpC_mon : pC.Monic := hP.map Complex.ofRealHom
  have hpC_splits : pC.Splits := IsAlgClosed.splits pC
  have hne : pC.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty, ← Multiset.card_pos,
      Polynomial.splits_iff_card_roots.mp hpC_splits, hP.natDegree_map Complex.ofRealHom]
    omega
  obtain ⟨z, hz_mem, hz_max⟩ := Finset.exists_max_image pC.roots.toFinset (fun w : ℂ ↦ ‖w‖) hne
  exact ⟨z, (Polynomial.mem_roots hpC_mon.ne_zero).mp (Multiset.mem_toFinset.mp hz_mem),
    fun w hw ↦ hz_max w (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpC_mon.ne_zero).mpr hw))⟩

/-- **Persistence of nonreal maximum-modulus roots under real polynomial perturbations.**
If a monic real polynomial `P` of degree `d ≥ 2` has every maximum-modulus complex root nonreal,
then there exists `δ > 0` such that every monic real polynomial `Q` of degree `d` with
`(Q - P).coeffSupNorm < δ` also has every maximum-modulus complex root nonreal. -/
theorem exists_ball_forall_maxModulus_root_not_real {P : ℝ[X]} {d : ℕ}
    (hP_mon : P.Monic) (hP_deg : P.natDegree = d) (hd : 2 ≤ d)
    (hnonreal : ∀ z : ℂ, (P.map Complex.ofRealHom).IsRoot z →
      (∀ w : ℂ, (P.map Complex.ofRealHom).IsRoot w → ‖w‖ ≤ ‖z‖) → z.im ≠ 0) :
    ∃ δ > 0, ∀ Q : ℝ[X], Q.Monic → Q.natDegree = d → (Q - P).coeffSupNorm < δ →
      ∀ z : ℂ, (Q.map Complex.ofRealHom).IsRoot z →
        (∀ w : ℂ, (Q.map Complex.ofRealHom).IsRoot w → ‖w‖ ≤ ‖z‖) → z.im ≠ 0 := by
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ (Q : ℝ[X]) (r : ℝ),
      Q.Monic ∧ Q.natDegree = d ∧ (Q - P).coeffSupNorm < 1 / ((n : ℝ) + 1) ∧
      (Q.map Complex.ofRealHom).IsRoot (r : ℂ) ∧
      ∀ w : ℂ, (Q.map Complex.ofRealHom).IsRoot w → ‖w‖ ≤ |r| := fun n ↦ by
    obtain ⟨Q, hQm, hQd, hQdist, z, hz_root, hz_max, hz_im⟩ :=
      hno (1 / ((n : ℝ) + 1)) (by positivity)
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz_im)
    refine ⟨Q, z.re, hQm, hQd, hQdist, hz_eq ▸ hz_root, fun w hw ↦ ?_⟩
    have := hz_max w hw; rwa [hz_eq, Complex.norm_real, Real.norm_eq_abs] at this
  choose Q r hQm hQd hQdist hr_root hr_max using hseq
  let R : ℝ := 2 + P.coeffSupNorm
  have hr_mem : ∀ n : ℕ, r n ∈ Set.Icc (-R) R := fun n ↦ by
    have hQnorm : (Q n).coeffSupNorm ≤ P.coeffSupNorm + 1 :=
      Polynomial.coeffSupNorm_le_iff.mpr fun i ↦ by
        have htri : (Q n).coeff i = P.coeff i + (Q n - P).coeff i := by simp
        rw [htri]
        have h2 : ‖(Q n - P).coeff i‖ ≤ 1 :=
          ((Polynomial.norm_coeff_le_coeffSupNorm _ i).trans (hQdist n).le).trans
            (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
        exact (norm_add_le _ _).trans (by linarith [Polynomial.norm_coeff_le_coeffSupNorm P i])
    have hrb := norm_root_le_one_add_coeffSupNorm (hQm n) (hr_root n)
    rw [Complex.norm_real, Real.norm_eq_abs] at hrb
    exact abs_le.mp (by linarith)
  obtain ⟨r₀, -, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hr_mem
  have hQdist_lim : Filter.Tendsto (fun n ↦ (Q (φ n) - P).coeffSupNorm) Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ Polynomial.coeffSupNorm_nonneg _) (fun n ↦ (hQdist (φ n)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
  have hr₀_root : (P.map Complex.ofRealHom).IsRoot (r₀ : ℂ) := by
    have hP_lim : Filter.Tendsto (fun n ↦ (P.map Complex.ofRealHom).eval (r (φ n) : ℂ))
        Filter.atTop (nhds ((P.map Complex.ofRealHom).eval (r₀ : ℂ))) :=
      (P.map Complex.ofRealHom).continuous.continuousAt.tendsto.comp
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hφ_lim)
    have hP_zero : Filter.Tendsto (fun n ↦ (P.map Complex.ofRealHom).eval (r (φ n) : ℂ))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using (hQdist_lim.const_mul (((d + 1 : ℕ) : ℝ))).mul_const ((max 1 R) ^ d))
      have h0 : ((Q (φ n)).map Complex.ofRealHom).eval (r (φ n) : ℂ) = 0 := hr_root (φ n)
      have hsub := norm_eval_complex_sub_le hP_deg.le (hQd (φ n)).le (r (φ n) : ℂ)
      rw [h0, zero_sub, norm_neg] at hsub
      have hmax_le : max 1 ‖(r (φ n) : ℂ)‖ ≤ max 1 R := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact max_le_max_left 1 (abs_le.mpr (hr_mem (φ n)))
      have hmul_le : ((d + 1 : ℕ) : ℝ) * (Q (φ n) - P).coeffSupNorm *
            (max 1 ‖(r (φ n) : ℂ)‖) ^ d ≤
          ((d + 1 : ℕ) : ℝ) * (Q (φ n) - P).coeffSupNorm * (max 1 R) ^ d :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hmax_le d)
          (mul_nonneg (Nat.cast_nonneg _) (Polynomial.coeffSupNorm_nonneg _))
      exact hsub.trans (by simpa [Nat.cast_add, Nat.cast_one] using hmul_le)
    exact tendsto_nhds_unique hP_lim hP_zero
  obtain ⟨w₀, hw₀_root, hw₀_max⟩ := exists_maxModulus_root_complex hP_mon (by omega)
  have hr₀_lt : |r₀| < ‖w₀‖ := by
    refine lt_of_le_of_ne
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using hw₀_max (r₀ : ℂ) hr₀_root) fun heq ↦ ?_
    exact hnonreal (r₀ : ℂ) hr₀_root (fun w hw ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, heq]; exact hw₀_max w hw) (by simp)
  have hQw₀_zero : Filter.Tendsto (fun n ↦ ‖((Q (φ n)).map Complex.ofRealHom).eval w₀‖)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        simpa [hw₀_root.eq_zero] using norm_eval_complex_sub_le hP_deg.le (hQd (φ n)).le w₀)
      (by simpa using (hQdist_lim.const_mul ((d + 1 : ℕ) : ℝ)).mul_const ((max 1 ‖w₀‖) ^ d))
  have hgap_lim : Filter.Tendsto (fun n ↦ (‖w₀‖ - |r (φ n)|) ^ d)
      Filter.atTop (nhds ((‖w₀‖ - |r₀|) ^ d)) :=
    (tendsto_const_nhds.sub (continuous_abs.continuousAt.tendsto.comp hφ_lim)).pow d
  have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih => simp [ih]
  have hge_ev : ∀ᶠ n in Filter.atTop,
      (‖w₀‖ - |r (φ n)|) ^ d ≤ ‖((Q (φ n)).map Complex.ofRealHom).eval w₀‖ := by
    filter_upwards [(continuous_abs.continuousAt.tendsto.comp hφ_lim).eventually
      (Iio_mem_nhds hr₀_lt)] with n hn
    let qC := (Q (φ n)).map Complex.ofRealHom
    have hqC_mon : qC.Monic := (hQm (φ n)).map Complex.ofRealHom
    have hqC_splits : qC.Splits := IsAlgClosed.splits qC
    have hqC_card : qC.roots.card = d := by
      rw [Polynomial.splits_iff_card_roots.mp hqC_splits,
        (hQm (φ n)).natDegree_map Complex.ofRealHom, hQd (φ n)]
    have hev : qC.eval w₀ = (qC.roots.map fun α ↦ w₀ - α).prod := by
      conv_lhs => rw [show qC = (qC.roots.map fun α ↦ X - C α).prod by
        simpa [hqC_mon.leadingCoeff] using hqC_splits.eq_prod_roots]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun α _ ↦ by simp
    rw [hev, hnorm_mprod, Multiset.map_map, ← hqC_card]
    have hge : ∀ s : Multiset ℂ, (∀ α ∈ s, ‖w₀‖ - |r (φ n)| ≤ ‖w₀ - α‖) →
        (‖w₀‖ - |r (φ n)|) ^ s.card ≤ (s.map fun α ↦ ‖w₀ - α‖).prod := fun s ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x s ih =>
        intro hs
        rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
        exact mul_le_mul (hs x (Multiset.mem_cons_self x s))
          (ih fun α hα ↦ hs α (Multiset.mem_cons_of_mem hα))
          (pow_nonneg (by have : |r (φ n)| < ‖w₀‖ := hn; linarith) _) (norm_nonneg _)
    exact hge qC.roots fun α hα ↦ by
      have hα_le := hr_max (φ n) α ((Polynomial.mem_roots hqC_mon.ne_zero).mp hα)
      linarith [norm_sub_norm_le w₀ α]
  exact (pow_pos (sub_pos.mpr hr₀_lt) d).not_ge (le_of_tendsto_of_tendsto hgap_lim hQw₀_zero hge_ev)

/-- If a monic real polynomial `Q` of degree `≥ 1` has every maximum-modulus complex root nonreal,
then it has at least two distinct complex roots `z` and `star z` of maximum modulus. -/
theorem exists_two_maxModulus_roots_of_forall_im_ne_zero {Q : ℝ[X]}
    (hQ_mon : Q.Monic) (hd : 1 ≤ Q.natDegree)
    (hnonreal : ∀ z : ℂ, (Q.map Complex.ofRealHom).IsRoot z →
      (∀ w : ℂ, (Q.map Complex.ofRealHom).IsRoot w → ‖w‖ ≤ ‖z‖) → z.im ≠ 0) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧
      (Q.map Complex.ofRealHom).IsRoot z₁ ∧ (Q.map Complex.ofRealHom).IsRoot z₂ ∧
      ‖z₁‖ = ‖z₂‖ ∧ ∀ w : ℂ, (Q.map Complex.ofRealHom).IsRoot w → ‖w‖ ≤ ‖z₁‖ := by
  obtain ⟨z, hz_root, hz_max⟩ := exists_maxModulus_root_complex hQ_mon hd
  have hzim : z.im ≠ 0 := hnonreal z hz_root hz_max
  have hne : z ≠ star z := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at him
    exact hzim (by linarith)
  have hstar_root : (Q.map Complex.ofRealHom).IsRoot (star z) := by
    rw [Polynomial.IsRoot.def, Complex.star_def]
    have hof : Complex.ofRealHom = algebraMap ℝ ℂ := rfl
    have h1 : (Q.map Complex.ofRealHom).eval (starRingEnd ℂ z) =
        starRingEnd ℂ ((Q.map Complex.ofRealHom).eval z) := by
      rw [hof]
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using Polynomial.aeval_conj Q z
    rw [h1, hz_root.eq_zero, map_zero]
  exact ⟨z, star z, hne, hz_root, hstar_root, (norm_star z).symm, hz_max⟩

end NonrealMaxModulus

end Polynomial

/-! ### 6. Transcendental Positive Real Rotations Avoiding `π ℤ` -/

namespace Real

/-- There exists a positive real number `ξ > 0` such that no nonzero integer-coefficient polynomial
`∑ i : Fin d, c i * ξ ^ (i + 1)` without constant term is an integer multiple of `π`. -/
theorem exists_pos_transcendental_over_rat_pi :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ (d : ℕ) (c : Fin d → ℤ) (k : ℤ),
      (∃ i, c i ≠ 0) → ∑ i : Fin d, (c i : ℝ) * ξ ^ (i.1 + 1) ≠ (k : ℝ) * Real.pi := by
  let P : (Σ d : ℕ, (Fin d → ℤ) × ℤ) → ℝ[X] := fun ⟨d, c, k⟩ ↦
    (∑ i : Fin d, C (c i : ℝ) * X ^ (i.1 + 1)) - C ((k : ℝ) * Real.pi)
  let bad : Set ℝ :=
    ⋃ t : {t : Σ d : ℕ, (Fin d → ℤ) × ℤ // ∃ i, t.2.1 i ≠ 0}, {x : ℝ | (P t.1).eval x = 0}
  have hP_ne : ∀ t : {t : Σ d : ℕ, (Fin d → ℤ) × ℤ // ∃ i, t.2.1 i ≠ 0}, P t.1 ≠ 0 := by
    rintro ⟨⟨d, c, k⟩, ⟨i₀, hi₀⟩⟩ h0
    have hcoeff : (P ⟨d, c, k⟩).coeff (i₀.1 + 1) = (c i₀ : ℝ) := by
      rw [show (P ⟨d, c, k⟩).coeff (i₀.1 + 1) =
        (∑ i : Fin d, (C (c i : ℝ) * X ^ (i.1 + 1)).coeff (i₀.1 + 1)) -
          (C ((k : ℝ) * Real.pi)).coeff (i₀.1 + 1) by simp [P]]
      rw [Polynomial.coeff_C, ite_eq_right (Nat.succ_ne_zero _), sub_zero, Finset.sum_eq_single i₀]
      · simp
      · intro j _ hji
        have hne : i₀.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
        simp [Polynomial.coeff_X_pow, hne]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact hi₀ (Int.cast_eq_zero.mp hcoeff.symm)
  have hbad_cnt : bad.Countable := Set.countable_iUnion fun t ↦
    ((P t.1).roots.toFinset.finite_toSet.subset fun x hx ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hP_ne t)).mpr hx)).countable
  have hIoi_uncnt : ¬ (Set.Ioi (0 : ℝ)).Countable := fun hcnt ↦
    Cardinal.aleph0_lt_continuum.not_ge <| by
      rw [← Cardinal.mk_Ioi_real 0]; exact Cardinal.le_aleph0_iff_set_countable.mpr hcnt
  have hdiff_ne : (Set.Ioi (0 : ℝ) \ bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hIoi_uncnt (hbad_cnt.mono hemp)
  obtain ⟨ξ, hξ_pos, hξ_nbad⟩ := hdiff_ne
  refine ⟨ξ, hξ_pos, fun d c k hc heq ↦ hξ_nbad (Set.mem_iUnion.mpr ⟨⟨⟨d, c, k⟩, hc⟩, ?_⟩)⟩
  simp only [Set.mem_ofPred_eq, P, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
  have hev : Polynomial.eval ξ (∑ i : Fin d, C (c i : ℝ) * X ^ (i.1 + 1)) =
      ∑ i : Fin d, (c i : ℝ) * ξ ^ (i.1 + 1) := by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp
  rw [hev]
  exact heq

end Real

namespace Complex

/-- For any `ξ` avoiding integer multiples of `π` on nonzero integer polynomials without constant
term, any phase `θ = ∑ i : Fin s, ε i * ξ ^ (i + 1)` with odd `∑ i, (ε i).natAbs` yields a
nonreal unit complex number `Complex.exp (Complex.I * θ)`. -/
theorem exp_I_sum_im_ne_zero_of_transcendental {ξ : ℝ}
    (hξ : ∀ (d : ℕ) (c : Fin d → ℤ) (k : ℤ),
      (∃ i, c i ≠ 0) → ∑ i : Fin d, (c i : ℝ) * ξ ^ (i.1 + 1) ≠ (k : ℝ) * Real.pi)
    {s : ℕ} {ε : Fin s → ℤ} (hodd : Odd (∑ i : Fin s, (ε i).natAbs)) :
    (Complex.exp (Complex.I * ↑(∑ i : Fin s, (ε i : ℝ) * ξ ^ (i.1 + 1)))).im ≠ 0 := by
  have hne : ∃ i : Fin s, ε i ≠ 0 := by
    by_contra hall; push Not at hall
    rw [Finset.sum_eq_zero fun i _ ↦ by simp [hall i]] at hodd
    exact Nat.not_odd_zero hodd
  set θ : ℝ := ∑ i : Fin s, (ε i : ℝ) * ξ ^ (i.1 + 1)
  have him : (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im,
      Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im]
    ring
  rw [him, ne_eq, Real.sin_eq_zero_iff]
  rintro ⟨k, hk⟩
  exact hξ s ε k hne hk.symm

end Complex

/-! ### 7. Nontrivial Concrete Witnesses -/

section Witnesses

/-- Concrete positive witness for `Polynomial.exists_ball_forall_maxModulus_root_not_real`:
`X ^ 2 + 1 : ℝ[X]` is monic of degree `2` and all of its complex roots (`± I`) are nonreal. -/
theorem Polynomial.exists_ball_forall_maxModulus_root_not_real_witness :
    ∃ δ > 0, ∀ Q : ℝ[X], Q.Monic → Q.natDegree = 2 →
      (Q - (X ^ 2 + 1 : ℝ[X])).coeffSupNorm < δ →
      ∀ z : ℂ, (Q.map Complex.ofRealHom).IsRoot z →
        (∀ w : ℂ, (Q.map Complex.ofRealHom).IsRoot w → ‖w‖ ≤ ‖z‖) → z.im ≠ 0 := by
  refine Polynomial.exists_ball_forall_maxModulus_root_not_real
    (P := X ^ 2 + 1) (d := 2) ?_ ?_ le_rfl fun z hz _ him ↦ ?_
  · simpa [Polynomial.C_1] using Polynomial.monic_X_pow_add_C (1 : ℝ) (by norm_num : 2 ≠ 0)
  · simp
  · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [Polynomial.IsRoot.def, hz_eq] at hz
    have hre : (z.re : ℝ) ^ 2 + 1 = 0 := by simpa [sq] using congrArg Complex.re hz
    nlinarith [sq_nonneg z.re]

/-- Concrete negative witness showing the nonreal maximum-modulus hypothesis is non-vacuous:
`X ^ 2 - 1 : ℝ[X]` is monic of degree `2` with real maximum-modulus root `1`. -/
theorem Polynomial.maxModulus_root_real_witness :
    ((X ^ 2 - 1 : ℝ[X]).map Complex.ofRealHom).IsRoot (1 : ℂ) ∧
      (∀ w : ℂ, ((X ^ 2 - 1 : ℝ[X]).map Complex.ofRealHom).IsRoot w → ‖w‖ ≤ ‖(1 : ℂ)‖) ∧
      (1 : ℂ).im = 0 := by
  refine ⟨by simp, fun w hw ↦ ?_, by simp⟩
  have hsq : w ^ 2 = 1 := sub_eq_zero.mp (by simpa [Polynomial.IsRoot.def] using hw)
  have hnorm_sq : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, hsq, norm_one]
  rw [norm_one]; nlinarith [norm_nonneg w]

/-- Concrete `2`-adic witness for `Matrix.minOffDiagSep`: `![0, 1]` over `ℚ_[2]` has off-diagonal
separation `1`. -/
theorem Matrix.minOffDiagSep_padic_witness :
    Matrix.minOffDiagSep (![0, 1] : Fin 2 → ℚ_[2]) = 1 := by
  refine le_antisymm
    (by simpa using Matrix.minOffDiagSep_le (![0, 1] : Fin 2 → ℚ_[2]) (i := 0) (j := 1) (by decide))
    ((Matrix.le_minOffDiagSep_iff _).mpr fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)

end Witnesses

end
