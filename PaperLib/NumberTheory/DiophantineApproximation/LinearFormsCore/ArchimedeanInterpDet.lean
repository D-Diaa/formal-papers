module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Complex.Schwarz

/-!
# General Archimedean Interpolation-Determinant Minorants

This module develops general archimedean upper bounds (minorants) for complex analytic
interpolation determinants $\det_{i, j} \varphi_i(z_j)$, together with Hadamard determinant bounds,
perturbation estimates, Vandermonde/falling-factorial column reductions, and exponential-polynomial
specializations, proved under standard Lean axioms.

## Main results

* `PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore.norm_det_le_prod_row_l2`:
  Hadamard's inequality $\lVert \det A \rVert \le \prod_i \lVert A_i \rVert_2$ for complex square
  matrices, with column and sup-norm corollaries (`norm_det_le_prod_col_l2`,
  `norm_det_le_factorial_prod_sup`, `norm_det_le_sqrt_pow_prod_sup`).
* `PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore.norm_det_add_sub_det_le`:
  explicit determinant perturbation estimate for $\lVert \det(A + E) - \det A \rVert$.
* `PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore.det_eval_monic_eq_vandermonde` and
  `det_descPochhammer_eval_eq_vandermonde`: Vandermonde and falling-factorial reduction identities.
* `choose_two_le_analyticOrderAt_det`:
  univariate analytic determinant vanishing order $\binom{N}{2} \le \mathrm{ord}_0
  \det(\varphi_i(\zeta z_j))$.
* `PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore.norm_det_analytic_le_schwarz` and
  `norm_det_analytic_le_schwarz_hadamard`: Laurent's archimedean Schwarz minorant for analytic
  interpolation determinants on disks.
* `norm_det_analytic_perturbation_le`, `norm_det_analytic_shift_sub_le`, and
  `norm_det_exp_poly_minorant`: shifted-node perturbation minorants and exponential-polynomial
  specializations.

## References

* Michel Laurent, *Sur quelques résultats récents de transcendance*, Astérisque 198–200 (1991),
  209–230.
* Michel Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren math.
  Wiss. 326, Springer, 2000, Chapter 7.
-/

public section

namespace PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore

open Matrix Polynomial Metric

/-! ### Hadamard, Factorial, and Perturbation Determinant Bounds -/

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    ∏ i ∈ s, f i ^ p = (∏ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    rw [Real.mul_rpow (hf x (Finset.mem_insert_self x s))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma norm_det_le_prod_row_l2_of_pos {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℂ)
    (hrow : ∀ i : Fin N, 0 < ∑ j : Fin N, ‖A i j‖ ^ 2) :
    ‖A.det‖ ≤ ∏ i : Fin N, √(∑ j : Fin N, ‖A i j‖ ^ 2) := by
  open scoped ComplexOrder in
  let d : Fin N → ℝ := fun i ↦ √(∑ j : Fin N, ‖A i j‖ ^ 2)
  have hd_pos : ∀ i, 0 < d i := fun i ↦ Real.sqrt_pos.mpr (hrow i)
  let U : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ A i j / (d i : ℂ)
  have hA_eq : A = Matrix.of (fun i j ↦ (d i : ℂ) * U i j) := by
    ext i j
    simp only [Matrix.of_apply, U]
    have hne : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd_pos i).ne'
    rw [mul_div_cancel₀ _ hne]
  have hdetA : A.det = (∏ i : Fin N, (d i : ℂ)) * U.det := by
    rw [hA_eq, Matrix.det_mul_column]
  have hnorm_detA : ‖A.det‖ = (∏ i : Fin N, d i) * ‖U.det‖ := by
    rw [hdetA, norm_mul, Complex.norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hd_pos i).le]
  let G : Matrix (Fin N) (Fin N) ℂ := U * Uᴴ
  have hG_psd : G.PosSemidef := by
    simpa [G, Matrix.conjTranspose_conjTranspose] using
      (Matrix.PosSemidef.one (n := Fin N) (R := ℂ)).conjTranspose_mul_mul_same Uᴴ
  have hG_herm : G.IsHermitian := hG_psd.isHermitian
  have hG_diag : ∀ i : Fin N, G i i = 1 := fun i ↦ by
    simp only [G, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, U,
      Matrix.of_apply]
    have hmul : ∀ j : Fin N,
        (A i j / (d i : ℂ)) * starRingEnd ℂ (A i j / (d i : ℂ)) =
          ((‖A i j‖ ^ 2 : ℝ) : ℂ) / ((d i ^ 2 : ℝ) : ℂ) := fun j ↦ by
      rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast
      ring
    simp_rw [hmul, ← Finset.sum_div]
    have hsq : d i ^ 2 = ∑ j : Fin N, ‖A i j‖ ^ 2 := Real.sq_sqrt (hrow i).le
    rw [← Complex.ofReal_sum, hsq]
    have hne : ((∑ j : Fin N, ‖A i j‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hrow i).ne'
    exact div_self hne
  have hG_trace : G.trace = (N : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, hG_diag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one]
  have hsum_eig : ∑ i : Fin N, hG_herm.eigenvalues i = (N : ℝ) := by
    have htr := hG_herm.trace_eq_sum_eigenvalues
    rw [hG_trace] at htr
    have hre := congr_arg Complex.re htr
    simpa using hre.symm
  have hG_det : G.det = ((‖U.det‖ ^ 2 : ℝ) : ℂ) := by
    simp only [G, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hprod_eig : ∏ i : Fin N, hG_herm.eigenvalues i = ‖U.det‖ ^ 2 := by
    have hdt := hG_herm.det_eq_prod_eigenvalues
    rw [hG_det] at hdt
    change ((‖U.det‖ ^ 2 : ℝ) : ℂ) = ∏ i : Fin N, ((hG_herm.eigenvalues i : ℝ) : ℂ) at hdt
    rw [← Complex.ofReal_prod] at hdt
    exact (Complex.ofReal_injective hdt).symm
  have hw_sum : ∑ _i : Fin N, (1 / (N : ℝ)) = 1 := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [Finset.sum_const, hN0]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin N ↦ (1 / (N : ℝ))) hG_herm.eigenvalues
    (fun _ _ ↦ by positivity) hw_sum (fun i _ ↦ hG_psd.eigenvalues_nonneg i)
  have harith : (∑ i : Fin N, (1 / (N : ℝ)) * hG_herm.eigenvalues i) = 1 := by
    rw [← Finset.mul_sum, hsum_eig]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    exact one_div_mul_cancel hN0
  rw [harith] at hamgm
  have hgeom_eq : ∏ i : Fin N, hG_herm.eigenvalues i ^ (1 / (N : ℝ)) =
      (∏ i : Fin N, hG_herm.eigenvalues i) ^ (1 / (N : ℝ)) :=
    finset_prod_rpow_of_nonneg Finset.univ hG_herm.eigenvalues
      (fun i _ ↦ hG_psd.eigenvalues_nonneg i) (1 / (N : ℝ))
  rw [hgeom_eq, hprod_eig] at hamgm
  have hU_sq_le : ‖U.det‖ ^ 2 ≤ 1 := by
    have hle : (‖U.det‖ ^ 2) ^ ((1 / (N : ℝ)) * (N : ℝ)) ≤ (1 : ℝ) ^ (N : ℝ) := by
      rw [Real.rpow_mul (sq_nonneg _)]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (sq_nonneg _) _) hamgm (Nat.cast_nonneg N)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [one_div_mul_cancel hN0, Real.rpow_one, Real.one_rpow] at hle
    exact hle
  have hU_le : ‖U.det‖ ≤ 1 := by nlinarith [norm_nonneg U.det]
  rw [hnorm_detA]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun i _ ↦ (hd_pos i).le) hU_le

/-- **Hadamard's inequality (row $L^2$ form)**: for every complex matrix
$A \in M_N(\mathbb{C})$,
$$\lVert \det A \rVert \le \prod_{i=1}^N \sqrt{\sum_{j=1}^N \lVert A_{i, j} \rVert^2}.$$ -/
theorem norm_det_le_prod_row_l2 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖A.det‖ ≤ ∏ i : Fin N, √(∑ j : Fin N, ‖A i j‖ ^ 2) := by
  by_cases hN : N = 0
  · subst hN
    simp
  · by_cases hrow : ∃ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 = 0
    · obtain ⟨i₀, hi₀⟩ := hrow
      have hzero : ∀ j : Fin N, A i₀ j = 0 := fun j ↦ by
        have hle : ‖A i₀ j‖ ^ 2 ≤ ∑ k : Fin N, ‖A i₀ k‖ ^ 2 :=
          Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖A i₀ k‖) (Finset.mem_univ j)
        rw [hi₀] at hle
        have hsq0 : ‖A i₀ j‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      rw [Matrix.det_eq_zero_of_row_eq_zero i₀ hzero, norm_zero]
      exact Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _
    · push Not at hrow
      have hpos : ∀ i : Fin N, 0 < ∑ j : Fin N, ‖A i j‖ ^ 2 := fun i ↦
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Ne.symm (hrow i))
      exact norm_det_le_prod_row_l2_of_pos (Nat.pos_of_ne_zero hN) A hpos

/-- **Hadamard's inequality (column $L^2$ form)**: for every complex matrix
$A \in M_N(\mathbb{C})$,
$$\lVert \det A \rVert \le \prod_{j=1}^N \sqrt{\sum_{i=1}^N \lVert A_{i, j} \rVert^2}.$$ -/
theorem norm_det_le_prod_col_l2 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖A.det‖ ≤ ∏ j : Fin N, √(∑ i : Fin N, ‖A i j‖ ^ 2) := by
  simpa [Matrix.det_transpose] using norm_det_le_prod_row_l2 Aᵀ

/-- **Factorial determinant bound** from rowwise supremum bounds: if
$\lVert A_{i, j} \rVert \le M_i$ for all $i, j$, then
$\lVert \det A \rVert \le N! \prod_{i=1}^N M_i$. -/
theorem norm_det_le_factorial_prod_sup {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (M_row : Fin N → ℝ) (hM : ∀ i j, ‖A i j‖ ≤ M_row i) :
    ‖A.det‖ ≤ (N.factorial : ℝ) * ∏ i : Fin N, M_row i := by
  rw [Matrix.det_apply]
  calc ‖∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • ∏ j : Fin N, A (σ j) j‖
      ≤ ∑ σ : Equiv.Perm (Fin N), ‖Equiv.Perm.sign σ • ∏ j : Fin N, A (σ j) j‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), ∏ i : Fin N, M_row i := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul, norm_mul, Complex.norm_intCast]
        have hsign : (|(Equiv.Perm.sign σ : ℤ)| : ℝ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, norm_prod]
        calc ∏ j : Fin N, ‖A (σ j) j‖
            ≤ ∏ j : Fin N, M_row (σ j) :=
              Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) (fun j _ ↦ hM (σ j) j)
          _ = ∏ i : Fin N, M_row i :=
              Equiv.prod_comp σ M_row
    _ = (N.factorial : ℝ) * ∏ i : Fin N, M_row i := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]

/-- **Hadamard sup-norm determinant bound**: if $\lVert A_{i, j} \rVert \le M_i$ for all
$i, j$, then $\lVert \det A \rVert \le (\sqrt{N})^N \prod_{i=1}^N M_i$. -/
theorem norm_det_le_sqrt_pow_prod_sup {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (M_row : Fin N → ℝ) (hM : ∀ i j, ‖A i j‖ ≤ M_row i) :
    ‖A.det‖ ≤ (Real.sqrt N) ^ N * ∏ i : Fin N, M_row i := by
  have hM_nonneg : ∀ i : Fin N, 0 ≤ M_row i := fun i ↦
    (norm_nonneg (A i i)).trans (hM i i)
  calc ‖A.det‖
      ≤ ∏ i : Fin N, √(∑ j : Fin N, ‖A i j‖ ^ 2) := norm_det_le_prod_row_l2 A
    _ ≤ ∏ i : Fin N, (Real.sqrt N * M_row i) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun i _ ↦ ?_
        have hsum : ∑ j : Fin N, ‖A i j‖ ^ 2 ≤ (N : ℝ) * M_row i ^ 2 := by
          calc ∑ j : Fin N, ‖A i j‖ ^ 2
              ≤ ∑ _j : Fin N, M_row i ^ 2 :=
                Finset.sum_le_sum fun j _ ↦
                  pow_le_pow_left₀ (norm_nonneg _) (hM i j) 2
            _ = (N : ℝ) * M_row i ^ 2 := by simp
        calc √(∑ j : Fin N, ‖A i j‖ ^ 2)
            ≤ √((N : ℝ) * M_row i ^ 2) := Real.sqrt_le_sqrt hsum
          _ = Real.sqrt N * M_row i := by
              rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (hM_nonneg i)]
    _ = (Real.sqrt N) ^ N * ∏ i : Fin N, M_row i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

private lemma norm_prod_add_sub_prod_le {ι : Type*} (s : Finset ι)
    (a e : ι → ℂ) (m ε : ι → ℝ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ m i) (he : ∀ i ∈ s, ‖e i‖ ≤ ε i) :
    ‖∏ i ∈ s, (a i + e i) - ∏ i ∈ s, a i‖ ≤
      ∏ i ∈ s, (m i + ε i) - ∏ i ∈ s, m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.prod_insert hx, Finset.prod_insert hx]
    have hax : ‖a x‖ ≤ m x := ha x (Finset.mem_insert_self x s)
    have hex : ‖e x‖ ≤ ε x := he x (Finset.mem_insert_self x s)
    have hmx : 0 ≤ m x := (norm_nonneg (a x)).trans hax
    have hεx : 0 ≤ ε x := (norm_nonneg (e x)).trans hex
    have ih' := ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ he i (Finset.mem_insert_of_mem hi))
    have hprod_ae : ‖∏ i ∈ s, (a i + e i)‖ ≤ ∏ i ∈ s, (m i + ε i) := by
      rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i hi ↦ ?_
      exact (norm_add_le _ _).trans (add_le_add (ha i (Finset.mem_insert_of_mem hi))
        (he i (Finset.mem_insert_of_mem hi)))
    have hdecomp : (a x + e x) * ∏ i ∈ s, (a i + e i) - a x * ∏ i ∈ s, a i =
        a x * (∏ i ∈ s, (a i + e i) - ∏ i ∈ s, a i) +
          e x * ∏ i ∈ s, (a i + e i) := by ring
    rw [hdecomp]
    calc ‖a x * (∏ i ∈ s, (a i + e i) - ∏ i ∈ s, a i) + e x * ∏ i ∈ s, (a i + e i)‖
        ≤ ‖a x‖ * ‖∏ i ∈ s, (a i + e i) - ∏ i ∈ s, a i‖ +
            ‖e x‖ * ‖∏ i ∈ s, (a i + e i)‖ := by
          calc ‖a x * (∏ i ∈ s, (a i + e i) - ∏ i ∈ s, a i) + e x * ∏ i ∈ s, (a i + e i)‖
              ≤ ‖a x * (∏ i ∈ s, (a i + e i) - ∏ i ∈ s, a i)‖ +
                  ‖e x * ∏ i ∈ s, (a i + e i)‖ := norm_add_le _ _
            _ = ‖a x‖ * ‖∏ i ∈ s, (a i + e i) - ∏ i ∈ s, a i‖ +
                  ‖e x‖ * ‖∏ i ∈ s, (a i + e i)‖ := by rw [norm_mul, norm_mul]
      _ ≤ m x * (∏ i ∈ s, (m i + ε i) - ∏ i ∈ s, m i) +
            ε x * ∏ i ∈ s, (m i + ε i) :=
          add_le_add
            (mul_le_mul hax ih' (norm_nonneg _) hmx)
            (mul_le_mul hex hprod_ae (norm_nonneg _) hεx)
      _ = (m x + ε x) * ∏ i ∈ s, (m i + ε i) - m x * ∏ i ∈ s, m i := by ring

/-- **Matrix perturbation determinant bound**: for $A, E \in M_N(\mathbb{C})$ with rowwise
bounds $\lVert A_{i, j} \rVert \le M_i$ and $\lVert E_{i, j} \rVert \le \varepsilon_i$,
$$\lVert \det(A + E) - \det A \rVert \le
  N! \left(\prod_{i=1}^N (M_i + \varepsilon_i) - \prod_{i=1}^N M_i\right).$$ -/
theorem norm_det_add_sub_det_le {N : ℕ} (A E : Matrix (Fin N) (Fin N) ℂ)
    (M_row ε_row : Fin N → ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ M_row i) (hE : ∀ i j, ‖E i j‖ ≤ ε_row i) :
    ‖(A + E).det - A.det‖ ≤
      (N.factorial : ℝ) * ((∏ i : Fin N, (M_row i + ε_row i)) - ∏ i : Fin N, M_row i) := by
  rw [Matrix.det_apply (A + E), Matrix.det_apply A, ← Finset.sum_sub_distrib]
  calc ‖∑ σ : Equiv.Perm (Fin N),
        (Equiv.Perm.sign σ • ∏ j : Fin N, (A + E) (σ j) j -
          Equiv.Perm.sign σ • ∏ j : Fin N, A (σ j) j)‖
      ≤ ∑ σ : Equiv.Perm (Fin N),
          ‖Equiv.Perm.sign σ • (∏ j : Fin N, (A (σ j) j + E (σ j) j) -
            ∏ j : Fin N, A (σ j) j)‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp only [Matrix.add_apply, smul_sub]
    _ ≤ ∑ _σ : Equiv.Perm (Fin N),
          ((∏ i : Fin N, (M_row i + ε_row i)) - ∏ i : Fin N, M_row i) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul, norm_mul, Complex.norm_intCast]
        have hsign : (|(Equiv.Perm.sign σ : ℤ)| : ℝ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        have hbound := norm_prod_add_sub_prod_le Finset.univ
          (fun j ↦ A (σ j) j) (fun j ↦ E (σ j) j) (fun j ↦ M_row (σ j)) (fun j ↦ ε_row (σ j))
          (fun j _ ↦ hA (σ j) j) (fun j _ ↦ hE (σ j) j)
        rwa [Equiv.prod_comp σ (fun i ↦ M_row i + ε_row i), Equiv.prod_comp σ M_row] at hbound
    _ = (N.factorial : ℝ) * ((∏ i : Fin N, (M_row i + ε_row i)) - ∏ i : Fin N, M_row i) := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin, mul_sub]

/-! ### Vandermonde and Falling-Factorial Reductions -/

/-- **Polynomial coefficient factorization of evaluation matrices**: if $\deg P_i < N$ for each
$i < N$, then $(P_i(z_j))_{i, j} = (\mathrm{coeff}_k(P_i))_{i, k} \cdot V(z)^T$, so
$$\det_{i, j}\bigl(P_i(z_j)\bigr) = \det_{i, k}\bigl(\mathrm{coeff}_k(P_i)\bigr) \cdot
  \det V(z).$$ -/
theorem det_eval_eq_det_coeff_mul_vandermonde {K : Type*} [CommRing K] {N : ℕ}
    (P : Fin N → K[X]) (hdeg : ∀ i, (P i).natDegree < N) (z : Fin N → K) :
    (Matrix.of fun i j : Fin N ↦ (P i).eval (z j)).det =
      (Matrix.of fun i k : Fin N ↦ (P i).coeff k).det * (Matrix.vandermonde z).det := by
  let C : Matrix (Fin N) (Fin N) K := Matrix.of fun i k ↦ (P i).coeff k
  have hmul : Matrix.of (fun i j : Fin N ↦ (P i).eval (z j)) = C * (Matrix.vandermonde z)ᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
      C]
    rw [Polynomial.eval_eq_sum_range' (hdeg i), ← Fin.sum_univ_eq_sum_range]
  rw [hmul, Matrix.det_mul, Matrix.det_transpose]

/-- **Monic triangular basis invariance for Vandermonde determinants**: for any family of
polynomials $P_0, \dots, P_{N-1} \in K[X]$ with $\deg P_i \le i$ and $[X^i] P_i = 1$,
$$\det_{i, j}\bigl(P_i(z_j)\bigr) = \prod_{0 \le i < j < N} (z_j - z_i).$$ -/
theorem det_eval_monic_eq_vandermonde {K : Type*} [CommRing K] {N : ℕ}
    (P : Fin N → K[X]) (hdeg : ∀ i : Fin N, (P i).natDegree ≤ i)
    (hcoeff : ∀ i : Fin N, (P i).coeff i = 1) (z : Fin N → K) :
    (Matrix.of fun i j : Fin N ↦ (P i).eval (z j)).det =
      ∏ i : Fin N, ∏ j > i, (z j - z i) := by
  let C : Matrix (Fin N) (Fin N) K := Matrix.of fun i k ↦ (P i).coeff k
  have hdeg_lt : ∀ i : Fin N, (P i).natDegree < N := fun i ↦
    lt_of_le_of_lt (hdeg i) i.isLt
  have htri : C.IsLowerTriangular := fun i k hik ↦ by
    simp only [C, Matrix.of_apply]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg i) hik)
  have hC_det : C.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular C htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    exact hcoeff i
  rw [det_eval_eq_det_coeff_mul_vandermonde P hdeg_lt z]
  change C.det * (Matrix.vandermonde z).det = _
  rw [hC_det, one_mul, Matrix.det_vandermonde]

/-- **Falling-factorial Vandermonde reduction**: evaluating the descending Pochhammer polynomials
$(X)_i = X(X-1)\cdots(X-i+1)$ at $z_0, \dots, z_{N-1}$ yields the Vandermonde determinant. -/
theorem det_descPochhammer_eval_eq_vandermonde {K : Type*} [CommRing K] [Nontrivial K]
    [NoZeroDivisors K] {N : ℕ} (z : Fin N → K) :
    (Matrix.of fun i j : Fin N ↦ (descPochhammer K (i : ℕ)).eval (z j)).det =
      ∏ i : Fin N, ∏ j > i, (z j - z i) := by
  refine det_eval_monic_eq_vandermonde (fun i ↦ descPochhammer K i) ?_ ?_ z
  · intro i
    exact (descPochhammer_natDegree K i).le
  · intro i
    have hmon := monic_descPochhammer K (i : ℕ)
    have hnat := descPochhammer_natDegree K (i : ℕ)
    have hlc := hmon.leadingCoeff
    rwa [Polynomial.leadingCoeff, hnat] at hlc

/-- **Hadamard bound for Vandermonde determinants**: for any $z_0, \dots, z_{N-1} \in \mathbb{C}$,
$$\Bigl\lVert \prod_{0 \le i < j < N} (z_j - z_i) \Bigr\rVert \le
  \prod_{i=0}^{N-1} \sqrt{\sum_{j=0}^{N-1} \lVert z_j \rVert^{2 i}}.$$ -/
theorem norm_det_vandermonde_le_hadamard {N : ℕ} (z : Fin N → ℂ) :
    ‖∏ i : Fin N, ∏ j > i, (z j - z i)‖ ≤
      ∏ i : Fin N, √(∑ j : Fin N, ‖z j‖ ^ (2 * (i : ℕ))) := by
  rw [← Matrix.det_vandermonde, ← Matrix.det_transpose]
  have h := norm_det_le_prod_row_l2 (Matrix.vandermonde z)ᵀ
  refine h.trans_eq ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, norm_pow]
  rw [mul_comm 2 (i : ℕ), pow_mul]

/-! ### Univariate Analytic Determinant Vanishing Order & Schwarz Minorants -/

private lemma analyticAt_finset_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {x : ℂ} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun z ↦ ∑ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a s ha ih =>
    have hfun : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      funext z
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma analyticAt_finset_prod_fun {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {x : ℂ} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun z ↦ ∏ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a s ha ih =>
    have hfun : (fun z ↦ ∏ i ∈ insert a s, f i z) = fun z ↦ f a z * ∏ i ∈ s, f i z := by
      funext z
      exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma analyticAt_pow_fun (k : ℕ) (x : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ z ^ k) x := by
  induction k with
  | zero => simpa using analyticAt_const
  | succ k ih =>
    have hfun : (fun z : ℂ ↦ z ^ (k + 1)) = fun z ↦ z ^ k * z := by
      funext z
      ring
    rw [hfun]
    exact ih.mul analyticAt_id

private lemma analyticAt_iteratedDeriv {f : ℂ → ℂ} {x : ℂ} (n : ℕ)
    (hf : AnalyticAt ℂ f x) : AnalyticAt ℂ (iteratedDeriv n f) x := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private lemma hasDerivAt_finset_prod_complex {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℂ → ℂ) (x : ℂ) (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    HasDerivAt (fun w ↦ ∏ i ∈ s, f i w)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * deriv (f i) x) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℂ)
  | insert a s ha ih =>
    have hfa : HasDerivAt (f a) (deriv (f a) x) x :=
      (hf a (Finset.mem_insert_self a s)).hasDerivAt
    have hfs := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hmul : HasDerivAt (fun w ↦ f a w * ∏ i ∈ s, f i w)
        (deriv (f a) x * (∏ i ∈ s, f i x) +
          f a x * ∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * deriv (f i) x) x :=
      hfa.mul hfs
    have hfun : (fun w ↦ ∏ i ∈ insert a s, f i w) = fun w ↦ f a w * ∏ i ∈ s, f i w := by
      funext w
      exact Finset.prod_insert ha
    rw [hfun]
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, mul_comm (deriv (f a) x)]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), mul_assoc]

private lemma iteratedDeriv_comp_mul_zero {φ : ℂ → ℂ} {z : ℂ}
    (hφ : AnalyticAt ℂ φ 0) (k : ℕ) :
    iteratedDeriv k (fun ζ ↦ φ (ζ * z)) 0 = z ^ k * iteratedDeriv k φ 0 := by
  have hgen : ∀ n : ℕ, ∀ᶠ ζ : ℂ in nhds (0 : ℂ),
      iteratedDeriv n (fun w ↦ φ (w * z)) ζ = z ^ n * iteratedDeriv n φ (ζ * z) := by
    intro n
    induction n with
    | zero =>
      filter_upwards with ζ
      simp
    | succ n ih =>
      have hcont : Continuous fun w : ℂ ↦ w * z := continuous_id.mul continuous_const
      have hana : ∀ᶠ w : ℂ in nhds (0 : ℂ), AnalyticAt ℂ φ (w * z) :=
        hcont.continuousAt.eventually (by simpa using hφ.eventually_analyticAt)
      filter_upwards [ih.eventually_nhds, hana] with ζ hζ hφζ
      rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hζ]
      have hd : HasDerivAt (fun w : ℂ ↦ z ^ n * iteratedDeriv n φ (w * z))
          (z ^ n * (deriv (iteratedDeriv n φ) (ζ * z) * z)) ζ := by
        have h1 : HasDerivAt (fun w : ℂ ↦ w * z) z ζ := by
          simpa using (hasDerivAt_id ζ).mul_const z
        have h2 : HasDerivAt (iteratedDeriv n φ) (deriv (iteratedDeriv n φ) (ζ * z)) (ζ * z) :=
          (analyticAt_iteratedDeriv n hφζ).differentiableAt.hasDerivAt
        exact (h2.comp ζ h1).const_mul (z ^ n)
      rw [hd.deriv, iteratedDeriv_succ]
      ring
  have h0 := (hgen k).self_of_nhds
  simpa using h0

private def derivMultiCount {k N : ℕ} (α : Fin k → Fin N) (j : Fin N) : ℕ :=
  (Finset.univ.filter fun u : Fin k ↦ α u = j).card

private lemma derivMultiCount_sum {k N : ℕ} (α : Fin k → Fin N) :
    ∑ j : Fin N, derivMultiCount α j = k := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := α) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simpa [derivMultiCount] using h.symm

private lemma derivMultiCount_snoc {k N : ℕ} (α : Fin k → Fin N) (j₀ j : Fin N) :
    derivMultiCount (Fin.snoc (α := fun _ ↦ Fin N) α j₀) j =
      if j = j₀ then derivMultiCount α j + 1 else derivMultiCount α j := by
  classical
  simp only [derivMultiCount]
  have hsplit :
      (Finset.univ.filter fun u : Fin (k + 1) ↦
        Fin.snoc (α := fun _ ↦ Fin N) α j₀ u = j).card =
      (Finset.univ.filter fun u : Fin k ↦ α u = j).card + (if j₀ = j then 1 else 0) := by
    have hsum :
        ∑ u : Fin (k + 1), (if Fin.snoc (α := fun _ ↦ Fin N) α j₀ u = j then 1 else 0) =
        ∑ u : Fin k, (if α u = j then 1 else 0) + (if j₀ = j then 1 else 0) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp [Fin.snoc_castSucc]
      · simp
    simpa only [Finset.card_filter] using hsum
  rw [hsplit]
  by_cases h : j = j₀
  · simp [h]
  · simp [h, Ne.symm h]

private lemma iteratedDeriv_finset_prod_univ {N : ℕ} (f : Fin N → ℂ → ℂ)
    (k : ℕ) {x : ℂ} (hf : ∀ j : Fin N, AnalyticAt ℂ (f j) x) :
    iteratedDeriv k (fun ζ ↦ ∏ j : Fin N, f j ζ) x =
      ∑ α : Fin k → Fin N, ∏ j : Fin N, iteratedDeriv (derivMultiCount α j) (f j) x := by
  have hgen : ∀ n : ℕ, ∀ᶠ ζ : ℂ in nhds x,
      iteratedDeriv n (fun w ↦ ∏ j : Fin N, f j w) ζ =
        ∑ α : Fin n → Fin N, ∏ j : Fin N, iteratedDeriv (derivMultiCount α j) (f j) ζ := by
    intro n
    induction n with
    | zero =>
      filter_upwards with ζ
      simp [derivMultiCount]
    | succ n ih =>
      have hana : ∀ j : Fin N, ∀ᶠ w : ℂ in nhds x, AnalyticAt ℂ (f j) w := fun j ↦
        (hf j).eventually_analyticAt
      have hana_all : ∀ᶠ w : ℂ in nhds x, ∀ j : Fin N, AnalyticAt ℂ (f j) w :=
        Filter.eventually_all.mpr hana
      filter_upwards [ih.eventually_nhds, hana_all] with ζ hζ hfj
      rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hζ]
      let term : (Fin n → Fin N) → ℂ → ℂ := fun α w ↦
        ∏ j : Fin N, iteratedDeriv (derivMultiCount α j) (f j) w
      have hterm_deriv : ∀ α : Fin n → Fin N,
          HasDerivAt (term α)
            (∑ j₀ : Fin N,
              (∏ j ∈ Finset.univ.erase j₀, iteratedDeriv (derivMultiCount α j) (f j) ζ) *
                deriv (fun w ↦ iteratedDeriv (derivMultiCount α j₀) (f j₀) w) ζ) ζ :=
        fun α ↦ hasDerivAt_finset_prod_complex Finset.univ
          (fun j w ↦ iteratedDeriv (derivMultiCount α j) (f j) w) ζ
          (fun j _ ↦ (analyticAt_iteratedDeriv _ (hfj j)).differentiableAt)
      have hderiv_sum : deriv (fun w ↦ ∑ α : Fin n → Fin N, term α w) ζ =
          ∑ α : Fin n → Fin N, deriv (term α) ζ :=
        deriv_fun_sum (fun α _ ↦ (hterm_deriv α).differentiableAt)
      rw [hderiv_sum]
      have hderiv_term : ∀ α : Fin n → Fin N, deriv (term α) ζ =
          ∑ j₀ : Fin N, ∏ j : Fin N,
            iteratedDeriv (derivMultiCount (Fin.snoc (α := fun _ ↦ Fin N) α j₀) j) (f j) ζ :=
        fun α ↦ by
        rw [(hterm_deriv α).deriv]
        refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
        rw [← iteratedDeriv_succ]
        let g : Fin N → ℂ := fun j ↦
          iteratedDeriv (derivMultiCount (Fin.snoc (α := fun _ ↦ Fin N) α j₀) j) (f j) ζ
        change (∏ j ∈ Finset.univ.erase j₀, iteratedDeriv (derivMultiCount α j) (f j) ζ) *
            iteratedDeriv (derivMultiCount α j₀ + 1) (f j₀) ζ = ∏ j : Fin N, g j
        conv_rhs => rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ j₀), mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          simp [g, derivMultiCount_snoc, hne]
        · simp [g, derivMultiCount_snoc]
      simp_rw [hderiv_term]
      rw [← Fintype.sum_prod_type']
      let e : (Fin n → Fin N) × Fin N ≃ (Fin (n + 1) → Fin N) :=
        { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ Fin N) p.1 p.2
          invFun := fun β ↦ (Fin.init β, β (Fin.last n))
          left_inv := fun ⟨α, j₀⟩ ↦ Prod.ext
            (funext fun i ↦ congr_fun (Fin.init_snoc (α := fun _ ↦ Fin N) j₀ α) i)
            (Fin.snoc_last (α := fun _ ↦ Fin N) j₀ α)
          right_inv := fun β ↦ funext fun i ↦ Fin.lastCases
            (Fin.snoc_last (α := fun _ ↦ Fin N) (β (Fin.last n)) (Fin.init β))
            (fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ Fin N) (β (Fin.last n)) (Fin.init β) j) i }
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  exact (hgen k).self_of_nhds

private lemma sum_ge_choose_two_of_injective {N : ℕ} (c : Fin N → ℕ)
    (hc : Function.Injective c) : N.choose 2 ≤ ∑ j : Fin N, c j := by
  let s : Finset ℕ := Finset.univ.image c
  have hs_card : s.card = N := by
    rw [Finset.card_image_of_injective Finset.univ hc, Finset.card_fin]
  have hsum_eq : ∑ j : Fin N, c j = ∑ m ∈ s, m := by
    rw [Finset.sum_image (fun x _ y _ h ↦ hc h)]
  let e : Fin N ≃o s := s.orderIsoOfFin hs_card
  have hge_nat : ∀ k : ℕ, (hk : k < N) → k ≤ (e ⟨k, hk⟩).1 := fun k ↦ by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < N := Nat.lt_of_succ_lt hk
      have hlt : (e ⟨k, hk'⟩).1 < (e ⟨k + 1, hk⟩).1 :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hk_le := ih hk'
      omega
  have hge_id : ∀ i : Fin N, (i : ℕ) ≤ (e i).1 := fun i ↦ hge_nat i.1 i.2
  have hsum_range : N.choose 2 = ∑ i : Fin N, (i : ℕ) := by
    rw [Nat.choose_two_right, ← Finset.sum_range_id, ← Fin.sum_univ_eq_sum_range]
  have hsum_s : ∑ i : Fin N, (e i).1 = ∑ m ∈ s, m := by
    have h1 := Equiv.sum_comp e.toEquiv (fun x : s ↦ (x : ℕ))
    rw [Finset.sum_coe_sort s (fun m : ℕ ↦ m)] at h1
    exact h1
  calc N.choose 2
      = ∑ i : Fin N, (i : ℕ) := hsum_range
    _ ≤ ∑ i : Fin N, (e i).1 := Finset.sum_le_sum fun i _ ↦ hge_id i
    _ = ∑ m ∈ s, m := hsum_s
    _ = ∑ j : Fin N, c j := hsum_eq.symm

private lemma det_eq_zero_of_col_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂) (hcol : ∀ i : Fin N, A i j₁ = A i j₂) :
    A.det = 0 := by
  let τ : Equiv.Perm (Fin N) := Equiv.swap j₁ j₂
  have hA_swap : ∀ (σ : Equiv.Perm (Fin N)) (j : Fin N),
      A ((σ * τ) j) j = A (σ (τ j)) (τ j) := fun σ j ↦ by
    by_cases hj1 : j = j₁
    · subst hj1; simp [τ, hcol]
    · by_cases hj2 : j = j₂
      · subst hj2; simp [τ, hcol]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
  have hsum_neg : A.det = -A.det := by
    rw [Matrix.det_apply]
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight τ)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Equiv.coe_mulRight, Units.smul_def, zsmul_eq_mul]
    have hsign : (Equiv.Perm.sign (σ * τ) : ℂ) = -(Equiv.Perm.sign σ : ℂ) := by
      have hs : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hne
      rw [Equiv.Perm.sign_mul, hs, Units.val_mul, Units.val_neg, Units.val_one]
      push_cast
      ring
    rw [hsign, neg_mul]
    congr 2
    calc ∏ j : Fin N, A ((σ * τ) j) j
        = ∏ j : Fin N, A (σ (τ j)) (τ j) :=
          Finset.prod_congr rfl fun j _ ↦ hA_swap σ j
      _ = ∏ j : Fin N, A (σ j) j := Equiv.prod_comp τ (fun j ↦ A (σ j) j)
  have htwo : (2 : ℂ) * A.det = 0 := by
    calc (2 : ℂ) * A.det = A.det + A.det := two_mul _
      _ = A.det + (-A.det) := by nth_rw 2 [hsum_neg]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- **Univariate analytic determinant vanishing order**: for any analytic functions
$\varphi_0, \dots, \varphi_{N-1}$ at $0$ and nodes $z_0, \dots, z_{N-1} \in \mathbb{C}$, the
function $\zeta \mapsto \det_{i, j} \varphi_i(\zeta z_j)$ vanishes at $\zeta = 0$ to order at
least $\binom{N}{2}$. -/
theorem choose_two_le_analyticOrderAt_det {N : ℕ} (φ : Fin N → ℂ → ℂ)
    (hφ : ∀ i : Fin N, AnalyticAt ℂ (φ i) 0) (z : Fin N → ℂ) :
    ((N.choose 2 : ℕ) : ℕ∞) ≤
      analyticOrderAt
        (fun ζ : ℂ ↦ (Matrix.of fun i j : Fin N ↦ φ i (ζ * z j)).det) 0 := by
  let F : ℂ → ℂ := fun ζ ↦ (Matrix.of fun i j : Fin N ↦ φ i (ζ * z j)).det
  have hφ_comp : ∀ i j : Fin N, AnalyticAt ℂ (fun ζ : ℂ ↦ φ i (ζ * z j)) 0 := fun i j ↦ by
    have hmul : AnalyticAt ℂ (fun ζ : ℂ ↦ ζ * z j) 0 := analyticAt_id.mul analyticAt_const
    have h0 : AnalyticAt ℂ (φ i) (0 * z j) := by simpa using hφ i
    exact AnalyticAt.comp (g := φ i) (f := fun ζ : ℂ ↦ ζ * z j) h0 hmul
  have hF_ana : AnalyticAt ℂ F 0 := by
    have hF_eq : F = fun ζ ↦ ∑ σ : Equiv.Perm (Fin N),
        (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin N, φ (σ j) (ζ * z j) := by
      funext ζ
      simp only [F, Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    rw [hF_eq]
    refine analyticAt_finset_sum_fun Finset.univ _ fun σ _ ↦ ?_
    refine analyticAt_const.mul (analyticAt_finset_prod_fun Finset.univ _ fun j _ ↦ ?_)
    exact hφ_comp (σ j) j
  change ((N.choose 2 : ℕ) : ℕ∞) ≤ analyticOrderAt F 0
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hF_ana]
  intro k hk
  have hF_eq : F = fun ζ ↦ ∑ σ : Equiv.Perm (Fin N),
      (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin N, φ (σ j) (ζ * z j) := by
    funext ζ
    simp only [F, Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  rw [hF_eq]
  have hana_term : ∀ σ : Equiv.Perm (Fin N),
      AnalyticAt ℂ (fun ζ ↦ (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin N, φ (σ j) (ζ * z j)) 0 :=
    fun σ ↦ analyticAt_const.mul
      (analyticAt_finset_prod_fun Finset.univ _ fun j _ ↦ hφ_comp (σ j) j)
  rw [iteratedDeriv_fun_sum fun σ _ ↦ (hana_term σ).contDiffAt]
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      iteratedDeriv k (fun ζ ↦ (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin N, φ (σ j) (ζ * z j)) 0 =
        ∑ α : Fin k → Fin N,
          (∏ j : Fin N, z j ^ derivMultiCount α j) *
            ((Equiv.Perm.sign σ : ℂ) *
              ∏ j : Fin N, iteratedDeriv (derivMultiCount α j) (φ (σ j)) 0) := by
    intro σ
    rw [iteratedDeriv_const_mul_field,
      iteratedDeriv_finset_prod_univ (fun j ζ ↦ φ (σ j) (ζ * z j)) k (fun j ↦ hφ_comp (σ j) j),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hprod_deriv :
        ∏ j : Fin N, iteratedDeriv (derivMultiCount α j) (fun ζ ↦ φ (σ j) (ζ * z j)) 0 =
          (∏ j : Fin N, z j ^ derivMultiCount α j) *
            ∏ j : Fin N, iteratedDeriv (derivMultiCount α j) (φ (σ j)) 0 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact iteratedDeriv_comp_mul_zero (hφ (σ j)) (derivMultiCount α j)
    rw [hprod_deriv]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [← Finset.mul_sum]
  have hdet_eq :
      ∑ σ : Equiv.Perm (Fin N),
        (Equiv.Perm.sign σ : ℂ) *
          ∏ j : Fin N, iteratedDeriv (derivMultiCount α j) (φ (σ j)) 0 =
      (Matrix.of fun i j : Fin N ↦ iteratedDeriv (derivMultiCount α j) (φ i) 0).det := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  have hnot_inj : ¬ Function.Injective (derivMultiCount α) := by
    intro hinj
    have hle := sum_ge_choose_two_of_injective (derivMultiCount α) hinj
    rw [derivMultiCount_sum] at hle
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨j₁, j₂, heq, hne⟩ := hnot_inj
  have hdet0 :
      (Matrix.of fun i j : Fin N ↦ iteratedDeriv (derivMultiCount α j) (φ i) 0).det = 0 :=
    det_eq_zero_of_col_eq _ hne fun i ↦ by simp [heq]
  rw [hdet0, mul_zero]

/-- **Analyticity of scaled interpolation determinants**: if $\varphi_0, \dots, \varphi_{N-1}$
are analytic on $\overline{B}(0, R)$ and $T \lVert z_j \rVert \le R$ for all $j$, then
$\zeta \mapsto \det_{i, j} \varphi_i(\zeta z_j)$ is analytic on $\overline{B}(0, T)$. -/
theorem analyticOnNhd_det_comp_mul {N : ℕ} (φ : Fin N → ℂ → ℂ) {R T : ℝ}
    (hφ : ∀ i : Fin N, AnalyticOnNhd ℂ (φ i) (Metric.closedBall 0 R))
    (z : Fin N → ℂ) (hz : ∀ j : Fin N, T * ‖z j‖ ≤ R) :
    AnalyticOnNhd ℂ
      (fun ζ : ℂ ↦ (Matrix.of fun i j : Fin N ↦ φ i (ζ * z j)).det)
      (Metric.closedBall 0 T) := by
  intro ζ hζ
  rw [Metric.mem_closedBall, dist_zero_right] at hζ
  have hF_eq : (fun w : ℂ ↦ (Matrix.of fun i j : Fin N ↦ φ i (w * z j)).det) =
      fun w ↦ ∑ σ : Equiv.Perm (Fin N),
        (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin N, φ (σ j) (w * z j) := by
    funext w
    simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  rw [hF_eq]
  refine analyticAt_finset_sum_fun Finset.univ _ fun σ _ ↦ ?_
  refine analyticAt_const.mul (analyticAt_finset_prod_fun Finset.univ _ fun j _ ↦ ?_)
  have hmem : ζ * z j ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul]
    calc ‖ζ‖ * ‖z j‖ ≤ T * ‖z j‖ := mul_le_mul_of_nonneg_right hζ (norm_nonneg _)
      _ ≤ R := hz j
  have hmul : AnalyticAt ℂ (fun w : ℂ ↦ w * z j) ζ := analyticAt_id.mul analyticAt_const
  exact AnalyticAt.comp (g := φ (σ j)) (f := fun w : ℂ ↦ w * z j) (hφ (σ j) (ζ * z j) hmem) hmul

/-- **Laurent's archimedean Schwarz determinant minorant (boundary-determinant form)**:
if $0 < r \le R$, $\varphi_i$ are analytic on $\overline{B}(0, R)$, $\lVert z_j \rVert \le r$,
and $\lVert \det_{i, j} \varphi_i(w z_j) \rVert \le M_{\det}$ on the sphere $\lVert w \rVert = R /
r$,
then
$$\Bigl\lVert \det_{i, j} \varphi_i(z_j) \Bigr\rVert \le
  \left(\frac{r}{R}\right)^{\binom{N}{2}} M_{\det}.$$ -/
theorem norm_det_analytic_le_schwarz_of_sphere {N : ℕ} (φ : Fin N → ℂ → ℂ)
    {r R M_det : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hφ : ∀ i : Fin N, AnalyticOnNhd ℂ (φ i) (Metric.closedBall 0 R))
    (z : Fin N → ℂ) (hz : ∀ j : Fin N, ‖z j‖ ≤ r)
    (hM : ∀ w ∈ Metric.sphere (0 : ℂ) (R / r),
      ‖(Matrix.of fun i j : Fin N ↦ φ i (w * z j)).det‖ ≤ M_det) :
    ‖(Matrix.of fun i j : Fin N ↦ φ i (z j)).det‖ ≤ (r / R) ^ (N.choose 2) * M_det := by
  have hR_pos : 0 < R := lt_of_lt_of_le hr hrR
  have hT_pos : 0 < R / r := div_pos hR_pos hr
  have hT_ge_one : 1 ≤ R / r := (one_le_div hr).mpr hrR
  have hR_nonneg : 0 ≤ R := hR_pos.le
  have hφ0 : ∀ i : Fin N, AnalyticAt ℂ (φ i) 0 := fun i ↦
    hφ i 0 (Metric.mem_closedBall_self hR_nonneg)
  let F : ℂ → ℂ := fun ζ ↦ (Matrix.of fun i j : Fin N ↦ φ i (ζ * z j)).det
  have hF_ana : AnalyticOnNhd ℂ F (Metric.closedBall 0 (R / r)) :=
    analyticOnNhd_det_comp_mul φ hφ z fun j ↦ by
      calc (R / r) * ‖z j‖ ≤ (R / r) * r := mul_le_mul_of_nonneg_left (hz j) hT_pos.le
        _ = R := div_mul_cancel₀ R hr.ne'
  have hF_ord : ((N.choose 2 : ℕ) : ℕ∞) ≤ analyticOrderAt F 0 :=
    choose_two_le_analyticOrderAt_det φ hφ0 z
  have hschwarz := TauCeti.norm_le_mul_prod_div_pow
    (f := F) (c := 0) (T := R / r) (M := M_det) (s := ({0} : Finset ℂ)) (k := fun _ ↦ N.choose 2)
    hF_ana
    (fun w hw ↦ by simp only [Finset.mem_singleton] at hw; subst hw; exact hF_ord)
    (fun w hw ↦ by
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
      subst hw
      simpa [Metric.mem_ball, dist_zero_right] using hT_pos)
    hM
    (z := 1)
    (by simp [Metric.mem_closedBall, dist_zero_right, hT_ge_one])
  simp only [Finset.prod_singleton, sub_zero, norm_one, norm_zero, one_div, inv_div] at hschwarz
  have hF1 : F 1 = (Matrix.of fun i j : Fin N ↦ φ i (z j)).det := by
    simp [F]
  rw [← hF1]
  exact hschwarz.trans_eq (mul_comm _ _)

/-- **Laurent's archimedean Schwarz interpolation-determinant minorant (factorial form)**:
if $0 < r \le R$, $\varphi_i$ are analytic on $\overline{B}(0, R)$ with
$\lVert \varphi_i(w) \rVert \le M_i$ for $\lVert w \rVert \le R$, and $\lVert z_j \rVert \le r$,
then
$$\Bigl\lVert \det_{i, j} \varphi_i(z_j) \Bigr\rVert \le
  \left(\frac{r}{R}\right)^{\binom{N}{2}} N! \prod_{i=0}^{N-1} M_i.$$ -/
theorem norm_det_analytic_le_schwarz {N : ℕ} (φ : Fin N → ℂ → ℂ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (hφ : ∀ i : Fin N, AnalyticOnNhd ℂ (φ i) (Metric.closedBall 0 R))
    (z : Fin N → ℂ) (hz : ∀ j : Fin N, ‖z j‖ ≤ r)
    (M_row : Fin N → ℝ) (hM : ∀ i : Fin N, ∀ w : ℂ, ‖w‖ ≤ R → ‖φ i w‖ ≤ M_row i) :
    ‖(Matrix.of fun i j : Fin N ↦ φ i (z j)).det‖ ≤
      (r / R) ^ (N.choose 2) * (N.factorial : ℝ) * ∏ i : Fin N, M_row i := by
  have hT_nonneg : 0 ≤ R / r := (div_pos (lt_of_lt_of_le hr hrR) hr).le
  have hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) (R / r),
      ‖(Matrix.of fun i j : Fin N ↦ φ i (w * z j)).det‖ ≤
        (N.factorial : ℝ) * ∏ i : Fin N, M_row i := fun w hw ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hw
    refine norm_det_le_factorial_prod_sup _ M_row fun i j ↦ ?_
    apply hM i (w * z j)
    rw [norm_mul, hw]
    calc (R / r) * ‖z j‖ ≤ (R / r) * r := mul_le_mul_of_nonneg_left (hz j) hT_nonneg
      _ = R := div_mul_cancel₀ R hr.ne'
  exact (norm_det_analytic_le_schwarz_of_sphere φ hr hrR hφ z hz hsphere).trans_eq
    (by ring)

/-- **Laurent's archimedean Schwarz interpolation-determinant minorant (Hadamard form)**:
replacing the factorial factor $N!$ by $(\sqrt{N})^N$,
$$\Bigl\lVert \det_{i, j} \varphi_i(z_j) \Bigr\rVert \le
  \left(\frac{r}{R}\right)^{\binom{N}{2}} (\sqrt{N})^N \prod_{i=0}^{N-1} M_i.$$ -/
theorem norm_det_analytic_le_schwarz_hadamard {N : ℕ} (φ : Fin N → ℂ → ℂ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (hφ : ∀ i : Fin N, AnalyticOnNhd ℂ (φ i) (Metric.closedBall 0 R))
    (z : Fin N → ℂ) (hz : ∀ j : Fin N, ‖z j‖ ≤ r)
    (M_row : Fin N → ℝ) (hM : ∀ i : Fin N, ∀ w : ℂ, ‖w‖ ≤ R → ‖φ i w‖ ≤ M_row i) :
    ‖(Matrix.of fun i j : Fin N ↦ φ i (z j)).det‖ ≤
      (r / R) ^ (N.choose 2) * (Real.sqrt N) ^ N * ∏ i : Fin N, M_row i := by
  have hT_nonneg : 0 ≤ R / r := (div_pos (lt_of_lt_of_le hr hrR) hr).le
  have hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) (R / r),
      ‖(Matrix.of fun i j : Fin N ↦ φ i (w * z j)).det‖ ≤
        (Real.sqrt N) ^ N * ∏ i : Fin N, M_row i := fun w hw ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hw
    refine norm_det_le_sqrt_pow_prod_sup _ M_row fun i j ↦ ?_
    apply hM i (w * z j)
    rw [norm_mul, hw]
    calc (R / r) * ‖z j‖ ≤ (R / r) * r := mul_le_mul_of_nonneg_left (hz j) hT_nonneg
      _ = R := div_mul_cancel₀ R hr.ne'
  exact (norm_det_analytic_le_schwarz_of_sphere φ hr hrR hφ z hz hsphere).trans_eq
    (by ring)

/-- **Shifted-node Schwarz minorant**: if $z_j = \zeta_j + \delta_j$ with
$\lVert \zeta_j \rVert \le r_0$, $\lVert \delta_j \rVert \le \varepsilon$, and
$0 < r_0 + \varepsilon \le R$, then
$$\Bigl\lVert \det_{i, j} \varphi_i(\zeta_j + \delta_j) \Bigr\rVert \le
  \left(\frac{r_0 + \varepsilon}{R}\right)^{\binom{N}{2}} N! \prod_{i=0}^{N-1} M_i.$$ -/
theorem norm_det_analytic_perturbation_le {N : ℕ} (φ : Fin N → ℂ → ℂ)
    {r₀ ε R : ℝ} (hrε_pos : 0 < r₀ + ε) (hrε_le : r₀ + ε ≤ R)
    (hφ : ∀ i : Fin N, AnalyticOnNhd ℂ (φ i) (Metric.closedBall 0 R))
    (ζ δ : Fin N → ℂ) (hζ : ∀ j : Fin N, ‖ζ j‖ ≤ r₀) (hδ : ∀ j : Fin N, ‖δ j‖ ≤ ε)
    (M_row : Fin N → ℝ) (hM : ∀ i : Fin N, ∀ w : ℂ, ‖w‖ ≤ R → ‖φ i w‖ ≤ M_row i) :
    ‖(Matrix.of fun i j : Fin N ↦ φ i (ζ j + δ j)).det‖ ≤
      ((r₀ + ε) / R) ^ (N.choose 2) * (N.factorial : ℝ) * ∏ i : Fin N, M_row i :=
  norm_det_analytic_le_schwarz φ hrε_pos hrε_le hφ (fun j ↦ ζ j + δ j)
    (fun j ↦ (norm_add_le _ _).trans (add_le_add (hζ j) (hδ j))) M_row hM

/-- **Analytic determinant perturbation difference bound**: if $0 \le r_0$, $0 \le \varepsilon$,
$r_0 + \varepsilon < R$, $\lVert \zeta_j \rVert \le r_0$, $\lVert \delta_j \rVert \le \varepsilon$,
and $\lVert \varphi_i(w) \rVert \le M_i$ on $\overline{B}(0, R)$, then
$$\Bigl\lVert \det_{i, j} \varphi_i(\zeta_j + \delta_j) - \det_{i, j} \varphi_i(\zeta_j) \Bigr\rVert
\le
  N! \left(\left(1 + \frac{\varepsilon}{R - (r_0 + \varepsilon)}\right)^N - 1\right)
  \prod_{i=0}^{N-1} M_i.$$ -/
theorem norm_det_analytic_shift_sub_le {N : ℕ} (φ : Fin N → ℂ → ℂ)
    {r₀ ε R : ℝ} (hr₀ : 0 ≤ r₀) (hε : 0 ≤ ε) (hrR : r₀ + ε < R)
    (hφ : ∀ i : Fin N, AnalyticOnNhd ℂ (φ i) (Metric.closedBall 0 R))
    (ζ δ : Fin N → ℂ) (hζ : ∀ j : Fin N, ‖ζ j‖ ≤ r₀) (hδ : ∀ j : Fin N, ‖δ j‖ ≤ ε)
    (M_row : Fin N → ℝ) (hM : ∀ i : Fin N, ∀ w : ℂ, ‖w‖ ≤ R → ‖φ i w‖ ≤ M_row i) :
    ‖(Matrix.of fun i j : Fin N ↦ φ i (ζ j + δ j)).det -
        (Matrix.of fun i j : Fin N ↦ φ i (ζ j)).det‖ ≤
      (N.factorial : ℝ) * ((1 + ε / (R - (r₀ + ε))) ^ N - 1) * ∏ i : Fin N, M_row i := by
  let ρ : ℝ := R - (r₀ + ε)
  have hρ_pos : 0 < ρ := sub_pos.mpr hrR
  have hderiv_bound : ∀ (i : Fin N) (u : ℂ), u ∈ Metric.closedBall (0 : ℂ) (r₀ + ε) →
      ‖deriv (φ i) u‖ ≤ M_row i / ρ := fun i u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hsub : Metric.closedBall u ρ ⊆ Metric.closedBall (0 : ℂ) R := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      calc ‖w‖ = ‖u + (w - u)‖ := by ring_nf
        _ ≤ ‖u‖ + ‖w - u‖ := norm_add_le _ _
        _ ≤ (r₀ + ε) + ρ := add_le_add hu hw
        _ = R := by simp [ρ]
    have hdiff : DiffContOnCl ℂ (φ i) (Metric.ball u ρ) :=
      ⟨(hφ i).mono (Metric.ball_subset_closedBall.trans hsub) |>.differentiableOn,
        ((hφ i).mono hsub).continuousOn.mono Metric.closure_ball_subset_closedBall⟩
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 hρ_pos hdiff
      fun w hw ↦ by
        apply hM i w
        have hw_mem : w ∈ Metric.closedBall (0 : ℂ) R :=
          hsub (Metric.sphere_subset_closedBall hw)
        simpa [Metric.mem_closedBall, dist_zero_right] using hw_mem
    simpa only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] using hcauchy
  have hshift_diff : ∀ i j : Fin N,
      ‖φ i (ζ j + δ j) - φ i (ζ j)‖ ≤ M_row i * (ε / ρ) := fun i j ↦ by
    have hζ_mem : ζ j ∈ Metric.closedBall (0 : ℂ) (r₀ + ε) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hζ j).trans (le_add_of_nonneg_right hε)
    have hζδ_mem : ζ j + δ j ∈ Metric.closedBall (0 : ℂ) (r₀ + ε) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_add_le _ _).trans (add_le_add (hζ j) (hδ j))
    have hdiff_on : ∀ u ∈ Metric.closedBall (0 : ℂ) (r₀ + ε), DifferentiableAt ℂ (φ i) u :=
      fun u hu ↦ (hφ i u (Metric.closedBall_subset_closedBall hrR.le hu)).differentiableAt
    have hlip := (convex_closedBall (0 : ℂ) (r₀ + ε)).norm_image_sub_le_of_norm_deriv_le
      hdiff_on (hderiv_bound i) hζ_mem hζδ_mem
    have hnorm_sub : ‖(ζ j + δ j) - ζ j‖ ≤ ε := by
      simpa using hδ j
    have hM_nonneg : 0 ≤ M_row i := by
      have h0 := hM i 0 (by simp; linarith)
      exact (norm_nonneg _).trans h0
    calc ‖φ i (ζ j + δ j) - φ i (ζ j)‖
        ≤ (M_row i / ρ) * ‖(ζ j + δ j) - ζ j‖ := hlip
      _ ≤ (M_row i / ρ) * ε := mul_le_mul_of_nonneg_left hnorm_sub (div_nonneg hM_nonneg hρ_pos.le)
      _ = M_row i * (ε / ρ) := by ring
  let A : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ φ i (ζ j)
  let E : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ φ i (ζ j + δ j) - φ i (ζ j)
  have hAE : A + E = Matrix.of fun i j ↦ φ i (ζ j + δ j) := by
    ext i j
    simp [A, E]
  have hA_bound : ∀ i j, ‖A i j‖ ≤ M_row i := fun i j ↦
    hM i (ζ j) ((hζ j).trans (by linarith))
  have hbound := norm_det_add_sub_det_le A E M_row (fun i ↦ M_row i * (ε / ρ))
    hA_bound (fun i j ↦ hshift_diff i j)
  rw [hAE] at hbound
  refine hbound.trans_eq ?_
  have hprod_factor :
      ∏ i : Fin N, (M_row i + M_row i * (ε / ρ)) =
        (1 + ε / ρ) ^ N * ∏ i : Fin N, M_row i := by
    have hrew : ∀ i : Fin N, M_row i + M_row i * (ε / ρ) = (1 + ε / ρ) * M_row i := fun i ↦ by
      ring
    simp_rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [hprod_factor]
  ring

private lemma analyticAt_poly_eval (P : ℂ[X]) (w : ℂ) :
    AnalyticAt ℂ (fun u : ℂ ↦ P.eval u) w := by
  have hfun : (fun u : ℂ ↦ P.eval u) = fun u ↦ ∑ k ∈ P.support, P.coeff k * u ^ k := by
    funext u
    exact P.eval_eq_sum
  rw [hfun]
  refine analyticAt_finset_sum_fun P.support _ fun k _ ↦ ?_
  exact analyticAt_const.mul (analyticAt_pow_fun k w)

/-- **Exponential-polynomial Schwarz interpolation-determinant minorant (factorial form)**:
for polynomials $P_0, \dots, P_{N-1} \in \mathbb{C}[X]$ with $\lVert P_i(w) \rVert \le M_{P, i}$
on $\lVert w \rVert \le R$, frequencies $y_0, \dots, y_{N-1} \in \mathbb{C}$, and nodes
$\lVert z_j \rVert \le r$ ($0 < r \le R$),
$$\Bigl\lVert \det_{i, j}\bigl(P_i(z_j) e^{y_i z_j}\bigr) \Bigr\rVert \le
  \left(\frac{r}{R}\right)^{\binom{N}{2}} N!
  \prod_{i=0}^{N-1} \bigl(M_{P, i} e^{\lVert y_i \rVert R}\bigr).$$ -/
theorem norm_det_exp_poly_minorant {N : ℕ} (P : Fin N → ℂ[X]) (y z : Fin N → ℂ)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hz : ∀ j : Fin N, ‖z j‖ ≤ r)
    (M_P : Fin N → ℝ) (hMP : ∀ i : Fin N, ∀ w : ℂ, ‖w‖ ≤ R → ‖(P i).eval w‖ ≤ M_P i) :
    ‖(Matrix.of fun i j : Fin N ↦ (P i).eval (z j) * Complex.exp (y i * z j)).det‖ ≤
      (r / R) ^ (N.choose 2) * (N.factorial : ℝ) *
        ∏ i : Fin N, (M_P i * Real.exp (‖y i‖ * R)) := by
  let φ : Fin N → ℂ → ℂ := fun i w ↦ (P i).eval w * Complex.exp (y i * w)
  have hφ : ∀ i : Fin N, AnalyticOnNhd ℂ (φ i) (Metric.closedBall 0 R) := fun i w _ ↦ by
    have hP : AnalyticAt ℂ (fun u : ℂ ↦ (P i).eval u) w := analyticAt_poly_eval (P i) w
    have hexp : AnalyticAt ℂ (fun u : ℂ ↦ Complex.exp (y i * u)) w := by
      have hm : AnalyticAt ℂ (fun u : ℂ ↦ y i * u) w := analyticAt_const.mul analyticAt_id
      simpa [Function.comp_def] using hm.cexp
    exact hP.mul hexp
  have hM : ∀ i : Fin N, ∀ w : ℂ, ‖w‖ ≤ R → ‖φ i w‖ ≤ M_P i * Real.exp (‖y i‖ * R) :=
    fun i w hw ↦ by
    simp only [φ, norm_mul, Complex.norm_exp]
    have hre : (y i * w).re ≤ ‖y i‖ * R := by
      calc (y i * w).re ≤ ‖y i * w‖ := Complex.re_le_norm _
        _ = ‖y i‖ * ‖w‖ := norm_mul _ _
        _ ≤ ‖y i‖ * R := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    exact mul_le_mul (hMP i w hw) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le
      ((norm_nonneg _).trans (hMP i w hw))
  exact norm_det_analytic_le_schwarz φ hr hrR hφ z hz _ hM

/-- **Exponential-polynomial Schwarz interpolation-determinant minorant (Hadamard form)**:
replacing $N!$ by $(\sqrt{N})^N$,
$$\Bigl\lVert \det_{i, j}\bigl(P_i(z_j) e^{y_i z_j}\bigr) \Bigr\rVert \le
  \left(\frac{r}{R}\right)^{\binom{N}{2}} (\sqrt{N})^N
  \prod_{i=0}^{N-1} \bigl(M_{P, i} e^{\lVert y_i \rVert R}\bigr).$$ -/
theorem norm_det_exp_poly_minorant_hadamard {N : ℕ} (P : Fin N → ℂ[X]) (y z : Fin N → ℂ)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hz : ∀ j : Fin N, ‖z j‖ ≤ r)
    (M_P : Fin N → ℝ) (hMP : ∀ i : Fin N, ∀ w : ℂ, ‖w‖ ≤ R → ‖(P i).eval w‖ ≤ M_P i) :
    ‖(Matrix.of fun i j : Fin N ↦ (P i).eval (z j) * Complex.exp (y i * z j)).det‖ ≤
      (r / R) ^ (N.choose 2) * (Real.sqrt N) ^ N *
        ∏ i : Fin N, (M_P i * Real.exp (‖y i‖ * R)) := by
  let φ : Fin N → ℂ → ℂ := fun i w ↦ (P i).eval w * Complex.exp (y i * w)
  have hφ : ∀ i : Fin N, AnalyticOnNhd ℂ (φ i) (Metric.closedBall 0 R) := fun i w _ ↦ by
    have hP : AnalyticAt ℂ (fun u : ℂ ↦ (P i).eval u) w := analyticAt_poly_eval (P i) w
    have hexp : AnalyticAt ℂ (fun u : ℂ ↦ Complex.exp (y i * u)) w := by
      have hm : AnalyticAt ℂ (fun u : ℂ ↦ y i * u) w := analyticAt_const.mul analyticAt_id
      simpa [Function.comp_def] using hm.cexp
    exact hP.mul hexp
  have hM : ∀ i : Fin N, ∀ w : ℂ, ‖w‖ ≤ R → ‖φ i w‖ ≤ M_P i * Real.exp (‖y i‖ * R) :=
    fun i w hw ↦ by
    simp only [φ, norm_mul, Complex.norm_exp]
    have hre : (y i * w).re ≤ ‖y i‖ * R := by
      calc (y i * w).re ≤ ‖y i * w‖ := Complex.re_le_norm _
        _ = ‖y i‖ * ‖w‖ := norm_mul _ _
        _ ≤ ‖y i‖ * R := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    exact mul_le_mul (hMP i w hw) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le
      ((norm_nonneg _).trans (hMP i w hw))
  exact norm_det_analytic_le_schwarz_hadamard φ hr hrR hφ z hz _ hM

/-- **Exponential-polynomial Schwarz minorant with explicit coefficient norm bound**:
bounding $\lVert P_i(w) \rVert \le \sum_k \lVert \mathrm{coeff}_k(P_i) \rVert R^k$ on
$\lVert w \rVert \le R$. -/
theorem norm_det_exp_poly_minorant_coeff {N : ℕ} (P : Fin N → ℂ[X]) (y z : Fin N → ℂ)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hz : ∀ j : Fin N, ‖z j‖ ≤ r) :
    ‖(Matrix.of fun i j : Fin N ↦ (P i).eval (z j) * Complex.exp (y i * z j)).det‖ ≤
      (r / R) ^ (N.choose 2) * (N.factorial : ℝ) *
        ∏ i : Fin N,
          ((∑ k ∈ (P i).support, ‖(P i).coeff k‖ * R ^ k) * Real.exp (‖y i‖ * R)) := by
  refine norm_det_exp_poly_minorant P y z hr hrR hz _ fun i w hw ↦ ?_
  rw [Polynomial.eval_eq_sum]
  calc ‖∑ k ∈ (P i).support, (P i).coeff k * w ^ k‖
      ≤ ∑ k ∈ (P i).support, ‖(P i).coeff k * w ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ (P i).support, ‖(P i).coeff k‖ * R ^ k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hw k) (norm_nonneg _)

/-! ### Non-degenerate Consistency Witnesses -/

example :
    ((2 : ℕ).choose 2 : ℕ∞) ≤
      analyticOrderAt
        (fun ζ : ℂ ↦
          (Matrix.of fun i j : Fin 2 ↦
            (if i = 0 then fun w : ℂ ↦ w else Complex.exp) (ζ * (![1, 2] j))).det) 0 := by
  refine choose_two_le_analyticOrderAt_det _ (fun i ↦ ?_) ![1, 2]
  fin_cases i
  · exact analyticAt_id
  · exact Complex.differentiable_exp.analyticAt 0

example :
    ‖(Matrix.of fun i j : Fin 2 ↦
        (if i = 0 then (1 : ℂ[X]) else Polynomial.X).eval (![0, 1] j) *
          Complex.exp (![0, 1] i * ![0, 1] j)).det‖ ≤
      ((1 : ℝ) / 2) ^ ((2 : ℕ).choose 2) * ((2 : ℕ).factorial : ℝ) *
        ∏ i : Fin 2,
          ((if i = 0 then (1 : ℝ) else 2) * Real.exp (‖![0, (1 : ℂ)] i‖ * 2)) := by
  refine norm_det_exp_poly_minorant
    (fun i ↦ if i = 0 then 1 else Polynomial.X) ![0, 1] ![0, 1]
    zero_lt_one (by norm_num) (fun j ↦ by fin_cases j <;> norm_num)
    (fun i ↦ if i = 0 then 1 else 2) (fun i w hw ↦ ?_)
  fin_cases i <;> simp [hw]

example :
    ‖(Matrix.of fun i j : Fin 2 ↦
        (descPochhammer ℂ (i : ℕ)).eval (![0, 1] j)).det‖ ≤
      ∏ i : Fin 2, √(∑ j : Fin 2, ‖![(0 : ℂ), 1] j‖ ^ (2 * (i : ℕ))) := by
  rw [det_descPochhammer_eval_eq_vandermonde (K := ℂ) ![0, 1]]
  exact norm_det_vandermonde_le_hadamard ![0, 1]

end PaperLib.NumberTheory.DiophantineApproximation.LinearFormsCore
