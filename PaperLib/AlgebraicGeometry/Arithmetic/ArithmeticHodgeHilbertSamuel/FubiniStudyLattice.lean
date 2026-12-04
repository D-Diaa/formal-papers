module

public import PaperLib.AlgebraicGeometry.Arithmetic.ArithmeticHodgeHilbertSamuel.HilbertSamuelAsymptotic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Fubini–Study Monomial Lattice and Exact Arithmetic Volume on $\mathbb{P}^1_{\mathbb{Z}}$

Concrete geometry-of-numbers realization of the Fubini–Study metrized line bundle
$\overline{\mathcal{O}(1)}_{\mathrm{FS}}$ on $\mathbb{P}^1_{\mathbb{Z}}$:
the diagonal $L^2$-norm monomial lattices `fubiniStudyMonomialLattice m`, their exact covolumes
and arithmetic Euler characteristics, Stirling/MVT asymptotics for $\widehat{\chi}$, maximal
successive-minimum bound $\lambda_{m+1} \le 1$, Gromov $L^2$-to-$L^\infty$ transfer, and the
exact arithmetic volume $\widehat{\mathrm{vol}}(\overline{\mathcal{O}(1)}_{\mathrm{FS}}) = 1/2$.

All declarations are proved unconditionally under standard Lean axioms.
-/

public section

open Filter MeasureTheory Module Set Submodule
open scoped Matrix Pointwise Topology ENNReal

namespace PaperLib.AlgebraicGeometry.Arakelov

/-! ## Section 4: Concrete Witness — Fubini–Study Monomial Lattice on $\mathbb{P}^1_{\mathbb{Z}}$ -/

section FubiniStudyP1

/-- Diagonal Fubini–Study $L^2$-norm matrix on $H^0(\mathbb{P}^1_{\mathbb{Z}}, \mathcal{O}(m))$,
with entries $\bigl((m + 1) \binom{m}{k}\bigr)^{-1/2}$. -/
noncomputable def fubiniStudyBasisMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal fun k : Fin (m + 1) ↦ (Real.sqrt (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)))⁻¹

/-- Definitional unfolding of `fubiniStudyBasisMatrix`. -/
theorem fubiniStudyBasisMatrix_def (m : ℕ) : fubiniStudyBasisMatrix m =
    Matrix.diagonal fun k : Fin (m + 1) ↦
      (Real.sqrt (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)))⁻¹ := by rfl

private theorem fubiniStudy_diag_pos (m : ℕ) (k : Fin (m + 1)) :
    0 < (Real.sqrt (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)))⁻¹ := by
  have : (0 : ℝ) < (Nat.choose m k : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.2)
  positivity

/-- Determinant of `fubiniStudyBasisMatrix m`. -/
theorem det_fubiniStudyBasisMatrix (m : ℕ) : (fubiniStudyBasisMatrix m).det =
    ∏ k : Fin (m + 1), (Real.sqrt (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)))⁻¹ := by
  rw [fubiniStudyBasisMatrix_def, Matrix.det_diagonal]

/-- Positivity of `(fubiniStudyBasisMatrix m).det`. -/
theorem det_fubiniStudyBasisMatrix_pos (m : ℕ) : 0 < (fubiniStudyBasisMatrix m).det := by
  rw [det_fubiniStudyBasisMatrix]; exact Finset.prod_pos fun k _ ↦ fubiniStudy_diag_pos m k

/-- Nonvanishing of `(fubiniStudyBasisMatrix m).det`. -/
theorem det_fubiniStudyBasisMatrix_ne_zero (m : ℕ) : (fubiniStudyBasisMatrix m).det ≠ 0 :=
  (det_fubiniStudyBasisMatrix_pos m).ne'

/-- Euclidean lattice $H^0(\mathbb{P}^1_{\mathbb{Z}}, \overline{\mathcal{O}(m)}_{\mathrm{FS}})$,
spanned over $\mathbb{Z}$ by the columns of `fubiniStudyBasisMatrix m`. -/
noncomputable def fubiniStudyMonomialLattice (m : ℕ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin (m + 1))) :=
  Submodule.span ℤ
    (Set.range fun k : Fin (m + 1) ↦ WithLp.toLp 2 ((fubiniStudyBasisMatrix m).col k))

/-- Definitional unfolding of `fubiniStudyMonomialLattice`. -/
theorem fubiniStudyMonomialLattice_def (m : ℕ) :
    fubiniStudyMonomialLattice m =
      Submodule.span ℤ (Set.range fun k : Fin (m + 1) ↦
        WithLp.toLp 2 ((fubiniStudyBasisMatrix m).col k)) := by rfl

private noncomputable def fubiniStudyBasis (m : ℕ) :
    Module.Basis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
  (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.unitsSMul fun k ↦
    Units.mk0 _ (fubiniStudy_diag_pos m k).ne'

private theorem fubiniStudyBasis_apply (m : ℕ) (k : Fin (m + 1)) :
    fubiniStudyBasis m k = WithLp.toLp 2 ((fubiniStudyBasisMatrix m).col k) := by
  ext i
  simp only [fubiniStudyBasis, Module.Basis.unitsSMul_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, fubiniStudyBasisMatrix_def, Matrix.col_apply,
    Matrix.diagonal_apply]
  by_cases h : i = k
  · subst h; simp [Units.smul_def]
  · simp [h]

private theorem fubiniStudyMonomialLattice_eq_span_basis (m : ℕ) :
    fubiniStudyMonomialLattice m = Submodule.span ℤ (Set.range (fubiniStudyBasis m)) := by
  rw [fubiniStudyMonomialLattice_def]
  congr 1; ext x; simp [fubiniStudyBasis_apply]

/-- Discreteness of `fubiniStudyMonomialLattice m`. -/
theorem discreteTopology_fubiniStudyMonomialLattice (m : ℕ) :
    DiscreteTopology (fubiniStudyMonomialLattice m) := by
  rw [fubiniStudyMonomialLattice_eq_span_basis]
  infer_instance

/-- Full-rank $\mathbb{Z}$-lattice property of `fubiniStudyMonomialLattice m`. -/
theorem isZLattice_fubiniStudyMonomialLattice (m : ℕ)
    [DiscreteTopology (fubiniStudyMonomialLattice m)] :
    IsZLattice ℝ (fubiniStudyMonomialLattice m) := by
  refine ⟨?_⟩
  rw [fubiniStudyMonomialLattice_eq_span_basis]
  exact ZSpan.span_top (fubiniStudyBasis m)

/-- Exact covolume of `fubiniStudyMonomialLattice m`. -/
theorem covolume_fubiniStudyMonomialLattice (m : ℕ) :
    ZLattice.covolume (fubiniStudyMonomialLattice m) volume =
      ∏ k : Fin (m + 1), (Real.sqrt (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)))⁻¹ := by
  have : DiscreteTopology (fubiniStudyMonomialLattice m) :=
    discreteTopology_fubiniStudyMonomialLattice m
  have : IsZLattice ℝ (fubiniStudyMonomialLattice m) :=
    isZLattice_fubiniStudyMonomialLattice m
  have hprod_pos : 0 < ∏ k : Fin (m + 1),
      (Real.sqrt (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)))⁻¹ :=
    Finset.prod_pos fun k _ ↦ fubiniStudy_diag_pos m k
  have hsq : ZLattice.covolume (fubiniStudyMonomialLattice m) volume ^ 2 =
      (∏ k : Fin (m + 1), (Real.sqrt (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)))⁻¹) ^ 2 := by
    rw [fubiniStudyMonomialLattice_eq_span_basis, ZLattice.covolume_span_sq_eq_det_gram]
    have hgram : Matrix.of (fun i j : Fin (m + 1) ↦
        @inner ℝ _ _ (fubiniStudyBasis m i) (fubiniStudyBasis m j)) =
        Matrix.diagonal fun k : Fin (m + 1) ↦
          ((Real.sqrt (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)))⁻¹) ^ 2 := by
      ext i j
      simp only [Matrix.of_apply, Matrix.diagonal_apply, fubiniStudyBasis_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        fubiniStudyBasisMatrix_def, Matrix.col_apply]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp [sq]
        · intro k _ hki; simp [hki]
        · intro h; exact absurd (Finset.mem_univ i) h
      · simp only [hij, ↓reduceIte]
        rw [Finset.sum_eq_zero]
        intro k _
        by_cases hkj : k = j
        · subst hkj; simp [Ne.symm hij]
        · simp [hkj]
    rw [show (Matrix.gram ℝ (fubiniStudyBasis m)) = Matrix.of (fun i j : Fin (m + 1) ↦
        @inner ℝ _ _ (fubiniStudyBasis m i) (fubiniStudyBasis m j)) from rfl,
      hgram, Matrix.det_diagonal, Finset.prod_pow]
  exact (pow_left_inj₀ (ZLattice.covolume_pos (fubiniStudyMonomialLattice m) volume).le
    hprod_pos.le two_ne_zero).mp hsq

/-- Exact formula for `arithEulerChar` of `fubiniStudyMonomialLattice m`. -/
theorem arithEulerChar_fubiniStudyMonomialLattice (m : ℕ) :
    arithEulerChar (fubiniStudyMonomialLattice m) volume =
      ((m + 1 : ℕ) : ℝ) / 2 * Real.log (m + 1 : ℝ) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range (m + 1), Real.log (Nat.choose m k : ℝ) := by
  rw [arithEulerChar_def (fubiniStudyMonomialLattice m) volume, covolume_fubiniStudyMonomialLattice,
    Real.log_prod fun k _ ↦ (fubiniStudy_diag_pos m k).ne', ← Finset.sum_neg_distrib]
  have hterm : ∀ k : Fin (m + 1),
      -Real.log ((Real.sqrt (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)))⁻¹) =
        (1 / 2 : ℝ) * Real.log (m + 1 : ℝ) + (1 / 2 : ℝ) * Real.log (Nat.choose m k : ℝ) := by
    intro k
    have hch : (0 : ℝ) < (Nat.choose m k : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.2)
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [Real.log_inv, neg_neg, Real.log_sqrt (mul_nonneg hm1.le hch.le),
      Real.log_mul hm1.ne' hch.ne']; push_cast; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k ↦ Real.log (Nat.choose m k : ℝ))]; ring

private theorem sum_log_choose_eq (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), Real.log (Nat.choose m k : ℝ) =
      ((m + 1 : ℕ) : ℝ) * Real.log (m.factorial : ℝ) -
        2 * ∑ k ∈ Finset.range (m + 1), Real.log (k.factorial : ℝ) := by
  have hterm : ∀ k ∈ Finset.range (m + 1), Real.log (Nat.choose m k : ℝ) =
      Real.log (m.factorial : ℝ) - Real.log (k.factorial : ℝ) -
        Real.log ((m - k).factorial : ℝ) := fun k hk ↦ by
    have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hprod : ((Nat.choose m k : ℝ) * (k.factorial : ℝ)) * ((m - k).factorial : ℝ) =
        (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hc : (0 : ℝ) < (Nat.choose m k : ℝ) := by exact_mod_cast Nat.choose_pos hkm
    have hf1 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hf2 : (0 : ℝ) < ((m - k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m - k)
    have hlog := congrArg Real.log hprod
    rw [Real.log_mul (mul_pos hc hf1).ne' hf2.ne', Real.log_mul hc.ne' hf1.ne'] at hlog; linarith
  have hrefl : ∑ k ∈ Finset.range (m + 1), Real.log ((m - k).factorial : ℝ) =
      ∑ k ∈ Finset.range (m + 1), Real.log (k.factorial : ℝ) := by
    simpa [Nat.succ_sub_succ_eq_sub] using
      Finset.sum_range_reflect (fun k ↦ Real.log (k.factorial : ℝ)) (m + 1)
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, hrefl]; ring

private theorem log_factorial_bounds (n : ℕ) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) ∧
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n - n + (1 / 2 : ℝ) * Real.log n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · constructor
    · have := Stirling.le_log_factorial_stirling hn.ne'
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      have : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
      linarith
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hant : Real.log (Stirling.stirlingSeq (k + 1)) ≤ Real.log (Stirling.stirlingSeq 1) :=
        Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
      have h1 : Real.log (Stirling.stirlingSeq 1) = 1 - Real.log 2 / 2 := by
        rw [Stirling.stirlingSeq_one, Real.log_div (Real.exp_pos 1).ne'
          (Real.sqrt_pos.mpr zero_lt_two).ne', Real.log_exp, Real.log_sqrt zero_le_two]
      have hform := Stirling.log_stirlingSeq_formula (k + 1)
      have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [Real.log_mul two_ne_zero hn_pos.ne',
        Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hform
      linarith

private theorem mvt_mul_log_step (k : ℕ) (hk : 1 ≤ k) :
    let F : ℝ → ℝ := fun x ↦ x ^ 2 / 2 * Real.log x - x ^ 2 / 4
    (k : ℝ) * Real.log k ≤ F (k + 1 : ℝ) - F (k : ℝ) ∧
    F (k + 1 : ℝ) - F (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by
  intro F
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hderiv : ∀ x ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1), HasDerivAt F (x * Real.log x) x :=
    fun x hx ↦ by
      have hx_pos : 0 < x := lt_trans hk_pos hx.1
      convert ((((hasDerivAt_pow 2 x).div_const 2).mul (Real.hasDerivAt_log hx_pos.ne')).sub
        ((hasDerivAt_pow 2 x).div_const 4)) using 1
      field_simp [hx_pos.ne']; ring
  have hcont : ContinuousOn F (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := fun x hx ↦
    ((((continuousAt_id.pow 2).div_const 2).mul
      (Real.continuousAt_log (lt_of_lt_of_le hk_pos hx.1).ne')).sub
      ((continuousAt_id.pow 2).div_const 4)).continuousWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope F (fun x ↦ x * Real.log x) (lt_add_one (k : ℝ)) hcont hderiv
  rw [show (k : ℝ) + 1 - (k : ℝ) = 1 by ring, div_one] at hslope
  have hlog_k : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hlog_c : Real.log (k : ℝ) ≤ Real.log c := Real.log_le_log hk_pos hc.1.le
  have hlog_k1 : Real.log c ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_le_log (lt_of_lt_of_le hk_pos hc.1.le) hc.2.le
  rw [← hslope]
  exact ⟨mul_le_mul hc.1.le hlog_c hlog_k (lt_of_lt_of_le hk_pos hc.1.le).le,
    by push_cast; exact mul_le_mul hc.2.le hlog_k1 (le_trans hlog_k hlog_c) (by positivity)⟩

private theorem sum_mul_log_bounds (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ 2 / 2 * Real.log m - (m : ℝ) ^ 2 / 4 + 1 / 4 ≤
      ∑ k ∈ Finset.range (m + 1), (k : ℝ) * Real.log k ∧
    ∑ k ∈ Finset.range (m + 1), (k : ℝ) * Real.log k ≤
      (m : ℝ) ^ 2 / 2 * Real.log m - (m : ℝ) ^ 2 / 4 + 1 / 4 + (m : ℝ) * Real.log m := by
  let F : ℝ → ℝ := fun x ↦ x ^ 2 / 2 * Real.log x - x ^ 2 / 4
  have htele : ∑ k ∈ Finset.Ico 1 m, (F ((k + 1 : ℕ) : ℝ) - F (k : ℝ)) =
      (m : ℝ) ^ 2 / 2 * Real.log m - (m : ℝ) ^ 2 / 4 + 1 / 4 := by
    have := Finset.sum_Ico_sub (fun k : ℕ ↦ F (k : ℝ)) hm
    simp only [Nat.cast_one, F, Real.log_one] at this ⊢; linarith
  have hsum_ico : ∑ k ∈ Finset.range (m + 1), (k : ℝ) * Real.log k =
      ∑ k ∈ Finset.Ico 1 m, (k : ℝ) * Real.log k + (m : ℝ) * Real.log m := by
    rw [Finset.sum_range_succ, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hm]; simp
  have hsum_shift : ∑ k ∈ Finset.Ico 1 m, ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.range (m + 1), (k : ℝ) * Real.log k := by
    have h1 : ∑ k ∈ Finset.Ico 1 m, ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) =
        ∑ k ∈ Finset.Ico 2 (m + 1), (k : ℝ) * Real.log k :=
      Finset.sum_bij (fun k _ ↦ k + 1) (fun _ hk ↦ by simp only [Finset.mem_Ico] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun b hb ↦ ⟨b - 1, Finset.mem_Ico.mpr (by simp only [Finset.mem_Ico] at hb; omega),
          by simp only [Finset.mem_Ico] at hb; omega⟩) (fun _ _ ↦ rfl)
    rw [h1]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp [Finset.sum_range_succ]
    · have hcon := Finset.sum_Ico_consecutive (f := fun k : ℕ ↦ (k : ℝ) * Real.log k)
        (Nat.zero_le 2) (by omega : 2 ≤ m + 1)
      have h02 : ∑ k ∈ Finset.Ico (0 : ℕ) 2, (k : ℝ) * Real.log k = 0 := by
        rw [show Finset.Ico (0 : ℕ) 2 = {0, 1} by decide]; simp
      rw [Finset.range_eq_Ico, ← hcon, h02, zero_add]
  refine ⟨?_, ?_⟩
  · rw [← htele, ← hsum_shift]
    exact Finset.sum_le_sum fun k hk ↦ by
      simpa [F] using (mvt_mul_log_step k (Finset.mem_Ico.mp hk).1).2
  · rw [hsum_ico, ← htele]
    have hle : ∑ k ∈ Finset.Ico 1 m, (k : ℝ) * Real.log k ≤
        ∑ k ∈ Finset.Ico 1 m, (F ((k + 1 : ℕ) : ℝ) - F (k : ℝ)) :=
      Finset.sum_le_sum fun k hk ↦ by
        simpa [F] using (mvt_mul_log_step k (Finset.mem_Ico.mp hk).1).1
    linarith

private theorem log_natCast_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hn)

private theorem tendsto_log_nat_div_self :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop

private theorem sum_log_choose_bounds (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) * (m : ℝ) ^ 2 - (2 * (m : ℝ) + 1) * Real.log m - 2 * (m : ℝ) - 5 / 2 ≤
      ∑ k ∈ Finset.range (m + 1), Real.log (Nat.choose m k : ℝ) ∧
    ∑ k ∈ Finset.range (m + 1), Real.log (Nat.choose m k : ℝ) ≤
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 + (3 / 2 * (m : ℝ) + 1 / 2) * Real.log m + (m : ℝ) + 1 / 2 := by
  rw [sum_log_choose_eq]
  have hsum_k : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 :=
    fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum_klog := sum_mul_log_bounds m hm
  have hfac_lb : (m : ℝ) ^ 2 / 2 * Real.log m - 3 / 4 * (m : ℝ) ^ 2 - (m : ℝ) / 2 + 1 / 4 ≤
      ∑ k ∈ Finset.range (m + 1), Real.log (k.factorial : ℝ) := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (m + 1)) ↦ (log_factorial_bounds k).1
    rw [Finset.sum_sub_distrib, hsum_k m] at h1; linarith [hsum_klog.1]
  have hfac_ub : ∑ k ∈ Finset.range (m + 1), Real.log (k.factorial : ℝ) ≤
      (m : ℝ) ^ 2 / 2 * Real.log m - 3 / 4 * (m : ℝ) ^ 2 - (m : ℝ) / 2 + 1 / 4 +
        (m : ℝ) * Real.log m + ((m : ℝ) + 1) * ((1 / 2 : ℝ) * Real.log m + 1) := by
    have h1 : ∑ k ∈ Finset.range (m + 1), Real.log (k.factorial : ℝ) ≤
        ∑ k ∈ Finset.range (m + 1),
          (((k : ℝ) * Real.log k - k) + ((1 / 2 : ℝ) * Real.log k + 1)) :=
      Finset.sum_le_sum fun k _ ↦ by linarith [(log_factorial_bounds k).2]
    have h2 : ∑ k ∈ Finset.range (m + 1), ((1 / 2 : ℝ) * Real.log k + 1) ≤
        ((m : ℝ) + 1) * ((1 / 2 : ℝ) * Real.log m + 1) := by
      calc ∑ k ∈ Finset.range (m + 1), ((1 / 2 : ℝ) * Real.log k + 1)
          ≤ ∑ _ ∈ Finset.range (m + 1), ((1 / 2 : ℝ) * Real.log m + 1) :=
            Finset.sum_le_sum fun k hk ↦ by
              have hlog_le : Real.log (k : ℝ) ≤ Real.log (m : ℝ) := by
                rcases Nat.eq_zero_or_pos k with rfl | hkp
                · simp [log_natCast_nonneg m]
                · exact Real.log_le_log (by exact_mod_cast hkp)
                    (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk))
              linarith
        _ = ((m : ℝ) + 1) * ((1 / 2 : ℝ) * Real.log m + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_k m] at h1; linarith [hsum_klog.2]
  have hm_lb := mul_le_mul_of_nonneg_left (log_factorial_bounds m).1 (Nat.cast_nonneg (m + 1))
  have hm_ub := mul_le_mul_of_nonneg_left (log_factorial_bounds m).2 (Nat.cast_nonneg (m + 1))
  push_cast at hm_lb hm_ub ⊢; constructor <;> linarith

private theorem tendsto_log_add_one_div_self :
    Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 0) := by
  have hshift := tendsto_log_nat_div_self.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / (m : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat 1)
    exact h1.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      field_simp [this.ne'])
  have hmul : Tendsto (fun m : ℕ ↦
      Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * (((m : ℝ) + 1) / (m : ℝ)))
      atTop (𝓝 0) := by simpa using hshift.mul hratio
  exact hmul.congr' ((eventually_ge_atTop 1).mono fun m _ ↦ by
    have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    push_cast; field_simp [this.ne'])

/-- Exact arithmetic Hilbert–Samuel limit for `fubiniStudyMonomialLattice` on
$\mathbb{P}^1_{\mathbb{Z}}$: $\lim_{m \to \infty} 2 \widehat{\chi}(\Lambda_m^{\mathrm{FS}}) / m^2
= 1 / 2$. -/
theorem tendsto_arithEulerChar_fubiniStudyMonomialLattice :
    Tendsto
      (fun m : ℕ ↦ (2 : ℝ) * arithEulerChar (fubiniStudyMonomialLattice m) volume / ((m : ℝ) ^ 2))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hinv := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hdiv_sq : ∀ {f : ℕ → ℝ}, Tendsto (fun m : ℕ ↦ f m / (m : ℝ)) atTop (𝓝 0) →
      Tendsto (fun m : ℕ ↦ f m / ((m : ℝ) ^ 2)) atTop (𝓝 0) := fun {f} hf ↦
    (by simpa using hf.mul hinv : Tendsto (fun m : ℕ ↦ (f m / (m : ℝ)) * ((1 : ℝ) / (m : ℝ)))
      atTop (𝓝 0)).congr fun m ↦ by ring
  let lb : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) - 2 * (Real.log (m : ℝ) / (m : ℝ)) -
    Real.log (m : ℝ) / ((m : ℝ) ^ 2) - 2 * ((1 : ℝ) / (m : ℝ)) -
    (5 / 2 : ℝ) * ((1 : ℝ) / ((m : ℝ) ^ 2))
  let ub : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) + Real.log ((m : ℝ) + 1) / (m : ℝ) +
    Real.log ((m : ℝ) + 1) / ((m : ℝ) ^ 2) + (3 / 2 : ℝ) * (Real.log (m : ℝ) / (m : ℝ)) +
    (1 / 2 : ℝ) * (Real.log (m : ℝ) / ((m : ℝ) ^ 2)) + (1 : ℝ) / (m : ℝ) +
    (1 / 2 : ℝ) * ((1 : ℝ) / ((m : ℝ) ^ 2))
  have hlb : Tendsto lb atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa [lb] using ((((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      (tendsto_log_nat_div_self.const_mul 2)).sub (hdiv_sq tendsto_log_nat_div_self)).sub
      (hinv.const_mul 2)).sub ((hdiv_sq hinv).const_mul (5 / 2 : ℝ))
  have hub : Tendsto ub atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa [ub] using ((((((tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      tendsto_log_add_one_div_self).add (hdiv_sq tendsto_log_add_one_div_self)).add
      (tendsto_log_nat_div_self.const_mul (3 / 2 : ℝ))).add
      ((hdiv_sq tendsto_log_nat_div_self).const_mul (1 / 2 : ℝ))).add hinv).add
      ((hdiv_sq hinv).const_mul (1 / 2 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb hub ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hlog1 : 0 ≤ ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have hch := (sum_log_choose_bounds m hm).1
    rw [arithEulerChar_fubiniStudyMonomialLattice]
    calc lb m = ((1 / 2 : ℝ) * (m : ℝ) ^ 2 - (2 * (m : ℝ) + 1) * Real.log m - 2 * (m : ℝ) -
            5 / 2) / ((m : ℝ) ^ 2) := by simp only [lb]; field_simp [hm_pos.ne']; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by push_cast; linarith) (sq_nonneg (m : ℝ))
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hch := (sum_log_choose_bounds m hm).2
    rw [arithEulerChar_fubiniStudyMonomialLattice]
    calc _ ≤ ((1 / 2 : ℝ) * (m : ℝ) ^ 2 + ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) +
              (3 / 2 * (m : ℝ) + 1 / 2) * Real.log m + (m : ℝ) + 1 / 2) / ((m : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (by push_cast; linarith) (sq_nonneg (m : ℝ))
      _ = ub m := by simp only [ub]; field_simp [hm_pos.ne']; ring

/-- Maximal successive minimum of `fubiniStudyMonomialLattice m` is at most $1$. -/
theorem maxSuccessiveMin_fubiniStudyMonomialLattice_le_one (m : ℕ) :
    maxSuccessiveMin (fubiniStudyMonomialLattice m) (euclideanUnitBall (m + 1)) ≤ 1 := by
  let v : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))) →
      EuclideanSpace ℝ (Fin (m + 1)) :=
    fun j ↦ WithLp.toLp 2 ((fubiniStudyBasisMatrix m).col (j.cast finrank_euclideanSpace_fin))
  have hv_li : LinearIndependent ℝ v :=
    ((Matrix.linearIndependent_cols_of_det_ne_zero (det_fubiniStudyBasisMatrix_ne_zero m)).map'
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.toLinearEquiv.toLinearMap
        (LinearEquiv.ker _)).comp
      (Fin.castOrderIso finrank_euclideanSpace_fin)
      (Fin.castOrderIso finrank_euclideanSpace_fin).injective
  have hv_mem : ∀ j, v j ∈ fubiniStudyMonomialLattice m := fun j ↦ by
    rw [fubiniStudyMonomialLattice_def]
    exact Submodule.subset_span ⟨j.cast finrank_euclideanSpace_fin, rfl⟩
  have hv_ball : ∀ j, v j ∈ (1 : ℝ) •
      (euclideanUnitBall (m + 1) : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
    intro j; rw [one_smul]; change v j ∈ euclideanUnitBall (m + 1)
    rw [mem_euclideanUnitBall, EuclideanSpace.norm_eq]
    let k : Fin (m + 1) := j.cast finrank_euclideanSpace_fin
    have hsum : ∑ i : Fin (m + 1), ‖(v j) i‖ ^ 2 =
        ((Real.sqrt (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)))⁻¹) ^ 2 := by
      rw [Finset.sum_eq_single k]
      · simp [v, k, fubiniStudyBasisMatrix_def, Matrix.col_apply,
          abs_of_nonneg (Real.sqrt_nonneg _)]
      · intro i _ hik; simp [v, k, fubiniStudyBasisMatrix_def, Matrix.col_apply, hik]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hsum, Real.sqrt_sq (fubiniStudy_diag_pos m k).le]
    have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have h2 : (1 : ℝ) ≤ (Nat.choose m k : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.2)
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by nlinarith))
  exact maxSuccessiveMin_le_of_basis (fubiniStudyMonomialLattice m) zero_le_one hv_li hv_mem hv_ball

/-- Gromov $L^2$-to-$L^\infty$ Hilbert–Samuel limit on $\mathbb{P}^1_{\mathbb{Z}}$ for convex
bodies $K_m$ with $(m + 1)^{-1/2} \overline{B}_{m + 1} \subseteq K_m \subseteq
\overline{B}_{m + 1}$. -/
theorem tendsto_h0Hat_fubiniStudyMonomialLattice_of_gromov
    (K : ∀ m, ConvexBody (EuclideanSpace ℝ (Fin (m + 1))))
    (hgromov : ∀ᶠ m in atTop,
      (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ • euclideanUnitBall (m + 1) ≤ K m ∧
      K m ≤ (1 : ℝ) • euclideanUnitBall (m + 1)) :
    Tendsto
      (fun m : ℕ ↦ (2 : ℝ) * h0Hat (fubiniStudyMonomialLattice m) (K m) / ((m : ℝ) ^ 2))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have : ∀ m, DiscreteTopology (fubiniStudyMonomialLattice m) :=
    discreteTopology_fubiniStudyMonomialLattice
  have : ∀ m, IsZLattice ℝ (fubiniStudyMonomialLattice m) :=
    fun m ↦ isZLattice_fubiniStudyMonomialLattice m
  have hr_growth : ∃ C_r > 0, ∀ᶠ m in atTop, ((m + 1 : ℕ) : ℝ) ≤ C_r * (m : ℝ) ^ 1 :=
    ⟨2, by norm_num, (eventually_ge_atTop 1).mono fun m hm ↦ by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      push_cast; linarith⟩
  have hC_subexp : Tendsto (fun m : ℕ ↦ Real.log (Real.sqrt ((m + 1 : ℕ) : ℝ)) / (m : ℝ))
      atTop (𝓝 0) :=
    (by simpa using tendsto_log_add_one_div_self.const_mul (1 / 2 : ℝ) :
      Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * (Real.log ((m : ℝ) + 1) / (m : ℝ))) atTop (𝓝 0)).congr
      fun m ↦ by rw [Real.log_sqrt (Nat.cast_nonneg _)]; push_cast; ring
  have hlam_subexp : Tendsto (fun m : ℕ ↦ Real.log (1 + ((m + 1 : ℕ) : ℝ) ^ 2 *
      maxSuccessiveMin (fubiniStudyMonomialLattice m) (euclideanUnitBall (m + 1))) /
      (m : ℝ)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun m : ℕ ↦
        Real.log 2 / (m : ℝ) + (2 : ℝ) * (Real.log ((m : ℝ) + 1) / (m : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add
        (tendsto_log_add_one_div_self.const_mul (2 : ℝ))
    have hub : Tendsto (fun m : ℕ ↦ Real.log (2 * ((m : ℝ) + 1) ^ 2) / (m : ℝ)) atTop (𝓝 0) :=
      hsum.congr fun m ↦ by
        rw [Real.log_mul two_ne_zero (pow_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1) 2).ne',
          Real.log_pow]; push_cast; ring
    refine squeeze_zero' ?_ ?_ hub
    · filter_upwards [eventually_ge_atTop 1] with m _
      refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg m)
      have := maxSuccessiveMin_nonneg (fubiniStudyMonomialLattice m)
        (euclideanUnitBall (m + 1))
      nlinarith [sq_nonneg ((m + 1 : ℕ) : ℝ)]
    · filter_upwards [eventually_ge_atTop 1] with m _
      refine div_le_div_of_nonneg_right (Real.log_le_log (by
        have := maxSuccessiveMin_nonneg (fubiniStudyMonomialLattice m)
          (euclideanUnitBall (m + 1)); positivity) ?_) (Nat.cast_nonneg m)
      have := maxSuccessiveMin_fubiniStudyMonomialLattice_le_one m
      have hsq : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      push_cast; nlinarith
  have hchi : Tendsto
      (arithVolumeSeq 1 (fun m ↦ arithEulerChar (fubiniStudyMonomialLattice m) volume))
      atTop (𝓝 (1 / 2 : ℝ)) :=
    tendsto_arithEulerChar_fubiniStudyMonomialLattice.congr fun m ↦ by
      simp [arithVolumeSeq_def, Nat.factorial]
  exact (tendsto_h0Hat_of_tendsto_arithEulerChar (d := 1) fubiniStudyMonomialLattice K hr_growth
    (Eventually.of_forall fun _ ↦ Real.sqrt_pos.mpr (by positivity)) zero_lt_one hgromov hC_subexp
    hlam_subexp hchi).congr fun m ↦ by simp [arithVolumeSeq_def, Nat.factorial]

/-- Exact arithmetic Hilbert–Samuel limit for the Fubini–Study unit ball on
$\mathbb{P}^1_{\mathbb{Z}}$: $\lim_{m \to \infty} 2 \widehat{h}^0(\Lambda_m^{\mathrm{FS}},
\overline{B}_{m + 1}) / m^2 = 1 / 2$. -/
theorem tendsto_h0Hat_fubiniStudyMonomialLattice :
    Tendsto (fun m : ℕ ↦ (2 : ℝ) *
      h0Hat (fubiniStudyMonomialLattice m) (euclideanUnitBall (m + 1)) / ((m : ℝ) ^ 2))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  refine tendsto_h0Hat_fubiniStudyMonomialLattice_of_gromov
    (fun m ↦ euclideanUnitBall (m + 1)) (Eventually.of_forall fun m ↦ ⟨?_, ?_⟩)
  · rintro _ ⟨y, hy, rfl⟩
    dsimp only; change (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ • y ∈ euclideanUnitBall (m + 1)
    rw [mem_euclideanUnitBall, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hge1 : (1 : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos m)
    exact (mul_le_of_le_one_left (norm_nonneg y) (inv_le_one_of_one_le₀ hge1)).trans
      (mem_euclideanUnitBall.mp hy)
  · exact fun x hx ↦ ⟨x, hx, by simp⟩

/-- The arithmetic volume of $\overline{\mathcal{O}(1)}_{\mathrm{FS}}$ on
$\mathbb{P}^1_{\mathbb{Z}}$ equals $1 / 2$. -/
theorem arithVolume_fubiniStudyMonomialLattice :
    arithVolume 1
      (fun m ↦ h0Hat (fubiniStudyMonomialLattice m) (euclideanUnitBall (m + 1))) =
      1 / 2 :=
  arithVolume_eq_of_tendsto (tendsto_h0Hat_fubiniStudyMonomialLattice.congr fun m ↦ by
    simp [arithVolumeSeq_def, Nat.factorial])

end FubiniStudyP1

end PaperLib.AlgebraicGeometry.Arakelov
