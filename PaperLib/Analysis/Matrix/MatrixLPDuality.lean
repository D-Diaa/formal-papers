module

public import PaperLib.Analysis.Matrix.MatrixNormDuality
public import PaperLib.Analysis.Matrix.SchattenDuality

import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Entrywise and Schatten $L^p$ Matrix Norm Duality and Cross-Norm Inequalities

This module develops extended-exponent entrywise matrix $L^p$ norms (`Matrix.entryLPNorm`),
vector $\ell_p$--$\ell_q$ Hölder duality and attainment, exact Frobenius dual-norm pairs
(`TauCeti.IsDualNormPair`) for both entrywise and Schatten matrix $L^p$ norms across all
conjugate exponents $p, q \in [1, \infty]$, rank-one factorizations, matrix-vector product
bounds, and the uniform $\ell_{\max} \le \|\cdot\| \le \|\cdot\|_{1,1}$ comparison inequalities:

1. **Vector $\ell_p$ monotonicity and Hölder duality**: `Matrix.piLp_norm_anti_left`,
   `Matrix.abs_dotProduct_le_piLp_mul_piLp`, and `Matrix.exists_piLp_unit_sum_mul_eq`.
2. **Entrywise matrix $L^p$ norm (`Matrix.entryLPNorm`)**: basic norm axioms, special cases
   ($p = 1, 2, \infty$), reverse exponent monotonicity, continuity, rank-one evaluation
   `Matrix.entryLPNorm_vecMulVec`, and the mixed matrix-vector inequality
   `Matrix.norm_toLp_mulVec_le_entryLPNorm_mul`.
3. **Schatten SVD evaluation, rank-one formula, and Eq. (5) sandwich**:
   `Matrix.schattenLPNorm_svd`, `Matrix.schattenLPNorm_vecMulVec`,
   `Matrix.norm_toLp_two_mulVec_le_schattenLPNorm_mul`, `Matrix.entryMaxNorm_le_schattenLPNorm`,
   and `Matrix.schattenLPNorm_le_entryL1Norm`.
4. **Frobenius dual-norm pairs and sharpness witnesses**:
   `Matrix.isDualNormPair_entryLPNorm`, `Matrix.isDualNormPair_schattenLPNorm`, and explicit
   `Fin 2` separation and attainment witnesses.

## Main declarations

* `Matrix.piLp_norm_anti_left`, `Matrix.abs_dotProduct_le_piLp_mul_piLp`,
  `Matrix.exists_piLp_unit_sum_mul_eq`.
* `Matrix.entryLPNorm` (`_def`, `_nonneg`, `_zero`, `_neg`, `_of_ne_top`, `_eq_zero_iff`,
  `_smul`, `_add_le`, `abs_entryLPNorm_sub_entryLPNorm_le`, `_transpose`,
  `_one_eq_entryL1Norm`, `_two_eq_frobenius_norm`, `_top_eq_entryMaxNorm`, `_anti_left`,
  `entryMaxNorm_le_entryLPNorm`, `entryLPNorm_le_entryL1Norm`, `continuous_entryLPNorm`,
  `entryLPNorm_vecMulVec`, `norm_toLp_mulVec_le_entryLPNorm_mul`).
* `Matrix.schattenLPNorm_svd`, `Matrix.schattenLPNorm_vecMulVec`,
  `Matrix.norm_toLp_two_mulVec_le_schattenLPNorm_mul`,
  `Matrix.entryMaxNorm_le_schattenLPNorm`, `Matrix.schattenLPNorm_le_entryL1Norm`.
* `Matrix.isDualNormPair_entryLPNorm`, `Matrix.isDualNormPair_schattenLPNorm`.
* `Matrix.exists_entryMaxNorm_lt_schattenLPNorm_lt_entryL1Norm_fin_two`,
  `Matrix.isDualNormPair_schattenLPNorm_witness_fin_two`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal InnerProductSpace Matrix RealInnerProductSpace

namespace Matrix

/-! ### Private Helpers -/

section PrivateHelpers

private lemma piLp_norm_nonneg {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (f : ι → ℝ) :
    0 ≤ ‖WithLp.toLp p f‖ := by
  rcases p.trichotomy with rfl | rfl | hp
  · rw [PiLp.norm_eq_card]; exact Nat.cast_nonneg _
  · rw [PiLp.norm_eq_ciSup]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
  · rw [PiLp.norm_eq_sum hp]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

private lemma piLp_norm_zero {ι : Type*} [Fintype ι] (p : ℝ≥0∞) :
    ‖WithLp.toLp p (0 : ι → ℝ)‖ = 0 := by
  rcases p.trichotomy with rfl | rfl | hp
  · simp [PiLp.norm_eq_card]
  · simp
  · rw [PiLp.norm_eq_sum hp]
    simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.mpr hp).ne']

private lemma piLp_norm_one_eq_sum_abs {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ‖WithLp.toLp 1 f‖ = ∑ i : ι, |f i| := by
  rw [PiLp.norm_eq_sum (by simp : 0 < (1 : ℝ≥0∞).toReal)]
  simp

private lemma abs_apply_le_norm_toLp_top {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ ‖WithLp.toLp ⊤ v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ⊤ v) i

private lemma abs_apply_le_piLp_norm {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (v : ι → ℝ) (i : ι) : |v i| ≤ ‖WithLp.toLp p v‖ := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp p v) i

private lemma piLp_norm_top_le_iff {ι : Type*} [Fintype ι] {v : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ‖WithLp.toLp ⊤ v‖ ≤ c ↔ ∀ i : ι, |v i| ≤ c := by
  rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hc]
  simp only [Real.norm_eq_abs]

private lemma piLp_norm_eq_sum_abs {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hpt : p ≠ ⊤) (v : ι → ℝ) :
    ‖WithLp.toLp p v‖ = (∑ i : ι, |v i| ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hpt
  rw [PiLp.norm_eq_sum hp0]
  congr 1

private lemma mul_real_sign_self (t : ℝ) : t * Real.sign t = |t| := by
  obtain hn | rfl | hp := lt_trichotomy t 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn, mul_neg_one]
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, mul_one]

private lemma abs_real_sign_le_one (t : ℝ) : |Real.sign t| ≤ 1 := by
  rcases Real.sign_apply_eq t with h | h | h <;> rw [h] <;> norm_num

private lemma sum_fin_castLE_zero {a b : ℕ} (hab : a ≤ b) (f : Fin b → ℝ)
    (hf : ∀ k : Fin b, a ≤ k.1 → f k = 0) :
    ∑ l : Fin a, f (Fin.castLE hab l) = ∑ k : Fin b, f k := by
  classical
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hab)))]
  · exact Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hab h
  · exact fun k _ hk ↦ hf k (by
      by_contra hlt
      exact hk (Finset.mem_image.mpr ⟨⟨k.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩))

private lemma sq_norm_toLp_eq_dot {p : Type*} [Fintype p] (w : p → ℝ) :
    ‖WithLp.toLp 2 w‖ ^ 2 = w ⬝ᵥ w := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]

private lemma norm_toEuclideanLin_of_transpose_mul_self
    {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    {U : Matrix p q ℝ} (hU : Uᵀ * U = 1) (x : EuclideanSpace ℝ q) :
    ‖U.toEuclideanLin x‖ = ‖x‖ := by
  classical
  have h := U.inner_toEuclideanLin_toEuclideanLin (1 : Matrix p p ℝ) x
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hU,
    show (1 : Matrix p p ℝ).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2,
    show (1 : Matrix q q ℝ).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2,
    LinearMap.id_apply, LinearMap.id_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private lemma toEuclideanLin_mul_apply {p q r : Type*} [Fintype q] [DecidableEq q]
    [Fintype r] [DecidableEq r] (A : Matrix p q ℝ) (B : Matrix q r ℝ) (x : EuclideanSpace ℝ r) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2) (r := 2), LinearMap.comp_apply]

end PrivateHelpers

/-! ### 1. Vector $\ell_p$ Monotonicity, Hölder Duality, and Dual Attainment -/

section VectorPiLpDuality

/-- Reverse exponent monotonicity for finite `PiLp` norms: for `1 ≤ p ≤ q ≤ ⊤`,
`‖WithLp.toLp q v‖ ≤ ‖WithLp.toLp p v‖`. -/
theorem piLp_norm_anti_left {n : Type*} [Fintype n] {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) (v : n → ℝ) :
    ‖WithLp.toLp q v‖ ≤ ‖WithLp.toLp p v‖ := by
  obtain rfl | hqt := eq_or_ne q ⊤
  · exact (piLp_norm_top_le_iff (piLp_norm_nonneg p v)).mpr fun i ↦ abs_apply_le_piLp_norm hp v i
  · have hpt : p ≠ ⊤ := ne_top_of_le_ne_top hqt hpq
    have hq : 1 ≤ q := hp.trans hpq
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqt
    have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hqt hpq
    let S := ‖WithLp.toLp p v‖
    rcases (piLp_norm_nonneg p v).eq_or_lt with hS0 | hS_pos
    · have hv : v = 0 := by
        ext i
        exact abs_nonpos_iff.mp ((abs_apply_le_piLp_norm hp v i).trans hS0.symm.le)
      subst hv
      rw [piLp_norm_zero q, ← hS0]
    · have hsum_le : ∑ i : n, |v i / S| ^ q.toReal ≤ 1 := by
        have hS_pow : S ^ p.toReal = ∑ i : n, |v i| ^ p.toReal := by
          rw [show S = ‖WithLp.toLp p v‖ from rfl, piLp_norm_eq_sum_abs hp hpt,
            ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
            one_div_mul_cancel hp0.ne', Real.rpow_one]
        calc ∑ i : n, |v i / S| ^ q.toReal
            ≤ ∑ i : n, |v i / S| ^ p.toReal := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hle1 : |v i / S| ≤ 1 := by
                rw [abs_div, abs_of_pos hS_pos, div_le_one hS_pos]
                exact abs_apply_le_piLp_norm hp v i
              exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hle1 hp0.le hpq_real
          _ = (∑ i : n, |v i| ^ p.toReal) / S ^ p.toReal := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [abs_div, abs_of_pos hS_pos, Real.div_rpow (abs_nonneg _) hS_pos.le]
          _ = 1 := by
              rw [← hS_pow, div_self (Real.rpow_pos_of_pos hS_pos _).ne']
      have hdiv_le : ‖WithLp.toLp q (fun i ↦ v i / S)‖ ≤ 1 := by
        rw [piLp_norm_eq_sum_abs hq hqt]
        exact Real.rpow_le_one (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hsum_le (one_div_nonneg.mpr hq0.le)
      have hscale : ‖WithLp.toLp q (fun i ↦ v i / S)‖ = ‖WithLp.toLp q v‖ / S := by
        have hfn : WithLp.toLp q (fun i ↦ v i / S) = S⁻¹ • WithLp.toLp q v := by
          ext i; simp [div_eq_inv_mul]
        let _ : Fact (1 ≤ q) := ⟨hq⟩
        rw [hfn, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hS_pos, inv_mul_eq_div]
      rw [hscale, div_le_one hS_pos] at hdiv_le
      exact hdiv_le

/-- Finite-dimensional $\ell_p$--$\ell_q$ Hölder inequality for dot products:
`|u ⬝ᵥ v| ≤ ‖WithLp.toLp p u‖ * ‖WithLp.toLp q v‖` whenever `p.HolderConjugate q`. -/
theorem abs_dotProduct_le_piLp_mul_piLp {n : Type*} [Fintype n] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (u v : n → ℝ) :
    |u ⬝ᵥ v| ≤ ‖WithLp.toLp p u‖ * ‖WithLp.toLp q v‖ := by
  let _ : p.HolderConjugate q := hpq
  let _ : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  calc |u ⬝ᵥ v| = |∑ i : n, u i * v i| := rfl
    _ ≤ ∑ i : n, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : n, |u i| * |v i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ‖WithLp.toLp p u‖ * ‖WithLp.toLp q v‖ := by
      obtain rfl | hpt := eq_or_ne p ⊤
      · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ q).mp rfl
        rw [piLp_norm_one_eq_sum_abs, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (abs_apply_le_norm_toLp_top u i) (abs_nonneg _)
      · obtain rfl | hqt := eq_or_ne q ⊤
        · obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ p).mp rfl
          rw [piLp_norm_one_eq_sum_abs, Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (abs_apply_le_norm_toLp_top v i) (abs_nonneg _)
        · have hpq_real : p.toReal.HolderConjugate q.toReal :=
            ENNReal.HolderConjugate.toReal_of_ne_top hpt hqt
          rw [PiLp.norm_eq_sum hpq_real.pos, PiLp.norm_eq_sum hpq_real.symm.pos]
          simpa only [PiLp.toLp_apply, Real.norm_eq_abs] using
            Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq_real
              (fun i _ ↦ abs_nonneg (u i)) (fun i _ ↦ abs_nonneg (v i))

/-- Exact Hölder dual attainment on `n → ℝ`: for `p.HolderConjugate q` and any `v : n → ℝ`, there
exists `u : n → ℝ` with `‖WithLp.toLp p u‖ ≤ 1` and `u ⬝ᵥ v = ‖WithLp.toLp q v‖`. -/
theorem exists_piLp_unit_sum_mul_eq {n : Type*} [Fintype n] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (v : n → ℝ) :
    ∃ u : n → ℝ, ‖WithLp.toLp p u‖ ≤ 1 ∧ u ⬝ᵥ v = ‖WithLp.toLp q v‖ := by
  classical
  let _ : p.HolderConjugate q := hpq
  let hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  let hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  let _ : Fact (1 ≤ p) := ⟨hp1⟩
  let _ : Fact (1 ≤ q) := ⟨hq1⟩
  rcases isEmpty_or_nonempty n with _ | _
  · have hv0 : v = 0 := Subsingleton.elim v 0
    subst hv0
    refine ⟨0, by rw [piLp_norm_zero]; exact zero_le_one, by simp⟩
  · rcases (piLp_norm_nonneg q v).eq_or_lt with hq0 | hq_pos
    · refine ⟨0, by rw [piLp_norm_zero]; exact zero_le_one, ?_⟩
      rw [zero_dotProduct, hq0]
    · obtain rfl | hpt := eq_or_ne p ⊤
      · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ q).mp rfl
        refine ⟨fun i ↦ Real.sign (v i), ?_, ?_⟩
        · exact (piLp_norm_top_le_iff zero_le_one).mpr fun i ↦ abs_real_sign_le_one (v i)
        · rw [piLp_norm_one_eq_sum_abs]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, mul_real_sign_self]
      · obtain rfl | hqt := eq_or_ne q ⊤
        · obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ p).mp rfl
          obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image (fun i ↦ |v i|) Finset.univ_nonempty
          have hv_top : ‖WithLp.toLp ⊤ v‖ = |v i₀| := by
            rw [PiLp.norm_toLp]
            refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ by
              rw [Real.norm_eq_abs]; exact hi₀ j (Finset.mem_univ j))
              (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i₀)
          refine ⟨Pi.single i₀ (Real.sign (v i₀)), ?_, ?_⟩
          · rw [PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs]
            exact abs_real_sign_le_one _
          · rw [dotProduct, Fintype.sum_eq_single i₀ (fun j hj ↦ by simp [hj]),
              Pi.single_eq_same, mul_comm, mul_real_sign_self, hv_top]
        · have hpq_real : p.toReal.HolderConjugate q.toReal :=
            ENNReal.HolderConjugate.toReal_of_ne_top hpt hqt
          set P := p.toReal; set Q := q.toReal; set S := ‖WithLp.toLp q v‖
          have hP0 : 0 < P := hpq_real.pos
          have hQ0 : 0 < Q := hpq_real.symm.pos
          have hQ1_pos : 0 < Q - 1 := hpq_real.symm.sub_one_pos
          have hQP : (Q - 1) * P = Q := hpq_real.symm.sub_one_mul_conj
          have hSQ : ∑ i : n, |v i| ^ Q = S ^ Q := by
            have hdef : S = (∑ i : n, |v i| ^ Q) ^ (1 / Q) := piLp_norm_eq_sum_abs hq1 hqt v
            rw [hdef, ← Real.rpow_mul
                (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) Q),
              one_div_mul_cancel hQ0.ne', Real.rpow_one]
          have hSQ_pos : 0 < S ^ Q := Real.rpow_pos_of_pos hq_pos Q
          let u : n → ℝ := fun i ↦ Real.sign (v i) * (|v i| / S) ^ (Q - 1)
          have hu_abs (i : n) : |u i| = (|v i| / S) ^ (Q - 1) := by
            dsimp only [u]
            rcases eq_or_ne (v i) 0 with hvi | hvi
            · rw [hvi, Real.sign_zero, zero_mul, abs_zero, zero_div, Real.zero_rpow hQ1_pos.ne']
            · have hsgn : |Real.sign (v i)| = 1 := by
                rcases lt_or_gt_of_ne hvi with hn | hp <;>
                  [rw [Real.sign_of_neg hn]; rw [Real.sign_of_pos hp]] <;> norm_num
              rw [abs_mul, hsgn, one_mul,
                abs_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hq_pos.le) _)]
          refine ⟨u, ?_, ?_⟩
          · have hu_sum : ∑ i : n, |u i| ^ P = 1 := by
              have hterm (i : n) : |u i| ^ P = (1 / S ^ Q) * |v i| ^ Q := by
                rw [hu_abs, ← Real.rpow_mul (div_nonneg (abs_nonneg _) hq_pos.le), hQP,
                  Real.div_rpow (abs_nonneg _) hq_pos.le]
                ring
              simp_rw [hterm, ← Finset.mul_sum, hSQ, one_div_mul_cancel hSQ_pos.ne']
            rw [piLp_norm_eq_sum_abs hp1 hpt, hu_sum, Real.one_rpow]
          · have hterm (i : n) : u i * v i = (S / S ^ Q) * |v i| ^ Q := by
              dsimp only [u]
              rw [mul_assoc, mul_comm ((|v i| / S) ^ (Q - 1)) (v i), ← mul_assoc,
                mul_comm (Real.sign (v i)) (v i), mul_real_sign_self]
              rcases eq_or_lt_of_le (abs_nonneg (v i)) with hvi | hvi
              · rw [← hvi, zero_div, Real.zero_rpow hQ1_pos.ne', Real.zero_rpow hQ0.ne', mul_zero,
                  mul_zero]
              · have h1 : (|v i| / S) ^ (Q - 1) * (|v i| / S) = (|v i| / S) ^ Q := by
                  calc (|v i| / S) ^ (Q - 1) * (|v i| / S)
                      = (|v i| / S) ^ (Q - 1) * (|v i| / S) ^ (1 : ℝ) := by rw [Real.rpow_one]
                    _ = (|v i| / S) ^ (Q - 1 + 1) :=
                        (Real.rpow_add (div_pos hvi hq_pos) (Q - 1) 1).symm
                    _ = (|v i| / S) ^ Q := by ring_nf
                have h2 : |v i| * (|v i| / S) ^ (Q - 1) = S * (|v i| / S) ^ Q := by
                  calc |v i| * (|v i| / S) ^ (Q - 1)
                      = S * ((|v i| / S) ^ (Q - 1) * (|v i| / S)) := by field_simp [hq_pos.ne']
                    _ = S * (|v i| / S) ^ Q := by rw [h1]
                rw [h2, Real.div_rpow hvi.le hq_pos.le]; ring
            calc u ⬝ᵥ v = ∑ i : n, u i * v i := rfl
              _ = ∑ i : n, (S / S ^ Q) * |v i| ^ Q := Finset.sum_congr rfl fun i _ ↦ hterm i
              _ = (S / S ^ Q) * ∑ i : n, |v i| ^ Q := (Finset.mul_sum _ _ _).symm
              _ = S := by rw [hSQ]; field_simp [hSQ_pos.ne']

end VectorPiLpDuality

/-! ### 2. Entrywise Matrix $L^p$-Norm (`Matrix.entryLPNorm`) -/

section EntryLPNorm

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Extended-exponent entrywise matrix $L^p$-norm of `A : Matrix m n ℝ`, defined as the `PiLp p`
norm of the flattened entry vector `(i, j) ↦ A i j`. -/
@[expose] def entryLPNorm (p : ℝ≥0∞) (A : Matrix m n ℝ) : ℝ :=
  ‖WithLp.toLp p (fun ij : m × n ↦ A ij.1 ij.2)‖

/-- Definitional expansion of `Matrix.entryLPNorm`. -/
theorem entryLPNorm_def (p : ℝ≥0∞) (A : Matrix m n ℝ) :
    entryLPNorm p A = ‖WithLp.toLp p (fun ij : m × n ↦ A ij.1 ij.2)‖ := rfl

/-- Nonnegativity of `Matrix.entryLPNorm` for every extended exponent `p : ℝ≥0∞`. -/
theorem entryLPNorm_nonneg (p : ℝ≥0∞) (A : Matrix m n ℝ) : 0 ≤ entryLPNorm p A :=
  piLp_norm_nonneg p _

@[simp, grind =]
theorem entryLPNorm_zero (p : ℝ≥0∞) : entryLPNorm p (0 : Matrix m n ℝ) = 0 := by
  have hfn : (fun ij : m × n ↦ (0 : Matrix m n ℝ) ij.1 ij.2) = 0 := rfl
  rw [entryLPNorm_def, hfn, piLp_norm_zero]

@[simp, grind =]
theorem entryLPNorm_neg (p : ℝ≥0∞) (A : Matrix m n ℝ) : entryLPNorm p (-A) = entryLPNorm p A := by
  rcases p.trichotomy with rfl | rfl | hp
  · simp [entryLPNorm_def, PiLp.norm_eq_card]
  · simp [entryLPNorm_def, PiLp.norm_eq_ciSup]
  · simp [entryLPNorm_def, PiLp.norm_eq_sum hp]

/-- Entrywise power-sum formula for `Matrix.entryLPNorm` when `1 ≤ p` and `p ≠ ⊤`. -/
theorem entryLPNorm_of_ne_top {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) (A : Matrix m n ℝ) :
    entryLPNorm p A = (∑ i : m, ∑ j : n, |A i j| ^ p.toReal) ^ (1 / p.toReal) := by
  rw [entryLPNorm_def, piLp_norm_eq_sum_abs hp1 hpt, Fintype.sum_prod_type]

/-- Definiteness of `Matrix.entryLPNorm` in the norm regime `1 ≤ p`. -/
@[simp]
theorem entryLPNorm_eq_zero_iff {p : ℝ≥0∞} (hp : 1 ≤ p) {A : Matrix m n ℝ} :
    entryLPNorm p A = 0 ↔ A = 0 := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  rw [entryLPNorm_def, norm_eq_zero]
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrArg WithLp.ofLp h) (i, j)
    simpa only [WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply, Matrix.zero_apply] using hij
  · intro hA
    subst hA
    exact WithLp.ofLp_injective p (by ext; simp)

@[simp, grind =]
theorem entryLPNorm_smul {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ℝ) (A : Matrix m n ℝ) :
    entryLPNorm p (c • A) = |c| * entryLPNorm p A := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hfn : WithLp.toLp p (fun ij : m × n ↦ (c • A) ij.1 ij.2) =
      c • WithLp.toLp p (fun ij : m × n ↦ A ij.1 ij.2) := rfl
  rw [entryLPNorm_def, entryLPNorm_def, hfn, norm_smul, Real.norm_eq_abs]

/-- Triangle inequality for `Matrix.entryLPNorm` when `1 ≤ p`. -/
theorem entryLPNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (A B : Matrix m n ℝ) :
    entryLPNorm p (A + B) ≤ entryLPNorm p A + entryLPNorm p B := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hfn : WithLp.toLp p (fun ij : m × n ↦ (A + B) ij.1 ij.2) =
      WithLp.toLp p (fun ij : m × n ↦ A ij.1 ij.2) +
        WithLp.toLp p (fun ij : m × n ↦ B ij.1 ij.2) := rfl
  rw [entryLPNorm_def, entryLPNorm_def, entryLPNorm_def, hfn]
  exact norm_add_le _ _

/-- Reverse triangle inequality for `Matrix.entryLPNorm` when `1 ≤ p`. -/
theorem abs_entryLPNorm_sub_entryLPNorm_le {p : ℝ≥0∞} (hp : 1 ≤ p) (A B : Matrix m n ℝ) :
    |entryLPNorm p A - entryLPNorm p B| ≤ entryLPNorm p (A - B) := by
  have h1 := entryLPNorm_add_le hp (B - A) A
  rw [sub_add_cancel, show B - A = -(A - B) by abel, entryLPNorm_neg] at h1
  have h2 := entryLPNorm_add_le hp (A - B) B
  rw [sub_add_cancel] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

@[simp, grind =]
theorem entryLPNorm_transpose (p : ℝ≥0∞) (A : Matrix m n ℝ) :
    entryLPNorm p Aᵀ = entryLPNorm p A := by
  rcases p.trichotomy with rfl | rfl | hp
  · rw [entryLPNorm_def, entryLPNorm_def, PiLp.norm_eq_card, PiLp.norm_eq_card]
    congr 1
    exact Finset.card_bij (fun ij _ ↦ ij.swap)
      (fun ij hij ↦ by simpa using hij)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun ij hij ↦ ⟨ij.swap, by simpa using hij, Prod.swap_swap ij⟩)
  · rw [entryLPNorm_def, entryLPNorm_def, PiLp.norm_toLp, PiLp.norm_toLp]
    refine le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ij ↦
        norm_le_pi_norm (fun kl : m × n ↦ A kl.1 kl.2) ij.swap)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ij ↦
        norm_le_pi_norm (fun kl : n × m ↦ Aᵀ kl.1 kl.2) ij.swap)
  · rw [entryLPNorm_def, entryLPNorm_def, PiLp.norm_eq_sum hp, PiLp.norm_eq_sum hp]
    congr 1
    exact Fintype.sum_equiv (Equiv.prodComm n m) _ _ fun _ ↦ rfl

/-- At `p = 1`, `Matrix.entryLPNorm 1 A` coincides with `Matrix.entryL1Norm A`. -/
theorem entryLPNorm_one_eq_entryL1Norm (A : Matrix m n ℝ) :
    entryLPNorm 1 A = entryL1Norm A := by
  rw [entryLPNorm_of_ne_top le_rfl (by simp), entryL1Norm_def]
  simp

open scoped Matrix.Norms.Frobenius in
/-- At `p = 2`, `Matrix.entryLPNorm 2 A` coincides with the Frobenius norm `‖A‖`. -/
theorem entryLPNorm_two_eq_frobenius_norm (A : Matrix m n ℝ) :
    entryLPNorm 2 A = ‖A‖ := by
  rw [entryLPNorm_of_ne_top (by norm_num) (by simp), ENNReal.toReal_ofNat, frobenius_norm_def]
  congr 1

/-- At `p = ⊤`, `Matrix.entryLPNorm ⊤ A` coincides with `Matrix.entryMaxNorm A`. -/
theorem entryLPNorm_top_eq_entryMaxNorm (A : Matrix m n ℝ) :
    entryLPNorm ⊤ A = entryMaxNorm A := by
  refine le_antisymm ?_ ?_
  · rw [entryLPNorm_def, piLp_norm_top_le_iff (entryMaxNorm_nonneg A)]
    intro ij
    exact abs_entry_le_entryMaxNorm A ij.1 ij.2
  · rw [entryMaxNorm_le_iff]
    refine ⟨entryLPNorm_nonneg ⊤ A, fun i j ↦ ?_⟩
    simpa only [entryLPNorm_def] using
      abs_apply_le_norm_toLp_top (fun ij : m × n ↦ A ij.1 ij.2) (i, j)

/-- Reverse monotonicity in the extended exponent: for `1 ≤ p ≤ q ≤ ⊤`,
`entryLPNorm q A ≤ entryLPNorm p A`. -/
theorem entryLPNorm_anti_left {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (A : Matrix m n ℝ) :
    entryLPNorm q A ≤ entryLPNorm p A :=
  piLp_norm_anti_left hp hpq _

/-- Every entrywise `L^p` matrix norm (`1 ≤ p`) dominates `Matrix.entryMaxNorm`. -/
theorem entryMaxNorm_le_entryLPNorm {p : ℝ≥0∞} (hp : 1 ≤ p) (A : Matrix m n ℝ) :
    entryMaxNorm A ≤ entryLPNorm p A := by
  rw [← entryLPNorm_top_eq_entryMaxNorm]
  exact entryLPNorm_anti_left hp le_top A

/-- Every entrywise `L^p` matrix norm (`1 ≤ p`) is dominated by `Matrix.entryL1Norm`. -/
theorem entryLPNorm_le_entryL1Norm {p : ℝ≥0∞} (hp : 1 ≤ p) (A : Matrix m n ℝ) :
    entryLPNorm p A ≤ entryL1Norm A := by
  rw [← entryLPNorm_one_eq_entryL1Norm]
  exact entryLPNorm_anti_left le_rfl hp A

/-- Continuity of `Matrix.entryLPNorm p` on `Matrix m n ℝ` for `1 ≤ p`. -/
theorem continuous_entryLPNorm {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Continuous (entryLPNorm p : Matrix m n ℝ → ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  have hbound (A : Matrix m n ℝ) :
      entryLPNorm p A ≤ Real.sqrt (Fintype.card (m × n) : ℝ) * ‖A‖ := by
    calc entryLPNorm p A ≤ entryL1Norm A := entryLPNorm_le_entryL1Norm hp A
      _ = ‖WithLp.toLp 1 (fun ij : m × n ↦ A ij.1 ij.2)‖ := by
          rw [← entryLPNorm_one_eq_entryL1Norm, entryLPNorm_def]
      _ ≤ Real.sqrt (Fintype.card (m × n) : ℝ) *
            ‖WithLp.toLp 2 (fun ij : m × n ↦ A ij.1 ij.2)‖ :=
          l1_le_sqrt_card_mul_l2 _
      _ = Real.sqrt (Fintype.card (m × n) : ℝ) * ‖A‖ := by
          rw [← entryLPNorm_def, entryLPNorm_two_eq_frobenius_norm]
  open scoped Matrix.Norms.Frobenius in
  refine (LipschitzWith.of_dist_le_mul (K := ⟨Real.sqrt (Fintype.card (m × n) : ℝ),
    Real.sqrt_nonneg _⟩) fun X Y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact (abs_entryLPNorm_sub_entryLPNorm_le hp X Y).trans (hbound (X - Y))

/-- Exact entrywise `L^p` norm of a rank-one outer product `Matrix.vecMulVec u v` (`1 ≤ p`):
`entryLPNorm p (Matrix.vecMulVec u v) = ‖WithLp.toLp p u‖ * ‖WithLp.toLp p v‖`. -/
theorem entryLPNorm_vecMulVec {p : ℝ≥0∞} (hp : 1 ≤ p) (u : m → ℝ) (v : n → ℝ) :
    entryLPNorm p (Matrix.vecMulVec u v) = ‖WithLp.toLp p u‖ * ‖WithLp.toLp p v‖ := by
  obtain rfl | hpt := eq_or_ne p ⊤
  · rw [entryLPNorm_top_eq_entryMaxNorm]
    rcases isEmpty_or_nonempty m with hm | _
    · have hu : u = 0 := Subsingleton.elim u 0
      subst hu
      have h0 : Matrix.vecMulVec (0 : m → ℝ) v = 0 := by ext i j; exact hm.elim i
      rw [h0, entryMaxNorm_zero, piLp_norm_zero, zero_mul]
    · rcases isEmpty_or_nonempty n with hn | _
      · have hv : v = 0 := Subsingleton.elim v 0
        subst hv
        have h0 : Matrix.vecMulVec u (0 : n → ℝ) = 0 := by ext i j; exact hn.elim j
        rw [h0, entryMaxNorm_zero, piLp_norm_zero, mul_zero]
      · refine le_antisymm ?_ ?_
        · rw [entryMaxNorm_le_iff]
          refine ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _), fun i j ↦ ?_⟩
          rw [Matrix.vecMulVec_apply, abs_mul]
          exact mul_le_mul (abs_apply_le_norm_toLp_top u i) (abs_apply_le_norm_toLp_top v j)
            (abs_nonneg _) (norm_nonneg _)
        · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : m, ‖WithLp.toLp ⊤ u‖ = |u i₀| := by
            obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image (fun i ↦ |u i|) Finset.univ_nonempty
            refine ⟨i₀, ?_⟩
            rw [PiLp.norm_toLp]
            exact le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
              rw [Real.norm_eq_abs]; exact hi₀ i (Finset.mem_univ i))
              (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i₀)
          obtain ⟨j₀, hj₀⟩ : ∃ j₀ : n, ‖WithLp.toLp ⊤ v‖ = |v j₀| := by
            obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_max_image (fun j ↦ |v j|) Finset.univ_nonempty
            refine ⟨j₀, ?_⟩
            rw [PiLp.norm_toLp]
            exact le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ by
              rw [Real.norm_eq_abs]; exact hj₀ j (Finset.mem_univ j))
              (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j₀)
          rw [hi₀, hj₀, ← abs_mul, ← Matrix.vecMulVec_apply u v i₀ j₀]
          exact abs_entry_le_entryMaxNorm (Matrix.vecMulVec u v) i₀ j₀
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
    rw [entryLPNorm_of_ne_top hp hpt, piLp_norm_eq_sum_abs hp hpt, piLp_norm_eq_sum_abs hp hpt,
      ← Real.mul_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    congr 1
    calc ∑ i : m, ∑ j : n, |Matrix.vecMulVec u v i j| ^ p.toReal
        = ∑ i : m, ∑ j : n, |u i| ^ p.toReal * |v j| ^ p.toReal :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [Matrix.vecMulVec_apply, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      _ = (∑ i : m, |u i| ^ p.toReal) * ∑ j : n, |v j| ^ p.toReal := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Mixed matrix-vector inequality for `entryLPNorm`: whenever `p.HolderConjugate q`,
`‖WithLp.toLp p (A *ᵥ x)‖ ≤ entryLPNorm p A * ‖WithLp.toLp q x‖`. -/
theorem norm_toLp_mulVec_le_entryLPNorm_mul {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (A : Matrix m n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp p (A *ᵥ x)‖ ≤ entryLPNorm p A * ‖WithLp.toLp q x‖ := by
  let _ : p.HolderConjugate q := hpq
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  obtain rfl | hpt := eq_or_ne p ⊤
  · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ q).mp rfl
    refine (piLp_norm_top_le_iff (mul_nonneg (entryLPNorm_nonneg ⊤ A) (piLp_norm_nonneg 1 x))).mpr
      fun i ↦ ?_
    calc |(A *ᵥ x) i| = |(fun j ↦ A i j) ⬝ᵥ x| := rfl
      _ ≤ ‖WithLp.toLp ⊤ (A i)‖ * ‖WithLp.toLp 1 x‖ :=
          abs_dotProduct_le_piLp_mul_piLp ENNReal.HolderConjugate.top_one (A i) x
      _ ≤ entryLPNorm ⊤ A * ‖WithLp.toLp 1 x‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (piLp_norm_nonneg 1 x)
          rw [entryLPNorm_top_eq_entryMaxNorm,
            piLp_norm_top_le_iff (entryMaxNorm_nonneg A)]
          intro j
          exact abs_entry_le_entryMaxNorm A i j
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hpt
    have hpow :
        ∑ i : m, |(A *ᵥ x) i| ^ p.toReal ≤
          (entryLPNorm p A * ‖WithLp.toLp q x‖) ^ p.toReal := by
      have hterm (i : m) :
          |(A *ᵥ x) i| ^ p.toReal ≤
            ‖WithLp.toLp p (A i)‖ ^ p.toReal * ‖WithLp.toLp q x‖ ^ p.toReal := by
        rw [← Real.mul_rpow (piLp_norm_nonneg p (A i)) (piLp_norm_nonneg q x)]
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
        exact abs_dotProduct_le_piLp_mul_piLp hpq (A i) x
      have hrow :
          ∑ i : m, ‖WithLp.toLp p (A i)‖ ^ p.toReal = ∑ i : m, ∑ j : n, |A i j| ^ p.toReal := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [piLp_norm_eq_sum_abs hp1 hpt,
          ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hentry :
          (entryLPNorm p A) ^ p.toReal = ∑ i : m, ∑ j : n, |A i j| ^ p.toReal := by
        have hnn : 0 ≤ ∑ i : m, ∑ j : n, |A i j| ^ p.toReal :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        rw [entryLPNorm_of_ne_top hp1 hpt, ← Real.rpow_mul hnn, one_div_mul_cancel hp0.ne',
          Real.rpow_one]
      calc ∑ i : m, |(A *ᵥ x) i| ^ p.toReal
          ≤ ∑ i : m, ‖WithLp.toLp p (A i)‖ ^ p.toReal * ‖WithLp.toLp q x‖ ^ p.toReal :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : m, ‖WithLp.toLp p (A i)‖ ^ p.toReal) * ‖WithLp.toLp q x‖ ^ p.toReal :=
            (Finset.sum_mul _ _ _).symm
        _ = (entryLPNorm p A) ^ p.toReal * ‖WithLp.toLp q x‖ ^ p.toReal := by rw [hrow, ← hentry]
        _ = (entryLPNorm p A * ‖WithLp.toLp q x‖) ^ p.toReal :=
            (Real.mul_rpow (entryLPNorm_nonneg p A) (piLp_norm_nonneg q x)).symm
    rw [piLp_norm_eq_sum_abs hp1 hpt]
    calc (∑ i : m, |(A *ᵥ x) i| ^ p.toReal) ^ (1 / p.toReal)
        ≤ ((entryLPNorm p A * ‖WithLp.toLp q x‖) ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            hpow (one_div_nonneg.mpr hp0.le)
      _ = entryLPNorm p A * ‖WithLp.toLp q x‖ := by
          rw [← Real.rpow_mul (mul_nonneg (entryLPNorm_nonneg p A) (piLp_norm_nonneg q x)),
            mul_one_div_cancel hp0.ne', Real.rpow_one]

end EntryLPNorm

/-! ### 3. Schatten SVD Evaluation, Rank-One Norm, and Cross-Norm Sandwich -/

section SchattenAndComparisons

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Schatten `L^p` norm of an isometric SVD factorization `U * diagonal σ * Vᵀ` (`1 ≤ p`,
`Uᵀ * U = 1`, `Vᵀ * V = 1`) equals `‖WithLp.toLp p σ‖`. -/
theorem schattenLPNorm_svd [DecidableEq n] {r : Type*} [Fintype r] [DecidableEq r]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {U : Matrix m r ℝ} {V : Matrix n r ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (σ : r → ℝ) :
    schattenLPNorm p (U * Matrix.diagonal σ * Vᵀ) = ‖WithLp.toLp p σ‖ := by
  classical
  let D : Matrix r r ℝ := Matrix.diagonal σ
  have hsv₁ : (U * D).toEuclideanLin.singularValues = D.toEuclideanLin.singularValues :=
    LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ by
      rw [toEuclideanLin_mul_apply]; exact norm_toEuclideanLin_of_transpose_mul_self hU _
  have hsv₂ : ((U * D) * Vᵀ).toEuclideanLin.singularValues =
      (V * (U * D)ᵀ).toEuclideanLin.singularValues := by
    rw [← LinearMap.singularValues_adjoint, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hsv₃ : (V * (U * D)ᵀ).toEuclideanLin.singularValues =
      ((U * D)ᵀ).toEuclideanLin.singularValues :=
    LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ by
      rw [toEuclideanLin_mul_apply]; exact norm_toEuclideanLin_of_transpose_mul_self hV _
  have hsv₄ : ((U * D)ᵀ).toEuclideanLin.singularValues = (U * D).toEuclideanLin.singularValues := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  have hsv : (U * D * Vᵀ).toEuclideanLin.singularValues = D.toEuclideanLin.singularValues :=
    hsv₂.trans (hsv₃.trans (hsv₄.trans hsv₁))
  rw [← schattenLPNorm_diagonal hp σ]
  obtain rfl | hpt := eq_or_ne p ⊤
  · rw [schattenLPNorm_top_eq_singularValues_zero, schattenLPNorm_top_eq_singularValues_zero, hsv]
  · rw [schattenLPNorm_of_ne_top hp hpt, schattenLPNorm_of_ne_top hp hpt]
    congr 1
    let M := min (Fintype.card m) (Fintype.card n)
    let R := min (Fintype.card r) (Fintype.card r)
    let K := min M R
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
    have h1 :
        ∑ i : Fin K, (U * D * Vᵀ).toEuclideanLin.singularValues (Fin.castLE (min_le_left M R) i) ^
            p.toReal =
          ∑ i : Fin M, (U * D * Vᵀ).toEuclideanLin.singularValues i ^ p.toReal :=
      sum_fin_castLE_zero (min_le_left M R)
        (fun i : Fin M ↦ (U * D * Vᵀ).toEuclideanLin.singularValues i ^ p.toReal) fun i hi ↦ by
          have hRi : Fintype.card r ≤ i.1 := by
            have := i.2
            simp only [M, R, min_self] at hi ⊢
            omega
          have h0 : D.toEuclideanLin.singularValues i.1 = 0 :=
            D.toEuclideanLin.singularValues_of_finrank_le
              (by simpa only [finrank_euclideanSpace] using hRi)
          rw [hsv, h0, Real.zero_rpow hp0.ne']
    have h2 :
        ∑ i : Fin K, D.toEuclideanLin.singularValues (Fin.castLE (min_le_right M R) i) ^
            p.toReal =
          ∑ i : Fin R, D.toEuclideanLin.singularValues i ^ p.toReal :=
      sum_fin_castLE_zero (min_le_right M R)
        (fun i : Fin R ↦ D.toEuclideanLin.singularValues i ^ p.toReal) fun i hi ↦ by
          have hMi : min (Fintype.card m) (Fintype.card n) ≤ i.1 := by
            have := i.2
            simp only [M, R, min_self] at hi ⊢
            omega
          have h0 : (U * D * Vᵀ).toEuclideanLin.singularValues i.1 = 0 := by
            rcases min_le_iff.mp hMi with hm | hn
            · exact (U * D * Vᵀ).toEuclideanLin.singularValues_of_finrank_le_right
                (by simpa only [finrank_euclideanSpace] using hm)
            · exact (U * D * Vᵀ).toEuclideanLin.singularValues_of_finrank_le
                (by simpa only [finrank_euclideanSpace] using hn)
          rw [← hsv, h0, Real.zero_rpow hp0.ne']
    rw [← h1, ← h2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hsv]; rfl

private lemma unit_col_orth {p : Type*} [Fintype p] (w : p → ℝ) (hw : ‖WithLp.toLp 2 w‖ ≠ 0) :
    (Matrix.of fun i (_ : Unit) ↦ ‖WithLp.toLp 2 w‖⁻¹ * w i)ᵀ *
      (Matrix.of fun i (_ : Unit) ↦ ‖WithLp.toLp 2 w‖⁻¹ * w i) = 1 := by
  ext ⟨⟩ ⟨⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Matrix.of_apply]
  have h : ∑ i : p, (‖WithLp.toLp 2 w‖⁻¹ * w i) * (‖WithLp.toLp 2 w‖⁻¹ * w i) =
      ‖WithLp.toLp 2 w‖⁻¹ * ‖WithLp.toLp 2 w‖⁻¹ * (w ⬝ᵥ w) := by
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h, ← sq_norm_toLp_eq_dot]; field_simp [hw]

/-- Exact Schatten `L^p` norm of a rank-one outer product `Matrix.vecMulVec u v` (`1 ≤ p`):
`schattenLPNorm p (Matrix.vecMulVec u v) = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖`. -/
theorem schattenLPNorm_vecMulVec [DecidableEq n] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : m → ℝ) (v : n → ℝ) :
    schattenLPNorm p (Matrix.vecMulVec u v) = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  by_cases ha : ‖WithLp.toLp 2 u‖ = 0
  · have hu : u = 0 := funext fun i ↦ congrFun (congrArg WithLp.ofLp (norm_eq_zero.mp ha)) i
    simp [show Matrix.vecMulVec u v = 0 by ext i j; simp [hu, Matrix.vecMulVec_apply], ha]
  · by_cases hb : ‖WithLp.toLp 2 v‖ = 0
    · have hv : v = 0 := funext fun j ↦ congrFun (congrArg WithLp.ofLp (norm_eq_zero.mp hb)) j
      simp [show Matrix.vecMulVec u v = 0 by ext i j; simp [hv, Matrix.vecMulVec_apply], hb]
    · let U : Matrix m Unit ℝ := Matrix.of fun i _ ↦ ‖WithLp.toLp 2 u‖⁻¹ * u i
      let V : Matrix n Unit ℝ := Matrix.of fun j _ ↦ ‖WithLp.toLp 2 v‖⁻¹ * v j
      let σ : Unit → ℝ := fun _ ↦ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖
      have heq : Matrix.vecMulVec u v = U * Matrix.diagonal σ * Vᵀ := by
        ext i j
        rw [Matrix.mul_apply]
        simp only [Matrix.vecMulVec_apply, Matrix.mul_diagonal, Matrix.transpose_apply,
          Fintype.sum_unique, U, V, σ, Matrix.of_apply]
        field_simp [ha, hb]
      rw [heq, schattenLPNorm_svd hp (unit_col_orth u ha) (unit_col_orth v hb) σ]
      rcases eq_or_ne p ⊤ with rfl | hpt
      · rw [PiLp.norm_toLp]
        have hnn : 0 ≤ σ () := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        refine le_antisymm
          ((pi_norm_le_iff_of_nonneg hnn).mpr fun _ ↦ by rw [Real.norm_of_nonneg hnn]) ?_
        rw [show ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ = ‖σ ()‖ from
          (Real.norm_of_nonneg hnn).symm]
        exact norm_le_pi_norm σ ()
      · rw [piLp_norm_eq_sum_abs hp hpt, Fintype.sum_unique]
        have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
        have hnn : 0 ≤ σ () := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        rw [abs_of_nonneg hnn, ← Real.rpow_mul hnn, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Euclidean matrix-vector inequality via `Matrix.schattenLPNorm` (`1 ≤ p`):
`‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ schattenLPNorm p A * ‖WithLp.toLp 2 x‖`. -/
theorem norm_toLp_two_mulVec_le_schattenLPNorm_mul [DecidableEq n] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (A : Matrix m n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ schattenLPNorm p A * ‖WithLp.toLp 2 x‖ := by
  open scoped Matrix.Norms.L2Operator in
  calc ‖WithLp.toLp 2 (A *ᵥ x)‖
      = ‖A.toEuclideanLin (WithLp.toLp 2 x)‖ := rfl
    _ ≤ spectralNorm A * ‖WithLp.toLp 2 x‖ := norm_toEuclideanLin_le_spectralNorm A _
    _ = schattenLPNorm ⊤ A * ‖WithLp.toLp 2 x‖ := by
        rw [spectralNorm_eq_l2OpNorm, schattenLPNorm_top_eq_l2_opNorm]
    _ ≤ schattenLPNorm p A * ‖WithLp.toLp 2 x‖ :=
        mul_le_mul_of_nonneg_right (schattenLPNorm_top_le_schattenLPNorm hp A) (norm_nonneg _)

/-- Every Schatten `p`-norm (`1 ≤ p`) dominates `Matrix.entryMaxNorm`. -/
theorem entryMaxNorm_le_schattenLPNorm [DecidableEq n] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (A : Matrix m n ℝ) : entryMaxNorm A ≤ schattenLPNorm p A := by
  open scoped Matrix.Norms.L2Operator in
  have htop : entryMaxNorm A ≤ schattenLPNorm ⊤ A := by
    rw [schattenLPNorm_top_eq_l2_opNorm, entryMaxNorm_le_iff]
    refine ⟨norm_nonneg A, fun i j ↦ ?_⟩
    simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm A i j
  exact htop.trans (schattenLPNorm_top_le_schattenLPNorm hp A)

/-- Every Schatten `p`-norm (`1 ≤ p`) is dominated by `Matrix.entryL1Norm`. -/
theorem schattenLPNorm_le_entryL1Norm [DecidableEq n] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (A : Matrix m n ℝ) : schattenLPNorm p A ≤ entryL1Norm A := by
  open scoped Matrix.Norms.Frobenius in
  have hle_nuc : schattenLPNorm p A ≤ nuclearNorm A := by
    rw [← schattenLPNorm_one_eq_nuclearNorm]
    exact schattenLPNorm_anti_left le_rfl hp A
  have hspec_top : spectralNorm (PaperLib.Matrix.polarFactor A) ≤ 1 :=
    spectralNorm_polarFactor_le_one A
  have hmax : entryMaxNorm (PaperLib.Matrix.polarFactor A) ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    have h1 : entryMaxNorm (PaperLib.Matrix.polarFactor A) ≤
        schattenLPNorm ⊤ (PaperLib.Matrix.polarFactor A) :=
      entryMaxNorm_le_schattenLPNorm le_top (PaperLib.Matrix.polarFactor A)
    rw [schattenLPNorm_top_eq_l2_opNorm, ← spectralNorm_eq_l2OpNorm] at h1
    exact h1.trans hspec_top
  calc schattenLPNorm p A
      ≤ nuclearNorm A := hle_nuc
    _ = ⟪PaperLib.Matrix.polarFactor A, A⟫_ℝ := by
        rw [real_inner_comm, inner_polarFactor_eq_nuclearNorm]
    _ ≤ entryMaxNorm (PaperLib.Matrix.polarFactor A) * entryL1Norm A :=
        isDualNormPair_entryMaxNorm_entryL1Norm.inner_le (PaperLib.Matrix.polarFactor A) A
    _ ≤ 1 * entryL1Norm A := mul_le_mul_of_nonneg_right hmax (entryL1Norm_nonneg A)
    _ = entryL1Norm A := one_mul _

end SchattenAndComparisons

/-! ### 4. Frobenius Dual-Norm Pairs (`entryLPNorm` and `schattenLPNorm`) -/

section DualNormPairs

open scoped Matrix.Norms.Frobenius

private lemma matInner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simpa [RCLike.conj_to_real] using frobenius_inner_smul_left c A B

private lemma isDualNormPair_of_smul_bridge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (smul' : ℝ → E → E)
    (hinner_smul : ∀ (c : ℝ) (x y : E), ⟪smul' c x, y⟫_ℝ = c * ⟪x, y⟫_ℝ)
    {p q : E → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp_smul : ∀ (c : ℝ) (x : E), p (smul' c x) = |c| * p x)
    (hq_smul : ∀ (c : ℝ) (x : E), q (smul' c x) = |c| * q x)
    (hinner : ∀ x y : E, ⟪x, y⟫_ℝ ≤ p x * q y)
    (hatt_p : ∀ x : E, ∃ y : E, q y ≤ 1 ∧ ⟪x, y⟫_ℝ = p x)
    (hatt_q : ∀ y : E, ∃ x : E, p x ≤ 1 ∧ ⟪y, x⟫_ℝ = q y) :
    TauCeti.IsDualNormPair p q := by
  have hsmul_eq : ∀ (c : ℝ) (x : E), c • x = smul' c x := fun c x ↦
    ext_inner_right ℝ fun y ↦ by rw [inner_smul_left, RCLike.conj_to_real, hinner_smul]
  exact TauCeti.IsDualNormPair.of_exists_dual_eq hp0 hq0
    (fun c x ↦ by rw [hsmul_eq, hp_smul])
    (fun c x ↦ by rw [hsmul_eq, hq_smul])
    hinner hatt_p fun v ↦ let ⟨x, hx, h⟩ := hatt_q v; ⟨x, hx, by rw [real_inner_comm]; exact h⟩

private lemma exists_schattenLPNorm_dual_attainment {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) (A : Matrix m n ℝ) :
    ∃ B : Matrix m n ℝ, schattenLPNorm q B ≤ 1 ∧ ⟪A, B⟫_ℝ = schattenLPNorm p A := by
  classical
  let _ : p.HolderConjugate q := hpq
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  obtain ⟨U, V, σ, hU, hV, -, hA⟩ := exists_compactSVD_pos A
  obtain ⟨w, hw_norm, hw_dot⟩ := exists_piLp_unit_sum_mul_eq hpq.symm σ
  let B : Matrix m n ℝ := U * Matrix.diagonal w * Vᵀ
  refine ⟨B, ?_, ?_⟩
  · simpa only [B, schattenLPNorm_svd hq1 hU hV w] using hw_norm
  · have htr : (Aᵀ * B).trace = w ⬝ᵥ σ := by
      calc (Aᵀ * B).trace
          = ((U * Matrix.diagonal σ * Vᵀ)ᵀ * (U * Matrix.diagonal w * Vᵀ)).trace := by
            conv_lhs => rw [hA]
        _ = (V * Matrix.diagonal σ * Uᵀ * (U * Matrix.diagonal w * Vᵀ)).trace := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.diagonal_transpose, Matrix.mul_assoc V (Matrix.diagonal σ) Uᵀ]
        _ = (V * (Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal w) * Vᵀ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Vᵀ * V * (Matrix.diagonal σ * Matrix.diagonal w)).trace := by
            rw [hU, Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = ∑ k : Fin A.rank, σ k * w k := by
            rw [hV, Matrix.one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        _ = w ⬝ᵥ σ := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [matInner_eq_frobeniusBilin, frobeniusBilin_eq_trace_transpose_mul, htr, hw_dot]
    conv_rhs => rw [hA]
    rw [schattenLPNorm_svd hp1 hU hV σ]

/-- For every conjugate pair `p.HolderConjugate q`, `(Matrix.entryLPNorm p, Matrix.entryLPNorm q)`
is a `TauCeti.IsDualNormPair` under the Frobenius inner product. -/
theorem isDualNormPair_entryLPNorm {m n : Type*} [Fintype m] [Fintype n]
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) :
    TauCeti.IsDualNormPair (entryLPNorm p (m := m) (n := n))
      (entryLPNorm q (m := m) (n := n)) := by
  let _ : p.HolderConjugate q := hpq
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  refine isDualNormPair_of_smul_bridge (fun c A ↦ c • A) matInner_smul_left
    (entryLPNorm_nonneg p) (entryLPNorm_nonneg q)
    (entryLPNorm_smul hp1) (entryLPNorm_smul hq1)
    (fun A B ↦ ?_) (fun A ↦ ?_) (fun B ↦ ?_)
  · have hdot : ⟪A, B⟫_ℝ = (fun ij : m × n ↦ A ij.1 ij.2) ⬝ᵥ (fun ij : m × n ↦ B ij.1 ij.2) := by
      rw [matInner_eq_frobeniusBilin, frobeniusBilin_apply, dotProduct, Fintype.sum_prod_type]
    rw [hdot]
    exact (le_abs_self _).trans (abs_dotProduct_le_piLp_mul_piLp hpq _ _)
  · obtain ⟨u, hu_norm, hu_dot⟩ :=
      exists_piLp_unit_sum_mul_eq hpq.symm (fun ij : m × n ↦ A ij.1 ij.2)
    let B : Matrix m n ℝ := Matrix.of fun i j ↦ u (i, j)
    refine ⟨B, ?_, ?_⟩
    · simpa only [entryLPNorm_def, B, Matrix.of_apply] using hu_norm
    · rw [matInner_eq_frobeniusBilin, frobeniusBilin_apply, entryLPNorm_def, ← hu_dot, dotProduct,
        Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · obtain ⟨u, hu_norm, hu_dot⟩ :=
      exists_piLp_unit_sum_mul_eq hpq (fun ij : m × n ↦ B ij.1 ij.2)
    let A : Matrix m n ℝ := Matrix.of fun i j ↦ u (i, j)
    refine ⟨A, ?_, ?_⟩
    · simpa only [entryLPNorm_def, A, Matrix.of_apply] using hu_norm
    · rw [matInner_eq_frobeniusBilin, frobeniusBilin_apply, entryLPNorm_def, ← hu_dot, dotProduct,
        Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- For every conjugate pair `p.HolderConjugate q`,
`(Matrix.schattenLPNorm p, Matrix.schattenLPNorm q)` is a `TauCeti.IsDualNormPair` under the
Frobenius inner product. -/
theorem isDualNormPair_schattenLPNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) :
    TauCeti.IsDualNormPair (schattenLPNorm p (m := m) (n := n))
      (schattenLPNorm q (m := m) (n := n)) := by
  let _ : p.HolderConjugate q := hpq
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hq1 : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  refine isDualNormPair_of_smul_bridge (fun c A ↦ c • A) matInner_smul_left
    (schattenLPNorm_nonneg p) (schattenLPNorm_nonneg q)
    (schattenLPNorm_smul hp1) (schattenLPNorm_smul hq1)
    (fun A B ↦ ?_) (exists_schattenLPNorm_dual_attainment hpq)
    (fun B ↦ by
      obtain ⟨A, hA_norm, hBA⟩ := exists_schattenLPNorm_dual_attainment hpq.symm B
      exact ⟨A, hA_norm, hBA⟩)
  rw [matInner_eq_frobeniusBilin, frobeniusBilin_eq_trace_transpose_mul]
  exact (le_abs_self _).trans (abs_trace_transpose_mul_le_schattenLPNorm_mul hpq A B)

end DualNormPairs

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- Strict separation `entryMaxNorm J < schattenLPNorm 1 J < entryL1Norm J` (`1 < 2 < 4`) on the
rank-one all-ones `Fin 2 × Fin 2` matrix `J`. -/
theorem exists_entryMaxNorm_lt_schattenLPNorm_lt_entryL1Norm_fin_two :
    ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
      entryMaxNorm J = 1 ∧ schattenLPNorm 1 J = 2 ∧ entryL1Norm J = 4 ∧
      entryMaxNorm J < schattenLPNorm 1 J ∧ schattenLPNorm 1 J < entryL1Norm J := by
  let u : Fin 2 → ℝ := fun _ ↦ 1
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec u u
  have hu2 : ‖WithLp.toLp 2 u‖ = Real.sqrt 2 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    norm_num [u]
  have hmax : entryMaxNorm J = 1 := by
    refine le_antisymm ?_ ?_
    · rw [entryMaxNorm_le_iff]
      exact ⟨zero_le_one, fun i j ↦ by simp [J, u, Matrix.vecMulVec_apply]⟩
    · simpa only [J, u, vecMulVec_apply, mul_one, abs_one] using abs_entry_le_entryMaxNorm J 0 0
  have hsch1 : schattenLPNorm 1 J = 2 := by
    rw [schattenLPNorm_vecMulVec le_rfl u u, hu2, Real.mul_self_sqrt (by norm_num)]
  have hl1 : entryL1Norm J = 4 := by
    rw [entryL1Norm_def, Fin.sum_univ_two]
    simp [J, u, Matrix.vecMulVec_apply]
    norm_num
  exact ⟨J, hmax, hsch1, hl1, by linarith, by linarith⟩

/-- Explicit `Fin 2` duality attainment witness for `(schattenLPNorm p, schattenLPNorm q)` at
`p = 1`, `q = ⊤` and `p = 2`, `q = 2`. -/
theorem isDualNormPair_schattenLPNorm_witness_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      TauCeti.IsDualNormPair (schattenLPNorm (m := Fin 2) (n := Fin 2) 1)
        (schattenLPNorm (m := Fin 2) (n := Fin 2) ⊤) ∧
      TauCeti.IsDualNormPair (schattenLPNorm (m := Fin 2) (n := Fin 2) 2)
        (schattenLPNorm (m := Fin 2) (n := Fin 2) 2) ∧
      schattenLPNorm 1 A = 3 ∧ schattenLPNorm ⊤ A = 2 ∧ schattenLPNorm 2 A = Real.sqrt 5 := by
  let d : Fin 2 → ℝ := ![2, -1]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  have h1 : schattenLPNorm 1 A = 3 := by
    rw [show A = Matrix.diagonal d from rfl, schattenLPNorm_diagonal le_rfl d,
      piLp_norm_one_eq_sum_abs, Fin.sum_univ_two]
    norm_num [d]
  have htop : schattenLPNorm ⊤ A = 2 := by
    rw [show A = Matrix.diagonal d from rfl, schattenLPNorm_diagonal le_top d, PiLp.norm_toLp]
    refine le_antisymm
      ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by fin_cases i <;> norm_num [d])
      (by simpa [d] using norm_le_pi_norm d 0)
  have h2 : schattenLPNorm 2 A = Real.sqrt 5 := by
    rw [schattenLPNorm_two_eq_sqrt_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [A, d]
  have h22 : (2 : ℝ≥0∞).HolderConjugate 2 := ⟨ENNReal.inv_two_add_inv_two.trans inv_one.symm⟩
  exact ⟨A, isDualNormPair_schattenLPNorm ENNReal.HolderConjugate.one_top,
    isDualNormPair_schattenLPNorm h22, h1, htop, h2⟩

end Witnesses

end Matrix
