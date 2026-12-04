module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreAsymptotics
public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreLUEDet

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exact Finite-`N` LOE (`β = 1`) Scalar Fredholm Determinant Identity

This module proves the exact finite-`N` Laguerre Orthogonal Ensemble (`β = 1`, even
`N = 2 * (m + 1)`, `d ≥ 1`, `t > 0`) largest-eigenvalue CDF identity in terms of two explicit
scalar Fredholm determinants built from `laguerrePsi`, its Volterra integral, and
`laguerreRecCoeff`.

## Main declarations

* `ProbabilityTheory.det_add_vecMulVec`, `ProbabilityTheory.det_skewSymm_add_symmRankOne`,
  `ProbabilityTheory.det_one_sub_add_rankOne_eq`: exact adjugate-based rank-one determinant
  identities.
* `ProbabilityTheory.laguerrePsiTotal`, `ProbabilityTheory.laguerrePsiVolterra`,
  `ProbabilityTheory.laguerrePsiVolterra_eq_tail_sub_half_total`,
  `ProbabilityTheory.integral_Ioi_deriv_mul_laguerrePsi`,
  `ProbabilityTheory.laguerreRecCoeff_mul_laguerrePsiTotal`,
  `ProbabilityTheory.laguerreRecCoeff_mul_laguerrePsiVolterra`: total and Volterra integrals of
  `laguerrePsi` and their two-step recurrences.
* `ProbabilityTheory.laguerreTridiagInv`,
  `ProbabilityTheory.skewGram_laguerrePsi_Ioi_mul_tridiagInv`: exact tridiagonal inverse of the
  skew-orthogonal Gram matrix `A_∞`.
* `ProbabilityTheory.laguerreLOECoeff`, `ProbabilityTheory.laguerreLOEQKernel`,
  `ProbabilityTheory.laguerreLOEPKernel`,
  `ProbabilityTheory.laguerreLOE_ratio_sq_eq_fredholmDet`,
  `ProbabilityTheory.stdRealMatrixMeasure_eigenvalues₀_max_le_sq_eq_fredholmDet`: exact finite-`N`
  LOE scalar Fredholm determinant identity.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Topology

namespace ProbabilityTheory

/-! ### Exact rank-one determinant identities -/

private lemma det_updateRow_eq_dot_adjugate {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (r : Fin N) (v : Fin N → ℝ) :
    (A.updateRow r v).det = ∑ j : Fin N, v j * A.adjugate j r := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply, mul_comm]

/-- **General matrix determinant lemma** (no invertibility required):
`det(A + u vᵀ) = det(A) + v ⬝ᵥ (A.adjugate *ᵥ u)`. -/
theorem det_add_vecMulVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (u v : Fin N → ℝ) :
    (A + Matrix.vecMulVec u v).det = A.det + dotProduct v (A.adjugate.mulVec u) := by
  classical
  let M : Finset (Fin N) → Matrix (Fin N) (Fin N) ℝ := fun S ↦
    Matrix.of fun i j ↦ if i ∈ S then A i j + u i * v j else A i j
  have hclear (S : Finset (Fin N)) (r : Fin N) (hr : r ∉ S) :
      ((M S).updateRow r v).det = (A.updateRow r v).det := by
    induction S using Finset.induction_on with
    | empty =>
        congr 1
    | @insert a S ha ih =>
        have har : a ≠ r := fun h ↦ hr (h ▸ Finset.mem_insert_self a S)
        have hrS : r ∉ S := fun h ↦ hr (Finset.mem_insert_of_mem h)
        have hstep : ((M (insert a S)).updateRow r v).det = ((M S).updateRow r v).det := by
          have hrow : ((M (insert a S)).updateRow r v).updateRow a
              (((M (insert a S)).updateRow r v) a +
                (-u a) • ((M (insert a S)).updateRow r v) r) = (M S).updateRow r v := by
            ext i j
            by_cases hia : i = a
            · subst hia
              simp [Matrix.updateRow_apply, har, M, ha]
            · by_cases hir : i = r
              · subst hir
                simp [Matrix.updateRow_apply, hia]
              · simp [Matrix.updateRow_apply, hia, hir, M]
          rw [← hrow, Matrix.det_updateRow_add_smul_self _ har]
        rw [hstep, ih hrS]
  have hind (S : Finset (Fin N)) :
      (M S).det = A.det + ∑ r ∈ S, u r * (A.updateRow r v).det := by
    induction S using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty, add_zero]
        congr 1
    | @insert r S hr ih =>
        have hupd : M (insert r S) = (M S).updateRow r (A r + u r • v) := by
          ext i j
          by_cases hir : i = r
          · subst hir; simp [M, Matrix.updateRow_apply]
          · simp [M, Matrix.updateRow_apply, hir]
        have hbase : (M S).updateRow r (A r) = M S := by
          ext i j
          by_cases hir : i = r
          · subst hir; simp [M, Matrix.updateRow_apply, hr]
          · simp [M, Matrix.updateRow_apply, hir]
        rw [hupd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hbase,
          hclear S r hr, ih, Finset.sum_insert hr]
        ring
  have huniv : M Finset.univ = A + Matrix.vecMulVec u v := by
    ext i j; simp [M, Matrix.vecMulVec_apply]
  rw [← huniv, hind Finset.univ]
  congr 1
  simp_rw [det_updateRow_eq_dot_adjugate, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- For any even-dimensional skew-symmetric matrix `S` (`Sᵀ = -S`), adding a symmetric rank-one
perturbation `c • (v vᵀ)` leaves the determinant unchanged. -/
theorem det_skewSymm_add_symmRankOne {m : ℕ}
    {S : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ}
    (hS : Sᵀ = -S) (v : Fin (2 * (m + 1)) → ℝ) (c : ℝ) :
    (S + Matrix.vecMulVec (c • v) v).det = S.det := by
  rw [det_add_vecMulVec]
  have hadj_skew : S.adjugateᵀ = -S.adjugate := by
    rw [Matrix.adjugate_transpose, hS]
    ext i j
    rw [Matrix.neg_apply, Matrix.adjugate_apply, Matrix.adjugate_apply]
    have hneg : (-S).updateRow j (Pi.single i (1 : ℝ)) =
        (-1 : ℝ) • (S.updateRow j (Pi.single i (-1 : ℝ))) := by
      ext a b
      by_cases haj : a = j
      · subst haj
        by_cases hbi : b = i
        · subst hbi; simp [Matrix.updateRow_apply]
        · simp [Matrix.updateRow_apply, hbi]
      · simp [Matrix.updateRow_apply, haj]
    rw [hneg, Matrix.det_smul, Fintype.card_fin]
    have hpow : (-1 : ℝ) ^ (2 * (m + 1)) = 1 := by rw [pow_mul]; norm_num
    have hrow : (S.updateRow j (Pi.single i (-1 : ℝ))).det =
        -(S.updateRow j (Pi.single i (1 : ℝ))).det := by
      have hs : Pi.single i (-1 : ℝ) = (-1 : ℝ) • Pi.single i (1 : ℝ) := by
        ext b; by_cases hbi : b = i <;> simp [hbi]
      rw [hs, Matrix.det_updateRow_smul]; ring
    rw [hpow, one_mul, hrow]
  have hzero : dotProduct v (S.adjugate.mulVec (c • v)) = 0 := by
    have h1 : dotProduct v (S.adjugate.mulVec (c • v)) =
        c * dotProduct v (S.adjugate.mulVec v) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have h2 : dotProduct v (S.adjugate.mulVec v) = -dotProduct v (S.adjugate.mulVec v) := by
      calc dotProduct v (S.adjugate.mulVec v)
          = dotProduct (S.adjugateᵀ.mulVec v) v := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct ((-S.adjugate).mulVec v) v := by rw [hadj_skew]
        _ = -dotProduct (S.adjugate.mulVec v) v := by rw [Matrix.neg_mulVec, neg_dotProduct]
        _ = -dotProduct v (S.adjugate.mulVec v) := by rw [dotProduct_comm]
    have h3 : dotProduct v (S.adjugate.mulVec v) = 0 := by linarith
    rw [h1, h3, mul_zero]
  rw [hzero, add_zero]

/-- Exact rank-one Fredholm-splitting identity (no invertibility required):
`det(1 - H + u vᵀ) = (v ⬝ᵥ u) * det(1 - H) + det(1 - H + u (Hᵀ v)ᵀ)`. -/
theorem det_one_sub_add_rankOne_eq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (u v : Fin N → ℝ) :
    (1 - H + Matrix.vecMulVec u v).det =
      (dotProduct v u) * (1 - H).det +
        (1 - H + Matrix.vecMulVec u (Hᵀ.mulVec v)).det := by
  rw [det_add_vecMulVec (1 - H) u v, det_add_vecMulVec (1 - H) u (Hᵀ.mulVec v)]
  have hdiff :
      dotProduct v ((1 - H).adjugate.mulVec u) -
          dotProduct (Hᵀ.mulVec v) ((1 - H).adjugate.mulVec u) =
        dotProduct v u * (1 - H).det := by
    have h1 : dotProduct (Hᵀ.mulVec v) ((1 - H).adjugate.mulVec u) =
        dotProduct v ((H * (1 - H).adjugate).mulVec u) := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hmat : (1 - H).adjugate - H * (1 - H).adjugate = (1 - H) * (1 - H).adjugate := by
      rw [Matrix.sub_mul, Matrix.one_mul]
    rw [h1, ← dotProduct_sub, ← Matrix.sub_mulVec, hmat,
      Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, mul_comm]
  linarith

/-! ### Total and Volterra integrals of `laguerrePsi` -/

/-- Total integral `I_k = ∫_{0}^∞ ψ_k(y) dy` of the Laguerre LOE function `laguerrePsi d k`. -/
def laguerrePsiTotal (d k : ℕ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), laguerrePsi d k y ∂volume

/-- Definitional expansion of `ProbabilityTheory.laguerrePsiTotal`. -/
theorem laguerrePsiTotal_def (d k : ℕ) :
    laguerrePsiTotal d k = ∫ y in Set.Ioi (0 : ℝ), laguerrePsi d k y ∂volume := (rfl)

/-- Volterra integral `(E ψ_k)(x) = (1/2) ∫_0^∞ realSign(y - x) ψ_k(y) dy`. -/
def laguerrePsiVolterra (d k : ℕ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y in Set.Ioi (0 : ℝ), realSign (y - x) * laguerrePsi d k y ∂volume

/-- Definitional expansion of `ProbabilityTheory.laguerrePsiVolterra`. -/
theorem laguerrePsiVolterra_def (d k : ℕ) (x : ℝ) :
    laguerrePsiVolterra d k x =
      (1 / 2 : ℝ) * ∫ y in Set.Ioi (0 : ℝ), realSign (y - x) * laguerrePsi d k y ∂volume := (rfl)

/-- Pointwise relation `laguerrePhi d k x = √x * laguerrePsi d k x` for `x > 0`. -/
theorem laguerrePhi_eq_sqrt_mul_laguerrePsi (d k : ℕ) {x : ℝ} (hx : 0 < x) :
    laguerrePhi d k x = Real.sqrt x * laguerrePsi d k x := by
  rw [laguerrePhi_def, laguerrePsi_def, Real.sqrt_eq_rpow x]
  have hpow : x ^ ((1 : ℝ) / 2) * x ^ (((d : ℝ) - 1) / 2) = x ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [← hpow]; ring

/-- For `1 ≤ d` and `0 ≤ x`, `(E ψ_k)(x) = ∫_x^∞ ψ_k(y) dy - (1/2) I_k`. -/
theorem laguerrePsiVolterra_eq_tail_sub_half_total {d : ℕ} (hd : 1 ≤ d) (k : ℕ) {x : ℝ}
    (hx : 0 ≤ x) :
    laguerrePsiVolterra d k x =
      (∫ y in Set.Ioi x, laguerrePsi d k y ∂volume) - (1 / 2 : ℝ) * laguerrePsiTotal d k := by
  rw [laguerrePsiVolterra_def, laguerrePsiTotal_def]
  have hint := integrableOn_laguerrePsi_Ioi hd k
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hcong :
        ∫ y in Set.Ioi (0 : ℝ), realSign (y - 0) * laguerrePsi d k y ∂volume =
          ∫ y in Set.Ioi (0 : ℝ), laguerrePsi d k y ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [sub_zero, realSign_of_pos hy, one_mul]
    rw [hcong]; ring
  · have hunion : Set.Ioi (0 : ℝ) = Set.Ioo 0 x ∪ Set.Ici x :=
      (Set.Ioo_union_Ici_eq_Ioi hx_pos).symm
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) x) (Set.Ici x) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
    have hsub1 : Set.Ioo (0 : ℝ) x ⊆ Set.Ioi 0 := Set.Ioo_subset_Ioi_self
    have hsub2 : Set.Ici x ⊆ Set.Ioi 0 := Set.Ici_subset_Ioi.mpr hx_pos
    have hmeas : Measurable (fun y : ℝ ↦ realSign (y - x)) :=
      measurable_realSign.comp (measurable_id.sub measurable_const)
    have hint_sgn : IntegrableOn (fun y ↦ realSign (y - x) * laguerrePsi d k y)
        (Set.Ioi 0) volume := by
      refine hint.norm.mono' (hmeas.aestronglyMeasurable.mul hint.aestronglyMeasurable) ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_right (abs_realSign_le_one (y - x))
        (abs_nonneg (laguerrePsi d k y))
    have hsplit_sgn :
        ∫ y in Set.Ioi (0 : ℝ), realSign (y - x) * laguerrePsi d k y ∂volume =
          (∫ y in Set.Ioo 0 x, realSign (y - x) * laguerrePsi d k y ∂volume) +
            ∫ y in Set.Ici x, realSign (y - x) * laguerrePsi d k y ∂volume := by
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ici
        (hint_sgn.mono_set hsub1) (hint_sgn.mono_set hsub2)]
    have hleft :
        ∫ y in Set.Ioo 0 x, realSign (y - x) * laguerrePsi d k y ∂volume =
          -(∫ y in Set.Ioo 0 x, laguerrePsi d k y ∂volume) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [realSign_of_neg (sub_neg.mpr hy.2)]; ring
    have hright :
        ∫ y in Set.Ici x, realSign (y - x) * laguerrePsi d k y ∂volume =
          ∫ y in Set.Ioi x, laguerrePsi d k y ∂volume := by
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [realSign_of_pos (sub_pos.mpr hy), one_mul]
    have hsplit_tot :
        ∫ y in Set.Ioi (0 : ℝ), laguerrePsi d k y ∂volume =
          (∫ y in Set.Ioo 0 x, laguerrePsi d k y ∂volume) +
            ∫ y in Set.Ioi x, laguerrePsi d k y ∂volume := by
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ici
        (hint.mono_set hsub1) (hint.mono_set hsub2), MeasureTheory.integral_Ici_eq_integral_Ioi]
    rw [hsplit_sgn, hleft, hright, hsplit_tot]; ring

private lemma abs_laguerrePsiVolterra_le {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (x : ℝ) :
    |laguerrePsiVolterra d k x| ≤
      (1 / 2 : ℝ) * ∫ y in Set.Ioi (0 : ℝ), |laguerrePsi d k y| ∂volume := by
  rw [laguerrePsiVolterra_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  gcongr
  calc |∫ y in Set.Ioi (0 : ℝ), realSign (y - x) * laguerrePsi d k y ∂volume|
      ≤ ∫ y in Set.Ioi (0 : ℝ), |realSign (y - x) * laguerrePsi d k y| ∂volume :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ y in Set.Ioi (0 : ℝ), |laguerrePsi d k y| ∂volume := by
        have h1 : IntegrableOn (fun y ↦ |laguerrePsi d k y|) (Set.Ioi 0) volume :=
          (integrableOn_laguerrePsi_Ioi hd k).abs
        have hmeas : Measurable (fun y : ℝ ↦ realSign (y - x)) :=
          measurable_realSign.comp (measurable_id.sub measurable_const)
        have h2 : IntegrableOn (fun y ↦ |realSign (y - x) * laguerrePsi d k y|)
            (Set.Ioi 0) volume := by
          refine h1.mono' ?_ ?_
          · exact (hmeas.aestronglyMeasurable.mul
              (integrableOn_laguerrePsi_Ioi hd k).aestronglyMeasurable).norm
          · filter_upwards with y
            rw [Real.norm_eq_abs, abs_abs, abs_mul]
            simpa using mul_le_mul_of_nonneg_right (abs_realSign_le_one (y - x))
              (abs_nonneg (laguerrePsi d k y))
        refine MeasureTheory.setIntegral_mono_on h2 h1 measurableSet_Ioi fun y _ ↦ ?_
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_right (abs_realSign_le_one (y - x))
          (abs_nonneg (laguerrePsi d k y))

/-- Continuity of `laguerrePsiVolterra d k` on `[0, ∞)`. -/
theorem continuousOn_laguerrePsiVolterra {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ContinuousOn (laguerrePsiVolterra d k) (Set.Ici 0) := by
  have hint := integrableOn_laguerrePsi_Ioi hd k
  have hcont_prim : Continuous (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x,
      (Set.Ioi (0 : ℝ)).indicator (laguerrePsi d k) y) := by
    refine intervalIntegral.continuous_primitive (fun a b ↦ ?_) 0
    have hint_all : Integrable ((Set.Ioi (0 : ℝ)).indicator (laguerrePsi d k)) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hint
    exact hint_all.intervalIntegrable
  have heq : Set.EqOn (laguerrePsiVolterra d k)
      (fun x ↦ (1 / 2 : ℝ) * laguerrePsiTotal d k -
        ∫ y in (0 : ℝ)..x, (Set.Ioi (0 : ℝ)).indicator (laguerrePsi d k) y) (Set.Ici 0) := by
    intro x hx
    dsimp only
    rw [laguerrePsiVolterra_eq_tail_sub_half_total hd k hx, laguerrePsiTotal_def]
    have hsplit : ∫ y in (0 : ℝ)..x, (Set.Ioi (0 : ℝ)).indicator (laguerrePsi d k) y =
        (∫ y in Set.Ioi (0 : ℝ), laguerrePsi d k y ∂volume) -
          ∫ y in Set.Ioi x, laguerrePsi d k y ∂volume := by
      rw [intervalIntegral.integral_of_le hx]
      have hIoc : ∫ y in Set.Ioc 0 x, (Set.Ioi (0 : ℝ)).indicator (laguerrePsi d k) y ∂volume =
          ∫ y in Set.Ioc 0 x, laguerrePsi d k y ∂volume :=
        setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ Set.indicator_of_mem hy.1 _
      rw [hIoc]
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp
      · have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 x ∪ Set.Ioi x :=
          (Set.Ioc_union_Ioi_eq_Ioi hx).symm
        have hdisj : Disjoint (Set.Ioc (0 : ℝ) x) (Set.Ioi x) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1.2
        have hadd : ∫ y in Set.Ioi (0 : ℝ), laguerrePsi d k y ∂volume =
            (∫ y in Set.Ioc 0 x, laguerrePsi d k y ∂volume) +
              ∫ y in Set.Ioi x, laguerrePsi d k y ∂volume := by
          rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
            (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hx))]
        linarith
    rw [hsplit]; ring
  exact (continuous_const.sub hcont_prim).continuousOn.congr heq

private lemma integrableOn_laguerrePsi_mul_volterra {d : ℕ} (hd : 1 ≤ d) (i j : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    IntegrableOn (fun x ↦ laguerrePsi d i x * laguerrePsiVolterra d j x) (Set.Ioi t) volume := by
  let M : ℝ := (1 / 2 : ℝ) * ∫ y in Set.Ioi (0 : ℝ), |laguerrePsi d j y| ∂volume
  have hint_i := (integrableOn_laguerrePsi_Ioi hd i).mono_set (Set.Ioi_subset_Ioi ht)
  refine (hint_i.norm.const_mul M).mono' ?_ ?_
  · have hm_v : AEStronglyMeasurable (laguerrePsiVolterra d j) (volume.restrict (Set.Ioi t)) :=
      ((continuousOn_laguerrePsiVolterra hd j).mono
        (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht))).aestronglyMeasurable
        measurableSet_Ioi
    exact hint_i.aestronglyMeasurable.mul hm_v
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (abs_laguerrePsiVolterra_le hd j x) (abs_nonneg _)

/-- Exact improper FTC for `x ↦ x * laguerrePsi d k x` on `(t, ∞)` (`t ≥ 0`):
`∫_{t}^∞ (1/2)(a_{k+1} ψ_{k+1} - a_k ψ_{k-1}) = - t ψ_k(t)` (and `= 0` at `t = 0`). -/
theorem integral_Ioi_deriv_mul_laguerrePsi {d : ℕ} (hd : 1 ≤ d) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in Set.Ioi t,
        (1 / 2 : ℝ) * (laguerreRecCoeff d (k + 1) * laguerrePsi d (k + 1) u -
          laguerreRecCoeff d k * laguerrePsi d (k - 1) u) ∂volume =
      if t = 0 then 0 else -(t * laguerrePsi d k t) := by
  let g : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (laguerreRecCoeff d (k + 1) * laguerrePsi d (k + 1) u -
    laguerreRecCoeff d k * laguerrePsi d (k - 1) u)
  have hg_int : IntegrableOn g (Set.Ioi 0) volume := by
    have h1 := (integrableOn_laguerrePsi_Ioi hd (k + 1)).const_mul (laguerreRecCoeff d (k + 1))
    have h2 := (integrableOn_laguerrePsi_Ioi hd (k - 1)).const_mul (laguerreRecCoeff d k)
    exact (h1.sub h2).const_mul (1 / 2 : ℝ)
  have hpos_case (a : ℝ) (ha : 0 < a) :
      ∫ u in Set.Ioi a, g u ∂volume = -(a * laguerrePsi d k a) := by
    have hderiv : ∀ u ∈ Set.Ici a, HasDerivAt (fun x ↦ x * laguerrePsi d k x) (g u) u := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha hu
      rcases k with _ | k'
      · have h0 := hasDerivAt_mul_laguerrePsi d 0 hu_pos
        simpa [g, laguerreRecCoeff_zero] using h0
      · have h1 := hasDerivAt_mul_laguerrePsi d (k' + 1) hu_pos
        simpa [g] using h1
    have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (hg_int.mono_set (Set.Ioi_subset_Ioi ha.le)) (tendsto_mul_laguerrePsi_atTop d k)
    linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [↓reduceIte]
    have hseq_pos (n : ℕ) : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    have hseq_lim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hseq_nhdsGT : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        (Eventually.of_forall fun n ↦ hseq_pos n)
    have hrhs : Tendsto (fun n : ℕ ↦ -((((n + 1 : ℕ) : ℝ)⁻¹) *
        laguerrePsi d k (((n + 1 : ℕ) : ℝ)⁻¹))) atTop (nhds 0) := by
      simpa using ((tendsto_mul_laguerrePsi_zero hd k).comp hseq_nhdsGT).neg
    have hlhs : Tendsto (fun n : ℕ ↦ ∫ u in Set.Ioi (((n + 1 : ℕ) : ℝ)⁻¹), g u ∂volume)
        atTop (nhds (∫ u in Set.Ioi (0 : ℝ), g u ∂volume)) := by
      have hrew (n : ℕ) :
          ∫ u in Set.Ioi (((n + 1 : ℕ) : ℝ)⁻¹), g u ∂volume =
            ∫ u in Set.Ioi (0 : ℝ), (Set.Ioi (((n + 1 : ℕ) : ℝ)⁻¹)).indicator g u ∂volume := by
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi,
          Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (hseq_pos n).le)]
      simp_rw [hrew]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun u ↦ ‖g u‖) ?_ hg_int.norm
        ?_ ?_
      · intro n; exact hg_int.aestronglyMeasurable.indicator measurableSet_Ioi
      · intro n
        filter_upwards with u
        by_cases hu : u ∈ Set.Ioi (((n + 1 : ℕ) : ℝ)⁻¹)
        · rw [Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem hu, norm_zero]; exact norm_nonneg _
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hev : ∀ᶠ n : ℕ in atTop, u ∈ Set.Ioi (((n + 1 : ℕ) : ℝ)⁻¹) :=
          hseq_lim.eventually (eventually_lt_nhds hu)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        exact (Set.indicator_of_mem hn g).symm
    have heq_seq (n : ℕ) :
        ∫ u in Set.Ioi (((n + 1 : ℕ) : ℝ)⁻¹), g u ∂volume =
          -((((n + 1 : ℕ) : ℝ)⁻¹) * laguerrePsi d k (((n + 1 : ℕ) : ℝ)⁻¹)) :=
      hpos_case _ (hseq_pos n)
    exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (heq_seq n).symm)
  · simp only [ht_pos.ne', ↓reduceIte]
    exact hpos_case t ht_pos

/-- Two-step recurrence for total integrals: `a_{k+1} I_{k+1} = a_k I_{k-1}`. -/
theorem laguerreRecCoeff_mul_laguerrePsiTotal {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    laguerreRecCoeff d (k + 1) * laguerrePsiTotal d (k + 1) =
      laguerreRecCoeff d k * laguerrePsiTotal d (k - 1) := by
  have h0 := integral_Ioi_deriv_mul_laguerrePsi hd k (le_refl 0)
  simp only [↓reduceIte] at h0
  have h1 := (integrableOn_laguerrePsi_Ioi hd (k + 1)).const_mul (laguerreRecCoeff d (k + 1))
  have h2 := (integrableOn_laguerrePsi_Ioi hd (k - 1)).const_mul (laguerreRecCoeff d k)
  rw [integral_const_mul, integral_sub h1 h2, integral_const_mul, integral_const_mul] at h0
  rw [laguerrePsiTotal_def, laguerrePsiTotal_def]
  linarith

/-- Volterra two-step recurrence: for `1 ≤ d` and `0 < x`,
`a_{k+1} (E ψ_{k+1})(x) - a_k (E ψ_{k-1})(x) = -2 x ψ_k(x)`. -/
theorem laguerreRecCoeff_mul_laguerrePsiVolterra {d : ℕ} (hd : 1 ≤ d) (k : ℕ) {x : ℝ}
    (hx : 0 < x) :
    laguerreRecCoeff d (k + 1) * laguerrePsiVolterra d (k + 1) x -
        laguerreRecCoeff d k * laguerrePsiVolterra d (k - 1) x =
      -(2 * x * laguerrePsi d k x) := by
  rw [laguerrePsiVolterra_eq_tail_sub_half_total hd (k + 1) hx.le,
    laguerrePsiVolterra_eq_tail_sub_half_total hd (k - 1) hx.le]
  have htot := laguerreRecCoeff_mul_laguerrePsiTotal hd k
  have hftc := integral_Ioi_deriv_mul_laguerrePsi hd k hx.le
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne'] at hftc
  have h1 := ((integrableOn_laguerrePsi_Ioi hd (k + 1)).mono_set
    (Set.Ioi_subset_Ioi hx.le)).const_mul (laguerreRecCoeff d (k + 1))
  have h2 := ((integrableOn_laguerrePsi_Ioi hd (k - 1)).mono_set
    (Set.Ioi_subset_Ioi hx.le)).const_mul (laguerreRecCoeff d k)
  rw [integral_const_mul, integral_sub h1 h2, integral_const_mul, integral_const_mul] at hftc
  linarith

/-! ### Exact tridiagonal inverse of the skew-orthogonal Gram matrix `A_∞` -/

/-- Exact skew-symmetric tridiagonal inverse `J_N` of the skew-orthogonal Gram matrix `A_∞`:
`(J_N)_{j, k} = +(a_{j+1}/2)` if `k = j + 1`, `-(a_j/2)` if `j = k + 1`, and `0` otherwise. -/
def laguerreTridiagInv (d N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦
    if k.val = j.val + 1 then laguerreRecCoeff d (j.val + 1) / 2
    else if j.val = k.val + 1 then -(laguerreRecCoeff d j.val / 2)
    else 0

/-- Definitional expansion of `ProbabilityTheory.laguerreTridiagInv`. -/
theorem laguerreTridiagInv_def (d N : ℕ) (j k : Fin N) :
    laguerreTridiagInv d N j k =
      if k.val = j.val + 1 then laguerreRecCoeff d (j.val + 1) / 2
      else if j.val = k.val + 1 then -(laguerreRecCoeff d j.val / 2)
      else 0 := (rfl)

/-- `laguerreTridiagInv d N` is skew-symmetric: `J_Nᵀ = -J_N`. -/
theorem laguerreTridiagInv_transpose (d N : ℕ) :
    (laguerreTridiagInv d N)ᵀ = -laguerreTridiagInv d N := by
  ext j k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, laguerreTridiagInv_def]
  by_cases h1 : j.val = k.val + 1
  · have h2 : k.val ≠ j.val + 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h h1).elim, h1, neg_neg]
  · by_cases h2 : k.val = j.val + 1
    · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_left_iff.mpr fun h ↦ (h h2).elim,
        ite_eq_left_iff.mpr fun h ↦ (h h2).elim, h2]
    · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
        neg_zero]

private lemma laguerreTridiagInv_mulVec_apply (d N : ℕ) (v : Fin N → ℝ) (j : Fin N) :
    (laguerreTridiagInv d N).mulVec v j =
      (if h : j.val + 1 < N then laguerreRecCoeff d (j.val + 1) / 2 * v ⟨j.val + 1, h⟩ else 0) -
      (if h : 0 < j.val then laguerreRecCoeff d j.val / 2 * v ⟨j.val - 1, by omega⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsum :
      ∑ k : Fin N, laguerreTridiagInv d N j k * v k =
        (∑ k : Fin N, if k.val = j.val + 1 then laguerreRecCoeff d (j.val + 1) / 2 * v k else 0) -
        (∑ k : Fin N, if j.val = k.val + 1 then laguerreRecCoeff d j.val / 2 * v k else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [laguerreTridiagInv_def]
    split_ifs with h1 h2
    · omega
    · ring
    · ring
    · ring
  rw [hsum]
  congr 1
  · by_cases hj : j.val + 1 < N
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
      · simp
      · intro k _ hk
        have hne : k.val ≠ j.val + 1 := fun h ↦ hk (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : k.val ≠ j.val + 1 := by omega
      simp [hne]
  · by_cases hj : 0 < j.val
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hj]
      · intro k _ hk
        have hne : j.val ≠ k.val + 1 := fun h ↦ hk (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : j.val ≠ k.val + 1 := by omega
      simp [hne]

/-- For even `N = 2 * (m + 1)`, `laguerreTridiagInv d N` has trivial kernel
(`J_N *ᵥ v = 0 → v = 0`). -/
theorem laguerreTridiagInv_mulVec_eq_zero (d m : ℕ) {v : Fin (2 * (m + 1)) → ℝ}
    (hv : (laguerreTridiagInv d (2 * (m + 1))).mulVec v = 0) : v = 0 := by
  let N := 2 * (m + 1)
  have heven : ∀ r : ℕ, ∀ hr : 2 * r + 1 < N, v ⟨2 * r + 1, hr⟩ = 0 := by
    intro r
    induction r with
    | zero =>
        intro hr
        have h0 := congr_fun hv ⟨0, by omega⟩
        rw [laguerreTridiagInv_mulVec_apply] at h0
        have hr' : 0 + 1 < 2 * (m + 1) := by omega
        simp only [hr', Nat.not_lt_zero, ↓reduceDIte, sub_zero, Pi.zero_apply] at h0
        have ha : laguerreRecCoeff d 1 / 2 ≠ 0 :=
          div_ne_zero (laguerreRecCoeff_pos (by omega)).ne' two_ne_zero
        exact (mul_eq_zero.mp h0).resolve_left ha
    | succ r ih =>
        intro hr
        have hrow := congr_fun hv ⟨2 * r + 2, by omega⟩
        rw [laguerreTridiagInv_mulVec_apply] at hrow
        have hlt1 : 2 * r + 2 + 1 < 2 * (m + 1) := by dsimp [N] at hr; omega
        have hpos1 : 0 < 2 * r + 2 := by omega
        simp only [hlt1, hpos1, ↓reduceDIte, Pi.zero_apply] at hrow
        have hprev : v ⟨2 * r + 2 - 1, by omega⟩ = 0 := ih (by omega)
        rw [hprev, mul_zero, sub_zero] at hrow
        have ha : laguerreRecCoeff d (2 * r + 2 + 1) / 2 ≠ 0 :=
          div_ne_zero (laguerreRecCoeff_pos (by omega)).ne' two_ne_zero
        have hres := (mul_eq_zero.mp hrow).resolve_left ha
        have hidx : (⟨2 * r + 2 + 1, hlt1⟩ : Fin N) = ⟨2 * (r + 1) + 1, hr⟩ :=
          Fin.ext (show 2 * r + 2 + 1 = 2 * (r + 1) + 1 by omega)
        rwa [hidx] at hres
  have hodd : ∀ r : ℕ, ∀ hr : 2 * r < N, v ⟨2 * r, hr⟩ = 0 := by
    intro r
    have hdown : ∀ k : ℕ, k ≤ m → v ⟨2 * (m - k), by omega⟩ = 0 := by
      intro k
      induction k with
      | zero =>
          intro _
          have hrow := congr_fun hv ⟨N - 1, by dsimp [N]; omega⟩
          rw [laguerreTridiagInv_mulVec_apply] at hrow
          have hnot : ¬ (N - 1 + 1 < 2 * (m + 1)) := by dsimp [N]; omega
          have hpos : 0 < N - 1 := by dsimp [N]; omega
          simp only [hnot, hpos, ↓reduceDIte, zero_sub, neg_eq_zero, Pi.zero_apply] at hrow
          have ha : laguerreRecCoeff d (N - 1) / 2 ≠ 0 :=
            div_ne_zero (laguerreRecCoeff_pos (by dsimp [N]; omega)).ne' two_ne_zero
          have hres := (mul_eq_zero.mp hrow).resolve_left ha
          have hidx : (⟨N - 1 - 1, by dsimp [N]; omega⟩ : Fin N) =
              ⟨2 * (m - 0), by dsimp [N]; omega⟩ := Fin.ext (by dsimp [N]; omega)
          rwa [hidx] at hres
      | succ k ih =>
          intro hkm
          have hlt0 : 2 * (m - k) - 1 < 2 * (m + 1) := by omega
          have hrow := congr_fun hv ⟨2 * (m - k) - 1, hlt0⟩
          rw [laguerreTridiagInv_mulVec_apply] at hrow
          have hlt1 : 2 * (m - k) - 1 + 1 < 2 * (m + 1) := by omega
          have hpos1 : 0 < 2 * (m - k) - 1 := by omega
          simp only [hlt1, hpos1, ↓reduceDIte, Pi.zero_apply] at hrow
          have hnext : v ⟨2 * (m - k) - 1 + 1, hlt1⟩ = 0 := by
            have hidx : (⟨2 * (m - k) - 1 + 1, hlt1⟩ : Fin N) =
                ⟨2 * (m - k), by dsimp [N]; omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]; exact ih (by omega)
          rw [hnext, mul_zero, zero_sub, neg_eq_zero] at hrow
          have ha : laguerreRecCoeff d (2 * (m - k) - 1) / 2 ≠ 0 :=
            div_ne_zero (laguerreRecCoeff_pos (by omega)).ne' two_ne_zero
          have hres := (mul_eq_zero.mp hrow).resolve_left ha
          have hidx : (⟨2 * (m - k) - 1 - 1, by omega⟩ : Fin N) =
              ⟨2 * (m - (k + 1)), by dsimp [N]; omega⟩ := Fin.ext (by dsimp; omega)
          rwa [hidx] at hres
    intro hr
    have hrm : r ≤ m := by dsimp [N] at hr; omega
    have hres := hdown (m - r) (Nat.sub_le m r)
    have hidx : (⟨2 * (m - (m - r)), by dsimp [N]; omega⟩ : Fin N) = ⟨2 * r, hr⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [hidx] at hres
  ext i
  simp only [Pi.zero_apply]
  rcases Nat.even_or_odd' i.val with ⟨r, hr | hr⟩
  · have hidx : i = ⟨2 * r, by omega⟩ := Fin.ext hr
    rw [hidx]; exact hodd r (by omega)
  · have hidx : i = ⟨2 * r + 1, by omega⟩ := Fin.ext hr
    rw [hidx]; exact heven r (by omega)

/-- Exact skew-Gram entry identity on `(0, ∞)` in terms of `laguerrePsiVolterra`. -/
theorem skewGram_laguerrePsi_Ioi_apply {d N : ℕ} (i j : Fin N) :
    skewGram (Set.Ioi (0 : ℝ)) (fun k : Fin N ↦ laguerrePsi d k.val) i j =
      ∫ x in Set.Ioi (0 : ℝ), laguerrePsi d i.val x * laguerrePsiVolterra d j.val x ∂volume := by
  rw [skewGram_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [laguerrePsiVolterra_def]
  have hpull :
      ∫ y in Set.Ioi (0 : ℝ), realSign (y - x) * laguerrePsi d i.val x * laguerrePsi d j.val y
          ∂volume =
        laguerrePsi d i.val x *
          ∫ y in Set.Ioi (0 : ℝ), realSign (y - x) * laguerrePsi d j.val y ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
  rw [hpull]; ring

/-- **Exact tridiagonal inverse theorem**: for `1 ≤ d` and even `N = 2 * (m + 1)`, the skew-Gram
matrix `A_∞ = skewGram (Ioi 0) laguerrePsi` and `J_N = laguerreTridiagInv d N` are two-sided
inverses: `A_∞ * J_N = 1` and `J_N * A_∞ = 1`. -/
theorem skewGram_laguerrePsi_Ioi_mul_tridiagInv (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    let N := 2 * (m + 1)
    let A := skewGram (Set.Ioi (0 : ℝ)) (fun k : Fin N ↦ laguerrePsi d k.val)
    let J := laguerreTridiagInv d N
    A * J = 1 ∧ J * A = 1 := by
  intro N A J
  have hA_skew : Aᵀ = -A :=
    skewGram_transpose (fun k : Fin N ↦ integrableOn_laguerrePsi_Ioi hd k.val)
  have hJ_skew : Jᵀ = -J := laguerreTridiagInv_transpose d N
  have hJA_eq_AJt : J * A = (A * J)ᵀ := by
    rw [Matrix.transpose_mul, hJ_skew, hA_skew, neg_mul_neg]
  have hcol_lt (i k : Fin N) (hk : k.val + 1 < N) :
      (A * J) i k = (1 : Matrix (Fin N) (Fin N) ℝ) i k := by
    have hmul : (A * J) i k = -((J.mulVec (fun r ↦ A i r)) k) := by
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hskew_rk : J r k = -J k r := by
        have h := congrFun (congrFun hJ_skew k) r
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        exact h
      rw [hskew_rk]; ring
    rw [hmul, laguerreTridiagInv_mulVec_apply]
    simp only [hk, ↓reduceDIte]
    have hrec_int :
        laguerreRecCoeff d (k.val + 1) / 2 * A i ⟨k.val + 1, hk⟩ -
            (if h : 0 < k.val then laguerreRecCoeff d k.val / 2 * A i ⟨k.val - 1, by omega⟩
              else 0) =
          -(∫ x in Set.Ioi (0 : ℝ), laguerrePhi d i.val x * laguerrePhi d k.val x ∂volume) := by
      have h1 : laguerreRecCoeff d (k.val + 1) / 2 * A i ⟨k.val + 1, hk⟩ =
          ∫ x in Set.Ioi (0 : ℝ), laguerrePsi d i.val x *
            (laguerreRecCoeff d (k.val + 1) / 2 * laguerrePsiVolterra d (k.val + 1) x) ∂volume := by
        dsimp only [A]
        rw [skewGram_laguerrePsi_Ioi_apply, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
      have h2 : (if h : 0 < k.val then laguerreRecCoeff d k.val / 2 * A i ⟨k.val - 1, by omega⟩
          else 0) =
          ∫ x in Set.Ioi (0 : ℝ), laguerrePsi d i.val x *
            (laguerreRecCoeff d k.val / 2 * laguerrePsiVolterra d (k.val - 1) x) ∂volume := by
        by_cases hk0 : 0 < k.val
        · simp only [hk0, ↓reduceDIte]
          dsimp only [A]
          rw [skewGram_laguerrePsi_Ioi_apply, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
        · have hk_eq : k.val = 0 := by omega
          rw [dite_eq_right_iff.mpr fun h ↦ (hk0 h).elim, hk_eq, laguerreRecCoeff_zero]
          simp
      have hint1 : IntegrableOn (fun x ↦ laguerrePsi d i.val x *
          (laguerreRecCoeff d (k.val + 1) / 2 * laguerrePsiVolterra d (k.val + 1) x))
          (Set.Ioi 0) volume := by
        have h := (integrableOn_laguerrePsi_mul_volterra hd i.val (k.val + 1) (le_refl 0)).const_mul
          (laguerreRecCoeff d (k.val + 1) / 2)
        exact IntegrableOn.congr_fun h (fun x _ ↦ by ring) measurableSet_Ioi
      have hint2 : IntegrableOn (fun x ↦ laguerrePsi d i.val x *
          (laguerreRecCoeff d k.val / 2 * laguerrePsiVolterra d (k.val - 1) x))
          (Set.Ioi 0) volume := by
        have h := (integrableOn_laguerrePsi_mul_volterra hd i.val (k.val - 1) (le_refl 0)).const_mul
          (laguerreRecCoeff d k.val / 2)
        exact IntegrableOn.congr_fun h (fun x _ ↦ by ring) measurableSet_Ioi
      rw [h1, h2, ← integral_sub hint1 hint2, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx_pos : 0 < x := hx
      have hvr := laguerreRecCoeff_mul_laguerrePsiVolterra hd k.val hx_pos
      have hphi_i := laguerrePhi_eq_sqrt_mul_laguerrePsi d i.val hx_pos
      have hphi_k := laguerrePhi_eq_sqrt_mul_laguerrePsi d k.val hx_pos
      have hprod : laguerrePhi d i.val x * laguerrePhi d k.val x =
          x * (laguerrePsi d i.val x * laguerrePsi d k.val x) := by
        rw [hphi_i, hphi_k]
        calc Real.sqrt x * laguerrePsi d i.val x * (Real.sqrt x * laguerrePsi d k.val x)
            = (Real.sqrt x * Real.sqrt x) * (laguerrePsi d i.val x * laguerrePsi d k.val x) := by
              ring
          _ = x * (laguerrePsi d i.val x * laguerrePsi d k.val x) := by
              rw [Real.mul_self_sqrt hx_pos.le]
      rw [hprod]
      have hhalf : laguerreRecCoeff d (k.val + 1) / 2 * laguerrePsiVolterra d (k.val + 1) x -
          laguerreRecCoeff d k.val / 2 * laguerrePsiVolterra d (k.val - 1) x =
          -(x * laguerrePsi d k.val x) := by linarith
      calc laguerrePsi d i.val x *
            (laguerreRecCoeff d (k.val + 1) / 2 * laguerrePsiVolterra d (k.val + 1) x) -
          laguerrePsi d i.val x *
            (laguerreRecCoeff d k.val / 2 * laguerrePsiVolterra d (k.val - 1) x)
          = laguerrePsi d i.val x *
              (laguerreRecCoeff d (k.val + 1) / 2 * laguerrePsiVolterra d (k.val + 1) x -
               laguerreRecCoeff d k.val / 2 * laguerrePsiVolterra d (k.val - 1) x) := by ring
        _ = laguerrePsi d i.val x * -(x * laguerrePsi d k.val x) := by rw [hhalf]
        _ = -(x * (laguerrePsi d i.val x * laguerrePsi d k.val x)) := by ring
    rw [hrec_int, neg_neg, integral_laguerrePhi_mul_Ioi, Matrix.one_apply]
    by_cases hik : i = k
    · simp [hik]
    · have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
      simp [hik, hne]
  have hAJ : A * J = 1 := by
    let lastIdx : Fin N := ⟨N - 1, by omega⟩
    let prevIdx : Fin N := ⟨N - 2, by omega⟩
    let eLast : Fin N → ℝ := Pi.single lastIdx 1
    let ePrev : Fin N → ℝ := Pi.single prevIdx 1
    let u : Fin N → ℝ := (A * J).mulVec eLast
    have hJeLast : J.mulVec eLast = (laguerreRecCoeff d (N - 1) / 2) • ePrev := by
      ext j
      rw [laguerreTridiagInv_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hjp : j = prevIdx
      · subst hjp
        have hlt : prevIdx.val + 1 < N := by dsimp [prevIdx, N]; omega
        have hEq : (⟨prevIdx.val + 1, hlt⟩ : Fin N) = lastIdx :=
          Fin.ext (by dsimp [prevIdx, lastIdx, N]; omega)
        have hsingle1 : eLast ⟨prevIdx.val + 1, hlt⟩ = 1 := by rw [hEq]; simp [eLast]
        have hrec_eq : prevIdx.val + 1 = N - 1 := by dsimp [prevIdx, N]; omega
        simp only [hlt, ↓reduceDIte]
        rw [hsingle1, mul_one, hrec_eq]
        have hsecond : (if h : 0 < prevIdx.val then
            laguerreRecCoeff d prevIdx.val / 2 * eLast ⟨prevIdx.val - 1, by omega⟩
            else 0) = 0 := by
          split_ifs with hp
          · have hne : (⟨prevIdx.val - 1, by omega⟩ : Fin N) ≠ lastIdx := fun h ↦ by
              have := congrArg Fin.val h; dsimp [prevIdx, lastIdx, N] at this; omega
            simp [eLast, hne]
          · rfl
        rw [hsecond, sub_zero]
        simp [ePrev]
      · have hfirst : (if h : j.val + 1 < N then
            laguerreRecCoeff d (j.val + 1) / 2 * eLast ⟨j.val + 1, h⟩ else 0) = 0 := by
          split_ifs with hlt
          · have hne : (⟨j.val + 1, hlt⟩ : Fin N) ≠ lastIdx := fun h ↦ hjp (Fin.ext (by
              have := congrArg Fin.val h; dsimp [prevIdx, lastIdx, N] at this ⊢; omega))
            simp [eLast, hne]
          · rfl
        have hsecond : (if h : 0 < j.val then
            laguerreRecCoeff d j.val / 2 * eLast ⟨j.val - 1, by omega⟩ else 0) = 0 := by
          split_ifs with hp
          · have hne : (⟨j.val - 1, by omega⟩ : Fin N) ≠ lastIdx := fun h ↦ by
              have := congrArg Fin.val h; dsimp [lastIdx, N] at this; omega
            simp [eLast, hne]
          · rfl
        rw [hfirst, hsecond, sub_zero]
        simp [ePrev, hjp]
    have hJA_ePrev : (J * A).mulVec ePrev = ePrev := by
      ext i
      have hcol_ePrev : (J * A).mulVec ePrev i = (J * A) i prevIdx := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single prevIdx]
        · simp [ePrev]
        · intro k _ hk; simp [ePrev, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcol_ePrev]
      have hJA_col : (J * A) i prevIdx = (A * J) prevIdx i := by
        rw [hJA_eq_AJt, Matrix.transpose_apply]
      rw [hJA_col]
      by_cases hi : i.val + 1 < N
      · rw [hcol_lt prevIdx i hi, Matrix.one_apply]
        dsimp only [ePrev]
        rw [Pi.single_apply]
        by_cases hip : i = prevIdx
        · subst hip; simp
        · have hne : prevIdx ≠ i := fun h ↦ hip h.symm
          simp [hip, hne]
      · have hilast : i = lastIdx := Fin.ext (by dsimp [lastIdx, N]; omega)
        subst hilast
        have hne : lastIdx ≠ prevIdx := fun h ↦ by
          have := congrArg Fin.val h; dsimp [lastIdx, prevIdx, N] at this; omega
        rw [show ePrev lastIdx = 0 by simp [ePrev, hne]]
        rw [Matrix.mul_apply]
        have hdiag : A prevIdx prevIdx = 0 := by
          have h := congrFun (congrFun hA_skew prevIdx) prevIdx
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
          linarith
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hrp : r = prevIdx
        · subst hrp; rw [hdiag, zero_mul]
        · have hJr : J r lastIdx = 0 := by
            dsimp only [J]
            rw [laguerreTridiagInv_def]
            have h1 : lastIdx.val ≠ r.val + 1 := fun h ↦ hrp (Fin.ext (by
              dsimp [prevIdx, lastIdx, N] at h ⊢; omega))
            have h2 : r.val ≠ lastIdx.val + 1 := by dsimp [lastIdx, N]; omega
            simp [h1, h2]
          rw [hJr, mul_zero]
    have hJu : J.mulVec (u - eLast) = 0 := by
      rw [Matrix.mulVec_sub]
      have h1 : J.mulVec u = (J * A).mulVec (J.mulVec eLast) := by
        dsimp only [u]
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mulVec_mulVec]
      rw [h1, hJeLast, Matrix.mulVec_smul, hJA_ePrev, sub_self]
    have hu : u = eLast := sub_eq_zero.mp (laguerreTridiagInv_mulVec_eq_zero d m hJu)
    ext i k
    by_cases hk : k.val + 1 < N
    · exact hcol_lt i k hk
    · have hklast : k = lastIdx := Fin.ext (by dsimp [lastIdx, N]; omega)
      subst hklast
      have h1 := congr_fun hu i
      have hu_i : u i = (A * J) i lastIdx := by
        dsimp only [u]
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single lastIdx]
        · simp [eLast]
        · intro r _ hr; simp [eLast, hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hu_i] at h1
      rw [h1, Matrix.one_apply]
      simp [eLast, Pi.single_apply]
  exact ⟨hAJ, by rw [hJA_eq_AJt, hAJ, Matrix.transpose_one]⟩

/-! ### Exact finite-`N` LOE (`β = 1`) scalar Fredholm determinant identity -/

/-- Exact scalar coefficient `c_N = a_{N-1} I_{N-2} / 4` appearing in the finite-`N` LOE
rank-one Fredholm determinant decomposition. -/
def laguerreLOECoeff (d N : ℕ) : ℝ :=
  laguerreRecCoeff d (N - 1) * laguerrePsiTotal d (N - 2) / 4

/-- Definitional expansion of `ProbabilityTheory.laguerreLOECoeff`. -/
theorem laguerreLOECoeff_def (d N : ℕ) :
    laguerreLOECoeff d N = laguerreRecCoeff d (N - 1) * laguerrePsiTotal d (N - 2) / 4 := (rfl)

/-- At `N = 0`, the Laguerre LOE boundary coefficient vanishes. -/
@[simp]
theorem laguerreLOECoeff_zero (d : ℕ) : laguerreLOECoeff d 0 = 0 := by
  rw [laguerreLOECoeff_def]; simp [laguerreRecCoeff_zero]

/-- At `N = 1`, the Laguerre LOE boundary coefficient vanishes. -/
@[simp]
theorem laguerreLOECoeff_one (d : ℕ) : laguerreLOECoeff d 1 = 0 := by
  rw [laguerreLOECoeff_def]; simp [laguerreRecCoeff_zero]

/-- Primary finite-`N` LOE scalar Fredholm kernel
`Q_N^⊤(x, y) = ∑_{j < N-1} ψ_j(x) (y ψ_j(y)) + (a_{N-1}/2) ψ_{N-1}(x) (E ψ_{N-2})(y)`. -/
def laguerreLOEQKernel (d N : ℕ) (x y : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (N - 1), laguerrePsi d j x * (y * laguerrePsi d j y)) +
    (laguerreRecCoeff d (N - 1) / 2) * laguerrePsi d (N - 1) x * laguerrePsiVolterra d (N - 2) y

/-- Definitional expansion of `ProbabilityTheory.laguerreLOEQKernel`. -/
theorem laguerreLOEQKernel_def (d N : ℕ) (x y : ℝ) :
    laguerreLOEQKernel d N x y =
      (∑ j ∈ Finset.range (N - 1), laguerrePsi d j x * (y * laguerrePsi d j y)) +
        (laguerreRecCoeff d (N - 1) / 2) * laguerrePsi d (N - 1) x *
          laguerrePsiVolterra d (N - 2) y := (rfl)

/-- Rank-one-shifted finite-`N` LOE scalar Fredholm kernel
`P_{N, t}(x, y) = Q_N^⊤(x, y) - c_N (Q_N^⊤(x, t) + c_N ψ_{N-1}(x)) (E ψ_{N-1})(y)`. -/
def laguerreLOEPKernel (d N : ℕ) (t x y : ℝ) : ℝ :=
  laguerreLOEQKernel d N x y -
    laguerreLOECoeff d N *
      (laguerreLOEQKernel d N x t + laguerreLOECoeff d N * laguerrePsi d (N - 1) x) *
      laguerrePsiVolterra d (N - 1) y

/-- Definitional expansion of `ProbabilityTheory.laguerreLOEPKernel`. -/
theorem laguerreLOEPKernel_def (d N : ℕ) (t x y : ℝ) :
    laguerreLOEPKernel d N t x y =
      laguerreLOEQKernel d N x y -
        laguerreLOECoeff d N *
          (laguerreLOEQKernel d N x t + laguerreLOECoeff d N * laguerrePsi d (N - 1) x) *
          laguerrePsiVolterra d (N - 1) y := (rfl)

private lemma fredholmDet_congr_Ioi {K₁ K₂ : ℝ → ℝ → ℝ} {t : ℝ}
    (h : ∀ x ∈ Set.Ioi t, ∀ y ∈ Set.Ioi t, K₁ x y = K₂ x y) :
    bbpFredDet K₁ t = bbpFredDet K₂ t := by
  rw [bbpFredDet_def, bbpFredDet_def]
  congr 1; ext k; congr 1
  rw [bbp_fhTerm_def, bbp_fhTerm_def]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun x hx ↦ ?_
  congr 1; ext i j
  exact h (x i) (hx i (Set.mem_univ i)) (x j) (hx j (Set.mem_univ j))

private lemma skewGram_laguerrePsi_Ioi_sub_Ioo {d N : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t)
    (i j : Fin N) :
    skewGram (Set.Ioo 0 t) (fun k : Fin N ↦ laguerrePsi d k.val) i j -
        (1 / 2 : ℝ) * (∫ u in Set.Ioi t, laguerrePsi d i.val u ∂volume) *
          (∫ v in Set.Ioi t, laguerrePsi d j.val v ∂volume) =
      skewGram (Set.Ioi 0) (fun k : Fin N ↦ laguerrePsi d k.val) i j -
        (∫ x in Set.Ioi t, laguerrePsi d i.val x * laguerrePsiVolterra d j.val x ∂volume) -
        (1 / 2 : ℝ) * laguerrePsiTotal d i.val *
          (∫ v in Set.Ioi t, laguerrePsi d j.val v ∂volume) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioo 0 t ∪ Set.Ici t :=
    (Set.Ioo_union_Ici_eq_Ioi ht).symm
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) t) (Set.Ici t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
  have hsub1 : Set.Ioo (0 : ℝ) t ⊆ Set.Ioi 0 := Set.Ioo_subset_Ioi_self
  have hsub2 : Set.Ici t ⊆ Set.Ioi 0 := Set.Ici_subset_Ioi.mpr ht
  have hint_prod := integrableOn_laguerrePsi_mul_volterra hd i.val j.val (le_refl 0)
  have houter :
      skewGram (Set.Ioi 0) (fun k : Fin N ↦ laguerrePsi d k.val) i j =
        (∫ x in Set.Ioo 0 t, laguerrePsi d i.val x * laguerrePsiVolterra d j.val x ∂volume) +
          ∫ x in Set.Ioi t, laguerrePsi d i.val x * laguerrePsiVolterra d j.val x ∂volume := by
    rw [skewGram_laguerrePsi_Ioi_apply, hunion,
      MeasureTheory.setIntegral_union hdisj measurableSet_Ici
        (hint_prod.mono_set hsub1) (hint_prod.mono_set hsub2),
      MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hinner (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) t) :
      laguerrePsiVolterra d j.val x =
        (1 / 2 : ℝ) * (∫ y in Set.Ioo 0 t, realSign (y - x) * laguerrePsi d j.val y ∂volume) +
          (1 / 2 : ℝ) * ∫ y in Set.Ioi t, laguerrePsi d j.val y ∂volume := by
    rw [laguerrePsiVolterra_def]
    have hint_j := integrableOn_laguerrePsi_Ioi hd j.val
    have hmeas : Measurable (fun y : ℝ ↦ realSign (y - x)) :=
      measurable_realSign.comp (measurable_id.sub measurable_const)
    have hint_sgn : IntegrableOn (fun y ↦ realSign (y - x) * laguerrePsi d j.val y)
        (Set.Ioi 0) volume := by
      refine hint_j.norm.mono' (hmeas.aestronglyMeasurable.mul hint_j.aestronglyMeasurable) ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_right (abs_realSign_le_one (y - x))
        (abs_nonneg (laguerrePsi d j.val y))
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ici
      (hint_sgn.mono_set hsub1) (hint_sgn.mono_set hsub2),
      MeasureTheory.integral_Ici_eq_integral_Ioi]
    have htail :
        ∫ y in Set.Ioi t, realSign (y - x) * laguerrePsi d j.val y ∂volume =
          ∫ y in Set.Ioi t, laguerrePsi d j.val y ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [realSign_of_pos (sub_pos.mpr (lt_trans hx.2 hy)), one_mul]
    rw [htail]; ring
  have hIoo_split :
      ∫ x in Set.Ioo 0 t, laguerrePsi d i.val x * laguerrePsiVolterra d j.val x ∂volume =
        skewGram (Set.Ioo 0 t) (fun k : Fin N ↦ laguerrePsi d k.val) i j +
          (1 / 2 : ℝ) * (∫ x in Set.Ioo 0 t, laguerrePsi d i.val x ∂volume) *
            (∫ y in Set.Ioi t, laguerrePsi d j.val y ∂volume) := by
    have hcongr :
        ∫ x in Set.Ioo 0 t, laguerrePsi d i.val x * laguerrePsiVolterra d j.val x ∂volume =
          ∫ x in Set.Ioo 0 t,
            ((1 / 2 : ℝ) * laguerrePsi d i.val x *
                (∫ y in Set.Ioo 0 t, realSign (y - x) * laguerrePsi d j.val y ∂volume) +
              laguerrePsi d i.val x *
                ((1 / 2 : ℝ) * ∫ y in Set.Ioi t, laguerrePsi d j.val y ∂volume)) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [hinner x hx]; ring
    have hint_part2 : IntegrableOn (fun x ↦ laguerrePsi d i.val x *
        ((1 / 2 : ℝ) * ∫ y in Set.Ioi t, laguerrePsi d j.val y ∂volume))
        (Set.Ioo 0 t) volume :=
      ((integrableOn_laguerrePsi_Ioi hd i.val).mono_set hsub1).mul_const _
    have hint_part1 : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * laguerrePsi d i.val x *
        (∫ y in Set.Ioo 0 t, realSign (y - x) * laguerrePsi d j.val y ∂volume))
        (Set.Ioo 0 t) volume := by
      have hdiff : Set.EqOn
          (fun x ↦ (1 / 2 : ℝ) * laguerrePsi d i.val x *
            (∫ y in Set.Ioo 0 t, realSign (y - x) * laguerrePsi d j.val y ∂volume))
          (fun x ↦ laguerrePsi d i.val x * laguerrePsiVolterra d j.val x -
            laguerrePsi d i.val x *
              ((1 / 2 : ℝ) * ∫ y in Set.Ioi t, laguerrePsi d j.val y ∂volume))
          (Set.Ioo 0 t) := fun x hx ↦ by dsimp only; rw [hinner x hx]; ring
      exact ((hint_prod.mono_set hsub1).sub hint_part2).congr_fun hdiff.symm measurableSet_Ioo
    rw [hcongr, integral_add hint_part1 hint_part2, integral_mul_const]
    have hsg :
        ∫ x in Set.Ioo 0 t, (1 / 2 : ℝ) * laguerrePsi d i.val x *
            (∫ y in Set.Ioo 0 t, realSign (y - x) * laguerrePsi d j.val y ∂volume) ∂volume =
          skewGram (Set.Ioo 0 t) (fun k : Fin N ↦ laguerrePsi d k.val) i j := by
      rw [skewGram_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      have hpull :
          ∫ y in Set.Ioo 0 t, realSign (y - x) * laguerrePsi d i.val x * laguerrePsi d j.val y
              ∂volume =
            laguerrePsi d i.val x *
              ∫ y in Set.Ioo 0 t, realSign (y - x) * laguerrePsi d j.val y ∂volume := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by ring
      rw [hpull]; ring
    rw [hsg]; ring
  have htot_i :
      ∫ x in Set.Ioo 0 t, laguerrePsi d i.val x ∂volume =
        laguerrePsiTotal d i.val - ∫ x in Set.Ioi t, laguerrePsi d i.val x ∂volume := by
    rw [laguerrePsiTotal_def, hunion,
      MeasureTheory.setIntegral_union hdisj measurableSet_Ici
        ((integrableOn_laguerrePsi_Ioi hd i.val).mono_set hsub1)
        ((integrableOn_laguerrePsi_Ioi hd i.val).mono_set hsub2),
      MeasureTheory.integral_Ici_eq_integral_Ioi]
    ring
  rw [hIoo_split, htot_i] at houter
  linarith

private lemma laguerreTridiagInv_mulVec_total (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    let N := 2 * (m + 1)
    (laguerreTridiagInv d N).mulVec (fun k : Fin N ↦ laguerrePsiTotal d k.val) =
      (-(2 * laguerreLOECoeff d N)) • Pi.single ⟨N - 1, by omega⟩ (1 : ℝ) := by
  intro N
  ext j
  rw [laguerreTridiagInv_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j.val + 1 < N
  · have hne : j ≠ ⟨N - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [hj, ↓reduceDIte]
    rw [Pi.single_eq_of_ne hne, mul_zero]
    have hrec := laguerreRecCoeff_mul_laguerrePsiTotal hd j.val
    by_cases hj0 : 0 < j.val
    · simp only [hj0, ↓reduceDIte]; linarith
    · have hjz : j.val = 0 := by omega
      simp only [hj0, ↓reduceDIte]
      rw [hjz, laguerreRecCoeff_zero, zero_mul] at hrec
      rw [hjz]; linarith
  · have hjeq : j = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp [N]; omega)
    have hpos : 0 < j.val := by rw [hjeq]; dsimp [N]; omega
    simp only [hj, hpos, ↓reduceDIte]
    rw [hjeq, Pi.single_eq_same, mul_one, laguerreLOECoeff_def]
    have hsub : N - 1 - 1 = N - 2 := by dsimp [N]; omega
    dsimp only
    rw [hsub]; ring

/-- **Exact finite-`N` LOE (`β = 1`) scalar Fredholm determinant identity**: for all `m : ℕ`,
`1 ≤ d`, and `0 < t` with `N = 2 * (m + 1)`, the squared largest-eigenvalue CDF ratio of
`laguerreLOEWeight d` equals an explicit linear combination of two scalar Fredholm determinants
built from `laguerreLOEQKernel` and `laguerreLOEPKernel`. -/
theorem laguerreLOE_ratio_sq_eq_fredholmDet (m : ℕ) {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) :
    let N := 2 * (m + 1)
    ((∫ x in Set.univ.pi (fun _ : Fin N ↦ Set.Ioo 0 t), laguerreLOEWeight d x ∂volume) /
        (∫ x in posOrthant N, laguerreLOEWeight d x ∂volume)) ^ 2 =
      (laguerreLOECoeff d N * ∫ u in Set.Ioi t, laguerrePsi d (N - 1) u ∂volume) *
          bbpFredDet (laguerreLOEQKernel d N) t +
        bbpFredDet (laguerreLOEPKernel d N t) t := by
  intro N
  let ψ : Fin N → ℝ → ℝ := fun k x ↦ laguerrePsi d k.val x
  let A_inf : Matrix (Fin N) (Fin N) ℝ := skewGram (Set.Ioi (0 : ℝ)) ψ
  let A_t : Matrix (Fin N) (Fin N) ℝ := skewGram (Set.Ioo (0 : ℝ) t) ψ
  let J : Matrix (Fin N) (Fin N) ℝ := laguerreTridiagInv d N
  let b_t : Fin N → ℝ := fun j ↦ ∫ u in Set.Ioi t, laguerrePsi d j.val u ∂volume
  let a_inf : Fin N → ℝ := fun j ↦ laguerrePsiTotal d j.val
  let lastIdx : Fin N := ⟨N - 1, by omega⟩
  let eLast : Fin N → ℝ := Pi.single lastIdx 1
  have hpos_eq : posOrthant N = Set.univ.pi (fun _ : Fin N ↦ Set.Ioi (0 : ℝ)) := by
    ext x; simp [mem_posOrthant]
  have hdb_inf := debruijn_sq_integral_eq_det (m := m + 1) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
    (f := ψ) (fun k ↦ integrableOn_laguerrePsi_Ioi hd k.val)
  have hdb_t := debruijn_sq_integral_eq_det (m := m + 1) (s := Set.Ioo (0 : ℝ) t) measurableSet_Ioo
    (f := ψ) (fun k ↦ (integrableOn_laguerrePsi_Ioi hd k.val).mono_set Set.Ioo_subset_Ioi_self)
  have hrew_inf :
      ∫ x in Set.univ.pi (fun _ : Fin N ↦ Set.Ioi (0 : ℝ)),
          (Matrix.of fun i j : Fin N ↦ ψ i (x j)).det *
            (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) ∂volume =
        laguerrePolyDetConst d N * ∫ x in posOrthant N, laguerreLOEWeight d x ∂volume := by
    rw [← hpos_eq, ← integral_const_mul]
    exact setIntegral_congr_fun (measurableSet_posOrthant N) fun x _ ↦
      det_laguerrePsi_mul_realSign_eq_laguerreLOEWeight d N x
  have hrew_t :
      ∫ x in Set.univ.pi (fun _ : Fin N ↦ Set.Ioo (0 : ℝ) t),
          (Matrix.of fun i j : Fin N ↦ ψ i (x j)).det *
            (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, realSign (x j - x i)) ∂volume =
        laguerrePolyDetConst d N *
          ∫ x in Set.univ.pi (fun _ : Fin N ↦ Set.Ioo 0 t), laguerreLOEWeight d x ∂volume := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun x _ ↦
      det_laguerrePsi_mul_realSign_eq_laguerreLOEWeight d N x
  rw [hrew_inf] at hdb_inf
  rw [hrew_t] at hdb_t
  obtain ⟨hAJ, hJA⟩ := skewGram_laguerrePsi_Ioi_mul_tridiagInv m hd
  have hJdet_Adet : J.det * A_inf.det = 1 := by
    rw [← Matrix.det_mul]; simpa [A_inf, J, ψ, N] using congrArg Matrix.det hJA
  have hratio_eq :
      ((∫ x in Set.univ.pi (fun _ : Fin N ↦ Set.Ioo 0 t), laguerreLOEWeight d x ∂volume) /
          (∫ x in posOrthant N, laguerreLOEWeight d x ∂volume)) ^ 2 =
        J.det * A_t.det := by
    let Knorm : ℝ := (((2 : ℝ) ^ (m + 1) * (N.factorial : ℝ))⁻¹ * laguerrePolyDetConst d N) ^ 2
    have hK_ne : Knorm ≠ 0 := by
      refine pow_ne_zero 2 (mul_ne_zero ?_ (laguerrePolyDetConst_ne_zero d N))
      exact inv_ne_zero (mul_ne_zero (by positivity)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)))
    have hden_ne : ∫ x in posOrthant N, laguerreLOEWeight d x ∂volume ≠ 0 :=
      (integral_laguerreLOEWeight_pos (2 * m + 1) d).ne'
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)]
    have hmul_inf : Knorm * (∫ x in posOrthant N, laguerreLOEWeight d x ∂volume) ^ 2 =
        A_inf.det := by
      dsimp only [Knorm]; rw [← mul_pow, mul_assoc]; exact hdb_inf
    have hmul_t : Knorm *
        (∫ x in Set.univ.pi (fun _ : Fin N ↦ Set.Ioo 0 t), laguerreLOEWeight d x ∂volume) ^ 2 =
        A_t.det := by
      dsimp only [Knorm]; rw [← mul_pow, mul_assoc]; exact hdb_t
    have h1 : Knorm *
        (∫ x in Set.univ.pi (fun _ : Fin N ↦ Set.Ioo 0 t), laguerreLOEWeight d x ∂volume) ^ 2 =
        Knorm * (J.det * A_t.det * (∫ x in posOrthant N, laguerreLOEWeight d x ∂volume) ^ 2) := by
      calc _ = A_t.det := hmul_t
        _ = A_t.det * (J.det * A_inf.det) := by rw [hJdet_Adet, mul_one]
        _ = J.det * A_t.det * A_inf.det := by ring
        _ = J.det * A_t.det *
              (Knorm * (∫ x in posOrthant N, laguerreLOEWeight d x ∂volume) ^ 2) := by
            rw [← hmul_inf]
        _ = _ := by ring
    exact mul_left_cancel₀ hK_ne h1
  let H_raw : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦
      ∫ x in Set.Ioi t, laguerrePsi d i.val x * laguerrePsiVolterra d j.val x ∂volume
  let H_t : Matrix (Fin N) (Fin N) ℝ := J * H_raw
  have hAt_skew : A_tᵀ = -A_t :=
    skewGram_transpose
      (fun k : Fin N ↦ (integrableOn_laguerrePsi_Ioi hd k.val).mono_set Set.Ioo_subset_Ioi_self)
  have hAt_det : A_t.det = (A_t + Matrix.vecMulVec ((-(1 / 2 : ℝ)) • b_t) b_t).det :=
    (det_skewSymm_add_symmRankOne hAt_skew b_t (-(1 / 2 : ℝ))).symm
  have hmat_eq : A_t + Matrix.vecMulVec ((-(1 / 2 : ℝ)) • b_t) b_t =
      A_inf - H_raw - Matrix.vecMulVec ((1 / 2 : ℝ) • a_inf) b_t := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, H_raw, Matrix.of_apply, A_t, A_inf, b_t, a_inf, ψ]
    have h := skewGram_laguerrePsi_Ioi_sub_Ioo hd ht i j
    linarith
  have hJmul_eq : J * (A_inf - H_raw - Matrix.vecMulVec ((1 / 2 : ℝ) • a_inf) b_t) =
      1 - H_t + Matrix.vecMulVec (laguerreLOECoeff d N • eLast) b_t := by
    have hJtot := laguerreTridiagInv_mulVec_total m hd
    have hJrk : J * Matrix.vecMulVec ((1 / 2 : ℝ) • a_inf) b_t =
        Matrix.vecMulVec ((-(laguerreLOECoeff d N)) • eLast) b_t := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : ∑ k : Fin N, J i k * ((1 / 2 : ℝ) * a_inf k * b_t j) =
          (1 / 2 : ℝ) * (J.mulVec a_inf i) * b_t j := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1]
      have h2 := congr_fun hJtot i
      simp only [Pi.smul_apply, smul_eq_mul] at h2
      change (1 / 2 : ℝ) * ((laguerreTridiagInv d N).mulVec
        (fun k : Fin N ↦ laguerrePsiTotal d k.val) i) * b_t j = _
      rw [h2]
      dsimp only [eLast, lastIdx]
      ring
    rw [Matrix.mul_sub, Matrix.mul_sub, hJA, hJrk]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, H_t]
    ring
  rw [hratio_eq, hAt_det, hmat_eq, ← Matrix.det_mul, hJmul_eq,
    det_one_sub_add_rankOne_eq H_t (laguerreLOECoeff d N • eLast) b_t]
  have hdot : dotProduct b_t (laguerreLOECoeff d N • eLast) =
      laguerreLOECoeff d N * ∫ u in Set.Ioi t, laguerrePsi d (N - 1) u ∂volume := by
    rw [dotProduct_smul, smul_eq_mul]
    congr 1
    rw [dotProduct, Finset.sum_eq_single lastIdx]
    · simp [eLast, b_t, lastIdx]
    · intro k _ hk; simp [eLast, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdot]
  let f : Fin N → ℝ → ℝ := fun k x ↦ J.mulVec (fun i ↦ laguerrePsi d i.val x) k
  let g : Fin N → ℝ → ℝ := fun j x ↦ laguerrePsiVolterra d j.val x
  have hf_int (k j : Fin N) : IntegrableOn (fun x ↦ f k x * g j x) (Set.Ioi t) volume := by
    have hexp : (fun x ↦ f k x * g j x) =
        fun x ↦ ∑ i : Fin N, J k i * (laguerrePsi d i.val x * laguerrePsiVolterra d j.val x) := by
      ext x; simp only [f, g, Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp]
    exact integrable_finsetSum _ fun i _ ↦
      (integrableOn_laguerrePsi_mul_volterra hd i.val j.val ht.le).const_mul _
  have hHt_eq : H_t = Matrix.of fun k j ↦ ∫ x in Set.Ioi t, f k x * g j x ∂volume := by
    ext k j
    simp only [H_t, Matrix.mul_apply, H_raw, Matrix.of_apply]
    have hexp : (fun x ↦ f k x * g j x) =
        fun x ↦ ∑ i : Fin N, J k i * (laguerrePsi d i.val x * laguerrePsiVolterra d j.val x) := by
      ext x; simp only [f, g, Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, integral_finsetSum _ fun i _ ↦
      (integrableOn_laguerrePsi_mul_volterra hd i.val j.val ht.le).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
  have hQ_kernel (x y : ℝ) (hy : 0 < y) :
      ∑ k : Fin N, f k x * g k y = laguerreLOEQKernel d N x y := by
    have hsum : ∑ k : Fin N, f k x * g k y =
        ∑ i : Fin N, laguerrePsi d i.val x * (-(J.mulVec (fun k ↦ g k y) i)) := by
      have hskew : ∀ i k : Fin N, J k i = -J i k := fun i k ↦ by
        have h := congrFun (congrFun (laguerreTridiagInv_transpose d N) i) k
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        exact h
      calc ∑ k : Fin N, f k x * g k y
          = ∑ k : Fin N, ∑ i : Fin N, J k i * laguerrePsi d i.val x * g k y := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [f, Matrix.mulVec, dotProduct, Finset.sum_mul]
        _ = ∑ i : Fin N, ∑ k : Fin N, J k i * laguerrePsi d i.val x * g k y := Finset.sum_comm
        _ = ∑ i : Fin N, laguerrePsi d i.val x * (-(J.mulVec (fun k ↦ g k y) i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hskew i k]; ring
    have hrange :
        ∑ i : Fin N, laguerrePsi d i.val x * (-(J.mulVec (fun k ↦ g k y) i)) =
          ∑ i ∈ Finset.range N,
            if h : i < N then laguerrePsi d i x * (-(J.mulVec (fun k ↦ g k y) ⟨i, h⟩))
            else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hsum, hrange, laguerreLOEQKernel_def]
    have hN_eq : Finset.range N = Finset.range ((N - 1) + 1) :=
      congrArg Finset.range (by dsimp [N]; omega)
    rw [hN_eq, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : i + 1 < N := by rw [Finset.mem_range] at hi; dsimp [N]; omega
      have hiN : i < N := by omega
      simp only [hiN, ↓reduceDIte]
      congr 1
      change -(J.mulVec (fun k ↦ laguerrePsiVolterra d k.val y) ⟨i, hiN⟩) =
        y * laguerrePsi d i y
      rw [laguerreTridiagInv_mulVec_apply]
      simp only [hi1, ↓reduceDIte]
      have hvr := laguerreRecCoeff_mul_laguerrePsiVolterra hd i hy
      by_cases hi0 : 0 < i
      · simp only [hi0, ↓reduceDIte]; linarith
      · have hiz : i = 0 := by omega
        subst hiz
        simp only [Nat.not_lt_zero, ↓reduceDIte]
        rw [laguerreRecCoeff_zero, zero_mul] at hvr
        linarith
    · have hlt : N - 1 < N := by dsimp [N]; omega
      simp only [hlt, ↓reduceDIte]
      have hnot : ¬ (N - 1 + 1 < N) := by omega
      have hpos : 0 < N - 1 := by dsimp [N]; omega
      change laguerrePsi d (N - 1) x *
          (-(J.mulVec (fun k ↦ laguerrePsiVolterra d k.val y) ⟨N - 1, hlt⟩)) = _
      rw [laguerreTridiagInv_mulVec_apply]
      simp only [hnot, hpos, ↓reduceDIte]
      have hsub : N - 1 - 1 = N - 2 := by dsimp [N]; omega
      rw [hsub]; ring
  have hdetQ : (1 - H_t).det = bbpFredDet (laguerreLOEQKernel d N) t := by
    rw [hHt_eq, ← fredholmDet_finiteRank_eq_det_one_sub hf_int]
    exact fredholmDet_congr_Ioi fun x _ y hy ↦ hQ_kernel x y (lt_trans ht hy)
  have hbtf (x : ℝ) :
      dotProduct b_t (fun k ↦ f k x) =
        laguerreLOEQKernel d N x t + laguerreLOECoeff d N * laguerrePsi d (N - 1) x := by
    have hsum : dotProduct b_t (fun k ↦ f k x) =
        ∑ i : Fin N, laguerrePsi d i.val x * (-(J.mulVec b_t i)) := by
      have hskew : ∀ i k : Fin N, J k i = -J i k := fun i k ↦ by
        have h := congrFun (congrFun (laguerreTridiagInv_transpose d N) i) k
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        exact h
      calc dotProduct b_t (fun k ↦ f k x)
          = ∑ k : Fin N, ∑ i : Fin N, b_t k * (J k i * laguerrePsi d i.val x) := by
            simp only [dotProduct, f, Matrix.mulVec, Finset.mul_sum]
        _ = ∑ i : Fin N, ∑ k : Fin N, b_t k * (J k i * laguerrePsi d i.val x) := Finset.sum_comm
        _ = ∑ i : Fin N, laguerrePsi d i.val x * (-(J.mulVec b_t i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hskew i k]; ring
    have hrange :
        ∑ i : Fin N, laguerrePsi d i.val x * (-(J.mulVec b_t i)) =
          ∑ i ∈ Finset.range N,
            if h : i < N then laguerrePsi d i x * (-(J.mulVec b_t ⟨i, h⟩)) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hsum, hrange, laguerreLOEQKernel_def]
    have hN_eq : Finset.range N = Finset.range ((N - 1) + 1) :=
      congrArg Finset.range (by dsimp [N]; omega)
    rw [hN_eq, Finset.sum_range_succ]
    have hfirst :
        ∑ i ∈ Finset.range (N - 1),
            (if h : i < N then laguerrePsi d i x * (-(J.mulVec b_t ⟨i, h⟩)) else 0) =
          ∑ j ∈ Finset.range (N - 1), laguerrePsi d j x * (t * laguerrePsi d j t) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : i + 1 < N := by rw [Finset.mem_range] at hi; dsimp [N]; omega
      have hiN : i < N := by omega
      simp only [hiN, ↓reduceDIte]
      congr 1
      change -(J.mulVec b_t ⟨i, hiN⟩) = t * laguerrePsi d i t
      rw [laguerreTridiagInv_mulVec_apply]
      simp only [hi1, ↓reduceDIte]
      have hftc := integral_Ioi_deriv_mul_laguerrePsi hd i ht.le
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht.ne'] at hftc
      have hi_1 := ((integrableOn_laguerrePsi_Ioi hd (i + 1)).mono_set
        (Set.Ioi_subset_Ioi ht.le)).const_mul (laguerreRecCoeff d (i + 1))
      have hi_2 := ((integrableOn_laguerrePsi_Ioi hd (i - 1)).mono_set
        (Set.Ioi_subset_Ioi ht.le)).const_mul (laguerreRecCoeff d i)
      rw [integral_const_mul, integral_sub hi_1 hi_2, integral_const_mul,
        integral_const_mul] at hftc
      by_cases hi0 : 0 < i
      · simp only [hi0, ↓reduceDIte]; dsimp only [b_t]; linarith
      · have hiz : i = 0 := by omega
        subst hiz
        simp only [Nat.not_lt_zero, ↓reduceDIte]
        rw [laguerreRecCoeff_zero, zero_mul] at hftc
        dsimp only [b_t]; linarith
    have hlast :
        (if h : N - 1 < N then laguerrePsi d (N - 1) x * (-(J.mulVec b_t ⟨N - 1, h⟩)) else 0) =
          (laguerreRecCoeff d (N - 1) / 2) * laguerrePsi d (N - 1) x *
              laguerrePsiVolterra d (N - 2) t +
            laguerreLOECoeff d N * laguerrePsi d (N - 1) x := by
      have hlt : N - 1 < N := by dsimp [N]; omega
      have hnot : ¬ (N - 1 + 1 < N) := by omega
      have hpos : 0 < N - 1 := by dsimp [N]; omega
      simp only [hlt, ↓reduceDIte]
      change laguerrePsi d (N - 1) x * (-(J.mulVec b_t ⟨N - 1, hlt⟩)) = _
      rw [laguerreTridiagInv_mulVec_apply]
      simp only [hnot, hpos, ↓reduceDIte]
      have hsub : N - 1 - 1 = N - 2 := by dsimp [N]; omega
      have hvol := laguerrePsiVolterra_eq_tail_sub_half_total hd (N - 2) ht.le
      rw [laguerreLOECoeff_def, hvol]
      dsimp only [b_t]
      rw [hsub]; ring
    rw [hfirst, hlast]; ring
  let fMod : Fin N → ℝ → ℝ := fun k x ↦
    f k x - (if k = lastIdx then laguerreLOECoeff d N * dotProduct b_t (fun r ↦ f r x) else 0)
  have hfMod_int (k j : Fin N) : IntegrableOn (fun x ↦ fMod k x * g j x) (Set.Ioi t) volume := by
    by_cases hk : k = lastIdx
    · have hexp : (fun x ↦ fMod k x * g j x) =
          fun x ↦ f k x * g j x -
            laguerreLOECoeff d N * ∑ r : Fin N, b_t r * (f r x * g j x) := by
        ext x
        simp only [fMod, hk, ↓reduceIte, dotProduct, sub_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hexp]
      exact (hf_int k j).sub
        ((integrable_finsetSum _ fun r _ ↦ (hf_int r j).const_mul _).const_mul _)
    · have hexp : (fun x ↦ fMod k x * g j x) = fun x ↦ f k x * g j x := by
        ext x; simp [fMod, hk]
      rw [hexp]; exact hf_int k j
  have hP_mat :
      1 - H_t + Matrix.vecMulVec (laguerreLOECoeff d N • eLast) (H_tᵀ.mulVec b_t) =
        1 - Matrix.of fun k j ↦ ∫ x in Set.Ioi t, fMod k x * g j x ∂volume := by
    ext k j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
    have hHt_kj : H_t k j = ∫ x in Set.Ioi t, f k x * g j x ∂volume := by
      rw [hHt_eq]; rfl
    have hHtb : H_tᵀ.mulVec b_t j =
        ∫ x in Set.Ioi t, dotProduct b_t (fun r ↦ f r x) * g j x ∂volume := by
      rw [Matrix.mulVec, dotProduct]
      have hsum : (fun x ↦ dotProduct b_t (fun r ↦ f r x) * g j x) =
          fun x ↦ ∑ r : Fin N, b_t r * (f r x * g j x) := by
        ext x; simp only [dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hsum, integral_finsetSum _ fun r _ ↦ (hf_int r j).const_mul _]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul, Matrix.transpose_apply, hHt_eq, Matrix.of_apply, mul_comm]
    by_cases hk : k = lastIdx
    · have hexp : (fun x ↦ fMod k x * g j x) =
          fun x ↦ f k x * g j x -
            laguerreLOECoeff d N * (dotProduct b_t (fun r ↦ f r x) * g j x) := by
        ext x; simp only [fMod, hk, ↓reduceIte]; ring
      have hint_sub : IntegrableOn (fun x ↦ dotProduct b_t (fun r ↦ f r x) * g j x)
          (Set.Ioi t) volume := by
        have hsum : (fun x ↦ dotProduct b_t (fun r ↦ f r x) * g j x) =
            fun x ↦ ∑ r : Fin N, b_t r * (f r x * g j x) := by
          ext x; simp only [dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hsum]
        exact integrable_finsetSum _ fun r _ ↦ (hf_int r j).const_mul _
      rw [hexp, integral_sub (hf_int k j) (hint_sub.const_mul _), integral_const_mul,
        ← hHt_kj, ← hHtb]
      simp only [eLast, hk, Pi.single_eq_same, mul_one]; ring
    · have hexp : (fun x ↦ fMod k x * g j x) = fun x ↦ f k x * g j x := by
        ext x; simp [fMod, hk]
      rw [hexp, ← hHt_kj]
      simp [eLast, hk]
  have hdetP :
      (1 - H_t + Matrix.vecMulVec (laguerreLOECoeff d N • eLast) (H_tᵀ.mulVec b_t)).det =
        bbpFredDet (laguerreLOEPKernel d N t) t := by
    rw [hP_mat, ← fredholmDet_finiteRank_eq_det_one_sub hfMod_int]
    refine fredholmDet_congr_Ioi fun x _ y hy ↦ ?_
    have hsplit :
        ∑ k : Fin N, fMod k x * g k y =
          (∑ k : Fin N, f k x * g k y) -
            laguerreLOECoeff d N * dotProduct b_t (fun r ↦ f r x) * g lastIdx y := by
      have hterm (k : Fin N) : fMod k x * g k y =
          f k x * g k y -
            (if k = lastIdx then laguerreLOECoeff d N * dotProduct b_t (fun r ↦ f r x) * g k y
              else 0) := by
        dsimp only [fMod]; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_ite_eq']
      simp
    rw [hsplit, hQ_kernel x y (lt_trans ht hy), hbtf x, laguerreLOEPKernel_def]
  rw [hdetQ, hdetP]

/-- Exact real Wishart (`β = 1`) largest-eigenvalue squared CDF in terms of the two explicit
scalar Laguerre LOE Fredholm determinants for all even `N = 2 * (m + 1)`, `1 ≤ d`, and `0 < t`. -/
theorem stdRealMatrixMeasure_eigenvalues₀_max_le_sq_eq_fredholmDet (m : ℕ) {d : ℕ} (hd : 1 ≤ d)
    {t : ℝ} (ht : 0 < t) :
    let N := 2 * (m + 1)
    ((stdRealMatrixMeasure N (d + N)).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; positivity⟩ ≤ t}) ^ 2 =
      (laguerreLOECoeff d N * ∫ u in Set.Ioi t, laguerrePsi d (N - 1) u ∂volume) *
          bbpFredDet (laguerreLOEQKernel d N) t +
        bbpFredDet (laguerreLOEPKernel d N t) t := by
  intro N
  have h1 := stdRealMatrixMeasure_eigenvalues₀_max_le (2 * m + 1) d t
  have hN : 2 * m + 1 + 1 = N := by dsimp [N]; omega
  have h2 :
      (stdRealMatrixMeasure N (d + N)).real
          {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
            ⟨0, by rw [Fintype.card_fin]; positivity⟩ ≤ t} =
        (∫ x in Set.univ.pi (fun _ : Fin N ↦ Set.Ioo 0 t), laguerreLOEWeight d x ∂volume) /
          (∫ x in posOrthant N, laguerreLOEWeight d x ∂volume) := by
    convert h1 using 2
  rw [h2]
  exact laguerreLOE_ratio_sq_eq_fredholmDet m hd ht

end ProbabilityTheory
