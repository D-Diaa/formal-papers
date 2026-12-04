module

public import PaperLib.Analysis.Sobolev.Anisotropic.LerayLionsBounded

import PaperLib.Analysis.NonlinearPotentialPDE.DirichletAlgebra
import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
import PaperLib.Analysis.NonlinearPotentialPDE.SobolevSubsequence
import PaperLib.MeasureTheory.Function.VitaliConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Existence of Weak Solutions for Anisotropic Leray–Lions Problems with Natural Growth

This module establishes existence of bounded weak solutions `u ∈ W1p0Aniso Omega p ∩ L^∞(Omega)`
to coercive anisotropic Leray–Lions Dirichlet problems
`-∑_j D_j (A_j(x, u) |D_j u|^{p_j - 2} D_j u) + B(x, u, Du) = f` on bounded open sets
`Omega ⊆ EuclideanSpace ℝ (Fin N)` (`2 ≤ N`, `1 < p j`) when `A_j` are locally bounded
Carathéodory coercive coefficients, `B` has natural `|ξ_j|^{p_j}` gradient growth
(`|B(x, s, ξ)| ≤ M_R (1 + ∑_j |ξ_j|^{p_j})` for `|s| ≤ R`) and satisfies `B(x, s, ξ) s ≥ 0`,
and `f ∈ L^∞(Omega)`.

The proof combines:
1. Uniform Stampacchia $L^\infty$ bounds (`exists_uniform_bound_of_isAnisoLerayLionsWeakSol`)
   for truncated bounded problems `(A_0, B_k, f)` via `exists_anisoLerayLionsWeakSol_bounded`.
2. Weak compactness in `W1p0Aniso Omega p` and strong convergence in `L^1(Omega)` with a.e.
   convergence along a subsequence `w_m`.
3. Boccardo–Murat exponential test-function coercivity (`psiBM`, `psiCut`) yielding convergence
   of the monotonicity pairings `∫ (pFlux (p j) (D_j w_m) - pFlux (p j) (D_j u)) * (D_j w_m -
   D_j u) → 0`.
4. Superquadratic (`2 ≤ p j`) and subquadratic (`1 < p j < 2`) Tartar–Lindqvist inequalities
   yielding strong `L^{p_j}(Omega)` convergence `D_j w_m → D_j u`, followed by dominated
   convergence with truncated `B_k` remainder control to pass to the limit.

A corollary establishes nonnegativity (`0 ≤ u` a.e.) for essentially bounded weak solutions with
locally bounded coercive `A` and nonnegative forcing `f ≥ 0` a.e.

## Main declarations

* `AnisotropicSobolev.exists_anisoLerayLionsWeakSol_naturalGrowth`: existence of a bounded weak
  solution `u ∈ W1p0Aniso Omega p ∩ L^∞(Omega)` under natural gradient growth on `B` and local
  boundedness on `A`.
* `AnisotropicSobolev.IsAnisoLerayLionsWeakSol.ae_nonneg_of_locallyBounded`: nonnegativity
  principle for essentially bounded weak solutions with locally bounded coercive coefficients.

## References

* L. Boccardo and F. Murat, *Almost everywhere convergence of the gradients of solutions to
  elliptic and parabolic equations*, Nonlinear Anal. **19** (1992), 581–597.
* L. Boccardo, F. Murat, and J.-P. Puel, *Résultats d'existence pour certains problèmes
  elliptiques quasilinéaires*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (4) **11** (1984), 213–235.
* A. Di Castro, *Existence and regularity results for anisotropic elliptic problems*, Adv.
  Nonlinear Stud. **9** (2009), 367–393.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace AnisotropicSobolev

open TauCeti

local instance instFactOneLeOfRealLLE {N : ℕ} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (j : Fin N) : Fact (1 ≤ ENNReal.ofReal (p j)) :=
  aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)

/-! ### Private scalar flux, Boccardo–Murat cutoffs, and algebraic helpers -/

section ScalarAux

private def pFlux (q ξ : ℝ) : ℝ := |ξ| ^ (q - 2) * ξ

private lemma pFlux_eq_pLaplaceVec (q ξ : ℝ) : pFlux q ξ = PDE.pLaplaceVec q ξ := by
  rw [pFlux, PDE.pLaplaceVec_def, Real.norm_eq_abs, smul_eq_mul]

private lemma continuous_pFlux {q : ℝ} (hq : 1 < q) : Continuous (pFlux q) := by
  simpa only [funext (pFlux_eq_pLaplaceVec q)] using PDE.continuous_pLaplaceVec (E := ℝ) hq

private lemma abs_pFlux {q : ℝ} (hq : 1 < q) (ξ : ℝ) : |pFlux q ξ| = |ξ| ^ (q - 1) := by
  simpa only [pFlux_eq_pLaplaceVec, Real.norm_eq_abs] using PDE.norm_pLaplaceVec hq ξ

private lemma pFlux_mul_self {q : ℝ} (hq : 1 < q) (ξ : ℝ) : pFlux q ξ * ξ = |ξ| ^ q := by
  simpa only [pFlux_eq_pLaplaceVec, RCLike.inner_apply, conj_trivial, mul_comm, Real.norm_eq_abs]
    using PDE.inner_pLaplaceVec_self hq ξ

private lemma pFlux_sub_pFlux_mul_sub_nonneg {q : ℝ} (hq : 1 < q) (ξ η : ℝ) :
    0 ≤ (pFlux q ξ - pFlux q η) * (ξ - η) := by
  simpa only [pFlux_eq_pLaplaceVec, RCLike.inner_apply, conj_trivial, mul_comm] using
    PDE.inner_pLaplaceVec_sub_nonneg hq ξ η

private lemma pFlux_mul_self_eq_decomp (q ξ η : ℝ) :
    pFlux q ξ * ξ =
      (pFlux q ξ - pFlux q η) * (ξ - η) + pFlux q ξ * η + pFlux q η * (ξ - η) := by ring

private def psiBM (lam s : ℝ) : ℝ := s * Real.exp (lam * s ^ 2)

private def psiBM' (lam s : ℝ) : ℝ := (1 + 2 * lam * s ^ 2) * Real.exp (lam * s ^ 2)

private lemma psiBM_zero (lam : ℝ) : psiBM lam 0 = 0 := by simp [psiBM]

private lemma continuous_psiBM (lam : ℝ) : Continuous (psiBM lam) :=
  continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))

private lemma continuous_psiBM' (lam : ℝ) : Continuous (psiBM' lam) :=
  (continuous_const.add (continuous_const.mul (continuous_pow 2))).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))

private lemma psiBM'_pos {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ) : 0 < psiBM' lam s :=
  mul_pos (by nlinarith [sq_nonneg s]) (Real.exp_pos _)

private lemma abs_psiBM_mono {lam : ℝ} (hlam : 0 ≤ lam) {s t : ℝ} (hst : |s| ≤ |t|) :
    |psiBM lam s| ≤ |psiBM lam t| := by
  rw [psiBM, psiBM, _root_.abs_mul, _root_.abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul hst (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by nlinarith [abs_nonneg s, sq_abs s, sq_abs t]) hlam)) (Real.exp_nonneg _) (abs_nonneg t)

private lemma psiBM'_mono_abs {lam : ℝ} (hlam : 0 ≤ lam) {s t : ℝ} (hst : |s| ≤ |t|) :
    psiBM' lam s ≤ psiBM' lam t := by
  unfold psiBM'
  have hsq : s ^ 2 ≤ t ^ 2 := by nlinarith [abs_nonneg s, sq_abs s, sq_abs t]
  exact mul_le_mul (by nlinarith) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hlam))
    (Real.exp_nonneg _) (by nlinarith [sq_nonneg t])

private lemma hasDerivAt_psiBM (lam s : ℝ) : HasDerivAt (psiBM lam) (psiBM' lam s) s := by
  have h2 : HasDerivAt (fun t : ℝ ↦ lam * t ^ 2) (lam * (2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_mul lam
  convert (hasDerivAt_id s).mul h2.exp using 1
  · rfl
  · dsimp only [psiBM', id]; ring

private lemma psiBM_coercive {c₀ : ℝ} (s : ℝ) :
    (1 / 2 : ℝ) ≤ psiBM' (c₀ ^ 2 + 1) s - c₀ * |psiBM (c₀ ^ 2 + 1) s| := by
  set lam := c₀ ^ 2 + 1
  have hexp : 1 ≤ Real.exp (lam * s ^ 2) :=
    Real.one_le_exp (mul_nonneg (by positivity) (sq_nonneg s))
  have hpoly : (1 / 2 : ℝ) ≤ 1 + 2 * lam * s ^ 2 - c₀ * |s| := by
    dsimp only [lam]; rw [← sq_abs s]; nlinarith [sq_nonneg (c₀ * |s| - 1 / 2), sq_nonneg |s|]
  rw [psiBM', psiBM, _root_.abs_mul, abs_of_pos (Real.exp_pos _),
    show (1 + 2 * lam * s ^ 2) * Real.exp (lam * s ^ 2) - c₀ * (|s| * Real.exp (lam * s ^ 2)) =
      (1 + 2 * lam * s ^ 2 - c₀ * |s|) * Real.exp (lam * s ^ 2) by ring]
  nlinarith

private def psiCut (lam R t : ℝ) : ℝ :=
  if t < -R then psiBM lam (-R) + psiBM' lam (-R) * (t + R)
  else if R < t then psiBM lam R + psiBM' lam R * (t - R)
  else psiBM lam t

private lemma psiCut_zero {lam R : ℝ} (hR : 0 ≤ R) : psiCut lam R 0 = 0 := by
  unfold psiCut; split_ifs <;> first | linarith | exact psiBM_zero lam

private lemma psiCut_eq_of_abs_le {lam R t : ℝ} (ht : |t| ≤ R) :
    psiCut lam R t = psiBM lam t := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht; unfold psiCut; split_ifs <;> linarith

private lemma hasDerivAt_psiCut {lam R : ℝ} (hR : 0 ≤ R) (t₀ : ℝ) :
    HasDerivAt (psiCut lam R) (psiBM' lam (anisoTruncFun R t₀)) t₀ := by
  have hlin_l : ∀ x : ℝ, HasDerivAt (fun t ↦ psiBM lam (-R) + psiBM' lam (-R) * (t + R))
      (psiBM' lam (-R)) x := fun x ↦ by
    simpa using (((hasDerivAt_id x).add_const R).const_mul (psiBM' lam (-R))).const_add
      (psiBM lam (-R))
  have hlin_r : ∀ x : ℝ, HasDerivAt (fun t ↦ psiBM lam R + psiBM' lam R * (t - R))
      (psiBM' lam R) x := fun x ↦ by
    simpa using (((hasDerivAt_id x).sub_const R).const_mul (psiBM' lam R)).const_add
      (psiBM lam R)
  have hcut_l : ∀ t ≤ -R, psiCut lam R t = psiBM lam (-R) + psiBM' lam (-R) * (t + R) := by
    intro t ht; unfold psiCut; split_ifs with h1 h2
    · rfl
    · linarith
    · have : t = -R := le_antisymm ht (not_lt.mp h1); subst this; ring
  have hcut_r : ∀ t, R ≤ t → psiCut lam R t = psiBM lam R + psiBM' lam R * (t - R) := by
    intro t ht; unfold psiCut; split_ifs with h1 h2
    · linarith
    · rfl
    · have : t = R := le_antisymm (not_lt.mp h2) ht; subst this; ring
  by_cases hlt : t₀ < -R
  · rw [anisoTruncFun_def, max_eq_right hlt.le, min_eq_left (by linarith)]
    exact (hlin_l t₀).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun _ h ↦ hcut_l _ h.le)
  · by_cases hgt : R < t₀
    · rw [anisoTruncFun_def, max_eq_left (by linarith), min_eq_right hgt.le]
      exact (hlin_r t₀).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hgt) fun _ h ↦ hcut_r _ h.le)
    · have hm : -R ≤ t₀ ∧ t₀ ≤ R := ⟨not_lt.mp hlt, not_lt.mp hgt⟩
      rw [anisoTruncFun_eq_self_of_abs_le (abs_le.mpr hm)]
      by_cases hR0 : R = 0
      · subst hR0; have ht0 : t₀ = 0 := by linarith
        subst ht0; rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
        simp only [neg_zero, add_zero, sub_zero] at hlin_l hcut_l hlin_r hcut_r
        exact ((hlin_l 0).hasDerivWithinAt.congr (s := Set.Iic 0) hcut_l (hcut_l 0 le_rfl)).union
          ((hlin_r 0).hasDerivWithinAt.congr (s := Set.Ici 0) hcut_r (hcut_r 0 le_rfl))
      · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
        rcases eq_or_lt_of_le hm.1 with rfl | hgtL
        · rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := -R)]
          refine ((hlin_l (-R)).hasDerivWithinAt.congr hcut_l (hcut_l (-R) le_rfl)).union
            ((hasDerivAt_psiBM lam (-R)).hasDerivWithinAt.congr_of_eventuallyEq ?_
              (psiCut_eq_of_abs_le (by simp [abs_of_nonneg hR])))
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : -R < R)),
            self_mem_nhdsWithin] with t htR htL
          exact psiCut_eq_of_abs_le (abs_le.mpr ⟨htL, htR.le⟩)
        · rcases eq_or_lt_of_le hm.2 with htR | hltR
          · rw [htR, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := R)]
            refine ((hasDerivAt_psiBM lam R).hasDerivWithinAt.congr_of_eventuallyEq ?_
              (psiCut_eq_of_abs_le (by simp [abs_of_nonneg hR]))).union
              ((hlin_r R).hasDerivWithinAt.congr hcut_r (hcut_r R le_rfl))
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : -R < R)),
              self_mem_nhdsWithin] with t htL htR'
            exact psiCut_eq_of_abs_le (abs_le.mpr ⟨htL.le, htR'⟩)
          · exact (hasDerivAt_psiBM lam t₀).congr_of_eventuallyEq
              (Eventually.mono (Ioo_mem_nhds hgtL hltR) fun _ h ↦
                psiCut_eq_of_abs_le (abs_le.mpr ⟨h.1.le, h.2.le⟩))

private lemma deriv_psiCut {lam R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    deriv (psiCut lam R) t = psiBM' lam (anisoTruncFun R t) := (hasDerivAt_psiCut hR t).deriv

private lemma contDiff_psiCut {lam R : ℝ} (hR : 0 ≤ R) : ContDiff ℝ 1 (psiCut lam R) :=
  contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_psiCut hR t).differentiableAt, by
    rw [show deriv (psiCut lam R) =
      fun t ↦ psiBM' lam (anisoTruncFun R t) from funext (deriv_psiCut hR)]
    exact (continuous_psiBM' lam).comp (continuous_anisoTruncFun R)⟩

private lemma nnnorm_deriv_psiCut_le {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 0 ≤ R) (t : ℝ) :
    ‖deriv (psiCut lam R) t‖₊ ≤ (psiBM' lam R).toNNReal := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, deriv_psiCut hR,
    abs_of_pos (psiBM'_pos hlam _), Real.coe_toNNReal _ (psiBM'_pos hlam R).le]
  exact psiBM'_mono_abs hlam (by simpa only [abs_of_nonneg hR] using abs_anisoTruncFun_le hR t)

private lemma abs_psiBM_truncFun_le {lam R t : ℝ} (hlam : 0 ≤ lam) (hR : 0 ≤ R) :
    |psiBM lam (anisoTruncFun R t)| ≤ psiBM lam R := by
  refine (abs_psiBM_mono hlam ((abs_anisoTruncFun_le hR t).trans (le_abs_self R))).trans_eq ?_
  dsimp only [psiBM]; rw [_root_.abs_mul, abs_of_nonneg hR, abs_of_pos (Real.exp_pos _)]

private lemma truncFun_mul_nonneg_of_mul_nonneg {r z s : ℝ} (hr : 0 ≤ r) (hzs : 0 ≤ z * s) :
    0 ≤ anisoTruncFun r z * s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · exact mul_nonneg_of_nonpos_of_nonpos ((anisoTruncFun_def r z ▸ min_le_left _ _).trans
      (max_le (nonpos_of_mul_nonneg_left hzs hs) (neg_nonpos.mpr hr))) hs.le
  · simp
  · exact mul_nonneg (anisoTruncFun_def r z ▸ le_min (le_max_of_le_left
      (nonneg_of_mul_nonneg_left hzs hs)) hr) hs.le

private lemma rpow_add_le_two_rpow {q a b : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  have hpow := (Real.rpow_le_rpow (add_nonneg ha hb)
    (by linarith [le_max_left a b, le_max_right a b] : a + b ≤ 2 * max a b) hq.le).trans_eq
    (Real.mul_rpow zero_le_two (le_trans ha (le_max_left _ _)))
  have hmax : (max a b) ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
  exact hpow.trans (mul_le_mul_of_nonneg_left hmax (by positivity))

private lemma abs_rpow_le_two_rpow_mul_add {q : ℝ} (hq : 0 < q) (a b : ℝ) :
    |a| ^ q ≤ (2 : ℝ) ^ q * |a - b| ^ q + (2 : ℝ) ^ q * |b| ^ q :=
  ((Real.rpow_le_rpow (abs_nonneg _) (by simpa [sub_add_cancel] using abs_add_le (a - b) b)
    hq.le).trans (rpow_add_le_two_rpow hq (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)

private lemma le_min_add_of_le_add {a G R : ℝ} (hR : 0 ≤ R) (hle : a ≤ G + R) :
    a ≤ min a G + R := by
  rcases le_total a G with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> linarith

end ScalarAux

/-! ### Private measure, Carathéodory, and $L^p$ helpers -/

section MeasureAndLpAux

private lemma isFiniteMeasure_restrict_of_isBounded {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hOmega.measure_lt_top⟩

private lemma aestronglyMeasurable_caratheodory_val_grad {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    (hB_meas : ∀ s ξ, Measurable (fun x ↦ B x s ξ))
    (hB_cont : ∀ x, Continuous (fun q : ℝ × (Fin N → ℝ) ↦ B x q.1 q.2))
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : AEStronglyMeasurable v (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    {ξ : EuclideanSpace ℝ (Fin N) → Fin N → ℝ}
    (hξ : ∀ j, AEStronglyMeasurable (fun x ↦ ξ x j)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
    AEStronglyMeasurable (fun x ↦ B x (v x) (ξ x))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨w, hw, hvw⟩ := hv.prodMk (aestronglyMeasurable_iff_aemeasurable.mpr
    (aemeasurable_pi_iff.mpr fun j ↦ (hξ j).aemeasurable))
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n x ↦ B x (hw.approx n x).1 (hw.approx n x).2) (fun n ↦ ?_) ?_
  · have hcov : (⋃ q : (hw.approx n).range,
        hw.approx n ⁻¹' {(q : ℝ × (Fin N → ℝ))}) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨⟨_, (hw.approx n).mem_range_self x⟩, rfl⟩
    have : Countable (hw.approx n).range := Finset.countable_toSet _
    change AEStronglyMeasurable (fun x ↦ B x ((hw.approx n) x).1 ((hw.approx n) x).2) μ
    rw [← Measure.restrict_univ (μ := μ), ← hcov, aestronglyMeasurable_iUnion_iff]
    intro q; refine (hB_meas q.1.1 q.1.2).aestronglyMeasurable.restrict.congr ?_
    filter_upwards [ae_restrict_mem ((hw.approx n).measurableSet_fiber q)] with x (hx : _ = _)
    rw [hx]
  · filter_upwards [hvw] with x hx
    change Tendsto (fun n ↦ B x (hw.approx n x).1 (hw.approx n x).2) atTop
      (𝓝 (B x (v x, ξ x).1 (v x, ξ x).2))
    rw [show (v x, ξ x) = w x from hx]; exact ((hB_cont x).tendsto (w x)).comp (hw.tendsto_approx x)

private lemma aestronglyMeasurable_caratheodory_val {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hg_meas : ∀ s, Measurable (fun x ↦ g x s)) (hg_cont : ∀ x, Continuous (g x))
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : AEStronglyMeasurable v (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))) :
    AEStronglyMeasurable (fun x ↦ g x (v x))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  aestronglyMeasurable_caratheodory_val_grad (B := fun x s _ ↦ g x s) (ξ := fun _ _ ↦ (0 : ℝ))
    (fun s _ ↦ hg_meas s) (fun x ↦ (hg_cont x).comp continuous_fst) hv
    (fun _ ↦ aestronglyMeasurable_const (b := (0 : ℝ)))

private lemma integrable_abs_rpow_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq : 0 < q) (g : Lp ℝ (ENNReal.ofReal q) μ) : Integrable (fun x ↦ |g x| ^ q) μ := by
  simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using
    (Lp.memLp g).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top

private lemma integral_abs_rpow_lp_eq_norm_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq : 0 < q) (g : Lp ℝ (ENNReal.ofReal q) μ) : ‖g‖ ^ q = ∫ x, |g x| ^ q ∂μ := by
  rw [Lp.norm_def]
  simpa only [Real.norm_eq_abs] using
    PaperLib.MeasureTheory.eLpNorm_toReal_rpow_eq_integral hq (Lp.memLp g)

private lemma norm_partialDerivLp_le_norm {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) (j : Fin N) :
    ‖W1p0Aniso.partialDerivLp u j‖ ≤ ‖u‖ := by
  rw [W1p0Aniso.norm_eq]
  linarith [norm_nonneg u.toW1pAniso.toW1p1, Finset.single_le_sum
    (f := fun i : Fin N ↦ ‖W1p0Aniso.partialDerivLp u i‖)
    (fun i _ ↦ norm_nonneg _) (Finset.mem_univ j)]

private lemma abs_le_essSup_toReal_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f ∞ μ) : ∀ᵐ x ∂μ, |f x| ≤ (eLpNormEssSup f μ).toReal := by
  have hlt : eLpNormEssSup f μ ≠ ∞ := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]; exact hf.eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
    ENNReal.toReal_mono hlt hx

private lemma tendsto_finset_sum' {ι κ : Type*} (s : Finset ι) {f : ι → κ → ℝ} {a : ι → ℝ}
    {l : Filter κ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum' s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma exists_common_subseq_tendsto_ae {N : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : Fin N → ℕ → α → ℝ} {g₀ : Fin N → α → ℝ}
    (hg : ∀ j : Fin N, TendstoInMeasure μ (g j) atTop (g₀ j)) :
    ∃ η : ℕ → ℕ, StrictMono η ∧
      ∀ j : Fin N, ∀ᵐ x ∂μ, Tendsto (fun k ↦ g j (η k) x) atTop (𝓝 (g₀ j x)) := by
  induction N with
  | zero => exact ⟨id, strictMono_id, fun j ↦ Fin.elim0 j⟩
  | succ m ih =>
    obtain ⟨ns₁, hns₁, hae₁⟩ := ih (fun i ↦ hg i.castSucc)
    have htim : TendstoInMeasure μ (fun k ↦ g (Fin.last m) (ns₁ k)) atTop (g₀ (Fin.last m)) :=
      fun ε hε ↦ (hg (Fin.last m) ε hε).comp hns₁.tendsto_atTop
    obtain ⟨ns₂, hns₂, hae₂⟩ := TendstoInMeasure.exists_seq_tendsto_ae htim
    refine ⟨ns₁ ∘ ns₂, hns₁.comp hns₂, Fin.lastCases hae₂ fun i ↦ ?_⟩
    filter_upwards [hae₁ i] with x hx; exact hx.comp hns₂.tendsto_atTop

private lemma holderConjugate_ofReal_div {q : ℝ} (hq : 1 < q) :
    (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal (q / (q - 1))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq; have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  refine ENNReal.holderConjugate_iff.mpr ?_
  rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos (div_pos hq0 hqm1),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show q⁻¹ + (q / (q - 1))⁻¹ = 1 by field_simp [hq0.ne', hqm1.ne']; ring, ENNReal.ofReal_one]

private lemma memLp_of_integrable_norm_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq : 0 < q) {F : α → ℝ} (hF : AEStronglyMeasurable F μ)
    (hInt : Integrable (fun x ↦ ‖F x‖ ^ q) μ) : MemLp F (ENNReal.ofReal q) μ := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hF, ENNReal.toReal_ofReal hq.le,
    lintegral_congr fun _ ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le],
    ← ofReal_integral_eq_lintegral_ofReal hInt
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

private lemma eLpNorm_toReal_eq_integral_rpow_inv {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q : ℝ} (hq : 0 < q) {F : α → ℝ} (hMem : MemLp F (ENNReal.ofReal q) μ) :
    (eLpNorm F (ENNReal.ofReal q) μ).toReal = (∫ x, |F x| ^ q ∂μ) ^ (1 / q) := by
  have heq := PaperLib.MeasureTheory.eLpNorm_toReal_rpow_eq_integral hq hMem
  simp_rw [Real.norm_eq_abs] at heq
  rw [← heq, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hq.ne', Real.rpow_one]

private lemma tendsto_eLpNorm_toReal_zero_of_integral_abs_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q : ℝ} (hq : 0 < q) {F : ℕ → α → ℝ}
    (hMem : ∀ m, MemLp (F m) (ENNReal.ofReal q) μ)
    (hLim : Tendsto (fun m ↦ ∫ x, |F m x| ^ q ∂μ) atTop (𝓝 0)) :
    Tendsto (fun m ↦ (eLpNorm (F m) (ENNReal.ofReal q) μ).toReal) atTop (𝓝 0) := by
  have hpow := ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / q)).tendsto 0).comp hLim
  rw [Real.zero_rpow (one_div_ne_zero hq.ne')] at hpow
  exact hpow.congr fun m ↦ (eLpNorm_toReal_eq_integral_rpow_inv hq (hMem m)).symm

private lemma tendsto_integral_zero_of_dom {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} {bound : α → ℝ} (hFm : ∀ m, AEStronglyMeasurable (F m) μ)
    (hb : Integrable bound μ) (hdom : ∀ m, ∀ᵐ x ∂μ, ‖F m x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun m ↦ F m x) atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ x, F m x ∂μ) atTop (𝓝 0) := by
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (F := F) (f := fun _ ↦ (0 : ℝ)) bound hFm hb hdom hlim

private lemma memLp_partialDeriv_sub {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (w u : W1p0Aniso Omega p) (j : Fin N) :
    MemLp (fun x ↦ W1p0Aniso.partialDerivLp w j x - W1p0Aniso.partialDerivLp u j x)
      (ENNReal.ofReal (p j)) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  (Lp.memLp (W1p0Aniso.partialDerivLp w j)).sub (Lp.memLp (W1p0Aniso.partialDerivLp u j))

private lemma eLpNorm_partialDeriv_sub_le {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (w u : W1p0Aniso Omega p) (j : Fin N) :
    (eLpNorm (fun x ↦ W1p0Aniso.partialDerivLp w j x - W1p0Aniso.partialDerivLp u j x)
      (ENNReal.ofReal (p j))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal ≤ ‖w‖ + ‖u‖ := by
  have hsub : (fun x ↦ W1p0Aniso.partialDerivLp w j x - W1p0Aniso.partialDerivLp u j x)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
      (W1p0Aniso.partialDerivLp w j - W1p0Aniso.partialDerivLp u j : _ → ℝ) :=
    (Lp.coeFn_sub _ _).symm
  rw [eLpNorm_congr_ae hsub, ← Lp.norm_def]
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_partialDerivLp_le_norm w j) (norm_partialDerivLp_le_norm u j))

private lemma integrable_abs_partialDeriv_sub_rpow {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {j : Fin N} (hpj : 0 < p j) (w u : W1p0Aniso Omega p) :
    Integrable (fun x ↦ |W1p0Aniso.partialDerivLp w j x - W1p0Aniso.partialDerivLp u j x| ^ (p j))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  (integrable_abs_rpow_lp hpj
    (W1p0Aniso.partialDerivLp w j - W1p0Aniso.partialDerivLp u j)).congr
    ((Lp.coeFn_sub (W1p0Aniso.partialDerivLp w j) (W1p0Aniso.partialDerivLp u j)).mono
      fun _ h ↦ by dsimp only; rw [h, Pi.sub_apply])

private lemma memLp_weight_A_pFlux {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] {Aj : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hA_meas : ∀ s, Measurable (fun x ↦ Aj x s)) (hA_cont : ∀ x, Continuous (Aj x))
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hA_bdd : ∀ x s, |Aj x s| ≤ Λ) {P : EuclideanSpace ℝ (Fin N) → ℝ}
    (hP_aesm : AEStronglyMeasurable P (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    {K_P : ℝ} (hKP : 0 ≤ K_P)
    (hP_bdd : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))), |P x| ≤ K_P)
    {j : Fin N} (hpj : 1 < p j) (u w : W1p0Aniso Omega p) :
    MemLp (fun x ↦
        Aj x (W1p0Aniso.value u x) * P x * pFlux (p j) (W1p0Aniso.partialDerivLp w j x))
      (ENNReal.ofReal (p j / (p j - 1)))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ∧
    (eLpNorm (fun x ↦
        Aj x (W1p0Aniso.value u x) * P x * pFlux (p j) (W1p0Aniso.partialDerivLp w j x))
      (ENNReal.ofReal (p j / (p j - 1)))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal ≤
      (Λ * K_P) * ‖W1p0Aniso.partialDerivLp w j‖ ^ (p j - 1) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  set q := p j; set q' := q / (q - 1)
  have hq0 : 0 < q := zero_lt_one.trans hpj; have hqm1 : 0 < q - 1 := sub_pos.mpr hpj
  have hq'0 : 0 < q' := div_pos hq0 hqm1
  let dw := W1p0Aniso.partialDerivLp w j
  let F : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Aj x (W1p0Aniso.value u x) * P x * pFlux q (dw x)
  have haesm : AEStronglyMeasurable F μ := ((aestronglyMeasurable_caratheodory_val hA_meas hA_cont
    (Lp.aestronglyMeasurable _)).mul hP_aesm).mul
    ((continuous_pFlux hpj).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
  have hdom_int : Integrable (fun x ↦ (Λ * K_P) ^ q' * |dw x| ^ q) μ :=
    (integrable_abs_rpow_lp hq0 dw).const_mul ((Λ * K_P) ^ q')
  have hpt : ∀ᵐ x ∂μ, |F x| ^ q' ≤ (Λ * K_P) ^ q' * |dw x| ^ q := hP_bdd.mono fun x hx ↦ by
    dsimp only [F]; rw [_root_.abs_mul, _root_.abs_mul, abs_pFlux hpj,
      Real.mul_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hqm1.ne']
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_le_mul (hA_bdd x _) hx (abs_nonneg _) hΛ) hq'0.le) (Real.rpow_nonneg (abs_nonneg _) _)
  have hint_norm : Integrable (fun x ↦ ‖F x‖ ^ q') μ :=
    hdom_int.mono' (haesm.norm.aemeasurable.pow_const q').aestronglyMeasurable (hpt.mono fun _ hx ↦
      by rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs])
  have hmem : MemLp F (ENNReal.ofReal q') μ := memLp_of_integrable_norm_rpow hq'0 haesm hint_norm
  refine ⟨hmem, ?_⟩; rw [eLpNorm_toReal_eq_integral_rpow_inv hq'0 hmem]
  have hint_le : ∫ x, |F x| ^ q' ∂μ ≤ ((Λ * K_P) * ‖dw‖ ^ (q - 1)) ^ q' :=
    (integral_mono_ae (by simpa only [Real.norm_eq_abs] using hint_norm) hdom_int hpt).trans_eq (by
      rw [integral_const_mul, ← integral_abs_rpow_lp_eq_norm_rpow hq0,
        Real.mul_rpow (mul_nonneg hΛ hKP) (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hqm1.ne'])
  exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint_le
    (by positivity)).trans_eq (by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq'0.ne', Real.rpow_one])

private lemma memLp_A_pFlux {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] {Aj : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hA_meas : ∀ s, Measurable (fun x ↦ Aj x s)) (hA_cont : ∀ x, Continuous (Aj x))
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hA_bdd : ∀ x s, |Aj x s| ≤ Λ) {j : Fin N} (hpj : 1 < p j)
    (u w : W1p0Aniso Omega p) :
    MemLp (fun x ↦ Aj x (W1p0Aniso.value u x) * pFlux (p j) (W1p0Aniso.partialDerivLp w j x))
      (ENNReal.ofReal (p j / (p j - 1)))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ∧
    (eLpNorm (fun x ↦ Aj x (W1p0Aniso.value u x) * pFlux (p j) (W1p0Aniso.partialDerivLp w j x))
      (ENNReal.ofReal (p j / (p j - 1)))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal ≤
      Λ * ‖W1p0Aniso.partialDerivLp w j‖ ^ (p j - 1) := by
  simpa only [mul_one] using memLp_weight_A_pFlux hA_meas hA_cont hΛ hA_bdd
    (P := fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const zero_le_one
    (Eventually.of_forall fun _ ↦ by norm_num) hpj u w

private lemma integrable_A_pFlux_mul {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] {Aj : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hA_meas : ∀ s, Measurable (fun x ↦ Aj x s)) (hA_cont : ∀ x, Continuous (Aj x))
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hA_bdd : ∀ x s, |Aj x s| ≤ Λ) {j : Fin N} (hpj : 1 < p j)
    (u w φ : W1p0Aniso Omega p) :
    Integrable (fun x ↦ Aj x (W1p0Aniso.value u x) *
      pFlux (p j) (W1p0Aniso.partialDerivLp w j x) * W1p0Aniso.partialDerivLp φ j x)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  (PDE.integrable_inner_of_memLp hpj (Lp.memLp (W1p0Aniso.partialDerivLp φ j))
    (memLp_A_pFlux hA_meas hA_cont hΛ hA_bdd hpj u w).1).congr
    (Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial])

private lemma integrable_pFlux_sub_mul_sub {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {j : Fin N} (hpj : 1 < p j) (w u : W1p0Aniso Omega p) :
    Integrable (fun x ↦ (pFlux (p j) (W1p0Aniso.partialDerivLp w j x) -
      pFlux (p j) (W1p0Aniso.partialDerivLp u j x)) *
      (W1p0Aniso.partialDerivLp w j x - W1p0Aniso.partialDerivLp u j x))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hsub : ∀ z : W1p0Aniso Omega p, Integrable (fun x ↦
      pFlux (p j) (W1p0Aniso.partialDerivLp z j x) *
        (W1p0Aniso.partialDerivLp w j x - W1p0Aniso.partialDerivLp u j x))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := fun z ↦
    (integrable_A_pFlux_mul (Aj := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ measurable_const)
      (fun _ ↦ continuous_const) zero_le_one (fun _ _ ↦ by norm_num) hpj u z (w - u)).congr
      ((Lp.coeFn_sub (W1p0Aniso.partialDerivLp w j) (W1p0Aniso.partialDerivLp u j)).mono
        fun _ hx ↦ by simp only [one_mul, W1p0Aniso.partialDerivLp_sub, hx, Pi.sub_apply])
  exact ((hsub w).sub (hsub u)).congr
    (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)

private lemma integrable_bdd_mul_value {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_aesm : AEStronglyMeasurable g (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    {M : ℝ} (hg_bdd : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))), |g x| ≤ M)
    (φ : W1p0Aniso Omega p) :
    Integrable (fun x ↦ g x * W1p0Aniso.value φ x)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
  refine ((memLp_one_iff_integrable.mp (Lp.memLp (W1p0Aniso.value φ))).norm.const_mul M).mono'
    (hg_aesm.mul (Lp.aestronglyMeasurable _)) (hg_bdd.mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, _root_.abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

end MeasureAndLpAux

/-! ### Boccardo–Murat strong gradient convergence and $L^1$ lower-order limit -/

section BoccardoMuratSteps

private lemma approx_seq_uniform_bounds {N : ℕ} (hN : 2 ≤ N)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp : ∀ j, 1 < p j)
    {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {α M_f : ℝ} (hα : 0 < α) (hMf : 0 ≤ M_f)
    (hA_meas : ∀ j s, Measurable (fun x ↦ A j x s)) (hA_cont : ∀ j x, Continuous (A j x))
    (hA_bdd : ∀ R : ℝ, 0 ≤ R → ∃ Λ : ℝ, ∀ j x s, |s| ≤ R → α ≤ A j x s ∧ A j x s ≤ Λ)
    (hB_meas : ∀ s ξ, Measurable (fun x ↦ B x s ξ))
    (hB_cont : ∀ x, Continuous (fun q : ℝ × (Fin N → ℝ) ↦ B x q.1 q.2))
    (hB_sign : ∀ x s ξ, 0 ≤ B x s ξ * s) (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ M_f) :
    ∃ (C_inf Λ_0 C_0 : ℝ) (uSeq : ℕ → W1p0Aniso Omega p),
      0 ≤ C_inf ∧ α ≤ Λ_0 ∧ 0 ≤ C_0 ∧
      (∀ j s, Measurable (fun x ↦ A j x (anisoTruncFun C_inf s))) ∧
      (∀ j x, Continuous (fun s ↦ A j x (anisoTruncFun C_inf s))) ∧
      (∀ j x s, α ≤ A j x (anisoTruncFun C_inf s) ∧ A j x (anisoTruncFun C_inf s) ≤ Λ_0) ∧
      (∀ k : ℕ, IsAnisoLerayLionsWeakSol (fun j x s ↦ A j x (anisoTruncFun C_inf s))
        (fun x s ξ ↦ anisoTruncFun ((k : ℝ) + 1) (B x s ξ)) f (uSeq k)) ∧
      (∀ k : ℕ, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
        |W1p0Aniso.value (uSeq k) x| ≤ C_inf) ∧ (∀ k : ℕ, ‖uSeq k‖ ≤ C_0) := by
  have _ : NeZero N := ⟨by omega⟩
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hfin := isFiniteMeasure_restrict_of_isBounded hOmega
  let V := @W1p0Aniso.value N Omega p _; let D := @W1p0Aniso.partialDerivLp N Omega p _
  obtain ⟨C_inf, hCinf, hbound⟩ :=
    exists_uniform_bound_of_isAnisoLerayLionsWeakSol hN hOmega hp hα hMf
  obtain ⟨Λ_0, hΛ_0⟩ := hA_bdd C_inf hCinf
  let A_0 : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun j x s ↦ A j x (anisoTruncFun C_inf s)
  have hA0_meas : ∀ j s, Measurable (fun x ↦ A_0 j x s) :=
    fun j s ↦ hA_meas j (anisoTruncFun C_inf s)
  have hA0_cont : ∀ j x, Continuous (A_0 j x) :=
    fun j x ↦ (hA_cont j x).comp (continuous_anisoTruncFun C_inf)
  have hA0_bdd : ∀ j x s, α ≤ A_0 j x s ∧ A_0 j x s ≤ Λ_0 :=
    fun j x s ↦ hΛ_0 j x (anisoTruncFun C_inf s) (abs_anisoTruncFun_le hCinf s)
  have hΛ0_ge : α ≤ Λ_0 := (hA0_bdd ⟨0, by omega⟩ 0 0).1.trans (hA0_bdd ⟨0, by omega⟩ 0 0).2
  let B_k : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ :=
    fun k x s ξ ↦ anisoTruncFun ((k : ℝ) + 1) (B x s ξ)
  have hBk_meas : ∀ k s ξ, Measurable (fun x ↦ B_k k x s ξ) :=
    fun k s ξ ↦ (continuous_anisoTruncFun ((k : ℝ) + 1)).measurable.comp (hB_meas s ξ)
  have hBk_cont : ∀ k x, Continuous (fun q : ℝ × (Fin N → ℝ) ↦ B_k k x q.1 q.2) :=
    fun k x ↦ (continuous_anisoTruncFun ((k : ℝ) + 1)).comp (hB_cont x)
  have hBk_bdd : ∀ k x s ξ, |B_k k x s ξ| ≤ (k : ℝ) + 1 :=
    fun _ _ _ _ ↦ abs_anisoTruncFun_le (by positivity) _
  have hBk_sign : ∀ k x s ξ, 0 ≤ B_k k x s ξ * s :=
    fun _ x s ξ ↦ truncFun_mul_nonneg_of_mul_nonneg (by positivity) (hB_sign x s ξ)
  choose uSeq huSeq using fun k : ℕ ↦
    exists_anisoLerayLionsWeakSol_bounded hp hOmega hα hΛ0_ge hMf hA0_meas hA0_cont hA0_bdd
      (hBk_meas k) (hBk_cont k) (hBk_bdd k) (hBk_sign k) hf_meas hf_bdd
  have hu_inf : ∀ k : ℕ, ∀ᵐ x ∂μ, |V (uSeq k) x| ≤ C_inf :=
    fun k ↦ hbound (huSeq k) hA0_meas hA0_cont hA0_bdd (hBk_sign k) hf_meas hf_bdd
  set E_0 : ℝ := M_f * C_inf * (μ Set.univ).toReal / α
  have hu_en : ∀ k : ℕ, ∑ j : Fin N, ∫ x, |D (uSeq k) j x| ^ (p j) ∂μ ≤ E_0 := fun k ↦ by
    have htop : MemLp (V (uSeq k)) ∞ μ := memLp_top_of_bound (Lp.aestronglyMeasurable _) C_inf
      ((hu_inf k).mono fun _ hx ↦ by simpa [Real.norm_eq_abs])
    have heq := isAnisoLerayLionsWeakSol_iff.mp (huSeq k) (uSeq k) htop
    have hA0_abs : ∀ j x s, |A_0 j x s| ≤ Λ_0 :=
      fun j x s ↦ abs_le.mpr ⟨by linarith [(hA0_bdd j x s).1], (hA0_bdd j x s).2⟩
    have hA_ge : ∀ j : Fin N, α * ∫ x, |D (uSeq k) j x| ^ (p j) ∂μ ≤ ∫ x, A_0 j x (V (uSeq k) x) *
        |D (uSeq k) j x| ^ (p j - 2) * D (uSeq k) j x * D (uSeq k) j x ∂μ := fun j ↦ by
      rw [← integral_const_mul]
      refine integral_mono_ae ((integrable_abs_rpow_lp (zero_lt_one.trans (hp j)) _).const_mul α)
        ((integrable_A_pFlux_mul (hA0_meas j) (hA0_cont j) (hα.le.trans hΛ0_ge) (hA0_abs j)
          (hp j) (uSeq k) (uSeq k) (uSeq k)).congr (Eventually.of_forall fun _ ↦ by
            dsimp only [V, D, pFlux]; ring)) (Eventually.of_forall fun x ↦ ?_)
      have hself := pFlux_mul_self (hp j) (D (uSeq k) j x)
      refine (mul_le_mul_of_nonneg_right (hA0_bdd j x (V (uSeq k) x)).1
        (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq ?_
      simp only [pFlux] at hself; rw [← hself]; ring
    have hB_ge : 0 ≤ ∫ x, B_k k x (V (uSeq k) x) (fun j ↦ D (uSeq k) j x) * V (uSeq k) x ∂μ :=
      integral_nonneg fun x ↦ hBk_sign k x _ _
    have hf_le : ∫ x, f x * V (uSeq k) x ∂μ ≤ M_f * C_inf * (μ Set.univ).toReal :=
      (integral_mono_ae (integrable_bdd_mul_value (Omega := Omega) (p := p)
        hf_meas.aestronglyMeasurable (Eventually.of_forall hf_bdd) (uSeq k)) (integrable_const _)
        ((hu_inf k).mono fun x hx ↦ (le_abs_self _).trans (by
          rw [_root_.abs_mul]; exact mul_le_mul (hf_bdd x) hx (abs_nonneg _) hMf))).trans_eq
        (by rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm])
    change (∑ j, ∫ x, _ ∂μ) + ∫ x, _ ∂μ = ∫ x, _ ∂μ at heq
    exact (le_div_iff₀' hα).mpr
      (by rw [Finset.mul_sum]; linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hA_ge j])
  obtain ⟨C_n, hCn_pos, hCn⟩ := W1p0Aniso.exists_norm_le_mul_sum_norm_partialDerivLp
    (p := p) (by omega) hOmega
  set C_0 : ℝ := C_n * ∑ j : Fin N, (E_0 + 1) ^ (1 / p j)
  have hu_norm : ∀ k : ℕ, ‖uSeq k‖ ≤ C_0 := fun k ↦ (hCn (uSeq k)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
      have hp0 : 0 < p j := zero_lt_one.trans (hp j)
      have hj_pow : ‖D (uSeq k) j‖ ^ (p j) ≤ E_0 + 1 := by
        rw [integral_abs_rpow_lp_eq_norm_rpow hp0]
        exact (Finset.single_le_sum (f := fun i : Fin N ↦ ∫ x, |D (uSeq k) i x| ^ (p i) ∂μ)
          (fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (Finset.mem_univ j)).trans (by linarith [hu_en k])
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hj_pow
        (by positivity : 0 ≤ 1 / p j)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow)
      hCn_pos.le)
  exact ⟨C_inf, Λ_0, C_0, uSeq, hCinf, hΛ0_ge, mul_nonneg hCn_pos.le (Finset.sum_nonneg fun j _ ↦
    Real.rpow_nonneg (by positivity) _), hA0_meas, hA0_cont, hA0_bdd, huSeq, hu_inf, hu_norm⟩

private lemma tendsto_weighted_flux_pairing_zero {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hp : ∀ j, 1 < p j) {Aj : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {Λ C_0 K_P P₀ : ℝ} (hΛ : 0 ≤ Λ) (hKP : 0 ≤ K_P)
    (hA_meas : ∀ s, Measurable (fun x ↦ Aj x s)) (hA_cont : ∀ x, Continuous (Aj x))
    (hA_abs : ∀ x s, |Aj x s| ≤ Λ) {w : ℕ → W1p0Aniso Omega p} {u : W1p0Aniso Omega p}
    (hw_bdd : ∀ m, ‖w m‖ ≤ C_0)
    (hw_weak : Tendsto (fun m ↦ toWeakSpace ℝ (W1p0Aniso Omega p) (w m)) atTop
      (𝓝 (toWeakSpace ℝ (W1p0Aniso Omega p) u)))
    (hw_ae : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      Tendsto (fun m ↦ W1p0Aniso.value (w m) x) atTop (𝓝 (W1p0Aniso.value u x)))
    {P : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hP_aesm : ∀ m, AEStronglyMeasurable (P m)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (hP_bdd : ∀ m x, |P m x| ≤ K_P)
    (hP_ae : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      Tendsto (fun m ↦ P m x) atTop (𝓝 P₀)) (j : Fin N) :
    Tendsto (fun m ↦ ∫ x, Aj x (W1p0Aniso.value (w m) x) * P m x *
        pFlux (p j) (W1p0Aniso.partialDerivLp u j x) *
        (W1p0Aniso.partialDerivLp (w m) j x - W1p0Aniso.partialDerivLp u j x)
        ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) atTop (𝓝 0) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let V := @W1p0Aniso.value N Omega p _; let D := @W1p0Aniso.partialDerivLp N Omega p _
  have hpj := hp j; have hp0 : 0 < p j := zero_lt_one.trans hpj
  have hqm1 : 0 < p j - 1 := sub_pos.mpr hpj
  set q' := p j / (p j - 1); have hq'0 : 0 < q' := div_pos hp0 hqm1
  have _ := holderConjugate_ofReal_div hpj
  let g : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m x ↦
    Aj x (V (w m) x) * P m x * pFlux (p j) (D u j x)
  let g₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Aj x (V u x) * P₀ * pFlux (p j) (D u j x)
  have hg_mem : ∀ m, MemLp (g m) (ENNReal.ofReal q') μ := fun m ↦
    (memLp_weight_A_pFlux hA_meas hA_cont hΛ hA_abs (hP_aesm m) hKP
      (Eventually.of_forall (hP_bdd m)) hpj (w m) u).1
  have hg₀_mem : MemLp g₀ (ENNReal.ofReal q') μ :=
    (memLp_weight_A_pFlux hA_meas hA_cont hΛ hA_abs (P := fun _ ↦ P₀) aestronglyMeasurable_const
      (abs_nonneg P₀) (Eventually.of_forall fun _ ↦ le_rfl) hpj u u).1
  have hdiff_tail : Tendsto (fun m ↦ ∫ x, |g m x - g₀ x| ^ q' ∂μ) atTop (𝓝 0) := by
    set L := Λ * (K_P + |P₀|)
    refine tendsto_integral_zero_of_dom
      (fun m ↦ (Real.continuous_rpow_const hq'0.le).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable ((hg_mem m).sub hg₀_mem).aestronglyMeasurable))
      ((integrable_abs_rpow_lp hp0 _).const_mul (L ^ q')) (fun m ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have hle : |g m x - g₀ x| ≤ L * |D u j x| ^ (p j - 1) := by
          dsimp only [g, g₀]; rw [← sub_mul, _root_.abs_mul, abs_pFlux hpj]
          refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_)
            (Real.rpow_nonneg (abs_nonneg _) _)
          rw [_root_.abs_mul, _root_.abs_mul]
          exact (add_le_add (mul_le_mul (hA_abs x _) (hP_bdd m x) (abs_nonneg _) hΛ)
            (mul_le_mul_of_nonneg_right (hA_abs x _) (abs_nonneg _))).trans_eq (by dsimp [L]; ring)
        exact (Real.rpow_le_rpow (abs_nonneg _) hle hq'0.le).trans_eq (by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hqm1.ne']))
      ((hw_ae.and hP_ae).mono fun x ⟨hxw, hxP⟩ ↦ by
        have hgx : Tendsto (fun m ↦ g m x) atTop (𝓝 (g₀ x)) := by
          dsimp only [g, g₀, V, D]
          exact ((((hA_cont x).tendsto _).comp hxw).mul hxP).mul tendsto_const_nhds
        simpa only [Real.zero_rpow hq'0.ne', Function.comp_def] using
          ((Real.continuous_rpow_const hq'0.le).tendsto 0).comp
            (by simpa only [sub_self, abs_zero] using
              (hgx.sub (tendsto_const_nhds (x := g₀ x))).abs))
  have hnorm_tail := tendsto_eLpNorm_toReal_zero_of_integral_abs_rpow hq'0
    (fun m ↦ (hg_mem m).sub hg₀_mem) hdiff_tail
  have hT1 : Tendsto (fun m ↦ ∫ x, (g m x - g₀ x) * (D (w m) j x - D u j x) ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m ↦ ?_)
      (by simpa only [zero_mul] using hnorm_tail.mul_const (C_0 + ‖u‖))
    rw [Real.norm_eq_abs]
    have hhol := PDE.abs_integral_mul_le_eLpNorm_mul hpj (memLp_partialDeriv_sub (w m) u j)
      ((hg_mem m).sub hg₀_mem)
    rw [integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _), mul_comm] at hhol
    exact hhol.trans (mul_le_mul_of_nonneg_left ((eLpNorm_partialDeriv_sub_le (w m) u j).trans
      (add_le_add (hw_bdd m) le_rfl)) ENNReal.toReal_nonneg)
  have hi : ∀ z : W1p0Aniso Omega p, Integrable (fun x ↦ D z j x * g₀ x) μ := fun z ↦
    (PDE.integrable_inner_of_memLp hpj (Lp.memLp (D z j)) hg₀_mem).congr
      (Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial, mul_comm])
  have hT2 : Tendsto (fun m ↦ ∫ x, g₀ x * (D (w m) j x - D u j x) ∂μ) atTop (𝓝 0) := by
    have hsub := (W1p0Aniso.tendsto_integral_partialDerivLp_mul_of_tendsto_toWeakSpace
      hw_weak j hg₀_mem).sub_const (∫ x, D u j x * g₀ x ∂μ)
    rw [sub_self] at hsub; refine hsub.congr fun m ↦ ?_
    rw [← integral_sub (hi (w m)) (hi u)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have h_add := hT1.add hT2; rw [add_zero] at h_add; refine h_add.congr fun m ↦ ?_
  have hint1 : Integrable (fun x ↦ (g m x - g₀ x) * (D (w m) j x - D u j x)) μ :=
    (PDE.integrable_inner_of_memLp hpj (memLp_partialDeriv_sub (w m) u j)
      ((hg_mem m).sub hg₀_mem)).congr (Eventually.of_forall fun _ ↦ by
        dsimp only [D]; simp only [Pi.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm])
  have hint2 : Integrable (fun x ↦ g₀ x * (D (w m) j x - D u j x)) μ :=
    ((hi (w m)).sub (hi u)).congr (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)
  rw [← integral_add hint1 hint2]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [g, g₀]; ring)

private lemma tendsto_Q_flux_grad_zero {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hp : ∀ j, 1 < p j) {Aj : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {Λ C_0 K_Q : ℝ} (hΛ : 0 ≤ Λ) (hKQ : 0 ≤ K_Q)
    (hA_meas : ∀ s, Measurable (fun x ↦ Aj x s)) (hA_cont : ∀ x, Continuous (Aj x))
    (hA_abs : ∀ x s, |Aj x s| ≤ Λ) {w : ℕ → W1p0Aniso Omega p} {u : W1p0Aniso Omega p}
    (hw_bdd : ∀ m, ‖w m‖ ≤ C_0) {Q : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hQ_aesm : ∀ m, AEStronglyMeasurable (Q m)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (hQ_bdd : ∀ m x, |Q m x| ≤ K_Q)
    (hQ_ae : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      Tendsto (fun m ↦ Q m x) atTop (𝓝 0)) (j : Fin N) :
    Tendsto (fun m ↦ ∫ x, Q m x * Aj x (W1p0Aniso.value (w m) x) *
        pFlux (p j) (W1p0Aniso.partialDerivLp (w m) j x) * W1p0Aniso.partialDerivLp u j x
        ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) atTop (𝓝 0) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let V := @W1p0Aniso.value N Omega p _; let D := @W1p0Aniso.partialDerivLp N Omega p _
  have hpj := hp j; have hp0 : 0 < p j := zero_lt_one.trans hpj
  let H : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m x ↦ Q m x * D u j x
  have hH_mem : ∀ m, MemLp (H m) (ENNReal.ofReal (p j)) μ := fun m ↦
    ((Lp.memLp (D u j)).const_mul K_Q).mono ((hQ_aesm m).mul (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, _root_.abs_mul, Real.norm_eq_abs, _root_.abs_mul, abs_of_nonneg hKQ]
        exact mul_le_mul_of_nonneg_right (hQ_bdd m x) (abs_nonneg _))
  have hH_int_tend : Tendsto (fun m ↦ ∫ x, |H m x| ^ (p j) ∂μ) atTop (𝓝 0) :=
    tendsto_integral_zero_of_dom (fun m ↦ (Real.continuous_rpow_const hp0.le)
      |>.comp_aestronglyMeasurable (continuous_abs.comp_aestronglyMeasurable
        (hH_mem m).aestronglyMeasurable)) ((integrable_abs_rpow_lp hp0 _).const_mul (K_Q ^ (p j)))
      (fun m ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        dsimp only [H]; rw [_root_.abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hQ_bdd m x) hp0.le)
          (Real.rpow_nonneg (abs_nonneg _) _))
      (hQ_ae.mono fun x hx ↦ by
        simpa only [H, Real.zero_rpow hp0.ne', Function.comp_def] using
          ((Real.continuous_rpow_const hp0.le).tendsto 0).comp
            (by simpa only [zero_mul, abs_zero] using (hx.mul_const (D u j x)).abs))
  have hH_norm_tend := tendsto_eLpNorm_toReal_zero_of_integral_abs_rpow hp0 hH_mem hH_int_tend
  refine squeeze_zero_norm (fun m ↦ ?_)
    (by simpa only [zero_mul] using hH_norm_tend.mul_const (Λ * C_0 ^ (p j - 1)))
  have hF := memLp_A_pFlux hA_meas hA_cont hΛ hA_abs hpj (w m) (w m)
  have hF_le := hF.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
    ((norm_partialDerivLp_le_norm (w m) j).trans (hw_bdd m)) (sub_pos.mpr hpj).le) hΛ)
  rw [Real.norm_eq_abs, show (∫ x, Q m x * Aj x (V (w m) x) *
      pFlux (p j) (D (w m) j x) * D u j x ∂μ) =
      ∫ x, H m x * (Aj x (V (w m) x) * pFlux (p j) (D (w m) j x)) ∂μ from
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [H]; ring)]
  exact (PDE.abs_integral_mul_le_eLpNorm_mul hpj (hH_mem m) hF.1).trans
    (mul_le_mul_of_nonneg_left hF_le ENNReal.toReal_nonneg)

private lemma boccardoMurat_B_pointwise {N : ℕ} {p : Fin N → ℝ} {A_0v : Fin N → ℝ}
    {b vφ Q M_R M c₀ α : ℝ} {ξ : Fin N → ℝ} (hc0 : 0 ≤ c₀) (hM : M = max M_R 0)
    (hcα : c₀ * α = M) (hQ : 0 ≤ Q) (hφQ : |vφ| = Q) (hA0 : ∀ j, α ≤ A_0v j)
    (hb : |b| ≤ M_R * (1 + ∑ j : Fin N, |ξ j| ^ (p j))) (hp : ∀ j, 1 < p j) :
    -(b * vφ) ≤ M * Q + ∑ j : Fin N, c₀ * Q * A_0v j * (pFlux (p j) (ξ j) * ξ j) := by
  have h1 : -(b * vφ) ≤ |b| * Q := by rw [← hφQ, ← _root_.abs_mul]; exact neg_le_abs _
  have h2 := mul_le_mul_of_nonneg_right hb hQ
  have hpos : 0 ≤ (1 + ∑ j : Fin N, |ξ j| ^ (p j)) * Q := mul_nonneg (add_nonneg zero_le_one
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) hQ
  have h3 : M_R * (1 + ∑ j : Fin N, |ξ j| ^ (p j)) * Q ≤
      M * Q + ∑ j : Fin N, c₀ * Q * α * |ξ j| ^ (p j) := by
    calc M_R * (1 + ∑ j : Fin N, |ξ j| ^ (p j)) * Q
        ≤ M * (1 + ∑ j : Fin N, |ξ j| ^ (p j)) * Q := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right (hM ▸ le_max_left M_R 0) hpos
      _ = M * Q + ∑ j : Fin N, (c₀ * α) * |ξ j| ^ (p j) * Q := by
          rw [mul_add, mul_one, add_mul, Finset.mul_sum, Finset.sum_mul, ← hcα]
      _ = M * Q + ∑ j : Fin N, c₀ * Q * α * |ξ j| ^ (p j) := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h4 : ∑ j : Fin N, c₀ * Q * α * |ξ j| ^ (p j) ≤
      ∑ j : Fin N, c₀ * Q * A_0v j * (pFlux (p j) (ξ j) * ξ j) :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [pFlux_mul_self (hp j)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA0 j) (mul_nonneg hc0 hQ))
        (Real.rpow_nonneg (abs_nonneg _) _)
  linarith

private lemma tendsto_pFlux_sub_mul_sub_zero_of_boccardoMurat {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp : ∀ j, 1 < p j)
    {A_0 : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {B_k : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {α Λ_0 C_inf C_0 M_f M_R : ℝ}
    (hα : 0 < α) (hΛ0 : 0 ≤ Λ_0) (hCinf : 0 ≤ C_inf) (hMf : 0 ≤ M_f)
    (hA0_meas : ∀ j s, Measurable (fun x ↦ A_0 j x s)) (hA0_cont : ∀ j x, Continuous (A_0 j x))
    (hA0_bdd : ∀ j x s, α ≤ A_0 j x s ∧ A_0 j x s ≤ Λ_0)
    (hBk_bdd : ∀ k : ℕ, ∀ x s ξ, |B_k k x s ξ| ≤ (k : ℝ) + 1)
    (hBk_growth : ∀ k : ℕ, ∀ x s ξ, |s| ≤ C_inf →
      |B_k k x s ξ| ≤ M_R * (1 + ∑ j : Fin N, |ξ j| ^ (p j)))
    (hB_meas : ∀ k : ℕ, ∀ s ξ, Measurable (fun x ↦ B_k k x s ξ))
    (hB_cont : ∀ k : ℕ, ∀ x, Continuous (fun q : ℝ × (Fin N → ℝ) ↦ B_k k x q.1 q.2))
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ M_f)
    {w : ℕ → W1p0Aniso Omega p} {u : W1p0Aniso Omega p} {ψ : ℕ → ℕ}
    (hw_sol : ∀ m, IsAnisoLerayLionsWeakSol A_0 (B_k (ψ m)) f (w m))
    (hw_inf : ∀ m, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      |W1p0Aniso.value (w m) x| ≤ C_inf)
    (hu_inf : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      |W1p0Aniso.value u x| ≤ C_inf) (hw_bdd : ∀ m, ‖w m‖ ≤ C_0)
    (hw_weak : Tendsto (fun m ↦ toWeakSpace ℝ (W1p0Aniso Omega p) (w m)) atTop
      (𝓝 (toWeakSpace ℝ (W1p0Aniso Omega p) u)))
    (hw_ae : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      Tendsto (fun m ↦ W1p0Aniso.value (w m) x) atTop (𝓝 (W1p0Aniso.value u x))) :
    ∀ j : Fin N, Tendsto (fun m ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      (pFlux (p j) (W1p0Aniso.partialDerivLp (w m) j x) -
        pFlux (p j) (W1p0Aniso.partialDerivLp u j x)) *
        (W1p0Aniso.partialDerivLp (w m) j x - W1p0Aniso.partialDerivLp u j x)) atTop (𝓝 0) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hfin := isFiniteMeasure_restrict_of_isBounded hOmega
  let V := @W1p0Aniso.value N Omega p _; let D := @W1p0Aniso.partialDerivLp N Omega p _
  have hA0_abs : ∀ j x s, |A_0 j x s| ≤ Λ_0 := fun j x s ↦
    abs_le.mpr ⟨by linarith [(hA0_bdd j x s).1], (hA0_bdd j x s).2⟩
  set M : ℝ := max M_R 0; have hM : 0 ≤ M := le_max_right _ _
  set c₀ : ℝ := M / α; have hc0 : 0 ≤ c₀ := div_nonneg hM hα.le
  set lam : ℝ := c₀ ^ 2 + 1; have hlam : 0 ≤ lam := by positivity
  set R_d : ℝ := 2 * C_inf; have hRd : 0 ≤ R_d := by positivity
  have hK_Q : 0 ≤ psiBM lam R_d := mul_nonneg hRd (Real.exp_pos _).le
  set K_P1 : ℝ := psiBM' lam R_d + c₀ * psiBM lam R_d
  have hK_P1 : 0 ≤ K_P1 := add_nonneg (psiBM'_pos hlam R_d).le (mul_nonneg hc0 hK_Q)
  let v : ℕ → W1p0Aniso Omega p := fun m ↦ w m - u
  let φ : ℕ → W1p0Aniso Omega p := fun m ↦ W1p0Aniso.contDiffComp (contDiff_psiCut (lam := lam) hRd)
    (nnnorm_deriv_psiCut_le hlam hRd) (psiCut_zero (lam := lam) hRd) (v m)
  let P : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m x ↦ psiBM' lam (anisoTruncFun R_d (V (v m) x))
  let Q : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m x ↦ |psiBM lam (anisoTruncFun R_d (V (v m) x))|
  let P1 : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m x ↦ P m x - c₀ * Q m x
  have hP_aesm : ∀ m, AEStronglyMeasurable (P m) μ := fun m ↦
    ((continuous_psiBM' lam).comp (continuous_anisoTruncFun R_d)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _)
  have hQ_aesm : ∀ m, AEStronglyMeasurable (Q m) μ := fun m ↦ (continuous_abs.comp
    ((continuous_psiBM lam).comp (continuous_anisoTruncFun R_d))).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable _)
  have hP1_aesm : ∀ m, AEStronglyMeasurable (P1 m) μ := fun m ↦
    (hP_aesm m).sub ((hQ_aesm m).const_mul c₀)
  have hP_bdd : ∀ m x, |P m x| ≤ psiBM' lam R_d := fun m x ↦ by
    rw [abs_of_pos (psiBM'_pos hlam _)]
    exact psiBM'_mono_abs hlam (by simpa only [abs_of_nonneg hRd] using abs_anisoTruncFun_le hRd _)
  have hQ_bdd : ∀ m x, |Q m x| ≤ psiBM lam R_d := fun m x ↦ by
    dsimp only [Q]; rw [abs_abs]; exact abs_psiBM_truncFun_le hlam hRd
  have hP1_bdd : ∀ m x, |P1 m x| ≤ K_P1 := fun m x ↦ (abs_sub _ _).trans (add_le_add (hP_bdd m x)
    (by rw [_root_.abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hQ_bdd m x) hc0))
  have hv_ae : ∀ᵐ x ∂μ, Tendsto (fun m ↦ V (v m) x) atTop (𝓝 0) := by
    have hae_sub : ∀ᵐ x ∂μ, ∀ m, V (v m) x = V (w m) x - V u x := ae_all_iff.mpr fun m ↦ by
      filter_upwards [Lp.coeFn_sub (V (w m)) (V u)] with x hx
      dsimp only [V]; rw [W1p0Aniso.value_sub, hx, Pi.sub_apply]
    filter_upwards [hw_ae, hae_sub] with x hxw hxs; dsimp only [V] at hxs ⊢
    simpa only [hxs, sub_self] using hxw.sub (tendsto_const_nhds (x := W1p0Aniso.value u x))
  have hP_ae : ∀ᵐ x ∂μ, Tendsto (fun m ↦ P m x) atTop (𝓝 1) := hv_ae.mono fun x hx ↦ by
    simpa only [P, anisoTruncFun_zero hRd, psiBM', zero_pow two_ne_zero, mul_zero, add_zero,
      Real.exp_zero, mul_one, Function.comp_def] using
      (((continuous_psiBM' lam).comp (continuous_anisoTruncFun R_d)).tendsto 0).comp hx
  have hQ_ae : ∀ᵐ x ∂μ, Tendsto (fun m ↦ Q m x) atTop (𝓝 0) := hv_ae.mono fun x hx ↦ by
    simpa only [Q, anisoTruncFun_zero hRd, psiBM_zero, abs_zero, Function.comp_def] using
      ((continuous_abs.comp ((continuous_psiBM lam).comp
        (continuous_anisoTruncFun R_d))).tendsto 0).comp hx
  have hP1_ae : ∀ᵐ x ∂μ, Tendsto (fun m ↦ P1 m x) atTop (𝓝 1) :=
    (hP_ae.and hQ_ae).mono fun x ⟨hxP, hxQ⟩ ↦ by
      simpa only [mul_zero, sub_zero] using hxP.sub (hxQ.const_mul c₀)
  have hφ_abs_ae : ∀ m, ∀ᵐ x ∂μ, |V (φ m) x| = Q m x := fun m ↦ by
    filter_upwards [W1p0Aniso.value_contDiffComp_ae (contDiff_psiCut (lam := lam) hRd)
        (nnnorm_deriv_psiCut_le hlam hRd) (psiCut_zero (lam := lam) hRd) (v m),
      Lp.coeFn_sub (V (w m)) (V u), hw_inf m, hu_inf] with x hφx hsub hwx hux
    have hv_le : |V (v m) x| ≤ R_d := by
      dsimp only [V] at hsub ⊢
      rw [W1p0Aniso.value_sub, hsub, Pi.sub_apply]; exact (abs_sub _ _).trans (by linarith)
    rw [hφx, psiCut_eq_of_abs_le hv_le, ← anisoTruncFun_eq_self_of_abs_le hv_le]
  have hφ_top : ∀ m, MemLp (V (φ m)) ∞ μ := fun m ↦ memLp_top_of_bound
    (Lp.aestronglyMeasurable _) (psiBM lam R_d) ((hφ_abs_ae m).mono fun x hx ↦ by
      rw [Real.norm_eq_abs, hx]; exact abs_psiBM_truncFun_le hlam hRd)
  let F : Fin N → ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun j m x ↦
    (pFlux (p j) (D (w m) j x) - pFlux (p j) (D u j x)) * (D (w m) j x - D u j x)
  have hF_nn : ∀ j m x, 0 ≤ F j m x := fun j m x ↦ pFlux_sub_pFlux_mul_sub_nonneg (hp j) _ _
  let R1 : ℕ → ℝ := fun m ↦ ∑ j : Fin N, ∫ x,
    A_0 j x (V (w m) x) * P1 m x * pFlux (p j) (D u j x) * (D (w m) j x - D u j x) ∂μ
  let R2 : ℕ → ℝ := fun m ↦ ∑ j : Fin N, ∫ x,
    (c₀ * Q m x) * A_0 j x (V (w m) x) * pFlux (p j) (D (w m) j x) * D u j x ∂μ
  have hR1_tend : Tendsto R1 atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum' Finset.univ fun j _ ↦
      tendsto_weighted_flux_pairing_zero hp hΛ0 hK_P1 (hA0_meas j) (hA0_cont j) (hA0_abs j)
        hw_bdd hw_weak hw_ae hP1_aesm hP1_bdd hP1_ae j
  have hR2_tend : Tendsto R2 atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum' Finset.univ fun j _ ↦
      tendsto_Q_flux_grad_zero hp hΛ0 (mul_nonneg hc0 hK_Q) (hA0_meas j) (hA0_cont j) (hA0_abs j)
        hw_bdd (fun m ↦ (hQ_aesm m).const_mul c₀) (fun m x ↦ by
          rw [_root_.abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hQ_bdd m x) hc0)
        (hQ_ae.mono fun _ hx ↦ by simpa only [mul_zero] using hx.const_mul c₀) j
  have hf_tend : Tendsto (fun m ↦ ∫ x, f x * V (φ m) x ∂μ) atTop (𝓝 0) :=
    tendsto_integral_zero_of_dom
      (fun m ↦ hf_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) (integrable_const _)
      (fun m ↦ (hφ_abs_ae m).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, _root_.abs_mul, hx]
        exact mul_le_mul (hf_bdd x) ((le_abs_self _).trans (hQ_bdd m x)) (abs_nonneg _) hMf) (by
        have hae_val : ∀ᵐ x ∂μ, ∀ m, V (φ m) x = psiCut lam R_d (V (v m) x) :=
          ae_all_iff.mpr fun m ↦ W1p0Aniso.value_contDiffComp_ae (contDiff_psiCut (lam := lam) hRd)
            (nnnorm_deriv_psiCut_le hlam hRd) (psiCut_zero (lam := lam) hRd) (v m)
        filter_upwards [hv_ae, hae_val] with x hx hφx
        have hlim : Tendsto (fun m ↦ V (φ m) x) atTop (𝓝 (psiCut lam R_d 0)) :=
          (((contDiff_psiCut (lam := lam) hRd).continuous.tendsto 0).comp hx).congr
            fun m ↦ (hφx m).symm
        rw [psiCut_zero hRd] at hlim; simpa only [mul_zero] using hlim.const_mul (f x))
  have hMQ_tend : Tendsto (fun m ↦ ∫ x, M * Q m x ∂μ) atTop (𝓝 0) :=
    tendsto_integral_zero_of_dom (fun m ↦ (hQ_aesm m).const_mul M)
      (integrable_const (M * psiBM lam R_d)) (fun m ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, _root_.abs_mul, abs_of_nonneg hM]
        exact mul_le_mul_of_nonneg_left (hQ_bdd m x) hM)
      (hQ_ae.mono fun _ hx ↦ by simpa only [mul_zero] using hx.const_mul M)
  have hmain_le : ∀ m : ℕ, (α / 2) * ∑ j : Fin N, ∫ x, F j m x ∂μ ≤
      (∫ x, f x * V (φ m) x ∂μ) + (∫ x, M * Q m x ∂μ) - R1 m + R2 m := fun m ↦ by
    have heq := isAnisoLerayLionsWeakSol_iff.mp (hw_sol m) (φ m) (hφ_top m)
    have h_l_le : (α / 2) * ∑ j : Fin N, ∫ x, F j m x ∂μ ≤
        ∑ j : Fin N, ∫ x, A_0 j x (V (w m) x) * P1 m x * F j m x ∂μ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; rw [← integral_const_mul]
      have hint_rhs : Integrable (fun x ↦ A_0 j x (V (w m) x) * P1 m x * F j m x) μ :=
        ((integrable_pFlux_sub_mul_sub (hp j) (w m) u).const_mul (Λ_0 * K_P1)).mono'
          (((aestronglyMeasurable_caratheodory_val (hA0_meas j) (hA0_cont j)
            (Lp.aestronglyMeasurable _)).mul (hP1_aesm m)).mul
            (integrable_pFlux_sub_mul_sub (hp j) (w m) u).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, _root_.abs_mul, _root_.abs_mul,
              abs_of_nonneg (hα.le.trans (hA0_bdd j x _).1), abs_of_nonneg (hF_nn j m x)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (hA0_bdd j x _).2 (hP1_bdd m x) (abs_nonneg _) hΛ0) (hF_nn j m x))
      refine integral_mono ((integrable_pFlux_sub_mul_sub (hp j) (w m) u).const_mul (α / 2))
        hint_rhs fun x ↦ mul_le_mul_of_nonneg_right ((show α / 2 = α * (1 / 2) by ring).symm ▸
          mul_le_mul (hA0_bdd j x _).1 (psiBM_coercive (c₀ := c₀) (anisoTruncFun R_d (V (v m) x)))
            (by norm_num) (hα.le.trans (hA0_bdd j x _).1)) (hF_nn j m x)
    have hint_A_self : ∀ j : Fin N, Integrable (fun x ↦ c₀ * Q m x * A_0 j x (V (w m) x) *
        (pFlux (p j) (D (w m) j x) * D (w m) j x)) μ := fun j ↦
      ((integrable_abs_rpow_lp (zero_lt_one.trans (hp j)) (D (w m) j)).const_mul
        (c₀ * psiBM lam R_d * Λ_0)).mono'
        ((((hQ_aesm m).const_mul c₀).mul (aestronglyMeasurable_caratheodory_val (hA0_meas j)
          (hA0_cont j) (Lp.aestronglyMeasurable _))).mul (((continuous_pFlux (hp j))
            |>.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).mul
            (Lp.aestronglyMeasurable _))) (Eventually.of_forall fun x ↦ by
          rw [pFlux_mul_self (hp j), Real.norm_eq_abs, _root_.abs_mul, _root_.abs_mul,
            _root_.abs_mul, abs_of_nonneg hc0, abs_of_nonneg (hα.le.trans (hA0_bdd j x _).1),
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (hQ_bdd m x) hc0)
            (hA0_bdd j x _).2 (hα.le.trans (hA0_bdd j x _).1) (mul_nonneg hc0 hK_Q))
            (Real.rpow_nonneg (abs_nonneg _) _))
    have hint_A_φ : ∀ j : Fin N, Integrable (fun x ↦ A_0 j x (V (w m) x) *
        |D (w m) j x| ^ (p j - 2) * D (w m) j x * D (φ m) j x) μ := fun j ↦
      (integrable_A_pFlux_mul (hA0_meas j) (hA0_cont j) hΛ0 (hA0_abs j) (hp j)
        (w m) (w m) (φ m)).congr (Eventually.of_forall fun _ ↦ by
          dsimp only [V, D]; simp only [pFlux, mul_assoc])
    have hint_R1 : ∀ j : Fin N, Integrable (fun x ↦ A_0 j x (V (w m) x) * P1 m x *
        pFlux (p j) (D u j x) * (D (w m) j x - D u j x)) μ := fun j ↦
      (PDE.integrable_inner_of_memLp (hp j) (memLp_partialDeriv_sub (w m) u j)
        (memLp_weight_A_pFlux (hA0_meas j) (hA0_cont j) hΛ0 (hA0_abs j) (hP1_aesm m) hK_P1
          (Eventually.of_forall (hP1_bdd m)) (hp j) (w m) u).1).congr
        (Eventually.of_forall fun _ ↦ by
          dsimp only [V, D]; simp only [RCLike.inner_apply, conj_trivial, mul_comm])
    have hint_R2 : ∀ j : Fin N, Integrable (fun x ↦ (c₀ * Q m x) * A_0 j x (V (w m) x) *
        pFlux (p j) (D (w m) j x) * D u j x) μ := fun j ↦
      (PDE.integrable_inner_of_memLp (hp j) (Lp.memLp _) (memLp_weight_A_pFlux (hA0_meas j)
        (hA0_cont j) hΛ0 (hA0_abs j) ((hQ_aesm m).const_mul c₀) (mul_nonneg hc0 hK_Q)
        (Eventually.of_forall fun x ↦ by
          rw [_root_.abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hQ_bdd m x) hc0)
        (hp j) (w m) (w m)).1).congr
        (Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring)
    have halg : (∑ j : Fin N, ∫ x, A_0 j x (V (w m) x) * P1 m x * F j m x ∂μ) =
        (∑ j : Fin N, ∫ x, A_0 j x (V (w m) x) * |D (w m) j x| ^ (p j - 2) *
          D (w m) j x * D (φ m) j x ∂μ) -
        (∑ j : Fin N, ∫ x, c₀ * Q m x * A_0 j x (V (w m) x) *
          (pFlux (p j) (D (w m) j x) * D (w m) j x) ∂μ) - R1 m + R2 m := by
      dsimp only [R1, R2]; simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hs1 : Integrable (fun x ↦ A_0 j x (V (w m) x) * |D (w m) j x| ^ (p j - 2) *
          D (w m) j x * D (φ m) j x - c₀ * Q m x * A_0 j x (V (w m) x) *
          (pFlux (p j) (D (w m) j x) * D (w m) j x)) μ := (hint_A_φ j).sub (hint_A_self j)
      have hs2 : Integrable (fun x ↦ (A_0 j x (V (w m) x) * |D (w m) j x| ^ (p j - 2) *
          D (w m) j x * D (φ m) j x - c₀ * Q m x * A_0 j x (V (w m) x) *
          (pFlux (p j) (D (w m) j x) * D (w m) j x)) -
          A_0 j x (V (w m) x) * P1 m x * pFlux (p j) (D u j x) *
          (D (w m) j x - D u j x)) μ := hs1.sub (hint_R1 j)
      rw [← integral_sub (hint_A_φ j) (hint_A_self j), ← integral_sub hs1 (hint_R1 j),
        ← integral_add hs2 (hint_R2 j)]
      refine integral_congr_ae ?_
      filter_upwards [W1p0Aniso.partialDerivLp_contDiffComp_ae (contDiff_psiCut (lam := lam) hRd)
          (nnnorm_deriv_psiCut_le hlam hRd) (psiCut_zero (lam := lam) hRd) (v m) j,
        Lp.coeFn_sub (D (w m) j) (D u j)] with x hφd hdsub
      have hderiv : D (φ m) j x = P m x * (D (w m) j x - D u j x) := by
        rw [hφd, deriv_psiCut hRd, W1p0Aniso.partialDerivLp_sub, hdsub, Pi.sub_apply]
      dsimp only [F, P1]
      rw [hderiv, pFlux_mul_self_eq_decomp (p j) (D (w m) j x) (D u j x)]; simp only [pFlux]; ring
    have hB_int : Integrable (fun x ↦
        B_k (ψ m) x (V (w m) x) (fun j ↦ D (w m) j x) * V (φ m) x) μ :=
      integrable_bdd_mul_value (aestronglyMeasurable_caratheodory_val_grad (hB_meas (ψ m))
        (hB_cont (ψ m)) (Lp.aestronglyMeasurable _) (fun _ ↦ Lp.aestronglyMeasurable _))
        (Eventually.of_forall fun x ↦ hBk_bdd (ψ m) x _ _) (φ m)
    have hB_bound : - (∫ x, B_k (ψ m) x (V (w m) x) (fun j ↦ D (w m) j x) * V (φ m) x ∂μ) -
        ∑ j : Fin N, ∫ x, c₀ * Q m x * A_0 j x (V (w m) x) *
          (pFlux (p j) (D (w m) j x) * D (w m) j x) ∂μ ≤ ∫ x, M * Q m x ∂μ := by
      have hB_neg : Integrable (fun x ↦
          -(B_k (ψ m) x (V (w m) x) (fun j ↦ D (w m) j x) * V (φ m) x)) μ := hB_int.neg
      have hsum_int : Integrable (fun x ↦ ∑ j : Fin N, c₀ * Q m x * A_0 j x (V (w m) x) *
          (pFlux (p j) (D (w m) j x) * D (w m) j x)) μ :=
        integrable_finset_sum' Finset.univ fun j _ ↦ hint_A_self j
      rw [← integral_neg, ← integral_finset_sum' Finset.univ fun j _ ↦ hint_A_self j,
        ← integral_sub hB_neg hsum_int]
      refine integral_mono_ae (hB_neg.sub hsum_int)
        ((integrable_const (M * psiBM lam R_d)).mono' ((hQ_aesm m).const_mul M)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, _root_.abs_mul, abs_of_nonneg hM]
            exact mul_le_mul_of_nonneg_left (hQ_bdd m x) hM)) (by
        filter_upwards [hφ_abs_ae m, hw_inf m] with x hφ_abs hwx
        exact sub_le_iff_le_add.mpr (boccardoMurat_B_pointwise hc0 rfl (div_mul_cancel₀ M hα.ne')
          (abs_nonneg (psiBM lam (anisoTruncFun R_d (V (v m) x)))) hφ_abs
          (fun j ↦ (hA0_bdd j x _).1) (hBk_growth (ψ m) x _ _ hwx) hp))
    change (∑ j, ∫ x, _ ∂μ) + ∫ x, _ ∂μ = ∫ x, _ ∂μ at heq
    linarith [h_l_le, halg, hB_bound, heq]
  have hsum_tend : Tendsto (fun m ↦ ∑ j : Fin N, ∫ x, F j m x ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ Finset.sum_nonneg fun j _ ↦ integral_nonneg fun x ↦ hF_nn j m x)
      (fun m ↦ (le_div_iff₀' (half_pos hα)).mpr (hmain_le m))
      (by simpa only [add_zero, sub_zero, zero_div] using
        ((((hf_tend.add hMQ_tend).sub hR1_tend).add hR2_tend).div_const (α / 2)))
  intro j; exact squeeze_zero (fun m ↦ integral_nonneg fun x ↦ hF_nn j m x)
    (fun m ↦ Finset.single_le_sum (f := fun i : Fin N ↦ ∫ x, F i m x ∂μ)
      (fun i _ ↦ integral_nonneg fun x ↦ hF_nn i m x) (Finset.mem_univ j)) hsum_tend

private lemma tendsto_integral_abs_grad_sub_rpow_zero {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hp : ∀ j, 1 < p j) {C_0 : ℝ} {w : ℕ → W1p0Aniso Omega p} {u : W1p0Aniso Omega p}
    (hw_bdd : ∀ m, ‖w m‖ ≤ C_0)
    (hlim : ∀ j : Fin N, Tendsto (fun m ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      (pFlux (p j) (W1p0Aniso.partialDerivLp (w m) j x) -
        pFlux (p j) (W1p0Aniso.partialDerivLp u j x)) *
        (W1p0Aniso.partialDerivLp (w m) j x - W1p0Aniso.partialDerivLp u j x)) atTop (𝓝 0))
    (j : Fin N) :
    Tendsto (fun m ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      |W1p0Aniso.partialDerivLp (w m) j x - W1p0Aniso.partialDerivLp u j x| ^ (p j))
      atTop (𝓝 0) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let D := @W1p0Aniso.partialDerivLp N Omega p _
  have hpj := hp j; have hp0 : 0 < p j := zero_lt_one.trans hpj
  let F : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m x ↦
    (pFlux (p j) (D (w m) j x) - pFlux (p j) (D u j x)) * (D (w m) j x - D u j x)
  have hF_nn : ∀ m x, 0 ≤ F m x := fun m x ↦ pFlux_sub_pFlux_mul_sub_nonneg hpj _ _
  by_cases hpj2 : 2 ≤ p j
  · refine squeeze_zero
      (fun m ↦ integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun m ↦ ?_)
      (by simpa only [mul_zero] using (hlim j).const_mul ((2 : ℝ) ^ (p j - 1)))
    have hmono := integral_mono ((integrable_abs_partialDeriv_sub_rpow hp0 (w m) u).const_mul
      ((2 : ℝ) ^ (1 - p j))) (integrable_pFlux_sub_mul_sub hpj (w m) u) fun x ↦ by
        simpa only [F, pFlux_eq_pLaplaceVec, Real.norm_eq_abs, RCLike.inner_apply, conj_trivial,
          mul_comm] using PDE.two_rpow_mul_norm_sub_rpow_le_inner_pLaplaceVec_sub (E := ℝ) hpj2
            (D (w m) j x) (D u j x)
    rw [integral_const_mul] at hmono
    refine (le_of_eq (by rw [← mul_assoc, ← Real.rpow_add zero_lt_two,
      sub_add_sub_cancel, sub_self, Real.rpow_zero, one_mul])).trans
      (mul_le_mul_of_nonneg_left hmono (by positivity))
  · have hpj_lt2 : p j < 2 := lt_of_not_ge hpj2
    have h2mp : 0 < 2 - p j := sub_pos.mpr hpj_lt2; have hpm1 : 0 < p j - 1 := sub_pos.mpr hpj
    set r : ℝ := 2 / p j; set r' : ℝ := 2 / (2 - p j)
    have hr1 : 1 < r := (one_lt_div hp0).mpr hpj_lt2
    have hr0 : 0 < r := zero_lt_one.trans hr1; have hr'0 : 0 < r' := div_pos zero_lt_two h2mp
    have hrr' : r / (r - 1) = r' := by dsimp only [r, r']; field_simp [hp0.ne', h2mp.ne']
    set K_s : ℝ := ((2 : ℝ) ^ (p j) * (C_0 ^ (p j) + ‖u‖ ^ (p j))) ^ (1 / r')
    have hpow_lim :
        Tendsto (fun m ↦ (p j - 1)⁻¹ * (K_s * (∫ x, F m x ∂μ) ^ (p j / 2))) atTop (𝓝 0) := by
      simpa only [Real.zero_rpow (half_pos hp0).ne', Function.comp_def, mul_zero] using
        ((((Real.continuous_rpow_const (half_pos hp0).le).tendsto 0).comp (hlim j)).const_mul K_s)
          |>.const_mul (p j - 1)⁻¹
    refine squeeze_zero
      (fun m ↦ integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun m ↦ ?_) hpow_lim
    let g_m : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ F m x ^ (p j / 2)
    let h_m : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun x ↦ (|D (w m) j x| + |D u j x|) ^ (p j * (2 - p j) / 2)
    have hrpow_r : ∀ y : ℝ, 0 ≤ y → (y ^ (p j / 2)) ^ r = y := fun y hy ↦ by
      rw [← Real.rpow_mul hy, show (p j / 2) * r = 1 by dsimp only [r]; field_simp [hp0.ne'],
        Real.rpow_one]
    have hrpow_r' : ∀ y : ℝ, 0 ≤ y → (y ^ (p j * (2 - p j) / 2)) ^ r' = y ^ (p j) := fun y hy ↦ by
      rw [← Real.rpow_mul hy,
        show (p j * (2 - p j) / 2) * r' = p j by dsimp only [r']; field_simp [h2mp.ne']]
    have hg_mem : MemLp g_m (ENNReal.ofReal r) μ := memLp_of_integrable_norm_rpow hr0
      ((Real.continuous_rpow_const (half_pos hp0).le).comp_aestronglyMeasurable
        (integrable_pFlux_sub_mul_sub hpj (w m) u).aestronglyMeasurable)
      ((integrable_pFlux_sub_mul_sub hpj (w m) u).congr (Eventually.of_forall fun x ↦ by
        dsimp only [g_m]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hF_nn m x) _), hrpow_r _ (hF_nn m x)]))
    have hs_mem : MemLp (fun x ↦ |D (w m) j x| + |D u j x|) (ENNReal.ofReal (p j)) μ :=
      ((Lp.memLp (D (w m) j)).norm.add (Lp.memLp (D u j)).norm).ae_eq
        (Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply, Real.norm_eq_abs])
    have hh_int_r' : Integrable (fun x ↦ ‖h_m x‖ ^ r') μ := by
      have hs_int :=
        hs_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at hs_int
      refine hs_int.congr (Eventually.of_forall fun x ↦ ?_); dsimp only [h_m]
      have hsn : 0 ≤ |D (w m) j x| + |D u j x| := add_nonneg (abs_nonneg _) (abs_nonneg _)
      rw [Real.norm_of_nonneg hsn, Real.norm_of_nonneg (Real.rpow_nonneg hsn _), hrpow_r' _ hsn]
    have hh_mem : MemLp h_m (ENNReal.ofReal r') μ := memLp_of_integrable_norm_rpow hr'0
      ((Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
        hs_mem.aestronglyMeasurable) hh_int_r'
    have hg_norm : (eLpNorm g_m (ENNReal.ofReal r) μ).toReal = (∫ x, F m x ∂μ) ^ (p j / 2) := by
      rw [eLpNorm_toReal_eq_integral_rpow_inv hr0 hg_mem,
        show (1 : ℝ) / r = p j / 2 by dsimp only [r]; field_simp [hp0.ne']]
      refine congrArg (· ^ (p j / 2)) (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
      dsimp only [g_m]; rw [abs_of_nonneg (Real.rpow_nonneg (hF_nn m x) _), hrpow_r _ (hF_nn m x)]
    have hh_norm : (eLpNorm h_m (ENNReal.ofReal r') μ).toReal ≤ K_s := by
      rw [eLpNorm_toReal_eq_integral_rpow_inv hr'0 hh_mem]
      have hdom : Integrable (fun x ↦ (2 : ℝ) ^ (p j) * (|D (w m) j x| ^ (p j) + |D u j x| ^ (p j)))
          μ := ((integrable_abs_rpow_lp hp0 _).add (integrable_abs_rpow_lp hp0 _)).const_mul _
      have hle := integral_mono (by simpa only [Real.norm_eq_abs] using hh_int_r') hdom fun x ↦ by
        dsimp only [h_m]
        have hsn : 0 ≤ |D (w m) j x| + |D u j x| := add_nonneg (abs_nonneg _) (abs_nonneg _)
        rw [abs_of_nonneg (Real.rpow_nonneg hsn _), hrpow_r' _ hsn]
        exact rpow_add_le_two_rpow hp0 (abs_nonneg _) (abs_nonneg _)
      rw [integral_const_mul, integral_add (integrable_abs_rpow_lp hp0 _)
        (integrable_abs_rpow_lp hp0 _), ← integral_abs_rpow_lp_eq_norm_rpow hp0,
        ← integral_abs_rpow_lp_eq_norm_rpow hp0] at hle
      exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (hle.trans (mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow (norm_nonneg _)
          ((norm_partialDerivLp_le_norm (w m) j).trans (hw_bdd m)) hp0.le)
          (Real.rpow_le_rpow (norm_nonneg _) (norm_partialDerivLp_le_norm u j) hp0.le))
          (by positivity))) (by positivity)
    have hprod_int : Integrable (fun x ↦ g_m x * h_m x) μ :=
      (PDE.integrable_inner_of_memLp hr1 hg_mem (by rwa [hrr'])).congr
        (Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial, mul_comm])
    have hhol := PDE.abs_integral_mul_le_eLpNorm_mul hr1 hg_mem (by rwa [hrr'])
    rw [hrr', hg_norm] at hhol
    have hmono : (p j - 1) * ∫ x, |D (w m) j x - D u j x| ^ (p j) ∂μ ≤ ∫ x, g_m x * h_m x ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono ((integrable_abs_partialDeriv_sub_rpow hp0 (w m) u).const_mul _)
        hprod_int fun x ↦ by
          simpa only [F, g_m, h_m, pFlux_eq_pLaplaceVec, Real.norm_eq_abs, RCLike.inner_apply,
            conj_trivial, mul_comm] using
            PDE.subquadratic_mul_norm_sub_rpow_le_rpow_inner_pLaplaceVec_sub (E := ℝ) hpj
              hpj_lt2.le (D (w m) j x) (D u j x)
    exact (le_inv_mul_iff₀' hpm1).mpr ((mul_comm _ _).trans_le (hmono.trans ((le_abs_self _).trans
      (hhol.trans ((mul_le_mul_of_nonneg_left hh_norm
        (Real.rpow_nonneg (integral_nonneg fun x ↦ hF_nn m x) _)).trans_eq (mul_comm _ _))))))

private lemma tendsto_integral_abs_B_sub_zero {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp : ∀ j, 1 < p j)
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ} {C_inf M_R : ℝ}
    (hB_meas : ∀ s ξ, Measurable (fun x ↦ B x s ξ))
    (hB_cont : ∀ x, Continuous (fun q : ℝ × (Fin N → ℝ) ↦ B x q.1 q.2))
    (hB_growth : ∀ x s ξ, |s| ≤ C_inf → |B x s ξ| ≤ M_R * (1 + ∑ j : Fin N, |ξ j| ^ (p j)))
    {z : ℕ → W1p0Aniso Omega p} {u : W1p0Aniso Omega p} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hz_inf : ∀ m, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      |W1p0Aniso.value (z m) x| ≤ C_inf)
    (hu_inf : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      |W1p0Aniso.value u x| ≤ C_inf)
    (hz_ae : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      Tendsto (fun m ↦ W1p0Aniso.value (z m) x) atTop (𝓝 (W1p0Aniso.value u x)))
    (hdz_ae : ∀ j : Fin N, ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      Tendsto (fun m ↦ W1p0Aniso.partialDerivLp (z m) j x) atTop
        (𝓝 (W1p0Aniso.partialDerivLp u j x)))
    (hdz_Lp : ∀ j : Fin N, Tendsto (fun m ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      |W1p0Aniso.partialDerivLp (z m) j x - W1p0Aniso.partialDerivLp u j x| ^ (p j))
      atTop (𝓝 0)) :
    Integrable (fun x ↦ B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ∧
    Tendsto (fun m ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      |anisoTruncFun ((σ m : ℝ) + 1)
          (B x (W1p0Aniso.value (z m) x) (fun j ↦ W1p0Aniso.partialDerivLp (z m) j x)) -
        B x (W1p0Aniso.value u x) (fun j ↦ W1p0Aniso.partialDerivLp u j x)|) atTop (𝓝 0) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hfin := isFiniteMeasure_restrict_of_isBounded hOmega
  let V := @W1p0Aniso.value N Omega p _; let D := @W1p0Aniso.partialDerivLp N Omega p _
  set M : ℝ := max M_R 0; have hM : 0 ≤ M := le_max_right _ _
  have hB_g : ∀ x s ξ, |s| ≤ C_inf → |B x s ξ| ≤ M * (1 + ∑ j : Fin N, |ξ j| ^ (p j)) :=
    fun x s ξ hs ↦ (hB_growth x s ξ hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)))
  let B₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ B x (V u x) (fun j ↦ D u j x)
  let B_m : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m x ↦
    anisoTruncFun ((σ m : ℝ) + 1) (B x (V (z m) x) (fun j ↦ D (z m) j x))
  have hB₀_aesm : AEStronglyMeasurable B₀ μ := aestronglyMeasurable_caratheodory_val_grad
    hB_meas hB_cont (Lp.aestronglyMeasurable _) (fun _ ↦ Lp.aestronglyMeasurable _)
  have hBm_aesm : ∀ m, AEStronglyMeasurable (B_m m) μ := fun m ↦
    (continuous_anisoTruncFun ((σ m : ℝ) + 1)).comp_aestronglyMeasurable
      (aestronglyMeasurable_caratheodory_val_grad hB_meas hB_cont
        (Lp.aestronglyMeasurable _) (fun _ ↦ Lp.aestronglyMeasurable _))
  have hB₀_int : Integrable B₀ μ := ((integrable_const (1 : ℝ) |>.add
    (integrable_finset_sum' Finset.univ fun j _ ↦
      integrable_abs_rpow_lp (zero_lt_one.trans (hp j)) (D u j))).const_mul M).mono'
    hB₀_aesm (hu_inf.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hB_g x _ _ hx)
  have hBm_int : ∀ m, Integrable (B_m m) μ := fun m ↦
    (integrable_const ((σ m : ℝ) + 1)).mono' (hBm_aesm m) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_anisoTruncFun_le (by positivity) _)
  let G : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    M * (1 + ∑ j : Fin N, (2 : ℝ) ^ (p j) * |D u j x| ^ (p j)) + |B₀ x|
  have hG_int : Integrable G μ := (((integrable_const (1 : ℝ)).add (integrable_finset_sum'
    Finset.univ fun j _ ↦ (integrable_abs_rpow_lp (zero_lt_one.trans (hp j)) (D u j)).const_mul _))
      |>.const_mul M).add hB₀_int.abs
  have hG_nn : ∀ x, 0 ≤ G x := fun x ↦ add_nonneg (mul_nonneg hM (add_nonneg zero_le_one
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _))))
    (abs_nonneg _)
  let R_m : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m x ↦
    M * ∑ j : Fin N, (2 : ℝ) ^ (p j) * |D (z m) j x - D u j x| ^ (p j)
  have hRm_nn : ∀ m x, 0 ≤ R_m m x := fun m x ↦ mul_nonneg hM (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _))
  have hRm_int : ∀ m, Integrable (R_m m) μ := fun m ↦ (integrable_finset_sum' Finset.univ fun j _ ↦
    (integrable_abs_partialDeriv_sub_rpow (zero_lt_one.trans (hp j))
      (z m) u).const_mul _).const_mul M
  have hRm_tend : Tendsto (fun m ↦ ∫ x, R_m m x ∂μ) atTop (𝓝 0) := by
    have hsum_t : Tendsto (fun m ↦ M * ∑ j : Fin N, (2 : ℝ) ^ (p j) *
        ∫ x, |D (z m) j x - D u j x| ^ (p j) ∂μ) atTop (𝓝 0) := by
      convert ((tendsto_finset_sum' Finset.univ fun j _ ↦
        (hdz_Lp j).const_mul ((2 : ℝ) ^ (p j))).const_mul M); simp
    refine hsum_t.congr fun m ↦ ?_; dsimp only [R_m]
    rw [integral_const_mul, integral_finset_sum' Finset.univ fun j _ ↦
      (integrable_abs_partialDeriv_sub_rpow (zero_lt_one.trans (hp j)) (z m) u).const_mul _]
    refine congrArg (M * ·) (Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm)
  have hBm_ae : ∀ᵐ x ∂μ, Tendsto (fun m ↦ B_m m x) atTop (𝓝 (B₀ x)) := by
    filter_upwards [hz_ae, ae_all_iff.mpr hdz_ae] with x hxv hxd
    have hlim_raw : Tendsto (fun m ↦ B x (V (z m) x) (fun j ↦ D (z m) j x)) atTop (𝓝 (B₀ x)) :=
      ((hB_cont x).tendsto _).comp (Tendsto.prodMk_nhds hxv (tendsto_pi_nhds.mpr hxd))
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim_raw 1 zero_lt_one
    obtain ⟨m₁, hm₁⟩ := exists_nat_ge (|B₀ x| + 1)
    refine hlim_raw.congr' (eventually_atTop.mpr ⟨max M₀ m₁, fun m hm ↦ ?_⟩)
    have hlt1 := hM₀ m ((le_max_left _ _).trans hm)
    rw [Real.dist_eq] at hlt1
    have h1 : |B x (V (z m) x) (fun j ↦ D (z m) j x)| ≤ |B₀ x| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (B x (V (z m) x) (fun j ↦ D (z m) j x)) (B₀ x)]
    have hm1_le : (m₁ : ℝ) ≤ (σ m : ℝ) := by
      exact_mod_cast (le_max_right M₀ m₁).trans (hm.trans (hσ.id_le m))
    exact (anisoTruncFun_eq_self_of_abs_le (h1.trans (by linarith))).symm
  have hmin_tend : Tendsto (fun m ↦ ∫ x, min |B_m m x - B₀ x| (G x) ∂μ) atTop (𝓝 0) :=
    tendsto_integral_zero_of_dom (fun m ↦ (continuous_abs.comp_aestronglyMeasurable
      ((hBm_aesm m).sub hB₀_aesm)).inf hG_int.aestronglyMeasurable) hG_int
      (fun m ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (le_min (abs_nonneg _) (hG_nn x))]; exact min_le_right _ _)
      (hBm_ae.mono fun x hx ↦ by
        simpa only [sub_self, abs_zero, min_eq_left (hG_nn x)] using
          (hx.sub (tendsto_const_nhds (x := B₀ x))).abs.min (tendsto_const_nhds (x := G x)))
  refine ⟨hB₀_int, squeeze_zero (fun m ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
    (by simpa only [add_zero] using hmin_tend.add hRm_tend)⟩
  have hdom_m : ∀ᵐ x ∂μ, |B_m m x - B₀ x| ≤ min |B_m m x - B₀ x| (G x) + R_m m x :=
    (hz_inf m).mono fun x hx ↦ le_min_add_of_le_add (hRm_nn m x) (by
      have hBmx : |B_m m x| ≤ M * (1 + ∑ j : Fin N, |D (z m) j x| ^ (p j)) :=
        (abs_anisoTruncFun_le_abs (by positivity) _).trans (hB_g x _ _ hx)
      have hsum_le : ∑ j : Fin N, |D (z m) j x| ^ (p j) ≤
          (∑ j : Fin N, (2 : ℝ) ^ (p j) * |D u j x| ^ (p j)) +
            ∑ j : Fin N, (2 : ℝ) ^ (p j) * |D (z m) j x - D u j x| ^ (p j) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
          (abs_rpow_le_two_rpow_mul_add (zero_lt_one.trans (hp j)) _ _).trans_eq (add_comm _ _)
      refine (abs_sub _ _).trans ((add_le_add hBmx le_rfl).trans ?_)
      exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum_le) hM)
        le_rfl).trans_eq (by dsimp only [G, R_m]; ring))
  have hmin_int : Integrable (fun x ↦ min |B_m m x - B₀ x| (G x)) μ :=
    hG_int.mono' ((continuous_abs.comp_aestronglyMeasurable
      ((hBm_aesm m).sub hB₀_aesm)).inf hG_int.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (le_min (abs_nonneg _) (hG_nn x))]; exact min_le_right _ _)
  rw [← integral_add hmin_int (hRm_int m)]
  exact integral_mono_ae ((hBm_int m).sub hB₀_int).abs (hmin_int.add (hRm_int m)) hdom_m

end BoccardoMuratSteps

/-! ### Existence of bounded weak solutions under natural gradient growth -/

section MainExistence

/-- **Existence of bounded weak solutions for anisotropic Leray–Lions problems with natural
gradient growth.** When `2 ≤ N`, `Omega ⊆ ℝ^N` is bounded open, `∀ j, 1 < p j`, `A_j` are locally
bounded uniformly coercive Carathéodory coefficients (`α ≤ A_j(x, s) ≤ Λ(R)` for `|s| ≤ R`),
`B` is Carathéodory with natural `|ξ_j|^{p_j}` gradient growth (`|B(x, s, ξ)| ≤ M_R (1 + ∑_j
|ξ_j|^{p_j})` for `|s| ≤ R`) and sign condition `B(x, s, ξ) s ≥ 0`, and `f ∈ L^∞(Omega)`, there
exists a weak solution `u ∈ W1p0Aniso Omega p ∩ L^∞(Omega)`. -/
theorem exists_anisoLerayLionsWeakSol_naturalGrowth {N : ℕ} (hN : 2 ≤ N)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp : ∀ j, 1 < p j)
    {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {α M_f : ℝ} (hα : 0 < α) (hMf : 0 ≤ M_f)
    (hA_meas : ∀ j s, Measurable (fun x ↦ A j x s)) (hA_cont : ∀ j x, Continuous (A j x))
    (hA_bdd : ∀ R : ℝ, 0 ≤ R → ∃ Λ : ℝ, ∀ j x s, |s| ≤ R → α ≤ A j x s ∧ A j x s ≤ Λ)
    (hB_meas : ∀ s ξ, Measurable (fun x ↦ B x s ξ))
    (hB_cont : ∀ x, Continuous (fun q : ℝ × (Fin N → ℝ) ↦ B x q.1 q.2))
    (hB_growth : ∀ R : ℝ, 0 ≤ R → ∃ M_R : ℝ,
      ∀ x s ξ, |s| ≤ R → |B x s ξ| ≤ M_R * (1 + ∑ j : Fin N, |ξ j| ^ (p j)))
    (hB_sign : ∀ x s ξ, 0 ≤ B x s ξ * s) (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ M_f) :
    ∃ u : W1p0Aniso Omega p,
      IsAnisoLerayLionsWeakSol A B f u ∧
        MemLp (W1p0Aniso.value u) ∞ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hfin := isFiniteMeasure_restrict_of_isBounded hOmega
  let V := @W1p0Aniso.value N Omega p _; let D := @W1p0Aniso.partialDerivLp N Omega p _
  obtain ⟨C_inf, Λ_0, C_0, uSeq, hCinf, hΛ0_ge, hC0, hA0_meas, hA0_cont, hA0_bdd,
    hu_sol, huk_inf, hu_norm⟩ := approx_seq_uniform_bounds hN hOmega hp hα hMf hA_meas hA_cont
    hA_bdd hB_meas hB_cont hB_sign hf_meas hf_bdd
  let A_0 : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun j x s ↦ A j x (anisoTruncFun C_inf s)
  let B_k : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ := fun k x s ξ ↦
    anisoTruncFun ((k : ℝ) + 1) (B x s ξ)
  have hΛ0 : 0 ≤ Λ_0 := hα.le.trans hΛ0_ge
  have hA0_abs : ∀ j x s, |A_0 j x s| ≤ Λ_0 := fun j x s ↦
    abs_le.mpr ⟨by linarith [(hA0_bdd j x s).1], (hA0_bdd j x s).2⟩
  obtain ⟨u, ψ, hψ, hw_weak, _, hw_ae⟩ := W1p0Aniso.exists_subseq_tendsto_weak_and_value_Lp_and_ae
    hOmega hp (isBounded_iff_forall_norm_le.mpr ⟨C_0, by rintro _ ⟨k, rfl⟩; exact hu_norm k⟩)
  let w : ℕ → W1p0Aniso Omega p := fun m ↦ uSeq (ψ m)
  have hu_inf : ∀ᵐ x ∂μ, |V u x| ≤ C_inf := by
    filter_upwards [hw_ae, ae_all_iff.mpr fun m ↦ huk_inf (ψ m)] with x hlim hb
    exact le_of_tendsto ((continuous_abs.tendsto _).comp hlim) (Eventually.of_forall hb)
  have hu_top : MemLp (V u) ∞ μ := memLp_top_of_bound (Lp.aestronglyMeasurable _) C_inf
    (hu_inf.mono fun _ hx ↦ by simpa only [Real.norm_eq_abs] using hx)
  obtain ⟨M_R, hMR⟩ := hB_growth C_inf hCinf
  have hBk_bdd : ∀ k x s ξ, |B_k k x s ξ| ≤ (k : ℝ) + 1 := fun _ _ _ _ ↦
    abs_anisoTruncFun_le (by positivity) _
  have hBk_meas : ∀ k s ξ, Measurable (fun x ↦ B_k k x s ξ) := fun k s ξ ↦
    (continuous_anisoTruncFun ((k : ℝ) + 1)).measurable.comp (hB_meas s ξ)
  have hBk_cont : ∀ k x, Continuous (fun q : ℝ × (Fin N → ℝ) ↦ B_k k x q.1 q.2) :=
    fun k x ↦ (continuous_anisoTruncFun ((k : ℝ) + 1)).comp (hB_cont x)
  have hpFlux_lim := tendsto_pFlux_sub_mul_sub_zero_of_boccardoMurat hOmega hp hα hΛ0 hCinf hMf
    hA0_meas hA0_cont hA0_bdd hBk_bdd
    (fun k x s ξ hs ↦ (abs_anisoTruncFun_le_abs (by positivity) _).trans (hMR x s ξ hs))
    hBk_meas hBk_cont hf_meas hf_bdd (fun m ↦ hu_sol (ψ m)) (fun m ↦ huk_inf (ψ m)) hu_inf
    (fun m ↦ hu_norm (ψ m)) hw_weak hw_ae
  have hgrad_Lp := tendsto_integral_abs_grad_sub_rpow_zero hp (fun m ↦ hu_norm (ψ m)) hpFlux_lim
  have hgrad_inMeas : ∀ j : Fin N,
      TendstoInMeasure μ (fun m x ↦ D (w m) j x) atTop (fun x ↦ D u j x) := fun j ↦ by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := ENNReal.ofReal (p j))
      (ENNReal.ofReal_pos.mpr (zero_lt_one.trans (hp j))).ne' ?_
    have henn := ENNReal.tendsto_ofReal (tendsto_eLpNorm_toReal_zero_of_integral_abs_rpow
      (zero_lt_one.trans (hp j)) (fun m ↦ memLp_partialDeriv_sub (w m) u j) (hgrad_Lp j))
    rw [ENNReal.ofReal_zero] at henn
    exact henn.congr fun m ↦ ENNReal.ofReal_toReal (memLp_partialDeriv_sub (w m) u j).eLpNorm_ne_top
  obtain ⟨η, hη, hdz_ae⟩ := exists_common_subseq_tendsto_ae hgrad_inMeas
  let z : ℕ → W1p0Aniso Omega p := fun m ↦ w (η m)
  have hB_tend := tendsto_integral_abs_B_sub_zero hOmega hp hB_meas hB_cont hMR (hψ.comp hη)
    (fun m ↦ huk_inf (ψ (η m))) hu_inf (hw_ae.mono fun _ hx ↦ hx.comp hη.tendsto_atTop) hdz_ae
    (fun j ↦ (hgrad_Lp j).comp hη.tendsto_atTop)
  refine ⟨u, isAnisoLerayLionsWeakSol_iff.mpr fun φ hφ ↦ ?_, hu_top⟩
  set M_φ : ℝ := (eLpNormEssSup (V φ) μ).toReal
  have hφ_ae : ∀ᵐ x ∂μ, |V φ x| ≤ M_φ := abs_le_essSup_toReal_ae hφ
  have hA_lim : ∀ j : Fin N, Tendsto (fun m ↦ ∫ x in (Omega : Set _), A_0 j x (V (z m) x) *
      |D (z m) j x| ^ (p j - 2) * D (z m) j x * D φ j x) atTop (𝓝 (∫ x in (Omega : Set _),
      A j x (V u x) * |D u j x| ^ (p j - 2) * D u j x * D φ j x)) := fun j ↦ by
    have hq1 := hp j; have hqm1 : 0 < p j - 1 := sub_pos.mpr hq1
    have hdφ_lp : MemLp (fun x ↦ D φ j x)
        (ENNReal.ofReal ((p j / (p j - 1)) / ((p j / (p j - 1)) - 1))) μ := by
      rw [show (p j / (p j - 1)) / ((p j / (p j - 1)) - 1) = p j by
        have := hqm1.ne'; field_simp; ring]; exact Lp.memLp _
    have htend := PDE.tendsto_integral_inner_of_ae_of_bounded_eLpNorm (μ := μ)
      ((one_lt_div hqm1).mpr (by linarith))
      (fun m ↦ (memLp_A_pFlux (hA0_meas j) (hA0_cont j) hΛ0 (hA0_abs j) hq1 (z m) (z m)).1)
      (memLp_A_pFlux (hA0_meas j) (hA0_cont j) hΛ0 (hA0_abs j) hq1 u u).1
      (mul_nonneg hΛ0 (Real.rpow_nonneg hC0 _))
      (fun m ↦ (memLp_A_pFlux (hA0_meas j) (hA0_cont j) hΛ0 (hA0_abs j) hq1 (z m) (z m)).2.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
          ((norm_partialDerivLp_le_norm (z m) j).trans (hu_norm (ψ (η m)))) hqm1.le) hΛ0))
      ((hw_ae.and (hdz_ae j)).mono fun x ⟨hxv, hxd⟩ ↦ (((hA0_cont j x).tendsto _).comp
        (hxv.comp hη.tendsto_atTop)).mul (((continuous_pFlux hq1).tendsto _).comp hxd)) hdφ_lp
    rw [show (∫ x, ⟪A_0 j x (V u x) * pFlux (p j) (D u j x), D φ j x⟫_ℝ ∂μ) =
        ∫ x in (Omega : Set _), A j x (V u x) * |D u j x| ^ (p j - 2) * D u j x * D φ j x from
      integral_congr_ae (hu_inf.mono fun _ hx ↦ by
        simp only [RCLike.inner_apply, conj_trivial, A_0, anisoTruncFun_eq_self_of_abs_le hx, pFlux]
        ring)]
      at htend
    exact htend.congr fun m ↦ integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, pFlux]; ring)
  have hB_lim : Tendsto (fun m ↦ ∫ x in (Omega : Set _), B_k (ψ (η m)) x (V (z m) x)
      (fun j ↦ D (z m) j x) * V φ x) atTop (𝓝 (∫ x in (Omega : Set _),
      B x (V u x) (fun j ↦ D u j x) * V φ x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa only [mul_zero] using hB_tend.2.const_mul M_φ)
    have hBm_int : Integrable (fun x ↦
        B_k (ψ (η m)) x (V (z m) x) (fun j ↦ D (z m) j x) * V φ x) μ :=
      integrable_bdd_mul_value (aestronglyMeasurable_caratheodory_val_grad
        (hBk_meas _) (hBk_cont _) (Lp.aestronglyMeasurable _)
        (fun _ ↦ Lp.aestronglyMeasurable _)) (Eventually.of_forall fun x ↦ hBk_bdd _ x _ _) φ
    have hB₀_int : Integrable (fun x ↦ B x (V u x) (fun j ↦ D u j x) * V φ x) μ :=
      (hB_tend.1.bdd_mul (Lp.aestronglyMeasurable _)
        (hφ_ae.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have habs_int : Integrable (fun x ↦ M_φ * |B_k (ψ (η m)) x (V (z m) x)
        (fun j ↦ D (z m) j x) - B x (V u x) (fun j ↦ D u j x)|) μ :=
      ((((integrable_const ((ψ (η m) : ℝ) + 1)).mono'
          (aestronglyMeasurable_caratheodory_val_grad (hBk_meas _) (hBk_cont _)
            (Lp.aestronglyMeasurable _) (fun _ ↦ Lp.aestronglyMeasurable _))
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]; exact hBk_bdd _ x _ _)).sub hB_tend.1).abs).const_mul M_φ
    rw [← integral_sub hBm_int hB₀_int]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
      (hBm_int.sub hB₀_int).norm habs_int (hφ_ae.mono fun x hx ↦ ?_)).trans_eq
      (integral_const_mul _ _))
    dsimp only; rw [Real.norm_eq_abs, Pi.sub_apply, ← sub_mul, _root_.abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hev_eq : ∀ m, (∑ j : Fin N, ∫ x in (Omega : Set _), A_0 j x (V (z m) x) *
        |D (z m) j x| ^ (p j - 2) * D (z m) j x * D φ j x) + (∫ x in (Omega : Set _),
        B_k (ψ (η m)) x (V (z m) x) (fun j ↦ D (z m) j x) * V φ x) =
      ∫ x in (Omega : Set _), f x * V φ x := fun m ↦
    isAnisoLerayLionsWeakSol_iff.mp (hu_sol (ψ (η m))) φ hφ
  exact tendsto_nhds_unique ((tendsto_finset_sum' Finset.univ fun j _ ↦ hA_lim j).add hB_lim)
    (tendsto_const_nhds.congr fun m ↦ (hev_eq m).symm)

/-- **Nonnegativity principle for essentially bounded weak solutions with locally bounded
coefficients.** If `u ∈ W1p0Aniso Omega p ∩ L^∞(Omega)` solves the weak problem with locally
bounded uniformly coercive Carathéodory coefficients `A_j`, sign-preserving `B(x, s, ξ) s ≥ 0`,
and nonnegative forcing `f ≥ 0` a.e. in `Omega`, then `u ≥ 0` a.e. in `Omega`. -/
theorem IsAnisoLerayLionsWeakSol.ae_nonneg_of_locallyBounded {N : ℕ} [NeZero N]
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {A : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {B : EuclideanSpace ℝ (Fin N) → ℝ → (Fin N → ℝ) → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1p0Aniso Omega p}
    (hsol : IsAnisoLerayLionsWeakSol A B f u)
    (hu_top : MemLp (W1p0Aniso.value u) ∞
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    {α : ℝ} (hα : 0 < α)
    (hA_meas : ∀ j s, Measurable (fun x ↦ A j x s)) (hA_cont : ∀ j x, Continuous (A j x))
    (hA_bdd : ∀ R : ℝ, 0 ≤ R → ∃ Λ : ℝ, ∀ j x s, |s| ≤ R → α ≤ A j x s ∧ A j x s ≤ Λ)
    (hB : ∀ x s ξ, 0 ≤ B x s ξ * s)
    (hf : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ f x) :
    ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ W1p0Aniso.value u x := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let R : ℝ := (eLpNormEssSup (W1p0Aniso.value u) μ).toReal
  obtain ⟨Λ, hΛ⟩ := hA_bdd R ENNReal.toReal_nonneg
  let A' : Fin N → EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun j x s ↦ A j x (anisoTruncFun R s)
  have hsol' : IsAnisoLerayLionsWeakSol A' B f u := by
    rw [isAnisoLerayLionsWeakSol_iff] at hsol ⊢
    intro φ hφ; rw [← hsol φ hφ]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
    filter_upwards [abs_le_essSup_toReal_ae hu_top] with x hx
    dsimp only [A']; rw [anisoTruncFun_eq_self_of_abs_le hx]
  exact hsol'.ae_nonneg hα (fun j s ↦ hA_meas j (anisoTruncFun R s))
    (fun j x ↦ (hA_cont j x).comp (continuous_anisoTruncFun R))
    (fun j x s ↦ hΛ j x (anisoTruncFun R s) (abs_anisoTruncFun_le ENNReal.toReal_nonneg s)) hB hf

end MainExistence
end AnisotropicSobolev
end
