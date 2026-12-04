/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PorousMedium.GrowingWeak
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace
import PaperLib.Analysis.PDE.PorousMedium.CutoffConvergence
import PaperLib.Analysis.PDE.PorousMedium.FarFieldDecay
import PaperLib.Analysis.PDE.PorousMedium.LInfSmoothing
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Bénilan–Crandall–Pierre Well-Posedness, Smoothing, and Cutoff Convergence

Canonical pillar module for Bénilan–Crandall–Pierre (BCP) growing Cauchy theory and
compactly-constant cutoff approximation for the slow-diffusion porous medium equation
`u_t = Δ(u^m)` (`m > 1`) on `ℝ^d`, together with standard-Lean-axioms proofs of the degenerate
quadratic blowup barrier, `PorousMedium.bcp_linfty_smoothing` (via `LInfSmoothing`), domain
predicates, base cases, sharpness counterexamples, and `@[megatheorem_corollary]` consequences
of `PorousMedium.bcp_cauchy_wellPosedness` (including `pme_compactly_constant_cauchy_decay` via
`FarFieldDecay` and `pme_cutoff_local_c2_convergence` via `CutoffConvergence`).

## Main declarations

- Standard Lean axioms declarations: quadratic blowup barrier & sharpness
  (`quadraticBlowupRate`, `quadraticLowerBarrier`, `quadraticLowerBarrier_satisfies_pde`,
  `isWeakDensitySolOn_quadraticLowerBarrier`, `isBCPSolutionOn_quadraticLowerBarrier`,
  `not_isClassicalPressureSolOn_quadraticLowerBarrier`,
  `not_isDistributionalLaplacianLowerBound_zero_neg_one`, `not_isWeakDensitySolOn_time`);
  local `L^∞` smoothing `bcp_linfty_smoothing`; domain predicates, base cases, and sharpness
  counterexamples (`IsConstantOutsideBall`, `IsClassicalBCPSolOn`, `HasGradHessBoundOn`,
  `HasFarFieldPressureDecay`, `IsCompactCutoffApprox`, `TendstoSpatialC2At`,
  `pme_compactly_constant_cauchy_decay_const_base`,
  `not_pme_compactly_constant_cauchy_decay_of_superquadratic`,
  `pme_cutoff_local_c2_convergence_const_base`,
  `not_pme_cutoff_local_c2_convergence_of_zero_cutoff`).
- `megatheorem` pillar: `PorousMedium.bcp_cauchy_wellPosedness`.
- `@[megatheorem_corollary]` consequences of `bcp_cauchy_wellPosedness`: `bcpExistenceConst`,
  `bcpExistenceConst_pos`, `exists_bcp_solution_of_inBCPClass`, `bcp_ae_comparison`,
  `bcp_ae_uniqueness`, `bcp_continuous_comparison`, `bcp_pressure_comparison`,
  `bcp_quadraticLowerBarrier_le`, `bcp_coercive_quadratic_lower_bound`,
  `exists_bcp_classical_pressure_solution`, `pme_compactly_constant_cauchy_decay`,
  `pme_cutoff_local_c2_convergence`.

## References

- P. Bénilan, M. G. Crandall, M. Pierre, *Solutions of the porous medium equation in ℝ^N under
  optimal conditions on initial values*, Indiana Univ. Math. J. 33 (1984), no. 1, 51–87.
- M. Pierre, *Uniqueness of the solutions of u_t - Δφ(u) = 0 with initial datum a measure*,
  Nonlinear Anal. 6 (1982), 175–187, DOI: 10.1016/0362-546X(82)90086-4.
- E. DiBenedetto, A. Friedman, *Regularity of solutions of nonlinear degenerate parabolic systems*,
  J. Reine Angew. Math. 349 (1984), 83–128, DOI: 10.1515/crll.1984.349.83; *Hölder estimates for
  nonlinear degenerate parabolic systems*, ibid. 357 (1985), 1–22, DOI: 10.1515/crll.1985.357.1.
- O. A. Ladyženskaja, V. A. Solonnikov, N. N. Ural'ceva, *Linear and Quasi-linear Equations of
  Parabolic Type*, Transl. Math. Monogr. 23, AMS, 1968, DOI: 10.1090/mmono/023.
- J. L. Vázquez, *The Porous Medium Equation*, Oxford Math. Monogr., Oxford Univ. Press, 2007,
  DOI: 10.1093/acprof:oso/9780198569039.001.0001.
-/

@[expose] public section

open Filter Laplacian MeasureTheory Metric Real Set
open TauCeti.PDE (hessianMatrix hessianMatrix_def hessianMatrix_apply hessianMatrix_const
  hessianMatrix_add hessianMatrix_smul hessianMatrix_neg hessianMatrix_isSymm
  sum_diag_hessianMatrix_eq_laplacian trace_hessianMatrix_eq_laplacian)
open scoped ContDiff Distributions ENNReal Matrix NNReal Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Degenerate Quadratic Blowup Barrier (under standard Lean axioms)-/

section QuadraticBarrier

/-- Quadratic blowup rate `b = 2 d + 4 / (m - 1)` for radially symmetric quadratic porous-medium
pressures. -/
def quadraticBlowupRate (d : ℕ) (m : ℝ) : ℝ := 2 * (d : ℝ) + 4 / (m - 1)

theorem quadraticBlowupRate_def (d : ℕ) (m : ℝ) :
    quadraticBlowupRate d m = 2 * (d : ℝ) + 4 / (m - 1) := rfl

/-- Positivity of `quadraticBlowupRate` for `m > 1`. -/
theorem quadraticBlowupRate_pos (d : ℕ) {m : ℝ} (hm : 1 < m) :
    0 < quadraticBlowupRate d m := by
  rw [quadraticBlowupRate_def]
  have : 0 < 4 / (m - 1) := div_pos (by norm_num) (sub_pos.mpr hm)
  positivity

/-- Degenerate quadratic pressure profile `w(x, t) = ‖x‖² / (C - (2 d + 4 / (m - 1)) t)`
(vanishing at `x = 0`). -/
def quadraticLowerBarrier (d : ℕ) (m C : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ‖x‖ ^ 2 / (C - quadraticBlowupRate d m * t)

theorem quadraticLowerBarrier_def (d : ℕ) (m C : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    quadraticLowerBarrier d m C x t = ‖x‖ ^ 2 / (C - quadraticBlowupRate d m * t) := rfl

@[simp]
theorem quadraticLowerBarrier_zero_left (d : ℕ) (m C t : ℝ) :
    quadraticLowerBarrier d m C 0 t = 0 := by simp [quadraticLowerBarrier_def]

@[simp]
theorem quadraticLowerBarrier_zero_right (d : ℕ) (m C : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    quadraticLowerBarrier d m C x 0 = ‖x‖ ^ 2 / C := by simp [quadraticLowerBarrier_def]

/-- The quadratic pressure profile `w(x, t) = ‖x‖² / (C - b t)` satisfies the porous-medium
pressure PDE `w_t = w Δ w + (1 / (m - 1)) |∇ w|²` for all `x ∈ ℝ^d` and `b t < C` (`m > 1`). -/
theorem quadraticLowerBarrier_satisfies_pde {d : ℕ} {m C t : ℝ} (x : EuclideanSpace ℝ (Fin d))
    (hm : 1 < m) (ht : quadraticBlowupRate d m * t < C) :
    deriv (fun s ↦ quadraticLowerBarrier d m C x s) t =
      quadraticLowerBarrier d m C x t *
        Laplacian.laplacian (fun y ↦ quadraticLowerBarrier d m C y t) x +
        (1 / (m - 1)) * gradNormSq (fun y ↦ quadraticLowerBarrier d m C y t) x := by
  let β := quadraticBlowupRate d m
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  let D : ℝ → ℝ := fun s ↦ C - β * s
  have hDt : 0 < D t := sub_pos.mpr ht
  have hD' : HasDerivAt D (-β) t := by
    have h : HasDerivAt (fun s ↦ C - β * s) (0 - β * 1) t :=
      (hasDerivAt_const t C).sub ((hasDerivAt_id t).const_mul β)
    exact h.congr_deriv (by ring)
  have hdt : deriv (fun s ↦ quadraticLowerBarrier d m C x s) t =
      β * ‖x‖ ^ 2 / (D t) ^ 2 := by
    have hinv : HasDerivAt (fun s ↦ (D s)⁻¹) (-((D t) ^ 2)⁻¹ * -β) t :=
      (hasDerivAt_inv hDt.ne').comp t hD'
    have hmul := hinv.const_mul (‖x‖ ^ 2)
    have heq : (fun s ↦ quadraticLowerBarrier d m C x s) = fun s ↦ ‖x‖ ^ 2 * (D s)⁻¹ := by
      ext s; rw [quadraticLowerBarrier_def, div_eq_mul_inv]
    rw [heq]
    exact (hmul.congr_deriv (by field_simp [hDt.ne'])).deriv
  have hfun_x : (fun y ↦ quadraticLowerBarrier d m C y t) =
      fun y ↦ (1 / D t) * ‖y - 0‖ ^ 2 := by
    ext y; rw [quadraticLowerBarrier_def]; dsimp only [D]; rw [sub_zero, one_div_mul_eq_div]
  have hlap :
      Laplacian.laplacian (fun y ↦ quadraticLowerBarrier d m C y t) x =
        2 * (d : ℝ) * (1 / D t) := by
    rw [hfun_x, ← sum_diag_hessianMatrix_eq_laplacian,
      show (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / D t) * ‖y - 0‖ ^ 2) =
        (1 / D t) • fun y ↦ ‖y - 0‖ ^ 2 from rfl,
      hessianMatrix_smul, hessianMatrix_norm_sub_sq, smul_smul]
    simp [Matrix.smul_apply, Finset.sum_const]
    ring
  have hgrad : gradNormSq (fun y ↦ quadraticLowerBarrier d m C y t) x =
      4 * (1 / D t) ^ 2 * ‖x‖ ^ 2 := by
    rw [hfun_x, gradNormSq_def]
    have hdiff_sq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - 0‖ ^ 2) x :=
      (((contDiff_id.sub contDiff_const).norm_sq ℝ).of_le le_top).differentiable one_ne_zero x
    have hp : ∀ i : Fin d,
        pDeriv i (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / D t) * ‖y - 0‖ ^ 2) x =
          2 * (1 / D t) * x.ofLp i := fun i ↦ by
      rw [pDeriv_const_mul i (1 / D t) hdiff_sq, pDeriv_norm_sub_sq]
      simp; ring
    simp_rw [hp]
    have hsq : ∑ i : Fin d, (2 * (1 / D t) * x.ofLp i) ^ 2 =
        4 * (1 / D t) ^ 2 * ∑ i : Fin d, (x.ofLp i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsq, EuclideanSpace.norm_sq_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hdt, hlap, hgrad, quadraticLowerBarrier_def]
  change β * ‖x‖ ^ 2 / (D t) ^ 2 =
    ‖x‖ ^ 2 / D t * (2 * (d : ℝ) * (1 / D t)) + 1 / (m - 1) * (4 * (1 / D t) ^ 2 * ‖x‖ ^ 2)
  dsimp only [β]
  rw [quadraticBlowupRate_def]
  field_simp [hm1.ne', hDt.ne']

/-- **Sharpness of strict positivity in `IsClassicalPressureSolOn`**: because
`quadraticLowerBarrier d m C 0 0 = 0`, the degenerate quadratic profile is **not** a strictly
positive classical pressure solution on `[0, T)` (`T > 0`), motivating weak/BCP comparison. -/
theorem not_isClassicalPressureSolOn_quadraticLowerBarrier {d : ℕ} {m C T : ℝ} (hT : 0 < T) :
    ¬ IsClassicalPressureSolOn d m T (quadraticLowerBarrier d m C) := by
  rintro ⟨_, hpos, _⟩
  have h0 := hpos 0 0 ⟨le_rfl, hT⟩
  simp [quadraticLowerBarrier_def] at h0

private lemma laplacian_norm_rpow_zero_of_two_lt {d : ℕ} {p : ℝ} (hp : 2 < p) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ p) 0 = 0 := by
  have hnorm_p_cd2 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) :=
    TauCeti.contDiff_norm_rpow_of_lt (k := 2) (by exact_mod_cast hp)
  have hcont_lap : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ p) x) :=
    hnorm_p_cd2.continuous_laplacian
  by_cases hd0 : d = 0
  · subst hd0
    have hconst : (fun y : EuclideanSpace ℝ (Fin 0) ↦ ‖y‖ ^ p) = fun _ ↦ 0 := by
      ext y; simp [Subsingleton.elim y 0, Real.zero_rpow (by linarith : p ≠ 0)]
    rw [hconst, ← sum_diag_hessianMatrix_eq_laplacian]; simp
  · have _ : NeZero d := ⟨hd0⟩
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    have he_ne : e ≠ 0 := by
      intro h; have := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp 0) h; simp [e] at this
    have hinv_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • e) atTop (𝓝 0) := by
      simpa using hinv_zero.smul_const e
    have hlim1 := (hcont_lap.tendsto 0).comp hseq
    have hlim2 : Tendsto (fun n : ℕ ↦
        Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ p)
          (((n : ℝ) + 1)⁻¹ • e)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦
          Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ p)
            (((n : ℝ) + 1)⁻¹ • e)) =
          fun n : ℕ ↦ p * (p + (d : ℝ) - 2) * (((n : ℝ) + 1)⁻¹) ^ (p - 2) := by
        ext n
        have hpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        have hne : ((n : ℝ) + 1)⁻¹ • e ≠ 0 := smul_ne_zero hpos.ne' he_ne
        have hnorm_e : ‖e‖ = 1 := by simp [e]
        rw [TauCeti.laplacian_norm_rpow_of_ne p hne, finrank_euclideanSpace_fin,
          norm_smul, Real.norm_of_nonneg hpos.le, hnorm_e, mul_one]
      rw [heq]
      have hexp_pos : 0 < p - 2 := sub_pos.mpr hp
      have hrpow0 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ (p - 2)) atTop (𝓝 0) := by
        have h0 : (0 : ℝ) ^ (p - 2) = 0 := Real.zero_rpow hexp_pos.ne'
        rw [← h0]
        exact (Real.continuousAt_rpow_const 0 (p - 2) (Or.inr hexp_pos.le)).tendsto.comp
          hinv_zero
      simpa using hrpow0.const_mul (p * (p + (d : ℝ) - 2))
    exact tendsto_nhds_unique hlim1 hlim2

private lemma quadraticLowerBarrier_density_hasDerivAt {d : ℕ} {m C T : ℝ}
    (hm : 1 < m) (hCT : quadraticBlowupRate d m * T ≤ C)
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    let β := quadraticBlowupRate d m
    HasDerivAt (fun s ↦ scaledDensity m (quadraticLowerBarrier d m C x s))
      ((β / (m - 1)) * m ^ (-(1 / (m - 1))) * (C - β * t) ^ (-(m / (m - 1))) *
        ‖x‖ ^ (2 / (m - 1))) t := by
  let β := quadraticBlowupRate d m
  have hβ_pos : 0 < β := quadraticBlowupRate_pos d hm
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  let D : ℝ → ℝ := fun s ↦ C - β * s
  have hD_pos : ∀ s ∈ Set.Ioo 0 T, 0 < D s := fun s hs ↦ by
    dsimp [D]; linarith [mul_lt_mul_of_pos_left hs.2 hβ_pos]
  have hu_eq : ∀ s ∈ Set.Ioo 0 T,
      scaledDensity m (quadraticLowerBarrier d m C x s) =
        (m * D s) ^ (-(1 / (m - 1))) * ‖x‖ ^ (2 / (m - 1)) := fun s hs ↦ by
    have hDs := hD_pos s hs
    rw [show scaledDensity m (quadraticLowerBarrier d m C x s) =
        (quadraticLowerBarrier d m C x s / m) ^ (1 / (m - 1)) from rfl,
      quadraticLowerBarrier_def, div_div, div_eq_mul_inv,
      Real.mul_rpow (sq_nonneg ‖x‖) (inv_nonneg.mpr (mul_pos hDs hm0).le),
      ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x),
      Real.inv_rpow (mul_pos hDs hm0).le, ← Real.rpow_neg (mul_pos hDs hm0).le,
      mul_comm (D s) m, mul_comm]
    congr 2; ring
  have hDt := hD_pos t ht
  have hD_deriv : HasDerivAt D (-β) t := by
    have h : HasDerivAt (fun s ↦ C - β * s) (0 - β * 1) t :=
      (hasDerivAt_const t C).sub ((hasDerivAt_id t).const_mul β)
    exact h.congr_deriv (by ring)
  have hmD_deriv : HasDerivAt (fun s ↦ m * D s) (m * (-β)) t := hD_deriv.const_mul m
  have hrpow_deriv := hmD_deriv.rpow_const (p := -(1 / (m - 1))) (Or.inl (mul_pos hm0 hDt).ne')
  have hmul_deriv := hrpow_deriv.mul_const (‖x‖ ^ (2 / (m - 1)))
  have hev : (fun s ↦ (m * D s) ^ (-(1 / (m - 1))) * ‖x‖ ^ (2 / (m - 1))) =ᶠ[𝓝 t]
      fun s ↦ scaledDensity m (quadraticLowerBarrier d m C x s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hu_eq s hs).symm
  refine (hmul_deriv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hexp : -(1 / (m - 1)) - 1 = -(m / (m - 1)) := by field_simp [hm1.ne']; ring
  have hm_combine : m ^ (-(m / (m - 1))) * m = m ^ (-(1 / (m - 1))) := by
    calc m ^ (-(m / (m - 1))) * m
        = m ^ (-(m / (m - 1))) * m ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = m ^ (-(m / (m - 1)) + 1) := (Real.rpow_add hm0 _ _).symm
      _ = m ^ (-(1 / (m - 1))) := by congr 1; field_simp [hm1.ne']; ring
  rw [hexp, Real.mul_rpow hm0.le hDt.le]
  calc m * -β * -(1 / (m - 1)) * (m ^ (-(m / (m - 1))) * D t ^ (-(m / (m - 1)))) *
        ‖x‖ ^ (2 / (m - 1))
      = (β / (m - 1)) * (m ^ (-(m / (m - 1))) * m) * D t ^ (-(m / (m - 1))) *
          ‖x‖ ^ (2 / (m - 1)) := by ring
    _ = (β / (m - 1)) * m ^ (-(1 / (m - 1))) * D t ^ (-(m / (m - 1))) *
          ‖x‖ ^ (2 / (m - 1)) := by rw [hm_combine]

private lemma quadraticLowerBarrier_density_pde {d : ℕ} {m C T : ℝ}
    (hm : 1 < m) (hCT : quadraticBlowupRate d m * T ≤ C)
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    deriv (fun s ↦ scaledDensity m (quadraticLowerBarrier d m C x s)) t =
      Laplacian.laplacian
        (fun y ↦ (scaledDensity m (quadraticLowerBarrier d m C y t)) ^ m) x := by
  let β := quadraticBlowupRate d m
  have hβ_pos : 0 < β := quadraticBlowupRate_pos d hm
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  let p : ℝ := 2 * m / (m - 1)
  have hp_gt2 : (2 : ℝ) < p := by
    have heq : p = 2 + 2 / (m - 1) := by dsimp [p]; field_simp [hm1.ne']; ring
    rw [heq]; linarith [div_pos two_pos hm1]
  have hp_sub2 : p - 2 = 2 / (m - 1) := by dsimp [p]; field_simp [hm1.ne']; ring
  have hDt : 0 < C - β * t := by dsimp [β]; linarith [mul_lt_mul_of_pos_left ht.2 hβ_pos]
  have hpow_eq : ∀ y,
      (scaledDensity m (quadraticLowerBarrier d m C y t)) ^ m =
        (m * (C - β * t)) ^ (-(m / (m - 1))) * ‖y‖ ^ p := fun y ↦ by
    rw [show scaledDensity m (quadraticLowerBarrier d m C y t) =
        (quadraticLowerBarrier d m C y t / m) ^ (1 / (m - 1)) from rfl,
      quadraticLowerBarrier_def, div_div, div_eq_mul_inv,
      Real.mul_rpow (sq_nonneg ‖y‖) (inv_nonneg.mpr (mul_pos hDt hm0).le),
      ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y),
      Real.inv_rpow (mul_pos hDt hm0).le, ← Real.rpow_neg (mul_pos hDt hm0).le,
      Real.mul_rpow (Real.rpow_nonneg (norm_nonneg y) _)
        (Real.rpow_nonneg (mul_pos hDt hm0).le _),
      ← Real.rpow_mul (norm_nonneg y), ← Real.rpow_mul (mul_pos hDt hm0).le,
      mul_comm (C - β * t) m, mul_comm]
    congr 2 <;> [ring; (dsimp only [p]; ring)]
  rw [(quadraticLowerBarrier_density_hasDerivAt hm hCT ht).deriv]
  have hfun : (fun y ↦ (scaledDensity m (quadraticLowerBarrier d m C y t)) ^ m) =
      (m * (C - β * t)) ^ (-(m / (m - 1))) •
        fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ p := by
    ext y; simp [hpow_eq y]
  have hlap_smul : Laplacian.laplacian
      (fun y ↦ (scaledDensity m (quadraticLowerBarrier d m C y t)) ^ m) x =
      (m * (C - β * t)) ^ (-(m / (m - 1))) *
        Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ p) x := by
    rw [hfun, ← sum_diag_hessianMatrix_eq_laplacian, hessianMatrix_smul]
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [sum_diag_hessianMatrix_eq_laplacian]
  rw [hlap_smul]
  by_cases hx0 : x = 0
  · subst hx0
    rw [laplacian_norm_rpow_zero_of_two_lt hp_gt2, mul_zero, norm_zero,
      Real.zero_rpow (div_pos two_pos hm1).ne', mul_zero]
  · rw [TauCeti.laplacian_norm_rpow_of_ne p hx0, finrank_euclideanSpace_fin, hp_sub2,
      Real.mul_rpow hm0.le hDt.le]
    have hm_combine : m ^ (-(m / (m - 1))) * m = m ^ (-(1 / (m - 1))) := by
      calc m ^ (-(m / (m - 1))) * m
          = m ^ (-(m / (m - 1))) * m ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = m ^ (-(m / (m - 1)) + 1) := (Real.rpow_add hm0 _ _).symm
        _ = m ^ (-(1 / (m - 1))) := by congr 1; field_simp [hm1.ne']; ring
    have hcoeff : p * (p + (d : ℝ) - 2) = (β / (m - 1)) * m := by
      dsimp only [p, β]; rw [quadraticBlowupRate_def]; field_simp [hm1.ne']; ring
    calc (β / (m - 1)) * m ^ (-(1 / (m - 1))) * (C - β * t) ^ (-(m / (m - 1))) *
          ‖x‖ ^ (2 / (m - 1))
        = (β / (m - 1)) * (m ^ (-(m / (m - 1))) * m) * (C - β * t) ^ (-(m / (m - 1))) *
            ‖x‖ ^ (2 / (m - 1)) := by rw [hm_combine]
      _ = m ^ (-(m / (m - 1))) * (C - β * t) ^ (-(m / (m - 1))) *
            ((β / (m - 1) * m) * ‖x‖ ^ (2 / (m - 1))) := by ring
      _ = m ^ (-(m / (m - 1))) * (C - β * t) ^ (-(m / (m - 1))) *
            (p * (p + (d : ℝ) - 2) * ‖x‖ ^ (2 / (m - 1))) := by rw [hcoeff]

/-- Despite vanishing at `x = 0`, the recovered density `u_w(x, t) = scaledDensity m (w(x, t))` of
`quadraticLowerBarrier` has `u_w^m ∝ ‖x‖^(2 m / (m - 1))` with `2 m / (m - 1) > 2`, hence `u_w^m`
is globally `C²` on all of `ℝ^d` (including `x = 0`) and satisfies `IsWeakDensitySolOn d m T u_w`
under standard Lean axioms whenever `quadraticBlowupRate d m * T ≤ C` (`1 < m`). -/
theorem isWeakDensitySolOn_quadraticLowerBarrier {d : ℕ} {m C T : ℝ}
    (hm : 1 < m) (hCT : quadraticBlowupRate d m * T ≤ C) :
    IsWeakDensitySolOn d m T (fun x t ↦ scaledDensity m (quadraticLowerBarrier d m C x t)) := by
  let β := quadraticBlowupRate d m
  have hβ_pos : 0 < β := quadraticBlowupRate_pos d hm
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  let p : ℝ := 2 * m / (m - 1)
  have hp_gt2 : (2 : ℝ) < p := by
    have heq : p = 2 + 2 / (m - 1) := by dsimp [p]; field_simp [hm1.ne']; ring
    rw [heq]; linarith [div_pos two_pos hm1]
  let u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
    fun x t ↦ scaledDensity m (quadraticLowerBarrier d m C x t)
  let D : ℝ → ℝ := fun s ↦ C - β * s
  have hD_pos : ∀ t ∈ Set.Ioo 0 T, 0 < D t := fun t ht ↦ by
    dsimp [D]; linarith [mul_lt_mul_of_pos_left ht.2 hβ_pos]
  have hnorm_p_cd2 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) :=
    TauCeti.contDiff_norm_rpow_of_lt (k := 2) (by exact_mod_cast hp_gt2)
  have hpow_cd2 : ∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (fun y ↦ (u y t) ^ m) := by
    intro t ht
    have hDt := hD_pos t ht
    have hfun : (fun y ↦ (u y t) ^ m) = fun y ↦ (m * D t) ^ (-(m / (m - 1))) * ‖y‖ ^ p := by
      ext y
      rw [show u y t = (quadraticLowerBarrier d m C y t / m) ^ (1 / (m - 1)) from rfl,
        quadraticLowerBarrier_def, div_div, div_eq_mul_inv,
        Real.mul_rpow (sq_nonneg ‖y‖) (inv_nonneg.mpr (mul_pos hDt hm0).le),
        ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y),
        Real.inv_rpow (mul_pos hDt hm0).le, ← Real.rpow_neg (mul_pos hDt hm0).le,
        Real.mul_rpow (Real.rpow_nonneg (norm_nonneg y) _)
          (Real.rpow_nonneg (mul_pos hDt hm0).le _),
        ← Real.rpow_mul (norm_nonneg y), ← Real.rpow_mul (mul_pos hDt hm0).le,
        mul_comm (D t) m, mul_comm]
      congr 2 <;> [ring; (dsimp only [p]; ring)]
    rw [hfun]
    exact contDiff_const.mul hnorm_p_cd2
  have hD_only_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ D q.2)
      (Set.univ ×ˢ Set.Ioo 0 T) :=
    (continuous_const.sub
      (continuous_const.mul (continuous_snd (X := EuclideanSpace ℝ (Fin d)) (Y := ℝ)))).continuousOn
  have hD_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ m * D q.2)
      (Set.univ ×ˢ Set.Ioo 0 T) :=
    continuousOn_const.mul hD_only_cont
  have hnorm_cont : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖q.1‖ ^ (2 / (m - 1))) :=
    (continuous_fst (X := EuclideanSpace ℝ (Fin d)) (Y := ℝ)).norm.rpow_const fun _ ↦
      Or.inr (div_nonneg zero_le_two hm1.le)
  have hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ioo 0 T) := by
    have hbase : ContinuousOn
        (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (m * D q.2) ^ (-(1 / (m - 1))) * ‖q.1‖ ^ (2 / (m - 1)))
        (Set.univ ×ˢ Set.Ioo 0 T) :=
      (hD_cont.rpow_const fun q hq ↦ Or.inl (mul_pos hm0 (hD_pos q.2 hq.2)).ne').mul
        hnorm_cont.continuousOn
    refine hbase.congr fun q hq ↦ ?_
    have hDq := hD_pos q.2 hq.2
    rw [show Function.uncurry u q =
        (quadraticLowerBarrier d m C q.1 q.2 / m) ^ (1 / (m - 1)) from rfl,
      quadraticLowerBarrier_def, div_div, div_eq_mul_inv,
      Real.mul_rpow (sq_nonneg ‖q.1‖) (inv_nonneg.mpr (mul_pos hDq hm0).le),
      ← Real.rpow_natCast ‖q.1‖ 2, ← Real.rpow_mul (norm_nonneg q.1),
      Real.inv_rpow (mul_pos hDq hm0).le, ← Real.rpow_neg (mul_pos hDq hm0).le,
      mul_comm (D q.2) m, mul_comm]
    congr 2; ring
  have hupow_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (u q.1 q.2) ^ m)
      (Set.univ ×ˢ Set.Ioo 0 T) :=
    hu_cont.rpow_const fun _ _ ↦ Or.inr hm0.le
  have hdt_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ deriv (fun s ↦ u q.1 s) q.2)
      (Set.univ ×ˢ Set.Ioo 0 T) := by
    have hbase : ContinuousOn
        (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (β / (m - 1)) * m ^ (-(1 / (m - 1))) * (D q.2) ^ (-(m / (m - 1))) *
            ‖q.1‖ ^ (2 / (m - 1)))
        (Set.univ ×ˢ Set.Ioo 0 T) :=
      (continuousOn_const.mul
        (hD_only_cont.rpow_const fun q hq ↦ Or.inl (hD_pos q.2 hq.2).ne')).mul
        hnorm_cont.continuousOn
    exact hbase.congr fun q hq ↦ (quadraticLowerBarrier_density_hasDerivAt hm hCT hq.2).deriv
  exact isWeakDensitySolOn_of_pointwise_pde hu_cont hupow_cont
    (fun x t ht ↦ (quadraticLowerBarrier_density_hasDerivAt hm hCT ht).differentiableAt)
    hdt_cont hpow_cd2 fun x t ht ↦ quadraticLowerBarrier_density_pde hm hCT ht

/-- **Exact standard Lean axioms BCP solution theorem for the degenerate quadratic blowup profile**:
for any `m > 1` and `C` with `quadraticBlowupRate d m * T ≤ C`, the density
`u_w(x, t) = scaledDensity m (quadraticLowerBarrier d m C x t)` is a genuine BCP solution on
`[0, T)` starting at `u_w(·, 0) = scaledDensity m (‖x‖² / C)`. -/
theorem isBCPSolutionOn_quadraticLowerBarrier {d : ℕ} {m C T : ℝ}
    (hm : 1 < m) (hCT : quadraticBlowupRate d m * T ≤ C) :
    IsBCPSolutionOn d m T
      (fun x t ↦ scaledDensity m (quadraticLowerBarrier d m C x t))
      (fun x ↦ scaledDensity m (quadraticLowerBarrier d m C x 0)) := by
  set β := quadraticBlowupRate d m
  have hβ_pos : 0 < β := quadraticBlowupRate_pos d hm
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  let w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := quadraticLowerBarrier d m C
  let u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ scaledDensity m (w x t)
  have hden_pos : ∀ t ∈ Set.Ico 0 T, 0 < C - β * t := fun t ht ↦ by
    have hlt : β * t < β * T := mul_lt_mul_of_pos_left ht.2 hβ_pos
    linarith
  have hw_nonneg : ∀ x, ∀ t ∈ Set.Ico 0 T, 0 ≤ w x t := fun x t ht ↦
    div_nonneg (sq_nonneg ‖x‖) (hden_pos t ht).le
  have hnum_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖p.1‖ ^ 2) :=
    (continuous_fst (X := EuclideanSpace ℝ (Fin d)) (Y := ℝ)).norm.pow 2
  have hden_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ C - β * p.2) :=
    continuous_const.sub
      (continuous_const.mul (continuous_snd (X := EuclideanSpace ℝ (Fin d)) (Y := ℝ)))
  have hw_cont : ContinuousOn (Function.uncurry w) (Set.univ ×ˢ Set.Ico 0 T) :=
    hnum_cont.continuousOn.div hden_cont.continuousOn fun p hp ↦ (hden_pos p.2 hp.2).ne'
  have hu_cont : ContinuousOn (Function.uncurry u) (Set.univ ×ˢ Set.Ico 0 T) :=
    (hw_cont.div_const m).rpow_const fun _ _ ↦ Or.inr (one_div_nonneg.mpr hm1.le)
  have hu_slice_cont : ∀ t ∈ Set.Ico 0 T, Continuous (fun x ↦ u x t) := fun t _ ↦
    (((continuous_norm (E := EuclideanSpace ℝ (Fin d)).pow 2).div_const (C - β * t)).div_const
      m).rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hm1.le)
  refine ⟨fun x t ht ↦ scaledDensity_nonneg hm (hw_nonneg x t ht),
    fun t ht ↦ (hu_slice_cont t ht).locallyIntegrable,
    fun R _ t₀ ht₀ ↦ tendsto_setLIntegral_closedBall_of_continuousOn hu_cont ht₀,
    fun τ hτ ↦ ?_,
    fun R hR t₁ t₂ ht₁ _ ht₂ ↦ ?_,
    isWeakDensitySolOn_quadraticLowerBarrier hm hCT,
    Filter.EventuallyEq.rfl⟩
  · have hden_τ : 0 < C - β * τ := hden_pos τ hτ
    let C_τ : ℝ := 1 / (C - β * τ)
    have hC_τ_pos : 0 < C_τ := one_div_pos.mpr hden_τ
    refine ⟨1, le_rfl, ENNReal.ofReal ((2 * C_τ / m) ^ (1 / (m - 1)) *
        ((Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1))), ENNReal.ofReal_lt_top,
      fun t ht ↦ bcpNorm_le_of_pressure_quadratic_growth hm hC_τ_pos.le
        (fun x ↦ hw_nonneg x t ⟨ht.1, lt_of_le_of_lt ht.2 hτ.2⟩) fun x ↦ ?_⟩
    have hden_le : C - β * τ ≤ C - β * t := by linarith [mul_le_mul_of_nonneg_left ht.2 hβ_pos.le]
    calc w x t = ‖x‖ ^ 2 / (C - β * t) := rfl
      _ ≤ ‖x‖ ^ 2 / (C - β * τ) := div_le_div_of_nonneg_left (sq_nonneg ‖x‖) hden_τ hden_le
      _ = C_τ * ‖x‖ ^ 2 := by dsimp [C_τ]; ring
      _ ≤ C_τ * (‖x‖ ^ 2 + 1) := mul_le_mul_of_nonneg_left (by linarith) hC_τ_pos.le
  · have hden_t₂ : 0 < C - β * t₂ := hden_pos t₂ ⟨by linarith, ht₂⟩
    refine ⟨scaledDensity m (R ^ 2 / (C - β * t₂)), scaledDensity_nonneg hm (by positivity),
      fun x hx t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := by linarith [ht₁, ht.1]
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx2 : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
    have hden_t : 0 < C - β * t := hden_pos t ⟨ht0, lt_of_le_of_lt ht.2 ht₂⟩
    have hden_le : C - β * t₂ ≤ C - β * t := by linarith [mul_le_mul_of_nonneg_left ht.2 hβ_pos.le]
    have hw_le : w x t ≤ R ^ 2 / (C - β * t₂) :=
      (div_le_div_of_nonneg_right hx2 hden_t.le).trans
        (div_le_div_of_nonneg_left (sq_nonneg R) hden_t₂ hden_le)
    exact (scaledDensity_le_scaledDensity hm (hw_nonneg x t ⟨ht0, lt_of_le_of_lt ht.2 ht₂⟩)
      (by positivity)).mpr hw_le

/-- **Sharpness of `0 ≤ C` in `IsDistributionalLaplacianLowerBound`**: for `m > 1`, the zero
density `u ≡ 0` fails `IsDistributionalLaplacianLowerBound d m (-1) 0`. -/
theorem not_isDistributionalLaplacianLowerBound_zero_neg_one {d : ℕ} {m : ℝ}
    (hm : 1 < m) :
    ¬ IsDistributionalLaplacianLowerBound d m (-1) (fun _ : EuclideanSpace ℝ (Fin d) ↦ 0) := by
  rintro ⟨_, htest⟩
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.smoothTransition (1 - ‖x‖ ^ 2)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.norm_sq ℝ))
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    have hgt1 : 1 < ‖x‖ := not_le.mp hgt
    exact hx (Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg x]))
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun _ ↦ Real.smoothTransition.nonneg _
  have hφ0 : 0 < φ 0 := by simp [φ]
  have hint_pos : 0 < ∫ x, φ x :=
    integral_pos_of_integrable_nonneg_ne_zero hφ_cd.continuous
      (hφ_cd.continuous.integrable_of_hasCompactSupport hφ_supp) hφ_nonneg (ne_of_gt hφ0)
  have hineq := htest φ hφ_cd hφ_supp hφ_nonneg
  have hrhs :
      (∫ x : EuclideanSpace ℝ (Fin d), (0 : ℝ) ^ (m - 1) * Laplacian.laplacian φ x) = 0 := by
    simp [Real.zero_rpow (sub_pos.mpr hm).ne']
  have hlhs : (-∫ x : EuclideanSpace ℝ (Fin d), (-1 : ℝ) * φ x) = ∫ x, φ x := by
    simp_rw [neg_one_mul]
    rw [integral_neg, neg_neg]
  rw [hrhs, hlhs] at hineq
  linarith

private lemma smoothTimeBump_tsupport_subset_Icc {T : ℝ} (hT : 0 < T) :
    let χ : ℝ → ℝ := fun t ↦ Real.smoothTransition (1 - ((t - T / 2) / (T / 4)) ^ 2)
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Set.Icc (T / 4) (3 * T / 4) := by
  intro χ
  have hr₀ : 0 < T / 4 := by linarith
  have hχ_cd : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (((contDiff_id.sub contDiff_const).div_const (T / 4)).pow 2))
  have hχ_supp_sub : Function.support χ ⊆ Set.Icc (T / 4) (3 * T / 4) := by
    intro t ht
    rw [Function.mem_support] at ht
    have hsq_lt : ((t - T / 2) / (T / 4)) ^ 2 < 1 := by
      by_contra hge
      have hge1 : 1 ≤ ((t - T / 2) / (T / 4)) ^ 2 := not_lt.mp hge
      exact ht (Real.smoothTransition.zero_of_nonpos (by linarith))
    have habs : |t - T / 2| < T / 4 := by
      have h1 : |(t - T / 2) / (T / 4)| < 1 := by
        by_contra hge
        have hge1 : 1 ≤ |(t - T / 2) / (T / 4)| := not_lt.mp hge
        have hsq_ge : 1 ≤ ((t - T / 2) / (T / 4)) ^ 2 := by rw [← sq_abs]; nlinarith
        linarith
      rwa [abs_div, abs_of_pos hr₀, div_lt_iff₀ hr₀, one_mul] at h1
    rw [abs_lt] at habs
    exact ⟨by linarith, by linarith⟩
  exact ⟨hχ_cd, HasCompactSupport.of_support_subset_isCompact isCompact_Icc hχ_supp_sub,
    closure_minimal hχ_supp_sub isCompact_Icc.isClosed⟩

private lemma smoothTimeBump_integral_mul_deriv_neg {T : ℝ} (hT : 0 < T) :
    let χ : ℝ → ℝ := fun t ↦ Real.smoothTransition (1 - ((t - T / 2) / (T / 4)) ^ 2)
    ∫ t : ℝ, t * deriv χ t < 0 := by
  intro χ
  obtain ⟨hχ_cd, hχ_supp, hχ_tsupp_sub⟩ := smoothTimeBump_tsupport_subset_Icc hT
  have hout : ∀ t ∉ Set.Icc (0 : ℝ) T, χ t = 0 ∧ deriv χ t = 0 := fun t ht ↦ by
    have hnot : t ∉ tsupport χ := fun hm ↦
      ht ⟨by linarith [(hχ_tsupp_sub hm).1], by linarith [(hχ_tsupp_sub hm).2]⟩
    exact ⟨image_eq_zero_of_notMem_tsupport hnot,
      by simp [(notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq]⟩
  have h1 : ∫ t : ℝ, t * deriv χ t = ∫ t in (0 : ℝ)..T, t * deriv χ t := by
    rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) fun t ht ↦ by
      simp [(hout t ht).2]).symm
  have h2 : ∫ t : ℝ, χ t = ∫ t in (0 : ℝ)..T, χ t := by
    rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
      fun t ht ↦ (hout t ht).1).symm
  have hχ0 : χ 0 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
    linarith [(hχ_tsupp_sub hm).1]
  have hχT : χ T = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
    linarith [(hχ_tsupp_sub hm).2]
  have hχ_deriv_cont : Continuous (deriv χ) :=
    (hχ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).continuous_deriv le_rfl
  have hftc : ∫ t in (0 : ℝ)..T, (1 * χ t + t * deriv χ t) = T * χ T - 0 * χ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ t * χ t)
      (fun t _ ↦ (hasDerivAt_id t).mul (hχ_cd.differentiable (by simp) t).hasDerivAt)
      (((continuous_const.mul hχ_cd.continuous).add
        (continuous_id.mul hχ_deriv_cont)).intervalIntegrable 0 T)
  rw [hχ0, hχT, mul_zero, mul_zero, sub_zero] at hftc
  have hadd := intervalIntegral.integral_add
    (f := fun t ↦ 1 * χ t) (g := fun t ↦ t * deriv χ t)
    ((continuous_const.mul hχ_cd.continuous).intervalIntegrable (μ := volume) 0 T)
    ((continuous_id.mul hχ_deriv_cont).intervalIntegrable (μ := volume) 0 T)
  rw [hftc] at hadd
  simp only [one_mul] at hadd
  have hibp_t : ∫ t : ℝ, t * deriv χ t = -∫ t : ℝ, χ t := by rw [h1, h2]; linarith
  have hχ_t₀ : χ (T / 2) ≠ 0 := by
    change Real.smoothTransition (1 - ((T / 2 - T / 2) / (T / 4)) ^ 2) ≠ 0
    simp [Real.smoothTransition.one_of_one_le]
  have hχ_pos : 0 < ∫ t : ℝ, χ t :=
    integral_pos_of_integrable_nonneg_ne_zero hχ_cd.continuous
      (hχ_cd.continuous.integrable_of_hasCompactSupport hχ_supp)
      (fun _ ↦ Real.smoothTransition.nonneg _) hχ_t₀
  linarith

/-- **Non-triviality of `IsWeakDensitySolOn`**: for `m > 1` and `T > 0`, the spatially constant,
linearly growing profile `u(x, t) = t` has `u_t = 1 ≠ 0 = Δ(u^m)` and therefore fails
`IsWeakDensitySolOn d m T`. -/
theorem not_isWeakDensitySolOn_time {d : ℕ} {m T : ℝ} (hm : 1 < m) (hT : 0 < T) :
    ¬ IsWeakDensitySolOn d m T (fun _ : EuclideanSpace ℝ (Fin d) ↦ fun t : ℝ ↦ t) := by
  have hm0 : 0 ≤ m := by linarith
  rintro ⟨_, _, hweak⟩
  let η : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.smoothTransition (1 - ‖x‖ ^ 2)
  let χ : ℝ → ℝ := fun t ↦ Real.smoothTransition (1 - ((t - T / 2) / (T / 4)) ^ 2)
  let φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ η x * χ t
  have hη_cd : ContDiff ℝ ∞ η :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.norm_sq ℝ))
  obtain ⟨hχ_cd, _, hχ_tsupp_sub⟩ := smoothTimeBump_tsupport_subset_Icc hT
  have hφ_cd : ContDiff ℝ ∞ (Function.uncurry φ) :=
    (hη_cd.comp (contDiff_fst (E := EuclideanSpace ℝ (Fin d)) (F := ℝ))).mul
      (hχ_cd.comp (contDiff_snd (E := EuclideanSpace ℝ (Fin d)) (F := ℝ)))
  have hη_supp_sub : Function.support η ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    have hgt1 : 1 < ‖x‖ := not_le.mp hgt
    exact hx (Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg x]))
  have hsupp_sub : Function.support (Function.uncurry φ) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ Set.Icc (T / 4) (3 * T / 4) := by
    intro p hp
    rw [Function.mem_support] at hp
    have hη_ne : p.1 ∈ Function.support η := fun h0 ↦ hp (by change η p.1 * χ p.2 = 0; simp [h0])
    have hχ_ne : p.2 ∈ Function.support χ := fun h0 ↦ hp (by change η p.1 * χ p.2 = 0; simp [h0])
    exact ⟨hη_supp_sub hη_ne, subset_tsupport χ hχ_ne |> hχ_tsupp_sub⟩
  have hK_comp : IsCompact
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ Set.Icc (T / 4) (3 * T / 4)) :=
    (isCompact_closedBall 0 1).prod isCompact_Icc
  have htsupp_sub : tsupport (Function.uncurry φ) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ Set.Icc (T / 4) (3 * T / 4) :=
    closure_minimal hsupp_sub hK_comp.isClosed
  have hφ_supp : HasCompactSupport (Function.uncurry φ) :=
    HasCompactSupport.of_support_subset_isCompact hK_comp hsupp_sub
  have hφ_Ioo : tsupport (Function.uncurry φ) ⊆ Set.univ ×ˢ Set.Ioo 0 T :=
    htsupp_sub.trans fun p hp ↦ ⟨trivial, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hη_supp : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) hη_supp_sub
  let U : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Set.univ ×ˢ Set.Ioo 0 T
  have hrhs0 : (∫ p : EuclideanSpace ℝ (Fin d) × ℝ in U,
      p.2 ^ m * Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin d) ↦ φ y p.2) p.1) = 0 := by
    have hzero_compl : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ, p ∉ U →
        p.2 ^ m * Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin d) ↦ φ y p.2) p.1 = 0 :=
      fun p hp ↦ by
        have hpK : p ∉ tsupport (Function.uncurry φ) := fun hm ↦ hp (hφ_Ioo hm)
        have hcont_y : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ (y, p.2)) :=
          (continuous_id (X := EuclideanSpace ℝ (Fin d))).prodMk (continuous_const (y := p.2))
        have hev : (fun y : EuclideanSpace ℝ (Fin d) ↦ φ y p.2) =ᶠ[𝓝 p.1] fun _ ↦ 0 := by
          filter_upwards [hcont_y.continuousAt.preimage_mem_nhds
            (notMem_tsupport_iff_eventuallyEq.mp hpK)] with y hy
          exact hy
        have hlap0 : Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin d) ↦ φ y p.2) p.1 = 0 := by
          rw [← sum_diag_hessianMatrix_eq_laplacian, hessianMatrix_congr_of_eventuallyEq hev]
          change ∑ i, hessianMatrix (fun _ ↦ (0 : ℝ)) p.1 i i = 0; simp
        rw [hlap0, mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) hzero_compl]
    have hlap_split : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
        p.2 ^ m * Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin d) ↦ φ y p.2) p.1 =
          Laplacian.laplacian η p.1 * (p.2 ^ m * χ p.2) := fun p ↦ by
      have hsmul : (fun y : EuclideanSpace ℝ (Fin d) ↦ φ y p.2) = χ p.2 • η := by
        ext y; simp [φ, mul_comm]
      have hlap_φ : Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin d) ↦ φ y p.2) p.1 =
          χ p.2 * Laplacian.laplacian η p.1 := by
        rw [hsmul, ← sum_diag_hessianMatrix_eq_laplacian, hessianMatrix_smul]
        simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [sum_diag_hessianMatrix_eq_laplacian]
      rw [hlap_φ]; ring
    simp_rw [hlap_split]
    rw [Measure.volume_eq_prod,
      integral_prod_mul (μ := volume) (ν := volume)
        (fun x : EuclideanSpace ℝ (Fin d) ↦ Laplacian.laplacian η x)
        (fun t : ℝ ↦ t ^ m * χ t),
      TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport (hη_cd.of_le (by simp)) hη_supp,
      zero_mul]
  have hlhs_neg : (∫ p : EuclideanSpace ℝ (Fin d) × ℝ in U,
      p.2 * deriv (fun s ↦ φ p.1 s) p.2) < 0 := by
    have hzero_compl : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ, p ∉ U →
        p.2 * deriv (fun s ↦ φ p.1 s) p.2 = 0 := fun p hp ↦ by
      have hpK : p ∉ tsupport (Function.uncurry φ) := fun hm ↦ hp (hφ_Ioo hm)
      have hcont_s : Continuous (fun s : ℝ ↦ (p.1, s)) :=
        (continuous_const (y := p.1)).prodMk (continuous_id (X := ℝ))
      have hev : (fun s ↦ φ p.1 s) =ᶠ[𝓝 p.2] 0 := by
        filter_upwards [hcont_s.continuousAt.preimage_mem_nhds
          (notMem_tsupport_iff_eventuallyEq.mp hpK)] with s hs
        exact hs
      simp [hev.deriv_eq]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) hzero_compl]
    have hderiv_split : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
        p.2 * deriv (fun s ↦ φ p.1 s) p.2 = η p.1 * (p.2 * deriv χ p.2) := fun p ↦ by
      have hd : deriv (fun s ↦ η p.1 * χ s) p.2 = η p.1 * deriv χ p.2 :=
        deriv_const_mul (η p.1) (hχ_cd.differentiable (by simp) p.2)
      dsimp only [φ]; rw [hd]; ring
    simp_rw [hderiv_split]
    rw [Measure.volume_eq_prod,
      integral_prod_mul (μ := volume) (ν := volume) η (fun t : ℝ ↦ t * deriv χ t)]
    have hη0 : η 0 ≠ 0 := by
      change Real.smoothTransition (1 - ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2) ≠ 0
      simp [Real.smoothTransition.one_of_one_le]
    have hη_pos : 0 < ∫ x, η x :=
      integral_pos_of_integrable_nonneg_ne_zero hη_cd.continuous
        (hη_cd.continuous.integrable_of_hasCompactSupport hη_supp)
        (fun _ ↦ Real.smoothTransition.nonneg _) hη0
    exact mul_neg_of_pos_of_neg hη_pos (smoothTimeBump_integral_mul_deriv_neg hT)
  have heq := hweak φ hφ_cd hφ_supp hφ_Ioo
  change (∫ p : EuclideanSpace ℝ (Fin d) × ℝ in U, p.2 * deriv (fun s ↦ φ p.1 s) p.2) =
    -∫ p : EuclideanSpace ℝ (Fin d) × ℝ in U,
      p.2 ^ m * Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin d) ↦ φ y p.2) p.1 at heq
  rw [hrhs0, neg_zero] at heq
  linarith

end QuadraticBarrier

/-! ### 2. Exterior Constancy, Classical-BCP Solutions, Bounds, Cutoffs, and Spatial C² Limits -/

section DomainPredicates

/-- A scalar field `f : ℝ^d → ℝ` agrees identically with `c` outside `closedBall 0 R₀`. -/
def IsConstantOutsideBall {d : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ x, R₀ < ‖x‖ → f x = c

theorem isConstantOutsideBall_def {d : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsConstantOutsideBall c f = (∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ x, R₀ < ‖x‖ → f x = c) := rfl

@[simp, grind =]
theorem isConstantOutsideBall_iff {d : ℕ} {c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsConstantOutsideBall c f ↔ ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ x, R₀ < ‖x‖ → f x = c := Iff.rfl

/-- Every constant function equals its constant value outside `closedBall 0 0`. -/
theorem isConstantOutsideBall_const (d : ℕ) (c : ℝ) :
    IsConstantOutsideBall c (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) :=
  ⟨0, le_rfl, fun _ _ ↦ rfl⟩

/-- Shifting an exterior-constant function by `ε` shifts its exterior constant value. -/
theorem isConstantOutsideBall_add_const {d : ℕ} {c ε : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsConstantOutsideBall c f) :
    IsConstantOutsideBall (c + ε) (fun x ↦ f x + ε) := by
  obtain ⟨R₀, hR₀, h⟩ := hf
  exact ⟨R₀, hR₀, fun x hx ↦ by dsimp only; rw [h x hx]⟩

/-- Every compactly supported function on `ℝ^d` vanishes outside some closed ball at `0`. -/
theorem isConstantOutsideBall_of_hasCompactSupport {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasCompactSupport f) : IsConstantOutsideBall 0 f := by
  obtain ⟨R, hR⟩ := hf.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right R 0, fun x hx ↦ ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  linarith [le_max_left R 0]

/-- Combined smooth positive classical pressure and BCP Cauchy solution property on `[0, T)`. -/
def IsClassicalBCPSolOn (d : ℕ) (m T : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  IsClassicalPressureSolOn d m T v ∧
    IsBCPSolutionOn d m T (fun x t ↦ scaledDensity m (v x t)) (fun x ↦ scaledDensity m (v x 0))

theorem isClassicalBCPSolOn_def (d : ℕ) (m T : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsClassicalBCPSolOn d m T v =
      (IsClassicalPressureSolOn d m T v ∧
        IsBCPSolutionOn d m T (fun x t ↦ scaledDensity m (v x t))
          (fun x ↦ scaledDensity m (v x 0))) := rfl

@[simp, grind =]
theorem isClassicalBCPSolOn_iff {d : ℕ} {m T : ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    IsClassicalBCPSolOn d m T v ↔
      IsClassicalPressureSolOn d m T v ∧
        IsBCPSolutionOn d m T (fun x t ↦ scaledDensity m (v x t))
          (fun x ↦ scaledDensity m (v x 0)) := Iff.rfl

/-- Restriction of `IsClassicalBCPSolOn` to a subhorizon `T' ≤ T`. -/
theorem IsClassicalBCPSolOn.mono {d : ℕ} {m T T' : ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv : IsClassicalBCPSolOn d m T v) (hT : T' ≤ T) : IsClassicalBCPSolOn d m T' v :=
  ⟨hv.1.mono hT, hv.2.mono hT⟩

/-- Time-shift invariance of `IsClassicalBCPSolOn` on `[0, T - s)`. -/
theorem IsClassicalBCPSolOn.timeShift {d : ℕ} {m T s : ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hs : s ∈ Set.Ico 0 T) (hv : IsClassicalBCPSolOn d m T v) :
    IsClassicalBCPSolOn d m (T - s) (fun x t ↦ v x (s + t)) :=
  ⟨hv.1.timeShift hs, by simpa [add_zero] using hv.2.timeShift hs⟩

/-- Constant positive pressures `v ≡ c > 0` satisfy `IsClassicalBCPSolOn d m T`. -/
theorem isClassicalBCPSolOn_const {d : ℕ} {m T c : ℝ} (hm : 1 < m) (hc : 0 < c) :
    IsClassicalBCPSolOn d m T (fun _ _ ↦ c) :=
  ⟨⟨contDiffOn_const, fun _ _ _ ↦ hc, fun _ _ _ ↦ by
      rw [deriv_const, ← sum_diag_hessianMatrix_eq_laplacian, hessianMatrix_const]
      simp [gradNormSq_const]⟩,
    isBCPSolutionOn_const hm (scaledDensity_nonneg hm hc.le)⟩

/-- Classical positive pressure solutions with locally uniform quadratic growth satisfy
`IsClassicalBCPSolOn` under standard Lean axioms. -/
theorem IsClassicalPressureSolOn.isClassicalBCPSolOn_of_quadratic_growth {d : ℕ} {m T : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hm : 1 < m)
    (hv : IsClassicalPressureSolOn d m T v)
    (hgrowth : ∀ τ ∈ Set.Ico 0 T, ∃ C ≥ 0, ∀ t ∈ Set.Icc 0 τ, ∀ x, v x t ≤ C * (‖x‖ ^ 2 + 1)) :
    IsClassicalBCPSolOn d m T v :=
  ⟨hv, hv.isBCPSolutionOn_of_quadratic_growth hm hgrowth⟩

/-- Uniform gradient-ratio bound `gradNormSq ≤ A * v` and Hessian Frobenius bound `hessFrobSq ≤ B`
on `ℝ^d × [0, τ]`. -/
def HasGradHessBoundOn {d : ℕ} (τ A B : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 τ, ∀ x,
    gradNormSq (fun y ↦ v y t) x ≤ A * v x t ∧ hessFrobSq (fun y ↦ v y t) x ≤ B

theorem hasGradHessBoundOn_def {d : ℕ} (τ A B : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    HasGradHessBoundOn τ A B v =
      (∀ t ∈ Set.Icc 0 τ, ∀ x,
        gradNormSq (fun y ↦ v y t) x ≤ A * v x t ∧ hessFrobSq (fun y ↦ v y t) x ≤ B) := rfl

@[simp, grind =]
theorem hasGradHessBoundOn_iff {d : ℕ} {τ A B : ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    HasGradHessBoundOn τ A B v ↔
      ∀ t ∈ Set.Icc 0 τ, ∀ x,
        gradNormSq (fun y ↦ v y t) x ≤ A * v x t ∧ hessFrobSq (fun y ↦ v y t) x ≤ B := Iff.rfl

/-- Restriction of `HasGradHessBoundOn` to a shorter time interval `[0, τ']`. -/
theorem HasGradHessBoundOn.mono {d : ℕ} {τ τ' A B : ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv : HasGradHessBoundOn τ A B v) (hτ : τ' ≤ τ) : HasGradHessBoundOn τ' A B v :=
  fun t ht x ↦ hv t ⟨ht.1, ht.2.trans hτ⟩ x

/-- Every constant nonnegative profile obeys `HasGradHessBoundOn τ A B` whenever `0 ≤ A, B`. -/
theorem hasGradHessBoundOn_const {d : ℕ} {τ A B c : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c) :
    HasGradHessBoundOn τ A B (fun _ : EuclideanSpace ℝ (Fin d) ↦ fun _ : ℝ ↦ c) :=
  fun _ _ _ ↦ ⟨by rw [gradNormSq_const]; exact mul_nonneg hA hc,
    by rw [hessFrobSq_const]; exact hB⟩

/-- Uniform spatial far-field decay of `gradNormSq` relative to `v` and of `hessFrobSq` on
compact time intervals `[0, τ]`. -/
def HasFarFieldPressureDecay {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ τ > 0, ∀ δ > 0, ∃ R ≥ 0, ∀ t ∈ Set.Icc 0 τ, ∀ x, R < ‖x‖ →
    gradNormSq (fun y ↦ v y t) x < δ * v x t ∧ hessFrobSq (fun y ↦ v y t) x < δ

theorem hasFarFieldPressureDecay_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    HasFarFieldPressureDecay v =
      (∀ τ > 0, ∀ δ > 0, ∃ R ≥ 0, ∀ t ∈ Set.Icc 0 τ, ∀ x, R < ‖x‖ →
        gradNormSq (fun y ↦ v y t) x < δ * v x t ∧ hessFrobSq (fun y ↦ v y t) x < δ) := rfl

@[simp, grind =]
theorem hasFarFieldPressureDecay_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    HasFarFieldPressureDecay v ↔
      ∀ τ > 0, ∀ δ > 0, ∃ R ≥ 0, ∀ t ∈ Set.Icc 0 τ, ∀ x, R < ‖x‖ →
        gradNormSq (fun y ↦ v y t) x < δ * v x t ∧ hessFrobSq (fun y ↦ v y t) x < δ := Iff.rfl

/-- Every constant positive profile satisfies `HasFarFieldPressureDecay`. -/
theorem hasFarFieldPressureDecay_const (d : ℕ) {c : ℝ} (hc : 0 < c) :
    HasFarFieldPressureDecay (fun _ : EuclideanSpace ℝ (Fin d) ↦ fun _ : ℝ ↦ c) :=
  fun _ _ δ hδ ↦ ⟨0, le_rfl, fun _ _ _ _ ↦
    ⟨by rw [gradNormSq_const]; exact mul_pos hδ hc, by rw [hessFrobSq_const]; exact hδ⟩⟩

/-- Any profile agreeing with a positive constant `c > 0` outside a compact ball on each `[0, τ]`
satisfies `HasFarFieldPressureDecay`. -/
theorem hasFarFieldPressureDecay_of_eventually_const {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv : ∀ τ > 0, ∃ c > 0, ∃ R ≥ 0, ∀ t ∈ Set.Icc 0 τ, ∀ x, R < ‖x‖ → v x t = c) :
    HasFarFieldPressureDecay v := by
  intro τ hτ δ hδ
  obtain ⟨c, hc, R, hR, hconst⟩ := hv τ hτ
  refine ⟨R + 1, by linarith, fun t ht x hx ↦ ?_⟩
  have hev : (fun y ↦ v y t) =ᶠ[𝓝 x] fun _ ↦ c := by
    filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
    have hnorm : R < ‖y‖ := by
      have htri : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
      have hdist : ‖x - y‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
      linarith
    exact hconst t ht y hnorm
  have hval : v x t = c := hconst t ht x (by linarith)
  refine ⟨?_, ?_⟩
  · rw [gradNormSq_congr_of_eventuallyEq hev, gradNormSq_const, hval]
    exact mul_pos hδ hc
  · rw [hessFrobSq_def, hessianMatrix_congr_of_eventuallyEq hev]
    simpa [hessFrobSq_def, hessFrobSq_const] using hδ

/-- Compact cutoff approximation predicate: `0 ≤ vCut ≤ v₀`, agreement with `v₀` on
`closedBall 0 n`, and vanishing outside some closed ball around `0`. -/
def IsCompactCutoffApprox {d : ℕ} (n : ℕ) (v₀ vCut : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x, 0 ≤ vCut x) ∧ (∀ x, vCut x ≤ v₀ x) ∧
    (∀ x, ‖x‖ ≤ (n : ℝ) → vCut x = v₀ x) ∧ IsConstantOutsideBall 0 vCut

theorem isCompactCutoffApprox_def {d : ℕ} (n : ℕ) (v₀ vCut : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCompactCutoffApprox n v₀ vCut =
      ((∀ x, 0 ≤ vCut x) ∧ (∀ x, vCut x ≤ v₀ x) ∧
        (∀ x, ‖x‖ ≤ (n : ℝ) → vCut x = v₀ x) ∧ IsConstantOutsideBall 0 vCut) := rfl

@[simp, grind =]
theorem isCompactCutoffApprox_iff {d : ℕ} {n : ℕ} {v₀ vCut : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsCompactCutoffApprox n v₀ vCut ↔
      (∀ x, 0 ≤ vCut x) ∧ (∀ x, vCut x ≤ v₀ x) ∧
        (∀ x, ‖x‖ ≤ (n : ℝ) → vCut x = v₀ x) ∧ IsConstantOutsideBall 0 vCut := Iff.rfl

/-- Zero cutoff approximation for the zero profile. -/
theorem isCompactCutoffApprox_zero (d n : ℕ) :
    IsCompactCutoffApprox n (fun _ : EuclideanSpace ℝ (Fin d) ↦ 0) (fun _ ↦ 0) :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ rfl, isConstantOutsideBall_const d 0⟩

/-- Multiplying a nonnegative profile by a `[0, 1]` bump equal to `1` on `closedBall 0 n` and
vanishing outside a ball yields an `IsCompactCutoffApprox`. -/
theorem isCompactCutoffApprox_of_mul_cutoff {d : ℕ} (n : ℕ)
    {v₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hv₀ : ∀ x, 0 ≤ v₀ x)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (hφ_in : ∀ x, ‖x‖ ≤ (n : ℝ) → φ x = 1)
    (hφ_out : IsConstantOutsideBall 0 φ) :
    IsCompactCutoffApprox n v₀ (fun x ↦ v₀ x * φ x) := by
  refine ⟨fun x ↦ mul_nonneg (hv₀ x) (hφ0 x),
    fun x ↦ mul_le_of_le_one_right (hv₀ x) (hφ1 x),
    fun x hx ↦ by dsimp only; rw [hφ_in x hx, mul_one], ?_⟩
  obtain ⟨R₀, hR₀, hout⟩ := hφ_out
  exact ⟨R₀, hR₀, fun x hx ↦ by dsimp only; rw [hout x hx, mul_zero]⟩

private lemma smoothTransition_cutoff_props (d n : ℕ) :
    let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ Real.smoothTransition ((n : ℝ) ^ 2 + 1 - ‖x‖ ^ 2)
    ContDiff ℝ ∞ φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧
      (∀ x, ‖x‖ ≤ (n : ℝ) → φ x = 1) ∧ IsConstantOutsideBall 0 φ := by
  intro φ
  refine ⟨Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.norm_sq ℝ)),
    fun _ ↦ Real.smoothTransition.nonneg _, fun _ ↦ Real.smoothTransition.le_one _,
    fun x hx ↦ Real.smoothTransition.one_of_one_le (by
      have hsq : ‖x‖ ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith [norm_nonneg x]
      linarith),
    ⟨Real.sqrt ((n : ℝ) ^ 2 + 1), Real.sqrt_nonneg _, fun x hx ↦
      Real.smoothTransition.zero_of_nonpos (by
        have hlt : Real.sqrt ((n : ℝ) ^ 2 + 1) ^ 2 < ‖x‖ ^ 2 := by
          nlinarith [Real.sqrt_nonneg ((n : ℝ) ^ 2 + 1), norm_nonneg x]
        rw [Real.sq_sqrt (by positivity)] at hlt
        linarith)⟩⟩

/-- Every nonnegative `v₀ : ℝ^d → ℝ` admits a compact cutoff approximation. -/
theorem exists_isCompactCutoffApprox (d n : ℕ) {v₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv₀ : ∀ x, 0 ≤ v₀ x) :
    ∃ vCut : EuclideanSpace ℝ (Fin d) → ℝ, IsCompactCutoffApprox n v₀ vCut := by
  obtain ⟨_, h0, h1, hin, hout⟩ := smoothTransition_cutoff_props d n
  exact ⟨_, isCompactCutoffApprox_of_mul_cutoff n hv₀ h0 h1 hin hout⟩

/-- Every smooth nonnegative `v₀ ∈ C^∞(ℝ^d)` admits a smooth compact cutoff approximation. -/
theorem exists_contDiff_isCompactCutoffApprox (d n : ℕ) {v₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcd : ContDiff ℝ ∞ v₀) (hv₀ : ∀ x, 0 ≤ v₀ x) :
    ∃ vCut : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ vCut ∧ IsCompactCutoffApprox n v₀ vCut := by
  obtain ⟨hφ, h0, h1, hin, hout⟩ := smoothTransition_cutoff_props d n
  exact ⟨_, hcd.mul hφ, isCompactCutoffApprox_of_mul_cutoff n hv₀ h0 h1 hin hout⟩

/-- Pointwise spatial `C²` convergence of `fSeq` along filter `l` to `f` at `x`: values,
coordinate partial derivatives `pDeriv i`, and Hessian entries `hessianMatrix · i j` converge. -/
def TendstoSpatialC2At {d : ℕ} {ι : Type*} (l : Filter ι)
    (fSeq : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  Tendsto (fun k ↦ fSeq k x) l (𝓝 (f x)) ∧
    (∀ i : Fin d, Tendsto (fun k ↦ pDeriv i (fSeq k) x) l (𝓝 (pDeriv i f x))) ∧
    (∀ i j : Fin d,
      Tendsto (fun k ↦ hessianMatrix (fSeq k) x i j) l (𝓝 (hessianMatrix f x i j)))

theorem tendstoSpatialC2At_def {d : ℕ} {ι : Type*} (l : Filter ι)
    (fSeq : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    TendstoSpatialC2At l fSeq f x =
      (Tendsto (fun k ↦ fSeq k x) l (𝓝 (f x)) ∧
        (∀ i : Fin d, Tendsto (fun k ↦ pDeriv i (fSeq k) x) l (𝓝 (pDeriv i f x))) ∧
        (∀ i j : Fin d,
          Tendsto (fun k ↦ hessianMatrix (fSeq k) x i j) l (𝓝 (hessianMatrix f x i j)))) := rfl

@[simp, grind =]
theorem tendstoSpatialC2At_iff {d : ℕ} {ι : Type*} {l : Filter ι}
    {fSeq : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    TendstoSpatialC2At l fSeq f x ↔
      Tendsto (fun k ↦ fSeq k x) l (𝓝 (f x)) ∧
        (∀ i : Fin d, Tendsto (fun k ↦ pDeriv i (fSeq k) x) l (𝓝 (pDeriv i f x))) ∧
        (∀ i j : Fin d,
          Tendsto (fun k ↦ hessianMatrix (fSeq k) x i j) l (𝓝 (hessianMatrix f x i j))) :=
  Iff.rfl

/-- Constant-sequence pointwise spatial `C²` convergence. -/
theorem tendstoSpatialC2At_const {d : ℕ} {ι : Type*} (l : Filter ι)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    TendstoSpatialC2At l (fun _ ↦ f) f x :=
  ⟨tendsto_const_nhds, fun _ ↦ tendsto_const_nhds, fun _ _ ↦ tendsto_const_nhds⟩

/-- Vertical shifts by `c k → 0` converge in `TendstoSpatialC2At` to `f`. -/
theorem tendstoSpatialC2At_const_add {d : ℕ} {ι : Type*} {l : Filter ι} {c : ι → ℝ}
    (hc : Tendsto c l (𝓝 0)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    TendstoSpatialC2At l (fun k y ↦ f y + c k) f x := by
  refine ⟨by simpa using tendsto_const_nhds.add hc, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hp : ∀ k, pDeriv i (fun y ↦ f y + c k) x = pDeriv i f x := fun k ↦ by
      simp [pDeriv_def, fderiv_add_const]
    simp_rw [hp]; exact tendsto_const_nhds
  · have hh : ∀ k, hessianMatrix (fun y ↦ f y + c k) x i j = hessianMatrix f x i j := fun k ↦ by
      have hf : fderiv ℝ (fun y ↦ f y + c k) = fderiv ℝ f := funext fun y ↦ fderiv_add_const (c k)
      simp [hessianMatrix_apply, hf]
    simp_rw [hh]; exact tendsto_const_nhds

/-- Convergence of `gradNormSq` from `TendstoSpatialC2At`. -/
theorem TendstoSpatialC2At.tendsto_gradNormSq {d : ℕ} {ι : Type*} {l : Filter ι}
    {fSeq : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h : TendstoSpatialC2At l fSeq f x) :
    Tendsto (fun k ↦ gradNormSq (fSeq k) x) l (𝓝 (gradNormSq f x)) := by
  simp_rw [gradNormSq_def]
  exact tendsto_finsetSum Finset.univ fun i _ ↦ (h.2.1 i).pow 2

/-- Convergence of `hessFrobSq` from `TendstoSpatialC2At`. -/
theorem TendstoSpatialC2At.tendsto_hessFrobSq {d : ℕ} {ι : Type*} {l : Filter ι}
    {fSeq : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h : TendstoSpatialC2At l fSeq f x) :
    Tendsto (fun k ↦ hessFrobSq (fSeq k) x) l (𝓝 (hessFrobSq f x)) := by
  simp_rw [hessFrobSq_def]
  exact tendsto_finsetSum Finset.univ fun i _ ↦
    tendsto_finsetSum Finset.univ fun j _ ↦ (h.2.2 i j).pow 2

/-- Convergence of spatial Laplacians `Δ` from `TendstoSpatialC2At`. -/
theorem TendstoSpatialC2At.tendsto_laplacian {d : ℕ} {ι : Type*} {l : Filter ι}
    {fSeq : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h : TendstoSpatialC2At l fSeq f x) :
    Tendsto (fun k ↦ Laplacian.laplacian (fSeq k) x) l (𝓝 (Laplacian.laplacian f x)) := by
  simp_rw [← sum_diag_hessianMatrix_eq_laplacian]
  exact tendsto_finsetSum Finset.univ fun i _ ↦ h.2.2 i i

end DomainPredicates

/-! ### 3. Canonical Bénilan–Crandall–Pierre Smoothing and Well-Posedness -/

/-- **Bénilan–Crandall–Pierre Local `L^∞` Estimate from `bcpNorm` under Distributional Laplacian
Lower Bound** (Bénilan–Crandall–Pierre 1984, Lemma 2.1, *Indiana Univ. Math. J.* 33, 51–87):
for `d ≥ 1` and `m > 1`, with scaling exponent `δ = d / (d (m - 1) + 2)`, there exists a positive
constant `K = K(d, m) > 0` such that for every nonnegative `u ∈ L^∞(ℝ^d)` (`MemLp u ⊤ volume`)
satisfying `Δ(u^(m - 1)) ≥ -C` in `𝒟'(ℝ^d)` (`0 < C`), and every `1 ≤ r ≤ R`:
`(‖u‖_{L^∞(B_R)})^(m - 1) / R² ≤ K (C^(δ (m - 1)) ‖u‖_r^(2 δ (m - 1) / d) + ‖u‖_r^(m - 1))`. -/
theorem bcp_linfty_smoothing
    (d : ℕ) [NeZero d] {m : ℝ} (hm : 1 < m) :
    let δ : ℝ := (d : ℝ) / ((d : ℝ) * (m - 1) + 2)
    ∃ K > 0, ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ} {C r R : ℝ},
      (∀ x, 0 ≤ u x) →
      MemLp u ⊤ volume →
      0 < C →
      IsDistributionalLaplacianLowerBound d m C u →
      1 ≤ r →
      r ≤ R →
        ((eLpNorm u ⊤ (volume.restrict (Metric.closedBall 0 R))).toReal) ^ (m - 1) / R ^ 2 ≤
          K * (C ^ (δ * (m - 1)) * (bcpNorm d m r u).toReal ^ (2 * δ * (m - 1) / (d : ℝ)) +
            (bcpNorm d m r u).toReal ^ (m - 1)) :=
  PaperLib.PorousMedium.bcp_linfty_smoothing d hm

/-- **Bénilan–Crandall–Pierre Growing Cauchy Well-Posedness, Order Comparison, and Smooth Positive
Pressure Regularity** (Bénilan–Crandall–Pierre 1984, Main Theorem, *Indiana Univ. Math. J.* 33,
51–87; Pierre 1982, *Nonlinear Anal.* 6, 175–187; Vázquez 2007, *The Porous Medium Equation*,
Ch. 9 & Ch. 12):
for `d ≥ 1` and `m > 1`, there exists a constant `c₁ = c₁(d, m) > 0` such that:
1. **(Existence up to `bcpTime c₁ d m u₀`)** For every `u₀` in `InBCPClass d m`, there exists a
   nonnegative spacetime profile `u : ℝ^d → ℝ → ℝ` that satisfies `IsBCPSolutionOn d m T u u₀` on
   every finite horizon `0 < T` with `ENNReal.ofReal T ≤ bcpTime c₁ d m u₀`.
2. **(Order comparison & uniqueness)** On any horizon `0 < T`, if `u₁` and `u₂` satisfy
   `IsBCPSolutionOn d m T u₁ u₀₁` and `IsBCPSolutionOn d m T u₂ u₀₂` with `u₀₁ ≤ᵐ[volume] u₀₂`,
   then `u₁(·, t) ≤ᵐ[volume] u₂(·, t)` for every `t ∈ [0, T)`.
3. **(Smooth positive pressure regularity)** For every smooth strictly positive initial pressure
   `v₀ ∈ C^∞(ℝ^d)` (`v₀ > 0`) whose recovered density `scaledDensity m ∘ v₀` lies in
   `InBCPClass d m`, there exists `v : ℝ^d → ℝ → ℝ` with `v(·, 0) = v₀` such that on every finite
   horizon `0 < T` with `ENNReal.ofReal T ≤ bcpTime c₁ d m (scaledDensity m ∘ v₀)`, `v` is both a
   smooth strictly positive classical pressure solution (`IsClassicalPressureSolOn d m T v`) and
   induces a BCP solution (`IsBCPSolutionOn d m T (scaledDensity m ∘ v) (scaledDensity m ∘ v₀)`). -/
megatheorem bcp_cauchy_wellPosedness
    (d : ℕ) [NeZero d] {m : ℝ} (hm : 1 < m) :
    ∃ c₁ > 0,
      (∀ {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}, InBCPClass d m u₀ →
        ∃ u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
          ∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ bcpTime c₁ d m u₀ →
            IsBCPSolutionOn d m T u u₀) ∧
      (∀ {T : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
          {u₀₁ u₀₂ : EuclideanSpace ℝ (Fin d) → ℝ},
        0 < T →
        IsBCPSolutionOn d m T u₁ u₀₁ →
        IsBCPSolutionOn d m T u₂ u₀₂ →
        u₀₁ ≤ᵐ[volume] u₀₂ →
          ∀ t ∈ Set.Ico 0 T, (fun x ↦ u₁ x t) ≤ᵐ[volume] (fun x ↦ u₂ x t)) ∧
      (∀ {v₀ : EuclideanSpace ℝ (Fin d) → ℝ},
        ContDiff ℝ ∞ v₀ →
        (∀ x, 0 < v₀ x) →
        InBCPClass d m (fun x ↦ scaledDensity m (v₀ x)) →
          ∃ v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
            (∀ x, v x 0 = v₀ x) ∧
            ∀ T : ℝ, 0 < T →
              ENNReal.ofReal T ≤ bcpTime c₁ d m (fun x ↦ scaledDensity m (v₀ x)) →
                IsClassicalPressureSolOn d m T v ∧
                IsBCPSolutionOn d m T (fun x t ↦ scaledDensity m (v x t))
                  (fun x ↦ scaledDensity m (v₀ x)))

/-! ### 4. Ergonomic `@[megatheorem_corollary]` Interfaces and Comparison Corollaries -/

section Corollaries

/-- Canonical Bénilan–Crandall–Pierre existence constant `c₁(d, m) > 0` (`m > 1`, `d ≥ 1`), equal
to `1` outside the slow-diffusion domain `m ≤ 1`. -/
@[megatheorem_corollary]
def bcpExistenceConst (d : ℕ) [NeZero d] (m : ℝ) : ℝ :=
  if hm : 1 < m then Classical.choose (bcp_cauchy_wellPosedness d hm) else 1

/-- Positivity of `bcpExistenceConst d m` for `m > 1`. -/
@[megatheorem_corollary]
theorem bcpExistenceConst_pos (d : ℕ) [NeZero d] {m : ℝ} (hm : 1 < m) :
    0 < bcpExistenceConst d m := by
  simp only [bcpExistenceConst, hm, ↓reduceDIte]
  exact (Classical.choose_spec (bcp_cauchy_wellPosedness d hm)).1

/-- Existence of a BCP solution up to `bcpTime (bcpExistenceConst d m) d m u₀` for any initial
datum `u₀` in `InBCPClass d m`. -/
@[megatheorem_corollary]
theorem exists_bcp_solution_of_inBCPClass {d : ℕ} [NeZero d] {m : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 1 < m) (hu₀ : InBCPClass d m u₀) :
    ∃ u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
      ∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ bcpTime (bcpExistenceConst d m) d m u₀ →
        IsBCPSolutionOn d m T u u₀ := by
  simp only [bcpExistenceConst, hm, ↓reduceDIte]
  exact (Classical.choose_spec (bcp_cauchy_wellPosedness d hm)).2.1 hu₀

/-- Almost-everywhere order comparison for BCP solutions on `[0, T)` (`T > 0`, `m > 1`). -/
@[megatheorem_corollary]
theorem bcp_ae_comparison {d : ℕ} [NeZero d] {m T : ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u₀₁ u₀₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 1 < m) (hT : 0 < T)
    (hu₁ : IsBCPSolutionOn d m T u₁ u₀₁) (hu₂ : IsBCPSolutionOn d m T u₂ u₀₂)
    (hle : u₀₁ ≤ᵐ[volume] u₀₂) :
    ∀ t ∈ Set.Ico 0 T, (fun x ↦ u₁ x t) ≤ᵐ[volume] (fun x ↦ u₂ x t) :=
  (Classical.choose_spec (bcp_cauchy_wellPosedness d hm)).2.2.1 hT hu₁ hu₂ hle

/-- Almost-everywhere uniqueness of BCP solutions on `[0, T)` (`T > 0`, `m > 1`). -/
@[megatheorem_corollary]
theorem bcp_ae_uniqueness {d : ℕ} [NeZero d] {m T : ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u₀₁ u₀₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 1 < m) (hT : 0 < T)
    (hu₁ : IsBCPSolutionOn d m T u₁ u₀₁) (hu₂ : IsBCPSolutionOn d m T u₂ u₀₂)
    (heq : u₀₁ =ᵐ[volume] u₀₂) :
    ∀ t ∈ Set.Ico 0 T, (fun x ↦ u₁ x t) =ᵐ[volume] (fun x ↦ u₂ x t) := fun t ht ↦
  (bcp_ae_comparison hm hT hu₁ hu₂ heq.le t ht).antisymm
    (bcp_ae_comparison hm hT hu₂ hu₁ heq.symm.le t ht)

/-- Everywhere pointwise order comparison for spatially continuous BCP solutions on `[0, T)`. -/
@[megatheorem_corollary]
theorem bcp_continuous_comparison {d : ℕ} [NeZero d] {m T : ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u₀₁ u₀₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 1 < m) (hT : 0 < T)
    (hu₁ : IsBCPSolutionOn d m T u₁ u₀₁) (hu₂ : IsBCPSolutionOn d m T u₂ u₀₂)
    (hcont₁ : ∀ t ∈ Set.Ico 0 T, Continuous (fun x ↦ u₁ x t))
    (hcont₂ : ∀ t ∈ Set.Ico 0 T, Continuous (fun x ↦ u₂ x t))
    (hle : u₀₁ ≤ᵐ[volume] u₀₂) :
    ∀ t ∈ Set.Ico 0 T, ∀ x, u₁ x t ≤ u₂ x t := by
  intro t ht x
  have hae := bcp_ae_comparison hm hT hu₁ hu₂ hle t ht
  by_contra hgt
  have hgt' : u₂ x t < u₁ x t := not_le.mp hgt
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | u₂ y t < u₁ y t} :=
    isOpen_lt (hcont₂ t ht) (hcont₁ t ht)
  have hpos_meas : 0 < volume {y : EuclideanSpace ℝ (Fin d) | u₂ y t < u₁ y t} :=
    hopen.measure_pos volume ⟨x, hgt'⟩
  have hzero_meas : volume {y : EuclideanSpace ℝ (Fin d) | u₂ y t < u₁ y t} = 0 :=
    measure_mono_null (fun y hy ↦ not_le.mpr hy) (ae_iff.mp hae)
  exact hpos_meas.ne' hzero_meas

/-- Everywhere pointwise comparison for continuous nonnegative pressures inducing BCP solutions on
`[0, T)`. -/
@[megatheorem_corollary]
theorem bcp_pressure_comparison {d : ℕ} [NeZero d] {m T : ℝ}
    {v₁ v₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hm : 1 < m) (hT : 0 < T)
    (hv₁_nonneg : ∀ x, ∀ t ∈ Set.Ico 0 T, 0 ≤ v₁ x t)
    (hv₂_nonneg : ∀ x, ∀ t ∈ Set.Ico 0 T, 0 ≤ v₂ x t)
    (hv₁_cont : ∀ t ∈ Set.Ico 0 T, Continuous (fun x ↦ v₁ x t))
    (hv₂_cont : ∀ t ∈ Set.Ico 0 T, Continuous (fun x ↦ v₂ x t))
    (hu₁ : IsBCPSolutionOn d m T (fun x t ↦ scaledDensity m (v₁ x t))
      (fun x ↦ scaledDensity m (v₁ x 0)))
    (hu₂ : IsBCPSolutionOn d m T (fun x t ↦ scaledDensity m (v₂ x t))
      (fun x ↦ scaledDensity m (v₂ x 0)))
    (hle0 : ∀ x, v₁ x 0 ≤ v₂ x 0) :
    ∀ t ∈ Set.Ico 0 T, ∀ x, v₁ x t ≤ v₂ x t := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hcont_u₁ : ∀ t ∈ Set.Ico 0 T, Continuous (fun x ↦ scaledDensity m (v₁ x t)) := fun t ht ↦
    ((hv₁_cont t ht).div_const m).rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hm1.le)
  have hcont_u₂ : ∀ t ∈ Set.Ico 0 T, Continuous (fun x ↦ scaledDensity m (v₂ x t)) := fun t ht ↦
    ((hv₂_cont t ht).div_const m).rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hm1.le)
  have hle_u0 : (fun x ↦ scaledDensity m (v₁ x 0)) ≤ᵐ[volume]
      (fun x ↦ scaledDensity m (v₂ x 0)) :=
    ae_of_all _ fun x ↦ (scaledDensity_le_scaledDensity hm (hv₁_nonneg x 0 ⟨le_rfl, hT⟩)
      (hv₂_nonneg x 0 ⟨le_rfl, hT⟩)).mpr (hle0 x)
  have hcmp := bcp_continuous_comparison hm hT hu₁ hu₂ hcont_u₁ hcont_u₂ hle_u0
  intro t ht x
  exact (scaledDensity_le_scaledDensity hm (hv₁_nonneg x t ht) (hv₂_nonneg x t ht)).mp
    (hcmp t ht x)

/-- **Quadratic Lower-Barrier Comparison**: if `v` is a classical positive pressure
solution on `[0, T)` (`T > 0`, `m > 1`, `d ≥ 1`) inducing a BCP solution, and
`quadraticLowerBarrier d m C x 0 ≤ v x 0` for all `x` with `quadraticBlowupRate d m * T' ≤ C` and
`0 < T' ≤ T`, then `quadraticLowerBarrier d m C x t ≤ v x t` for all `t ∈ [0, T')` and `x ∈ ℝ^d`. -/
@[megatheorem_corollary]
theorem bcp_quadraticLowerBarrier_le {d : ℕ} [NeZero d] {m C T T' : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hm : 1 < m) (hT' : 0 < T') (hT'T : T' ≤ T) (hCT' : quadraticBlowupRate d m * T' ≤ C)
    (hv : IsClassicalPressureSolOn d m T v)
    (hv_bcp : IsBCPSolutionOn d m T (fun x t ↦ scaledDensity m (v x t))
      (fun x ↦ scaledDensity m (v x 0)))
    (hle0 : ∀ x, quadraticLowerBarrier d m C x 0 ≤ v x 0) :
    ∀ t ∈ Set.Ico 0 T', ∀ x, quadraticLowerBarrier d m C x t ≤ v x t := by
  have hβ_pos : 0 < quadraticBlowupRate d m := quadraticBlowupRate_pos d hm
  have hw_bcp : IsBCPSolutionOn d m T'
      (fun x t ↦ scaledDensity m (quadraticLowerBarrier d m C x t))
      (fun x ↦ scaledDensity m (quadraticLowerBarrier d m C x 0)) :=
    isBCPSolutionOn_quadraticLowerBarrier hm hCT'
  have hw_nonneg : ∀ x, ∀ t ∈ Set.Ico 0 T', 0 ≤ quadraticLowerBarrier d m C x t := fun x t ht ↦
    div_nonneg (sq_nonneg ‖x‖) (by linarith [mul_lt_mul_of_pos_left ht.2 hβ_pos])
  have hw_cont : ∀ t ∈ Set.Ico 0 T', Continuous (fun x ↦ quadraticLowerBarrier d m C x t) :=
    fun t _ ↦ ((continuous_norm (E := EuclideanSpace ℝ (Fin d))).pow 2).div_const _
  have hv_cont : ∀ t ∈ Set.Ico 0 T', Continuous (fun x ↦ v x t) := fun t ht ↦
    continuousOn_univ.mp (hv.1.continuousOn.comp
      ((continuous_id (X := EuclideanSpace ℝ (Fin d))).prodMk
        (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ t)).continuousOn
      fun _ _ ↦ ⟨trivial, ht.1, lt_of_lt_of_le ht.2 hT'T⟩)
  exact bcp_pressure_comparison hm hT' hw_nonneg
    (fun x t ht ↦ (hv.2.1 x t ⟨ht.1, lt_of_lt_of_le ht.2 hT'T⟩).le)
    hw_cont hv_cont hw_bcp (hv_bcp.mono hT'T) hle0

/-- **Persistence of Quadratic Lower Coercivity**: if `v` is a classical positive
BCP pressure solution on `[0, T)` (`m > 1`, `d ≥ 1`) with `c * ‖x‖² ≤ v(x, 0)` (`c > 0`), then on
every compact subinterval `[0, τ] ⊂ [0, T)` (`0 ≤ τ < T`) there exists `c' > 0` such that
`c' * ‖x‖² ≤ v(x, t)` for all `t ∈ [0, τ]` and `x ∈ ℝ^d`. -/
@[megatheorem_corollary]
theorem bcp_coercive_quadratic_lower_bound {d : ℕ} [NeZero d] {m c τ T : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hm : 1 < m) (hc : 0 < c) (hτ0 : 0 ≤ τ) (hτT : τ < T)
    (hv : IsClassicalPressureSolOn d m T v)
    (hv_bcp : IsBCPSolutionOn d m T (fun x t ↦ scaledDensity m (v x t))
      (fun x ↦ scaledDensity m (v x 0)))
    (hlb0 : ∀ x, c * ‖x‖ ^ 2 ≤ v x 0) :
    ∃ c' > 0, ∀ t ∈ Set.Icc 0 τ, ∀ x, c' * ‖x‖ ^ 2 ≤ v x t := by
  let T' : ℝ := (τ + T) / 2
  have hT'0 : 0 < T' := by dsimp [T']; linarith
  have hτ_lt_T' : τ < T' := by dsimp [T']; linarith
  have hT'_le_T : T' ≤ T := by dsimp [T']; linarith
  have hβ_pos : 0 < quadraticBlowupRate d m := quadraticBlowupRate_pos d hm
  let C : ℝ := max (quadraticBlowupRate d m * T') (1 / c) + 1
  have hC_pos : 0 < C := lt_of_lt_of_le (one_div_pos.mpr hc)
    ((le_max_right _ _).trans (lt_add_one _).le)
  have hCT' : quadraticBlowupRate d m * T' ≤ C := (le_max_left _ _).trans (lt_add_one _).le
  have hC_c : 1 / c < C := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hle0 : ∀ x, quadraticLowerBarrier d m C x 0 ≤ v x 0 := fun x ↦ by
    rw [quadraticLowerBarrier_def, mul_zero, sub_zero, div_eq_inv_mul]
    have hinv : C⁻¹ ≤ c := (inv_le_comm₀ hC_pos hc).mpr (by rw [← one_div]; exact hC_c.le)
    exact (mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖x‖)).trans (hlb0 x)
  have hcmp := bcp_quadraticLowerBarrier_le hm hT'0 hT'_le_T hCT' hv hv_bcp hle0
  refine ⟨1 / C, one_div_pos.mpr hC_pos, fun t ht x ↦ ?_⟩
  have hbt_nonneg : 0 ≤ quadraticBlowupRate d m * t := mul_nonneg hβ_pos.le ht.1
  have hbt_lt : quadraticBlowupRate d m * t < quadraticBlowupRate d m * T' :=
    mul_lt_mul_of_pos_left (lt_of_le_of_lt ht.2 hτ_lt_T') hβ_pos
  have hden_pos : 0 < C - quadraticBlowupRate d m * t := sub_pos.mpr (hbt_lt.trans_le hCT')
  have hden_le : C - quadraticBlowupRate d m * t ≤ C := sub_le_self C hbt_nonneg
  have hw_lb : (1 / C) * ‖x‖ ^ 2 ≤ quadraticLowerBarrier d m C x t := by
    rw [quadraticLowerBarrier_def, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg ‖x‖) hden_pos hden_le
  exact hw_lb.trans (hcmp t ⟨ht.1, lt_of_le_of_lt ht.2 hτ_lt_T'⟩ x)

/-- Existence of a smooth positive classical BCP pressure solution up to
`bcpTime (bcpExistenceConst d m) d m (scaledDensity m ∘ v₀)` for smooth strictly positive initial
pressure `v₀` in `InBCPClass d m`. -/
@[megatheorem_corollary]
theorem exists_bcp_classical_pressure_solution {d : ℕ} [NeZero d] {m : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 1 < m) (hcd : ContDiff ℝ ∞ v₀) (hpos : ∀ x, 0 < v₀ x)
    (hbcp : InBCPClass d m (fun x ↦ scaledDensity m (v₀ x))) :
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
      (∀ x, v x 0 = v₀ x) ∧
      ∀ T : ℝ, 0 < T →
        ENNReal.ofReal T ≤ bcpTime (bcpExistenceConst d m) d m (fun x ↦ scaledDensity m (v₀ x)) →
          IsClassicalPressureSolOn d m T v ∧
          IsBCPSolutionOn d m T (fun x t ↦ scaledDensity m (v x t))
            (fun x ↦ scaledDensity m (v₀ x)) := by
  simp only [bcpExistenceConst, hm, ↓reduceDIte]
  exact (Classical.choose_spec (bcp_cauchy_wellPosedness d hm)).2.2.2 hcd hpos hbcp

/-- **Global Smooth Solvability and Far-Field Derivative Decay for Compactly-Constant Initial
Pressures** (Ladyženskaja–Solonnikov–Ural'ceva 1968, *Linear and Quasi-linear Equations of
Parabolic Type*, Transl. Math. Monogr. 23, AMS, Ch. V–VI; Vázquez 2007, *The Porous Medium
Equation*, Ch. 3 & Ch. 9):
given `d ≥ 1`, `m > 1`, `ε > 0`, and a smooth initial pressure `v_init ∈ C^∞(ℝ^d)` bounded below by
`ε` and equal to `ε` outside a ball (`IsConstantOutsideBall ε v_init`), there exists a global
`IsClassicalBCPSolOn d m T v` (`∀ T > 0`) with `v(·, 0) = v_init`, `ε ≤ v(x, t)` for all `t ≥ 0`,
and `HasFarFieldPressureDecay v`. -/
@[megatheorem_corollary]
theorem pme_compactly_constant_cauchy_decay
    (d : ℕ) [NeZero d] {m ε : ℝ} {v_init : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 1 < m) (hε : 0 < ε) (hcd : ContDiff ℝ ∞ v_init)
    (hlb : ∀ x, ε ≤ v_init x) (hconst_ext : IsConstantOutsideBall ε v_init) :
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
      (∀ x, v x 0 = v_init x) ∧
      (∀ x, ∀ t ≥ 0, ε ≤ v x t) ∧
      (∀ T > 0, IsClassicalBCPSolOn d m T v) ∧
      HasFarFieldPressureDecay v := by
  obtain ⟨R₀, hR₀, hout⟩ := hconst_ext
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀)
    |>.exists_bound_of_continuousOn hcd.continuous.continuousOn
  let M : ℝ := max ε M₀
  have hleM : ∀ x, v_init x ≤ M := fun x ↦ by
    by_cases hx : ‖x‖ ≤ R₀
    · exact (le_abs_self _).trans ((hM₀ x (by simpa [Metric.mem_closedBall, dist_zero_right]
        using hx)).trans (le_max_right _ _))
    · rw [hout x (not_le.mp hx)]; exact le_max_left _ _
  have hLp : MemLp (fun x ↦ scaledDensity m (v_init x)) ⊤ volume :=
    memLp_top_of_bound (((hcd.continuous.div_const m).rpow_const fun _ ↦
      Or.inr (one_div_nonneg.mpr (sub_pos.mpr hm).le)).aestronglyMeasurable) (scaledDensity m M)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (scaledDensity_nonneg hm (hε.le.trans (hlb x)))]
        exact (scaledDensity_le_scaledDensity hm (hε.le.trans (hlb x))
          (hε.le.trans (le_max_left _ _))).mpr (hleM x))
  have hbcp : InBCPClass d m (fun x ↦ scaledDensity m (v_init x)) :=
    InBCPClass.of_memLp_top hm (fun x ↦ scaledDensity_nonneg hm (hε.le.trans (hlb x))) hLp
  have htop := bcpTime_eq_top_of_memLp_top (bcpExistenceConst_pos d hm) hm hLp
  obtain ⟨v, hv0, hv_sol⟩ := exists_bcp_classical_pressure_solution hm hcd
    (fun x ↦ hε.trans_le (hlb x)) hbcp
  have hv_all : ∀ T > 0, IsClassicalBCPSolOn d m T v := fun T hT ↦
    ⟨(hv_sol T hT (htop ▸ le_top)).1,
      (funext fun x ↦ congrArg (scaledDensity m) (hv0 x).symm) ▸
        (hv_sol T hT (htop ▸ le_top)).2⟩
  have hbdd : ∀ x, ∀ t ≥ 0, ε ≤ v x t ∧ v x t ≤ M := fun x t ht ↦ by
    have hT : (0 : ℝ) < t + 1 := by linarith
    have hvT := hv_all (t + 1) hT
    have hcont : ∀ s ∈ Set.Ico 0 (t + 1), Continuous (fun y ↦ v y s) := fun s hs ↦
      continuousOn_univ.mp (hvT.1.1.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ ⟨trivial, hs⟩)
    have hM0 : 0 ≤ M := hε.le.trans (le_max_left _ _)
    refine ⟨bcp_pressure_comparison hm hT (fun _ _ _ ↦ hε.le)
        (fun y s hs ↦ (hvT.1.2.1 y s hs).le) (fun _ _ ↦ continuous_const) hcont
        (isBCPSolutionOn_const hm (scaledDensity_nonneg hm hε.le)) hvT.2
        (fun y ↦ by rw [hv0]; exact hlb y) t ⟨ht, by linarith⟩ x,
      bcp_pressure_comparison hm hT (fun y s hs ↦ (hvT.1.2.1 y s hs).le) (fun _ _ _ ↦ hM0)
        hcont (fun _ _ ↦ continuous_const) hvT.2
        (isBCPSolutionOn_const hm (scaledDensity_nonneg hm hM0))
        (fun y ↦ by rw [hv0]; exact hleM y) t ⟨ht, by linarith⟩ x⟩
  exact ⟨v, hv0, fun x t ht ↦ (hbdd x t ht).1, hv_all,
    PaperLib.PorousMedium.far_field_pressure_decay_of_classical_bounded hm hε hR₀
      (fun T hT ↦ (hv_all T hT).1) (fun x hx ↦ by rw [hv0]; exact hout x hx) hbdd⟩

/-- **Local `C²_x` Convergence of Regularized Compact-Cutoff Pressure Approximations**
(Bénilan–Crandall–Pierre 1984, *Indiana Univ. Math. J.* 33, 51–87; DiBenedetto–Friedman 1984,
*J. Reine Angew. Math.* 349, 83–128 and 1985, *J. Reine Angew. Math.* 357, 1–22;
Ladyženskaja–Solonnikov–Ural'ceva 1968, *Linear and Quasi-linear Equations of Parabolic Type*,
Ch. IV–V; Vázquez 2007, *The Porous Medium Equation*, Ch. 9 & Ch. 12):
for `d ≥ 1`, `m > 1`, `0 < η < T`, a smooth positive classical BCP pressure solution `v` on
`[0, T)`, and any family `vApprox n ε` of `IsClassicalBCPSolOn d m T` solutions starting from
`vCut + ε` (`IsCompactCutoffApprox n (v · 0) vCut`) obeying uniform bounds
`HasGradHessBoundOn η A B (vApprox n ε)` (`0 ≤ A, B`), there exist limit profiles `vLim n`
converging pointwise in `C²_x` (`TendstoSpatialC2At`) as `ε → 0⁺` (eventually in `n`) and `n → ∞`
on `ℝ^d × [0, η]`. -/
@[megatheorem_corollary]
theorem pme_cutoff_local_c2_convergence
    (d : ℕ) [NeZero d] {m η T A B : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {vApprox : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hm : 1 < m) (hη0 : 0 < η) (hηT : η < T)
    (hv : IsClassicalBCPSolOn d m T v)
    (happrox : ∀ n : ℕ, ∀ ε > 0, IsClassicalBCPSolOn d m T (vApprox n ε))
    (hcut : ∀ n : ℕ, ∃ vCut : EuclideanSpace ℝ (Fin d) → ℝ,
      IsCompactCutoffApprox n (fun x ↦ v x 0) vCut ∧
      ∀ ε > 0, ∀ x, vApprox n ε x 0 = vCut x + ε)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hunif : ∀ n : ℕ, ∀ ε > 0, HasGradHessBoundOn η A B (vApprox n ε)) :
    ∃ vLim : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
      (∀ x, ∀ t ∈ Set.Icc 0 η, ∀ᶠ n : ℕ in atTop,
        TendstoSpatialC2At (𝓝[>] 0) (fun ε y ↦ vApprox n ε y t) (fun y ↦ vLim n y t) x) ∧
      (∀ x, ∀ t ∈ Set.Icc 0 η,
        TendstoSpatialC2At atTop (fun n y ↦ vLim n y t) (fun y ↦ v y t) x) :=
  PaperLib.PorousMedium.cutoff_local_c2_convergence d hm hη0 hηT hv.1 hv.2
    (fun n ε hε ↦ (happrox n ε hε).1) (fun n ε hε ↦ (happrox n ε hε).2)
    (fun n ↦ let ⟨vCut, hc, hi⟩ := hcut n; ⟨vCut, hc.1, hc.2.1, hc.2.2.1, hi⟩)
    hA hB hunif (bcp_pressure_comparison hm (hη0.trans hηT)) (bcp_ae_uniqueness hm hη0)

end Corollaries

/-! ### 5. Constant Base Cases and Pillar Sharpness Counterexamples (under standard Lean axioms) -/

section BaseAndSharpness

/-- Every spatially and temporally constant positive pressure `v(x, t) = c` (`c > 0`) satisfies
`IsClassicalPressureSolOn d m T`. -/
theorem isClassicalPressureSolOn_const {d : ℕ} {m T c : ℝ} (hc : 0 < c) :
    IsClassicalPressureSolOn d m T (fun _ _ ↦ c) := by
  refine ⟨contDiffOn_const, fun _ _ _ ↦ hc, fun _ _ _ ↦ ?_⟩
  rw [deriv_const, ← sum_diag_hessianMatrix_eq_laplacian, hessianMatrix_const]
  simp [gradNormSq_const]

/-- **Constant-initial-data base case for `pme_compactly_constant_cauchy_decay` (under standard
Lean axioms)**: when `v_init ≡ ε` (`ε > 0`, `m > 1`), the constant profile `v ≡ ε` witnesses every
conclusion unconditionally. -/
theorem pme_compactly_constant_cauchy_decay_const_base
    (d : ℕ) {m ε : ℝ} (hm : 1 < m) (hε : 0 < ε) :
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
      (∀ x, v x 0 = ε) ∧ (∀ x, ∀ t ≥ 0, ε ≤ v x t) ∧
      (∀ T > 0, IsClassicalBCPSolOn d m T v) ∧ HasFarFieldPressureDecay v :=
  ⟨fun _ _ ↦ ε, fun _ ↦ rfl, fun _ _ _ ↦ le_rfl,
    fun _ _ ↦ isClassicalBCPSolOn_const hm hε, hasFarFieldPressureDecay_const d hε⟩

/-- **Sharpness of exterior constancy in `pme_compactly_constant_cauchy_decay` (under standard Lean
axioms)**: in positive dimension `[NeZero d]` (`m > 1`), dropping `hconst_ext` allows the smooth
superquadratic initial pressure `v_init x = (‖x‖² + 1)² ≥ 1`, which admits no `IsBCPSolutionOn`
extension on `[0, 1)` because `bcpNorm d m r (scaledDensity m ∘ v_init) = ⊤` for all `r : ℝ`. -/
theorem not_pme_compactly_constant_cauchy_decay_of_superquadratic
    (d : ℕ) [NeZero d] {m : ℝ} (hm : 1 < m) :
    let v_init : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (‖x‖ ^ 2 + 1) ^ 2
    ContDiff ℝ ∞ v_init ∧
      (∀ x, (1 : ℝ) ≤ v_init x) ∧
      ¬ ∃ v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
        IsBCPSolutionOn d m 1 (fun x t ↦ scaledDensity m (v x t))
          (fun x ↦ scaledDensity m (v_init x)) := by
  intro v_init
  refine ⟨((contDiff_id.norm_sq ℝ).add contDiff_const).pow 2,
    fun x ↦ one_le_pow₀ (by linarith [sq_nonneg ‖x‖]), ?_⟩
  rintro ⟨v, hv_bcp⟩
  obtain ⟨r, _, M, hM_lt, hM_le⟩ := hv_bcp.2.2.2.1 0 ⟨le_rfl, one_pos⟩
  have hae := hv_bcp.2.2.2.2.2.2
  have hle : bcpNorm d m r (fun x ↦ scaledDensity m (v_init x)) ≤ M :=
    (bcpNorm_mono_ae (hae.symm.mono fun x hx ↦ le_of_eq (congr_arg abs hx))).trans
      (hM_le 0 ⟨le_rfl, le_rfl⟩)
  rw [bcpNorm_eq_top_of_superquadratic_pressure hm r] at hle
  exact lt_irrefl (⊤ : ℝ≥0∞) (lt_of_le_of_lt le_top (lt_of_le_of_lt hle hM_lt))

/-- **Constant-pressure base case for `pme_cutoff_local_c2_convergence` (under standard Lean
axioms)**: for constant pressure `v ≡ c > 0` and uncutoff regularized approximations
`vApprox n ε ≡ c + ε` (`m > 1`), all classical/BCP solution, uniform `C²` bound, and sequential
`ε → 0⁺`, `n → ∞` pointwise `C²_x` convergence conclusions hold unconditionally with
`vLim n ≡ c`. -/
theorem pme_cutoff_local_c2_convergence_const_base
    (d : ℕ) {m c : ℝ} (η T : ℝ) (hm : 1 < m) (hc : 0 < c) :
    let v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun _ _ ↦ c
    let vApprox : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun _ ε _ _ ↦ c + ε
    IsClassicalBCPSolOn d m T v ∧
      (∀ n : ℕ, ∀ ε > 0, IsClassicalBCPSolOn d m T (vApprox n ε)) ∧
      (∀ n : ℕ, ∀ ε > 0, HasGradHessBoundOn η 0 0 (vApprox n ε)) ∧
      ∃ vLim : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
        (∀ x, ∀ t ∈ Set.Icc 0 η, ∀ᶠ n : ℕ in atTop,
          TendstoSpatialC2At (𝓝[>] 0) (fun ε y ↦ vApprox n ε y t) (fun y ↦ vLim n y t) x) ∧
        (∀ x, ∀ t ∈ Set.Icc 0 η,
          TendstoSpatialC2At atTop (fun n y ↦ vLim n y t) (fun y ↦ v y t) x) :=
  ⟨isClassicalBCPSolOn_const hm hc,
    fun _ _ hε ↦ isClassicalBCPSolOn_const hm (add_pos hc hε),
    fun _ _ hε ↦ hasGradHessBoundOn_const le_rfl le_rfl (add_pos hc hε).le,
    fun _ _ _ ↦ c,
    fun x _ _ ↦ Filter.Eventually.of_forall fun _ ↦ tendstoSpatialC2At_const_add
      (continuousWithinAt_id (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto _ x,
    fun x _ _ ↦ tendstoSpatialC2At_const atTop _ x⟩

/-- **Sharpness of interior agreement in `pme_cutoff_local_c2_convergence` (under standard Lean
axioms)**: dropping `‖x‖ ≤ n → vCut x = v x 0` allows `v ≡ 1`, `vCut ≡ 0`, and
`vApprox n ε ≡ ε`, which satisfy every remaining hypothesis of `pme_cutoff_local_c2_convergence`
on `[0, 2)` (`η = 1`) yet fail sequential convergence since `lim_{ε → 0⁺} vApprox n ε = 0 ≠ 1 = v`.
-/
theorem not_pme_cutoff_local_c2_convergence_of_zero_cutoff
    (d : ℕ) {m : ℝ} (hm : 1 < m) :
    let v : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun _ _ ↦ 1
    let vApprox : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun _ ε _ _ ↦ ε
    let vCut : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 0
    IsClassicalBCPSolOn d m 2 v ∧
      (∀ n : ℕ, (∀ ε > 0, IsClassicalBCPSolOn d m 2 (vApprox n ε)) ∧
        (∀ x, 0 ≤ vCut x) ∧ (∀ x, vCut x ≤ v x 0) ∧
        IsConstantOutsideBall 0 vCut ∧ (∀ ε > 0, ∀ x, vApprox n ε x 0 = vCut x + ε)) ∧
      (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ n : ℕ, ∀ ε > 0, HasGradHessBoundOn 1 A B (vApprox n ε)) ∧
      ¬ ∃ vLim : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
        (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
          Tendsto (fun ε ↦ vApprox n ε x t) (𝓝[>] 0) (𝓝 (vLim n x t))) ∧
        (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Tendsto (fun n ↦ vLim n x t) atTop (𝓝 (v x t))) := by
  refine ⟨isClassicalBCPSolOn_const hm one_pos,
    fun _ ↦ ⟨fun _ hε ↦ isClassicalBCPSolOn_const hm hε,
      fun _ ↦ le_rfl, fun _ ↦ zero_le_one, isConstantOutsideBall_const d 0,
      fun _ _ _ ↦ (zero_add _).symm⟩,
    ⟨0, 0, le_rfl, le_rfl, fun _ _ hε ↦ hasGradHessBoundOn_const le_rfl le_rfl hε.le⟩, ?_⟩
  rintro ⟨vLim, heps, hn⟩
  have hlim0 : ∀ᶠ n : ℕ in atTop, vLim n 0 0 = 0 :=
    (heps 0 0 ⟨le_rfl, zero_le_one⟩).mono fun _ ht ↦
      tendsto_nhds_unique ht continuousWithinAt_id.tendsto
  exact zero_ne_one (tendsto_nhds_unique
    (tendsto_const_nhds.congr' (hlim0.mono fun _ h ↦ h.symm))
    (hn 0 0 ⟨le_rfl, zero_le_one⟩))

end BaseAndSharpness

end PorousMedium
