/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Sequence

import PaperLib.Analysis.Sobolev.Duality.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov

/-!
# Dirichlet Eigenfunctions and Subcritical Semilinear Equations on the Unit Ball

This module establishes, under standard Lean axioms:
1. **Dirichlet eigenfunctions on the unit ball**: the principal Dirichlet eigenpair
   `EllipticPDE.dirichlet_principal_eigenpair_ball`, finite orthonormal eigenfunction families
   `EllipticPDE.dirichlet_eigen_family_ball`, and sharp Poincaré attainment
   `EllipticPDE.dirichlet_poincare_sharp_and_attained`.
2. **Subcritical semilinear minimization on the unit ball**: for `d > 2` and `2 ≤ q < 2d / (d - 2)`,
   the compact embedding `EllipticPDE.exists_compact_subcritical_embedding_ball`, constrained
   Rayleigh minimization `EllipticPDE.exists_semilinear_eigenpair_of_isCoercive_ball`, and weak
   solutions of `-Δu = λ |u|^{q-2} u` (`EllipticPDE.exists_weakSolution_semilinear_dirichlet_ball`)
   and `-Δu + u = λ |u|^{q-2} u` (`EllipticPDE.exists_weakSolution_semilinear_shifted_ball`).

## Main declarations
* `EllipticPDE.dirichlet_principal_eigenpair_ball`, `EllipticPDE.dirichlet_eigen_family_ball`,
  `EllipticPDE.dirichlet_poincare_sharp_and_attained`.
* `EllipticPDE.exists_compact_subcritical_embedding_ball`,
  `EllipticPDE.exists_semilinear_eigenpair_of_isCoercive_ball`,
  `EllipticPDE.exists_weakSolution_semilinear_dirichlet_ball`,
  `EllipticPDE.exists_weakSolution_semilinear_shifted_ball`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace EllipticPDE

/-! ### 1. Dirichlet Eigenfunctions and Sharp Poincaré Attainment on the Unit Ball -/

section BallEigenfunctions

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- **Principal Dirichlet eigenpair on the unit ball**: on `B = B_1(0) ⊆ ℝ^{n+1}`, there exist
`λ_1 > 0` and `u ∈ W^{1,2}_0(B)` with `‖u‖_{L^2(B)} = 1`, `‖∇u‖_{L^2(B)}^2 = λ_1`, and
`∫_B ⟪∇u, ∇v⟫ = λ_1 ∫_B u v` for all `v ∈ W^{1,2}_0(B)`, with `λ_1` minimal among all
Dirichlet eigenvalues of `-Δ` on `B`. -/
theorem dirichlet_principal_eigenpair_ball (n : ℕ) :
    let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ (lam : ℝ) (u : W1p0 volume B 2),
      0 < lam ∧ ‖W1p.value (u : W1p volume B 2)‖ = 1 ∧
      ‖W1p.gradient (u : W1p volume B 2)‖ ^ 2 = lam ∧
      (∀ v : W1p0 volume B 2,
        ⟪W1p.gradient (u : W1p volume B 2), W1p.gradient (v : W1p volume B 2)⟫_ℝ =
          lam * ⟪W1p.value (u : W1p volume B 2), W1p.value (v : W1p volume B 2)⟫_ℝ) ∧
      IsDirichletEigenvalue volume B (fun _ ↦ 1) 0 0 lam ∧
      ∀ kappa : ℝ, IsDirichletEigenvalue volume B (fun _ ↦ 1) 0 0 kappa → lam ≤ kappa := by
  intro B
  refine (exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone (Omega := B)
    isBounded_ball ⟨0, mem_ball_self zero_lt_one⟩).elim fun basis h ↦
    h.elim fun kappa h ↦ h.elim fun u h ↦ ?_
  refine ⟨kappa 0, u 0, h.1, by rw [h.2.2.2.2.1 0]; exact basis.orthonormal.1 0, ?_, fun v ↦ ?_,
    (h.2.2.2.2.2.2 (kappa 0)).mpr ⟨0, rfl⟩, fun kappa' hk ↦ ?_⟩
  · rw [← real_inner_self_eq_norm_sq, ← energyFormH1_one_zero_zero_eq_inner, h.2.2.2.2.2.1 0 (u 0),
      h.2.2.2.2.1 0, real_inner_self_eq_norm_sq, basis.orthonormal.1 0, one_pow, mul_one]
  · rw [← energyFormH1_one_zero_zero_eq_inner]; exact h.2.2.2.2.2.1 0 v
  · obtain ⟨k, rfl⟩ := (h.2.2.2.2.2.2 kappa').mp hk; exact h.2.1 (Nat.zero_le k)

/-- **Finite orthonormal Dirichlet eigenfunction families on the unit ball**: for every `m : ℕ`,
there exist eigenvalues `0 < λ_0 ≤ ⋯ ≤ λ_{m-1}` and `L^2`-orthonormal weak eigenfunctions
`w_0, ..., w_{m-1} ∈ W^{1,2}_0(B)` of `-Δ` on the unit ball `B ⊆ ℝ^{n+1}`. -/
theorem dirichlet_eigen_family_ball (n m : ℕ) :
    let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ (lam : Fin m → ℝ) (w : Fin m → W1p0 volume B 2),
      (∀ k, 0 < lam k) ∧ Monotone lam ∧
      Orthonormal ℝ (fun k : Fin m ↦ W1p.value (w k : W1p volume B 2)) ∧
      ∀ (k : Fin m) (v : W1p0 volume B 2),
        ⟪W1p.gradient (w k : W1p volume B 2), W1p.gradient (v : W1p volume B 2)⟫_ℝ =
          lam k * ⟪W1p.value (w k : W1p volume B 2), W1p.value (v : W1p volume B 2)⟫_ℝ := by
  intro B
  refine (exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone (Omega := B)
    isBounded_ball ⟨0, mem_ball_self zero_lt_one⟩).elim fun basis h ↦
    h.elim fun kappa h ↦ h.elim fun u h ↦ ?_
  refine ⟨fun k ↦ kappa k.1, fun k ↦ u k.1, fun k ↦ h.1.trans_le (h.2.1 (Nat.zero_le k.1)),
    fun _ _ hij ↦ h.2.1 hij, ?_, fun k v ↦ ?_⟩
  · simpa only [Function.comp_def, h.2.2.2.2.1] using
      basis.orthonormal.comp Fin.val Fin.val_injective
  · rw [← energyFormH1_one_zero_zero_eq_inner]; exact h.2.2.2.2.2.1 k.1 v

/-- **Sharpness and attainment of the Poincaré constant on the unit ball**: the principal
Dirichlet eigenvalue `λ_1 > 0` on `B = B_1(0) ⊆ ℝ^{n+1}` is the largest constant `C` for which
`C ‖v‖_{L^2(B)}^2 ≤ ‖∇v‖_{L^2(B)}^2` holds for all `v ∈ W^{1,2}_0(B)`, and equality is attained by
a unit-`L^2`-norm eigenfunction `u ∈ W^{1,2}_0(B)`. -/
theorem dirichlet_poincare_sharp_and_attained (n : ℕ) :
    let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ (lam : ℝ) (u : W1p0 volume B 2),
      0 < lam ∧ ‖W1p.value (u : W1p volume B 2)‖ = 1 ∧
      IsGreatest {C : ℝ | ∀ v : W1p0 volume B 2,
        C * ‖W1p.value (v : W1p volume B 2)‖ ^ 2 ≤ ‖W1p.gradient (v : W1p volume B 2)‖ ^ 2} lam ∧
      ‖W1p.gradient (u : W1p volume B 2)‖ ^ 2 = lam := by
  intro B
  refine (exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone (Omega := B)
    isBounded_ball ⟨0, mem_ball_self zero_lt_one⟩).elim fun basis h ↦
    h.elim fun kappa h ↦ h.elim fun u h ↦ ?_
  have hset : {C : ℝ | ∀ v : W1p0 volume B 2,
      C * ‖W1p.value (v : W1p volume B 2)‖ ^ 2 ≤ ‖W1p.gradient (v : W1p volume B 2)‖ ^ 2} =
      {C : ℝ | ∀ v : W1p0 volume B 2, C * ‖W1p.value (v : W1p volume B 2)‖ ^ 2 ≤
        energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume B 2) (v : W1p volume B 2)} := by
    ext C
    simp only [mem_ofPred_eq, energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq]
  refine ⟨kappa 0, u 0, h.1, by rw [h.2.2.2.2.1 0]; exact basis.orthonormal.1 0, hset ▸ h.2.2.2.1,
    ?_⟩
  rw [← real_inner_self_eq_norm_sq, ← energyFormH1_one_zero_zero_eq_inner, h.2.2.2.2.2.1 0 (u 0),
    h.2.2.2.2.1 0, real_inner_self_eq_norm_sq, basis.orthonormal.1 0, one_pow, mul_one]

end BallEigenfunctions

/-! ### 2. Semilinear Constrained `L^q` Minimization on the Unit Ball -/

section SemilinearBall

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private def euclideanSplitSucc (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (Fin.tail x))
  invFun z := WithLp.toLp 2 (Fin.cons z.fst z.snd)
  left_inv x := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  right_inv z := by apply WithLp.ofLp_injective 2; refine Prod.ext (by simp) (by ext i; simp)
  map_add' x y := by apply WithLp.ofLp_injective 2; exact Prod.ext (by simp) rfl
  map_smul' c x := by apply WithLp.ofLp_injective 2; exact Prod.ext (by simp) rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    rfl

private lemma exists_compact_subcritical_embedding_of_eq {d : ℕ} (hd : 2 < d) {q : ℝ}
    (hq_ge : 2 ≤ q) (hq_lt : q < 2 * (d : ℝ) / ((d : ℝ) - 2))
    [Fact (1 ≤ ENNReal.ofReal q)] (B₁ : Opens (EuclideanSpace ℝ (Fin d)))
    (hB₁ : (B₁ : Set (EuclideanSpace ℝ (Fin d))) = Metric.ball 0 1) :
    ∃ S : W1p volume B₁ 2 →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict B₁),
      IsCompactOperator S ∧ ∀ u : W1p volume B₁ 2, S u =ᵐ[volume.restrict B₁] W1p.value u := by
  rcases d with _ | m
  · omega
  let e := euclideanSplitSucc m
  let B_split : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
    ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_two hq_ge
  have hm_real : (2 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast hd
  have hd2_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) - 2 := by linarith
  have hfin : finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) = m + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin m))).finrank_eq,
      Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  have hpq : (2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal q)⁻¹ +
      (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) : ℝ≥0∞)⁻¹ := by
    rw [hfin]
    have hreal : (2 : ℝ)⁻¹ < q⁻¹ + ((m + 1 : ℕ) : ℝ)⁻¹ := by
      have hmul := (lt_div_iff₀ hd2_pos).mp hq_lt
      have hd_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hq_ne : q ≠ 0 := hq_pos.ne'
      rw [← sub_pos, show q⁻¹ + ((m + 1 : ℕ) : ℝ)⁻¹ - 2⁻¹ =
          (2 * ((m + 1 : ℕ) : ℝ) - q * (((m + 1 : ℕ) : ℝ) - 2)) /
            (2 * q * ((m + 1 : ℕ) : ℝ)) by field_simp; ring]
      exact div_pos (sub_pos.mpr hmul) (by positivity)
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_natCast (m + 1),
      ← ENNReal.ofReal_inv_of_pos zero_lt_two, ← ENNReal.ofReal_inv_of_pos hq_pos,
      ← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
      ← ENNReal.ofReal_add (inv_nonneg.mpr hq_pos.le) (inv_nonneg.mpr (by positivity))]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal
  obtain ⟨S_split, hS_comp, hS_ae⟩ := W1p.exists_isCompactOperator_of_isLipschitzDomainWith
    (p := 2) (q := ENNReal.ofReal q) (Ω := B_split) ENNReal.ofReal_ne_top hpq
    (isLipschitzDomainWith_ball 0 one_pos one_pos) isBounded_ball
  have hpre_symm : (B_split : Set _) = e.symm ⁻¹' (B₁ : Set _) := by
    ext y; simp [B_split, hB₁, Metric.mem_ball, dist_eq_norm]
  have hpre_fwd : (B₁ : Set _) = e ⁻¹' (B_split : Set _) := by
    ext x; simp [B_split, hB₁, Metric.mem_ball, dist_eq_norm]
  let T_W1p : W1p volume B₁ 2 →L[ℝ] W1p volume B_split 2 :=
    W1p.compAffineIsometryEquivL e.symm.toAffineIsometryEquiv hpre_symm
  have hmp : MeasurePreserving e (volume.restrict (B₁ : Set _))
      (volume.restrict (B_split : Set _)) :=
    hpre_fwd ▸ e.measurePreserving.restrict_preimage B_split.isOpen.measurableSet
  let T_Lp :=
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := ENNReal.ofReal q) ℝ e hmp).toContinuousLinearMap
  refine ⟨T_Lp.comp (S_split.comp T_W1p), (hS_comp.comp_clm T_W1p).clm_comp T_Lp, fun u ↦ ?_⟩
  have hval_split : (fun x ↦ W1p.value (T_W1p u) (e x)) =ᵐ[volume.restrict (B₁ : Set _)]
      W1p.value u := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp
      (W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv hpre_symm u)] with x hx
    simpa [T_W1p] using hx
  filter_upwards [Lp.coeFn_compMeasurePreserving (S_split (T_W1p u)) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp (hS_ae (T_W1p u)), hval_split] with x h1 h2 h3
  exact h1.trans (h2.trans h3)

/-- **Subcritical compact Rellich–Kondrachov embedding on the unit ball**: for `d > 2` and
`2 ≤ q < 2d / (d - 2)`, there is a compact linear map `W^{1,2}(B_1) →L[ℝ] L^q(B_1)` agreeing
almost everywhere with `W1p.value`. -/
theorem exists_compact_subcritical_embedding_ball {d : ℕ} (hd : 2 < d) {q : ℝ} (hq_ge : 2 ≤ q)
    (hq_lt : q < 2 * (d : ℝ) / ((d : ℝ) - 2)) :
    let B₁ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let _ : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_two.trans hq_ge)⟩
    ∃ S : W1p volume B₁ 2 →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict B₁),
      IsCompactOperator S ∧ ∀ u : W1p volume B₁ 2, S u =ᵐ[volume.restrict B₁] W1p.value u := by
  intro B₁ _
  exact exists_compact_subcritical_embedding_of_eq hd hq_ge hq_lt B₁ rfl

private lemma tendsto_of_isCompactOperator_of_tendsto_toWeakSpace {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : X →L[ℝ] Y} (hK : IsCompactOperator K) {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))) :
    Tendsto (fun n ↦ K (u n)) atTop (𝓝 (K x)) := by
  obtain ⟨R, hR⟩ := hu.isBounded_range_of_toWeakSpace.subset_closedBall 0
  have hRn : ∀ n, ‖u n‖ ≤ R := fun n ↦ by
    simpa [mem_closedBall, dist_zero_right] using hR (mem_range_self n)
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  choose ψ₀ hψ₀_ge hψ₀_dist using hfreq
  let ψ : ℕ → ℕ := Nat.rec (ψ₀ 0) fun _ prev ↦ ψ₀ (prev + 1)
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (hψ₀_ge (ψ m + 1))
  have hψ_dist : ∀ m, ε ≤ dist (K (u (ψ m))) (K x) := fun m ↦ by
    cases m with
    | zero => exact hψ₀_dist 0
    | succ k => exact hψ₀_dist (ψ k + 1)
  obtain ⟨y, σ, hσ_mono, hy⟩ := hK.exists_subseq_tendsto fun m ↦ hRn (ψ m)
  have hy_eq : y = K x := by
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun ℓ ↦ ?_
    have hweak := ((WeakBilin.eval_continuous (topDualPairing ℝ X).flip (ℓ.comp K)).tendsto
      (toWeakSpace ℝ X x)).comp hu
    exact tendsto_nhds_unique ((ℓ.continuous.tendsto y).comp hy)
      (hweak.comp (hψ_mono.comp hσ_mono).tendsto_atTop)
  rw [hy_eq] at hy
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hy ε hε
  exact (hψ_dist (σ k)).not_gt (hk k le_rfl)

private lemma hasDerivAt_abs_rpow {q : ℝ} (hq : 2 ≤ q) (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ q) (q * |y| ^ (q - 2) * y) y := by
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have hev : (fun s : ℝ ↦ |s| ^ q) =ᶠ[𝓝 y] fun s ↦ (-s) ^ q := by
      filter_upwards [Iio_mem_nhds hy_neg] with s hs; rw [abs_of_neg hs]
    have hd : HasDerivAt (fun s : ℝ ↦ (-s) ^ q) (q * (-y) ^ (q - 1) * (-1)) y := by
      simpa using (hasDerivAt_neg y).rpow_const (Or.inl (neg_pos.mpr hy_neg).ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    have hpow : (-y) ^ (q - 2) * (-y) = (-y) ^ (q - 1) := by
      conv_rhs => rw [show q - 1 = (q - 2) + 1 by ring]
      exact (Real.rpow_add_one (neg_pos.mpr hy_neg).ne' _).symm
    rw [abs_of_neg hy_neg]
    calc q * (-y) ^ (q - 1) * (-1) = -(q * ((-y) ^ (q - 2) * (-y))) := by rw [hpow]; ring
      _ = q * (-y) ^ (q - 2) * y := by ring
  · simp only [abs_zero, mul_zero]; rw [hasDerivAt_iff_tendsto]
    have hq1 : 0 < q - 1 := by linarith
    have hlim : Tendsto (fun z : ℝ ↦ |z| ^ (q - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hq1.ne'] using
        (continuous_abs.rpow_const fun _ ↦ Or.inr hq1.le).tendsto 0
    refine hlim.congr fun z ↦ ?_
    simp only [sub_zero, smul_zero, Real.norm_eq_abs]
    rw [abs_zero, Real.zero_rpow (by linarith : q ≠ 0), sub_zero,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _)]
    rcases eq_or_ne z 0 with rfl | hz
    · simp [Real.zero_rpow hq1.ne']
    · rw [Real.rpow_sub (abs_pos.mpr hz), Real.rpow_one, div_eq_inv_mul]
  · have hev : (fun s : ℝ ↦ |s| ^ q) =ᶠ[𝓝 y] fun s ↦ s ^ q := by
      filter_upwards [Ioi_mem_nhds hy_pos] with s hs; rw [abs_of_pos hs]
    refine ((Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')).congr_of_eventuallyEq
      hev).congr_deriv ?_
    have hpow : y ^ (q - 2) * y = y ^ (q - 1) := by
      conv_rhs => rw [show q - 1 = (q - 2) + 1 by ring]
      exact (Real.rpow_add_one hy_pos.ne' _).symm
    rw [abs_of_pos hy_pos, mul_assoc, hpow]

private lemma abs_mul_abs_rpow_sub_two_eq {q : ℝ} (hq : 2 ≤ q) (s : ℝ) :
    |q * |s| ^ (q - 2) * s| = q * |s| ^ (q - 1) := by
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.zero_rpow hq1.ne']
  · rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _),
      mul_assoc, ← Real.rpow_add_one (abs_pos.mpr hs).ne' (q - 2)]
    ring_nf

private lemma integrable_rpow_add_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq : 2 ≤ q) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    Integrable (fun x ↦ (|f x| + |g x|) ^ (q - 1) * |g x|) μ := by
  have hq1_pos : 0 < q - 1 := by linarith
  have hq' : ENNReal.ofReal q / ENNReal.ofReal (q - 1) = ENNReal.ofReal (q / (q - 1)) :=
    ENNReal.ofReal_div_of_pos hq1_pos |>.symm
  have h := (hf.abs.add hg.abs).norm_rpow_div (ENNReal.ofReal (q - 1))
  rw [ENNReal.toReal_ofReal hq1_pos.le, hq'] at h
  have hrpow : MemLp (fun x ↦ (|f x| + |g x|) ^ (q - 1)) (ENNReal.ofReal (q / (q - 1))) μ :=
    h.ae_eq (ae_of_all _ fun x ↦ by
      dsimp only [Pi.add_apply, Pi.abs_apply]
      rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))])
  have _ : (ENNReal.ofReal (q / (q - 1))).HolderConjugate (ENNReal.ofReal q) :=
    (Real.HolderConjugate.conjExponent (by linarith : 1 < q)).symm.ennrealOfReal
  exact hrpow.integrable_mul hg.abs

private lemma integrable_abs_rpow_sub_two_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq : 2 ≤ q) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    Integrable (fun x ↦ |f x| ^ (q - 2) * f x * g x) μ := by
  have hq_pos : 0 < q := by linarith
  have hmeas : AEStronglyMeasurable (fun x ↦ |f x| ^ (q - 2) * f x * g x) μ :=
    (((continuous_abs.comp_aestronglyMeasurable hf.aestronglyMeasurable).aemeasurable.pow_const
      (q - 2)).mul hf.aestronglyMeasurable.aemeasurable).mul
      hg.aestronglyMeasurable.aemeasurable |>.aestronglyMeasurable
  refine (integrable_rpow_add_mul hq hf hg).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |(|f x| ^ (q - 2) * f x)| = |f x| ^ (q - 1) := by
    have h := abs_mul_abs_rpow_sub_two_eq hq (f x)
    rw [mul_assoc, abs_mul, abs_of_pos hq_pos] at h
    exact mul_left_cancel₀ hq_pos.ne' h
  rw [h1]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) (by linarith [abs_nonneg (g x)]) (by linarith))
    (abs_nonneg _)

private lemma hasDerivAt_integral_abs_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq : 2 ≤ q) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, |f x + t * g x| ^ q ∂μ)
      (q * ∫ x, |f x| ^ (q - 2) * f x * g x ∂μ) 0 := by
  have hq_pos : 0 < q := by linarith
  let F : ℝ → α → ℝ := fun t x ↦ |f x + t * g x| ^ q
  let F' : ℝ → α → ℝ := fun t x ↦ q * |f x + t * g x| ^ (q - 2) * (f x + t * g x) * g x
  let bound : α → ℝ := fun x ↦ q * ((|f x| + |g x|) ^ (q - 1) * |g x|)
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ := Eventually.of_forall fun t ↦
    ((continuous_abs.comp_aestronglyMeasurable (hf.aestronglyMeasurable.add
      (hg.aestronglyMeasurable.const_mul t))).aemeasurable.pow_const q).aestronglyMeasurable
  have hF_int : Integrable (F 0) μ := by
    have h0 : F 0 = fun x ↦ ‖f x‖ ^ (ENNReal.ofReal q).toReal := by
      ext x; simp [F, Real.norm_eq_abs, ENNReal.toReal_ofReal hq_pos.le]
    rw [h0, ← memLp_one_iff_integrable]
    exact hf.norm_rpow (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    have h0 : F' 0 = fun x ↦ q * (|f x| ^ (q - 2) * f x * g x) := by ext x; simp [F', mul_assoc]
    rw [h0]; exact ((integrable_abs_rpow_sub_two_mul hq hf hg).const_mul q).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ ball (0 : ℝ) 1, ‖F' t x‖ ≤ bound x := ae_of_all _ fun x t ht ↦ by
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    have hle : |f x + t * g x| ≤ |f x| + |g x| := calc
      |f x + t * g x| ≤ |f x| + |t * g x| := abs_add_le _ _
      _ = |f x| + |t| * |g x| := by rw [abs_mul]
      _ ≤ |f x| + 1 * |g x| := by gcongr
      _ = |f x| + |g x| := by rw [one_mul]
    calc ‖F' t x‖ = |q * |f x + t * g x| ^ (q - 2) * (f x + t * g x) * g x| := Real.norm_eq_abs _
      _ = |q * |f x + t * g x| ^ (q - 2) * (f x + t * g x)| * |g x| := abs_mul _ _
      _ = (q * |f x + t * g x| ^ (q - 1)) * |g x| := by
          rw [abs_mul_abs_rpow_sub_two_eq hq (f x + t * g x)]
      _ ≤ (q * (|f x| + |g x|) ^ (q - 1)) * |g x| := by gcongr; linarith
      _ = bound x := by dsimp [bound]; ring
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ ball (0 : ℝ) 1, HasDerivAt (F · x) (F' t x) t := by
    refine ae_of_all _ fun x t _ ↦ ?_
    have hline : HasDerivAt (fun s : ℝ ↦ f x + s * g x) (g x) t := by
      simpa using ((hasDerivAt_id t).mul_const (g x)).const_add (f x)
    exact (hasDerivAt_abs_rpow hq (f x + t * g x)).comp t hline
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 zero_lt_one)
    hF_meas hF_int hF'_meas h_bound ((integrable_rpow_add_mul hq hf hg).const_mul q) h_diff).2
  convert hmain using 1
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [F', mul_assoc])

private lemma norm_lp_rpow_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq : 0 < q) (h : Lp ℝ (ENNReal.ofReal q) μ) :
    ‖h‖ ^ q = ∫ x, |h x| ^ q ∂μ := by
  have heq := congrArg ENNReal.toReal <| (Lp.memLp h).eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
  rw [← Lp.norm_def, ENNReal.toReal_ofReal hq.le] at heq
  have hI : 0 ≤ ∫ x, ‖h x‖ ^ q ∂μ := integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hI _)] at heq
  rw [heq, ← Real.rpow_mul hI, inv_mul_cancel₀ hq.ne', Real.rpow_one]
  simp_rw [Real.norm_eq_abs]

private lemma exists_rayleigh_minimizer_of_isCoercive {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (hweak : ∀ seq : ℕ → V, Bornology.IsBounded (range seq) →
      ∃ (u : V) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun n ↦ toWeakSpace ℝ V (seq (φ n))) atTop (𝓝 (toWeakSpace ℝ V u)))
    {S₀ : V →L[ℝ] H} (hS₀_comp : IsCompactOperator S₀) (hS₀_ne : S₀ ≠ 0)
    {B_form : V →L[ℝ] V →L[ℝ] ℝ} (hsymm : ∀ u v, B_form u v = B_form v u)
    (hcoer : IsCoercive B_form) :
    ∃ (lam : ℝ) (u : V), 0 < lam ∧ ‖S₀ u‖ = 1 ∧ B_form u u = lam ∧
      ∀ w : V, S₀ w ≠ 0 → lam ≤ B_form w w / ‖S₀ w‖ ^ 2 := by
  let K : Set V := {w | ‖S₀ w‖ = 1}
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, S₀ w₀ ≠ 0 := by
    simpa only [zero_apply] using DFunLike.ne_iff.mp hS₀_ne
  let u₀ : V := ‖S₀ w₀‖⁻¹ • w₀
  have hu₀K : u₀ ∈ K := by
    change ‖S₀ (‖S₀ w₀‖⁻¹ • w₀)‖ = 1
    rw [S₀.map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀)]
  let E : Set ℝ := {r | ∃ w ∈ K, B_form w w = r}
  have hE_ne : E.Nonempty := ⟨B_form u₀ u₀, u₀, hu₀K, rfl⟩
  have hE_bdd : BddBelow E := ⟨0, by rintro r ⟨w, -, rfl⟩; exact hcoer.apply_self_nonneg w⟩
  let lam := sInf E
  have hseq : ∀ k : ℕ, ∃ w ∈ K, B_form w w < lam + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hlt : lam < lam + 1 / ((k : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    obtain ⟨r, ⟨w, hwK, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hE_ne hlt
    exact ⟨w, hwK, hr⟩
  choose seq hseq_K hseq_lt using hseq
  obtain ⟨c, hc_pos, hc_bound⟩ := id hcoer
  have hseq_bdd : Bornology.IsBounded (range seq) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt ((lam + 1) / c), ?_⟩
    rintro _ ⟨k, rfl⟩
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlt : c * ‖seq k‖ ^ 2 < lam + 1 := calc
      c * ‖seq k‖ ^ 2 = c * ‖seq k‖ * ‖seq k‖ := by ring
      _ ≤ B_form (seq k) (seq k) := hc_bound (seq k)
      _ < lam + 1 / ((k : ℝ) + 1) := hseq_lt k
      _ ≤ lam + 1 := by linarith
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hc_pos).mpr (by linarith))
  obtain ⟨u, φ, hφ_mono, hφ_weak⟩ := hweak seq hseq_bdd
  have huK : u ∈ K := by
    have hnorm := (tendsto_of_isCompactOperator_of_tendsto_toWeakSpace hS₀_comp hφ_weak).norm
    have hconst : (fun k ↦ ‖S₀ (seq (φ k))‖) = fun _ ↦ (1 : ℝ) := funext fun k ↦ hseq_K (φ k)
    rw [hconst] at hnorm
    exact tendsto_nhds_unique hnorm tendsto_const_nhds
  have hlam_le : lam ≤ B_form u u := csInf_le hE_bdd ⟨u, huK, rfl⟩
  have hB_lim : Tendsto (fun k ↦ B_form (seq (φ k)) (seq (φ k))) atTop (𝓝 lam) := by
    have h0 := (tendsto_const_nhds (x := lam)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero, Function.comp_apply] using h0)
      (fun k ↦ csInf_le hE_bdd ⟨seq (φ k), hseq_K (φ k), rfl⟩) (fun k ↦ (hseq_lt (φ k)).le)
  have hB_cross : Tendsto (fun k ↦ B_form (seq (φ k)) u) atTop (𝓝 (B_form u u)) :=
    ((WeakBilin.eval_continuous (topDualPairing ℝ V).flip (B_form.flip u)).tendsto
      (toWeakSpace ℝ V u)).comp hφ_weak
  have hB_lsc : B_form u u ≤ lam := by
    have hdiff_nn : ∀ k, 0 ≤ B_form (seq (φ k)) (seq (φ k)) - 2 * B_form (seq (φ k)) u +
        B_form u u := fun k ↦ by
      have h0 := hcoer.apply_self_nonneg (seq (φ k) - u)
      have hexp : B_form (seq (φ k) - u) (seq (φ k) - u) =
          B_form (seq (φ k)) (seq (φ k)) - 2 * B_form (seq (φ k)) u + B_form u u := by
        simp only [map_sub, sub_apply]; rw [hsymm u (seq (φ k))]; ring
      linarith
    have hlim := (hB_lim.sub (hB_cross.const_mul 2)).add (tendsto_const_nhds (x := B_form u u))
    linarith [ge_of_tendsto hlim (Eventually.of_forall hdiff_nn)]
  have hBuu : B_form u u = lam := le_antisymm hB_lsc hlam_le
  have hu_ne : u ≠ 0 := fun hz ↦ by
    have h1 : ‖S₀ u‖ = 1 := huK; rw [hz, map_zero, norm_zero] at h1; linarith
  have hlam_pos : 0 < lam := calc
    0 < c * ‖u‖ * ‖u‖ := mul_pos (mul_pos hc_pos (norm_pos_iff.mpr hu_ne)) (norm_pos_iff.mpr hu_ne)
    _ ≤ B_form u u := hc_bound u
    _ = lam := hBuu
  refine ⟨lam, u, hlam_pos, huK, hBuu, fun w hw ↦ ?_⟩
  have hwnorm : ‖S₀ (‖S₀ w‖⁻¹ • w)‖ = 1 := by
    rw [S₀.map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hle := csInf_le hE_bdd ⟨‖S₀ w‖⁻¹ • w, hwnorm, rfl⟩
  have hscale : B_form (‖S₀ w‖⁻¹ • w) (‖S₀ w‖⁻¹ • w) = B_form w w / ‖S₀ w‖ ^ 2 := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hne : ‖S₀ w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    field_simp
  rwa [hscale] at hle

private lemma euler_lagrange_of_rayleigh_minimizer_lp {V α : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq_ge : 2 ≤ q) [Fact (1 ≤ ENNReal.ofReal q)]
    (S₀ : V →L[ℝ] Lp ℝ (ENNReal.ofReal q) μ) {B_form : V →L[ℝ] V →L[ℝ] ℝ}
    (hsymm : ∀ u v, B_form u v = B_form v u) {lam : ℝ} {u : V}
    (huK : ‖S₀ u‖ = 1) (hBuu : B_form u u = lam)
    (hmin : ∀ w : V, S₀ w ≠ 0 → lam ≤ B_form w w / ‖S₀ w‖ ^ 2) (v : V) :
    B_form u v = lam * ∫ x, |(S₀ u) x| ^ (q - 2) * (S₀ u) x * (S₀ v) x ∂μ := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_two hq_ge
  let f := ⇑(S₀ u)
  let g := ⇑(S₀ v)
  let I : ℝ → ℝ := fun t ↦ ∫ x, |f x + t * g x| ^ q ∂μ
  let D : ℝ → ℝ := fun t ↦ I t ^ (2 / q)
  let N : ℝ → ℝ := fun t ↦ B_form (u + t • v) (u + t • v)
  let Q : ℝ → ℝ := fun t ↦ N t / D t
  have hI_eq : ∀ t : ℝ, I t = ‖S₀ (u + t • v)‖ ^ q := fun t ↦ by
    rw [norm_lp_rpow_eq_integral hq_pos (S₀ (u + t • v)), map_add, map_smul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (S₀ u) (t • S₀ v), Lp.coeFn_smul t (S₀ v)] with x hadd hsmul
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  have hD_eq : ∀ t : ℝ, D t = ‖S₀ (u + t • v)‖ ^ 2 := fun t ↦ by
    dsimp [D]
    rw [hI_eq t, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hq_pos.ne', Real.rpow_two]
  have hI0 : I 0 = 1 := by rw [hI_eq 0, zero_smul, add_zero, huK, Real.one_rpow]
  have hD0 : D 0 = 1 := by rw [hD_eq 0, zero_smul, add_zero, huK, one_pow]
  have hcont_S : Continuous fun t : ℝ ↦ ‖S₀ (u + t • v)‖ :=
    (S₀.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).norm
  have hpos_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ‖S₀ (u + t • v)‖ :=
    hcont_S.continuousAt.eventually (isOpen_Ioi.mem_nhds (by
      change 0 < ‖S₀ (u + (0 : ℝ) • v)‖; rw [zero_smul, add_zero, huK]; exact zero_lt_one))
  have hQ_min : IsLocalMin Q 0 := hpos_nhds.mono fun t ht ↦ by
    simpa [Q, N, hD0, div_one, hBuu, hD_eq t] using hmin (u + t • v) (norm_pos_iff.mp ht)
  have hN_deriv : HasDerivAt N (2 * B_form u v) 0 := by
    have hN_eq : N = fun t : ℝ ↦ B_form u u + 2 * B_form u v * t + B_form v v * t ^ 2 := by
      ext t; simp only [N, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rw [hsymm v u]; ring
    rw [hN_eq]
    have hd := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * B_form u v)).const_add
      (B_form u u)).add (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (B_form v v))
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)).congr_deriv (by simp)
  have hI_deriv : HasDerivAt I (q * ∫ x, |f x| ^ (q - 2) * f x * g x ∂μ) 0 :=
    hasDerivAt_integral_abs_rpow hq_ge (Lp.memLp (S₀ u)) (Lp.memLp (S₀ v))
  have hD_deriv : HasDerivAt D (2 * ∫ x, |f x| ^ (q - 2) * f x * g x ∂μ) 0 := by
    have hpow := hI_deriv.rpow_const (p := 2 / q) (Or.inl (by rw [hI0]; exact one_ne_zero))
    refine hpow.congr_deriv ?_; rw [hI0, Real.one_rpow, mul_one]; field_simp [hq_pos.ne']
  have hQ_deriv : HasDerivAt Q
      ((2 * B_form u v * 1 - lam * (2 * ∫ x, |f x| ^ (q - 2) * f x * g x ∂μ)) / 1 ^ 2) 0 := by
    have hN0 : N 0 = lam := by simp [N, hBuu]
    have hdiv := hN_deriv.div hD_deriv (by rw [hD0]; exact one_ne_zero)
    rw [hN0, hD0] at hdiv; exact hdiv
  have hzero : (2 * B_form u v * 1 - lam * (2 * ∫ x, |f x| ^ (q - 2) * f x * g x ∂μ)) / 1 ^ 2 = 0 :=
    hQ_deriv.deriv ▸ hQ_min.deriv_eq_zero
  linarith

private lemma integral_abs_rpow_congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} {f₁ f₂ g₁ g₂ : α → ℝ} (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[μ] g₂) :
    ∫ x, |f₁ x| ^ (q - 2) * f₁ x * g₁ x ∂μ = ∫ x, |f₂ x| ^ (q - 2) * f₂ x * g₂ x ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x hfx hgx
  rw [hfx, hgx]

private lemma exists_semilinear_eigenpair_of_eq {d : ℕ} (hd : 2 < d) {q : ℝ}
    (hq_ge : 2 ≤ q) (hq_lt : q < 2 * (d : ℝ) / ((d : ℝ) - 2))
    (B₁ : Opens (EuclideanSpace ℝ (Fin d)))
    (hB₁ : (B₁ : Set (EuclideanSpace ℝ (Fin d))) = Metric.ball 0 1)
    (B_form : W1p0 volume B₁ 2 →L[ℝ] W1p0 volume B₁ 2 →L[ℝ] ℝ)
    (hsymm : ∀ u v, B_form u v = B_form v u) (hcoer : IsCoercive B_form) :
    ∃ (lam : ℝ) (u : W1p0 volume B₁ 2),
      0 < lam ∧ MemLp (W1p.value (u : W1p volume B₁ 2)) (ENNReal.ofReal q) (volume.restrict B₁) ∧
      eLpNorm (W1p.value (u : W1p volume B₁ 2)) (ENNReal.ofReal q) (volume.restrict B₁) = 1 ∧
      ∫ x in B₁, |W1p.value (u : W1p volume B₁ 2) x| ^ q = 1 ∧ B_form u u = lam ∧
      ∀ v : W1p0 volume B₁ 2, B_form u v = lam * ∫ x in B₁,
        |W1p.value (u : W1p volume B₁ 2) x| ^ (q - 2) *
          W1p.value (u : W1p volume B₁ 2) x * W1p.value (v : W1p volume B₁ 2) x := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_two hq_ge
  let _ : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_two.trans hq_ge)⟩
  refine (exists_compact_subcritical_embedding_of_eq hd hq_ge hq_lt B₁ hB₁).elim fun S hS ↦ ?_
  let incl : W1p0 volume B₁ 2 →L[ℝ] W1p volume B₁ 2 :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_subtype_val }
  let S₀ := S.comp incl
  have hS₀_ae : ∀ w : W1p0 volume B₁ 2,
      S₀ w =ᵐ[volume.restrict B₁] W1p.value (w : W1p volume B₁ 2) := fun w ↦ hS.2 w
  have hS₀_ne : S₀ ≠ 0 := fun hz ↦ by
    obtain ⟨w₀, hw₀_ne⟩ := W1p0.exists_value_ne_zero (mu := volume) (Omega := B₁) (p := 2)
      (by rw [hB₁]; exact ⟨0, mem_ball_self zero_lt_one⟩)
    have h0 : S₀ w₀ = 0 := by rw [hz, zero_apply]
    have h0_ae : (S₀ w₀ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict B₁] 0 := by
      rw [h0]; exact Lp.coeFn_zero ℝ (ENNReal.ofReal q) _
    exact hw₀_ne <| Lp.ext <| (hS₀_ae w₀).symm.trans <| h0_ae.trans (Lp.coeFn_zero ℝ 2 _).symm
  have hweak : ∀ seq : ℕ → W1p0 volume B₁ 2, Bornology.IsBounded (range seq) →
      ∃ (u : W1p0 volume B₁ 2) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun n ↦ toWeakSpace ℝ (W1p0 volume B₁ 2) (seq (φ n))) atTop
          (𝓝 (toWeakSpace ℝ (W1p0 volume B₁ 2) u)) := fun _ hb ↦
    W1p0.exists_subseq_tendsto_toWeakSpace (mu := volume) (Omega := B₁) (p := 2)
      (by norm_num) (by norm_num) hb
  refine (exists_rayleigh_minimizer_of_isCoercive hweak (hS.1.comp_clm incl) hS₀_ne hsymm
    hcoer).elim fun lam h ↦ h.elim fun u hu ↦ ?_
  have heLp_u : eLpNorm (W1p.value (u : W1p volume B₁ 2)) (ENNReal.ofReal q) (volume.restrict B₁) =
      1 := by
    rw [← eLpNorm_congr_ae (hS₀_ae u), ← Lp.eNorm_def]
    have h2 : ‖S₀ u‖ₑ = ENNReal.ofReal 1 := by rw [← ofReal_norm, hu.2.1]
    simpa [ENNReal.ofReal_one] using h2
  have hint_u : ∫ x in B₁, |W1p.value (u : W1p volume B₁ 2) x| ^ q = 1 := by
    have hS_int := norm_lp_rpow_eq_integral hq_pos (S₀ u)
    rw [hu.2.1, Real.one_rpow] at hS_int
    rw [hS_int]
    refine integral_congr_ae ?_
    filter_upwards [hS₀_ae u] with x hx
    rw [hx]
  refine ⟨lam, u, hu.1, (Lp.memLp (S₀ u)).ae_eq (hS₀_ae u), heLp_u, hint_u, hu.2.2.1, fun v ↦ ?_⟩
  have hel := euler_lagrange_of_rayleigh_minimizer_lp hq_ge S₀ hsymm hu.2.1 hu.2.2.1 hu.2.2.2 v
  exact hel.trans (congrArg (lam * ·) (integral_abs_rpow_congr_ae (hS₀_ae u) (hS₀_ae v)))

/-- **Abstract semilinear minimization on the unit ball**: for `d > 2`, `2 ≤ q < 2d / (d - 2)`,
and any symmetric coercive continuous bilinear form `B` on `W^{1,2}_0(B_1)`, there exist `λ > 0`
and `u ∈ W^{1,2}_0(B_1)` with `‖u‖_{L^q(B_1)} = 1`, `B(u, u) = λ`, and
`B(u, v) = λ ∫_{B_1} |u|^{q-2} u v` for all `v ∈ W^{1,2}_0(B_1)`. -/
theorem exists_semilinear_eigenpair_of_isCoercive_ball {d : ℕ} (hd : 2 < d) {q : ℝ}
    (hq_ge : 2 ≤ q) (hq_lt : q < 2 * (d : ℝ) / ((d : ℝ) - 2)) :
    let B₁ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∀ B_form : W1p0 volume B₁ 2 →L[ℝ] W1p0 volume B₁ 2 →L[ℝ] ℝ,
      (∀ u v, B_form u v = B_form v u) → IsCoercive B_form →
      ∃ (lam : ℝ) (u : W1p0 volume B₁ 2),
        0 < lam ∧ MemLp (W1p.value (u : W1p volume B₁ 2)) (ENNReal.ofReal q) (volume.restrict B₁) ∧
        eLpNorm (W1p.value (u : W1p volume B₁ 2)) (ENNReal.ofReal q) (volume.restrict B₁) = 1 ∧
        ∫ x in B₁, |W1p.value (u : W1p volume B₁ 2) x| ^ q = 1 ∧ B_form u u = lam ∧
        ∀ v : W1p0 volume B₁ 2, B_form u v = lam * ∫ x in B₁,
          |W1p.value (u : W1p volume B₁ 2) x| ^ (q - 2) *
            W1p.value (u : W1p volume B₁ 2) x * W1p.value (v : W1p volume B₁ 2) x :=
  fun B_form hsymm hcoer ↦ exists_semilinear_eigenpair_of_eq hd hq_ge hq_lt _ rfl B_form hsymm hcoer

private lemma exists_isCoercive_laplacian_ball {d : ℕ} (hd : 0 < d)
    (B₁ : Opens (EuclideanSpace ℝ (Fin d)))
    (hB₁ : (B₁ : Set (EuclideanSpace ℝ (Fin d))) = Metric.ball 0 1) :
    ∃ hcoeff : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)
        ((0 : EuclideanSpace ℝ (Fin d) → ℝ) x)) ⊤
        (volume.restrict (B₁ : Set (EuclideanSpace ℝ (Fin d)))),
      IsCoercive (energyFormH1L0 hcoeff) := by
  rcases d with _ | m
  · omega
  exact exists_isCoercive_laplacian_of_isBounded (hB₁ ▸ isBounded_ball)

/-- **Weak solution of `-Δu = λ |u|^{q-2} u` on the unit ball**: for `d > 2` and
`2 ≤ q < 2d / (d - 2)`, there exist `λ > 0` and `u ∈ W^{1,2}_0(B_1)` with `‖u‖_{L^q(B_1)} = 1`
such that `∫_{B_1} ⟪∇u, ∇v⟫ = λ ∫_{B_1} |u|^{q-2} u v` for all `v ∈ W^{1,2}_0(B_1)`. -/
theorem exists_weakSolution_semilinear_dirichlet_ball {d : ℕ} (hd : 2 < d) {q : ℝ}
    (hq_ge : 2 ≤ q) (hq_lt : q < 2 * (d : ℝ) / ((d : ℝ) - 2)) :
    let B₁ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ (lam : ℝ) (u : W1p0 volume B₁ 2),
      0 < lam ∧ MemLp (W1p.value (u : W1p volume B₁ 2)) (ENNReal.ofReal q) (volume.restrict B₁) ∧
      eLpNorm (W1p.value (u : W1p volume B₁ 2)) (ENNReal.ofReal q) (volume.restrict B₁) = 1 ∧
      ∫ x in B₁, |W1p.value (u : W1p volume B₁ 2) x| ^ q = 1 ∧
      ∀ v : W1p0 volume B₁ 2, ∫ x in B₁,
        ⟪W1p.gradient (u : W1p volume B₁ 2) x, W1p.gradient (v : W1p volume B₁ 2) x⟫_ℝ =
          lam * ∫ x in B₁, |W1p.value (u : W1p volume B₁ 2) x| ^ (q - 2) *
            W1p.value (u : W1p volume B₁ 2) x * W1p.value (v : W1p volume B₁ 2) x := by
  intro B₁
  refine (exists_isCoercive_laplacian_ball (by omega : 0 < d) B₁ rfl).elim fun hcoeff hcoer ↦ ?_
  have hsymm : ∀ u v : W1p0 volume B₁ 2,
      energyFormH1L0 hcoeff u v = energyFormH1L0 hcoeff v u := fun u v ↦ by
    rw [energyFormH1L0_apply, energyFormH1L0_apply]
    exact energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one)
      (u : W1p volume B₁ 2) (v : W1p volume B₁ 2)
  refine (exists_semilinear_eigenpair_of_eq hd hq_ge hq_lt B₁ rfl (energyFormH1L0 hcoeff)
    hsymm hcoer).elim fun lam h ↦ h.elim fun u hu ↦
    ⟨lam, u, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, fun v ↦ ?_⟩
  have hv := hu.2.2.2.2.2 v
  rwa [energyFormH1L0_apply, energyFormH1_one_zero_zero_eq_inner, L2.inner_def] at hv

/-- **Weak solution of `-Δu + u = λ |u|^{q-2} u` on the unit ball**: for `d > 2` and
`2 ≤ q < 2d / (d - 2)`, there exist `λ > 0` and `u ∈ W^{1,2}_0(B_1)` with `‖u‖_{L^q(B_1)} = 1`
such that `∫_{B_1} (⟪∇u, ∇v⟫ + u v) = λ ∫_{B_1} |u|^{q-2} u v` for all `v ∈ W^{1,2}_0(B_1)`. -/
theorem exists_weakSolution_semilinear_shifted_ball {d : ℕ} (hd : 2 < d) {q : ℝ}
    (hq_ge : 2 ≤ q) (hq_lt : q < 2 * (d : ℝ) / ((d : ℝ) - 2)) :
    let B₁ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ (lam : ℝ) (u : W1p0 volume B₁ 2),
      0 < lam ∧ MemLp (W1p.value (u : W1p volume B₁ 2)) (ENNReal.ofReal q) (volume.restrict B₁) ∧
      eLpNorm (W1p.value (u : W1p volume B₁ 2)) (ENNReal.ofReal q) (volume.restrict B₁) = 1 ∧
      ∫ x in B₁, |W1p.value (u : W1p volume B₁ 2) x| ^ q = 1 ∧
      ∀ v : W1p0 volume B₁ 2, ∫ x in B₁, (⟪W1p.gradient (u : W1p volume B₁ 2) x,
          W1p.gradient (v : W1p volume B₁ 2) x⟫_ℝ +
        W1p.value (u : W1p volume B₁ 2) x * W1p.value (v : W1p volume B₁ 2) x) =
        lam * ∫ x in B₁, |W1p.value (u : W1p volume B₁ 2) x| ^ (q - 2) *
          W1p.value (u : W1p volume B₁ 2) x * W1p.value (v : W1p volume B₁ 2) x := by
  intro B₁
  let B_form : W1p0 volume B₁ 2 →L[ℝ] W1p0 volume B₁ 2 →L[ℝ] ℝ := innerSL ℝ
  have hsymm : ∀ u v : W1p0 volume B₁ 2, B_form u v = B_form v u := fun u v ↦ by
    change ⟪u, v⟫_ℝ = ⟪v, u⟫_ℝ; exact real_inner_comm v u
  have hcoer : IsCoercive B_form := ⟨1, one_pos, fun u ↦ by
    change 1 * ‖u‖ * ‖u‖ ≤ ⟪u, u⟫_ℝ; rw [real_inner_self_eq_norm_sq]; nlinarith⟩
  refine (exists_semilinear_eigenpair_of_eq hd hq_ge hq_lt B₁ rfl B_form hsymm hcoer).elim
    fun lam h ↦ h.elim fun u hu ↦ ⟨lam, u, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, fun v ↦ ?_⟩
  have hinner : B_form u v = ∫ x in B₁,
      (⟪W1p.gradient (u : W1p volume B₁ 2) x, W1p.gradient (v : W1p volume B₁ 2) x⟫_ℝ +
        W1p.value (u : W1p volume B₁ 2) x * W1p.value (v : W1p volume B₁ 2) x) := by
    change ⟪(u : Sobolev1JetLp volume B₁ 2), (v : Sobolev1JetLp volume B₁ 2)⟫_ℝ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [W1p.coe_ae_eq_toLp_value_gradient (u : W1p volume B₁ 2),
      W1p.coe_ae_eq_toLp_value_gradient (v : W1p volume B₁ 2)] with x hux hvx
    rw [hux, hvx, WithLp.prod_inner_apply]
    dsimp only
    rw [add_comm]
    congr 1
    exact mul_comm _ _
  exact hinner.symm.trans (hu.2.2.2.2.2 v)

end SemilinearBall

end EllipticPDE
