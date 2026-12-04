/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.AnalyticPerturbation.Resolvent
public import PaperLib.Analysis.Spectral.CollectivelyCompact
public import PaperLib.Analysis.Spectral.DNRApproximation.Basic
public import PaperLib.Analysis.Spectral.DNRApproximation.RieszTransfer
public import PaperLib.Analysis.Spectral.RieszPerturbation

import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Descloux–Nassif–Rappaz Operator-Norm and Spectral Convergence Theorems

This module proves the core Descloux–Nassif–Rappaz (DNR) convergence theorems for non-compact
and degenerate-mass variational discretizations:

* `dnrExtendedOp`, `tendsto_dnrExtendedOp_of_p1_p2`: constructs the DNR extended discrete
  operator `T̂ = J ∘ T_h ∘ P : V →L[ℝ] V` and proves full operator-norm convergence `‖T̂_i - T‖ → 0`
  from `(P1)` and `(P2)` using compactness and `a`-symmetry of `T`.
* `dnr_eigenvalue_convergence`, `dnr_no_spurious_eigenvalues`: proves spectral convergence with
  exact algebraic/geometric multiplicity for nonzero eigenvalues of `T` and absence of spurious
  eigenvalues on compact sets avoiding the spectrum of `T`.
* `dnr_variational_eigenvalue_convergence`: transfers the operator theorem to Problem 1 vs.
  Problem 5 on `K_{b,h}^\perp`, establishing multiplicity-preserving eigenvalue convergence and
  absence of spurious modes on compact positive intervals `[c, d] ⊆ (0, ∞)`.

## Main declarations

* `ContinuousLinearMap.dnrExtendedOp`, `ContinuousLinearMap.dnrExtendedOp_apply`,
  `ContinuousLinearMap.tendsto_dnrExtendedOp_of_p1_p2`.
* `ContinuousLinearMap.dnr_eigenvalue_convergence`,
  `ContinuousLinearMap.dnr_no_spurious_eigenvalues`,
  `ContinuousLinearMap.dnr_variational_eigenvalue_convergence`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology TauCeti TauCeti.Contour
open scoped BigOperators InnerProductSpace Real

namespace ContinuousLinearMap

section DNROperatorConvergence

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The DNR extended discrete operator `T̂ = J ∘ T_h ∘ P : V →L[ℝ] V`, where `J : W →L[ℝ] V` is the
subspace inclusion and `P : V →L[ℝ] W` is the `a`-orthogonal projection onto the closed subspace
`W ≤ V`. -/
def dnrExtendedOp {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a) (hsymm : ∀ u v : V, a u v = a v u)
    {W : Submodule ℝ V} (hW : IsClosed (W : Set V)) (Th : W →L[ℝ] W) : V →L[ℝ] V :=
  W.subtypeL.comp (Th.comp (coerciveOrthProjSub ha hsymm hW))

@[simp]
theorem dnrExtendedOp_apply {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (hsymm : ∀ u v : V, a u v = a v u) {W : Submodule ℝ V} (hW : IsClosed (W : Set V))
    (Th : W →L[ℝ] W) (v : V) :
    dnrExtendedOp ha hsymm hW Th v = Th (coerciveOrthProjSub ha hsymm hW v) := rfl

private lemma tendsto_comp_compact_zero_of_strong {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {ι : Type*} {l : Filter ι} {B : ι → X →L[ℝ] X}
    {M : ℝ} (hM : ∀ᶠ i in l, ‖B i‖ ≤ M) {K : X →L[ℝ] X} (hK : IsCompactOperator K)
    (hstrong : ∀ x : X, Tendsto (fun i ↦ B i (K x)) l (𝓝 0)) :
    Tendsto (fun i ↦ ‖(B i).comp K‖) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K_cpt, hK_cpt, hK_sub⟩ := hK.image_closedBall_subset_compact 1
  have hS_tot : TotallyBounded ((K : X → X) '' Metric.closedBall 0 1) :=
    hK_cpt.totallyBounded.subset hK_sub
  have hM0_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let δ : ℝ := ε / (3 * max M 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := Metric.finite_approx_of_totallyBounded hS_tot δ hδ
  have hfin_lim : ∀ᶠ i in l, ∀ y ∈ t, ‖B i y‖ < ε / 3 := by
    rw [Filter.eventually_all_finite ht_fin]
    intro y hy
    obtain ⟨x, -, rfl⟩ := ht_sub hy
    exact (tendsto_norm_zero.comp (hstrong x)).eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hM, hfin_lim] with i hi_M hi_t
  rw [dist_zero_right, norm_norm]
  refine lt_of_le_of_lt (opNorm_le_bound _ (by positivity : (0 : ℝ) ≤ (2 / 3) * ε) fun x ↦ ?_)
    (by linarith)
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, norm_zero, mul_zero]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : X := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
    have hu_mem : K u ∈ (K : X → X) '' Metric.closedBall 0 1 :=
      ⟨u, mem_closedBall_zero_iff.mpr hu_norm.le, rfl⟩
    obtain ⟨y, hy_t, hy_ball⟩ := mem_iUnion₂.mp (ht_cov hu_mem)
    have hdist : ‖K u - y‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
    have hBu : ‖B i (K u)‖ ≤ (2 / 3) * ε := by
      calc ‖B i (K u)‖ = ‖B i y + B i (K u - y)‖ := by congr 1; rw [← map_add]; simp
        _ ≤ ‖B i y‖ + ‖B i (K u - y)‖ := norm_add_le _ _
        _ ≤ ε / 3 + max M 1 * δ := by
            refine add_le_add (hi_t y hy_t).le ?_
            exact ((B i).le_opNorm _).trans
              (mul_le_mul (hi_M.trans (le_max_left _ _)) hdist.le (norm_nonneg _) hM0_pos.le)
        _ = (2 / 3) * ε := by dsimp only [δ]; field_simp [hM0_pos.ne']; ring
    have hxu : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hx_pos.ne']
    rw [comp_apply]
    conv_lhs => rw [hxu, map_smul, map_smul, norm_smul, Real.norm_of_nonneg hx_pos.le]
    calc ‖x‖ * ‖B i (K u)‖ ≤ ‖x‖ * ((2 / 3) * ε) :=
          mul_le_mul_of_nonneg_left hBu hx_pos.le
      _ = (2 / 3) * ε * ‖x‖ := by ring

/-- **DNR Theorem (Operator-norm convergence from P1 and P2).** If `T` is compact and
`a`-symmetric, `W i` are closed subspaces, and `(P1)` and `(P2)` hold along `l`, then the extended
operators `T̂_i = J_i ∘ T_{h,i} ∘ P_i` converge to `T` in operator norm. -/
theorem tendsto_dnrExtendedOp_of_p1_p2 {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (hsymm : ∀ u v : V, a u v = a v u) {T : V →L[ℝ] V} (hTc : IsCompactOperator T)
    (hTs : ∀ u v : V, a (T u) v = a u (T v)) {ι : Type*} {l : Filter ι}
    {W : ι → Submodule ℝ V} (hW : ∀ i, IsClosed (W i : Set V))
    (Th : ∀ i, W i →L[ℝ] W i)
    (hP1 : ∀ ε > 0, ∀ᶠ i in l, ∀ f : W i, ‖T (f : V) - (Th i f : V)‖ ≤ ε * ‖(f : V)‖)
    (hP2 : ∀ f : V, ∀ ε > 0, ∀ᶠ i in l, ∃ w ∈ W i, ‖T f - w‖ < ε) :
    Tendsto (fun i ↦ dnrExtendedOp ha hsymm (hW i) (Th i)) l (𝓝 T) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨C_P, hCP_pos, hCP⟩ := norm_coerciveOrthProj_le ha hsymm
  obtain ⟨C_cea, hCcea_pos, hCcea⟩ := norm_sub_coerciveOrthProj_le ha hsymm
  have hterm1 : Tendsto (fun i ↦
      ‖dnrExtendedOp ha hsymm (hW i) (Th i) - T.comp (coerciveOrthProj ha hsymm (hW i))‖)
      l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hP1 (ε / (2 * C_P)) (by positivity)] with i hi
    rw [dist_zero_right, norm_norm]
    refine lt_of_le_of_lt (opNorm_le_bound _ (by positivity : (0 : ℝ) ≤ ε / 2) fun v ↦ ?_)
      (half_lt_self hε)
    rw [sub_apply, dnrExtendedOp_apply, comp_apply, norm_sub_rev]
    have hPsub := hi (coerciveOrthProjSub ha hsymm (hW i) v)
    rw [coe_coerciveOrthProjSub_apply] at hPsub
    calc ‖T (coerciveOrthProj ha hsymm (hW i) v) -
            (Th i (coerciveOrthProjSub ha hsymm (hW i) v) : V)‖
        ≤ (ε / (2 * C_P)) * ‖coerciveOrthProj ha hsymm (hW i) v‖ := hPsub
      _ ≤ (ε / (2 * C_P)) * (C_P * ‖v‖) := by gcongr; exact hCP (hW i) v
      _ = (ε / 2) * ‖v‖ := by field_simp [hCP_pos.ne']
  have hterm2 : Tendsto (fun i ↦
      ‖T.comp (ContinuousLinearMap.id ℝ V - coerciveOrthProj ha hsymm (hW i))‖) l (𝓝 0) := by
    let e := CoerciveEnergySpace.energyEquiv a ha hsymm
    let T_E : CoerciveEnergySpace a ha hsymm →L[ℝ] CoerciveEnergySpace a ha hsymm :=
      e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)
    have hTE_comp : IsCompactOperator T_E :=
      (hTc.comp_clm e.symm.toContinuousLinearMap).clm_comp e.toContinuousLinearMap
    have hTE_self : IsSelfAdjoint T_E := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      change a (T x.toVal) y.toVal = a x.toVal (T y.toVal)
      exact hTs x.toVal y.toVal
    let P_E : ι → CoerciveEnergySpace a ha hsymm →L[ℝ] CoerciveEnergySpace a ha hsymm := fun i ↦
      e.toContinuousLinearMap.comp
        ((coerciveOrthProj ha hsymm (hW i)).comp e.symm.toContinuousLinearMap)
    let Q_E : ι → CoerciveEnergySpace a ha hsymm →L[ℝ] CoerciveEnergySpace a ha hsymm := fun i ↦
      ContinuousLinearMap.id ℝ (CoerciveEnergySpace a ha hsymm) - P_E i
    have hPE_self : ∀ i, IsSelfAdjoint (P_E i) := fun i ↦ by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      change a (coerciveOrthProj ha hsymm (hW i) x.toVal) y.toVal =
        a x.toVal (coerciveOrthProj ha hsymm (hW i) y.toVal)
      let p := coerciveOrthProj ha hsymm (hW i)
      have h1 : a (x.toVal - p x.toVal) (p y.toVal) = 0 :=
        apply_sub_coerciveOrthProj_eq_zero ha hsymm (hW i) x.toVal
          (coerciveOrthProj_mem ha hsymm (hW i) y.toVal)
      have h2 : a (y.toVal - p y.toVal) (p x.toVal) = 0 :=
        apply_sub_coerciveOrthProj_eq_zero ha hsymm (hW i) y.toVal
          (coerciveOrthProj_mem ha hsymm (hW i) x.toVal)
      rw [map_sub, sub_apply] at h1 h2
      have h2' : a (p x.toVal) y.toVal - a (p x.toVal) (p y.toVal) = 0 := by
        rwa [hsymm (p x.toVal) y.toVal, hsymm (p x.toVal) (p y.toVal)]
      linarith
    have hQE_self : ∀ i, IsSelfAdjoint (Q_E i) := fun i ↦
      IsSelfAdjoint.sub (by simp [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]) (hPE_self i)
    have hQE_norm : ∀ i, ‖Q_E i‖ ≤ 1 := fun i ↦ by
      refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), CoerciveEnergySpace.norm_sq_eq,
        CoerciveEnergySpace.norm_sq_eq]
      have hQx_val : (Q_E i x).toVal =
          x.toVal - coerciveOrthProj ha hsymm (hW i) x.toVal := rfl
      rw [hQx_val]
      let p := coerciveOrthProj ha hsymm (hW i) x.toVal
      have h0 : a (x.toVal - p) p = 0 :=
        apply_sub_coerciveOrthProj_eq_zero ha hsymm (hW i) x.toVal
          (coerciveOrthProj_mem ha hsymm (hW i) x.toVal)
      have hsplit : a x.toVal x.toVal = a p p + a (x.toVal - p) (x.toVal - p) := by
        have h1 : a x.toVal p = a p p := by rw [map_sub, sub_apply] at h0; linarith
        have h2 : a p (x.toVal - p) = 0 := by rw [hsymm]; exact h0
        have hx : x.toVal = p + (x.toVal - p) := by abel
        conv_lhs => rw [hx]
        simp only [map_add, add_apply, h0, h2, add_zero, zero_add]
      obtain ⟨α, hα, hcoer⟩ := ha
      have hnn : 0 ≤ a p p := le_trans (by positivity) (hcoer p)
      linarith
    have hQE_strong : ∀ x : CoerciveEnergySpace a ha hsymm,
        Tendsto (fun i ↦ Q_E i (T_E x)) l (𝓝 0) := by
      intro x
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hP2 x.toVal (ε / (C_cea * (‖e.toContinuousLinearMap‖ + 1)))
          (by positivity)] with i ⟨w, hw_mem, hTw⟩
      rw [dist_zero_right]
      have hQx : Q_E i (T_E x) = e (T x.toVal - coerciveOrthProj ha hsymm (hW i) (T x.toVal)) :=
        CoerciveEnergySpace.ext rfl
      rw [hQx]
      calc ‖e (T x.toVal - coerciveOrthProj ha hsymm (hW i) (T x.toVal))‖
          ≤ ‖e.toContinuousLinearMap‖ *
              ‖T x.toVal - coerciveOrthProj ha hsymm (hW i) (T x.toVal)‖ :=
            e.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖e.toContinuousLinearMap‖ * (C_cea * ‖T x.toVal - w‖) :=
            mul_le_mul_of_nonneg_left (hCcea (hW i) (T x.toVal) w hw_mem) (norm_nonneg _)
        _ < (‖e.toContinuousLinearMap‖ + 1) *
              (C_cea * (ε / (C_cea * (‖e.toContinuousLinearMap‖ + 1)))) := by
            have h1 : ‖e.toContinuousLinearMap‖ < ‖e.toContinuousLinearMap‖ + 1 := lt_add_one _
            have h2 : C_cea * ‖T x.toVal - w‖ <
                C_cea * (ε / (C_cea * (‖e.toContinuousLinearMap‖ + 1))) :=
              mul_lt_mul_of_pos_left hTw hCcea_pos
            have hpos_rhs : 0 < C_cea * (ε / (C_cea * (‖e.toContinuousLinearMap‖ + 1))) :=
              mul_pos hCcea_pos (div_pos hε (mul_pos hCcea_pos (by positivity)))
            exact (mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)).trans_lt
              (mul_lt_mul_of_pos_right h1 hpos_rhs)
        _ = ε := by
            have hne : ‖e.toContinuousLinearMap‖ + 1 ≠ 0 := by positivity
            field_simp [hCcea_pos.ne', hne]
    have hQET : Tendsto (fun i ↦ ‖(Q_E i).comp T_E‖) l (𝓝 0) :=
      tendsto_comp_compact_zero_of_strong (.of_forall hQE_norm) hTE_comp hQE_strong
    have hTEQ_eq : ∀ i, ‖T_E.comp (Q_E i)‖ = ‖(Q_E i).comp T_E‖ := fun i ↦ by
      have hadj : adjoint (T_E.comp (Q_E i)) = (Q_E i).comp T_E := by
        rw [adjoint_comp, hTE_self.adjoint_eq, (hQE_self i).adjoint_eq]
      rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (T_E.comp (Q_E i)), hadj]
    have hTEQ : Tendsto (fun i ↦ ‖T_E.comp (Q_E i)‖) l (𝓝 0) := by
      simpa only [hTEQ_eq] using hQET
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (by simpa using (hTEQ.const_mul (‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖)))
    have hfac : T.comp (ContinuousLinearMap.id ℝ V - coerciveOrthProj ha hsymm (hW i)) =
        e.symm.toContinuousLinearMap.comp ((T_E.comp (Q_E i)).comp e.toContinuousLinearMap) := by
      ext v
      simp [T_E, Q_E, P_E]
    rw [hfac]
    calc ‖e.symm.toContinuousLinearMap.comp ((T_E.comp (Q_E i)).comp e.toContinuousLinearMap)‖
        ≤ ‖e.symm.toContinuousLinearMap‖ * ‖(T_E.comp (Q_E i)).comp e.toContinuousLinearMap‖ :=
          opNorm_comp_le _ _
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * (‖T_E.comp (Q_E i)‖ * ‖e.toContinuousLinearMap‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
      _ = ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖ * ‖T_E.comp (Q_E i)‖ := by ring
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (by rw [← add_zero (0 : ℝ)]; exact hterm1.add hterm2)
  have hsplit : dnrExtendedOp ha hsymm (hW i) (Th i) - T =
      (dnrExtendedOp ha hsymm (hW i) (Th i) - T.comp (coerciveOrthProj ha hsymm (hW i))) -
        T.comp (ContinuousLinearMap.id ℝ V - coerciveOrthProj ha hsymm (hW i)) := by
    ext v; simp [sub_eq_add_neg]
  rw [hsplit]
  exact norm_sub_le _ _

/-- **DNR Eigenvalue & Multiplicity Convergence Theorem (`th:DNRI`, operator form).**
Let `T : V →L[ℝ] V` be compact and `a`-symmetric, let `W i ≤ V` be closed subspaces, and let
`Th i : W i →L[ℝ] W i` be compact and `a_i`-symmetric (for some coercive symmetric bilinear form
`a_i` on `W i`) satisfying `(P1)` and `(P2)` along a filter `l`. Then for any nonzero
eigenvalue `μ ≠ 0` of `T` of multiplicity `m`, there exists `r₀ > 0` such that for all `0 < ε ≤ r₀`,
eventually along `l`, the nonzero eigenvalues of `Th i` inside `(μ - ε, μ + ε)` form a nonempty
finite set whose geometric multiplicities sum to `m`. -/
theorem dnr_eigenvalue_convergence {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (hsymm : ∀ u v : V, a u v = a v u) {T : V →L[ℝ] V} (hTc : IsCompactOperator T)
    (hTs : ∀ u v : V, a (T u) v = a u (T v)) {ι : Type*} {l : Filter ι}
    {W : ι → Submodule ℝ V} (hW : ∀ i, IsClosed (W i : Set V))
    (ai : ∀ i, W i →L[ℝ] W i →L[ℝ] ℝ) (hai : ∀ i, IsCoercive (ai i))
    (hai_symm : ∀ i, ∀ u v : W i, ai i u v = ai i v u)
    (Th : ∀ i, W i →L[ℝ] W i) (hThc : ∀ i, IsCompactOperator (Th i))
    (hThs : ∀ i, ∀ u v : W i, ai i (Th i u) v = ai i u (Th i v))
    (hP1 : ∀ ε > 0, ∀ᶠ i in l, ∀ f : W i, ‖T (f : V) - (Th i f : V)‖ ≤ ε * ‖(f : V)‖)
    (hP2 : ∀ f : V, ∀ ε > 0, ∀ᶠ i in l, ∃ w ∈ W i, ‖T f - w‖ < ε)
    {μ : ℝ} (hμ0 : μ ≠ 0) (heig : Module.End.HasEigenvalue T.toLinearMap μ) :
    ∃ r₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ r₀ →
      ∀ᶠ i in l,
        ∃ S : Finset ℝ,
          (S : Set ℝ) = {ν : ℝ | ν ∈ Metric.ball μ ε ∧
            Module.End.HasEigenvalue (Th i).toLinearMap ν} ∧
          S.Nonempty ∧
          ∑ ν ∈ S, Module.finrank ℝ (Module.End.eigenspace (Th i).toLinearMap ν) =
            Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ) := by
  classical
  obtain ⟨r₀, hr₀, _, hiso⟩ := exists_closedBall_iso_of_isCompact_of_ne_zero hTc hμ0 heig
  refine ⟨r₀ / 2, half_pos hr₀, fun ε hε0 hεr₀ ↦ ?_⟩
  let C : Cycle := circleCycle (μ : ℂ) ε
  have hball_open : Metric.ball (μ : ℂ) r₀ ∩ (T.complexifyL2.toLinearMap.toPMap ⊤).spectrum =
      {(μ : ℂ)} := by
    rw [spectrum_toPMap_top]
    ext z; simp only [mem_inter_iff, Metric.mem_ball, mem_singleton_iff]
    refine ⟨fun ⟨hzb, hzs⟩ ↦ by rw [← mem_singleton_iff, ← hiso]; exact ⟨hzb.le, hzs⟩,
      fun h ↦ by
        subst h
        have hmem : (μ : ℂ) ∈ ({(μ : ℂ)} : Set ℂ) := mem_singleton _
        rw [← hiso] at hmem
        exact ⟨Metric.mem_ball_self hr₀, hmem.2⟩⟩
  have hεlt : ε < r₀ := lt_of_le_of_lt hεr₀ (half_lt_self hr₀)
  have hC₀ : (T.complexifyL2.toLinearMap.toPMap ⊤).IsSpectralCycle {(μ : ℂ)} C :=
    LinearPMap.isSpectralCycle_circleCycle hball_open hε0 hεlt
  have h0tr : (0 : ℂ) ∉ Cycle.trace C := by
    rw [Cycle.trace_circleCycle, abs_of_pos hε0, Metric.mem_sphere, dist_zero_left]
    have h1 : ‖(μ : ℂ)‖ = ‖μ‖ := Complex.norm_real μ
    linarith [h1, hεlt]
  have h0w : Cycle.windingNumber 0 C = 0 :=
    Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hε0.le (by
      rw [dist_comm, dist_zero_right]
      have h1 : ‖(μ : ℂ)‖ = ‖μ‖ := Complex.norm_real μ
      linarith [h1, hεlt])
  have hTend_That : Tendsto (fun i ↦ dnrExtendedOp ha hsymm (hW i) (Th i)) l (𝓝 T) :=
    tendsto_dnrExtendedOp_of_p1_p2 ha hsymm hTc hTs hW Th hP1 hP2
  have hTend_c : Tendsto (fun i ↦ (dnrExtendedOp ha hsymm (hW i) (Th i)).complexifyL2) l
      (𝓝 T.complexifyL2) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    rw [tendsto_iff_norm_sub_tendsto_zero] at hTend_That
    simpa only [show ∀ A B : V →L[ℝ] V, A.complexifyL2 - B.complexifyL2 = (A - B).complexifyL2
        from fun A B ↦ by
      symm; simpa only [complexifyL2ₗᵢ_apply] using (complexifyL2ₗᵢ V V).map_sub A B,
      norm_complexifyL2] using hTend_That
  let P₀ : WithLp 2 (Complexification V) →L[ℂ] WithLp 2 (Complexification V) :=
    (T.complexifyL2.toLinearMap.toPMap ⊤).rieszProjection C
  have hP₀_idem : IsIdempotentElem P₀ := LinearPMap.rieszProjection_mul_self hC₀
  have hP₀_rank : Module.finrank ℂ (LinearMap.range P₀.toLinearMap) =
      Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ) := by
    have hfin := finrank_range_rieszProjection_selfAdjoint_compact_real ha hsymm hTc hTs
      (W_dom := {μ}) (by simpa using hμ0.symm) (by simpa using hC₀)
    simpa [P₀] using hfin
  have hU_sub : spectrum ℂ T.complexifyL2 ⊆
      Metric.ball (μ : ℂ) (ε / 2) ∪ (Metric.closedBall (μ : ℂ) ε)ᶜ := fun z hz ↦ by
    by_cases hzc : z ∈ Metric.closedBall (μ : ℂ) ε
    · have hzc' : z ∈ Metric.closedBall (μ : ℂ) r₀ :=
        Metric.closedBall_subset_closedBall hεlt.le hzc
      have hzm : z = (μ : ℂ) := by rw [← mem_singleton_iff, ← hiso]; exact ⟨hzc', hz⟩
      exact Or.inl (hzm ▸ Metric.mem_ball_self (half_pos hε0))
    · exact Or.inr hzc
  obtain ⟨δ_spec, hδ_spec, hspec_open⟩ :=
    exists_pos_forall_spectrum_subset_of_isOpen
      (Metric.isOpen_ball.union Metric.isClosed_closedBall.isOpen_compl) hU_sub
  let normCut : ℝ := (‖(2 : ℂ) • P₀ - 1‖ + 1)⁻¹
  have hnormCut_pos : 0 < normCut := by positivity
  have hP_tend := tendsto_rieszProjection_of_tendsto hTend_c
    (Cycle.isIn_iff.mpr fun z hz ↦
      (mem_resolventSet_toPMap_top_iff T.complexifyL2 z).mp
        (Cycle.isIn_iff.mp hC₀.isIn_resolventSet hz))
  filter_upwards
    [(tendsto_iff_norm_sub_tendsto_zero.mp hTend_c).eventually (Iio_mem_nhds hδ_spec),
     eventually_isSpectralCycle_of_tendsto hTend_c hC₀,
     (tendsto_iff_norm_sub_tendsto_zero.mp hP_tend).eventually (Iio_mem_nhds hnormCut_pos)] with
    i hi_spec_norm hi_cyc hi_P
  let That := dnrExtendedOp ha hsymm (hW i) (Th i)
  have hi_spec : spectrum ℂ That.complexifyL2 ⊆
      Metric.ball (μ : ℂ) (ε / 2) ∪ (Metric.closedBall (μ : ℂ) ε)ᶜ :=
    hspec_open That.complexifyL2 hi_spec_norm
  let Pi_op := (That.complexifyL2.toLinearMap.toPMap ⊤).rieszProjection C
  have hPi_idem : IsIdempotentElem Pi_op := LinearPMap.rieszProjection_mul_self hi_cyc
  have hP_small : ‖Pi_op - P₀‖ * ‖(2 : ℂ) • P₀ - 1‖ < 1 := by
    calc ‖Pi_op - P₀‖ * ‖(2 : ℂ) • P₀ - 1‖
        ≤ ‖Pi_op - P₀‖ * (‖(2 : ℂ) • P₀ - 1‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < normCut * (‖(2 : ℂ) • P₀ - 1‖ + 1) :=
          mul_lt_mul_of_pos_right hi_P (by positivity)
      _ = 1 := by dsimp only [normCut]; field_simp
  have hrank_eq_P : Module.finrank ℂ (LinearMap.range Pi_op.toLinearMap) =
      Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ) :=
    (finrank_range_eq_of_isIdempotent_norm_sub_lt hPi_idem.eq hP₀_idem.eq hP_small).trans hP₀_rank
  let Jc := (W i).subtypeL.complexifyL2
  let Pc := (coerciveOrthProjSub ha hsymm (hW i)).complexifyL2
  have hPJc : Pc.comp Jc = ContinuousLinearMap.id ℂ _ := by
    rw [← complexifyL2_comp, coerciveOrthProjSub_comp_subtypeL ha hsymm (hW i), complexifyL2_id]
  have hThat_c : That.complexifyL2 = Jc.comp ((Th i).complexifyL2.comp Pc) := by
    change (dnrExtendedOp ha hsymm (hW i) (Th i)).complexifyL2 = _
    rw [dnrExtendedOp, complexifyL2_comp, complexifyL2_comp]
  have hCi_res : C.IsIn (resolventSet ℂ That.complexifyL2) := Cycle.isIn_iff.mpr fun z hz ↦
    (mem_resolventSet_toPMap_top_iff _ z).mp (Cycle.isIn_iff.mp hi_cyc.isIn_resolventSet hz)
  have hCi_res' : C.IsIn (resolventSet ℂ (Jc.comp ((Th i).complexifyL2.comp Pc))) :=
    hThat_c ▸ hCi_res
  have hrank_That_Th : Module.finrank ℂ (LinearMap.range Pi_op.toLinearMap) =
      Module.finrank ℂ (LinearMap.range
        (((Th i).complexifyL2.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) := by
    change Module.finrank ℂ (LinearMap.range
        ((That.complexifyL2.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) = _
    rw [hThat_c]
    exact finrank_range_rieszProjection_factored_eq Jc (Th i).complexifyL2 Pc hPJc
      hCi_res' h0tr h0w
  have hres_sdiff := (spectrum_factored_sdiff_zero Jc (Th i).complexifyL2 Pc hPJc).1
  have hS_ball_eq : spectrum ℂ (Th i).complexifyL2 ∩ Metric.ball (μ : ℂ) ε =
      spectrum ℂ (Th i).complexifyL2 ∩
        {z : ℂ | z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1} := by
    ext z
    constructor
    · rintro ⟨hz_s, hzb⟩
      have hz0 : z ≠ 0 := by
        intro h0; subst h0
        have : dist (0 : ℂ) (μ : ℂ) < ε := by simpa [Metric.mem_ball] using hzb
        rw [dist_zero_left, Complex.norm_real] at this
        linarith
      have hz_That : z ∈ spectrum ℂ That.complexifyL2 := by
        rw [spectrum.mem_iff, hThat_c]
        change z ∉ resolventSet ℂ (Jc.comp ((Th i).complexifyL2.comp Pc))
        rw [hres_sdiff z hz0]
        exact hz_s
      rcases hi_spec hz_That with hzm | hzc
      · refine ⟨hz_s, ?_, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
            ((Metric.mem_ball.mp hzm).trans (half_lt_self hε0))⟩
        rw [Cycle.trace_circleCycle, abs_of_pos hε0, Metric.mem_sphere]
        linarith [Metric.mem_ball.mp hzm, half_lt_self hε0]
      · exact False.elim (hzc (ball_subset_closedBall hzb))
    · rintro ⟨hz_s, hntr, h1⟩
      have hz0 : z ≠ 0 := fun h0 ↦ by
        rw [h0, h0w] at h1
        exact zero_ne_one h1
      have hz_That : z ∈ spectrum ℂ That.complexifyL2 := by
        rw [spectrum.mem_iff, hThat_c]
        change z ∉ resolventSet ℂ (Jc.comp ((Th i).complexifyL2.comp Pc))
        rw [hres_sdiff z hz0]
        exact hz_s
      refine ⟨hz_s, by_contra fun hnb ↦ ?_⟩
      have hzc := (hi_spec hz_That).resolve_left fun h ↦
        hnb (Metric.mem_ball.mpr ((Metric.mem_ball.mp h).trans (half_lt_self hε0)))
      have hzero_w := Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hε0.le
        (lt_of_not_ge fun hle ↦ hzc (Metric.mem_closedBall.mpr hle))
      exact zero_ne_one (hzero_w.symm.trans h1)
  have hreal_set : ∀ z ∈ spectrum ℂ (Th i).complexifyL2 ∩ Metric.ball (μ : ℂ) ε,
      z.im = 0 ∧ z.re ≠ 0 ∧ Module.End.HasEigenvalue (Th i).toLinearMap z.re := by
    intro z ⟨hz_s, hzb⟩
    have hz0 : z ≠ 0 := by
      intro h0; subst h0
      have : dist (0 : ℂ) (μ : ℂ) < ε := by simpa [Metric.mem_ball] using hzb
      rw [dist_zero_left, Complex.norm_real] at this
      linarith
    let ei := CoerciveEnergySpace.energyEquiv (ai i) (hai i) (hai_symm i)
    let ThE := ei.toContinuousLinearMap.comp ((Th i).comp ei.symm.toContinuousLinearMap)
    have hThE_c : IsCompactOperator ThE :=
      ((hThc i).comp_clm ei.symm.toContinuousLinearMap).clm_comp ei.toContinuousLinearMap
    have hThE_s : IsSelfAdjoint ThE := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      change ai i ((Th i) x.toVal) y.toVal = ai i x.toVal ((Th i) y.toVal)
      exact hThs i x.toVal y.toVal
    let Ψi := complexifyL2Conj ei
    have hThE_eq : ThE.complexifyL2 =
        Ψi.toContinuousLinearMap.comp ((Th i).complexifyL2.comp Ψi.symm.toContinuousLinearMap) := by
      symm
      rw [eq_complexifyL2_iff]
      intro x
      simp [Ψi, ThE]
    have hz_E : z ∈ spectrum ℂ ThE.complexifyL2 := by
      rw [hThE_eq, spectrum_conj_eq]; exact hz_s
    have him := isReal_of_mem_spectrum_isSelfAdjoint_complexifyL2 hThE_c hThE_s hz0 hz_E
    have hzx : (z.re : ℂ) = z := Complex.ext rfl him.symm
    have hre0 : z.re ≠ 0 := fun h0 ↦ hz0 (by rw [← hzx, h0, Complex.ofReal_zero])
    have hz_spR : z.re ∈ spectrum ℝ (Th i) := by
      rw [← ofReal_mem_spectrum_complexify_iff, ← spectrum_complexifyL2_eq_spectrum_complexify, hzx]
      exact hz_s
    exact ⟨him, hre0, ((hThc i).hasEigenvalue_iff_mem_spectrum hre0).mpr hz_spR⟩
  have hS_fin : {ν : ℝ | ν ∈ Metric.ball μ ε ∧
      Module.End.HasEigenvalue (Th i).toLinearMap ν}.Finite := by
    have heq_img : (spectrum ℂ (Th i).complexifyL2 ∩ Metric.ball (μ : ℂ) ε).Finite := by
      refine ((isCompactOperator_complexifyL2_iff (Th i)).mpr (hThc i) |>.finite_spectrum_norm_ge
        (by positivity : 0 < ‖μ‖ / 2)).subset fun z ⟨hzs, hzb⟩ ↦ ⟨hzs, ?_⟩
      have hdist : dist z (μ : ℂ) < ε := Metric.mem_ball.mp hzb
      have hnorm_z := norm_sub_norm_le (μ : ℂ) z
      rw [← dist_eq_norm, dist_comm, Complex.norm_real] at hnorm_z
      linarith
    refine (heq_img.preimage (Complex.ofReal_injective.injOn)).subset fun ν ⟨hνb, hνe⟩ ↦ ?_
    refine ⟨?_, ?_⟩
    · rw [spectrum_complexifyL2_eq_spectrum_complexify, ofReal_mem_spectrum_complexify_iff]
      exact ((hThc i).hasEigenvalue_iff_mem_spectrum (by
        intro h0; subst h0
        have hball0 : dist (0 : ℝ) μ < ε := Metric.mem_ball.mp hνb
        rw [dist_zero_left] at hball0
        linarith [hεlt])).mp hνe
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
      exact hνb
  refine ⟨hS_fin.toFinset, hS_fin.coe_toFinset, ?_, ?_⟩
  · by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hW_emp : spectrum ℂ (Th i).complexifyL2 ∩ Metric.ball (μ : ℂ) ε = ∅ := by
      ext z; simp only [mem_empty_iff_false, iff_false]
      intro hz
      obtain ⟨him, _, heig_z⟩ := hreal_set z hz
      have hzb : z.re ∈ Metric.ball μ ε := by
        have hzx : (z.re : ℂ) = z := Complex.ext rfl him.symm
        rw [Metric.mem_ball, Real.dist_eq, ← Real.norm_eq_abs, ← Complex.norm_real,
          Complex.ofReal_sub, hzx, ← Complex.dist_eq]
        exact hz.2
      have hmem : z.re ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr ⟨hzb, heig_z⟩
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    have hC_emp : ((Th i).complexifyL2.toLinearMap.toPMap ⊤).IsSpectralCycle ∅ C :=
      { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
          (mem_resolventSet_toPMap_top_iff _ _).mpr ((hres_sdiff z (fun h0 ↦ h0tr (h0 ▸ hz))).mp
            (Cycle.isIn_iff.mp hCi_res' hz))
        subset_spectrum := empty_subset _
        isCompact := isCompact_empty
        isClosed_sdiff := by rw [sdiff_empty, spectrum_toPMap_top]; exact spectrum.isClosed _
        windingNumber_eq_one := fun _ h ↦ h.elim
        windingNumber_eq_zero := fun z hz ↦ by
          rw [sdiff_empty, spectrum_toPMap_top] at hz
          have hnz : z ∉ Cycle.trace C := fun hc ↦ hz <|
            (hres_sdiff z (fun h0 ↦ h0tr (h0 ▸ hc))).mp (Cycle.isIn_iff.mp hCi_res' hc)
          by_contra hne
          have hz_That : z ∈ spectrum ℂ That.complexifyL2 := by
            rcases eq_or_ne z 0 with rfl | hz0
            · exact (hne h0w).elim
            · rw [spectrum.mem_iff, hThat_c]
              change z ∉ resolventSet ℂ (Jc.comp ((Th i).complexifyL2.comp Pc))
              rw [hres_sdiff z hz0]; exact hz
          have h1 : Cycle.windingNumber z C = 1 := by
            rcases hi_spec hz_That with hzm | hzc
            · exact Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
                ((Metric.mem_ball.mp hzm).trans (half_lt_self hε0))
            · have hw0 := Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hε0.le
                (lt_of_not_ge fun hle ↦ hzc (Metric.mem_closedBall.mpr hle))
              exact (hne hw0).elim
          have hin : z ∈ spectrum ℂ (Th i).complexifyL2 ∩ Metric.ball (μ : ℂ) ε :=
            hS_ball_eq ▸ ⟨hz, hnz, h1⟩
          rw [hW_emp] at hin; exact hin }
    have hP_zero : ((Th i).complexifyL2.toLinearMap.toPMap ⊤).rieszProjection C = 0 := by
      rw [LinearPMap.rieszProjection_eq_of_isSpectralCycle hC_emp
        (LinearPMap.isSpectralCycle_empty_zero _), LinearPMap.rieszProjection_zero]
    have hm_pos : 0 < Module.finrank ℝ (Module.End.eigenspace T.toLinearMap μ) := by
      have : FiniteDimensional ℝ (Module.End.eigenspace T.toLinearMap μ) :=
        hTc.finiteDimensional_eigenspace hμ0
      obtain ⟨v, hv_mem, hv0⟩ := heig.exists_hasEigenvector
      exact Module.finrank_pos_iff.mpr ⟨⟨⟨v, hv_mem⟩, 0, fun h ↦
        hv0 (congrArg Subtype.val h)⟩⟩
    rw [← hrank_eq_P, hrank_That_Th, hP_zero, toLinearMap_zero, LinearMap.range_zero, finrank_bot]
      at hm_pos
    exact lt_irrefl 0 hm_pos
  · have hW_dom : (Complex.ofReal '' (hS_fin.toFinset : Set ℝ) : Set ℂ) =
        spectrum ℂ (Th i).complexifyL2 ∩ Metric.ball (μ : ℂ) ε := by
      ext z; constructor
      · rintro ⟨ν, hν, rfl⟩
        rw [Finset.mem_coe, hS_fin.mem_toFinset] at hν
        refine ⟨?_, ?_⟩
        · rw [spectrum_complexifyL2_eq_spectrum_complexify, ofReal_mem_spectrum_complexify_iff]
          exact ((hThc i).hasEigenvalue_iff_mem_spectrum (by
            intro h0; subst h0
            have hball0 : dist (0 : ℝ) μ < ε := Metric.mem_ball.mp hν.1
            rw [dist_zero_left] at hball0
            linarith [hεlt])).mp hν.2
        · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
          exact hν.1
      · intro hz
        obtain ⟨him, _, heig_z⟩ := hreal_set z hz
        have hzx : (z.re : ℂ) = z := Complex.ext rfl him.symm
        refine ⟨z.re, hS_fin.mem_toFinset.mpr ⟨?_, heig_z⟩, hzx⟩
        rw [Metric.mem_ball, Real.dist_eq, ← Real.norm_eq_abs, ← Complex.norm_real,
          Complex.ofReal_sub, hzx, ← Complex.dist_eq]
        exact hz.2
    have hC_Th : ((Th i).complexifyL2.toLinearMap.toPMap ⊤).IsSpectralCycle
        (Complex.ofReal '' (hS_fin.toFinset : Set ℝ)) C :=
      { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦
          (mem_resolventSet_toPMap_top_iff _ _).mpr ((hres_sdiff z (fun h0 ↦ h0tr (h0 ▸ hz))).mp
            (Cycle.isIn_iff.mp hCi_res' hz))
        subset_spectrum := by rw [spectrum_toPMap_top, hW_dom]; exact Set.inter_subset_left
        isCompact := (hS_fin.toFinset.finite_toSet.image Complex.ofReal).isCompact
        isClosed_sdiff := by
          rw [spectrum_toPMap_top, hW_dom, hS_ball_eq]
          let U1 : Set ℂ := Subtype.val ''
            {z : {z : ℂ // z ∉ Cycle.trace C} | Cycle.windingNumber z C = 1}
          have hU1 : IsOpen U1 :=
            (Cycle.isCompact_trace C).isClosed.isOpen_compl.isOpenMap_subtype_val _
              ((Cycle.isLocallyConstant_windingNumber C).isOpen_fiber 1)
          have heq : spectrum ℂ (Th i).complexifyL2 \
              (spectrum ℂ (Th i).complexifyL2 ∩
                {z : ℂ | z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1}) =
              spectrum ℂ (Th i).complexifyL2 ∩ U1ᶜ := by
            ext z; simp [U1, and_comm]
          rw [heq]; exact (spectrum.isClosed _).inter hU1.isClosed_compl
        windingNumber_eq_one := fun z hz ↦ by
          rw [hW_dom, hS_ball_eq] at hz; exact hz.2.2
        windingNumber_eq_zero := fun z hz ↦ by
          rw [spectrum_toPMap_top, hW_dom] at hz
          have hnz : z ∉ Cycle.trace C := fun hc ↦ hz.1 <|
            (hres_sdiff z (fun h0 ↦ h0tr (h0 ▸ hc))).mp (Cycle.isIn_iff.mp hCi_res' hc)
          by_contra hne
          have hz_That : z ∈ spectrum ℂ That.complexifyL2 := by
            rcases eq_or_ne z 0 with rfl | hz0
            · exact (hne h0w).elim
            · rw [spectrum.mem_iff, hThat_c]
              change z ∉ resolventSet ℂ (Jc.comp ((Th i).complexifyL2.comp Pc))
              rw [hres_sdiff z hz0]; exact hz.1
          rcases hi_spec hz_That with hzm | hzc
          · exact hz.2 ⟨hz.1, Metric.ball_subset_ball (half_le_self hε0.le) hzm⟩
          · exact hne (Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hε0.le
              (lt_of_not_ge fun hle ↦ hzc (Metric.mem_closedBall.mpr hle))) }
    have h0S : (0 : ℝ) ∉ hS_fin.toFinset := fun h0 ↦ by
      rw [hS_fin.mem_toFinset] at h0
      have hdist : dist (0 : ℝ) μ < ε := Metric.mem_ball.mp h0.1
      rw [dist_zero_left] at hdist
      linarith
    have hfin_Th := finrank_range_rieszProjection_selfAdjoint_compact_real (hai i) (hai_symm i)
      (hThc i) (hThs i) h0S hC_Th
    rw [← hfin_Th, ← hrank_That_Th, hrank_eq_P]

/-- **DNR Absence of Spurious Eigenvalues.** If `K ⊆ ℝ \ {0}` is compact and avoids every eigenvalue
of `T`, then eventually along `l`, `Th i` has no eigenvalues in `K`. -/
theorem dnr_no_spurious_eigenvalues {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (hsymm : ∀ u v : V, a u v = a v u) {T : V →L[ℝ] V} (hTc : IsCompactOperator T)
    (hTs : ∀ u v : V, a (T u) v = a u (T v)) {ι : Type*} {l : Filter ι}
    {W : ι → Submodule ℝ V} (hW : ∀ i, IsClosed (W i : Set V))
    (Th : ∀ i, W i →L[ℝ] W i) (hThc : ∀ i, IsCompactOperator (Th i))
    (hP1 : ∀ ε > 0, ∀ᶠ i in l, ∀ f : W i, ‖T (f : V) - (Th i f : V)‖ ≤ ε * ‖(f : V)‖)
    (hP2 : ∀ f : V, ∀ ε > 0, ∀ᶠ i in l, ∃ w ∈ W i, ‖T f - w‖ < ε)
    {K : Set ℝ} (hKc : IsCompact K) (h0K : (0 : ℝ) ∉ K)
    (havoid : ∀ ν ∈ K, ¬ Module.End.HasEigenvalue T.toLinearMap ν) :
    ∀ᶠ i in l, ∀ ν ∈ K, ¬ Module.End.HasEigenvalue (Th i).toLinearMap ν := by
  have hTend_That : Tendsto (fun i ↦ dnrExtendedOp ha hsymm (hW i) (Th i)) l (𝓝 T) :=
    tendsto_dnrExtendedOp_of_p1_p2 ha hsymm hTc hTs hW Th hP1 hP2
  have hTend_c : Tendsto (fun i ↦ (dnrExtendedOp ha hsymm (hW i) (Th i)).complexifyL2) l
      (𝓝 T.complexifyL2) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    rw [tendsto_iff_norm_sub_tendsto_zero] at hTend_That
    simpa only [show ∀ A B : V →L[ℝ] V, A.complexifyL2 - B.complexifyL2 = (A - B).complexifyL2
        from fun A B ↦ by
      symm; simpa only [complexifyL2ₗᵢ_apply] using (complexifyL2ₗᵢ V V).map_sub A B,
      norm_complexifyL2] using hTend_That
  let Kc : Set ℂ := Complex.ofReal '' K
  have hKc_cpt : IsCompact Kc := hKc.image Complex.continuous_ofReal
  have hKc_res : Kc ⊆ resolventSet ℂ T.complexifyL2 := by
    rintro _ ⟨ν, hνK, rfl⟩
    rw [spectrum.mem_resolventSet_iff]
    by_contra hnu
    have hsp : (ν : ℂ) ∈ spectrum ℂ T.complexifyL2 := spectrum.mem_iff.mpr hnu
    rw [spectrum_complexifyL2_eq_spectrum_complexify, ofReal_mem_spectrum_complexify_iff] at hsp
    have hν0 : ν ≠ 0 := fun h0 ↦ h0K (h0 ▸ hνK)
    exact havoid ν hνK ((hTc.hasEigenvalue_iff_mem_spectrum hν0).mpr hsp)
  filter_upwards [eventually_subset_resolventSet_of_tendsto hTend_c hKc_cpt hKc_res] with i hi ν hνK
  have hν0 : ν ≠ 0 := fun h0 ↦ h0K (h0 ▸ hνK)
  have hνc_res : (ν : ℂ) ∈ resolventSet ℂ
      (dnrExtendedOp ha hsymm (hW i) (Th i)).complexifyL2 := hi ⟨ν, hνK, rfl⟩
  let Jc := (W i).subtypeL.complexifyL2
  let Pc := (coerciveOrthProjSub ha hsymm (hW i)).complexifyL2
  have hPJc : Pc.comp Jc = ContinuousLinearMap.id ℂ _ := by
    rw [← complexifyL2_comp, coerciveOrthProjSub_comp_subtypeL ha hsymm (hW i), complexifyL2_id]
  have hThat_c : (dnrExtendedOp ha hsymm (hW i) (Th i)).complexifyL2 =
      Jc.comp ((Th i).complexifyL2.comp Pc) := by
    rw [dnrExtendedOp, complexifyL2_comp, complexifyL2_comp]
  have hνc_res_Th : (ν : ℂ) ∈ resolventSet ℂ (Th i).complexifyL2 := by
    rw [hThat_c] at hνc_res
    exact ((spectrum_factored_sdiff_zero Jc (Th i).complexifyL2 Pc hPJc).1 (ν : ℂ)
      (Complex.ofReal_ne_zero.mpr hν0)).mp hνc_res
  intro heig
  have hspR : ν ∈ spectrum ℝ (Th i) := ((hThc i).hasEigenvalue_iff_mem_spectrum hν0).mp heig
  have hspC : (ν : ℂ) ∈ spectrum ℂ (Th i).complexifyL2 := by
    rw [spectrum_complexifyL2_eq_spectrum_complexify, ofReal_mem_spectrum_complexify_iff]
    exact hspR
  exact hspC hνc_res_Th

end DNROperatorConvergence

section DNRVariational

/-- **DNR Variational Eigenvalue Convergence (`th:DNRI`, Problem 1 vs Problem 5).**
Suppose continuous `(a, b)` on `(V, H)` with solution operator `T : V →L[ℝ] V` satisfying
`a(T f, v) = b(ι f, ι v)` is compact, and discrete variational systems `(Wh i, ah i, bh i)` satisfy
properties `(P1)` and `(P2)` wrt `K_{b,h}^\perp i`. Then:
1. Every Problem 1 eigenvalue `lam > 0` of multiplicity `m` has `r₀ > 0` such that for all
   `0 < ε ≤ r₀`, eventually Problem 5 eigenvalues inside `(lam - ε, lam + ε)` form a nonempty
   finite set whose eigenspace dimensions sum to `m`;
2. On every compact interval `[c, d] ⊆ (0, ∞)` avoiding all Problem 1 eigenvalues, eventually
   Problem 5 has no eigenvalues in `[c, d]`. -/
theorem dnr_variational_eigenvalue_convergence {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a) (hsymm : ∀ u v : V, a u v = a v u)
    {b : H →L[ℝ] H →L[ℝ] ℝ} (hb_symm : ∀ x y : H, b x y = b y x)
    (hb_pos : ∀ x : H, x ≠ 0 → 0 < b x x) (ι_emb : V →L[ℝ] H) (hι_inj : Function.Injective ι_emb)
    {T : V →L[ℝ] V} (hTc : IsCompactOperator T)
    (hT_var : ∀ f v : V, a (T f) v = b (ι_emb f) (ι_emb v))
    {Idx : Type*} {l : Filter Idx}
    {Wh : Idx → Submodule ℝ V} (hWh : ∀ i, IsClosed (Wh i : Set V))
    (ah : ∀ i, Wh i →L[ℝ] Wh i →L[ℝ] ℝ) (hah : ∀ i, IsCoercive (ah i))
    (hah_symm : ∀ i, ∀ u v : Wh i, ah i u v = ah i v u)
    (bh : ∀ i, Wh i →L[ℝ] Wh i →L[ℝ] ℝ) (hbh_symm : ∀ i, ∀ u v : Wh i, bh i u v = bh i v u)
    (hbh_psd : ∀ i, ∀ u : Wh i, 0 ≤ bh i u u)
    (hThc : ∀ i, IsCompactOperator (discreteOrthOp (hah i) (bh i) (hbh_symm i)))
    (hP1 : ∀ ε > 0, ∀ᶠ i in l, ∀ f : discreteOrthSubmodule (ah i) (bh i),
      ‖T ((f : Wh i) : V) - ((discreteOrthOp (hah i) (bh i) (hbh_symm i) f : Wh i) : V)‖ ≤
        ε * ‖((f : Wh i) : V)‖)
    (hP2 : ∀ f : V, ∀ ε > 0, ∀ᶠ i in l,
      ∃ w : discreteOrthSubmodule (ah i) (bh i), ‖T f - ((w : Wh i) : V)‖ < ε) :
    (∀ lam : ℝ,
      (∃ u : V, u ≠ 0 ∧ ∀ v : V, a u v = lam * b (ι_emb u) (ι_emb v)) →
      ∃ r₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ r₀ →
        ∀ᶠ i in l,
          ∃ S : Finset ℝ,
            (S : Set ℝ) = {lam_h : ℝ | lam_h ∈ Metric.ball lam ε ∧
              ∃ u_h : discreteOrthSubmodule (ah i) (bh i), u_h ≠ 0 ∧
                ∀ v_h : discreteOrthSubmodule (ah i) (bh i),
                  ah i (u_h : Wh i) v_h = lam_h * bh i u_h v_h} ∧
            S.Nonempty ∧
            ∑ lam_h ∈ S, Module.finrank ℝ (discreteVariationalEigenspace (ah i) (bh i) lam_h) =
              Module.finrank ℝ (variationalEigenspace a b ι_emb lam)) ∧
    (∀ c d : ℝ, 0 < c → c ≤ d →
      (∀ lam ∈ Set.Icc c d, ¬ ∃ u : V, u ≠ 0 ∧ ∀ v : V, a u v = lam * b (ι_emb u) (ι_emb v)) →
      ∀ᶠ i in l, ∀ lam_h ∈ Set.Icc c d,
        ¬ ∃ u_h : discreteOrthSubmodule (ah i) (bh i), u_h ≠ 0 ∧
          ∀ v_h : discreteOrthSubmodule (ah i) (bh i),
            ah i (u_h : Wh i) v_h = lam_h * bh i u_h v_h) := by
  classical
  have hTs : ∀ u v : V, a (T u) v = a u (T v) := fun u v ↦ by
    rw [hT_var, hb_symm, ← hT_var, hsymm]
  let W_amb : Idx → Submodule ℝ V := fun i ↦
    (discreteOrthSubmodule (ah i) (bh i)).map (Wh i).subtypeL.toLinearMap
  have hW_amb_closed : ∀ i, IsClosed (W_amb i : Set V) := fun i ↦ by
    have heq : (W_amb i : Set V) =
        Subtype.val '' (discreteOrthSubmodule (ah i) (bh i) : Set (Wh i)) := by
      ext x; simp [W_amb, SetLike.mem_coe]
    rw [heq]
    exact (hWh i).isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_discreteOrthSubmodule (ah i) (bh i))
  let equiv_W : ∀ i, discreteOrthSubmodule (ah i) (bh i) ≃ₗᵢ[ℝ] W_amb i := fun i ↦
    { toFun := fun f ↦ ⟨(f : Wh i), Submodule.mem_map_of_mem f.2⟩
      invFun := fun g ↦ ⟨⟨g.1, by
        obtain ⟨u, _, hu⟩ := Submodule.mem_map.mp g.2
        rw [← hu]; exact u.2⟩, by
        obtain ⟨u, hu, hgu⟩ := Submodule.mem_map.mp g.2
        have hu_eq : (⟨g.1, by rw [← hgu]; exact u.2⟩ : Wh i) = u := Subtype.ext hgu.symm
        rwa [hu_eq]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      norm_map' := fun _ ↦ rfl }
  let ai_amb : ∀ i, W_amb i →L[ℝ] W_amb i →L[ℝ] ℝ := fun i ↦
    (discreteOrthBilin (ah i) (bh i)).bilinearComp
      (equiv_W i).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (equiv_W i).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let Th_amb : ∀ i, W_amb i →L[ℝ] W_amb i := fun i ↦
    (equiv_W i).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((discreteOrthOp (hah i) (bh i) (hbh_symm i)).comp
        (equiv_W i).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hai_amb : ∀ i, IsCoercive (ai_amb i) := fun i ↦ by
    obtain ⟨α, hα, hcoer⟩ := isCoercive_discreteOrthBilin (bh := bh i) (hah i)
    refine ⟨α, hα, fun u ↦ ?_⟩
    simpa [ai_amb] using hcoer ((equiv_W i).symm u)
  have hai_symm_amb : ∀ i, ∀ u v : W_amb i, ai_amb i u v = ai_amb i v u := fun i u v ↦
    isSymm_discreteOrthBilin (hah_symm i) _ _
  have hThc_amb : ∀ i, IsCompactOperator (Th_amb i) := fun i ↦
    ((hThc i).comp_clm (equiv_W i).symm.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
      (equiv_W i).toContinuousLinearEquiv.toContinuousLinearMap
  have hThs_amb : ∀ i, ∀ u v : W_amb i, ai_amb i (Th_amb i u) v = ai_amb i u (Th_amb i v) :=
    fun i u v ↦ by
      simp only [ai_amb, Th_amb, bilinearComp_apply, comp_apply,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.symm_apply_apply]
      exact symm_discreteOrthBilin_discreteOrthOp (hah i) (hah_symm i) (bh i) (hbh_symm i) _ _
  have hP1_amb : ∀ ε > 0, ∀ᶠ i in l, ∀ f : W_amb i,
      ‖T (f : V) - (Th_amb i f : V)‖ ≤ ε * ‖(f : V)‖ := fun ε hε ↦ by
    filter_upwards [hP1 ε hε] with i hi f
    exact hi ((equiv_W i).symm f)
  have hP2_amb : ∀ f : V, ∀ ε > 0, ∀ᶠ i in l, ∃ w ∈ W_amb i, ‖T f - w‖ < ε :=
    fun f ε hε ↦ by
      filter_upwards [hP2 f ε hε] with i ⟨w, hw⟩
      exact ⟨((w : Wh i) : V), Submodule.mem_map_of_mem w.2, hw⟩
  have heig_var : ∀ lam : ℝ, 0 < lam → ∀ u : V,
      (∀ v : V, a u v = lam * b (ι_emb u) (ι_emb v)) ↔
        u ∈ Module.End.eigenspace T.toLinearMap lam⁻¹ := fun lam hlam u ↦ by
    constructor
    · intro hu
      rw [Module.End.mem_eigenspace_iff, coe_coe]
      obtain ⟨α, hα, hcoer⟩ := ha
      have h0 : a (T u - lam⁻¹ • u) (T u - lam⁻¹ • u) = 0 := by
        have hvv : ∀ v : V, a (T u - lam⁻¹ • u) v = 0 := fun v ↦ by
          rw [map_sub, sub_apply, hT_var, map_smul, smul_apply, smul_eq_mul, hu v, ← mul_assoc,
            inv_mul_cancel₀ hlam.ne', one_mul, sub_self]
        exact hvv (T u - lam⁻¹ • u)
      have hle := hcoer (T u - lam⁻¹ • u)
      rw [h0] at hle
      have hnorm : ‖T u - lam⁻¹ • u‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖T u - lam⁻¹ • u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        have : 0 < α * ‖T u - lam⁻¹ • u‖ * ‖T u - lam⁻¹ • u‖ := mul_pos (mul_pos hα hpos) hpos
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    · intro hu v
      have hTu : T u = lam⁻¹ • u := by simpa [Module.End.mem_eigenspace_iff] using hu
      have h1 := hT_var u v
      rw [hTu, map_smul, smul_apply, smul_eq_mul] at h1
      calc a u v = lam * (lam⁻¹ * a u v) := by field_simp [hlam.ne']
        _ = lam * b (ι_emb u) (ι_emb v) := by rw [h1]
  have hno_spur : ∀ c d : ℝ, 0 < c → c ≤ d →
      (∀ lam ∈ Set.Icc c d, ¬ ∃ u : V, u ≠ 0 ∧ ∀ v : V, a u v = lam * b (ι_emb u) (ι_emb v)) →
      ∀ᶠ i in l, ∀ lam_h ∈ Set.Icc c d,
        ¬ ∃ u_h : discreteOrthSubmodule (ah i) (bh i), u_h ≠ 0 ∧
          ∀ v_h : discreteOrthSubmodule (ah i) (bh i),
            ah i (u_h : Wh i) v_h = lam_h * bh i u_h v_h := by
    intro c d hc hcd havoid
    have hKc : IsCompact (Set.Icc d⁻¹ c⁻¹) := isCompact_Icc
    have h0K : (0 : ℝ) ∉ Set.Icc d⁻¹ c⁻¹ := fun ⟨h1, _⟩ ↦ by
      have hd : 0 < d := hc.trans_le hcd
      exact (inv_pos.mpr hd).not_ge h1
    have hT_avoid : ∀ ν ∈ Set.Icc d⁻¹ c⁻¹, ¬ Module.End.HasEigenvalue T.toLinearMap ν := by
      intro ν ⟨h1, h2⟩ heig
      have hd : 0 < d := hc.trans_le hcd
      have hν_pos : 0 < ν := lt_of_lt_of_le (inv_pos.mpr hd) h1
      have hν_inv_mem : ν⁻¹ ∈ Set.Icc c d :=
        ⟨(le_inv_comm₀ hc hν_pos).mpr h2, (inv_le_comm₀ hν_pos hd).mpr h1⟩
      obtain ⟨w, hw_mem, hw0⟩ := heig.exists_hasEigenvector
      refine havoid ν⁻¹ hν_inv_mem ⟨w, hw0, ?_⟩
      exact (heig_var ν⁻¹ (inv_pos.mpr hν_pos) w).mpr (by simpa only [inv_inv] using hw_mem)
    filter_upwards [dnr_no_spurious_eigenvalues ha hsymm hTc hTs hW_amb_closed Th_amb hThc_amb
      hP1_amb hP2_amb hKc h0K hT_avoid] with i hi lam_h ⟨hlo, hhi⟩ ⟨u_h, hu0, hu_eq⟩
    have hlam_pos : 0 < lam_h := hc.trans_le hlo
    have heig_Th : Module.End.HasEigenvalue (Th_amb i).toLinearMap lam_h⁻¹ := by
      have heig_orth := ((variationalEigenvalue_iff_hasEigenvalue_discreteOrthOp
        (hah i) (hbh_symm i) (hbh_psd i) lam_h).mp ⟨u_h, hu0, hu_eq⟩).2
      obtain ⟨v_h, hv_mem, hv0⟩ := heig_orth.exists_hasEigenvector
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_,
        (map_ne_zero_iff (equiv_W i) (equiv_W i).injective).mpr hv0⟩
      rw [Module.End.mem_eigenspace_iff, coe_coe] at hv_mem ⊢
      change (equiv_W i) (discreteOrthOp (hah i) (bh i) (hbh_symm i)
        ((equiv_W i).symm ((equiv_W i) v_h))) = lam_h⁻¹ • (equiv_W i) v_h
      rw [LinearIsometryEquiv.symm_apply_apply, hv_mem, map_smul]
    exact hi lam_h⁻¹ ⟨(inv_le_inv₀ (hc.trans_le hcd) hlam_pos).mpr hhi,
      (inv_le_inv₀ hlam_pos hc).mpr hlo⟩ heig_Th
  refine ⟨?_, hno_spur⟩
  intro lam ⟨u, hu0, hu_eq⟩
  have hbu : 0 < b (ι_emb u) (ι_emb u) :=
    hb_pos (ι_emb u) ((map_ne_zero_iff ι_emb hι_inj).mpr hu0)
  have hau : 0 < a u u := ha.apply_self_pos hu0
  have hlam : 0 < lam := by
    have hself := hu_eq u
    rw [hself] at hau
    exact pos_of_mul_pos_left hau hbu.le
  have hTeig : Module.End.HasEigenvalue T.toLinearMap lam⁻¹ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨(heig_var lam hlam u).mp hu_eq, hu0⟩
  obtain ⟨r₀_raw, hr₀_raw, hconv⟩ := dnr_eigenvalue_convergence ha hsymm hTc hTs hW_amb_closed
    ai_amb hai_amb hai_symm_amb Th_amb hThc_amb hThs_amb hP1_amb hP2_amb
    (inv_ne_zero hlam.ne') hTeig
  obtain ⟨r_iso, hr_iso, _, hiso⟩ :=
    exists_closedBall_iso_of_isCompact_of_ne_zero hTc (inv_ne_zero hlam.ne') hTeig
  let r_min : ℝ := min r₀_raw (r_iso / 2)
  have hr_min : 0 < r_min := lt_min hr₀_raw (half_pos hr_iso)
  let r₁ : ℝ := min (lam / 2) (r_min * lam ^ 2 / 2)
  refine ⟨r₁, lt_min (half_pos hlam) (by positivity), fun ε hε0 hεr₁ ↦ ?_⟩
  have hε_half : ε ≤ lam / 2 := hεr₁.trans (min_le_left _ _)
  have hlam_sub_pos : 0 < lam - ε := by linarith
  have hlam_add_pos : 0 < lam + ε := by linarith
  let δ : ℝ := min r_min (min (lam⁻¹ - (lam + ε)⁻¹) ((lam - ε)⁻¹ - lam⁻¹))
  have hδ1 : 0 < lam⁻¹ - (lam + ε)⁻¹ := by
    rw [sub_pos]; exact inv_strictAnti₀ hlam (by linarith)
  have hδ2 : 0 < (lam - ε)⁻¹ - lam⁻¹ := by
    rw [sub_pos]; exact inv_strictAnti₀ hlam_sub_pos (by linarith)
  have hδ_pos : 0 < δ := lt_min hr_min (lt_min hδ1 hδ2)
  have hδ_le_r₀ : δ ≤ r₀_raw := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_lt_iso : δ < r_iso :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_iso))
  have hleft_lo : (lam + ε)⁻¹ ≤ lam⁻¹ - δ := by
    have : δ ≤ lam⁻¹ - (lam + ε)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hright_hi : lam⁻¹ + δ ≤ (lam - ε)⁻¹ := by
    have : δ ≤ (lam - ε)⁻¹ - lam⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hinv_Icc_avoid : ∀ s t : ℝ, 0 < s →
      (∀ ν ∈ Set.Icc s t, (ν : ℂ) ∈ Metric.closedBall (lam⁻¹ : ℂ) r_iso ∧ ν ≠ lam⁻¹) →
      ∀ ν ∈ Set.Icc s t, ¬ Module.End.HasEigenvalue T.toLinearMap ν := by
    intro s t hs hsub ν hν heig_ν
    obtain ⟨hball_ν, hne_ν⟩ := hsub ν hν
    have hν0 : ν ≠ 0 := (lt_of_lt_of_le hs hν.1).ne'
    have hsp_c : (ν : ℂ) ∈ spectrum ℂ T.complexifyL2 := by
      rw [spectrum_complexifyL2_eq_spectrum_complexify, ofReal_mem_spectrum_complexify_iff]
      exact (hTc.hasEigenvalue_iff_mem_spectrum hν0).mp heig_ν
    have heq_lam : (ν : ℂ) = ((lam⁻¹ : ℝ) : ℂ) := by
      have hmem_sing : (ν : ℂ) ∈ ({((lam⁻¹ : ℝ) : ℂ)} : Set ℂ) := by
        rw [← hiso]; exact ⟨by simpa [Complex.ofReal_inv] using hball_ν, hsp_c⟩
      exact mem_singleton_iff.mp hmem_sing
    exact hne_ν (Complex.ofReal_injective heq_lam)
  have hL_compact : IsCompact (Set.Icc (lam + ε)⁻¹ (lam⁻¹ - δ)) := isCompact_Icc
  have hR_compact : IsCompact (Set.Icc (lam⁻¹ + δ) (lam - ε)⁻¹) := isCompact_Icc
  have h0L : (0 : ℝ) ∉ Set.Icc (lam + ε)⁻¹ (lam⁻¹ - δ) := fun ⟨h1, _⟩ ↦
    (inv_pos.mpr hlam_add_pos).not_ge h1
  have h0R : (0 : ℝ) ∉ Set.Icc (lam⁻¹ + δ) (lam - ε)⁻¹ := fun ⟨h1, _⟩ ↦ by
    have hpos_right : (0 : ℝ) < lam⁻¹ + δ := add_pos (inv_pos.mpr hlam) hδ_pos
    exact hpos_right.not_ge h1
  have hL_avoid : ∀ ν ∈ Set.Icc (lam + ε)⁻¹ (lam⁻¹ - δ),
      ¬ Module.End.HasEigenvalue T.toLinearMap ν :=
    hinv_Icc_avoid _ _ (inv_pos.mpr hlam_add_pos) fun ν ⟨h1, h2⟩ ↦
      ⟨by
        rw [Metric.mem_closedBall, Complex.dist_eq, ← Complex.ofReal_inv,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor
        · have h_lt : lam⁻¹ - (lam + ε)⁻¹ < r_iso := by
            have hr_bound : ε ≤ r_min * lam ^ 2 / 2 := hεr₁.trans (min_le_right _ _)
            have hprod : lam * (lam + ε) ≥ lam ^ 2 := by nlinarith
            have hinv_diff : lam⁻¹ - (lam + ε)⁻¹ = ε / (lam * (lam + ε)) := by
              field_simp [hlam.ne', hlam_add_pos.ne']; ring
            rw [hinv_diff, div_lt_iff₀ (mul_pos hlam hlam_add_pos)]
            have hr2 : r_min < r_iso := (min_le_right _ _).trans_lt (half_lt_self hr_iso)
            nlinarith [sq_pos_of_pos hlam]
          linarith
        · linarith [hδ_lt_iso, hδ_pos], fun h ↦ by linarith⟩
  have hR_avoid : ∀ ν ∈ Set.Icc (lam⁻¹ + δ) (lam - ε)⁻¹,
      ¬ Module.End.HasEigenvalue T.toLinearMap ν :=
    hinv_Icc_avoid _ _ (by positivity) fun ν ⟨h1, h2⟩ ↦
      ⟨by
        rw [Metric.mem_closedBall, Complex.dist_eq, ← Complex.ofReal_inv,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor
        · linarith [hδ_pos, hr_iso]
        · have h_lt : (lam - ε)⁻¹ - lam⁻¹ < r_iso := by
            have hr_bound : ε ≤ r_min * lam ^ 2 / 2 := hεr₁.trans (min_le_right _ _)
            have hprod : lam * (lam - ε) ≥ lam ^ 2 / 2 := by nlinarith
            have hinv_diff : (lam - ε)⁻¹ - lam⁻¹ = ε / (lam * (lam - ε)) := by
              field_simp [hlam.ne', hlam_sub_pos.ne']; ring
            rw [hinv_diff, div_lt_iff₀ (mul_pos hlam hlam_sub_pos)]
            have hr2 : r_min < r_iso := (min_le_right _ _).trans_lt (half_lt_self hr_iso)
            nlinarith [sq_pos_of_pos hlam]
          linarith, fun h ↦ by linarith⟩
  filter_upwards [hconv δ hδ_pos hδ_le_r₀,
    dnr_no_spurious_eigenvalues ha hsymm hTc hTs hW_amb_closed Th_amb hThc_amb hP1_amb hP2_amb
      hL_compact h0L hL_avoid,
    dnr_no_spurious_eigenvalues ha hsymm hTc hTs hW_amb_closed Th_amb hThc_amb hP1_amb hP2_amb
      hR_compact h0R hR_avoid] with i ⟨S_rec, hS_rec_eq, hS_rec_ne, hS_rec_sum⟩ hnoL hnoR
  let S : Finset ℝ := S_rec.image (·⁻¹)
  have hν_in_ball : ∀ ν ∈ S_rec, ν⁻¹ ∈ Metric.ball lam ε ∧ 0 < ν := fun ν hν ↦ by
    have hmem : ν ∈ Metric.ball lam⁻¹ δ := by
      have h : ν ∈ (S_rec : Set ℝ) := Finset.mem_coe.mpr hν
      rw [hS_rec_eq] at h
      exact h.1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    have hlo : (lam + ε)⁻¹ < ν := by linarith [hleft_lo, hmem.1]
    have hhi : ν < (lam - ε)⁻¹ := by linarith [hright_hi, hmem.2]
    have hν0 : 0 < ν := lt_trans (inv_pos.mpr hlam_add_pos) hlo
    refine ⟨?_, hν0⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · have : lam - ε < ν⁻¹ := (lt_inv_comm₀ hlam_sub_pos hν0).mpr hhi
      linarith
    · have : ν⁻¹ < lam + ε := (inv_lt_comm₀ hν0 hlam_add_pos).mpr hlo
      linarith
  have hS_eq : (S : Set ℝ) = {lam_h : ℝ | lam_h ∈ Metric.ball lam ε ∧
      ∃ u_h : discreteOrthSubmodule (ah i) (bh i), u_h ≠ 0 ∧
        ∀ v_h : discreteOrthSubmodule (ah i) (bh i),
          ah i (u_h : Wh i) v_h = lam_h * bh i u_h v_h} := by
    ext lam_h
    simp only [S, Finset.coe_image, mem_image, Finset.mem_coe, mem_ofPred_eq]
    constructor
    · rintro ⟨ν, hν, rfl⟩
      obtain ⟨hball, hν0⟩ := hν_in_ball ν hν
      have hmem : Module.End.HasEigenvalue (Th_amb i).toLinearMap ν := by
        have h : ν ∈ (S_rec : Set ℝ) := Finset.mem_coe.mpr hν
        rw [hS_rec_eq] at h
        exact h.2
      obtain ⟨g, hg_mem, hg0⟩ := hmem.exists_hasEigenvector
      refine ⟨hball, (equiv_W i).symm g, ?_, ?_⟩
      · exact (map_ne_zero_iff (equiv_W i).symm (equiv_W i).symm.injective).mpr hg0
      · have heig_g : (equiv_W i).symm g ∈ Module.End.eigenspace
            (discreteOrthOp (hah i) (bh i) (hbh_symm i)).toLinearMap ν := by
          rw [Module.End.mem_eigenspace_iff, coe_coe] at hg_mem ⊢
          have h1 := congrArg (equiv_W i).symm hg_mem
          simpa [Th_amb, map_smul] using h1
        rw [← inv_inv ν] at heig_g
        rw [← mem_discreteVariationalEigenspace_iff,
          variationalEigenspace_eq_eigenspace_discreteOrthOp (hah i) (hbh_symm i)
            (inv_pos.mpr hν0)]
        exact heig_g
    · rintro ⟨hball, u_h, hu0, hu_eq⟩
      have hν_eig := (variationalEigenvalue_iff_hasEigenvalue_discreteOrthOp
        (hah i) (hbh_symm i) (hbh_psd i) lam_h).mp ⟨u_h, hu0, hu_eq⟩
      have hlam_pos : 0 < lam_h := hν_eig.1
      have hTh_amb_eig : Module.End.HasEigenvalue (Th_amb i).toLinearMap lam_h⁻¹ := by
        obtain ⟨v_h, hv_mem, hv0⟩ := hν_eig.2.exists_hasEigenvector
        refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_,
          (map_ne_zero_iff (equiv_W i) (equiv_W i).injective).mpr hv0⟩
        rw [Module.End.mem_eigenspace_iff, coe_coe] at hv_mem ⊢
        change (equiv_W i) (discreteOrthOp (hah i) (bh i) (hbh_symm i)
          ((equiv_W i).symm ((equiv_W i) v_h))) = lam_h⁻¹ • (equiv_W i) v_h
        rw [LinearIsometryEquiv.symm_apply_apply, hv_mem, map_smul]
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
      have hinv_lo : (lam + ε)⁻¹ < lam_h⁻¹ := inv_strictAnti₀ hlam_pos (by linarith [hball.2])
      have hinv_hi : lam_h⁻¹ < (lam - ε)⁻¹ := inv_strictAnti₀ hlam_sub_pos (by linarith [hball.1])
      have hball_rec : lam_h⁻¹ ∈ Metric.ball lam⁻¹ δ := by
        by_contra hnot
        rw [Metric.mem_ball, Real.dist_eq, abs_lt, not_and_or, not_lt, not_lt] at hnot
        rcases hnot with hle | hge
        · exact hnoL lam_h⁻¹ ⟨hinv_lo.le, by linarith⟩ hTh_amb_eig
        · exact hnoR lam_h⁻¹ ⟨by linarith, hinv_hi.le⟩ hTh_amb_eig
      refine ⟨lam_h⁻¹, ?_, inv_inv lam_h⟩
      rw [← Finset.mem_coe, hS_rec_eq]
      exact ⟨hball_rec, hTh_amb_eig⟩
  refine ⟨S, hS_eq, hS_rec_ne.image _, ?_⟩
  rw [Finset.sum_image (fun x _ y _ hxy ↦ inv_injective hxy)]
  have heig_dim_L : ∀ ν ∈ S_rec,
      Module.finrank ℝ (discreteVariationalEigenspace (ah i) (bh i) ν⁻¹) =
      Module.finrank ℝ (Module.End.eigenspace (Th_amb i).toLinearMap ν) := fun ν hν ↦ by
    have hν0 : 0 < ν := (hν_in_ball ν hν).2
    have hS1_eq : discreteVariationalEigenspace (ah i) (bh i) ν⁻¹ =
        Module.End.eigenspace (discreteOrthOp (hah i) (bh i) (hbh_symm i)).toLinearMap ν := by
      simpa only [inv_inv] using
        variationalEigenspace_eq_eigenspace_discreteOrthOp (hah i) (hbh_symm i) (inv_pos.mpr hν0)
    let e_amb :
        Module.End.eigenspace (discreteOrthOp (hah i) (bh i) (hbh_symm i)).toLinearMap ν ≃ₗ[ℝ]
          Module.End.eigenspace (Th_amb i).toLinearMap ν :=
      { toFun := fun x ↦ ⟨equiv_W i x.1, by
          have hx := Module.End.mem_eigenspace_iff.mp x.2
          rw [Module.End.mem_eigenspace_iff, coe_coe]
          change equiv_W i (discreteOrthOp (hah i) (bh i) (hbh_symm i)
            ((equiv_W i).symm (equiv_W i x.1))) = ν • equiv_W i x.1
          rw [LinearIsometryEquiv.symm_apply_apply]
          change equiv_W i ((discreteOrthOp (hah i) (bh i) (hbh_symm i)).toLinearMap x.1) = _
          rw [hx, map_smul]⟩
        invFun := fun y ↦ ⟨(equiv_W i).symm y.1, by
          have hy := Module.End.mem_eigenspace_iff.mp y.2
          rw [Module.End.mem_eigenspace_iff, coe_coe]
          have h1 := congrArg (equiv_W i).symm hy
          simpa [Th_amb, map_smul] using h1⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add (equiv_W i) _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul (equiv_W i) _ _)
        left_inv := fun x ↦ Subtype.ext (LinearIsometryEquiv.symm_apply_apply _ _)
        right_inv := fun y ↦ Subtype.ext (LinearIsometryEquiv.apply_symm_apply _ _) }
    rw [hS1_eq, e_amb.finrank_eq]
  rw [Finset.sum_congr rfl heig_dim_L, hS_rec_sum]
  have hS_cont_eq :
      variationalEigenspace a b ι_emb lam = Module.End.eigenspace T.toLinearMap lam⁻¹ := by
    ext w
    rw [mem_variationalEigenspace_iff]
    exact heig_var lam hlam w
  rw [hS_cont_eq]

end DNRVariational

end ContinuousLinearMap

end
