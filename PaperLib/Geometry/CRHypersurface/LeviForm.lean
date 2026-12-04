/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.CRHypersurface.Basic
public import TauCeti.Analysis.Complex.LeviForm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.IntervalIntegral

/-!
# Intrinsic CR Levi Nondegeneracy, Hadamard Division, and Local Biholomorphisms

Intrinsic theory of real-analytic Hadamard division on regular level sets, Cauchy–Riemann (CR) Levi
nondegeneracy, and local biholomorphisms on complex normed spaces, proved unconditionally under
standard Lean axioms:

- Real-analytic Hadamard division on regular level sets in finite-dimensional real normed spaces
  (`PaperLib.exists_analyticAt_mul_eq_of_zero_on_levelSet`).
- Intrinsic CR Levi nondegeneracy `PaperLib.IsCRLeviNondegenerateAt`, the CR Levi degenerate locus
  `PaperLib.crLeviDegenerateLocus`, open-neighborhood invariance, and defining-function independence
  `PaperLib.isCRLeviNondegenerateAt_iff_of_definingFun` (together with its coordinate tangent-space
  specialization `PaperLib.isCRLeviNondegenerateAt_iff_crHypersurfaceTangent_of_definingFun`).
- Local biholomorphisms `PaperLib.LocalBiholomorphismAt` and `PaperLib.IsLocallyBiholomorphicAt`,
  groupoid functoriality (`refl`, `symm`, `trans`, `mapContinuousLinearEquiv`), complex-affine
  coordinate changes `PaperLib.localBiholomorphismAtAffine`, and biholomorphic invariance of CR Levi
  nondegeneracy `PaperLib.LocalBiholomorphismAt.isCRLeviNondegenerateAt_iff`.

## Main definitions

- `PaperLib.IsCRLeviNondegenerateAt`, `PaperLib.crLeviDegenerateLocus`.
- `PaperLib.LocalBiholomorphismAt`, `PaperLib.IsLocallyBiholomorphicAt`,
  `PaperLib.localBiholomorphismAtAffine`.

## Main results

- `PaperLib.exists_analyticAt_mul_eq_of_zero_on_levelSet`.
- `PaperLib.isCRLeviNondegenerateAt_iff_of_definingFun`,
  `PaperLib.isCRLeviNondegenerateAt_iff_crHypersurfaceTangent_of_definingFun`.
- `PaperLib.LocalBiholomorphismAt.isCRLeviNondegenerateAt_iff`,
  `PaperLib.IsLocallyBiholomorphicAt.isCRLeviNondegenerateAt_iff`,
  `PaperLib.isCRLeviNondegenerateAt_affine_image_iff`.

## References

- M. S. Baouendi, P. Ebenfelt, and L. P. Rothschild, *Real Submanifolds in Complex Space and Their
  Mappings*, Princeton University Press (1999), DOI `10.1515/9781400883967`.
- H. Jacobowitz, *An Introduction to CR Structures*, Mathematical Surveys and Monographs 32,
  American Mathematical Society (1990), DOI `10.1090/surv/032`.
- S. G. Krantz, *Function Theory of Several Complex Variables*, AMS Chelsea Publishing (2001),
  DOI `10.1090/chel/340`.
- S. M. Webster, *Pseudo-Hermitian structures on a real hypersurface*, J. Differential Geom. 13
  (1978), 25–41, DOI `10.4310/jdg/1214434345`.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff Interval

namespace PaperLib

private def hadamardScaleCLM {m : ℕ} (idx : Fin m) (t : ℝ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    if i = idx then t • ContinuousLinearMap.proj idx else ContinuousLinearMap.proj i

private lemma hadamardScaleCLM_apply {m : ℕ} (idx : Fin m) (t : ℝ) (u : Fin m → ℝ) (i : Fin m) :
    hadamardScaleCLM idx t u i = if i = idx then t * u idx else u i := by
  simp only [hadamardScaleCLM, ContinuousLinearMap.pi_apply]
  split_ifs with h
  · simp [smul_eq_mul]
  · simp

private lemma norm_hadamardScaleCLM_le_one {m : ℕ} (idx : Fin m) {t : ℝ} (ht : |t| ≤ 1) :
    ‖hadamardScaleCLM idx t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg u)]
  intro i
  rw [hadamardScaleCLM_apply]
  split_ifs with h
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ht |>.trans (norm_le_pi_norm u idx)
  · exact norm_le_pi_norm u i

private lemma exists_analyticAt_coord_mul_of_zero_slice {m : ℕ} (idx : Fin m)
    {G : (Fin m → ℝ) → ℝ} {c : Fin m → ℝ} (hG : AnalyticAt ℝ G c) (hc : c idx = 0)
    (hzero : ∀ᶠ u in 𝓝 c, u idx = 0 → G u = 0) :
    ∃ H : (Fin m → ℝ) → ℝ, AnalyticAt ℝ H c ∧ G =ᶠ[𝓝 c] (fun u ↦ u idx) * H := by
  let ev : ((Fin m → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single idx 1)
  let dG : (Fin m → ℝ) → ℝ := fun w ↦ ev (fderiv ℝ G w)
  have hdG_an : AnalyticAt ℝ dG c := (ev.analyticAt (fderiv ℝ G c)).comp hG.fderiv
  have hL_cont : Continuous (hadamardScaleCLM idx) := by
    refine continuous_clm_apply.mpr fun u ↦ continuous_pi fun i ↦ ?_
    simp only [hadamardScaleCLM_apply]
    split_ifs
    · exact continuous_id.mul continuous_const
    · exact continuous_const
  have hL_meas : AEStronglyMeasurable (hadamardScaleCLM idx) (volume.restrict (Ι (0 : ℝ) 1)) :=
    hL_cont.aestronglyMeasurable
  have hL_norm : ∀ᵐ t, t ∈ Ι (0 : ℝ) 1 → ‖hadamardScaleCLM idx t‖ ≤ 1 := by
    refine Eventually.of_forall fun t ht ↦ norm_hadamardScaleCLM_le_one idx ?_
    rw [uIoc_of_le zero_le_one] at ht
    rw [abs_le]
    exact ⟨by linarith [ht.1], ht.2⟩
  let H : (Fin m → ℝ) → ℝ := fun u ↦ ∫ t in (0 : ℝ)..1, dG (c + hadamardScaleCLM idx t (u - c))
  have hH_an : AnalyticAt ℝ H c := hdG_an.intervalIntegral_comp hL_meas hL_norm
  obtain ⟨U, hU_nhds, hG_anU⟩ := hG.exists_mem_nhds_analyticOnNhd
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU_nhds hzero)
  refine ⟨H, hH_an, ?_⟩
  filter_upwards [Metric.ball_mem_nhds c hε] with u hu
  let γ : ℝ → Fin m → ℝ := fun t ↦ c + hadamardScaleCLM idx t (u - c)
  have hγ_eq : ∀ t, γ t = Function.update u idx 0 + t • Pi.single idx (u idx) := fun t ↦ by
    ext i
    simp only [γ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, hadamardScaleCLM_apply, smul_eq_mul]
    by_cases h : i = idx
    · subst h; simp [hc]
    · simp [h]
  have hγ_ball : ∀ t ∈ uIcc (0 : ℝ) 1, γ t ∈ Metric.ball c ε := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hle := (hadamardScaleCLM idx t).le_opNorm (u - c)
    have hop := norm_hadamardScaleCLM_le_one idx ht_abs
    have hu_norm : ‖u - c‖ < ε := by simpa [dist_eq_norm] using hu
    calc
      ‖hadamardScaleCLM idx t (u - c)‖ ≤ ‖hadamardScaleCLM idx t‖ * ‖u - c‖ := hle
      _ ≤ 1 * ‖u - c‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
      _ < ε := by linarith
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s ↦ G (γ s)) (u idx * dG (γ t)) t := by
    intro t ht
    have hγ_has : HasDerivAt γ (Pi.single idx (u idx)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Function.update u idx 0 + s • Pi.single idx (u idx))
          ((1 : ℝ) • Pi.single idx (u idx)) t :=
        ((hasDerivAt_id' t).smul_const (Pi.single idx (u idx))).const_add (Function.update u idx 0)
      rw [one_smul] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall hγ_eq)
    have hG_diff : HasFDerivAt G (fderiv ℝ G (γ t)) (γ t) :=
      (hG_anU (γ t) (hball (hγ_ball t ht)).1).differentiableAt.hasFDerivAt
    have hcomp := hG_diff.comp_hasDerivAt t hγ_has
    have hval_eq : fderiv ℝ G (γ t) (Pi.single idx (u idx)) = u idx * dG (γ t) := by
      have hsmul : Pi.single idx (u idx) = u idx • Pi.single idx (1 : ℝ) := by
        ext i; by_cases hi : i = idx <;> simp [hi]
      rw [hsmul, map_smul, smul_eq_mul]
      rfl
    exact hval_eq ▸ hcomp
  have hint : IntervalIntegrable (fun t ↦ u idx * dG (γ t)) volume 0 1 := by
    have hdG_ball : ContinuousOn dG (Metric.ball c ε) := fun w hw ↦
      ((ev.analyticAt (fderiv ℝ G w)).comp
        (hG_anU w (hball hw).1).fderiv).continuousAt.continuousWithinAt
    have hγ_cont : Continuous γ :=
      continuous_const.add (hL_cont.clm_apply continuous_const)
    exact (continuousOn_const.mul
      (hdG_ball.comp hγ_cont.continuousOn fun t ht ↦ hγ_ball t ht)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hγ0 : G (γ 0) = 0 := by
    refine (hball (hγ_ball 0 (by simp))).2 ?_
    simp [hγ_eq]
  have hγ1 : γ 1 = u := by
    ext i; by_cases hi : i = idx <;> simp [hγ_eq, hi]
  rw [hγ1, hγ0, sub_zero, intervalIntegral.integral_const_mul] at hftc
  simpa [H, γ, Pi.mul_apply] using hftc.symm

/-- **Real-analytic Hadamard division on regular level sets.** If $E$ is a finite-dimensional real
normed space, $\rho \colon E \to \mathbb{R}$ is real-analytic on an open neighborhood $V$ of
$p \in E$ with $\rho(p) = 0$ and $\mathrm{D}\rho(p) \ne 0$, and $g \colon E \to \mathbb{R}$ is
real-analytic at $p$ and vanishes near $p$ wherever $\rho = 0$, then there exists a real-analytic
function $h \colon E \to \mathbb{R}$ at $p$ such that $g =^{\mathcal{N}(p)} h \cdot \rho$. -/
theorem exists_analyticAt_mul_eq_of_zero_on_levelSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} {ρ g : E → ℝ} {p : E}
    (hVo : IsOpen V) (hpV : p ∈ V) (hρ : AnalyticOnNhd ℝ ρ V) (hρp : ρ p = 0)
    (hfd : fderiv ℝ ρ p ≠ 0) (hg : AnalyticAt ℝ g p)
    (hzero : ∀ᶠ y in 𝓝 p, ρ y = 0 → g y = 0) :
    ∃ h : E → ℝ, AnalyticAt ℝ h p ∧ g =ᶠ[𝓝 p] h * ρ := by
  have : Nontrivial E := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hfd (ContinuousLinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0, map_zero, map_zero])
  let m : ℕ := Module.finrank ℝ E
  have hk : 1 ≤ m := Module.finrank_pos
  let e : E ≃L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have hcont_fd : ContinuousOn (fun y ↦ fderiv ℝ ρ y) V :=
    fun y hy ↦ (hρ y hy).fderiv.continuousAt.continuousWithinAt
  let V' : Set E := {y ∈ V | fderiv ℝ ρ y ≠ 0}
  have hV'o : IsOpen V' := hcont_fd.isOpen_inter_preimage hVo isOpen_ne
  let U : Set (Fin m → ℝ) := e.symm ⁻¹' V'
  have hUo : IsOpen U := hV'o.preimage e.symm.continuous
  have hpeU : e p ∈ U := ⟨by simpa using hpV, by simpa using hfd⟩
  let F : (Fin m → ℝ) → Fin 1 → ℝ := fun u _ ↦ ρ (e.symm u)
  have hF_an : AnalyticOnNhd ℝ F U := fun u hu ↦
    analyticAt_pi_iff.mpr fun _ ↦ (hρ (e.symm u) hu.1).comp (e.symm.analyticAt u)
  have hsurj : ∀ u ∈ U, F u = 0 → Function.Surjective (fderiv ℝ F u) := by
    intro u hu _ w
    obtain ⟨v, hv⟩ := surjective_of_ne_zero_clm hu.2 (w 0)
    have hdF : HasFDerivAt F
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦
          (fderiv ℝ ρ (e.symm u)).comp e.symm.toContinuousLinearMap) u := by
      have h1 := (hρ (e.symm u) hu.1).differentiableAt.hasFDerivAt.comp u e.symm.hasFDerivAt
      exact hasFDerivAt_pi.mpr fun _ ↦ h1
    refine ⟨e v, ?_⟩
    ext j; fin_cases j
    simp [hdF.fderiv, hv]
  have hFep : F (e p) = 0 := funext fun _ ↦ by simpa [F] using hρp
  have hsub : IsAnalyticSubmanifold (m - 1) {u ∈ U | F u = 0} :=
    isAnalyticSubmanifold_setOf_eq_of_surjective_fderiv hk hUo hF_an ⟨e p, hpeU, hFep⟩ hsurj
  obtain ⟨φ, hxφ, hφ⟩ := hsub.exists_isAnalyticChart (e p) ⟨hpeU, hFep⟩
  let c := φ (e p)
  let idx : Fin m := ⟨m - 1, Nat.sub_lt hk Nat.one_pos⟩
  let π : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj idx
  have hc_idx : c idx = 0 := (hφ.mem_iff hxφ).mp ⟨hpeU, hFep⟩ idx (by simp [idx])
  have hc_tgt : c ∈ φ.target := φ.map_source hxφ
  have hψ_an : AnalyticAt ℝ (fun u ↦ e.symm (φ.symm u)) c :=
    (e.symm.analyticAt _).comp (hφ.analyticOnNhd_symm c hc_tgt)
  have hψ_c : e.symm (φ.symm c) = p := by simp [c, φ.left_inv hxφ]
  have hslice_ρ : ∀ᶠ u in 𝓝 c, u idx = 0 → ρ (e.symm (φ.symm u)) = 0 := by
    filter_upwards [φ.open_target.mem_nhds hc_tgt] with u hu h0
    have hmem : φ.symm u ∈ {v ∈ U | F v = 0} := by
      refine (hφ.mem_iff (φ.map_target hu)).mpr fun i hi ↦ ?_
      rw [φ.right_inv hu]
      have hi_eq : i = idx := Fin.ext (by have := i.isLt; simp [idx]; omega)
      rwa [hi_eq]
    exact congr_fun hmem.2 0
  have hslice_g : ∀ᶠ u in 𝓝 c, u idx = 0 → g (e.symm (φ.symm u)) = 0 := by
    have hlim : Tendsto (fun u ↦ e.symm (φ.symm u)) (𝓝 c) (𝓝 p) :=
      hψ_c ▸ hψ_an.continuousAt.tendsto
    filter_upwards [hslice_ρ, hlim.eventually hzero] with u huρ hug h0
    exact hug (huρ h0)
  obtain ⟨H₁, hH₁_an, hG₁⟩ := exists_analyticAt_coord_mul_of_zero_slice idx
    (hg.comp_of_eq hψ_an hψ_c) hc_idx hslice_g
  obtain ⟨H₂, hH₂_an, hG₂⟩ := exists_analyticAt_coord_mul_of_zero_slice idx
    ((hρ p hpV).comp_of_eq hψ_an hψ_c) hc_idx hslice_ρ
  let ρ₀ : E → ℝ := fun y ↦ π (φ (e y))
  let h₁ : E → ℝ := fun y ↦ H₁ (φ (e y))
  let h₂ : E → ℝ := fun y ↦ H₂ (φ (e y))
  have hφe_an : AnalyticAt ℝ (fun y ↦ φ (e y)) p :=
    (hφ.analyticOnNhd (e p) hxφ).comp_of_eq (e.analyticAt p) rfl
  have hh₁_an : AnalyticAt ℝ h₁ p := hH₁_an.comp_of_eq hφe_an rfl
  have hh₂_an : AnalyticAt ℝ h₂ p := hH₂_an.comp_of_eq hφe_an rfl
  have hρ₀_an : AnalyticAt ℝ ρ₀ p := (π.analyticAt (φ (e p))).comp_of_eq hφe_an rfl
  have hρ₀_p : ρ₀ p = 0 := hc_idx
  have hg_eq : g =ᶠ[𝓝 p] h₁ * ρ₀ := by
    filter_upwards [e.continuous.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hxφ),
      hφe_an.continuousAt.tendsto.eventually hG₁] with y hySrc hyG
    have h1 : g (e.symm (φ.symm (φ (e y)))) = φ (e y) idx * H₁ (φ (e y)) := hyG
    rw [φ.left_inv hySrc, e.symm_apply_apply] at h1
    simpa only [Pi.mul_apply, h₁, ρ₀, π, ContinuousLinearMap.proj_apply, mul_comm] using h1
  have hρ_eq : ρ =ᶠ[𝓝 p] h₂ * ρ₀ := by
    filter_upwards [e.continuous.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hxφ),
      hφe_an.continuousAt.tendsto.eventually hG₂] with y hySrc hyG
    have h1 : ρ (e.symm (φ.symm (φ (e y)))) = φ (e y) idx * H₂ (φ (e y)) := hyG
    rw [φ.left_inv hySrc, e.symm_apply_apply] at h1
    simpa only [Pi.mul_apply, h₂, ρ₀, π, ContinuousLinearMap.proj_apply, mul_comm] using h1
  have hh₂_ne : h₂ p ≠ 0 := by
    intro hh₂0
    have hd_prod : HasFDerivAt (h₂ * ρ₀)
        (h₂ p • fderiv ℝ ρ₀ p + ρ₀ p • fderiv ℝ h₂ p) p := by
      simpa [add_comm] using hh₂_an.differentiableAt.hasFDerivAt.mul
        hρ₀_an.differentiableAt.hasFDerivAt
    have hd_ρ := hd_prod.congr_of_eventuallyEq hρ_eq
    rw [hh₂0, hρ₀_p, zero_smul, zero_smul, add_zero] at hd_ρ
    exact hfd hd_ρ.fderiv
  refine ⟨fun y ↦ h₁ y / h₂ y, hh₁_an.div hh₂_an hh₂_ne, ?_⟩
  filter_upwards [hg_eq, hρ_eq, hh₂_an.continuousAt.eventually_ne hh₂_ne] with y hyg hyρ hyne
  simp only [Pi.mul_apply] at hyg hyρ ⊢
  rw [hyg, hyρ]
  field_simp [hyne]

/-- A subset $M \subseteq E$ of a complex normed space $E$ is *CR Levi nondegenerate at $p$* if $p$
lies in an open neighborhood $V$ on which $M$ is cut out by a real-analytic defining function
$\rho \colon E \to \mathbb{R}$ with $\mathrm{D}\rho(p) \ne 0$ whose Hermitian Levi form
$\mathcal{L}_\rho(p)$ has trivial radical on the complex tangent hyperplane
$\ker(\partial\rho(p))$. -/
@[expose] def IsCRLeviNondegenerateAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Set E) (p : E) : Prop :=
  ∃ (V : Set E) (ρ : E → ℝ),
    IsOpen V ∧ p ∈ V ∧ AnalyticOnNhd ℝ ρ V ∧
    M ∩ V = {y ∈ V | ρ y = 0} ∧ ρ p = 0 ∧ fderiv ℝ ρ p ≠ 0 ∧
    ∀ v ∈ LinearMap.ker (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ p)).toLinearMap,
      (∀ w ∈ LinearMap.ker (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ p)).toLinearMap,
        leviForm ρ p w v = 0) → v = 0

/-- Every CR Levi nondegenerate point of $M$ belongs to $M$. -/
theorem IsCRLeviNondegenerateAt.mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Set E} {p : E} (h : IsCRLeviNondegenerateAt M p) : p ∈ M := by
  obtain ⟨V, ρ, _, hpV, _, hset, hρp, _, _⟩ := h
  exact (show p ∈ M ∩ V from hset.symm ▸ ⟨hpV, hρp⟩).1

/-- The *CR Levi degenerate locus* $\Sigma_{\mathrm{LD}}(M) \subseteq M$ consisting of all points of
$M$ at which $M$ is not CR Levi nondegenerate. -/
@[expose] def crLeviDegenerateLocus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Set E) : Set E :=
  {p ∈ M | ¬IsCRLeviNondegenerateAt M p}

/-- The CR Levi-degenerate locus $\Sigma_{\mathrm{LD}}(M)$ is a subset of $M$. -/
theorem crLeviDegenerateLocus_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Set E) : crLeviDegenerateLocus M ⊆ M :=
  fun _ hp ↦ hp.1

/-- Membership characterization for the CR Levi degenerate locus `crLeviDegenerateLocus`. -/
theorem mem_crLeviDegenerateLocus_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Set E} {p : E} :
    p ∈ crLeviDegenerateLocus M ↔ p ∈ M ∧ ¬IsCRLeviNondegenerateAt M p :=
  Iff.rfl

/-- A point lies in $M \setminus \Sigma_{\mathrm{LD}}(M)$ if and only if $M$ is CR Levi
nondegenerate there. -/
theorem mem_diff_crLeviDegenerateLocus_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Set E} {p : E} :
    p ∈ M \ crLeviDegenerateLocus M ↔ IsCRLeviNondegenerateAt M p :=
  ⟨fun ⟨hpM, hnot⟩ ↦ by by_contra h; exact hnot ⟨hpM, h⟩,
    fun h ↦ ⟨h.mem, fun ⟨_, hnot⟩ ↦ hnot h⟩⟩

/-- Intersecting $M$ with an open neighborhood of $p$ leaves `IsCRLeviNondegenerateAt` unchanged. -/
theorem isCRLeviNondegenerateAt_inter_open_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {M U : Set E} {p : E} (hU : IsOpen U) (hpU : p ∈ U) :
    IsCRLeviNondegenerateAt (M ∩ U) p ↔ IsCRLeviNondegenerateAt M p := by
  constructor
  · rintro ⟨V, ρ, hVo, hpV, hρ, hset, hρp, hfd, hnd⟩
    refine ⟨V ∩ U, ρ, hVo.inter hU, ⟨hpV, hpU⟩, hρ.mono inter_subset_left, ?_, hρp, hfd, hnd⟩
    ext y
    have hy := Set.ext_iff.mp hset y
    simp only [mem_inter_iff, mem_ofPred_eq] at hy ⊢
    exact ⟨fun ⟨hyM, hyV, hyU⟩ ↦ ⟨⟨hyV, hyU⟩, (hy.mp ⟨⟨hyM, hyU⟩, hyV⟩).2⟩,
      fun ⟨⟨hyV, hyU⟩, h0⟩ ↦ ⟨(hy.mpr ⟨hyV, h0⟩).1.1, hyV, hyU⟩⟩
  · rintro ⟨V, ρ, hVo, hpV, hρ, hset, hρp, hfd, hnd⟩
    refine ⟨V ∩ U, ρ, hVo.inter hU, ⟨hpV, hpU⟩, hρ.mono inter_subset_left, ?_, hρp, hfd, hnd⟩
    ext y
    have hy := Set.ext_iff.mp hset y
    simp only [mem_inter_iff, mem_ofPred_eq] at hy ⊢
    exact ⟨fun ⟨⟨hyM, hyU⟩, hyV, _⟩ ↦ ⟨⟨hyV, hyU⟩, (hy.mp ⟨hyM, hyV⟩).2⟩,
      fun ⟨⟨hyV, hyU⟩, h0⟩ ↦ ⟨⟨(hy.mpr ⟨hyV, h0⟩).1, hyU⟩, hyV, hyU⟩⟩

/-- **Defining-function independence of CR Levi nondegeneracy.** On a finite-dimensional complex
normed space $E$, for *any* local real-analytic defining function $\rho'$ of $M$ near $p$ with
$\mathrm{D}\rho'(p) \ne 0$, $M$ is CR Levi nondegenerate at $p$ if and only if
$\mathcal{L}_{\rho'}(p)$ has trivial radical on $\ker(\partial\rho'(p))$. -/
theorem isCRLeviNondegenerateAt_iff_of_definingFun
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    {M V' : Set E} {ρ' : E → ℝ} {p : E}
    (hV'o : IsOpen V') (hpV' : p ∈ V') (hρ' : AnalyticOnNhd ℝ ρ' V')
    (hset' : M ∩ V' = {y ∈ V' | ρ' y = 0}) (hρ'p : ρ' p = 0) (hfd' : fderiv ℝ ρ' p ≠ 0) :
    IsCRLeviNondegenerateAt M p ↔
      ∀ v ∈ LinearMap.ker (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ' p)).toLinearMap,
        (∀ w ∈ LinearMap.ker (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ' p)).toLinearMap,
          leviForm ρ' p w v = 0) → v = 0 := by
  refine ⟨?_, fun hnd ↦ ⟨V', ρ', hV'o, hpV', hρ', hset', hρ'p, hfd', hnd⟩⟩
  rintro ⟨V, ρ, hVo, hpV, hρ, hset, hρp, hfd, hnd⟩
  have hzero : ∀ᶠ y in 𝓝 p, ρ y = 0 → ρ' y = 0 := by
    filter_upwards [hVo.mem_nhds hpV, hV'o.mem_nhds hpV'] with y hyV hyV' h0
    have hyM : y ∈ M := (show y ∈ M ∩ V from hset.symm ▸ ⟨hyV, h0⟩).1
    exact (show y ∈ {z ∈ V' | ρ' z = 0} from hset' ▸ ⟨hyM, hyV'⟩).2
  obtain ⟨h, hh_an, hmul⟩ :=
    exists_analyticAt_mul_eq_of_zero_on_levelSet hVo hpV hρ hρp hfd (hρ' p hpV') hzero
  have hd_prod : HasFDerivAt (h * ρ) (h p • fderiv ℝ ρ p + ρ p • fderiv ℝ h p) p := by
    simpa [add_comm] using hh_an.differentiableAt.hasFDerivAt.mul
      (hρ p hpV).differentiableAt.hasFDerivAt
  have hd_ρ' := hd_prod.congr_of_eventuallyEq hmul
  rw [hρp, zero_smul, add_zero] at hd_ρ'
  have hfd_eq : fderiv ℝ ρ' p = h p • fderiv ℝ ρ p := hd_ρ'.fderiv
  have hhp_ne : h p ≠ 0 := fun hh0 ↦ by
    rw [hh0, zero_smul] at hfd_eq
    exact hfd' hfd_eq
  have hker_eq :
      LinearMap.ker (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ' p)).toLinearMap =
        LinearMap.ker (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ p)).toLinearMap := by
    ext u
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, StrongDual.extendRCLike_apply,
      hfd_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_eq_complex_ofReal,
      ofReal_mul]
    have hfact :
        (h p : ℂ) * (fderiv ℝ ρ p u : ℂ) -
            Complex.I * ((h p : ℂ) * (fderiv ℝ ρ p (Complex.I • u) : ℂ)) =
          (h p : ℂ) * ((fderiv ℝ ρ p u : ℂ) - Complex.I * (fderiv ℝ ρ p (Complex.I • u) : ℂ)) := by
      ring
    rw [show (RCLike.I : ℂ) = Complex.I from rfl, hfact, mul_eq_zero,
      or_iff_right (Complex.ofReal_ne_zero.mpr hhp_ne)]
  intro v hv hall
  rw [hker_eq] at hv
  refine hnd v hv fun w hw ↦ ?_
  have hw0 : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ p) w = 0 := LinearMap.mem_ker.mp hw
  have hv0 : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ p) v = 0 := LinearMap.mem_ker.mp hv
  have hlevi := hall w (hker_eq ▸ hw)
  rw [leviForm_congr_of_eventuallyEq hmul,
    leviForm_mul_apply hh_an.contDiffAt (hρ p hpV).contDiffAt] at hlevi
  simp only [hρp, ofReal_zero, zero_mul, add_zero, hw0, hv0, map_zero, mul_zero] at hlevi
  exact (mul_eq_zero.mp hlevi).resolve_left (Complex.ofReal_ne_zero.mpr hhp_ne)

/-- Coordinate specialization of defining-function independence of CR Levi nondegeneracy on
$(\mathrm{Fin}\, n \to \mathbb{C}) \times \mathbb{C}$, formulated in terms of the intrinsic CR
tangent space $T_p^{\mathrm{CR}} M$. -/
theorem isCRLeviNondegenerateAt_iff_crHypersurfaceTangent_of_definingFun {n : ℕ}
    {M V' : Set ((Fin n → ℂ) × ℂ)} {ρ' : (Fin n → ℂ) × ℂ → ℝ} {p : (Fin n → ℂ) × ℂ}
    (hV'o : IsOpen V') (hpV' : p ∈ V') (hρ' : AnalyticOnNhd ℝ ρ' V')
    (hset' : M ∩ V' = {y ∈ V' | ρ' y = 0}) (hρ'p : ρ' p = 0) (hfd' : fderiv ℝ ρ' p ≠ 0) :
    IsCRLeviNondegenerateAt M p ↔
      ∀ v ∈ crHypersurfaceTangent n M p,
        (∀ w ∈ crHypersurfaceTangent n M p, leviForm ρ' p w v = 0) → v = 0 := by
  rw [isCRLeviNondegenerateAt_iff_of_definingFun hV'o hpV' hρ' hset' hρ'p hfd',
    crHypersurfaceTangent_eq_ker_extendRCLike hV'o hpV' hρ' hset' hρ'p hfd']

/-- A local biholomorphism between two subsets $M, M' \subseteq E$ of a complex normed space $E$
sending a basepoint $p$ to $p'$, given by an `OpenPartialHomeomorph E E` that is complex-analytic
on its open source with complex-analytic inverse on its target and maps $M \cap \mathrm{source}$
onto $M' \cap \mathrm{target}$. -/
@[ext]
structure LocalBiholomorphismAt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M M' : Set E) (p p' : E) where
  /-- The underlying open partial homeomorphism between open neighborhoods of $p$ and $p'$. -/
  toOpenPartialHomeomorph : OpenPartialHomeomorph E E
  /-- The basepoint $p$ lies in the open source neighborhood. -/
  mem_source : p ∈ toOpenPartialHomeomorph.source
  /-- The partial homeomorphism sends $p$ to $p'$. -/
  map_pt : toOpenPartialHomeomorph p = p'
  /-- The forward map is complex-analytic on its open source neighborhood. -/
  analyticOnNhd_toFun : AnalyticOnNhd ℂ toOpenPartialHomeomorph toOpenPartialHomeomorph.source
  /-- The inverse map is complex-analytic on its open target neighborhood. -/
  analyticOnNhd_invFun :
    AnalyticOnNhd ℂ toOpenPartialHomeomorph.symm toOpenPartialHomeomorph.target
  /-- Within the source neighborhood, a point lies in $M$ if and only if its image lies in $M'$. -/
  maps_hypersurface :
    ∀ x ∈ toOpenPartialHomeomorph.source, x ∈ M ↔ toOpenPartialHomeomorph x ∈ M'

namespace LocalBiholomorphismAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {M M' M'' U : Set E} {p p' p'' : E}

/-- The target basepoint $p'$ belongs to `e.toOpenPartialHomeomorph.target`. -/
theorem mem_target (e : LocalBiholomorphismAt E M M' p p') :
    p' ∈ e.toOpenPartialHomeomorph.target := by
  have h := e.toOpenPartialHomeomorph.map_source e.mem_source
  rwa [e.map_pt] at h

@[simp]
theorem symm_map_pt (e : LocalBiholomorphismAt E M M' p p') :
    e.toOpenPartialHomeomorph.symm p' = p :=
  (congr_arg e.toOpenPartialHomeomorph.symm e.map_pt.symm).trans
    (e.toOpenPartialHomeomorph.left_inv e.mem_source)

/-- A local biholomorphism preserves basepoint membership in the distinguished subsets. -/
theorem mem_iff (e : LocalBiholomorphismAt E M M' p p') : p ∈ M ↔ p' ∈ M' := by
  rw [e.maps_hypersurface p e.mem_source, e.map_pt]

/-- Identity local biholomorphism of $(M, p)$ onto itself. -/
def refl (M : Set E) (p : E) : LocalBiholomorphismAt E M M p p where
  toOpenPartialHomeomorph := OpenPartialHomeomorph.refl E
  mem_source := mem_univ p
  map_pt := rfl
  analyticOnNhd_toFun := fun _ _ ↦ analyticAt_id
  analyticOnNhd_invFun := fun _ _ ↦ analyticAt_id
  maps_hypersurface := fun _ _ ↦ Iff.rfl

/-- Inverse of a local biholomorphism between $(M, p)$ and $(M', p')$. -/
def symm (e : LocalBiholomorphismAt E M M' p p') : LocalBiholomorphismAt E M' M p' p where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.symm
  mem_source := e.mem_target
  map_pt := e.symm_map_pt
  analyticOnNhd_toFun := e.analyticOnNhd_invFun
  analyticOnNhd_invFun := e.analyticOnNhd_toFun
  maps_hypersurface := fun y hy ↦ by
    have hsrc := e.toOpenPartialHomeomorph.map_target hy
    rw [e.maps_hypersurface _ hsrc, e.toOpenPartialHomeomorph.right_inv hy]

/-- Composition of two composable local biholomorphisms. -/
def trans (e₁ : LocalBiholomorphismAt E M M' p p')
    (e₂ : LocalBiholomorphismAt E M' M'' p' p'') :
    LocalBiholomorphismAt E M M'' p p'' where
  toOpenPartialHomeomorph := e₁.toOpenPartialHomeomorph.trans e₂.toOpenPartialHomeomorph
  mem_source := ⟨e₁.mem_source, by
    change e₁.toOpenPartialHomeomorph p ∈ e₂.toOpenPartialHomeomorph.source
    rw [e₁.map_pt]; exact e₂.mem_source⟩
  map_pt := by simp only [OpenPartialHomeomorph.trans_apply, e₁.map_pt, e₂.map_pt]
  analyticOnNhd_toFun := fun x hx ↦
    (e₂.analyticOnNhd_toFun _ hx.2).comp (e₁.analyticOnNhd_toFun x hx.1)
  analyticOnNhd_invFun := fun y hy ↦
    (e₁.analyticOnNhd_invFun _ hy.2).comp (e₂.analyticOnNhd_invFun y hy.1)
  maps_hypersurface := fun x hx ↦
    (e₁.maps_hypersurface x hx.1).trans (e₂.maps_hypersurface _ hx.2)

/-- Local biholomorphism induced by a global continuous $\mathbb{C}$-linear equivalence mapping
$M$ onto $M'$ and $p$ to $p'$. -/
def ofContinuousLinearEquiv (L : E ≃L[ℂ] E) (hM : ∀ x, x ∈ M ↔ L x ∈ M') (hp : L p = p') :
    LocalBiholomorphismAt E M M' p p' where
  toOpenPartialHomeomorph := L.toHomeomorph.toOpenPartialHomeomorph
  mem_source := mem_univ p
  map_pt := hp
  analyticOnNhd_toFun := L.analyticOnNhd _
  analyticOnNhd_invFun := L.symm.analyticOnNhd _
  maps_hypersurface := fun x _ ↦ hM x

/-- Conjugation of a local biholomorphism along a continuous $\mathbb{C}$-linear equivalence
$L : E \simeq_L[\mathbb{C}] F$. -/
def mapContinuousLinearEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E ≃L[ℂ] F) (e : LocalBiholomorphismAt E M M' p p') :
    LocalBiholomorphismAt F (L '' M) (L '' M') (L p) (L p') where
  toOpenPartialHomeomorph :=
    (L.symm.toHomeomorph.toOpenPartialHomeomorph.trans e.toOpenPartialHomeomorph).trans
      L.toHomeomorph.toOpenPartialHomeomorph
  mem_source := by
    simp [e.mem_source]
  map_pt := by
    simp [e.map_pt]
  analyticOnNhd_toFun := fun x hx ↦
    (L.analyticAt _).comp ((e.analyticOnNhd_toFun _ hx.1.2).comp (L.symm.analyticAt x))
  analyticOnNhd_invFun := fun y hy ↦
    (L.analyticAt _).comp ((e.analyticOnNhd_invFun _ hy.2.1).comp (L.symm.analyticAt y))
  maps_hypersurface := fun x hx ↦ by
    simp only [OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply,
      ContinuousLinearEquiv.coe_toHomeomorph, L.injective.mem_set_image]
    have hx' : L.symm x ∈ e.toOpenPartialHomeomorph.source := hx.1.2
    constructor
    · rintro ⟨z, hzM, rfl⟩
      rw [L.symm_apply_apply] at hx' ⊢
      exact (e.maps_hypersurface z hx').mp hzM
    · intro hmem
      exact ⟨L.symm x, (e.maps_hypersurface _ hx').mpr hmem, L.apply_symm_apply x⟩

/-- Restriction of a local biholomorphism at $p$ to the open-intersected source $M \cap U$. -/
def restrOpenSource (e : LocalBiholomorphismAt E M M' p p') (hU : IsOpen U) (hpU : p ∈ U) :
    LocalBiholomorphismAt E (M ∩ U) M' p p' where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.restrOpen U hU
  mem_source := ⟨e.mem_source, hpU⟩
  map_pt := e.map_pt
  analyticOnNhd_toFun := e.analyticOnNhd_toFun.mono Set.inter_subset_left
  analyticOnNhd_invFun := e.analyticOnNhd_invFun.mono Set.inter_subset_left
  maps_hypersurface := fun x hx ↦ by
    have hxU : x ∈ U := hx.2
    simpa [hxU] using e.maps_hypersurface x hx.1

/-- Extension of a local biholomorphism defined on $M \cap U$ (for open $U \ni p$) to $(M, p)$. -/
def ofInterOpenSource (e : LocalBiholomorphismAt E (M ∩ U) M' p p') (hU : IsOpen U)
    (hpU : p ∈ U) :
    LocalBiholomorphismAt E M M' p p' where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.restrOpen U hU
  mem_source := ⟨e.mem_source, hpU⟩
  map_pt := e.map_pt
  analyticOnNhd_toFun := e.analyticOnNhd_toFun.mono Set.inter_subset_left
  analyticOnNhd_invFun := e.analyticOnNhd_invFun.mono Set.inter_subset_left
  maps_hypersurface := fun x hx ↦ by
    have hxU : x ∈ U := hx.2
    simpa [hxU] using e.maps_hypersurface x hx.1

/-- Complex Fréchet derivative of `e.toOpenPartialHomeomorph` at $p$ composed on the right with
that of `e.toOpenPartialHomeomorph.symm` at $p'$ is the identity. -/
theorem fderiv_comp_fderiv_symm (e : LocalBiholomorphismAt E M M' p p') :
    (fderiv ℂ e.toOpenPartialHomeomorph p).comp
      (fderiv ℂ e.toOpenPartialHomeomorph.symm p') = ContinuousLinearMap.id ℂ E := by
  have hright : (e.toOpenPartialHomeomorph ∘ e.toOpenPartialHomeomorph.symm) =ᶠ[𝓝 p'] id := by
    filter_upwards [e.toOpenPartialHomeomorph.open_target.mem_nhds e.mem_target] with y hy
      using e.toOpenPartialHomeomorph.right_inv hy
  have hd1 := (e.analyticOnNhd_toFun p e.mem_source).differentiableAt.hasFDerivAt
  have hd2 := (e.analyticOnNhd_invFun p' e.mem_target).differentiableAt.hasFDerivAt
  have heq : e.toOpenPartialHomeomorph.symm p' = p := e.symm_map_pt
  have hd1' : HasFDerivAt e.toOpenPartialHomeomorph
      (fderiv ℂ e.toOpenPartialHomeomorph p) (e.toOpenPartialHomeomorph.symm p') := by
    rwa [heq]
  have hdc : HasFDerivAt (e.toOpenPartialHomeomorph ∘ e.toOpenPartialHomeomorph.symm)
      ((fderiv ℂ e.toOpenPartialHomeomorph p).comp
        (fderiv ℂ e.toOpenPartialHomeomorph.symm p')) p' :=
    hd1'.comp p' hd2
  exact hdc.unique ((hasFDerivAt_id p').congr_of_eventuallyEq hright)

/-- Complex Fréchet derivative of `e.toOpenPartialHomeomorph.symm` at $p'$ composed on the right
with that of `e.toOpenPartialHomeomorph` at $p$ is the identity. -/
theorem fderiv_symm_comp_fderiv (e : LocalBiholomorphismAt E M M' p p') :
    (fderiv ℂ e.toOpenPartialHomeomorph.symm p').comp
      (fderiv ℂ e.toOpenPartialHomeomorph p) = ContinuousLinearMap.id ℂ E :=
  e.symm.fderiv_comp_fderiv_symm

private lemma pullback_isCRLeviNondegenerateAt [CompleteSpace E]
    (e : LocalBiholomorphismAt E M M' p p')
    (h' : IsCRLeviNondegenerateAt M' p') :
    IsCRLeviNondegenerateAt M p := by
  obtain ⟨V', ρ', hV'o, hp'V', hρ', hset', hρ'p', hfd', hnd'⟩ := h'
  let Φ := e.toOpenPartialHomeomorph
  let V : Set E := Φ.source ∩ Φ ⁻¹' V'
  have hVo : IsOpen V := Φ.continuousOn.isOpen_inter_preimage Φ.open_source hV'o
  have hpV : p ∈ V := ⟨e.mem_source, by simp [Φ, e.map_pt, hp'V']⟩
  let ρ : E → ℝ := ρ' ∘ Φ
  have hρ_an : AnalyticOnNhd ℝ ρ V := fun x hx ↦
    (hρ' (Φ x) hx.2).comp (e.analyticOnNhd_toFun x hx.1).restrictScalars
  have hset : M ∩ V = {y ∈ V | ρ y = 0} := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, V, ρ, Function.comp_apply]
    constructor
    · rintro ⟨hyM, hySrc, hyV'⟩
      have hΦM' : Φ y ∈ M' ∩ V' := ⟨(e.maps_hypersurface y hySrc).mp hyM, hyV'⟩
      exact ⟨⟨hySrc, hyV'⟩, (show Φ y ∈ {z ∈ V' | ρ' z = 0} from hset' ▸ hΦM').2⟩
    · rintro ⟨⟨hySrc, hyV'⟩, h0⟩
      have hΦM' : Φ y ∈ M' ∩ V' := hset'.symm ▸ ⟨hyV', h0⟩
      exact ⟨(e.maps_hypersurface y hySrc).mpr hΦM'.1, hySrc, hyV'⟩
  have hρp : ρ p = 0 := by simp [ρ, Φ, e.map_pt, hρ'p']
  let DΦ := fderiv ℂ Φ p
  let DΦ_inv := fderiv ℂ Φ.symm p'
  have hcomp1 : DΦ.comp DΦ_inv = ContinuousLinearMap.id ℂ _ := e.fderiv_comp_fderiv_symm
  have hcomp2 : DΦ_inv.comp DΦ = ContinuousLinearMap.id ℂ _ := e.fderiv_symm_comp_fderiv
  have hd_Φ_real : HasFDerivAt Φ (DΦ.restrictScalars ℝ) p :=
    (e.analyticOnNhd_toFun p e.mem_source).differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hΦp : Φ p = p' := e.map_pt
  have hd_ρ'_p' : HasFDerivAt ρ' (fderiv ℝ ρ' p') (Φ p) := by
    rw [hΦp]
    exact (hρ' p' hp'V').differentiableAt.hasFDerivAt
  have hd_ρ : HasFDerivAt ρ ((fderiv ℝ ρ' p').comp (DΦ.restrictScalars ℝ)) p :=
    hd_ρ'_p'.comp p hd_Φ_real
  have hfd : fderiv ℝ ρ p ≠ 0 := by
    rw [hd_ρ.fderiv]
    intro h0
    obtain ⟨u, hu⟩ := surjective_of_ne_zero_clm hfd' 1
    have h1 : ((fderiv ℝ ρ' p').comp (DΦ.restrictScalars ℝ)) (DΦ_inv u) = 0 := by
      rw [h0]; rfl
    have h2 : DΦ (DΦ_inv u) = u := by
      simpa using ContinuousLinearMap.ext_iff.mp hcomp1 u
    change fderiv ℝ ρ' p' (DΦ (DΦ_inv u)) = 0 at h1
    rw [h2] at h1
    exact one_ne_zero (hu.symm.trans h1)
  have hmem_tan :
      ∀ v, v ∈ LinearMap.ker (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ p)).toLinearMap ↔
        DΦ v ∈ LinearMap.ker (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ' p')).toLinearMap := by
    intro v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_coe, StrongDual.extendRCLike_apply, StrongDual.extendRCLike_apply,
      hd_ρ.fderiv]
    simp [ContinuousLinearMap.comp_apply, map_smul]
  refine ⟨V, ρ, hVo, hpV, hρ_an, hset, hρp, hfd, fun v hv hall ↦ ?_⟩
  have hDΦv : DΦ v = 0 := by
    refine hnd' (DΦ v) ((hmem_tan v).mp hv) fun w' hw' ↦ ?_
    have hw_src :
        DΦ_inv w' ∈
          LinearMap.ker (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ p)).toLinearMap := by
      rw [hmem_tan]
      have h2 : DΦ (DΦ_inv w') = w' := by
        simpa using ContinuousLinearMap.ext_iff.mp hcomp1 w'
      rwa [h2]
    have h0 := hall (DΦ_inv w') hw_src
    have hc_ρ' : ContDiffAt ℝ 2 ρ' (Φ p) := by
      rw [hΦp]
      exact (hρ' p' hp'V').contDiffAt
    have hlevi := leviForm_comp_apply (f := ρ') (g := Φ) (b := p)
      hc_ρ' (e.analyticOnNhd_toFun p e.mem_source).contDiffAt (DΦ_inv w') v
    have h2 : DΦ (DΦ_inv w') = w' := by
      simpa using ContinuousLinearMap.ext_iff.mp hcomp1 w'
    simpa only [ρ, Φ, DΦ, hΦp, h2] using hlevi.symm.trans h0
  have hv_eq : DΦ_inv (DΦ v) = v := by
    simpa using ContinuousLinearMap.ext_iff.mp hcomp2 v
  rw [← hv_eq, hDΦv, map_zero]

/-- **Biholomorphic invariance of CR Levi nondegeneracy.** -/
theorem isCRLeviNondegenerateAt_iff [CompleteSpace E] (e : LocalBiholomorphismAt E M M' p p') :
    IsCRLeviNondegenerateAt M p ↔ IsCRLeviNondegenerateAt M' p' :=
  ⟨e.symm.pullback_isCRLeviNondegenerateAt, e.pullback_isCRLeviNondegenerateAt⟩

end LocalBiholomorphismAt

/-- Two subsets $M, M' \subseteq E$ are *locally biholomorphic* at $p, p' \in E$ if there exists a
`LocalBiholomorphismAt E M M' p p'`. -/
@[expose] def IsLocallyBiholomorphicAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M M' : Set E) (p p' : E) : Prop :=
  Nonempty (LocalBiholomorphismAt E M M' p p')

/-- Unfolding characterization of `IsLocallyBiholomorphicAt` as nonemptiness of
`LocalBiholomorphismAt`. -/
theorem isLocallyBiholomorphicAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M M' : Set E} {p p' : E} :
    IsLocallyBiholomorphicAt M M' p p' ↔ Nonempty (LocalBiholomorphismAt E M M' p p') :=
  Iff.rfl

/-- Reflexivity of local biholomorphic equivalence at $(M, p)$. -/
theorem IsLocallyBiholomorphicAt.refl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Set E) (p : E) :
    IsLocallyBiholomorphicAt M M p p := ⟨LocalBiholomorphismAt.refl M p⟩

/-- Symmetry of local biholomorphic equivalence between $(M, p)$ and $(M', p')$. -/
theorem IsLocallyBiholomorphicAt.symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M M' : Set E} {p p' : E} (h : IsLocallyBiholomorphicAt M M' p p') :
    IsLocallyBiholomorphicAt M' M p' p :=
  h.map LocalBiholomorphismAt.symm

/-- Transitivity of local biholomorphic equivalence between pointed subsets. -/
theorem IsLocallyBiholomorphicAt.trans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M M' M'' : Set E} {p p' p'' : E}
    (h₁ : IsLocallyBiholomorphicAt M M' p p') (h₂ : IsLocallyBiholomorphicAt M' M'' p' p'') :
    IsLocallyBiholomorphicAt M M'' p p'' :=
  Nonempty.map2 LocalBiholomorphismAt.trans h₁ h₂

/-- Locally biholomorphic pointed subsets agree on basepoint membership. -/
theorem IsLocallyBiholomorphicAt.mem_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M M' : Set E} {p p' : E} (h : IsLocallyBiholomorphicAt M M' p p') :
    p ∈ M ↔ p' ∈ M' :=
  let ⟨e⟩ := h; e.mem_iff

/-- Intersecting the source subset with an open neighborhood of $p$ preserves local biholomorphic
equivalence. -/
theorem isLocallyBiholomorphicAt_inter_open_left_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {M M' U : Set E} {p p' : E} (hU : IsOpen U) (hpU : p ∈ U) :
    IsLocallyBiholomorphicAt (M ∩ U) M' p p' ↔ IsLocallyBiholomorphicAt M M' p p' :=
  ⟨fun ⟨e⟩ ↦ ⟨e.ofInterOpenSource hU hpU⟩, fun ⟨e⟩ ↦ ⟨e.restrOpenSource hU hpU⟩⟩

/-- Local biholomorphisms between subsets of a complex Banach space $E$ preserve intrinsic CR Levi
nondegeneracy `IsCRLeviNondegenerateAt`. -/
theorem IsLocallyBiholomorphicAt.isCRLeviNondegenerateAt_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {M M' : Set E} {p p' : E} (h : IsLocallyBiholomorphicAt M M' p p') :
    IsCRLeviNondegenerateAt M p ↔ IsCRLeviNondegenerateAt M' p' :=
  let ⟨e⟩ := h; e.isCRLeviNondegenerateAt_iff

/-- Global complex-affine biholomorphism induced by $x \mapsto L(x - a)$ for a continuous
$\mathbb{C}$-linear equivalence $L : E \simeq_L[\mathbb{C}] E$ and basepoint $a \in E$. -/
def localBiholomorphismAtAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E ≃L[ℂ] E) (a : E) {M M' : Set E} (hM : ∀ x, x ∈ M ↔ L (x - a) ∈ M') (p : E) :
    LocalBiholomorphismAt E M M' p (L (p - a)) where
  toOpenPartialHomeomorph :=
    ((Homeomorph.subRight a).trans L.toHomeomorph).toOpenPartialHomeomorph
  mem_source := mem_univ p
  map_pt := rfl
  analyticOnNhd_toFun := fun x _ ↦
    (L.analyticAt (x - a)).comp (f := fun y ↦ y - a) (analyticAt_id.sub analyticAt_const)
  analyticOnNhd_invFun := fun y _ ↦
    (L.symm.analyticAt y).add analyticAt_const
  maps_hypersurface := fun x _ ↦ hM x

/-- CR Levi nondegeneracy is invariant under global complex-affine coordinate changes
$x \mapsto L(x - a)$. -/
theorem isCRLeviNondegenerateAt_affine_image_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (L : E ≃L[ℂ] E) (a : E) {M : Set E} {p : E} :
    IsCRLeviNondegenerateAt ((fun x ↦ L (x - a)) '' M) (L (p - a)) ↔
      IsCRLeviNondegenerateAt M p := by
  let φ : E ≃ₜ E := (Homeomorph.subRight a).trans L.toHomeomorph
  have hmem : ∀ x, x ∈ M ↔ L (x - a) ∈ (fun y ↦ L (y - a)) '' M := fun x ↦
    (φ.injective.mem_set_image (a := x) (s := M)).symm
  exact (localBiholomorphismAtAffine L a hmem p).isCRLeviNondegenerateAt_iff.symm

end PaperLib
