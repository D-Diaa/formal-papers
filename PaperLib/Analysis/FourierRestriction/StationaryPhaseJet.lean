module

public import PaperLib.Analysis.Microlocal.NonstationaryPhase
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
import TauCeti.Analysis.InnerProductSpace.Trace.OpNorm

/-!
# Exterior Power Integrals and Jet Bounds for Iterated Non-Stationary Phase Operators

This module establishes the exterior power-integral estimate on finite-dimensional real inner
product spaces and the recursive pointwise jet bounds for iterates of
`Microlocal.nonstationaryPhaseOp` in terms of negative powers of a gradient lower-bound profile
$\rho(y) \le \|\nabla \Phi(y)\|$, together with finite-regularity integration by parts for
`Microlocal.oscillatoryPhaseIntegral`. These estimates supply the quantitative exterior tail input
for the multidimensional stationary phase theorem in
`PaperLib.Analysis.FourierRestriction.StationaryPhase`.

## Main declarations

- `Microlocal.setIntegral_norm_rpow_le`, `Microlocal.setIntegral_norm_sub_rpow_le`: exterior
  power-integral bounds $\int_{\{\delta \le \|y - y_0\|\}} \|y - y_0\|^{-2M}\,dy \le
  \frac{k\,\mathrm{vol}(B_1(0))}{2M - k}\,\delta^{k - 2M}$ for $1 \le k < 2M$.
- `Microlocal.phaseVecFieldJetConst`, `Microlocal.phaseOpIterConst`: explicit universal recursive
  constants controlling derivatives of `phaseVectorField` and iterated `nonstationaryPhaseOp`.
- `Microlocal.contDiff_iterate_nonstationaryPhaseOp_nat`,
  `Microlocal.norm_iterate_nonstationaryPhaseOp_le`: finite-$C^n$ regularity and pointwise jet
  bound $\|D^n ((L_\Phi)^m u)(y)\| \le C(k, B, m, n)\,A\,\rho(y)^{-(a + 2m + n)}$.
- `Microlocal.abs_pow_mul_norm_oscillatoryPhaseIntegral_le_nat`: $N$-fold integration-by-parts
  $L^1$ bound $|w|^N \|I(\Phi, u, w)\| \le \int_E \|((L_\Phi)^N u)(x)\|\,dx$ under finite
  $C^{N+1}$ phase regularity.
- `Microlocal.exists_oscillatoryPhaseIntegral_linear_phase_jet_bound`: non-vacuity witness on
  $\mathbb{R}$ verifying decay of a linear phase under finite regularity.
-/

@[expose] public section

namespace Microlocal

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient InnerProductSpace Nat Topology

/-! ### Exterior power-integral bound on finite-dimensional inner product spaces -/

section ExteriorPowerIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Exterior power-integral bound**: on a finite-dimensional real inner product space $E$ of
dimension $k = \dim E \ge 1$, for $M \in \mathbb{N}$ with $k < 2M$ and $\delta > 0$,
$\int_{\{y \mid \delta \le \|y\|\}} \|y\|^{-2M}\,dy \le
  \frac{k\,\mathrm{vol}(B_1(0))}{2M - k}\,\delta^{k - 2M}$. -/
theorem setIntegral_norm_rpow_le {M : ℕ} (hk : 1 ≤ Module.finrank ℝ E)
    (hM : Module.finrank ℝ E < 2 * M) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun y : E ↦ ‖y‖ ^ (-(2 * M : ℝ))) {y : E | δ ≤ ‖y‖} volume ∧
      ∫ y in {y : E | δ ≤ ‖y‖}, ‖y‖ ^ (-(2 * M : ℝ)) ≤
        ((Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) /
          (2 * M - Module.finrank ℝ E : ℝ)) * δ ^ ((Module.finrank ℝ E : ℝ) - 2 * M) := by
  set k : ℕ := Module.finrank ℝ E
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  let s : ℝ := -(2 * M : ℝ)
  let f : ℝ → ℝ := (Ici δ).indicator (fun r ↦ r ^ s)
  have ha : (k : ℝ) - 1 + s < -1 := by
    have : (k : ℝ) < 2 * (M : ℝ) := by exact_mod_cast hM
    dsimp [s]; linarith
  have hnorm_ind : (fun z : E ↦ f ‖z‖) = {z : E | δ ≤ ‖z‖}.indicator (fun z ↦ ‖z‖ ^ s) := by
    ext z; simp [f, Set.indicator]
  have heq_Ioi : EqOn (fun r : ℝ ↦ r ^ (k - 1) • f r)
      ((Ici δ).indicator (fun r ↦ r ^ ((k : ℝ) - 1 + s))) (Ioi 0) := fun r hr ↦ by
    by_cases h : δ ≤ r
    · simp only [f, indicator_of_mem (show r ∈ Ici δ from h), smul_eq_mul]
      rw [← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_one, ← Real.rpow_add hr]
    · simp [f, indicator_of_notMem (show r ∉ Ici δ from h)]
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r ^ (k - 1) • f r) (Ioi 0) := by
    rw [integrableOn_congr_fun heq_Ioi measurableSet_Ioi,
      integrableOn_iff_integrable_of_support_subset
        (support_indicator_subset.trans (Ici_subset_Ioi.mpr hδ)),
      integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_rpow_of_lt ha hδ
  have hmeas : MeasurableSet {z : E | δ ≤ ‖z‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  refine ⟨by
    have h1 := (integrable_fun_norm_addHaar (volume : Measure E) (f := f)).mpr hrad_int
    rwa [hnorm_ind, integrable_indicator_iff hmeas] at h1, le_of_eq ?_⟩
  rw [← integral_indicator hmeas, ← hnorm_ind, integral_fun_norm_addHaar,
    setIntegral_congr_fun measurableSet_Ioi heq_Ioi, setIntegral_indicator measurableSet_Ici,
    inter_eq_right.mpr (Ici_subset_Ioi.mpr hδ), integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt ha hδ, show (k : ℝ) - 1 + s + 1 = (k : ℝ) - 2 * M by dsimp [s]; ring,
    neg_div, ← div_neg, show -((k : ℝ) - 2 * M) = 2 * M - k by ring, nsmul_eq_mul, smul_eq_mul]
  ring

/-- **Translated exterior power-integral bound**: on a finite-dimensional real inner product space
$E$ of dimension $k \ge 1$, for $M \in \mathbb{N}$ with $k < 2M$, $y_0 \in E$, and $\delta > 0$,
$\int_{\{y \mid \delta \le \|y - y_0\|\}} \|y - y_0\|^{-2M}\,dy \le
  \frac{k\,\mathrm{vol}(B_1(0))}{2M - k}\,\delta^{k - 2M}$. -/
theorem setIntegral_norm_sub_rpow_le {M : ℕ} (hk : 1 ≤ Module.finrank ℝ E)
    (hM : Module.finrank ℝ E < 2 * M) (y₀ : E) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun y : E ↦ ‖y - y₀‖ ^ (-(2 * M : ℝ))) {y : E | δ ≤ ‖y - y₀‖} volume ∧
      ∫ y in {y : E | δ ≤ ‖y - y₀‖}, ‖y - y₀‖ ^ (-(2 * M : ℝ)) ≤
        ((Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) /
          (2 * M - Module.finrank ℝ E : ℝ)) * δ ^ ((Module.finrank ℝ E : ℝ) - 2 * M) := by
  have ⟨hint0, hle0⟩ := setIntegral_norm_rpow_le (E := E) hk hM hδ
  have hpres := measurePreserving_add_right (volume : Measure E) y₀
  have hemb := (MeasurableEquiv.addRight y₀ : E ≃ᵐ E).measurableEmbedding
  have hpre : (fun z : E ↦ z + y₀) ⁻¹' {y : E | δ ≤ ‖y - y₀‖} = {z : E | δ ≤ ‖z‖} := by ext; simp
  refine ⟨?_, ?_⟩
  · rw [← hpres.integrableOn_comp_preimage hemb, hpre]
    exact hint0.congr (ae_of_all _ fun z ↦ by simp)
  · rw [← hpres.setIntegral_preimage_emb hemb, hpre]
    simpa only [add_sub_cancel_right] using hle0

end ExteriorPowerIntegral

/-! ### Pointwise jet bounds for iterated non-stationary phase operators -/

section JetEstimatesForIteratedPhaseOp

/-- Explicit universal constant bounding $\|D^i X_\Phi(y)\| \cdot \|\nabla \Phi(y)\|^{1 + i}$
for $i \le n + 1$ in terms of a $C^{n+2}$ bound $B$ on $\Phi$. -/
noncomputable def phaseVecFieldJetConst (n : ℕ) (B : ℝ) : ℝ :=
  let B₁ : ℝ := max 1 B
  2 ^ (n + 1) * (((n + 1)! : ℝ) ^ 2 * (2 ^ (n + 1) * B₁ ^ (2 * (n + 1))) ^ (n + 1)) * B₁ ^ (n + 1)

lemma phaseVecFieldJetConst_nonneg (n : ℕ) (B : ℝ) : 0 ≤ phaseVecFieldJetConst n B := by
  dsimp [phaseVecFieldJetConst]; positivity

private lemma phaseVecFieldJetConst_mono {m n : ℕ} (hmn : m ≤ n) (B : ℝ) :
    phaseVecFieldJetConst m B ≤ phaseVecFieldJetConst n B := by
  dsimp [phaseVecFieldJetConst]; set B₁ : ℝ := max 1 B
  have hB₁ : 1 ≤ B₁ := le_max_left 1 B
  have hCp_le : 2 ^ (m + 1) * B₁ ^ (2 * (m + 1)) ≤ 2 ^ (n + 1) * B₁ ^ (2 * (n + 1)) :=
    mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
      (pow_le_pow_right₀ hB₁ (by omega)) (by positivity) (by positivity)
  have hpow : (2 ^ (m + 1) * B₁ ^ (2 * (m + 1))) ^ (m + 1) ≤
      (2 ^ (n + 1) * B₁ ^ (2 * (n + 1))) ^ (n + 1) :=
    (pow_le_pow_left₀ (by positivity) hCp_le (m + 1)).trans (pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hB₁)) (by omega))
  have h2pow : (2 : ℝ) ^ (m + 1) ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfac : ((m + 1)! : ℝ) ≤ ((n + 1)! : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
  have hBpow : B₁ ^ (m + 1) ≤ B₁ ^ (n + 1) := pow_le_pow_right₀ hB₁ (by omega)
  gcongr

/-- Explicit universal recursive constant for the $n$-th derivative of the $m$-th iterate of
`nonstationaryPhaseOp` on a $k$-dimensional inner product space. -/
noncomputable def phaseOpIterConst (k : ℕ) (B : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m + 1, n =>
      (2 ^ n * ((k : ℝ) + 1) * phaseVecFieldJetConst n B) * phaseOpIterConst k B m (n + 1)

lemma phaseOpIterConst_nonneg (k : ℕ) (B : ℝ) : ∀ m n, 0 ≤ phaseOpIterConst k B m n
  | 0, _ => zero_le_one
  | m + 1, n => mul_nonneg (mul_nonneg (by positivity) (phaseVecFieldJetConst_nonneg n B))
      (phaseOpIterConst_nonneg k B m (n + 1))

private lemma phaseOpIterConst_mono (k : ℕ) (B : ℝ) :
    ∀ m {n₁ n₂ : ℕ}, n₁ ≤ n₂ → phaseOpIterConst k B m n₁ ≤ phaseOpIterConst k B m n₂
  | 0, _, _, _ => le_rfl
  | m + 1, n₁, n₂, h => by
    dsimp [phaseOpIterConst]
    refine mul_le_mul ?_ (phaseOpIterConst_mono k B m (Nat.succ_le_succ h))
      (phaseOpIterConst_nonneg k B m (n₁ + 1))
      (mul_nonneg (by positivity) (phaseVecFieldJetConst_nonneg n₂ B))
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h)
      (by positivity)) (phaseVecFieldJetConst_mono h B)
      (phaseVecFieldJetConst_nonneg n₁ B) (by positivity)

/-- Norm identity relating `iteratedFDeriv` of the gradient to `iteratedFDeriv` of $\Phi$. -/
lemma norm_iteratedFDeriv_gradient_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (Φ : E → ℝ) (i : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ i (∇ Φ) y‖ = ‖iteratedFDeriv ℝ (i + 1) Φ y‖ := by
  have heq : ∇ Φ = (toDual ℝ E).symm ∘ fderiv ℝ Φ := funext fun x ↦ by simp [gradient]
  rw [heq, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_fderiv]

private lemma norm_iteratedFDeriv_const_smul_comp_add_smul {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {n : ℕ} (hf : ContDiff ℝ n f) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (y : E) {l : ℕ} (hl : l ≤ n) :
    ‖iteratedFDeriv ℝ l (fun z : E ↦ a • f (y + b • z)) 0‖ =
      a * b ^ l * ‖iteratedFDeriv ℝ l f y‖ := by
  have hf_shift : ContDiff ℝ l (fun z : E ↦ f (y + z)) :=
    (hf.of_le (by exact_mod_cast hl)).comp (contDiff_const.add contDiff_id)
  let g : E → F := fun z ↦ (fun w : E ↦ f (y + w)) (b • z)
  have hg : ContDiff ℝ l g := hf_shift.comp (contDiff_const.smul contDiff_id)
  change ‖iteratedFDeriv ℝ l (a • g) 0‖ = _
  rw [iteratedFDeriv_const_smul_apply hg.contDiffAt, norm_smul, Real.norm_of_nonneg ha,
    congrFun (iteratedFDeriv_comp_const_smul b hf_shift) 0, smul_zero,
    iteratedFDeriv_comp_add_left l y 0, add_zero, norm_smul, norm_pow, Real.norm_of_nonneg hb,
    mul_assoc]

/-- Local $C^n$ cutoff extension of a $C^n(V)$ function agreeing with $f$ on a neighborhood of
$y \in V$. -/
lemma exists_contDiff_eq_nhds_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {V : Set E}
    (hV : IsOpen V) {f : E → F} (hf : ContDiffOn ℝ n f V) {y : E} (hy : y ∈ V) :
    ∃ g : E → F, ContDiff ℝ n g ∧ g =ᶠ[𝓝 y] f := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV y hy
  let χ : ContDiffBump y := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hts : tsupport (χ : E → ℝ) ⊆ V :=
    χ.tsupport_eq.symm ▸ (closedBall_subset_ball (by linarith : r / 2 < r)).trans hball
  refine ⟨fun z ↦ χ z • f z, hf.contDiff_smul_of_tsupport_subset hV χ.contDiff.contDiffOn hts, ?_⟩
  filter_upwards [ball_mem_nhds y (by linarith : 0 < r / 4)] with z hz
  simp [χ.one_of_mem_closedBall (ball_subset_closedBall hz)]

private lemma norm_iteratedFDeriv_phaseVectorField_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {U : Set E} (hU : IsOpen U)
    {Φ : E → ℝ} (hΦ : ContDiffOn ℝ (n + 2 : ℕ) Φ U) {B : ℝ}
    (hB : ∀ j, 1 ≤ j → j ≤ n + 2 → ∀ y ∈ U, ‖iteratedFDeriv ℝ j Φ y‖ ≤ B)
    {y : E} (hyU : y ∈ U) (hgrad : ∇ Φ y ≠ 0) {i : ℕ} (hi : i ≤ n + 1) :
    ‖iteratedFDeriv ℝ i (phaseVectorField Φ) y‖ ≤
      phaseVecFieldJetConst n B * ‖∇ Φ y‖ ^ (-(1 + i : ℤ)) := by
  let B₁ : ℝ := max 1 B; let ρ : ℝ := ‖∇ Φ y‖
  let Cp : ℝ := 2 ^ (n + 1) * B₁ ^ (2 * (n + 1))
  have hB₁_ge : 1 ≤ B₁ := le_max_left 1 B
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr hgrad
  have hgrad_jet : ∀ l ≤ n + 1, ‖iteratedFDeriv ℝ l (∇ Φ) y‖ ≤ B₁ := fun l hl ↦ by
    rw [norm_iteratedFDeriv_gradient_eq Φ l y]
    exact (hB (l + 1) (by omega) (by omega) y hyU).trans (le_max_right 1 B)
  have hρ_le : ρ ≤ B₁ := by simpa [ρ, norm_iteratedFDeriv_zero] using hgrad_jet 0 (Nat.zero_le _)
  have hgrad_on : ContDiffOn ℝ (n + 1 : ℕ) (∇ Φ) U := fun z hz ↦
    ((hΦ.contDiffAt (hU.mem_nhds hz)).gradient_right (by norm_cast)).contDiffWithinAt
  obtain ⟨g, hg_smooth, hg_eq⟩ := exists_contDiff_eq_nhds_of_contDiffOn hU hgrad_on hyU
  let h : E → E := fun z ↦ ρ⁻¹ • g (y + ρ • z)
  have hh_smooth : ContDiff ℝ (n + 1 : ℕ) h :=
    contDiff_const.smul (hg_smooth.comp (contDiff_const.add (contDiff_const.smul contDiff_id)))
  have hh_jet : ∀ l ≤ n + 1, ‖iteratedFDeriv ℝ l h 0‖ ≤ B₁ ^ (n + 1) := fun l hl ↦ by
    rw [norm_iteratedFDeriv_const_smul_comp_add_smul hg_smooth (inv_nonneg.mpr hρ_pos.le)
      hρ_pos.le y hl, (hg_eq.iteratedFDeriv ℝ l).eq_of_nhds]
    cases l with
    | zero => simp [inv_mul_cancel₀ hρ_pos.ne', one_le_pow₀ hB₁_ge, ρ]
    | succ l' =>
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hρ_pos.ne', one_mul]
      exact (mul_le_mul (pow_le_pow_left₀ hρ_pos.le hρ_le l') (hgrad_jet (l' + 1) hl)
        (norm_nonneg _) (by positivity)).trans ((pow_succ B₁ l').symm ▸ pow_le_pow_right₀ hB₁_ge hl)
  let p : E → ℝ := fun z ↦ innerSL ℝ (h z) (h z)
  have hp_smooth : ContDiff ℝ (n + 1 : ℕ) p :=
    (innerSL ℝ).isBoundedBilinearMap.contDiff.comp₂ hh_smooth hh_smooth
  have hp0 : p 0 = 1 := by
    simp only [p, h, smul_zero, add_zero, hg_eq.eq_of_nhds, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
    rw [inv_mul_cancel₀ hρ_pos.ne', one_pow]
  have hp_jet : ∀ l ≤ n + 1, ‖iteratedFDeriv ℝ l p 0‖ ≤ Cp := fun l hl ↦ by
    refine ((innerSL ℝ (E := E)).norm_iteratedFDeriv_le_of_bilinear_of_le_one
      hh_smooth hh_smooth 0 (by exact_mod_cast hl) (norm_innerSL_le ℝ)).trans ?_
    calc ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * ‖iteratedFDeriv ℝ j h 0‖ *
          ‖iteratedFDeriv ℝ (l - j) h 0‖
        ≤ ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * B₁ ^ (n + 1) * B₁ ^ (n + 1) :=
          Finset.sum_le_sum fun j hj ↦ by
            have hj_le := Finset.mem_range_succ_iff.mp hj
            have h1 := hh_jet j (hj_le.trans hl)
            have h2 := hh_jet (l - j) ((Nat.sub_le l j).trans hl)
            gcongr
      _ = 2 ^ l * (B₁ ^ (n + 1)) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
          push_cast; ring
      _ ≤ Cp := by dsimp [Cp]; rw [← pow_mul, mul_comm (n + 1) 2]; gcongr; norm_num
  have hCp_ge : 1 ≤ Cp :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hB₁_ge)
  have hinv_jet : ∀ m ≤ n + 1, ‖iteratedFDeriv ℝ m (fun z ↦ (p z)⁻¹) 0‖ ≤
      ((n + 1)! : ℝ) ^ 2 * Cp ^ (n + 1) := fun m hm ↦ by
    have hrec := TauCeti.norm_iteratedFDeriv_inv_comp_le (k := m)
      (hp_smooth.of_le (by exact_mod_cast hm)) zero_lt_one le_rfl (by simp [hp0]) hCp_ge
      (fun j _ hjm ↦ hp_jet j (hjm.trans hm))
    simp only [one_pow, div_one] at hrec
    exact hrec.trans (mul_le_mul
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.factorial_le hm) 2)
      (pow_le_pow_right₀ hCp_ge hm) (by positivity) (by positivity))
  obtain ⟨q, hq_smooth, hq_eq⟩ := exists_contDiff_eq_nhds_of_contDiffOn (f := fun z ↦ (p z)⁻¹)
    (isOpen_Ioi.preimage hp_smooth.continuous)
    (hp_smooth.contDiffOn.inv fun z hz ↦ (mem_Ioi.mp hz).ne') (hp0 ▸ zero_lt_one)
  let Xh : E → E := fun z ↦ q z • h z
  have hXh_bound : ‖iteratedFDeriv ℝ i Xh 0‖ ≤ phaseVecFieldJetConst n B := by
    refine (norm_iteratedFDeriv_smul_le hq_smooth hh_smooth 0 (by exact_mod_cast hi)).trans ?_
    calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j q 0‖ *
          ‖iteratedFDeriv ℝ (i - j) h 0‖
        ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
            (((n + 1)! : ℝ) ^ 2 * Cp ^ (n + 1)) * B₁ ^ (n + 1) :=
          Finset.sum_le_sum fun j hj ↦ by
            have hj_le := Finset.mem_range_succ_iff.mp hj
            rw [(hq_eq.iteratedFDeriv ℝ j).eq_of_nhds]
            have h1 := hinv_jet j (hj_le.trans hi)
            have h2 := hh_jet (i - j) ((Nat.sub_le i j).trans hi)
            gcongr
      _ = 2 ^ i * (((n + 1)! : ℝ) ^ 2 * Cp ^ (n + 1)) * B₁ ^ (n + 1) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
          push_cast; ring
      _ ≤ phaseVecFieldJetConst n B := by dsimp [phaseVecFieldJetConst]; gcongr; norm_num
  have hgn_on : ContDiffOn ℝ (n + 1 : ℕ) (∇ Φ) (U ∩ (∇ Φ) ⁻¹' {0}ᶜ) :=
    hgrad_on.mono inter_subset_left
  obtain ⟨Xloc, hXloc_smooth, hXloc_eq⟩ := exists_contDiff_eq_nhds_of_contDiffOn
    (f := phaseVectorField Φ) (hgrad_on.continuousOn.isOpen_inter_preimage hU isOpen_ne)
    (((hgn_on.norm_sq ℝ).inv fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hz.2)).smul hgn_on)
    ⟨hyU, hgrad⟩
  have haff_tendsto : Tendsto (fun z : E ↦ y + ρ • z) (𝓝 0) (𝓝 y) := by
    have hcont : Continuous (fun z : E ↦ y + ρ • z) :=
      continuous_const.add (continuous_const.smul continuous_id)
    simpa only [smul_zero, add_zero] using hcont.continuousAt (x := (0 : E)).tendsto
  have hXh_eq : Xh =ᶠ[𝓝 0] fun z : E ↦ ρ • Xloc (y + ρ • z) := by
    filter_upwards [hq_eq, haff_tendsto.eventually hg_eq, haff_tendsto.eventually hXloc_eq] with
      z hqz hgz hXz
    have hgp : p z = (ρ⁻¹) ^ 2 * ‖∇ Φ (y + ρ • z)‖ ^ 2 := by
      simp only [p, h, hgz, innerSL_apply_apply, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), mul_pow]
    simp only [Xh, hqz, h, hgz, hXz, phaseVectorField_apply, hgp, smul_smul, mul_inv,
      inv_pow, inv_inv]
    congr 1; field_simp [hρ_pos.ne']
  have hXh_norm : ‖iteratedFDeriv ℝ i Xh 0‖ =
      ρ ^ (1 + i) * ‖iteratedFDeriv ℝ i (phaseVectorField Φ) y‖ := by
    rw [(hXh_eq.iteratedFDeriv ℝ i).eq_of_nhds,
      norm_iteratedFDeriv_const_smul_comp_add_smul hXloc_smooth hρ_pos.le hρ_pos.le y hi,
      (hXloc_eq.iteratedFDeriv ℝ i).eq_of_nhds, pow_add, pow_one]
  rw [show (-(1 + i : ℤ)) = -((1 + i : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos hρ_pos (1 + i)), mul_comm _ (ρ ^ (1 + i)), ← hXh_norm]
  exact hXh_bound

private lemma norm_iteratedFDeriv_nonstationaryPhaseOp_le {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {n a : ℕ} {U : Set E} (hU : IsOpen U)
    {Φ : E → ℝ} {u : E → V} (hΦ : ContDiffOn ℝ (n + 2 : ℕ) Φ U)
    (hu : ContDiff ℝ (n + 1 : ℕ) u) {B A r : ℝ}
    (hB : ∀ j, 1 ≤ j → j ≤ n + 2 → ∀ y ∈ U, ‖iteratedFDeriv ℝ j Φ y‖ ≤ B)
    {y : E} (hyU : y ∈ U) (hr_pos : 0 < r) (hr_le : r ≤ ‖∇ Φ y‖)
    (hu_jet : ∀ j ≤ n + 1, ‖iteratedFDeriv ℝ j u y‖ ≤ A * r ^ (-(a + j : ℤ))) :
    ‖iteratedFDeriv ℝ n (nonstationaryPhaseOp Φ u) y‖ ≤
      (2 ^ n * ((Module.finrank ℝ E : ℝ) + 1) * phaseVecFieldJetConst n B) *
        A * r ^ (-(a + 2 + n : ℤ)) := by
  have hgrad : ∇ Φ y ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (hr_pos.trans_le hr_le))
  let CX : ℝ := phaseVecFieldJetConst n B
  have hCX_nonneg : 0 ≤ CX := phaseVecFieldJetConst_nonneg n B
  have hX_jet : ∀ i ≤ n + 1, ‖iteratedFDeriv ℝ i (phaseVectorField Φ) y‖ ≤
      CX * r ^ (-(1 + i : ℤ)) := fun i hi ↦ by
    refine (norm_iteratedFDeriv_phaseVectorField_le hU hΦ hB hyU hgrad hi).trans
      (mul_le_mul_of_nonneg_left ?_ hCX_nonneg)
    rw [show (-(1 + i : ℤ)) = -((1 + i : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hr_pos _) (pow_le_pow_left₀ hr_pos.le hr_le _)
  have hgrad_on : ContDiffOn ℝ (n + 1 : ℕ) (∇ Φ) U := fun z hz ↦
    ((hΦ.contDiffAt (hU.mem_nhds hz)).gradient_right (by norm_cast)).contDiffWithinAt
  have hgn_on : ContDiffOn ℝ (n + 1 : ℕ) (∇ Φ) (U ∩ (∇ Φ) ⁻¹' {0}ᶜ) :=
    hgrad_on.mono inter_subset_left
  obtain ⟨Xloc, hXloc_smooth, hXloc_eq⟩ := exists_contDiff_eq_nhds_of_contDiffOn
    (f := phaseVectorField Φ) (hgrad_on.continuousOn.isOpen_inter_preimage hU isOpen_ne)
    (((hgn_on.norm_sq ℝ).inv fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hz.2)).smul hgn_on)
    ⟨hyU, hgrad⟩
  let t1 : E → V := fun z ↦ -(TauCeti.traceCLM ℝ E (fderiv ℝ Xloc z)) • u z
  let t2 : E → V := fun z ↦ fderiv ℝ u z (Xloc z)
  let mulNegI : V →L[ℝ] V := (ContinuousLinearMap.lsmul ℂ ℂ (-Complex.I)).restrictScalars ℝ
  have hL_eq : nonstationaryPhaseOp Φ u =ᶠ[𝓝 y] mulNegI ∘ (t1 - t2) := by
    filter_upwards [hXloc_eq, hXloc_eq.fderiv (𝕜 := ℝ)] with z hXz hDXz
    simp [nonstationaryPhaseOp_apply, transposeVecFieldOp_apply, t1, t2, mulNegI, hXz, hDXz,
      TauCeti.traceCLM_apply]
  have hDX_smooth : ContDiff ℝ n (fderiv ℝ Xloc) := hXloc_smooth.fderiv_right le_rfl
  have htr_smooth : ContDiff ℝ n (fun z ↦ -(TauCeti.traceCLM ℝ E (fderiv ℝ Xloc z))) :=
    ((TauCeti.traceCLM ℝ E).contDiff.comp hDX_smooth).neg
  have ht1_smooth : ContDiff ℝ n t1 := htr_smooth.smul (hu.of_le (by exact_mod_cast Nat.le_succ n))
  let appCLM : E →L[ℝ] (E →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V
  have ht2_smooth : ContDiff ℝ n t2 := appCLM.isBoundedBilinearMap.contDiff.comp₂
    (hXloc_smooth.of_le (by exact_mod_cast Nat.le_succ n)) (hu.fderiv_right le_rfl)
  have hstrip : ‖iteratedFDeriv ℝ n (nonstationaryPhaseOp Φ u) y‖ ≤
      ‖iteratedFDeriv ℝ n (t1 - t2) y‖ := by
    rw [(hL_eq.iteratedFDeriv ℝ n).eq_of_nhds]
    exact (mulNegI.norm_iteratedFDeriv_comp_left (ht1_smooth.sub ht2_smooth).contDiffAt
      le_rfl).trans (mul_le_of_le_one_left (norm_nonneg _)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [mulNegI, norm_smul]))
  refine hstrip.trans ?_; rw [iteratedFDeriv_sub ht1_smooth ht2_smooth]
  have ht1_le : ‖iteratedFDeriv ℝ n t1 y‖ ≤
      2 ^ n * (Module.finrank ℝ E : ℝ) * CX * A * r ^ (-(a + 2 + n : ℤ)) := by
    refine (norm_iteratedFDeriv_smul_le htr_smooth
      (hu.of_le (by exact_mod_cast Nat.le_succ n)) y le_rfl).trans ?_
    calc ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j (fun z ↦ -(TauCeti.traceCLM ℝ E (fderiv ℝ Xloc z))) y‖ *
          ‖iteratedFDeriv ℝ (n - j) u y‖
        ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
            ((Module.finrank ℝ E : ℝ) * CX * A * r ^ (-(a + 2 + n : ℤ))) :=
          Finset.sum_le_sum fun j hj ↦ by
            have hj_le := Finset.mem_range_succ_iff.mp hj
            have htr_j : ‖iteratedFDeriv ℝ j
                (fun z ↦ -(TauCeti.traceCLM ℝ E (fderiv ℝ Xloc z))) y‖ ≤
                (Module.finrank ℝ E : ℝ) * CX * r ^ (-(2 + j : ℤ)) := by
              change ‖iteratedFDeriv ℝ j (-(fun z ↦ TauCeti.traceCLM ℝ E (fderiv ℝ Xloc z))) y‖ ≤ _
              rw [iteratedFDeriv_neg_apply, norm_neg]
              have h1 := (TauCeti.traceCLM ℝ E).norm_iteratedFDeriv_comp_left
                (hDX_smooth.contDiffAt (x := y)) (by exact_mod_cast hj_le)
              rw [norm_iteratedFDeriv_fderiv, (hXloc_eq.iteratedFDeriv ℝ (j + 1)).eq_of_nhds] at h1
              have htr_op : ‖TauCeti.traceCLM ℝ E‖ ≤ (Module.finrank ℝ E : ℝ) :=
                ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun T ↦ T.norm_traceCLM_le
              exact (h1.trans (mul_le_mul htr_op (hX_jet (j + 1) (by omega))
                (norm_nonneg _) (Nat.cast_nonneg _))).trans_eq
                (by rw [← mul_assoc]; congr 2; push_cast; ring)
            have huj : ‖iteratedFDeriv ℝ (n - j) u y‖ ≤ A * r ^ (-(a + (n - j) : ℤ)) := by
              simpa only [Nat.cast_sub hj_le] using hu_jet (n - j) (by omega)
            refine (mul_le_mul (mul_le_mul_of_nonneg_left htr_j (Nat.cast_nonneg _)) huj
              (norm_nonneg _) (by positivity)).trans_eq ?_
            rw [show (n.choose j : ℝ) * ((Module.finrank ℝ E : ℝ) * CX * r ^ (-(2 + j : ℤ))) *
              (A * r ^ (-(a + (n - j) : ℤ))) = (n.choose j : ℝ) *
              ((Module.finrank ℝ E : ℝ) * CX * A *
                (r ^ (-(2 + j : ℤ)) * r ^ (-(a + (n - j) : ℤ)))) by ring,
              ← zpow_add₀ hr_pos.ne',
              show -(2 + j : ℤ) + -(a + (n - j) : ℤ) = -(a + 2 + n : ℤ) by omega]
      _ = 2 ^ n * (Module.finrank ℝ E : ℝ) * CX * A * r ^ (-(a + 2 + n : ℤ)) := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  have ht2_le : ‖iteratedFDeriv ℝ n t2 y‖ ≤ 2 ^ n * CX * A * r ^ (-(a + 2 + n : ℤ)) := by
    have happ_le : ‖appCLM‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L ↦ by
        simpa [appCLM, mul_comm] using L.le_opNorm v
    refine (appCLM.norm_iteratedFDeriv_le_of_bilinear_of_le_one
      (hXloc_smooth.of_le (by exact_mod_cast Nat.le_succ n)) (hu.fderiv_right le_rfl) y le_rfl
      happ_le).trans ?_
    calc ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j Xloc y‖ * ‖iteratedFDeriv ℝ (n - j) (fderiv ℝ u) y‖
        ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (CX * A * r ^ (-(a + 2 + n : ℤ))) :=
          Finset.sum_le_sum fun j hj ↦ by
            have hj_le := Finset.mem_range_succ_iff.mp hj
            rw [(hXloc_eq.iteratedFDeriv ℝ j).eq_of_nhds, norm_iteratedFDeriv_fderiv]
            have huj : ‖iteratedFDeriv ℝ (n - j + 1) u y‖ ≤ A * r ^ (-(a + (n - j + 1) : ℤ)) := by
              simpa only [Nat.cast_add, Nat.cast_sub hj_le, Nat.cast_one] using
                hu_jet (n - j + 1) (by omega)
            refine (mul_le_mul (mul_le_mul_of_nonneg_left (hX_jet j (by omega)) (Nat.cast_nonneg _))
              huj (norm_nonneg _) (by positivity)).trans_eq ?_
            rw [show (n.choose j : ℝ) * (CX * r ^ (-(1 + j : ℤ))) *
              (A * r ^ (-(a + (n - j + 1) : ℤ))) = (n.choose j : ℝ) * (CX * A *
                (r ^ (-(1 + j : ℤ)) * r ^ (-(a + (n - j + 1) : ℤ)))) by ring,
              ← zpow_add₀ hr_pos.ne',
              show -(1 + j : ℤ) + -(a + (n - j + 1) : ℤ) = -(a + 2 + n : ℤ) by omega]
      _ = 2 ^ n * CX * A * r ^ (-(a + 2 + n : ℤ)) := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  exact (norm_sub_le _ _).trans ((add_le_add ht1_le ht2_le).trans_eq (by ring))

/-- Finite-$C^n$ regularity of the $m$-th iterate of `nonstationaryPhaseOp` when $\Phi$ is
$C^{m+n+1}$ on an open set $W$ with $\nabla \Phi \neq 0$ on $W$ and $\mathrm{supp}(u) \subseteq W$.
-/
theorem contDiff_iterate_nonstationaryPhaseOp_nat {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {W : Set E} (hW : IsOpen W)
    {Φ : E → ℝ} {u : E → V} (hgrad : ∀ z ∈ W, ∇ Φ z ≠ 0) (hsupp : tsupport u ⊆ W)
    (m : ℕ) : ∀ n : ℕ, ContDiffOn ℝ (m + n + 1 : ℕ) Φ W → ContDiff ℝ (m + n : ℕ) u →
      ContDiff ℝ n ((nonstationaryPhaseOp Φ)^[m] u) := by
  induction m with
  | zero => intro n _ hu; simpa using hu
  | succ m ih =>
    intro n hΦ hu; rw [Function.iterate_succ_apply']
    have hm := ih (n + 1)
      (hΦ.of_le (by exact_mod_cast (by omega : m + (n + 1) + 1 ≤ m + 1 + n + 1)))
      (hu.of_le (by exact_mod_cast (by omega : m + (n + 1) ≤ m + 1 + n)))
    have hgn : ContDiffOn ℝ (n + 1 : ℕ) (∇ Φ) W := fun z hz ↦
      ((hΦ.contDiffAt (hW.mem_nhds hz)).gradient_right
        (by exact_mod_cast (by omega : (n + 1) + 1 ≤ m + 1 + n + 1))).contDiffWithinAt
    have hX : ContDiffOn ℝ (n + 1 : ℕ) (phaseVectorField Φ) W :=
      ((hgn.norm_sq ℝ).inv fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hgrad z hz))).smul hgn
    exact ((ContinuousLinearMap.lsmul ℂ ℂ (-Complex.I)).restrictScalars ℝ).contDiff.comp
      (contDiff_transposeVecFieldOp (n := n) hW (by simpa using hX) (by simpa using hm)
        ((tsupport_iterate_nonstationaryPhaseOp_subset Φ u m).trans hsupp))

/-- **Iterated jet bound for `nonstationaryPhaseOp`**: if $W \subseteq U$ are open sets,
$\Phi \in C^{m+n+1}(U, \mathbb{R})$ has $\nabla \Phi \neq 0$ on $W$ and
$\|D^j \Phi\| \le B$ on $U$ ($1 \le j \le m + n + 1$), $0 < \rho(y) \le \|\nabla \Phi(y)\|$ on
$\mathrm{supp}(u) \subseteq W$, and $\|D^j u(y)\| \le A \rho(y)^{-(a + j)}$ ($j \le m + n$) on
$\mathrm{supp}(u)$, then
$\|D^n ((L_\Phi)^m u)(y)\| \le C(k, B, m, n)\,A\,\rho(y)^{-(a + 2m + n)}$. -/
theorem norm_iterate_nonstationaryPhaseOp_le {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {U W : Set E} (hU : IsOpen U) (hW : IsOpen W)
    (hWU : W ⊆ U) {Φ ρ : E → ℝ} {u : E → V} (hgrad : ∀ z ∈ W, ∇ Φ z ≠ 0)
    (hsupp : tsupport u ⊆ W) (hρ_pos : ∀ y ∈ tsupport u, 0 < ρ y)
    (hρ_le : ∀ y ∈ tsupport u, ρ y ≤ ‖∇ Φ y‖) {B A : ℝ} (hA : 0 ≤ A) (m : ℕ) :
    ∀ (n a : ℕ), ContDiffOn ℝ (m + n + 1 : ℕ) Φ U → ContDiff ℝ (m + n : ℕ) u →
      (∀ j, 1 ≤ j → j ≤ m + n + 1 → ∀ y ∈ U, ‖iteratedFDeriv ℝ j Φ y‖ ≤ B) →
      (∀ z ∈ tsupport u, ∀ j ≤ m + n, ‖iteratedFDeriv ℝ j u z‖ ≤ A * ρ z ^ (-(a + j : ℤ))) →
      ∀ y ∈ tsupport u,
        ‖iteratedFDeriv ℝ n ((nonstationaryPhaseOp Φ)^[m] u) y‖ ≤
          phaseOpIterConst (Module.finrank ℝ E) B m n * A * ρ y ^ (-(a + 2 * m + n : ℤ)) := by
  induction m with
  | zero => intro n a _ _ _ hu_jet y hy; simpa [phaseOpIterConst] using hu_jet y hy n (by omega)
  | succ m ih =>
    intro n a hΦ hu hB hu_jet y hy; rw [Function.iterate_succ_apply']
    have hm_smooth := contDiff_iterate_nonstationaryPhaseOp_nat hW hgrad hsupp m (n + 1)
      ((hΦ.mono hWU).of_le (by exact_mod_cast (by omega : m + (n + 1) + 1 ≤ m + 1 + n + 1)))
      (hu.of_le (by exact_mod_cast (by omega : m + (n + 1) ≤ m + 1 + n)))
    have hstep := norm_iteratedFDeriv_nonstationaryPhaseOp_le (n := n) (a := a + 2 * m)
      (r := ρ y) hU (hΦ.of_le (by exact_mod_cast (by omega : n + 2 ≤ m + 1 + n + 1))) hm_smooth
      (fun j hj1 hj2 z hz ↦ hB j hj1 (by omega) z hz) (hWU (hsupp hy)) (hρ_pos y hy) (hρ_le y hy)
      fun j hj ↦ by
        have hih := ih j a (hΦ.of_le (by exact_mod_cast (by omega : m + j + 1 ≤ m + 1 + n + 1)))
          (hu.of_le (by exact_mod_cast (by omega : m + j ≤ m + 1 + n)))
          (fun l hl1 hl2 z hz ↦ hB l hl1 (by omega) z hz)
          (fun z hz l hl ↦ hu_jet z hz l (by omega)) y hy
        rw [show (-(↑(a + 2 * m) + ↑j) : ℤ) = -(↑a + 2 * ↑m + ↑j) by push_cast; ring]
        exact hih.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (phaseOpIterConst_mono _ B m hj) hA)
          (zpow_nonneg (hρ_pos y hy).le _))
    rw [show (-(↑(a + 2 * m) + 2 + ↑n) : ℤ) = -(↑a + 2 * ↑(m + 1) + ↑n) by push_cast; ring] at hstep
    simpa only [phaseOpIterConst, mul_assoc] using hstep

private lemma oscillatoryPhaseIntegral_eq_inv_smul_nat {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : Set E} (hW : IsOpen W) {Φ : E → ℝ} {u : E → V} {w : ℝ}
    (hΦ : ContDiffOn ℝ (2 : ℕ) Φ W) (hgrad : ∀ x ∈ W, ∇ Φ x ≠ 0)
    (hu : ContDiff ℝ (1 : ℕ) u) (hcpt : HasCompactSupport u) (hsupp : tsupport u ⊆ W)
    (hw : w ≠ 0) :
    oscillatoryPhaseIntegral Φ u w =
      (w : ℂ)⁻¹ • oscillatoryPhaseIntegral Φ (nonstationaryPhaseOp Φ u) w := by
  let ψ : E → ℂ := fun x ↦ Complex.exp (Complex.I * w * Φ x)
  have hψ_smooth : ContDiffOn ℝ 1 ψ W :=
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hΦ.of_le (by exact_mod_cast (by omega : 1 ≤ 2))))).cexp
  have hgn : ContDiffOn ℝ 1 (∇ Φ) W := fun z hz ↦
    ((hΦ.contDiffAt (hW.mem_nhds hz)).gradient_right (by norm_cast)).contDiffWithinAt
  have hX_smooth : ContDiffOn ℝ 1 (phaseVectorField Φ) W :=
    ((hgn.norm_sq ℝ).inv fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hgrad z hz))).smul hgn
  have hibp := integral_fderiv_apply_smul_eq_integral_transposeVecFieldOp hW hX_smooth hψ_smooth
    (by simpa using hu) hcpt hsupp
  have hlhs : ∫ x, (fderiv ℝ ψ x (phaseVectorField Φ x)) • u x =
      (Complex.I * (w : ℂ)) • oscillatoryPhaseIntegral Φ u w := by
    rw [show (fun x ↦ (fderiv ℝ ψ x (phaseVectorField Φ x)) • u x) =
        fun x ↦ (Complex.I * (w : ℂ)) • (Complex.exp (Complex.I * w * Φ x) • u x) by
      ext x; by_cases hx : x ∈ tsupport u
      · rw [fderiv_cexp_phase_apply_phaseVectorField w
          ((hΦ.differentiableOn (by norm_cast) x (hsupp hx)).differentiableAt
            (hW.mem_nhds (hsupp hx))) (hgrad x (hsupp hx)), mul_smul]
      · simp [image_eq_zero_of_notMem_tsupport hx], integral_smul, oscillatoryPhaseIntegral_def]
  have hrhs : ∫ x, ψ x • transposeVecFieldOp (phaseVectorField Φ) u x =
      Complex.I • oscillatoryPhaseIntegral Φ (nonstationaryPhaseOp Φ u) w := by
    rw [show (fun x ↦ ψ x • transposeVecFieldOp (phaseVectorField Φ) u x) =
        fun x ↦ Complex.I • (Complex.exp (Complex.I * w * Φ x) • nonstationaryPhaseOp Φ u x) by
      ext x; rw [nonstationaryPhaseOp_apply, smul_comm (Complex.exp _) (-Complex.I), smul_smul,
        show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul],
      integral_smul, oscillatoryPhaseIntegral_def]
  rw [hlhs, hrhs] at hibp
  have hiw : Complex.I * (w : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hw)
  rw [← inv_smul_smul₀ hiw (oscillatoryPhaseIntegral Φ u w), hibp, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, mul_one]

/-- **$N$-fold finite-regularity integration by parts for `oscillatoryPhaseIntegral`**: if $\Phi$ is
$C^{N+1}$ on an open set $W$ with $\nabla \Phi \neq 0$ on $W$ and $u \in C_c^N(E, V)$ has
$\mathrm{supp}(u) \subseteq W$, then $|w|^N \|I(\Phi, u, w)\| \le \int_E \|((L_\Phi)^N u)(x)\|\,dx$
for every $w \neq 0$. -/
theorem abs_pow_mul_norm_oscillatoryPhaseIntegral_le_nat {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : Set E} (hW : IsOpen W) {Φ : E → ℝ} {u : E → V} {w : ℝ}
    (hgrad : ∀ x ∈ W, ∇ Φ x ≠ 0) (hcpt : HasCompactSupport u) (hsupp : tsupport u ⊆ W)
    (N : ℕ) (hΦ : ContDiffOn ℝ (N + 1 : ℕ) Φ W) (hu : ContDiff ℝ N u) (hw : w ≠ 0) :
    |w| ^ N * ‖oscillatoryPhaseIntegral Φ u w‖ ≤ ∫ x, ‖((nonstationaryPhaseOp Φ)^[N] u) x‖ := by
  have heq : oscillatoryPhaseIntegral Φ u w =
      ((w : ℂ)⁻¹ ^ N) • oscillatoryPhaseIntegral Φ ((nonstationaryPhaseOp Φ)^[N] u) w := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [ih (hΦ.of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 1 + 1)))
          (hu.of_le (by exact_mod_cast Nat.le_succ m)),
        oscillatoryPhaseIntegral_eq_inv_smul_nat hW
          (hΦ.of_le (by exact_mod_cast (by omega : 2 ≤ m + 1 + 1))) hgrad
          (contDiff_iterate_nonstationaryPhaseOp_nat hW hgrad hsupp m 1
            (hΦ.of_le (by exact_mod_cast le_rfl)) (hu.of_le (by exact_mod_cast le_rfl)))
          (hasCompactSupport_iterate_nonstationaryPhaseOp Φ hcpt m)
          ((tsupport_iterate_nonstationaryPhaseOp_subset Φ u m).trans hsupp) hw,
        smul_smul, ← pow_succ, Function.iterate_succ_apply']
  rw [heq, norm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero N (abs_ne_zero.mpr hw)), one_mul]
  exact norm_oscillatoryPhaseIntegral_le_integral_norm Φ _ w

/-- **Non-vacuity witness**: on $\mathbb{R}$, for the linear phase $\Phi(x) = x$, there exist a
smooth compactly supported amplitude $u \in C_c^\infty(\mathbb{R}, \mathbb{C})$ with
$\int_{\mathbb{R}} \mathrm{Re}\,u(x)\,dx > 0$ and a constant $C > 0$ such that
$(1 + |w|) \|I(\Phi, u, w)\| \le C$ for all $w \in \mathbb{R}$. -/
theorem exists_oscillatoryPhaseIntegral_linear_phase_jet_bound :
    ∃ (u : ℝ → ℂ) (C : ℝ), ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      0 < ∫ x, (u x).re ∧ 0 < C ∧
      ∀ w : ℝ, (1 + |w|) * ‖oscillatoryPhaseIntegral id u w‖ ≤ C := by
  obtain ⟨_, u, hu_smooth, hu_cpt, _, _, hbd, hu_pos, _, _⟩ :=
    exists_wkbFourierTransform_sharpness (1 : ℝ)
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ := hbd 0 (by norm_num) 1
  refine ⟨u, C₀ + 1, hu_smooth, hu_cpt, hu_pos, by positivity, fun w ↦ ?_⟩
  have h1 := hC₀ w
  rw [pow_one, wkbFourierTransform_zero_covector] at h1
  have heq : (fun y : ℝ ↦ ⟪y, (1 : ℝ)⟫_ℝ) = id := by ext y; simp
  rw [heq] at h1
  linarith

end JetEstimatesForIteratedPhaseOp

end Microlocal
