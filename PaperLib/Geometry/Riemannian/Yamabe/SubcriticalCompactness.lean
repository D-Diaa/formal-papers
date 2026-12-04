/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Yamabe.SubcriticalMinimizers
public import PaperLib.Geometry.Riemannian.YamabeConformal

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PaperLib.Analysis.Sobolev.SharpSobolev.ManifoldH1Ops
import PaperLib.Geometry.Riemannian.Yamabe.AubinSobolev
import PaperLib.Geometry.Riemannian.Yamabe.EllipticBootstrap
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.MeasureTheory.Integral.AbsRpow
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Trudinger–Aubin Subcritical Compactness and Aubin's Yamabe Theorem

On a compact connected smooth boundaryless Riemannian manifold `(M, g)` of dimension
`n = finrank ℝ E > 2`, let `pₙ = criticalExponent n = 2n / (n - 2)`,
`aₙ = conformalCoefficient n = 4(n - 1) / (n - 2)`,
`Y(Sⁿ) = sphereYamabeConstant n`, and `Y(M, [g]) = yamabeInvariant I M`.
Building on `PaperLib.Geometry.Riemannian.Yamabe.SubcriticalMinimizers`, `AubinSobolev`,
`EllipticBootstrap`, and `YamabeConformal`, this module proves under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Upper semicontinuity of `subcriticalYamabeInf` as `p ↑ pₙ`**
   (`eventually_subcriticalYamabeInf_lt`): for every `δ > 0`, `μ_p(M, g) < Y(M, [g]) + δ`
   for all `p < pₙ` sufficiently close to `pₙ`.
2. **Trudinger–Aubin strict-inequality compactness theorem**
   (`exists_smooth_pos_yamabe_minimizer_of_lt_sphereYamabeConstant`): if
   `Y(M, [g]) < Y(Sⁿ)`, then there exists an everywhere-positive smooth minimizer
   `u ∈ C^∞(M)` with `yamabeQuotient I u = Y(M, [g])` solving
   `L_g u = Y(M, [g]) u^{pₙ - 1}`.
3. **Metric-level constant scalar curvature corollaries**
   (`exists_rescale_const_scalarCurvature_of_yamabeInvariant_lt_sphereYamabeConstant`,
   `exists_rescale_const_scalarCurvature_of_yamabeInvariant_nonpos`): if
   `Y(M, [g]) < Y(Sⁿ)`—and in particular whenever `Y(M, [g]) ≤ 0` (Trudinger's theorem)—then
   `g` admits a smooth positive conformal rescaling of constant scalar curvature `Y(M, [g])`.

## Main results

In `namespace PaperLib.ConformalGeometry`:

* `eventually_subcriticalYamabeInf_lt`
* `exists_smooth_pos_yamabe_minimizer_of_lt_sphereYamabeConstant`
* `exists_rescale_const_scalarCurvature_of_yamabeInvariant_lt_sphereYamabeConstant`
* `exists_rescale_const_scalarCurvature_of_yamabeInvariant_nonpos`

## References

* N. S. Trudinger, *Remarks concerning the conformal deformation of Riemannian structures on
  compact manifolds*, Ann. Scuola Norm. Sup. Pisa (3) 22 (1968), 265–274.
* T. Aubin, *Équations différentielles non linéaires et problème de Yamabe concernant la courbure
  scalaire*, J. Math. Pures Appl. (9) 55 (1976), no. 3, 269–296.
* T. Aubin, *Nonlinear Analysis on Manifolds. Monge–Ampère Equations*, Grundlehren der
  mathematischen Wissenschaften, vol. 252, Springer-Verlag, New York, 1982.
  doi:10.1007/978-1-4612-5734-9
* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. (N.S.) 17 (1987),
  no. 1, 37–91. doi:10.1090/s0273-0979-1987-15514-5
* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes in Mathematics, vol. 5, American Mathematical Society, Providence, RI, 2000.
  doi:10.1090/cln/005
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TauCeti.Yamabe TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace PaperLib.ConformalGeometry

/-! ### Section 1: Asymptotics of `subcriticalYamabeInf` as `p ↑ pₙ` -/

section Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Upper semicontinuity of `subcriticalYamabeInf` at the critical exponent.**
For every `δ > 0`, there exists `p₀ ∈ (2, pₙ)` such that `subcriticalYamabeInf I M p <
yamabeInvariant I M + δ` for all `p ∈ (p₀, pₙ)`. -/
theorem eventually_subcriticalYamabeInf_lt [Nonempty M] [I.Boundaryless]
    (hn : 2 < finrank ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p₀ : ℝ, 2 < p₀ ∧ p₀ < criticalExponent (finrank ℝ E) ∧
      ∀ p : ℝ, p₀ < p → p < criticalExponent (finrank ℝ E) →
        subcriticalYamabeInf I M p < yamabeInvariant I M + δ := by
  set dV := riemannianVolume I M
  let _ : dV.IsOpenPosMeasure := TauCeti.isOpenPosMeasure_riemannianVolume
  set pₙ := criticalExponent (finrank ℝ E)
  have hpₙ2 : 2 < pₙ := two_lt_criticalExponent hn
  have hpₙ0 : 0 < pₙ := by linarith
  set S_sm := yamabeQuotient I '' {w : M → ℝ | ContMDiff I 𝓘(ℝ) ∞ w ∧ ∀ x, 0 < w x}
  have hS_ne : S_sm.Nonempty := ⟨_, ⟨fun _ ↦ 1, ⟨contMDiff_const, fun _ ↦ one_pos⟩, rfl⟩⟩
  obtain ⟨_, ⟨w, ⟨hw_cm, hw_pos⟩, rfl⟩, hw_lt⟩ := exists_lt_of_csInf_lt hS_ne
    (b := yamabeInvariant I M + δ / 2)
    (by rw [sInf_yamabeQuotient_eq_sInf_smooth_pos hn]; linarith)
  let wC : C^∞⟮I, M; ℝ⟯ := ⟨w, hw_cm⟩
  have hw_cont : Continuous w := hw_cm.continuous
  obtain ⟨xM, -, hxM⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hw_cont.continuousOn
  set Bw : ℝ := max (w xM) 1
  have hden_lim : Tendsto (fun p : ℝ ↦ ∫ x, (w x) ^ p ∂dV) (𝓝 pₙ)
      (𝓝 (∫ x, (w x) ^ pₙ ∂dV)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Bw ^ (pₙ + 1))
      (Eventually.of_forall fun p ↦
        (hw_cont.rpow_const (fun x ↦ Or.inl (hw_pos x).ne')).aestronglyMeasurable)
      ?_ (integrableOn_univ.mp (continuousOn_const.integrableOn_compact isCompact_univ))
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.rpow tendsto_id (Or.inl (hw_pos x).ne'))
    filter_upwards [Icc_mem_nhds (by linarith : (0 : ℝ) < pₙ) (by linarith : pₙ < pₙ + 1)]
      with p hp
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hw_pos x).le _)]
    exact (Real.rpow_le_rpow (hw_pos x).le ((hxM (mem_univ x)).trans (le_max_left _ _))
      hp.1).trans (Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) hp.2)
  have hden_crit_pos : 0 < ∫ x, |w x| ^ pₙ ∂dV := TauCeti.integral_abs_rpow_pos hw_cont
    (fun h ↦ (hw_pos (Classical.arbitrary M)).ne' (congrFun h _)) hpₙ0
  have hden_pos : 0 < ∫ x, (w x) ^ pₙ ∂dV := by
    rwa [show ∫ x, (w x) ^ pₙ ∂dV = ∫ x, |w x| ^ pₙ ∂dV from
      integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [abs_of_pos (hw_pos x)])]
  have hQ_eq (p : ℝ) : subcriticalYamabeQuotient I p (SobolevH1.ofSmooth wC) =
      conformalEnergy I (SobolevH1.ofSmooth wC) / (∫ x, (w x) ^ p ∂dV) ^ (2 / p) := by
    rw [subcriticalYamabeQuotient_def]; congr 2
    refine integral_congr_ae ?_
    filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq wC] with x hx
    have hwx : wC x = w x := rfl; rw [hx, hwx, abs_of_pos (hw_pos x)]
  have hQ_crit : conformalEnergy I (SobolevH1.ofSmooth wC) / (∫ x, (w x) ^ pₙ ∂dV) ^ (2 / pₙ) =
      yamabeQuotient I w := by
    rw [← hQ_eq pₙ, subcriticalYamabeQuotient_ofSmooth_critical]; rfl
  have hQ_lim : Tendsto (fun p : ℝ ↦ subcriticalYamabeQuotient I p (SobolevH1.ofSmooth wC))
      (𝓝 pₙ) (𝓝 (yamabeQuotient I w)) := by
    simp_rw [hQ_eq]; rw [← hQ_crit]
    exact tendsto_const_nhds.div (hden_lim.rpow (tendsto_const_nhds.div tendsto_id hpₙ0.ne')
      (Or.inl hden_pos.ne')) (Real.rpow_pos_of_pos hden_pos _).ne'
  have hev : ∀ᶠ p in 𝓝 pₙ,
      subcriticalYamabeQuotient I p (SobolevH1.ofSmooth wC) < yamabeInvariant I M + δ :=
    hQ_lim.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨max ((2 + pₙ) / 2) (pₙ - r), lt_max_iff.mpr (Or.inl (by linarith)),
    max_lt (by linarith) (sub_lt_self pₙ hr_pos), fun p hp_lo hp_hi ↦ ?_⟩
  have hp2 : 2 < p := (show (2 : ℝ) < (2 + pₙ) / 2 by linarith).trans
    ((le_max_left ((2 + pₙ) / 2) (pₙ - r)).trans_lt hp_lo)
  have hdist : dist p pₙ < r := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by have := (le_max_right ((2 + pₙ) / 2) (pₙ - r)).trans_lt hp_lo; linarith, by linarith⟩
  have hw_ne : SobolevH1.toLp (SobolevH1.ofSmooth wC) ≠ 0 := by
    intro h0
    have hae : (w : M → ℝ) =ᵐ[dV] 0 :=
      (SobolevH1.toLp_ofSmooth_ae_eq wC).symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 dV)
    have hzero : ∫ x, |w x| ^ pₙ ∂dV = 0 := by
      have hae2 : (fun x ↦ |w x| ^ pₙ) =ᵐ[dV] fun _ ↦ (0 : ℝ) :=
        hae.mono fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hpₙ0.ne']
      rw [integral_congr_ae hae2, integral_zero]
    linarith
  exact (subcriticalYamabeInf_le_subcriticalYamabeQuotient hn hp2 hp_hi.le hw_ne).trans_lt
    (hr hdist)

end Asymptotics

/-! ### Section 2: Helper Lemmas for Passage to the Critical Limit -/

section Helpers

private lemma rpow_le_one_add_rpow {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hab : a ≤ b) :
    t ^ a ≤ 1 + t ^ b := by
  by_cases ht1 : t ≤ 1
  · calc t ^ a ≤ 1 ^ a := Real.rpow_le_rpow ht ht1 ha
      _ = 1 := Real.one_rpow a
      _ ≤ 1 + t ^ b := le_add_of_nonneg_right (Real.rpow_nonneg ht b)
  · exact (Real.rpow_le_rpow_of_exponent_le (not_le.mp ht1).le hab).trans
      (le_add_of_nonneg_left zero_le_one)

private lemma rpow_le_max_one {v θ : ℝ} (hv : 0 ≤ v) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    v ^ θ ≤ max v 1 := by
  by_cases hv1 : v ≤ 1
  · calc v ^ θ ≤ 1 ^ θ := Real.rpow_le_rpow hv hv1 hθ0
      _ = 1 := Real.one_rpow θ
      _ ≤ max v 1 := le_max_right _ _
  · exact ((Real.rpow_le_rpow_of_exponent_le (not_le.mp hv1).le hθ1).trans_eq
      (Real.rpow_one v)).trans (le_max_left _ _)

private lemma tendsto_rpow_sub_one_of_pos {a : ℕ → ℝ} {b : ℝ} {p : ℕ → ℝ} {pₙ : ℝ}
    (ha_pos : ∀ k, 0 < a k) (ha_lim : Tendsto a atTop (𝓝 b)) (hb : 0 ≤ b)
    (hp_gt : ∀ k, 2 < p k) (hp_lim : Tendsto p atTop (𝓝 pₙ)) (hpₙ : 2 < pₙ) :
    Tendsto (fun k ↦ (a k) ^ (p k - 1)) atTop (𝓝 (b ^ (pₙ - 1))) := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [Real.zero_rpow (by linarith)]
    refine squeeze_zero' (Eventually.of_forall fun k ↦ Real.rpow_nonneg (ha_pos k).le _) ?_ ha_lim
    filter_upwards [ha_lim.eventually (Iio_mem_nhds one_pos)] with k hk
    exact (Real.rpow_le_rpow_of_exponent_ge (ha_pos k) hk.le
      (by linarith [hp_gt k])).trans_eq (Real.rpow_one _)
  · exact ha_lim.rpow (hp_lim.sub tendsto_const_nhds) (Or.inl hb_pos.ne')

private lemma holderConjugate_criticalExponent {pₙ : ℝ} (hpₙ : 2 < pₙ) :
    pₙ.HolderConjugate (pₙ / (pₙ - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨by linarith, ?_⟩
  have hpₙ0 : pₙ ≠ 0 := by linarith
  have hpₙ1 : pₙ - 1 ≠ 0 := by linarith
  field_simp; ring

private lemma holderTriple_of_holderConjugate {p q : ℝ} (h : p.HolderConjugate q) :
    (ENNReal.ofReal p).HolderTriple (ENNReal.ofReal q) 1 := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos h.pos, ← ENNReal.ofReal_inv_of_pos h.symm.pos,
    ← ENNReal.ofReal_add (inv_nonneg.mpr h.pos.le) (inv_nonneg.mpr h.symm.pos.le),
    h.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]

private lemma memLp_posPart_rpow_sub_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {pₙ : ℝ} (hpₙ : 2 < pₙ) {u f : α → ℝ}
    (hmem : MemLp u (ENNReal.ofReal pₙ) μ) (hnn : 0 ≤ᵐ[μ] u) (hae : u =ᵐ[μ] f)
    (hf_sm : AEStronglyMeasurable (fun x ↦ (max (f x) 0) ^ (pₙ - 1)) μ) :
    MemLp (fun x ↦ (max (f x) 0) ^ (pₙ - 1)) (ENNReal.ofReal (pₙ / (pₙ - 1))) μ := by
  set q := pₙ / (pₙ - 1)
  have hq0 : 0 < q := (holderConjugate_criticalExponent hpₙ).symm.pos
  have hnorm_u : Integrable (fun x ↦ ‖u x‖ ^ pₙ) μ := by
    simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ pₙ)] using
      (integrable_norm_rpow_iff hmem.aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top).mpr hmem
  have hpow_le : (fun x ↦ ‖(max (f x) 0) ^ (pₙ - 1)‖ ^ q) ≤ᵐ[μ] fun x ↦ ‖u x‖ ^ pₙ := by
    filter_upwards [hae, hnn] with x hx hnnx
    change (0 : ℝ) ≤ _ at hnnx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _),
      ← Real.rpow_mul (le_max_right _ _),
      show (pₙ - 1) * q = pₙ by dsimp only [q]; field_simp [show pₙ - 1 ≠ 0 by linarith],
      ← hx, max_eq_left hnnx, Real.norm_eq_abs]
    exact Real.rpow_le_rpow hnnx (le_abs_self _) (by linarith)
  have hint_g : Integrable (fun x ↦ ‖(max (f x) 0) ^ (pₙ - 1)‖ ^ q) μ := by
    refine hnorm_u.mono' (hf_sm.norm.aemeasurable.pow_const q).aestronglyMeasurable ?_
    filter_upwards [hpow_le] with x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact (integrable_norm_rpow_iff hf_sm (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top).mp (by simpa only [ENNReal.toReal_ofReal hq0.le] using hint_g)

private lemma eLpNorm_toReal_eq_rpow_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {r : ℝ} (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) μ) :
    (eLpNorm f (ENNReal.ofReal r) μ).toReal = (∫ x, |f x| ^ r ∂μ) ^ (1 / r) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
  simp only [Real.norm_eq_abs, one_div]

private lemma norm_Lp_two_eq_rpow_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℝ 2 μ) :
    (∫ x, |g x| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖g‖ := by
  have hsq : ∫ x, |g x| ^ (2 : ℝ) ∂μ = ‖g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.rpow_two, sq_abs, sq]
    simp only [RCLike.inner_apply, conj_trivial]
  rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

private lemma integral_Lp_sq_eq_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℝ 2 μ) :
    ∫ x, (g x) ^ 2 ∂μ = ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, sq]

private lemma exists_bound_abs_scalarCurvature'
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ x : M, |(leviCivitaConnection I M).scalarCurvature x| ≤ R₀ := by
  have hcont := continuous_scalarCurvature (leviCivitaConnection I M)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  have hx := hC x (mem_univ x)
  rw [Real.norm_eq_abs] at hx
  exact hx.trans (le_max_left _ _)

private lemma integrable_scalarCurvature_mul'
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (f g : Lp ℝ 2 (riemannianVolume I M)) :
    Integrable (fun x ↦ (leviCivitaConnection I M).scalarCurvature x * (f x * g x))
      (riemannianVolume I M) := by
  obtain ⟨R₀, _, hR₀⟩ := exists_bound_abs_scalarCurvature' (I := I) (M := M)
  exact ((Lp.memLp f).integrable_mul (Lp.memLp g)).bdd_mul
    (continuous_scalarCurvature (leviCivitaConnection I M)).aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hR₀ x)

private lemma tendsto_integral_scalarCurvature_mul_both'
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {u w : ℕ → Lp ℝ 2 (riemannianVolume I M)} {u₀ w₀ : Lp ℝ 2 (riemannianVolume I M)}
    (hu : Tendsto u atTop (𝓝 u₀)) (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun k ↦ ∫ x, (leviCivitaConnection I M).scalarCurvature x *
        (u k x * w k x) ∂riemannianVolume I M) atTop
      (𝓝 (∫ x, (leviCivitaConnection I M).scalarCurvature x * (u₀ x * w₀ x)
        ∂riemannianVolume I M)) := by
  let dV := riemannianVolume I M
  obtain ⟨R₀, hR₀_nn, hR₀⟩ := exists_bound_abs_scalarCurvature' (I := I) (M := M)
  have hcs (a b : Lp ℝ 2 dV) : ∫ x, |a x| * |b x| ∂dV ≤ ‖a‖ * ‖b‖ := by
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ ↦ abs_nonneg _)
      (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using (Lp.memLp a).norm)
      (by simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using (Lp.memLp b).norm)
    rwa [norm_Lp_two_eq_rpow_integral, norm_Lp_two_eq_rpow_integral] at hhold
  have hdiff (k : ℕ) :
      |∫ x, (leviCivitaConnection I M).scalarCurvature x * (u k x * w k x) ∂dV -
        ∫ x, (leviCivitaConnection I M).scalarCurvature x * (u₀ x * w₀ x) ∂dV| ≤
      R₀ * (‖u k - u₀‖ * ‖w k‖ + ‖u₀‖ * ‖w k - w₀‖) := by
    have hi1 := integrable_scalarCurvature_mul' (u k) (w k)
    have hi2 := integrable_scalarCurvature_mul' u₀ w₀
    have hprod_int : Integrable (fun x ↦ R₀ * (|(u k - u₀ : Lp ℝ 2 dV) x| * |w k x| +
        |u₀ x| * |(w k - w₀ : Lp ℝ 2 dV) x|)) dV :=
      (((Lp.memLp (u k - u₀)).abs.integrable_mul (Lp.memLp (w k)).abs).add
        ((Lp.memLp u₀).abs.integrable_mul (Lp.memLp (w k - w₀)).abs)).const_mul R₀
    rw [← integral_sub hi1 hi2]
    have hpt : ∀ᵐ x ∂dV, |(leviCivitaConnection I M).scalarCurvature x * (u k x * w k x) -
          (leviCivitaConnection I M).scalarCurvature x * (u₀ x * w₀ x)| ≤
        R₀ * (|(u k - u₀ : Lp ℝ 2 dV) x| * |w k x| + |u₀ x| * |(w k - w₀ : Lp ℝ 2 dV) x|) := by
      filter_upwards [Lp.coeFn_sub (u k) u₀, Lp.coeFn_sub (w k) w₀] with x hxu hxw
      rw [hxu, hxw, Pi.sub_apply, Pi.sub_apply,
        show (leviCivitaConnection I M).scalarCurvature x * (u k x * w k x) -
          (leviCivitaConnection I M).scalarCurvature x * (u₀ x * w₀ x) =
          (leviCivitaConnection I M).scalarCurvature x *
            ((u k x - u₀ x) * w k x + u₀ x * (w k x - w₀ x)) by ring, abs_mul]
      refine mul_le_mul (hR₀ x) ?_ (abs_nonneg _) hR₀_nn
      calc |(u k x - u₀ x) * w k x + u₀ x * (w k x - w₀ x)|
          ≤ |(u k x - u₀ x) * w k x| + |u₀ x * (w k x - w₀ x)| := abs_add_le _ _
        _ = |u k x - u₀ x| * |w k x| + |u₀ x| * |w k x - w₀ x| := by rw [abs_mul, abs_mul]
    calc |∫ x, ((leviCivitaConnection I M).scalarCurvature x * (u k x * w k x) -
            (leviCivitaConnection I M).scalarCurvature x * (u₀ x * w₀ x)) ∂dV|
        ≤ ∫ x, |(leviCivitaConnection I M).scalarCurvature x * (u k x * w k x) -
            (leviCivitaConnection I M).scalarCurvature x * (u₀ x * w₀ x)| ∂dV :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, R₀ * (|(u k - u₀ : Lp ℝ 2 dV) x| * |w k x| +
            |u₀ x| * |(w k - w₀ : Lp ℝ 2 dV) x|) ∂dV :=
          integral_mono_ae (hi1.sub hi2).abs hprod_int hpt
      _ = R₀ * (∫ x, |(u k - u₀ : Lp ℝ 2 dV) x| * |w k x| ∂dV +
            ∫ x, |u₀ x| * |(w k - w₀ : Lp ℝ 2 dV) x| ∂dV) := by
          rw [integral_const_mul]; congr 1
          exact integral_add ((Lp.memLp (u k - u₀)).abs.integrable_mul (Lp.memLp (w k)).abs)
            ((Lp.memLp u₀).abs.integrable_mul (Lp.memLp (w k - w₀)).abs)
      _ ≤ R₀ * (‖u k - u₀‖ * ‖w k‖ + ‖u₀‖ * ‖w k - w₀‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (hcs (u k - u₀) (w k)) (hcs u₀ (w k - w₀))) hR₀_nn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun k ↦ R₀ * (‖u k - u₀‖ * ‖w k‖ + ‖u₀‖ * ‖w k - w₀‖)) atTop
      (𝓝 (R₀ * (0 * ‖w₀‖ + ‖u₀‖ * 0))) :=
    (((tendsto_iff_norm_sub_tendsto_zero.mp hu).mul hw.norm).add
      ((tendsto_const_nhds (x := ‖u₀‖)).mul (tendsto_iff_norm_sub_tendsto_zero.mp hw))).const_mul R₀
  rw [zero_mul, mul_zero, add_zero, mul_zero] at h0
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ by simpa only [Real.norm_eq_abs] using hdiff k) h0

private lemma tendsto_integral_rpow_sub_one_mul_smooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [Nonempty M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 < finrank ℝ E) {p : ℕ → ℝ} (hp2 : ∀ k, 2 < p k)
    (hppn : ∀ k, p k < criticalExponent (finrank ℝ E))
    (hp_lim : Tendsto p atTop (𝓝 (criticalExponent (finrank ℝ E))))
    {u : ℕ → C^∞⟮I, M; ℝ⟯} (hu_pos : ∀ k x, 0 < u k x) {B : ℝ}
    (hu_bd : ∀ k, ∫ x, (u k x) ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M ≤ B)
    {u_lim : SobolevH1 I M}
    (hu_ae : ∀ᵐ x ∂riemannianVolume I M,
      Tendsto (fun k ↦ u k x) atTop (𝓝 (SobolevH1.toLp u_lim x)))
    (hu_nn : 0 ≤ᵐ[riemannianVolume I M] SobolevH1.toLp u_lim)
    (ψ : C^∞⟮I, M; ℝ⟯) :
    Tendsto (fun k ↦ ∫ x, (u k x) ^ (p k - 1) * ψ x ∂riemannianVolume I M) atTop
      (𝓝 (∫ x, (SobolevH1.toLp u_lim x) ^ (criticalExponent (finrank ℝ E) - 1) * ψ x
        ∂riemannianVolume I M)) := by
  set dV := riemannianVolume I M
  set pₙ := criticalExponent (finrank ℝ E)
  have hpₙ2 : 2 < pₙ := two_lt_criticalExponent hn
  set q : ℝ := pₙ / (pₙ - 1)
  have hconj : pₙ.HolderConjugate q := holderConjugate_criticalExponent hpₙ2
  have hq1 : 1 < q := hconj.symm.lt
  have hq0 : 0 < q := by linarith
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_neTop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have h_ht_qp := holderTriple_of_holderConjugate hconj.symm
  have h_ht_pq := holderTriple_of_holderConjugate hconj
  let u₀ : M → ℝ := (Lp.aestronglyMeasurable (SobolevH1.toLp u_lim)).mk (SobolevH1.toLp u_lim)
  have hu₀_sm : StronglyMeasurable u₀ := AEStronglyMeasurable.stronglyMeasurable_mk _
  have hu₀_ae : (SobolevH1.toLp u_lim : M → ℝ) =ᵐ[dV] u₀ :=
    AEStronglyMeasurable.ae_eq_mk _
  let g : ℕ → M → ℝ := fun k x ↦ (u k x) ^ (p k - 1)
  let g_lim : M → ℝ := fun x ↦ (max (u₀ x) 0) ^ (pₙ - 1)
  have hg_sm (k : ℕ) : StronglyMeasurable (g k) :=
    ((u k).contMDiff.continuous.rpow_const (fun x ↦ Or.inl (hu_pos k x).ne')).stronglyMeasurable
  have hg_lim_sm : StronglyMeasurable g_lim :=
    ((hu₀_sm.measurable.max measurable_const).pow_const (pₙ - 1)).stronglyMeasurable
  have hg_lim_ae : (fun x ↦ (SobolevH1.toLp u_lim x) ^ (pₙ - 1)) =ᵐ[dV] g_lim := by
    filter_upwards [hu₀_ae, hu_nn] with x hx hnn
    change (0 : ℝ) ≤ _ at hnn; dsimp only [g_lim]; rw [← hx, max_eq_left hnn]
  have hg_lim_memLp : MemLp g_lim (ENNReal.ofReal q) dV :=
    memLp_posPart_rpow_sub_one hpₙ2 (memLp_criticalExponent_of_sobolevH1 hn u_lim) hu_nn hu₀_ae
      hg_lim_sm.aestronglyMeasurable
  have hint_uk (k : ℕ) : Integrable (fun x ↦ (u k x) ^ pₙ) dV :=
    ((u k).contMDiff.continuous.rpow_const
      (fun x ↦ Or.inl (hu_pos k x).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbd_pw (k : ℕ) (x : M) : |g k x| ^ q ≤ 1 + (u k x) ^ pₙ := by
    dsimp only [g]
    rw [abs_of_nonneg (Real.rpow_nonneg (hu_pos k x).le _), ← Real.rpow_mul (hu_pos k x).le]
    refine rpow_le_one_add_rpow (hu_pos k x).le (mul_nonneg (by linarith [hp2 k]) hq0.le) ?_
    calc (p k - 1) * q ≤ (pₙ - 1) * q := mul_le_mul_of_nonneg_right (by linarith [hppn k]) hq0.le
      _ = pₙ := by dsimp only [q]; field_simp [show pₙ - 1 ≠ 0 by linarith]
  have hg_memLp (k : ℕ) : MemLp (g k) (ENNReal.ofReal q) dV := by
    have hint_g : Integrable (fun x ↦ ‖g k x‖ ^ q) dV :=
      ((integrable_const (1 : ℝ)).add (hint_uk k)).mono'
        ((hg_sm k).measurable.norm.pow_const q).stronglyMeasurable.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            Real.norm_eq_abs]
          exact hbd_pw k x)
    exact (integrable_norm_rpow_iff (hg_sm k).aestronglyMeasurable hq_ne0 hq_neTop).mp
      (by simpa only [ENNReal.toReal_ofReal hq0.le] using hint_g)
  have hg_lim_norm_bd :
      ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ k, (∫ x, |g k x - g_lim x| ^ q ∂dV) ^ (1 / q) ≤ Cq := by
    let Ck := (riemannianTotalVolume I M + B) ^ (1 / q) +
      (∫ x, |g_lim x| ^ q ∂dV) ^ (1 / q)
    refine ⟨Ck, add_nonneg (Real.rpow_nonneg (add_nonneg riemannianTotalVolume_nonneg
        ((integral_nonneg fun x ↦ Real.rpow_nonneg (hu_pos 0 x).le _).trans (hu_bd 0))) _)
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _),
      fun k ↦ ?_⟩
    have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1.le
    have hsub_r := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨(hg_memLp k).eLpNorm_ne_top, hg_lim_memLp.eLpNorm_ne_top⟩)
      (eLpNorm_sub_le (f := g k) (g := g_lim) hq_ge1)
    rw [ENNReal.toReal_add (hg_memLp k).eLpNorm_ne_top hg_lim_memLp.eLpNorm_ne_top,
      eLpNorm_toReal_eq_rpow_integral hq0 ((hg_memLp k).sub hg_lim_memLp),
      eLpNorm_toReal_eq_rpow_integral hq0 (hg_memLp k),
      eLpNorm_toReal_eq_rpow_integral hq0 hg_lim_memLp] at hsub_r
    have hgk_int : ∫ x, |g k x| ^ q ∂dV ≤ riemannianTotalVolume I M + B := by
      have hint_gq : Integrable (fun x ↦ |g k x| ^ q) dV := by
        simpa only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs] using
          (integrable_norm_rpow_iff (hg_sm k).aestronglyMeasurable hq_ne0 hq_neTop).mpr
            (hg_memLp k)
      have h1 := integral_mono hint_gq ((integrable_const (1 : ℝ)).add (hint_uk k)) (hbd_pw k)
      have hconst : ∫ _ : M, (1 : ℝ) ∂dV = riemannianTotalVolume I M := by
        rw [integral_const, smul_eq_mul, mul_one, measureReal_def,
          ← ofReal_riemannianTotalVolume (I := I) (M := M),
          ENNReal.toReal_ofReal riemannianTotalVolume_nonneg]
      dsimp only [Pi.add_apply] at h1
      rw [integral_add (integrable_const (1 : ℝ)) (hint_uk k), hconst] at h1
      linarith [hu_bd k]
    calc (∫ x, |g k x - g_lim x| ^ q ∂dV) ^ (1 / q)
        ≤ (∫ x, |g k x| ^ q ∂dV) ^ (1 / q) + (∫ x, |g_lim x| ^ q ∂dV) ^ (1 / q) := hsub_r
      _ ≤ (riemannianTotalVolume I M + B) ^ (1 / q) +
          (∫ x, |g_lim x| ^ q ∂dV) ^ (1 / q) := by gcongr
  obtain ⟨Cq, hCq_nn, hCq⟩ := hg_lim_norm_bd
  have hg_ae : ∀ᵐ x ∂dV, Tendsto (fun k ↦ g k x) atTop (𝓝 (g_lim x)) := by
    filter_upwards [hu_ae, hu₀_ae, hu_nn] with x hx hmk hnn
    change (0 : ℝ) ≤ _ at hnn
    simpa only [g_lim, max_eq_left (hmk ▸ hnn)] using
      tendsto_rpow_sub_one_of_pos (fun k ↦ hu_pos k x) (hmk ▸ hx) (hmk ▸ hnn) hp2 hp_lim hpₙ2
  rw [integral_congr_ae (hg_lim_ae.mono fun x hx ↦ by dsimp only at hx; rw [hx])]
  have hψ_cont : Continuous (ψ : M → ℝ) := ψ.contMDiff.continuous
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hψ_cont.abs.continuousOn
  set Mψ := |ψ x₀| + 1
  have hMψ_pos : 0 < Mψ := by positivity
  have hMψ (x : M) : |ψ x| ≤ Mψ := (hx₀ (mem_univ x)).trans (by linarith)
  have hψ_memLp : MemLp (ψ : M → ℝ) (ENNReal.ofReal pₙ) dV :=
    MemLp.of_bound hψ_cont.aestronglyMeasurable Mψ
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hMψ x)
  have hint_gk_ψ (k : ℕ) : Integrable (fun x ↦ g k x * ψ x) dV :=
    (hg_memLp k).integrable_mul hψ_memLp
  have hint_glim_ψ : Integrable (fun x ↦ g_lim x * ψ x) dV := hg_lim_memLp.integrable_mul hψ_memLp
  rw [Metric.tendsto_atTop]
  intro ε hε
  let V := riemannianTotalVolume I M
  have hV_pos : 0 < V := riemannianTotalVolume_pos
  set denom := Mψ * (Cq + 1)
  have hdenom_pos : 0 < denom := by positivity
  let δ : ℝ := (ε / (4 * denom)) ^ pₙ
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδ_pow : δ ^ (1 / pₙ) = ε / (4 * denom) := by
    dsimp only [δ]
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith : pₙ ≠ 0), Real.rpow_one]
  obtain ⟨t, -, ht_meas, ht_le, ht_unif⟩ :=
    MeasureTheory.tendstoUniformlyOn_of_ae_tendsto (μ := dV) (s := univ)
      hg_sm hg_lim_sm MeasurableSet.univ (measure_ne_top dV univ)
      (hg_ae.mono fun x hx _ ↦ hx) (ENNReal.ofReal_pos.mpr hδ_pos)
  let η : ℝ := ε / (4 * Mψ * (V + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp ht_unif) η hη_pos)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hint_sub : Integrable (fun x ↦ g k x * ψ x - g_lim x * ψ x) dV :=
    (hint_gk_ψ k).sub hint_glim_ψ
  have hsplit : ∫ x, (g k x * ψ x - g_lim x * ψ x) ∂dV =
      (∫ x in tᶜ, (g k x * ψ x - g_lim x * ψ x) ∂dV) +
        ∫ x in t, (g k x * ψ x - g_lim x * ψ x) ∂dV := by
    rw [setIntegral_compl ht_meas hint_sub, sub_add_cancel]
  rw [Real.dist_eq, ← integral_sub (hint_gk_ψ k) hint_glim_ψ, hsplit]
  have hint_abs_prod : Integrable (fun x ↦ |g k x - g_lim x| * |ψ x|) dV :=
    ((hg_memLp k).sub hg_lim_memLp).abs.integrable_mul hψ_memLp.abs
  have h_le_set (s : Set M) : |∫ x in s, (g k x * ψ x - g_lim x * ψ x) ∂dV| ≤
      ∫ x in s, |g k x - g_lim x| * |ψ x| ∂dV := by
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_abs_prod.integrableOn
      (Eventually.of_forall fun x ↦ by dsimp only; rw [← sub_mul, abs_mul]))
  have hgood : |∫ x in tᶜ, (g k x * ψ x - g_lim x * ψ x) ∂dV| ≤ ε / 4 := by
    have h2 : ∫ x in tᶜ, |g k x - g_lim x| * |ψ x| ∂dV ≤ ∫ _ in tᶜ, η * Mψ ∂dV := by
      refine setIntegral_mono_on hint_abs_prod.integrableOn integrableOn_const ht_meas.compl
        fun x hx ↦ ?_
      have hdist := hN k hk x ⟨mem_univ x, hx⟩
      rw [dist_comm, Real.dist_eq] at hdist
      exact mul_le_mul hdist.le (hMψ x) (abs_nonneg _) hη_pos.le
    have h3 : ∫ _ in tᶜ, η * Mψ ∂dV ≤ η * Mψ * V := by
      rw [setIntegral_const, smul_eq_mul, mul_comm (dV.real tᶜ)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [measureReal_def]; dsimp only [V]
      rw [← ENNReal.toReal_ofReal riemannianTotalVolume_nonneg]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (by rw [ofReal_riemannianTotalVolume]; exact measure_mono (subset_univ _))
    refine (h_le_set tᶜ).trans (h2.trans (h3.trans ?_))
    dsimp only [η]
    rw [show ε / (4 * Mψ * (V + 1)) * Mψ * V = (ε / 4) * (V / (V + 1)) by
      field_simp [hMψ_pos.ne']]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have hbad : |∫ x in t, (g k x * ψ x - g_lim x * ψ x) ∂dV| ≤ ε / 4 := by
    have hind_mem : MemLp (t.indicator (fun _ ↦ (1 : ℝ))) (ENNReal.ofReal pₙ) dV :=
      MemLp.indicator ht_meas.nullMeasurableSet (memLp_const 1)
    have h2 : ∫ x in t, |g k x - g_lim x| * |ψ x| ∂dV ≤
        Mψ * ∫ x, t.indicator (fun _ ↦ (1 : ℝ)) x * |g k x - g_lim x| ∂dV := by
      rw [← integral_indicator ht_meas, ← integral_const_mul]
      refine integral_mono (hint_abs_prod.integrableOn.integrable_indicator ht_meas)
        ((hind_mem.integrable_mul ((hg_memLp k).sub hg_lim_memLp).abs).const_mul Mψ) fun x ↦ ?_
      by_cases hx : x ∈ t
      · simp only [indicator_of_mem hx, one_mul, mul_comm (|g k x - g_lim x|)]
        exact mul_le_mul_of_nonneg_right (hMψ x) (abs_nonneg _)
      · simp only [indicator_of_notMem hx, zero_mul, mul_zero, le_refl]
    have h3 := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Eventually.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hind_mem ((hg_memLp k).sub hg_lim_memLp).abs
    have h4 : ∫ x, (t.indicator (fun _ ↦ (1 : ℝ)) x) ^ pₙ ∂dV = dV.real t := by
      have hind_eq : (fun x ↦ (t.indicator (fun _ ↦ (1 : ℝ)) x) ^ pₙ) =
          t.indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ t <;> simp [hx, Real.zero_rpow (by linarith : pₙ ≠ 0)]
      rw [hind_eq, integral_indicator ht_meas, setIntegral_const, smul_eq_mul, mul_one]
    have ht_real_le : dV.real t ≤ δ := by
      rw [measureReal_def]
      simpa only [ENNReal.toReal_ofReal hδ_pos.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top ht_le
    have h5 : (dV.real t) ^ (1 / pₙ) * (∫ x, |g k x - g_lim x| ^ q ∂dV) ^ (1 / q) ≤
        δ ^ (1 / pₙ) * (Cq + 1) :=
      mul_le_mul (Real.rpow_le_rpow measureReal_nonneg ht_real_le (by positivity))
        ((hCq k).trans (by linarith))
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        (Real.rpow_nonneg hδ_pos.le _)
    dsimp only [Pi.sub_apply] at h3
    rw [h4] at h3
    calc |∫ x in t, (g k x * ψ x - g_lim x * ψ x) ∂dV|
        ≤ ∫ x in t, |g k x - g_lim x| * |ψ x| ∂dV := h_le_set t
      _ ≤ Mψ * ∫ x, t.indicator (fun _ ↦ (1 : ℝ)) x * |g k x - g_lim x| ∂dV := h2
      _ ≤ Mψ * (δ ^ (1 / pₙ) * (Cq + 1)) := mul_le_mul_of_nonneg_left (h3.trans h5) hMψ_pos.le
      _ = ε / 4 := by
        rw [hδ_pow]; dsimp only [denom]; field_simp [hMψ_pos.ne', (by positivity : 0 < Cq + 1).ne']
  linarith [abs_add_le (∫ x in tᶜ, (g k x * ψ x - g_lim x * ψ x) ∂dV)
    (∫ x in t, (g k x * ψ x - g_lim x * ψ x) ∂dV)]

private lemma weak_critical_pde_of_smooth_test
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 < finrank ℝ E) {lam : ℝ} {u : SobolevH1 I M}
    (hu_nn : 0 ≤ᵐ[riemannianVolume I M] SobolevH1.toLp u)
    (hSmooth : ∀ ψ : C^∞⟮I, M; ℝ⟯,
      conformalCoefficient (finrank ℝ E) * SobolevH1.dirichletForm u (SobolevH1.ofSmooth ψ) +
          ∫ x, (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp u x *
            SobolevH1.toLp (SobolevH1.ofSmooth ψ) x ∂riemannianVolume I M =
        lam * ∫ x, (SobolevH1.toLp u x) ^ (criticalExponent (finrank ℝ E) - 1) *
          SobolevH1.toLp (SobolevH1.ofSmooth ψ) x ∂riemannianVolume I M) :
    ∀ φ : SobolevH1 I M,
      conformalCoefficient (finrank ℝ E) * SobolevH1.dirichletForm u φ +
          ∫ x, (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp u x *
            SobolevH1.toLp φ x ∂riemannianVolume I M =
        lam * ∫ x, (SobolevH1.toLp u x) ^ (criticalExponent (finrank ℝ E) - 1) *
          SobolevH1.toLp φ x ∂riemannianVolume I M := by
  intro φ
  set dV := riemannianVolume I M
  set pₙ := criticalExponent (finrank ℝ E)
  have hpₙ2 : 2 < pₙ := two_lt_criticalExponent hn
  set q : ℝ := pₙ / (pₙ - 1)
  have hconj : pₙ.HolderConjugate q := holderConjugate_criticalExponent hpₙ2
  have hq0 : 0 < q := hconj.symm.pos
  have h_ht_qp := holderTriple_of_holderConjugate hconj.symm
  let lhs : SobolevH1 I M → ℝ := fun φ ↦
    conformalCoefficient (finrank ℝ E) * SobolevH1.dirichletForm u φ +
      ∫ x, (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp u x *
        SobolevH1.toLp φ x ∂dV
  let rhs : SobolevH1 I M → ℝ := fun φ ↦
    lam * ∫ x, (SobolevH1.toLp u x) ^ (pₙ - 1) * SobolevH1.toLp φ x ∂dV
  obtain ⟨R₀, hR₀_nn, hR₀⟩ := exists_bound_abs_scalarCurvature' (I := I) (M := M)
  have hR_int (φ : SobolevH1 I M) :
      Integrable (fun x ↦ (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp u x *
        SobolevH1.toLp φ x) dV := by
    simpa only [mul_assoc] using
      integrable_scalarCurvature_mul' (SobolevH1.toLp u) (SobolevH1.toLp φ)
  have hlhs_cont : Continuous lhs := by
    let K : ℝ := R₀ * ‖SobolevH1.toLp u‖ * ‖SobolevH1.toLp (I := I) (M := M)‖ + 1
    have hK_pos : 0 < K := by positivity
    have hR_cont : Continuous (fun φ : SobolevH1 I M ↦
        ∫ x, (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp u x *
          SobolevH1.toLp φ x ∂dV) := by
      refine Metric.continuous_iff.mpr fun φ₀ ε hε ↦ ⟨ε / K, by positivity, fun φ hφ ↦ ?_⟩
      rw [Real.dist_eq, ← integral_sub (hR_int φ) (hR_int φ₀)]
      have hsub_ae : (fun x ↦ (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp u x *
            SobolevH1.toLp φ x - (leviCivitaConnection I M).scalarCurvature x *
            SobolevH1.toLp u x * SobolevH1.toLp φ₀ x) =ᵐ[dV]
          fun x ↦ (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp u x *
            SobolevH1.toLp (φ - φ₀) x := by
        filter_upwards [Lp.coeFn_sub (SobolevH1.toLp φ) (SobolevH1.toLp φ₀)] with x hx
        rw [map_sub, hx, Pi.sub_apply]; ring
      rw [integral_congr_ae hsub_ae]
      have h1 : |∫ x, (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp u x *
            SobolevH1.toLp (φ - φ₀) x ∂dV| ≤
          R₀ * ∫ x, |SobolevH1.toLp u x| * |SobolevH1.toLp (φ - φ₀) x| ∂dV := by
        rw [← integral_const_mul]
        refine abs_integral_le_integral_abs.trans (integral_mono (hR_int (φ - φ₀)).abs
          (((Lp.memLp (SobolevH1.toLp u)).abs.integrable_mul
            (Lp.memLp (SobolevH1.toLp (φ - φ₀))).abs).const_mul R₀) fun x ↦ ?_)
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hR₀ x) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have h2 : ∫ x, |SobolevH1.toLp u x| * |SobolevH1.toLp (φ - φ₀) x| ∂dV ≤
          ‖SobolevH1.toLp u‖ * ‖SobolevH1.toLp (φ - φ₀)‖ := by
        have hmem_abs (v : Lp ℝ 2 dV) : MemLp (fun x ↦ |v x|) (ENNReal.ofReal 2) dV := by
          rw [show ENNReal.ofReal 2 = 2 by norm_num]; exact (Lp.memLp v).abs
        have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hmem_abs (SobolevH1.toLp u)) (hmem_abs (SobolevH1.toLp (φ - φ₀)))
        rwa [norm_Lp_two_eq_rpow_integral, norm_Lp_two_eq_rpow_integral] at hcs
      have h3 : ‖SobolevH1.toLp (φ - φ₀)‖ ≤ ‖SobolevH1.toLp (I := I) (M := M)‖ * dist φ φ₀ := by
        rw [dist_eq_norm]; exact (SobolevH1.toLp (I := I) (M := M)).le_opNorm (φ - φ₀)
      calc |∫ x, (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp u x *
              SobolevH1.toLp (φ - φ₀) x ∂dV|
          ≤ R₀ * (‖SobolevH1.toLp u‖ * (‖SobolevH1.toLp (I := I) (M := M)‖ * dist φ φ₀)) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans
              (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))) hR₀_nn)
        _ = (R₀ * ‖SobolevH1.toLp u‖ * ‖SobolevH1.toLp (I := I) (M := M)‖) * dist φ φ₀ := by ring
        _ < K * (ε / K) :=
            mul_lt_mul_of_nonneg_of_pos' (by dsimp only [K]; linarith) hφ dist_nonneg hK_pos
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    exact (continuous_const.mul (SobolevH1.dirichletForm u).continuous).add hR_cont
  have hrhs_cont : Continuous rhs := by
    let g_u : M → ℝ := fun x ↦ (max (SobolevH1.toLp u x) 0) ^ (pₙ - 1)
    have hg_u_ae : (fun x ↦ (SobolevH1.toLp u x) ^ (pₙ - 1)) =ᵐ[dV] g_u := by
      filter_upwards [hu_nn] with x hnn
      change (0 : ℝ) ≤ _ at hnn; dsimp only [g_u]; rw [max_eq_left hnn]
    have hg_u_sm : AEStronglyMeasurable g_u dV :=
      ((Lp.aestronglyMeasurable _).aemeasurable.max aemeasurable_const).pow_const
        (pₙ - 1) |>.aestronglyMeasurable
    have hg_u_memLp : MemLp g_u (ENNReal.ofReal q) dV :=
      memLp_posPart_rpow_sub_one hpₙ2 (memLp_criticalExponent_of_sobolevH1 hn u) hu_nn
        EventuallyEq.rfl hg_u_sm
    have hr_int (φ : SobolevH1 I M) :
        Integrable (fun x ↦ (SobolevH1.toLp u x) ^ (pₙ - 1) * SobolevH1.toLp φ x) dV := by
      refine (hg_u_memLp.integrable_mul (memLp_criticalExponent_of_sobolevH1 hn φ)).congr ?_
      filter_upwards [hg_u_ae] with x hx
      change (g_u * SobolevH1.toLp φ) x = _; dsimp only [Pi.mul_apply]; rw [hx]
    obtain ⟨CS, hCS_pos, hCS⟩ := exists_critical_sobolev_bound_sobolevH1 (I := I) (M := M) hn
    let Cq_u := (∫ x, (g_u x) ^ q ∂dV) ^ (1 / q)
    have hCq_nn : 0 ≤ Cq_u := Real.rpow_nonneg
      (integral_nonneg fun x ↦ Real.rpow_nonneg (Real.rpow_nonneg (le_max_right _ _) _) _) _
    let K : ℝ := |lam| * Cq_u * Real.sqrt CS + 1
    have hK_pos : 0 < K := by positivity
    refine Metric.continuous_iff.mpr fun φ₀ ε hε ↦ ⟨ε / K, by positivity, fun φ hφ ↦ ?_⟩
    rw [Real.dist_eq]; dsimp only [rhs]
    rw [← mul_sub, abs_mul, ← integral_sub (hr_int φ) (hr_int φ₀)]
    have hsub_ae : (fun x ↦ (SobolevH1.toLp u x) ^ (pₙ - 1) * SobolevH1.toLp φ x -
          (SobolevH1.toLp u x) ^ (pₙ - 1) * SobolevH1.toLp φ₀ x) =ᵐ[dV]
        fun x ↦ g_u x * SobolevH1.toLp (φ - φ₀) x := by
      filter_upwards [hg_u_ae, Lp.coeFn_sub (SobolevH1.toLp φ) (SobolevH1.toLp φ₀)] with x hx hsub
      rw [hx, map_sub, hsub, Pi.sub_apply]; ring
    rw [integral_congr_ae hsub_ae]
    have h1 : |∫ x, g_u x * SobolevH1.toLp (φ - φ₀) x ∂dV| ≤
        ∫ x, g_u x * |SobolevH1.toLp (φ - φ₀) x| ∂dV := by
      refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (hg_u_memLp.integrable_mul (memLp_criticalExponent_of_sobolevH1 hn (φ - φ₀)).abs)
        (Eventually.of_forall fun x ↦ by
          dsimp only; rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]))
    have h2 : ∫ x, g_u x * |SobolevH1.toLp (φ - φ₀) x| ∂dV ≤
        Cq_u * (∫ x, |SobolevH1.toLp (φ - φ₀) x| ^ pₙ ∂dV) ^ (1 / pₙ) := by
      have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg hconj.symm
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (le_max_right _ _) _)
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        hg_u_memLp (memLp_criticalExponent_of_sobolevH1 hn (φ - φ₀)).abs
      dsimp only [Cq_u, g_u]; exact hhol
    have h3 : (∫ x, |SobolevH1.toLp (φ - φ₀) x| ^ pₙ ∂dV) ^ (1 / pₙ) ≤
        Real.sqrt CS * dist φ φ₀ := by
      have hbd := (hCS (φ - φ₀)).2
      rw [integral_Lp_sq_eq_norm_sq, add_comm, ← SobolevH1.norm_sq_eq_dirichletForm_add,
        ← dist_eq_norm] at hbd
      have hnn : 0 ≤ ∫ x, |SobolevH1.toLp (φ - φ₀) x| ^ pₙ ∂dV :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hsq : ((∫ x, |SobolevH1.toLp (φ - φ₀) x| ^ pₙ ∂dV) ^ (1 / pₙ)) ^ 2 =
          (∫ x, |SobolevH1.toLp (φ - φ₀) x| ^ pₙ ∂dV) ^ (2 / pₙ) := by
        rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hnn]; congr 1; push_cast; ring
      rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_mul hCS_pos.le]
      refine Real.le_sqrt_of_sq_le ?_; rwa [hsq]
    calc |lam| * |∫ x, g_u x * SobolevH1.toLp (φ - φ₀) x ∂dV|
        ≤ |lam| * (Cq_u * (Real.sqrt CS * dist φ φ₀)) :=
          mul_le_mul_of_nonneg_left (h1.trans (h2.trans
            (mul_le_mul_of_nonneg_left h3 hCq_nn))) (abs_nonneg _)
      _ = (|lam| * Cq_u * Real.sqrt CS) * dist φ φ₀ := by ring
      _ < K * (ε / K) :=
          mul_lt_mul_of_nonneg_of_pos' (by dsimp only [K]; linarith) hφ dist_nonneg hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  exact congrFun (SobolevH1.denseRange_ofSmooth.equalizer hlhs_cont hrhs_cont
    (funext hSmooth)) φ

private lemma integral_rpow_le_one_of_tendsto_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [Nonempty M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 < finrank ℝ E) {p : ℕ → ℝ}
    (hp_lim : Tendsto p atTop (𝓝 (criticalExponent (finrank ℝ E))))
    {u : ℕ → C^∞⟮I, M; ℝ⟯} (hu_pos : ∀ k x, 0 < u k x)
    (hu_norm : ∀ k, ∫ x, (u k x) ^ p k ∂riemannianVolume I M = 1)
    {w : C^∞⟮I, M; ℝ⟯} (hw_pos : ∀ x, 0 < w x)
    (hu_ae : ∀ᵐ x ∂riemannianVolume I M, Tendsto (fun k ↦ u k x) atTop (𝓝 (w x))) :
    ∫ x, (w x) ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M ≤ 1 := by
  set dV := riemannianVolume I M
  set pₙ := criticalExponent (finrank ℝ E)
  set V := riemannianTotalVolume I M
  have hpₙ2 : 2 < pₙ := two_lt_criticalExponent hn
  have hpₙ0 : 0 < pₙ := by linarith
  have hV_pos : 0 < V := riemannianTotalVolume_pos
  have hr_bd (r : ℝ) (hr2 : 2 < r) (hrp : r < pₙ) : ∫ x, (w x) ^ r ∂dV ≤ V ^ (1 - r / pₙ) := by
    have hr0 : 0 < r := by linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hp_lim.eventually (Ioi_mem_nhds hrp))
    have htail (j : ℕ) : ∫ x, (u (j + N) x) ^ r ∂dV ≤ V ^ (1 - r / p (j + N)) := by
      set k := j + N; have hrk : r ≤ p k := (hN k (Nat.le_add_left N j)).le
      have hpk0 : 0 < p k := by linarith
      have hr_le : ENNReal.ofReal r ≤ ENNReal.ofReal (p k) := ENNReal.ofReal_le_ofReal hrk
      have hmono := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := dV)
        (f := (u k : M → ℝ)) hr_le (u k).contMDiff.continuous.aestronglyMeasurable
      rw [ENNReal.toReal_ofReal hr0.le, ENNReal.toReal_ofReal hpk0.le] at hmono
      obtain ⟨xM, -, hxM⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (u k).contMDiff.continuous.abs.continuousOn
      have hmem_p : MemLp (u k : M → ℝ) (ENNReal.ofReal (p k)) dV :=
        MemLp.of_bound (u k).contMDiff.continuous.aestronglyMeasurable |u k xM|
          (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hxM (mem_univ x))
      have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hmem_p.eLpNorm_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hr0 hrk))
          (measure_ne_top dV univ))) hmono
      have hpos_int (q : ℝ) : ∫ x, |u k x| ^ q ∂dV = ∫ x, (u k x) ^ q ∂dV :=
        integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [abs_of_pos (hu_pos k x)])
      rw [ENNReal.toReal_mul, ← ofReal_riemannianTotalVolume (I := I) (M := M),
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal riemannianTotalVolume_nonneg,
        eLpNorm_toReal_eq_rpow_integral hr0 (hmem_p.mono_exponent hr_le),
        eLpNorm_toReal_eq_rpow_integral hpk0 hmem_p,
        hpos_int r, hpos_int (p k), hu_norm k, Real.one_rpow, one_mul] at htoReal
      have hr_nn : 0 ≤ ∫ x, (u k x) ^ r ∂dV :=
        integral_nonneg fun x ↦ Real.rpow_nonneg (hu_pos k x).le _
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hr_nn _) htoReal hr0.le
      rwa [← Real.rpow_mul hr_nn, one_div_mul_cancel hr0.ne', Real.rpow_one,
        ← Real.rpow_mul riemannianTotalVolume_nonneg,
        show (1 / r - 1 / p k) * r = 1 - r / p k by field_simp [hr0.ne', hpk0.ne']] at hpow
    have hmeas (j : ℕ) : Measurable (fun x : M ↦ ENNReal.ofReal ((u (j + N) x) ^ r)) :=
      ((u (j + N)).contMDiff.continuous.rpow_const
        (fun x ↦ Or.inl (hu_pos (j + N) x).ne')).measurable.ennreal_ofReal
    have hfatou := MeasureTheory.lintegral_liminf_le (μ := dV) (u := atTop) hmeas
    have hlhs_ae : (fun x ↦ Filter.liminf (fun j ↦ ENNReal.ofReal ((u (j + N) x) ^ r)) atTop) =ᵐ[dV]
        fun x ↦ ENNReal.ofReal ((w x) ^ r) := by
      filter_upwards [hu_ae] with x hx
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((hx.comp (tendsto_add_atTop_nat N)).rpow_const (Or.inl (hw_pos x).ne'))).liminf_eq
    rw [lintegral_congr_ae hlhs_ae] at hfatou
    have hw_int : Integrable (fun x ↦ (w x) ^ r) dV :=
      (w.contMDiff.continuous.rpow_const
        (fun x ↦ Or.inl (hw_pos x).ne')).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have huk_int (j : ℕ) : Integrable (fun x ↦ (u (j + N) x) ^ r) dV :=
      ((u (j + N)).contMDiff.continuous.rpow_const
        (fun x ↦ Or.inl (hu_pos (j + N) x).ne')).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hlim_seq : Tendsto (fun j ↦ ENNReal.ofReal (V ^ (1 - r / p (j + N)))) atTop
        (𝓝 (ENNReal.ofReal (V ^ (1 - r / pₙ)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.rpow
        (tendsto_const_nhds.sub (tendsto_const_nhds.div
          (hp_lim.comp (tendsto_add_atTop_nat N)) hpₙ0.ne')) (Or.inl hV_pos.ne'))
    have hliminf_le : Filter.liminf (fun j ↦ ∫⁻ x, ENNReal.ofReal ((u (j + N) x) ^ r) ∂dV) atTop ≤
        ENNReal.ofReal (V ^ (1 - r / pₙ)) := by
      refine (Filter.liminf_le_liminf (f := atTop) (Eventually.of_forall fun j ↦ ?_)
        (by isBoundedDefault) (by isBoundedDefault)).trans_eq hlim_seq.liminf_eq
      rw [← ofReal_integral_eq_lintegral_ofReal (huk_int j)
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hu_pos (j + N) x).le _)]
      exact ENNReal.ofReal_le_ofReal (htail j)
    rw [← ofReal_integral_eq_lintegral_ofReal hw_int
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hw_pos x).le _)] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hV_pos.le _)).mp (hfatou.trans hliminf_le)
  let r : ℕ → ℝ := fun m ↦ pₙ - (pₙ - 2) / (m + 2 : ℝ)
  have hr2 (m : ℕ) : 2 < r m := by
    have hm1 : (1 : ℝ) < (m + 2 : ℝ) := by exact_mod_cast (by omega : 1 < m + 2)
    have hdiv : (pₙ - 2) / (m + 2 : ℝ) < pₙ - 2 := div_lt_self (by linarith) hm1
    dsimp only [r]; linarith
  have hrp (m : ℕ) : r m < pₙ := by
    have hpos : 0 < (pₙ - 2) / (m + 2 : ℝ) := div_pos (by linarith) (by positivity)
    dsimp only [r]; linarith
  have hr_lim : Tendsto r atTop (𝓝 pₙ) := by
    have h0 : Tendsto (fun m : ℕ ↦ (pₙ - 2) / (m + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have hw_cont : Continuous (w : M → ℝ) := w.contMDiff.continuous
  obtain ⟨xM, -, hxM⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hw_cont.continuousOn
  set Bw : ℝ := max (w xM) 1
  have hint_lim : Tendsto (fun m ↦ ∫ x, (w x) ^ r m ∂dV) atTop (𝓝 (∫ x, (w x) ^ pₙ ∂dV)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Bw ^ pₙ)
      (fun m ↦ (hw_cont.rpow_const (fun x ↦ Or.inl (hw_pos x).ne')).aestronglyMeasurable)
      (integrableOn_univ.mp (continuousOn_const.integrableOn_compact isCompact_univ))
      (fun m ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.rpow hr_lim (Or.inl (hw_pos x).ne'))
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hw_pos x).le _)]
    exact (Real.rpow_le_rpow (hw_pos x).le ((hxM (mem_univ x)).trans (le_max_left _ _))
      (by linarith [hr2 m])).trans (Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) (hrp m).le)
  have hV_lim : Tendsto (fun m ↦ V ^ (1 - r m / pₙ)) atTop (𝓝 1) := by
    have hexp : Tendsto (fun m ↦ 1 - r m / pₙ) atTop (𝓝 0) := by
      simpa only [div_self hpₙ0.ne', sub_self] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (hr_lim.div_const pₙ)
    simpa only [Real.rpow_zero] using tendsto_const_nhds.rpow hexp (Or.inl hV_pos.ne')
  exact le_of_tendsto_of_tendsto hint_lim hV_lim
    (Eventually.of_forall fun m ↦ hr_bd (r m) (hr2 m) (hrp m))

private lemma nonvanishing_of_lt_sphereYamabeConstant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [Nonempty M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 < finrank ℝ E) {Y lam : ℝ} (hlam_le : lam ≤ Y)
    (hlt : Y < sphereYamabeConstant (finrank ℝ E))
    {p : ℕ → ℝ} (hp2 : ∀ j, 2 < p j) (hppn : ∀ j, p j ≤ criticalExponent (finrank ℝ E))
    (hp_lim : Tendsto p atTop (𝓝 (criticalExponent (finrank ℝ E))))
    {v : ℕ → SobolevH1 I M} {μ : ℕ → ℝ}
    (hv_norm : ∀ j, ∫ x, |SobolevH1.toLp (v j) x| ^ p j ∂riemannianVolume I M = 1)
    (hv_E : ∀ j, conformalEnergy I (v j) = μ j) (hμ_lim : Tendsto μ atTop (𝓝 lam))
    {u_lim : SobolevH1 I M}
    (hL2 : Tendsto (fun j ↦ SobolevH1.toLp (v j)) atTop (𝓝 (SobolevH1.toLp u_lim))) :
    u_lim ≠ 0 := by
  set dV := riemannianVolume I M
  set pₙ := criticalExponent (finrank ℝ E)
  set aₙ := conformalCoefficient (finrank ℝ E)
  set Y_S := sphereYamabeConstant (finrank ℝ E)
  set V := riemannianTotalVolume I M
  have hpₙ2 : 2 < pₙ := two_lt_criticalExponent hn
  have hpₙ0 : 0 < pₙ := by linarith
  have hYS_pos : 0 < Y_S := sphereYamabeConstant_pos (by omega)
  have hV_pos : 0 < V := riemannianTotalVolume_pos
  intro hu0
  have hL2_int_zero : Tendsto (fun j ↦ ∫ x, (SobolevH1.toLp (v j) x) ^ 2 ∂dV) atTop (𝓝 0) := by
    have h0 : SobolevH1.toLp u_lim = 0 := by rw [hu0, map_zero]
    rw [h0] at hL2; simp_rw [integral_Lp_sq_eq_norm_sq]
    simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      hL2.norm.pow 2
  let ε : ℝ := if Y ≤ 0 then 1 else (Y_S - Y) / (2 * Y)
  have hε_pos : 0 < ε := by
    dsimp only [ε]; split_ifs with hY
    · exact one_pos
    · exact div_pos (by linarith) (by linarith [lt_of_not_ge hY])
  have hε_lt : (1 + ε) * Y < Y_S := by
    dsimp only [ε]; split_ifs with hY
    · linarith
    · have hY_pos := lt_of_not_ge hY
      rw [show (1 + (Y_S - Y) / (2 * Y)) * Y = (Y_S + Y) / 2 by field_simp [hY_pos.ne']; ring]
      linarith
  obtain ⟨C_aub, -, hC_aub⟩ := exists_aubin_sobolev_sobolevH1 (I := I) (M := M) hn hε_pos
  have hSob_lb (j : ℕ) : V ^ (2 / pₙ - 2 / p j) ≤
      (∫ x, |SobolevH1.toLp (v j) x| ^ pₙ ∂dV) ^ (2 / pₙ) := by
    set qj := p j
    have hqj0 : 0 < qj := by linarith [hp2 j]
    have hqjp : qj ≤ pₙ := hppn j
    have hmono := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := dV)
      (f := (SobolevH1.toLp (v j) : M → ℝ)) (ENNReal.ofReal_le_ofReal hqjp)
      (Lp.aestronglyMeasurable _)
    rw [ENNReal.toReal_ofReal hqj0.le, ENNReal.toReal_ofReal hpₙ0.le] at hmono
    have hmem_qj := memLp_of_le_criticalExponent hn (by linarith [hp2 j]) hqjp (v j)
    have hmem_pn := memLp_criticalExponent_of_sobolevH1 hn (v j)
    have hexp_nn : 0 ≤ 1 / qj - 1 / pₙ := sub_nonneg.mpr (one_div_le_one_div_of_le hqj0 hqjp)
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hmem_pn.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hexp_nn (measure_ne_top dV univ))) hmono
    rw [ENNReal.toReal_mul, ← ofReal_riemannianTotalVolume (I := I) (M := M),
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal riemannianTotalVolume_nonneg,
      eLpNorm_toReal_eq_rpow_integral hqj0 hmem_qj,
      eLpNorm_toReal_eq_rpow_integral hpₙ0 hmem_pn, hv_norm j, Real.one_rpow] at htoReal
    have hsq := pow_le_pow_left₀ zero_le_one htoReal 2
    have hnn : 0 ≤ ∫ x, |SobolevH1.toLp (v j) x| ^ pₙ ∂dV :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hr1 : ((∫ x, |SobolevH1.toLp (v j) x| ^ pₙ ∂dV) ^ (1 / pₙ)) ^ 2 =
        (∫ x, |SobolevH1.toLp (v j) x| ^ pₙ ∂dV) ^ (2 / pₙ) := by
      rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hnn]; congr 1; push_cast; ring
    have hr2 : (V ^ (1 / qj - 1 / pₙ)) ^ 2 = V ^ (2 / qj - 2 / pₙ) := by
      rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul riemannianTotalVolume_nonneg]
      congr 1; push_cast; ring
    rw [one_pow, mul_pow, hr1, hr2, ← mul_inv_le_iff₀ (Real.rpow_pos_of_pos hV_pos _), one_mul,
      ← Real.rpow_neg hV_pos.le, neg_sub] at hsq
    exact hsq
  have hlhs_lim : Tendsto (fun j ↦ Y_S * V ^ (2 / pₙ - 2 / p j)) atTop (𝓝 Y_S) := by
    have hexp : Tendsto (fun j ↦ 2 / pₙ - 2 / p j) atTop (𝓝 0) := by
      have hsub : Tendsto (fun j ↦ 2 / pₙ - 2 / p j) atTop (𝓝 (2 / pₙ - 2 / pₙ)) :=
        (tendsto_const_nhds (x := 2 / pₙ)).sub
          ((tendsto_const_nhds (x := (2 : ℝ))).div hp_lim hpₙ0.ne')
      rwa [sub_self] at hsub
    simpa only [Real.rpow_zero, mul_one] using
      tendsto_const_nhds.mul (tendsto_const_nhds.rpow hexp (Or.inl hV_pos.ne'))
  have hR_lim : Tendsto (fun j ↦ ∫ x, (leviCivitaConnection I M).scalarCurvature x *
      (SobolevH1.toLp (v j) x) ^ 2 ∂dV) atTop (𝓝 0) := by
    have hz : ∫ x, (leviCivitaConnection I M).scalarCurvature x *
        (SobolevH1.toLp u_lim x * SobolevH1.toLp u_lim x) ∂riemannianVolume I M = 0 := by
      rw [hu0, map_zero]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (riemannianVolume I M)] with x hx
      rw [hx, Pi.zero_apply, zero_mul, mul_zero]
    have ht := tendsto_integral_scalarCurvature_mul_both' hL2 hL2
    rw [hz] at ht
    simpa only [sq] using ht
  have hD_lim : Tendsto (fun j ↦ aₙ * SobolevH1.dirichletForm (v j) (v j)) atTop (𝓝 lam) := by
    have heq (j : ℕ) : aₙ * SobolevH1.dirichletForm (v j) (v j) = μ j - ∫ x,
        (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp (v j) x) ^ 2 ∂dV := by
      have hE := hv_E j; rw [conformalEnergy_def] at hE; change aₙ * _ = _; linarith
    simpa only [heq, sub_zero] using hμ_lim.sub hR_lim
  have hrhs_lim : Tendsto (fun j ↦ (1 + ε) * (aₙ * SobolevH1.dirichletForm (v j) (v j)) +
      C_aub * ∫ x, (SobolevH1.toLp (v j) x) ^ 2 ∂dV) atTop (𝓝 ((1 + ε) * lam)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.mul hD_lim).add (tendsto_const_nhds.mul hL2_int_zero)
  have hle_j (j : ℕ) : Y_S * V ^ (2 / pₙ - 2 / p j) ≤ (1 + ε) * (aₙ *
      SobolevH1.dirichletForm (v j) (v j)) + C_aub * ∫ x, (SobolevH1.toLp (v j) x) ^ 2 ∂dV := by
    have h1 := (mul_le_mul_of_nonneg_left (hSob_lb j) hYS_pos.le).trans (hC_aub (v j))
    linarith [h1]
  have hcontra := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hle_j)
  have hmul : (1 + ε) * lam ≤ (1 + ε) * Y := mul_le_mul_of_nonneg_left hlam_le (by linarith)
  linarith

private lemma identify_yamabe_limit_value
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 < finrank ℝ E) {lam : ℝ} (hlam_le : lam ≤ yamabeInvariant I M)
    {v : ℕ → SobolevH1 I M} {μ : ℕ → ℝ} {u_lim : SobolevH1 I M}
    (hv_E : ∀ j, conformalEnergy I (v j) = μ j) (hμ_lim : Tendsto μ atTop (𝓝 lam))
    (hweak : Tendsto (fun j ↦ toWeakSpace ℝ (SobolevH1 I M) (v j)) atTop
      (𝓝 (toWeakSpace ℝ (SobolevH1 I M) u_lim)))
    (hL2 : Tendsto (fun j ↦ SobolevH1.toLp (v j)) atTop (𝓝 (SobolevH1.toLp u_lim)))
    {w : C^∞⟮I, M; ℝ⟯} (hw_eq : SobolevH1.ofSmooth w = u_lim) (hw_pos : ∀ x : M, 0 < w x)
    (hw_pde : ∀ x : M, conformalLaplacian I w x =
      lam * (w x) ^ (criticalExponent (finrank ℝ E) - 1))
    (hw_norm_le : ∫ x, (w x) ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M ≤ 1) :
    lam = yamabeInvariant I M ∧ yamabeQuotient I w = yamabeInvariant I M := by
  set dV := riemannianVolume I M
  let _ : dV.IsOpenPosMeasure := TauCeti.isOpenPosMeasure_riemannianVolume
  set pₙ := criticalExponent (finrank ℝ E)
  set aₙ := conformalCoefficient (finrank ℝ E)
  set Y := yamabeInvariant I M
  have hpₙ2 : 2 < pₙ := two_lt_criticalExponent hn
  have hpₙ0 : 0 < pₙ := by linarith
  have haₙ : 0 < aₙ := conformalCoefficient_pos hn
  have hw_norm_pos : 0 < ∫ x, (w x) ^ pₙ ∂dV := by
    have h1 : 0 < ∫ x, |w x| ^ pₙ ∂dV := TauCeti.integral_abs_rpow_pos w.contMDiff.continuous
      (fun h ↦ (hw_pos (Classical.arbitrary M)).ne' (congrFun h _)) hpₙ0
    have heq : ∫ x, (w x) ^ pₙ ∂dV = ∫ x, |w x| ^ pₙ ∂dV :=
      integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [abs_of_pos (hw_pos x)])
    rwa [heq]
  have hw_E_eq : conformalEnergy I u_lim = lam * ∫ x, (w x) ^ pₙ ∂dV := by
    rw [← hw_eq, conformalEnergy_ofSmooth_eq_integral_mul_conformalLaplacian, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [hw_pde x, ← mul_assoc, mul_comm (w x) lam, mul_assoc]
    congr 1; conv_lhs => arg 1; rw [← Real.rpow_one (w x)]
    rw [← Real.rpow_add (hw_pos x), add_sub_cancel]
  have hw_Q_eq : yamabeQuotient I w = lam * (∫ x, (w x) ^ pₙ ∂dV) ^ (1 - 2 / pₙ) := by
    rw [← subcriticalYamabeQuotient_ofSmooth_critical, subcriticalYamabeQuotient_def, hw_eq,
      hw_E_eq]
    have heq : ∫ x, |SobolevH1.toLp (SobolevH1.ofSmooth w) x| ^ pₙ ∂dV =
        ∫ x, (w x) ^ pₙ ∂dV := by
      refine integral_congr_ae ?_
      filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq w] with x hx
      rw [hx, abs_of_pos (hw_pos x)]
    rw [← hw_eq, heq, mul_div_assoc]
    congr 1; conv_lhs => arg 1; rw [← Real.rpow_one (∫ x, (w x) ^ pₙ ∂dV)]
    rw [← Real.rpow_sub hw_norm_pos]
  have hY_le_Q : Y ≤ yamabeQuotient I w := yamabeInvariant_le_yamabeQuotient hn
    (w.contMDiff.of_le (by simp)) (fun h ↦ (hw_pos (Classical.arbitrary M)).ne' (congrFun h _))
  have hnorm_eq_of_neg (hneg : lam < 0) : ∫ x, (w x) ^ pₙ ∂dV = 1 := by
    have hD_lim : Tendsto (fun j ↦ aₙ * SobolevH1.dirichletForm (v j) (v j)) atTop (𝓝 (lam -
        ∫ x, (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp u_lim x) ^ 2 ∂dV)) := by
      have heq (j : ℕ) : aₙ * SobolevH1.dirichletForm (v j) (v j) = μ j - ∫ x,
          (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp (v j) x) ^ 2 ∂dV := by
        have hE := hv_E j; rw [conformalEnergy_def] at hE; change aₙ * _ = _; linarith
      simp_rw [heq]
      exact hμ_lim.sub (by simpa only [sq] using tendsto_integral_scalarCurvature_mul_both' hL2 hL2)
    have hD_cross : Tendsto (fun j ↦ SobolevH1.dirichletForm u_lim (v j)) atTop
        (𝓝 (SobolevH1.dirichletForm u_lim u_lim)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak) (SobolevH1.dirichletForm u_lim)
    have hD_diff_lim : Tendsto (fun j ↦ aₙ * SobolevH1.dirichletForm (v j - u_lim) (v j - u_lim))
        atTop (𝓝 (lam - conformalEnergy I u_lim)) := by
      have hexpand (j : ℕ) : aₙ * SobolevH1.dirichletForm (v j - u_lim) (v j - u_lim) =
          aₙ * SobolevH1.dirichletForm (v j) (v j) - 2 * aₙ * SobolevH1.dirichletForm u_lim (v j) +
            aₙ * SobolevH1.dirichletForm u_lim u_lim := by
        simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, SobolevH1.dirichletForm_comm (v j) u_lim]
        ring
      simp_rw [hexpand]
      have hlim_eq : (lam - ∫ x, (leviCivitaConnection I M).scalarCurvature x *
            (SobolevH1.toLp u_lim x) ^ 2 ∂dV) - 2 * aₙ * SobolevH1.dirichletForm u_lim u_lim +
          aₙ * SobolevH1.dirichletForm u_lim u_lim = lam - conformalEnergy I u_lim := by
        rw [conformalEnergy_def]; change _ = lam - (aₙ * _ + _); ring
      rw [← hlim_eq]; exact (hD_lim.sub (tendsto_const_nhds.mul hD_cross)).add tendsto_const_nhds
    have hnonneg : 0 ≤ lam - conformalEnergy I u_lim := ge_of_tendsto hD_diff_lim
      (Eventually.of_forall fun j ↦ mul_nonneg haₙ.le (SobolevH1.dirichletForm_self_nonneg _))
    rw [hw_E_eq] at hnonneg
    have h1_le : 1 - ∫ x, (w x) ^ pₙ ∂dV ≤ 0 :=
      nonpos_of_mul_nonneg_right (by linarith : 0 ≤ lam * (1 - ∫ x, (w x) ^ pₙ ∂dV)) hneg
    linarith
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · have hQ : yamabeQuotient I w = lam := by
      rw [hw_Q_eq, hnorm_eq_of_neg hneg, Real.one_rpow, mul_one]
    have hlam : lam = Y := le_antisymm hlam_le (hQ ▸ hY_le_Q)
    exact ⟨hlam, hQ.trans hlam⟩
  · have hQ : yamabeQuotient I w = 0 := by rw [hw_Q_eq, zero_mul]
    exact ⟨le_antisymm hlam_le (hQ ▸ hY_le_Q), hQ.trans (le_antisymm hlam_le (hQ ▸ hY_le_Q))⟩
  · have hQ_le_lam : yamabeQuotient I w ≤ lam := by
      rw [hw_Q_eq]
      exact mul_le_of_le_one_right hpos.le (Real.rpow_le_one hw_norm_pos.le hw_norm_le
        (sub_pos.mpr ((div_lt_one hpₙ0).mpr hpₙ2)).le)
    exact ⟨le_antisymm hlam_le (hY_le_Q.trans hQ_le_lam),
      le_antisymm (hQ_le_lam.trans hlam_le) hY_le_Q⟩

end Helpers

/-! ### Section 3: Strict-Inequality Compactness and Constant Scalar Curvature -/

section Compactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- **Trudinger–Aubin strict-inequality compactness theorem (Aubin's Yamabe theorem).**
On a compact connected smooth boundaryless Riemannian manifold `(M, g)` of dimension
`n = finrank ℝ E > 2` satisfying `yamabeInvariant I M < sphereYamabeConstant n`, there exists
an everywhere-positive smooth function `u ∈ C^∞(M)` achieving the Yamabe invariant and solving
the critical Yamabe PDE `L_g u = yamabeInvariant I M * u^{pₙ - 1}`. -/
theorem exists_smooth_pos_yamabe_minimizer_of_lt_sphereYamabeConstant
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 < finrank ℝ E)
    (hlt : yamabeInvariant I M < sphereYamabeConstant (finrank ℝ E)) :
    ∃ u : C^∞⟮I, M; ℝ⟯,
      (∀ x : M, 0 < u x) ∧
      yamabeQuotient I u = yamabeInvariant I M ∧
      ∀ x : M, conformalLaplacian I u x =
        yamabeInvariant I M * (u x) ^ (criticalExponent (finrank ℝ E) - 1) := by
  set dV := riemannianVolume I M
  set pₙ := criticalExponent (finrank ℝ E)
  set aₙ := conformalCoefficient (finrank ℝ E)
  set Y := yamabeInvariant I M
  set V := riemannianTotalVolume I M
  have hpₙ2 : 2 < pₙ := two_lt_criticalExponent hn
  have hpₙ0 : 0 < pₙ := by linarith
  have haₙ : 0 < aₙ := conformalCoefficient_pos hn
  let p : ℕ → ℝ := fun k ↦ pₙ - (pₙ - 2) / (k + 2 : ℝ)
  have hp2 (k : ℕ) : 2 < p k := by
    have hk1 : (1 : ℝ) < (k + 2 : ℝ) := by exact_mod_cast (by omega : 1 < k + 2)
    have hdiv : (pₙ - 2) / (k + 2 : ℝ) < pₙ - 2 := div_lt_self (by linarith) hk1
    dsimp only [p]; linarith
  have hppn (k : ℕ) : p k < pₙ := by
    have hpos : 0 < (pₙ - 2) / (k + 2 : ℝ) := div_pos (by linarith) (by positivity)
    dsimp only [p]; linarith
  have hp_lim : Tendsto p atTop (𝓝 pₙ) := by
    have h0 : Tendsto (fun k : ℕ ↦ (pₙ - 2) / (k + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  choose u hu_pos hu_norm hu_E _ hu_pde using fun k : ℕ ↦
    exists_smooth_pos_subcritical_yamabe_minimizer (I := I) (M := M) hn (hp2 k) (hppn k)
  let μ : ℕ → ℝ := fun k ↦ subcriticalYamabeInf I M (p k)
  let v : ℕ → SobolevH1 I M := fun k ↦ SobolevH1.ofSmooth (u k)
  obtain ⟨R₀, hR₀_nn, hR₀⟩ := exists_bound_abs_scalarCurvature' (I := I) (M := M)
  have hμ_hi : ∃ M_hi : ℝ, ∀ k : ℕ, μ k ≤ M_hi := by
    obtain ⟨p₀, _, hp₀_hi, hp₀⟩ := eventually_subcriticalYamabeInf_lt (I := I) (M := M) hn one_pos
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hp_lim.eventually (Ioi_mem_nhds hp₀_hi))
    let S_fin : Finset ℝ := (Finset.range (N₀ + 1)).image μ
    have hS_ne : S_fin.Nonempty :=
      ⟨μ 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
    refine ⟨max (Y + 1) (S_fin.max' hS_ne), fun k ↦ ?_⟩
    by_cases hk : k < N₀ + 1
    · exact (Finset.le_max' S_fin (μ k)
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)).trans (le_max_right _ _)
    · exact (hp₀ (p k) (hN₀ k (by omega)) (hppn k)).le.trans (le_max_left _ _)
  obtain ⟨M_hi, hM_hi⟩ := hμ_hi
  have hμ_lo (k : ℕ) : -R₀ * max V 1 ≤ μ k := by
    have hV_pow : V ^ (1 - 2 / p k) ≤ max V 1 :=
      rpow_le_max_one riemannianTotalVolume_nonneg
        (sub_nonneg.mpr ((div_le_one (by linarith [hp2 k])).mpr (hp2 k).le))
        (sub_le_self _ (div_nonneg zero_le_two (by linarith [hp2 k])))
    exact (show -R₀ * max V 1 ≤ -R₀ * V ^ (1 - 2 / p k) by nlinarith).trans
      (neg_mul_rpow_le_subcriticalYamabeInf (I := I) (M := M) hn (hp2 k) (hppn k).le hR₀_nn hR₀)
  have hv_norm_eq (k : ℕ) : ∫ x, |SobolevH1.toLp (v k) x| ^ p k ∂dV = 1 := by
    rw [← hu_norm k]
    refine integral_congr_ae ?_
    filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq (u k)] with x hx; rw [hx, abs_of_pos (hu_pos k x)]
  have hv_L2_le (k : ℕ) : ‖SobolevH1.toLp (v k)‖ ^ 2 ≤ max V 1 := by
    rw [← integral_Lp_sq_eq_norm_sq]
    exact (integral_sq_le_of_integral_rpow_eq_one hn (hp2 k) (hppn k).le (hv_norm_eq k)).trans
      (rpow_le_max_one riemannianTotalVolume_nonneg
        (sub_nonneg.mpr ((div_le_one (by linarith [hp2 k])).mpr (hp2 k).le))
        (sub_le_self _ (div_nonneg zero_le_two (by linarith [hp2 k]))))
  have hv_bdd : ∃ B_H1 : ℝ, ∀ k : ℕ, ‖v k‖ ≤ B_H1 := by
    refine ⟨Real.sqrt (max ((M_hi + R₀ * max V 1) / aₙ + max V 1) 0), fun k ↦
      Real.le_sqrt_of_sq_le ?_⟩
    rw [SobolevH1.norm_sq_eq_dirichletForm_add]
    have hR_int : Integrable (fun x ↦ (leviCivitaConnection I M).scalarCurvature x *
        (SobolevH1.toLp (v k) x) ^ 2) dV := by
      simpa only [sq] using
        integrable_scalarCurvature_mul' (SobolevH1.toLp (v k)) (SobolevH1.toLp (v k))
    have hR_lb : -R₀ * max V 1 ≤ ∫ x, (leviCivitaConnection I M).scalarCurvature x *
        (SobolevH1.toLp (v k) x) ^ 2 ∂dV := by
      have h1 : -R₀ * ∫ x, (SobolevH1.toLp (v k) x) ^ 2 ∂dV ≤
          ∫ x, (leviCivitaConnection I M).scalarCurvature x * (SobolevH1.toLp (v k) x) ^ 2 ∂dV := by
        rw [← integral_const_mul]
        refine integral_mono ((Lp.memLp _).integrable_sq.const_mul _) hR_int fun x ↦
          mul_le_mul_of_nonneg_right (abs_le.mp (hR₀ x)).1 (sq_nonneg _)
      have h2 := integral_Lp_sq_eq_norm_sq (SobolevH1.toLp (v k)) ▸ hv_L2_le k
      nlinarith
    have hD_ub : SobolevH1.dirichletForm (v k) (v k) ≤ (M_hi + R₀ * max V 1) / aₙ := by
      rw [le_div_iff₀' haₙ]; have hE := hu_E k; rw [conformalEnergy_def] at hE; linarith [hM_hi k]
    exact (add_le_add hD_ub (hv_L2_le k)).trans (le_max_left _ _)
  obtain ⟨B_H1, hB_H1⟩ := hv_bdd
  obtain ⟨lam, -, ψ, hψ_mono, hμ_lim⟩ :=
    isCompact_Icc.tendsto_subseq (x := μ) fun k ↦ ⟨hμ_lo k, hM_hi k⟩
  have hlam_le_Y : lam ≤ Y := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨p₀, _, hp₀_hi, hp₀⟩ := eventually_subcriticalYamabeInf_lt (I := I) (M := M) hn hδ
    have hev : ∀ᶠ j in atTop, μ (ψ j) < Y + δ := by
      filter_upwards [(hp_lim.comp hψ_mono.tendsto_atTop).eventually (Ioi_mem_nhds hp₀_hi)]
        with j hj
      exact hp₀ (p (ψ j)) hj (hppn (ψ j))
    exact le_of_tendsto hμ_lim (hev.mono fun _ h ↦ h.le)
  obtain ⟨u_lim, φ, hφ_mono, hweak, hL2, hae_lp⟩ :=
    SobolevH1.exists_subseq_tendsto_weak_and_toLp_of_bounded (I := I) (M := M)
      (u := fun j ↦ v (ψ j)) fun j ↦ hB_H1 (ψ j)
  let sub : ℕ → ℕ := fun j ↦ ψ (φ j)
  have hμ_sub : Tendsto (fun j ↦ μ (sub j)) atTop (𝓝 lam) :=
    hμ_lim.comp hφ_mono.tendsto_atTop
  have hp_sub : Tendsto (fun j ↦ p (sub j)) atTop (𝓝 pₙ) :=
    hp_lim.comp (hψ_mono.comp hφ_mono).tendsto_atTop
  have hae_u : ∀ᵐ x ∂dV, Tendsto (fun j ↦ u (sub j) x) atTop (𝓝 (SobolevH1.toLp u_lim x)) := by
    have hall : ∀ᵐ x ∂dV, ∀ j, (SobolevH1.toLp (v (sub j)) x) = u (sub j) x :=
      ae_all_iff.2 fun j ↦ SobolevH1.toLp_ofSmooth_ae_eq (u (sub j))
    filter_upwards [hae_lp, hall] with x hx heq
    dsimp only [sub] at heq ⊢; simpa only [heq] using hx
  have hu_lim_nn : 0 ≤ᵐ[dV] SobolevH1.toLp u_lim :=
    hae_u.mono fun x hx ↦ ge_of_tendsto hx (Eventually.of_forall fun j ↦ (hu_pos (sub j) x).le)
  have hu_lim_ne : u_lim ≠ 0 :=
    nonvanishing_of_lt_sphereYamabeConstant hn hlam_le_Y hlt (fun j ↦ hp2 (sub j))
      (fun j ↦ (hppn (sub j)).le) hp_sub (fun j ↦ hv_norm_eq (sub j)) (fun j ↦ hu_E (sub j))
      hμ_sub hL2
  obtain ⟨CS, hCS_pos, hCS⟩ := exists_critical_sobolev_bound_sobolevH1 (I := I) (M := M) hn
  have hu_pn_bd : ∃ B_pn : ℝ, ∀ j : ℕ, ∫ x, (u (sub j) x) ^ pₙ ∂dV ≤ B_pn := by
    refine ⟨(CS * B_H1 ^ 2) ^ (pₙ / 2), fun j ↦ ?_⟩
    have h1 := (hCS (v (sub j))).2
    rw [integral_Lp_sq_eq_norm_sq, add_comm, ← SobolevH1.norm_sq_eq_dirichletForm_add] at h1
    have h3 : (∫ x, |SobolevH1.toLp (v (sub j)) x| ^ pₙ ∂dV) ^ (2 / pₙ) ≤ CS * B_H1 ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hB_H1 (sub j)) 2) hCS_pos.le)
    have hnn : 0 ≤ ∫ x, |SobolevH1.toLp (v (sub j)) x| ^ pₙ ∂dV :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h3 (by positivity : 0 ≤ pₙ / 2)
    rw [← Real.rpow_mul hnn, show (2 / pₙ) * (pₙ / 2) = 1 by field_simp [hpₙ0.ne'],
      Real.rpow_one] at hpow
    have heq : ∫ x, (u (sub j) x) ^ pₙ ∂dV = ∫ x, |SobolevH1.toLp (v (sub j)) x| ^ pₙ ∂dV := by
      refine integral_congr_ae ?_
      filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq (u (sub j))] with x hx
      rw [hx, abs_of_pos (hu_pos (sub j) x)]
    rwa [heq]
  obtain ⟨B_pn, hB_pn⟩ := hu_pn_bd
  have hPDE_smooth (ψ : C^∞⟮I, M; ℝ⟯) :
      aₙ * SobolevH1.dirichletForm u_lim (SobolevH1.ofSmooth ψ) +
          ∫ x, (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp u_lim x *
            SobolevH1.toLp (SobolevH1.ofSmooth ψ) x ∂dV =
        lam * ∫ x, (SobolevH1.toLp u_lim x) ^ (pₙ - 1) *
          SobolevH1.toLp (SobolevH1.ofSmooth ψ) x ∂dV := by
    have hD_lim : Tendsto (fun j ↦ SobolevH1.dirichletForm (v (sub j)) (SobolevH1.ofSmooth ψ))
        atTop (𝓝 (SobolevH1.dirichletForm u_lim (SobolevH1.ofSmooth ψ))) := by
      simp_rw [fun w : SobolevH1 I M ↦ SobolevH1.dirichletForm_comm w (SobolevH1.ofSmooth ψ)]
      exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak)
        (SobolevH1.dirichletForm (SobolevH1.ofSmooth ψ))
    have hR_lim : Tendsto (fun j ↦ ∫ x, (leviCivitaConnection I M).scalarCurvature x *
          SobolevH1.toLp (v (sub j)) x * SobolevH1.toLp (SobolevH1.ofSmooth ψ) x ∂dV) atTop
        (𝓝 (∫ x, (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp u_lim x *
          SobolevH1.toLp (SobolevH1.ofSmooth ψ) x ∂dV)) := by
      simpa only [mul_assoc] using tendsto_integral_scalarCurvature_mul_both' hL2
        (tendsto_const_nhds (x := SobolevH1.toLp (SobolevH1.ofSmooth ψ)))
    have hrhs_lim : Tendsto (fun j ↦ μ (sub j) * ∫ x, (u (sub j) x) ^ (p (sub j) - 1) * ψ x ∂dV)
        atTop (𝓝 (lam * ∫ x, (SobolevH1.toLp u_lim x) ^ (pₙ - 1) *
          SobolevH1.toLp (SobolevH1.ofSmooth ψ) x ∂dV)) := by
      have hint_lim := tendsto_integral_rpow_sub_one_mul_smooth (I := I) (M := M) hn
        (fun j ↦ hp2 (sub j)) (fun j ↦ hppn (sub j)) hp_sub (fun j ↦ hu_pos (sub j))
        (fun j ↦ hB_pn j) hae_u hu_lim_nn ψ
      have heq_rhs : ∫ x, (SobolevH1.toLp u_lim x) ^ (pₙ - 1) * ψ x ∂dV =
          ∫ x, (SobolevH1.toLp u_lim x) ^ (pₙ - 1) *
            SobolevH1.toLp (SobolevH1.ofSmooth ψ) x ∂dV := by
        refine integral_congr_ae ?_
        filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq ψ] with x hx; rw [hx]
      rw [← heq_rhs]; exact hμ_sub.mul hint_lim
    have heq_j (j : ℕ) :
        aₙ * SobolevH1.dirichletForm (v (sub j)) (SobolevH1.ofSmooth ψ) +
            ∫ x, (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp (v (sub j)) x *
              SobolevH1.toLp (SobolevH1.ofSmooth ψ) x ∂dV =
          μ (sub j) * ∫ x, (u (sub j) x) ^ (p (sub j) - 1) * ψ x ∂dV := by
      have h_ibp := integral_mul_conformalLaplacian (I := I) (ψ.contMDiff.of_le (by simp))
        (HasCompactSupport.of_compactSpace _) ((u (sub j)).contMDiff.of_le (by simp))
      have h_pde_int : ∫ x, ψ x * conformalLaplacian I (u (sub j)) x ∂dV =
          μ (sub j) * ∫ x, (u (sub j) x) ^ (p (sub j) - 1) * ψ x ∂dV := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only; rw [hu_pde (sub j) x]; ring
      have hD_eq : SobolevH1.dirichletForm (v (sub j)) (SobolevH1.ofSmooth ψ) =
          ∫ x, inner ℝ (mgradient I (ψ : M → ℝ) x) (mgradient I (u (sub j) : M → ℝ) x) ∂dV := by
        rw [SobolevH1.dirichletForm_comm, SobolevH1.dirichletForm_ofSmooth]
      have hR_eq : ∫ x, (leviCivitaConnection I M).scalarCurvature x *
            SobolevH1.toLp (v (sub j)) x * SobolevH1.toLp (SobolevH1.ofSmooth ψ) x ∂dV =
          ∫ x, (leviCivitaConnection I M).scalarCurvature x * (ψ x * u (sub j) x) ∂dV := by
        refine integral_congr_ae ?_
        filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq (u (sub j)),
          SobolevH1.toLp_ofSmooth_ae_eq ψ] with x hxu hxψ; rw [hxu, hxψ]; ring
      rw [hD_eq, hR_eq, ← h_pde_int, h_ibp, ← integral_const_mul]
      have hcont_g : Continuous (fun x ↦ aₙ *
          inner ℝ (mgradient I (ψ : M → ℝ) x) (mgradient I (u (sub j) : M → ℝ) x)) :=
        continuous_const.mul (continuous_inner_mgradient (ψ.contMDiff.of_le (by simp))
          ((u (sub j)).contMDiff.of_le (by simp)))
      have hcont_R : Continuous (fun x ↦ (leviCivitaConnection I M).scalarCurvature x *
          (ψ x * u (sub j) x)) :=
        (continuous_scalarCurvature (leviCivitaConnection I M)).mul
          (ψ.contMDiff.continuous.mul (u (sub j)).contMDiff.continuous)
      rw [← integral_add
        (hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hcont_R.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hlhs_lim : Tendsto (fun j ↦ aₙ * SobolevH1.dirichletForm (v (sub j))
          (SobolevH1.ofSmooth ψ) +
          ∫ x, (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp (v (sub j)) x *
            SobolevH1.toLp (SobolevH1.ofSmooth ψ) x ∂dV) atTop
        (𝓝 (aₙ * SobolevH1.dirichletForm u_lim (SobolevH1.ofSmooth ψ) +
          ∫ x, (leviCivitaConnection I M).scalarCurvature x * SobolevH1.toLp u_lim x *
            SobolevH1.toLp (SobolevH1.ofSmooth ψ) x ∂dV)) :=
      (tendsto_const_nhds.mul hD_lim).add hR_lim
    exact tendsto_nhds_unique (hlhs_lim.congr fun j ↦ heq_j j) hrhs_lim
  have hPDE_all := weak_critical_pde_of_smooth_test hn hu_lim_nn hPDE_smooth
  have hSob : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 ≤ C₂ ∧
      ∀ w : SobolevH1 I M,
        MemLp (SobolevH1.toLp w) (ENNReal.ofReal pₙ) dV ∧
        C₁ * (∫ x, |SobolevH1.toLp w x| ^ pₙ ∂dV) ^ (2 / pₙ) ≤
          SobolevH1.dirichletForm w w + C₂ * ∫ x, (SobolevH1.toLp w x) ^ 2 ∂dV := by
    refine ⟨CS⁻¹, 1, inv_pos.2 hCS_pos, zero_le_one, fun w ↦ ?_⟩
    obtain ⟨hmem, hbd⟩ := hCS w
    refine ⟨hmem, ?_⟩
    rw [one_mul, inv_mul_le_iff₀ hCS_pos]; linarith
  obtain ⟨w, hw_eq, hw_pos, hw_pde⟩ :=
    exists_smooth_pos_of_weak_yamabe_subcritical_or_critical (I := I) (M := M) hn hpₙ2 le_rfl
      hu_lim_nn hu_lim_ne hSob hPDE_all
  have hw_ae_u : (fun x ↦ (w x : ℝ)) =ᵐ[dV] SobolevH1.toLp u_lim := by
    rw [← hw_eq]; exact (SobolevH1.toLp_ofSmooth_ae_eq w).symm
  have hae_w : ∀ᵐ x ∂dV, Tendsto (fun j ↦ u (sub j) x) atTop (𝓝 (w x)) := by
    filter_upwards [hae_u, hw_ae_u] with x hx hxw; rwa [hxw]
  have hw_norm_le : ∫ x, (w x) ^ pₙ ∂dV ≤ 1 :=
    integral_rpow_le_one_of_tendsto_ae hn hp_sub
      (fun j ↦ hu_pos (sub j)) (fun j ↦ hu_norm (sub j)) hw_pos hae_w
  obtain ⟨hlam_eq_Y, hw_Q_eq_Y⟩ := identify_yamabe_limit_value hn hlam_le_Y
    (fun j ↦ hu_E (sub j)) hμ_sub hweak hL2 hw_eq hw_pos hw_pde hw_norm_le
  refine ⟨w, hw_pos, hw_Q_eq_Y, fun x ↦ ?_⟩
  change conformalLaplacian I w x = yamabeInvariant I M * (w x) ^ (pₙ - 1)
  rw [← hlam_eq_Y]
  exact hw_pde x

/-- **Constant scalar curvature in a conformal class under Aubin's strict inequality.**
If `(M, g)` is a compact connected smooth boundaryless Riemannian manifold of dimension `n > 2`
with `yamabeInvariant I M < sphereYamabeConstant n`, then `g` admits a smooth positive conformal
rescaling of constant scalar curvature equal to `yamabeInvariant I M`. -/
theorem exists_rescale_const_scalarCurvature_of_yamabeInvariant_lt_sphereYamabeConstant
    (hn : 2 < finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hlt : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      yamabeInvariant I M < sphereYamabeConstant (finrank ℝ E)) :
    ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x : M, 0 < f x),
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = yamabeInvariant I M := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨u, hu_pos, -, hu_pde⟩ :=
    exists_smooth_pos_yamabe_minimizer_of_lt_sphereYamabeConstant (I := I) (M := M) hn hlt
  set q : ℝ := 4 / ((finrank ℝ E : ℝ) - 2)
  let f : M → ℝ := fun x ↦ (u x) ^ q
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := fun x ↦
    ((Real.contDiffAt_rpow_const_of_ne (hu_pos x).ne').contMDiffAt).comp x (u.contMDiff x)
  have hf_pos (x : M) : 0 < f x := Real.rpow_pos_of_pos (hu_pos x) _
  refine ⟨f, hf, hf_pos, fun x ↦ ?_⟩
  exact (scalarCurvature_rescale_eq_iff_conformalLaplacian_eq g (by omega) hu_pos
    (yamabeInvariant I M) x).mpr (hu_pde x)

/-- **Trudinger's theorem for nonpositive Yamabe invariant.**
Every compact connected smooth boundaryless Riemannian manifold `(M, g)` of dimension `n > 2` with
`yamabeInvariant I M ≤ 0` admits a smooth positive conformal rescaling of constant scalar curvature
equal to `yamabeInvariant I M`. -/
theorem exists_rescale_const_scalarCurvature_of_yamabeInvariant_nonpos
    (hn : 2 < finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hle : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      yamabeInvariant I M ≤ 0) :
    ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x : M, 0 < f x),
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      ∀ x : M, (g.rescale f hf hf_pos).scalarCurvature x = yamabeInvariant I M :=
  exists_rescale_const_scalarCurvature_of_yamabeInvariant_lt_sphereYamabeConstant hn g
    (hle.trans_lt (sphereYamabeConstant_pos (by omega)))

end Compactness

/-! ### Section 4: Non-degenerate Witness on the Flat 3-Torus -/

private example :
    ∃ (f : UnitAddTorus (Fin 3) → ℝ)
      (hf : ContMDiff (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) 𝓘(ℝ) ∞ f)
      (hf_pos : ∀ x : UnitAddTorus (Fin 3), 0 < f x),
      ∀ x : UnitAddTorus (Fin 3),
        ((UnitAddTorus.flatMetric 3).rescale f hf hf_pos).scalarCurvature x = 0 := by
  let _ : RiemannianBundle (fun x : UnitAddTorus (Fin 3) ↦
      TangentSpace (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) x) :=
    ⟨(UnitAddTorus.flatMetric 3).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (Fin 3 → ℝ) (fun x : UnitAddTorus (Fin 3) ↦
      TangentSpace (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) (n := ∞)
  have hzero : yamabeInvariant (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
      (UnitAddTorus (Fin 3)) = 0 := by
    refine yamabeInvariant_eq_zero_of_scalarCurvature_eq_zero (by simp) fun x ↦ ?_
    rw [← (UnitAddTorus.flatMetric 3).scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl x]
    exact UnitAddTorus.scalarCurvature_flatMetric x
  obtain ⟨f, hf, hf_pos, hsc⟩ :=
    exists_rescale_const_scalarCurvature_of_yamabeInvariant_nonpos (I := ModelWithCorners.pi
      fun _ : Fin 3 ↦ 𝓘(ℝ)) (M := UnitAddTorus (Fin 3)) (by simp) (UnitAddTorus.flatMetric 3)
      (le_of_eq hzero)
  refine ⟨f, hf, hf_pos, fun x ↦ ?_⟩
  exact (hsc x).trans hzero

end PaperLib.ConformalGeometry

end
