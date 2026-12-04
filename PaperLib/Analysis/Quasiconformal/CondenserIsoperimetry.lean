module

public import PaperLib.Analysis.Quasiconformal.Modulus
public import PaperLib.Analysis.Quasiconformal.SphericalRing
public import PaperLib.Geometry.Sphere.CapVolume

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Isoperimetric
import TauCeti.Analysis.BoundedVariation.TotalVariation
import TauCeti.Analysis.BoundedVariation.Truncation
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Isoperimetric Lower Bounds for Condenser $p$-Moduli

This module establishes Maz'ya--Gehring--Kruglikov capacitary isoperimetric lower bounds for
Euclidean condenser $p$-moduli ($p > n \ge 2$) in $\mathbb{R}^n$ (V. G. Maz'ya, *Sobolev Spaces*,
2nd ed., Springer, 2011, §2.2; F. W. Gehring, *Symmetrization of rings in space*, Trans. Amer.
Math. Soc. 101, 1961, 499--519; V. I. Kruglikov, *Capacities of condensers and quasiconformal in
the mean mappings in space*, Mat. Sb. 130(172), 1986, 185--206).

## Main declarations

- `MeasureTheory.continuous_admissible_condenser_isoperimetric`: sharp isoperimetric lower bound
  for any continuous finite admissible density $\rho \in \mathrm{Adm}(\Gamma(K, \partial U, U))$,
  proved via the optical-distance Lipschitz potential, Rademacher's theorem, BV truncation
  coarea, the sharp Euclidean isoperimetric inequality, and jump-avoiding Riemann--Stieltjes
  summation with Hölder's inequality.
- `MeasureTheory.conformalPModulusExt_condenser_isoperimetric`: extension via smooth normalized
  bump mollification and Kuratowski entrance--exit minorization to the full extended-real
  $p$-modulus $M_p(\Gamma(\partial U_1, \partial V_2, V_2 \setminus \overline{U_1}))$.
-/

public section

open Bornology Filter Module Set TopologicalSpace
open PaperLib.MeasureTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section OpticalDistance

private noncomputable def appendLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (z : E) (t : ℝ) : E :=
  if t ≤ 1 / 2 then γ (2 * t) else AffineMap.lineMap (γ 1) z (2 * t - 1)

private lemma appendLine_apply_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (z : E) {t : ℝ} (ht : t ≤ 1 / 2) : appendLine γ z t = γ (2 * t) :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)

private lemma appendLine_apply_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (z : E) {t : ℝ} (ht : 1 / 2 ≤ t) :
    appendLine γ z t = AffineMap.lineMap (γ 1) z (2 * t - 1) := by
  dsimp only [appendLine]; split_ifs with h
  · have : t = 1 / 2 := le_antisymm h ht; subst this; simp [AffineMap.lineMap_apply_module]
  · rfl

private lemma appendLine_eqOn_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (z : E) :
    EqOn (Metric.affineSubcurve (appendLine γ z) 0 (1 / 2)) γ (Icc 0 1) := fun t ht ↦ by
  rw [Metric.affineSubcurve_apply, show AffineMap.lineMap (0 : ℝ) (1 / 2) t = t / 2 by
    rw [AffineMap.lineMap_apply_ring']; ring, appendLine_apply_left γ z (by linarith [ht.2])]
  congr 1; ring

private lemma appendLine_eqOn_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (z : E) :
    EqOn (Metric.affineSubcurve (appendLine γ z) (1 / 2) 1) (AffineMap.lineMap (γ 1) z)
      (Icc 0 1) := fun t ht ↦ by
  rw [Metric.affineSubcurve_apply, show AffineMap.lineMap (1 / 2 : ℝ) 1 t = (1 + t) / 2 by
    rw [AffineMap.lineMap_apply_ring']; ring, appendLine_apply_right γ z (by linarith [ht.1])]
  congr 1; ring

private lemma isRectifiableCurve_lineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y z : E) : Metric.IsRectifiableCurve (AffineMap.lineMap y z : ℝ → E) := by
  refine ⟨(AffineMap.lineMap_continuous (R := ℝ)).continuousOn, ?_⟩
  have hlip : LipschitzWith ‖z - y‖₊ (AffineMap.lineMap y z : ℝ → E) :=
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, dist_eq_norm,
        show ((1 - t₁) • y + t₁ • z) - ((1 - t₂) • y + t₂ • z) = (t₁ - t₂) • (z - y) by module,
        norm_smul, Real.norm_eq_abs, coe_nnNorm, Real.dist_eq, mul_comm]
  exact uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
    (hlip.lipschitzOnWith.absolutelyContinuousOnInterval (a := 0) (b := 1)).boundedVariationOn

private lemma isRectifiableCurve_appendLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hγ : Metric.IsRectifiableCurve γ) (z : E) :
    Metric.IsRectifiableCurve (appendLine γ z) := by
  have hc₁ : ContinuousOn (appendLine γ z) (Icc 0 (1 / 2)) :=
    (hγ.1.comp (Continuous.continuousOn (f := fun t : ℝ ↦ 2 * t) (by fun_prop))
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht ↦
        appendLine_apply_left γ z ht.2
  have hcont_lm : Continuous (fun t : ℝ ↦ AffineMap.lineMap (γ 1) z (2 * t - 1)) := by
    simp only [AffineMap.lineMap_apply_module]; fun_prop
  have hc₂ : ContinuousOn (appendLine γ z) (Icc (1 / 2) 1) :=
    (hcont_lm.continuousOn.mono (subset_univ _)).congr fun t ht ↦
      appendLine_apply_right γ z ht.1
  have hv₁ : eVariationOn (appendLine γ z) (Icc 0 (1 / 2)) = eVariationOn γ (Icc 0 1) := by
    have h := Metric.eVariationOn_affineSubcurve_eq (appendLine γ z) 0 (1 / 2)
    rw [uIcc_of_le (by norm_num)] at h
    exact h.symm.trans (eVariationOn.eq_of_eqOn (appendLine_eqOn_left γ z))
  have hv₂ : eVariationOn (appendLine γ z) (Icc (1 / 2) 1) =
      eVariationOn (AffineMap.lineMap (γ 1) z : ℝ → E) (Icc 0 1) := by
    have h := Metric.eVariationOn_affineSubcurve_eq (appendLine γ z) (1 / 2) 1
    rw [uIcc_of_le (by norm_num)] at h
    exact h.symm.trans (eVariationOn.eq_of_eqOn (appendLine_eqOn_right γ z))
  have hIcc : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  refine ⟨hIcc ▸ hc₁.union_of_isClosed hc₂ isClosed_Icc isClosed_Icc, ?_⟩
  have hadd := eVariationOn.Icc_add_Icc (appendLine γ z) (s := univ)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) trivial
  simp only [univ_inter] at hadd
  rw [BoundedVariationOn, ← hadd, hv₁, hv₂]
  exact ENNReal.add_ne_top.mpr ⟨hγ.2, (isRectifiableCurve_lineMap (γ 1) z).2⟩

private lemma curveELIntegral_appendLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hγ : Metric.IsRectifiableCurve γ) (z : E) (ρ : E → ℝ≥0∞) :
    curveELIntegral ρ (appendLine γ z) =
      curveELIntegral ρ γ + curveELIntegral ρ (AffineMap.lineMap (γ 1) z) := by
  have hη := isRectifiableCurve_appendLine hγ z
  let η := appendLine γ z; let v := variationOnFromTo η (Icc 0 1) 0
  let s₁ := v (1 / 2); let s₂ := v 1
  have hs₁_nn : 0 ≤ s₁ := by
    rw [← variationOnFromTo.self η (Icc 0 1) 0]
    exact hη.monotoneOn_variationOnFromTo ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  have hs₁₂ : s₁ ≤ s₂ :=
    hη.monotoneOn_variationOnFromTo ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ (by norm_num)
  have hs₂_eq : s₂ = (eVariationOn η (Icc 0 1)).toReal := by
    change variationOnFromTo η (Icc 0 1) 0 1 = _
    rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self]
  have hL : curveELIntegral ρ (AffineMap.lineMap (γ 1) z) =
      ∫⁻ s in Icc s₁ s₂, ρ (naturalParameterization η (Icc 0 1) 0 s) := by
    rw [← curveELIntegral_congr ρ (appendLine_eqOn_right γ z),
      hη.curveELIntegral_affineSubcurve_eq ρ ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩,
      min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have hR : curveELIntegral ρ γ =
      ∫⁻ s in Icc 0 s₁, ρ (naturalParameterization η (Icc 0 1) 0 s) := by
    rw [← curveELIntegral_congr ρ (appendLine_eqOn_left γ z),
      hη.curveELIntegral_affineSubcurve_eq ρ ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩,
      min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2),
      variationOnFromTo.self]
  rw [hη.curveELIntegral_eq, ← hs₂_eq, hR, hL, ← restrict_Ico_eq_restrict_Icc,
    ← restrict_Ico_eq_restrict_Icc (a := (0 : ℝ)) (b := s₁),
    ← restrict_Ico_eq_restrict_Icc (a := s₁) (b := s₂),
    ← Ico_union_Ico_eq_Ico hs₁_nn hs₁₂, lintegral_union measurableSet_Ico Ico_disjoint_Ico_same]

private lemma curveELIntegral_lineMap_le {n : ℕ} (y z : EuclideanSpace ℝ (Fin n))
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ρ (AffineMap.lineMap y z t) ≤ ENNReal.ofReal M) :
    curveELIntegral ρ (AffineMap.lineMap y z) ≤ ENNReal.ofReal (M * dist y z) := by
  have heq : (AffineMap.lineMap y z : ℝ → EuclideanSpace ℝ (Fin n)) =
      fun s ↦ y + s • (z - y) := funext fun s ↦ by
    simp only [AffineMap.lineMap_apply_module]; module
  have hdiff : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (AffineMap.lineMap y z : ℝ → _) t :=
    fun t _ ↦ by rw [heq]; exact (differentiableAt_id.smul_const (z - y)).const_add y
  have hderiv : ∀ t : ℝ, deriv (AffineMap.lineMap y z : ℝ → EuclideanSpace ℝ (Fin n)) t =
      z - y := fun t ↦ by
    rw [heq]; exact (by simpa using ((hasDerivAt_id t).smul_const (z - y)).const_add y :
      HasDerivAt (fun s : ℝ ↦ y + s • (z - y)) (z - y) t).deriv
  have hlen : (∫⁻ t in Icc (0 : ℝ) 1,
      ENNReal.ofReal ‖deriv (AffineMap.lineMap y z : ℝ → EuclideanSpace ℝ (Fin n)) t‖) < ⊤ := by
    simp [hderiv, Real.volume_Icc]
  rw [curveELIntegral_eq_of_differentiableOn
    (AffineMap.lineMap_continuous (R := ℝ)).continuousOn hdiff hlen ρ]
  calc ∫⁻ t in Icc (0 : ℝ) 1,
        ρ (AffineMap.lineMap y z t) * ENNReal.ofReal ‖deriv (AffineMap.lineMap y z) t‖
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal M * ENNReal.ofReal (dist y z) :=
        setLIntegral_mono' measurableSet_Icc fun t ht ↦ by
          rw [hderiv, dist_comm, dist_eq_norm]; exact mul_le_mul_left (hbd t ht) _
    _ = ENNReal.ofReal (M * dist y z) := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
          ← ENNReal.ofReal_mul hM]

private def opticalPaths {n : ℕ} (K U : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : Set (ℝ → EuclideanSpace ℝ (Fin n)) :=
  {γ | Metric.IsRectifiableCurve γ ∧ γ 0 ∈ K ∧ γ 1 = y ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U}

private lemma appendLine_mem_opticalPaths {n : ℕ} {K U : Set (EuclideanSpace ℝ (Fin n))}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {y z : EuclideanSpace ℝ (Fin n)}
    (hγ : γ ∈ opticalPaths K U y) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap y z t ∈ U) :
    appendLine γ z ∈ opticalPaths K U z := by
  refine ⟨isRectifiableCurve_appendLine hγ.1 z,
    by rw [appendLine_apply_left _ _ (by norm_num), mul_zero]; exact hγ.2.1,
    by rw [appendLine_apply_right _ _ (by norm_num)]; norm_num, fun t ht ↦ ?_⟩
  rcases le_total t (1 / 2) with h | h
  · rw [appendLine_apply_left _ _ h]; exact hγ.2.2.2 (2 * t) ⟨by linarith [ht.1], by linarith⟩
  · rw [appendLine_apply_right _ _ h, hγ.2.2.1]
    exact hseg (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩

private lemma opticalPaths_nonempty {n : ℕ} {K U : Set (EuclideanSpace ℝ (Fin n))}
    (hK_pos : 0 < volume K) (hU_open : IsOpen U) (hU_conn : IsConnected U) (hKU : K ⊆ U) :
    ∀ y ∈ U, (opticalPaths K U y).Nonempty := by
  obtain ⟨k₀, hk₀⟩ := nonempty_of_measure_ne_zero hK_pos.ne'
  let S : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ U | (opticalPaths K U y).Nonempty}
  have hk₀S : k₀ ∈ U ∩ S := ⟨hKU hk₀, hKU hk₀, fun _ ↦ k₀,
    ⟨continuousOn_const, by
      rw [BoundedVariationOn, eVariationOn.constant_on (by simp)]; exact ENNReal.zero_ne_top⟩,
    hk₀, rfl, fun _ _ ↦ hKU hk₀⟩
  have hS_open : IsOpen S := Metric.isOpen_iff.mpr fun y ⟨hyU, γ, hγ⟩ ↦ by
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open y hyU
    refine ⟨δ, hδ_pos, fun z hz ↦ ⟨hball hz, appendLine γ z, appendLine_mem_opticalPaths hγ ?_⟩⟩
    exact fun t ht ↦ hball ((convex_ball y δ).lineMap_mem (Metric.mem_ball_self hδ_pos) hz ht)
  have hSc_open : IsOpen (U \ S) := Metric.isOpen_iff.mpr fun y ⟨hyU, hyS⟩ ↦ by
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open y hyU
    refine ⟨δ, hδ_pos, fun z hz ↦ ⟨hball hz, fun hzS ↦ hyS ?_⟩⟩
    obtain ⟨γ, hγ⟩ := hzS.2
    refine ⟨hyU, appendLine γ y, appendLine_mem_opticalPaths hγ fun t ht ↦ ?_⟩
    exact hball ((convex_ball y δ).lineMap_mem hz (Metric.mem_ball_self hδ_pos) ht)
  exact fun y hy ↦ (hU_conn.isPreconnected.subset_left_of_subset_union hS_open hSc_open
    disjoint_sdiff_self_right (fun x hx ↦ by_cases (fun h : x ∈ S ↦ Or.inl h)
      (fun h ↦ Or.inr ⟨hx, h⟩)) ⟨k₀, hk₀S⟩ hy).2

private lemma opticalPaths_curveELIntegral_lt_top {n : ℕ} {K U : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {M : ℝ}
    (hbd : ∀ x ∈ closure U, ρ x ≤ ENNReal.ofReal M)
    {y : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : γ ∈ opticalPaths K U y) : curveELIntegral ρ γ < ⊤ := by
  rw [hγ.1.curveELIntegral_eq]
  refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal M)
    measurableSet_Icc fun s hs ↦ ?_).trans_lt ?_
  · obtain ⟨t, ht, rfl⟩ : s ∈ variationOnFromTo γ (Icc 0 1) 0 '' Icc 0 1 := by
      rwa [hγ.1.image_variationOnFromTo_Icc]
    rw [hγ.1.naturalParameterization_variationOnFromTo ht]
    exact hbd _ (subset_closure (hγ.2.2.2 t ht))
  · rw [setLIntegral_const, Real.volume_Icc, sub_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private noncomputable def opticalDist {n : ℕ} (K U : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun γ ↦ (curveELIntegral ρ γ).toReal) '' opticalPaths K U y)

private lemma opticalDist_nonneg {n : ℕ} (K U : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ opticalDist K U ρ y :=
  Real.sInf_nonneg (by rintro _ ⟨γ, _, rfl⟩; exact ENNReal.toReal_nonneg)

private lemma opticalDist_le {n : ℕ} {K U : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {y : EuclideanSpace ℝ (Fin n)}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : γ ∈ opticalPaths K U y) :
    opticalDist K U ρ y ≤ (curveELIntegral ρ γ).toReal :=
  csInf_le ⟨0, by rintro _ ⟨γ', _, rfl⟩; exact ENNReal.toReal_nonneg⟩ (mem_image_of_mem _ hγ)

private lemma opticalDist_eq_zero_of_mem {n : ℕ} {K U : Set (EuclideanSpace ℝ (Fin n))}
    (hKU : K ⊆ U) (ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ K) :
    opticalDist K U ρ y = 0 := by
  have hlen : eVariationOn (fun _ : ℝ ↦ y) (Icc 0 1) = 0 := eVariationOn.constant_on (by simp)
  have hconst : (fun _ : ℝ ↦ y) ∈ opticalPaths K U y :=
    ⟨⟨continuousOn_const, by rw [BoundedVariationOn, hlen]; exact ENNReal.zero_ne_top⟩,
      hy, rfl, fun _ _ ↦ hKU hy⟩
  have hle := opticalDist_le (ρ := ρ) hconst
  rw [hconst.1.curveELIntegral_eq, hlen, ENNReal.toReal_zero] at hle
  exact le_antisymm (by simpa using hle) (opticalDist_nonneg K U ρ y)

private lemma opticalDist_sub_le_of_segment {n : ℕ} {K U : Set (EuclideanSpace ℝ (Fin n))}
    (hK_pos : 0 < volume K) (hU_open : IsOpen U) (hU_conn : IsConnected U) (hKU : K ⊆ U)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x ∈ closure U, ρ x ≤ ENNReal.ofReal M)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ U) :
    opticalDist K U ρ y ≤
      opticalDist K U ρ x + (curveELIntegral ρ (AffineMap.lineMap x y)).toReal := by
  have hne := opticalPaths_nonempty hK_pos hU_open hU_conn hKU x hx
  have hline_lt : curveELIntegral ρ (AffineMap.lineMap x y) < ⊤ :=
    (curveELIntegral_lineMap_le x y hM fun t ht ↦ hbd _ (subset_closure (hseg t ht))).trans_lt
      ENNReal.ofReal_lt_top
  rw [← sub_le_iff_le_add]
  refine show opticalDist K U ρ y - (curveELIntegral ρ (AffineMap.lineMap x y)).toReal ≤
      sInf ((fun γ ↦ (curveELIntegral ρ γ).toReal) '' opticalPaths K U x) from
    le_csInf (hne.image _) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hadd := curveELIntegral_appendLine hγ.1 y ρ; rw [hγ.2.2.1] at hadd
  have hle := opticalDist_le (ρ := ρ) (appendLine_mem_opticalPaths hγ hseg)
  rw [hadd, ENNReal.toReal_add (opticalPaths_curveELIntegral_lt_top hbd hγ).ne hline_lt.ne] at hle
  linarith

private lemma opticalDist_sub_le_dist_of_segment {n : ℕ} {K U : Set (EuclideanSpace ℝ (Fin n))}
    (hK_pos : 0 < volume K) (hU_open : IsOpen U) (hU_conn : IsConnected U) (hKU : K ⊆ U)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x ∈ closure U, ρ x ≤ ENNReal.ofReal M)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ U) :
    opticalDist K U ρ y - opticalDist K U ρ x ≤ M * dist x y :=
  let h1 := opticalDist_sub_le_of_segment hK_pos hU_open hU_conn hKU hM hbd hx hseg
  let h2 := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM dist_nonneg)
    (curveELIntegral_lineMap_le x y hM fun t ht ↦ hbd _ (subset_closure (hseg t ht)))
  by linarith

private lemma opticalDist_locallyLipschitzOn {n : ℕ} {K U : Set (EuclideanSpace ℝ (Fin n))}
    (hK_pos : 0 < volume K) (hU_open : IsOpen U) (hU_conn : IsConnected U) (hKU : K ⊆ U)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x ∈ closure U, ρ x ≤ ENNReal.ofReal M) :
    LocallyLipschitzOn U (opticalDist K U ρ) := fun y hy ↦ by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open y hy
  refine ⟨⟨M, hM⟩, Metric.ball y δ, nhdsWithin_le_nhds (Metric.ball_mem_nhds y hδ_pos),
    LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  change dist (opticalDist K U ρ x₁) (opticalDist K U ρ x₂) ≤ M * dist x₁ x₂
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1 := opticalDist_sub_le_dist_of_segment hK_pos hU_open hU_conn hKU hM hbd (hball hx₂)
    fun t ht ↦ hball ((convex_ball y δ).lineMap_mem hx₂ hx₁ ht)
  have h2 := opticalDist_sub_le_dist_of_segment hK_pos hU_open hU_conn hKU hM hbd (hball hx₁)
    fun t ht ↦ hball ((convex_ball y δ).lineMap_mem hx₁ hx₂ ht)
  rw [dist_comm x₂ x₁] at h1; exact ⟨h1, h2⟩

private lemma compl_nonempty_of_isBounded {n : ℕ} (hn : 1 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_bdd : Bornology.IsBounded U) : Uᶜ.Nonempty := by
  obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  refine ⟨(|R| + 1) • e, fun hx ↦ ?_⟩
  have hle : ‖(|R| + 1) • e‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  rw [norm_smul, show ‖e‖ = 1 by simp [e], mul_one, Real.norm_of_nonneg (by positivity)] at hle
  linarith [le_abs_self R]

private lemma opticalDist_boundary_le {n : ℕ} (hn : 1 ≤ n)
    {K U : Set (EuclideanSpace ℝ (Fin n))} (hK_pos : 0 < volume K) (hU_open : IsOpen U)
    (hU_conn : IsConnected U) (hU_bdd : Bornology.IsBounded U) (hKU : K ⊆ U)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x ∈ closure U, ρ x ≤ ENNReal.ofReal M)
    (hρ_adm : ρ ∈ admissibleDensities (Metric.connectingCurves K (frontier U) U))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U) :
    1 - opticalDist K U ρ y ≤ M * Metric.infDist y Uᶜ := by
  obtain ⟨z₀, hz₀_compl, hz₀_dist⟩ := hU_open.isClosed_compl.exists_infDist_eq_dist
    (compl_nonempty_of_isBounded hn hU_bdd) y
  have hhalf_in : ∀ t ∈ Ico (0 : ℝ) 1, AffineMap.lineMap y z₀ t ∈ U := fun t ht ↦ by
    by_contra hnot
    have hinf : Metric.infDist y Uᶜ ≤ dist y (AffineMap.lineMap y z₀ t) :=
      Metric.infDist_le_dist_of_mem hnot
    have hdist_t : dist y (AffineMap.lineMap y z₀ t) = t * dist y z₀ := by
      rw [AffineMap.lineMap_apply_module, dist_eq_norm, dist_comm, dist_eq_norm,
        show y - ((1 - t) • y + t • z₀) = (-t) • (z₀ - y) by module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.1]
    have hdyz : 0 < dist y z₀ := dist_pos.mpr fun h ↦ hz₀_compl (h ▸ hy)
    nlinarith [ht.2, hdyz]
  have hz₀_front : z₀ ∈ frontier U := by
    have htend : Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (2 : ℝ)))))
    have hmem : ∀ k : ℕ, (1 : ℝ) - ((k : ℝ) + 2)⁻¹ ∈ Ico (0 : ℝ) 1 := fun k ↦ by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hinv_le : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
        rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hk2
      have hinv_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
      exact ⟨by linarith, by linarith⟩
    let seg : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • y + t • z₀
    have hcont_seg : Continuous seg := by dsimp [seg]; fun_prop
    have hseg1 : seg 1 = z₀ := by dsimp [seg]; module
    have hlim : Tendsto (fun k : ℕ ↦ seg (1 - ((k : ℝ) + 2)⁻¹)) atTop (𝓝 z₀) := by
      have hc := hcont_seg.continuousAt (x := 1).tendsto.comp htend
      rwa [hseg1] at hc
    refine ⟨mem_closure_iff_seq_limit.mpr
      ⟨fun k : ℕ ↦ seg (1 - ((k : ℝ) + 2)⁻¹),
        fun k ↦ by
          have heq : seg (1 - ((k : ℝ) + 2)⁻¹) =
              AffineMap.lineMap y z₀ (1 - ((k : ℝ) + 2)⁻¹) :=
            (AffineMap.lineMap_apply_module _ _ _).symm
          dsimp only; rw [heq]; exact hhalf_in _ (hmem k),
        hlim⟩,
      by rw [hU_open.interior_eq]; exact hz₀_compl⟩
  have hseg_cl : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap y z₀ t ∈ closure U := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simpa using hz₀_front.1
    · exact subset_closure (hhalf_in t ⟨ht.1, ht1⟩)
  have hline_lt := (curveELIntegral_lineMap_le y z₀ hM fun t ht ↦ hbd _ (hseg_cl t ht)).trans_lt
    ENNReal.ofReal_lt_top
  have hline_le := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM dist_nonneg)
    (curveELIntegral_lineMap_le y z₀ hM fun t ht ↦ hbd _ (hseg_cl t ht))
  suffices h : 1 - M * dist y z₀ ≤ opticalDist K U ρ y by rw [hz₀_dist]; linarith
  refine show 1 - M * dist y z₀ ≤ sInf ((fun γ ↦ (curveELIntegral ρ γ).toReal) ''
      opticalPaths K U y) from
    le_csInf ((opticalPaths_nonempty hK_pos hU_open hU_conn hKU y hy).image _) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hη_mem : appendLine γ z₀ ∈ Metric.connectingCurves K (frontier U) U := by
    refine ⟨(isRectifiableCurve_appendLine hγ.1 z₀).1,
      by rw [appendLine_apply_left _ _ (by norm_num), mul_zero]; exact hγ.2.1,
      by rw [appendLine_apply_right _ _ (by norm_num)]; norm_num; simpa using hz₀_front,
      fun t ht ↦ ?_⟩
    rcases le_total t (1 / 2) with h | h
    · rw [appendLine_apply_left _ _ h]; exact hγ.2.2.2 (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · rw [appendLine_apply_right _ _ h, hγ.2.2.1]
      exact hhalf_in (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
  have hadm := hρ_adm.2 (appendLine γ z₀) hη_mem (isRectifiableCurve_appendLine hγ.1 z₀)
  have hadd := curveELIntegral_appendLine hγ.1 z₀ ρ; rw [hγ.2.2.1] at hadd; rw [hadd] at hadm
  have hγ_lt := opticalPaths_curveELIntegral_lt_top hbd hγ
  have hadm_real := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hγ_lt, hline_lt⟩).ne hadm
  rw [ENNReal.toReal_one, ENNReal.toReal_add hγ_lt.ne hline_lt.ne] at hadm_real; linarith

private lemma opticalDist_norm_fderiv_le {n : ℕ} {K U : Set (EuclideanSpace ℝ (Fin n))}
    (hK_pos : 0 < volume K) (hU_open : IsOpen U) (hU_conn : IsConnected U) (hKU : K ⊆ U)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x ∈ closure U, ρ x ≤ ENNReal.ofReal M)
    (hρ_cont : Continuous (fun x ↦ (ρ x).toReal)) (hρ_fin : ∀ x, ρ x ≠ ⊤)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U)
    (hdiff : DifferentiableAt ℝ (opticalDist K U ρ) y) :
    ‖fderiv ℝ (opticalDist K U ρ) y‖ ≤ (ρ y).toReal := by
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  let u := ‖v‖⁻¹ • v; have hu : ‖u‖ = 1 := norm_smul_inv_norm hv0
  suffices hunit : ‖fderiv ℝ (opticalDist K U ρ) y u‖ ≤ (ρ y).toReal by
    have hv_eq : v = ‖v‖ • u := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hv0) v).symm
    calc ‖fderiv ℝ (opticalDist K U ρ) y v‖
        = ‖fderiv ℝ (opticalDist K U ρ) y (‖v‖ • u)‖ := by conv_lhs => rw [hv_eq]
      _ = ‖v‖ * ‖fderiv ℝ (opticalDist K U ρ) y u‖ := by
          rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg v)]
      _ ≤ ‖v‖ * (ρ y).toReal := mul_le_mul_of_nonneg_left hunit (norm_nonneg v)
      _ = (ρ y).toReal * ‖v‖ := mul_comm _ _
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open y hy
  have hline : HasDerivAt (fun r : ℝ ↦ y + r • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
  have hfd : HasFDerivAt (opticalDist K U ρ) (fderiv ℝ (opticalDist K U ρ) y)
      (y + (0 : ℝ) • u) := by simpa using hdiff.hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt (f := fun r : ℝ ↦ y + r • u) 0 hline
  have hslope : Tendsto (fun r : ℝ ↦ r⁻¹ * (opticalDist K U ρ (y + r • u) - opticalDist K U ρ y))
      (𝓝[>] 0) (𝓝 (fderiv ℝ (opticalDist K U ρ) y u)) := by
    simpa [sub_zero, smul_eq_mul, Function.comp_apply] using hcomp.tendsto_slope_zero_right
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.tendsto_nhds_nhds.mp
    ((hρ_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ y + s • u)).continuousAt.tendsto)
    ε hε
  refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hslope) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_pos hδ'_pos)] with r hr
  have hr_pos : 0 < r := hr.1
  have hyr_ball : y + r • u ∈ Metric.ball y δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg hr_pos.le]
    exact hr.2.trans_le (min_le_left _ _)
  have hbd_ray : ∀ s ∈ Icc 0 r, ρ (y + s • u) ≤ ENNReal.ofReal ((ρ y).toReal + ε) := fun s hs ↦ by
    rw [← ENNReal.ofReal_toReal (hρ_fin (y + s • u))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlt := hδ' (x := s) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (hr.2.trans_le (min_le_right _ _)))
    dsimp only [Function.comp_apply] at hlt
    rw [zero_smul, add_zero, Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).2]
  have h1 := opticalDist_sub_le_of_segment hK_pos hU_open hU_conn hKU hM hbd hy
    fun t ht ↦ hball ((convex_ball y δ).lineMap_mem (Metric.mem_ball_self hδ_pos) hyr_ball ht)
  have h2 := opticalDist_sub_le_of_segment hK_pos hU_open hU_conn hKU hM hbd (hball hyr_ball)
    fun t ht ↦ hball ((convex_ball y δ).lineMap_mem hyr_ball (Metric.mem_ball_self hδ_pos) ht)
  have hdist₁ : dist y (y + r • u) = r := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hu, mul_one,
      Real.norm_of_nonneg hr_pos.le]
  have hdist₂ : dist (y + r • u) y = r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg hr_pos.le]
  have hline₁ : curveELIntegral ρ (AffineMap.lineMap y (y + r • u)) ≤
      ENNReal.ofReal (((ρ y).toReal + ε) * r) := by
    refine (curveELIntegral_lineMap_le y (y + r • u) (M := (ρ y).toReal + ε) (by positivity)
      fun t ht ↦ ?_).trans_eq (by rw [hdist₁])
    rw [AffineMap.lineMap_apply_module, show (1 - t) • y + t • (y + r • u) = y + (t * r) • u by
      module]
    exact hbd_ray (t * r) ⟨mul_nonneg ht.1 hr_pos.le, mul_le_of_le_one_left hr_pos.le ht.2⟩
  have hline₂ : curveELIntegral ρ (AffineMap.lineMap (y + r • u) y) ≤
      ENNReal.ofReal (((ρ y).toReal + ε) * r) := by
    refine (curveELIntegral_lineMap_le (y + r • u) y (M := (ρ y).toReal + ε) (by positivity)
      fun t ht ↦ ?_).trans_eq (by rw [hdist₂])
    rw [AffineMap.lineMap_apply_module, show (1 - t) • (y + r • u) + t • y =
      y + ((1 - t) * r) • u by module]
    exact hbd_ray ((1 - t) * r) ⟨mul_nonneg (sub_nonneg.mpr ht.2) hr_pos.le,
      mul_le_of_le_one_left hr_pos.le (by linarith [ht.1])⟩
  have hr1 := ENNReal.toReal_le_of_le_ofReal (by positivity) hline₁
  have hr2 := ENNReal.toReal_le_of_le_ofReal (by positivity) hline₂
  have habs : |opticalDist K U ρ (y + r • u) - opticalDist K U ρ y| ≤
      ((ρ y).toReal + ε) * r := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  dsimp only [Function.comp_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
  calc r⁻¹ * |opticalDist K U ρ (y + r • u) - opticalDist K U ρ y|
      ≤ r⁻¹ * (((ρ y).toReal + ε) * r) := mul_le_mul_of_nonneg_left habs (inv_pos.mpr hr_pos).le
    _ = (ρ y).toReal + ε := by rw [mul_comm _ r, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]

private lemma condenserPotential_props {n : ℕ} (hn : 1 ≤ n)
    {K U : Set (EuclideanSpace ℝ (Fin n))} (hK_pos : 0 < volume K) (hU_open : IsOpen U)
    (hU_conn : IsConnected U) (hU_bdd : Bornology.IsBounded U) (hKU : K ⊆ U)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hρ_cont : Continuous (fun x ↦ (ρ x).toReal))
    (hρ_fin : ∀ x, ρ x ≠ ⊤)
    (hρ_adm : ρ ∈ admissibleDensities (Metric.connectingCurves K (frontier U) U)) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ∃ L : ℝ≥0,
      LipschitzWith L w ∧ HasCompactSupport w ∧
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ x ∈ K, w x = 1) ∧ (∀ x ∉ U, w x = 0) ∧
      (∀ᵐ x, ‖fderiv ℝ w x‖ₑ ≤ ρ x) := by
  classical
  have hcl_cpt := Metric.isCompact_of_isClosed_isBounded isClosed_closure hU_bdd.closure
  let M : ℝ := sSup ((fun x ↦ (ρ x).toReal) '' closure U) + 1
  have hM_pos : 0 < M := by
    have := Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact ENNReal.toReal_nonneg :
      ∀ y ∈ (fun x ↦ (ρ x).toReal) '' closure U, 0 ≤ y)
    linarith
  have hbd : ∀ x ∈ closure U, ρ x ≤ ENNReal.ofReal M := fun x hx ↦ by
    rw [← ENNReal.ofReal_toReal (hρ_fin x)]
    exact ENNReal.ofReal_le_ofReal ((le_csSup (hcl_cpt.image hρ_cont).bddAbove
      (mem_image_of_mem _ hx)).trans (by linarith))
  let u := opticalDist K U ρ
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if x ∈ U then max 0 (1 - u x) else 0
  have hw_bound : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := fun x ↦ by
    dsimp only [w]; split_ifs
    · exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [opticalDist_nonneg K U ρ x])⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hw_K : ∀ x ∈ K, w x = 1 := fun x hx ↦ by
    dsimp only [w, u]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hKU hx)),
      opticalDist_eq_zero_of_mem hKU ρ hx, sub_zero, max_eq_right zero_le_one]
  have hw_Uc : ∀ x ∉ U, w x = 0 := fun x hx ↦ by
    dsimp only [w]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)
  have hw_bdry : ∀ x, w x ≤ M * Metric.infDist x Uᶜ := fun x ↦ by
    by_cases hx : x ∈ U
    · dsimp only [w]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)]
      exact max_le (mul_nonneg hM_pos.le Metric.infDist_nonneg)
        (opticalDist_boundary_le hn hK_pos hU_open hU_conn hU_bdd hKU hM_pos.le hbd hρ_adm hx)
    · rw [hw_Uc x hx]; exact mul_nonneg hM_pos.le Metric.infDist_nonneg
  have hw_lip : LipschitzWith ⟨M, hM_pos.le⟩ w := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    change dist (w x) (w y) ≤ M * dist x y; rw [Real.dist_eq]
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · by_cases hseg : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y t ∈ U
      · have h1 := opticalDist_sub_le_dist_of_segment hK_pos hU_open hU_conn hKU hM_pos.le hbd
          hx hseg
        have h2 := opticalDist_sub_le_dist_of_segment hK_pos hU_open hU_conn hKU hM_pos.le hbd hy
          fun t ht ↦ by
            rw [show AffineMap.lineMap y x t = AffineMap.lineMap x y (1 - t) by
              simp only [AffineMap.lineMap_apply_module]; module]
            exact hseg (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [dist_comm y x] at h2; dsimp only [w]
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hy))]
        exact abs_sub_le_iff.mpr ⟨by grind, by grind⟩
      · push Not at hseg; obtain ⟨t₀, ht₀, hz_compl⟩ := hseg
        set z := AffineMap.lineMap x y t₀
        have hdxz : dist x z ≤ dist x y := by
          dsimp only [z]
          rw [AffineMap.lineMap_apply_module, dist_eq_norm, dist_comm x y, dist_eq_norm,
            show x - ((1 - t₀) • x + t₀ • y) = (-t₀) • (y - x) by module, norm_smul,
            Real.norm_eq_abs, abs_neg, abs_of_nonneg ht₀.1]
          nlinarith [ht₀.2, norm_nonneg (y - x)]
        have hdyz : dist y z ≤ dist x y := by
          dsimp only [z]
          rw [AffineMap.lineMap_apply_module, dist_eq_norm, dist_comm x y, dist_eq_norm,
            show y - ((1 - t₀) • x + t₀ • y) = (1 - t₀) • (y - x) by module, norm_smul,
            Real.norm_of_nonneg (by linarith [ht₀.2])]
          nlinarith [ht₀.1, norm_nonneg (y - x)]
        have hwx := (hw_bdry x).trans ((mul_le_mul_of_nonneg_left
          (Metric.infDist_le_dist_of_mem (x := x) hz_compl) hM_pos.le).trans
          (mul_le_mul_of_nonneg_left hdxz hM_pos.le))
        have hwy := (hw_bdry y).trans ((mul_le_mul_of_nonneg_left
          (Metric.infDist_le_dist_of_mem (x := y) hz_compl) hM_pos.le).trans
          (mul_le_mul_of_nonneg_left hdyz hM_pos.le))
        exact abs_sub_le_iff.mpr ⟨by linarith [(hw_bound y).1], by linarith [(hw_bound x).1]⟩
    · rw [hw_Uc y hy, sub_zero, abs_of_nonneg (hw_bound x).1]
      exact (hw_bdry x).trans (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hy)
        hM_pos.le)
    · rw [hw_Uc x hx, zero_sub, abs_neg, abs_of_nonneg (hw_bound y).1, dist_comm]
      exact (hw_bdry y).trans (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hx)
        hM_pos.le)
    · rw [hw_Uc x hx, hw_Uc y hy, sub_zero, abs_zero]; exact mul_nonneg hM_pos.le dist_nonneg
  have hu_loc := opticalDist_locallyLipschitzOn hK_pos hU_open hU_conn hKU hM_pos.le hbd
  refine ⟨w, ⟨M, hM_pos.le⟩, hw_lip,
    HasCompactSupport.intro hcl_cpt fun x hx ↦ hw_Uc x fun hxU ↦ hx (subset_closure hxU),
    hw_bound, hw_K, hw_Uc, ?_⟩
  filter_upwards [hw_lip.ae_differentiableAt, hu_loc.ae_differentiableAt_of_mem hU_open] with
    x _ hdu
  by_cases hwx : w x = 0
  · have hmin : IsLocalMin w x := Filter.Eventually.of_forall fun y ↦ by
      rw [hwx]; exact (hw_bound y).1
    rw [hmin.fderiv_eq_zero, eNorm_zero]; exact bot_le
  · have hxU : x ∈ U := by_contra fun hxUc ↦ hwx (hw_Uc x hxUc)
    have hwx_pos : 0 < w x := lt_of_le_of_ne (hw_bound x).1 (Ne.symm hwx)
    have hux_lt : u x < 1 := by
      dsimp only [w] at hwx_pos; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hxU)] at hwx_pos
      rcases le_total (1 - u x) 0 with hle | hlt
      · rw [max_eq_left hle] at hwx_pos; exact absurd hwx_pos (lt_irrefl 0)
      · rw [max_eq_right hlt] at hwx_pos; linarith
    have hev : w =ᶠ[𝓝 x] fun y ↦ 1 - u y := by
      filter_upwards [hU_open.mem_nhds hxU,
        (hdu hxU).continuousAt.eventually (gt_mem_nhds hux_lt)] with y hyU hy_lt
      dsimp only [w]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hyU)), max_eq_right (by linarith)]
    rw [← ENNReal.ofReal_toReal (hρ_fin x), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hev.fderiv_eq, ((hdu hxU).hasFDerivAt.const_sub 1).fderiv, norm_neg]
    exact opticalDist_norm_fderiv_le hK_pos hU_open hU_conn hKU hM_pos.le hbd hρ_cont hρ_fin
      hxU (hdu hxU)

end OpticalDistance

section CoareaIsoperimetry

private lemma unitSphereArea_eq_mul_unitBallVolume {n : ℕ} (hn : 0 < n) :
    unitSphereArea n = (n : ℝ) * Metric.unitBallVolume n := by
  rw [unitSphereArea_def, Metric.unitBallVolume_def]
  have hn2 : (n : ℝ) / 2 ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hn.ne') two_ne_zero
  rw [Real.Gamma_add_one hn2]; field_simp [hn2]

private lemma volume_real_sdiff_pos_of_open_conn {n : ℕ} (hn : 1 ≤ n)
    {K U : Set (EuclideanSpace ℝ (Fin n))} (hK_cpt : IsCompact K)
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (hU_bdd : Bornology.IsBounded U)
    (hKU : K ⊆ U) : volume.real K < volume.real U := by
  have hUK_ne : (U \ K).Nonempty := by
    by_contra h_empty
    have h_sub : U ⊆ K := fun x hx ↦ by_contra fun hxK ↦ h_empty ⟨x, hx, hxK⟩
    have huniv : univ ⊆ U := isPreconnected_univ.subset_left_of_subset_union hU_open
      ((subset_antisymm h_sub hKU) ▸ hK_cpt.isClosed.isOpen_compl) disjoint_compl_right
      (fun x _ ↦ em _) (let ⟨k, hk⟩ := hU_conn.nonempty; ⟨k, mem_univ k, hk⟩)
    obtain ⟨z, hz⟩ := compl_nonempty_of_isBounded hn hU_bdd
    exact hz (huniv (mem_univ z))
  have hU_fin : volume U ≠ ⊤ := hU_bdd.measure_lt_top.ne
  have hreal_pos := ENNReal.toReal_pos
    ((hU_open.sdiff hK_cpt.isClosed).measure_pos volume hUK_ne).ne'
    (ne_top_of_le_ne_top hU_fin (measure_mono sdiff_subset))
  change 0 < volume.real (U \ K) at hreal_pos
  rw [measureReal_sdiff hKU hK_cpt.isClosed.measurableSet hU_fin] at hreal_pos; linarith

private lemma lintegral_perimeter_Ico_le {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hw_lip : LipschitzWith L w) {ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hgrad : ∀ᵐ x, ‖fderiv ℝ w x‖ₑ ≤ ρ x) {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ t in Ico a b, TauCeti.perimeter volume ⊤ {x | t < w x} ≤
      ∫⁻ x in {x | a < w x ∧ w x < b}, ρ x := by
  let w_tr : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max a (min (w x) b)
  have hw_tr_lip : LipschitzWith L w_tr := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq]
    have hmax : ∀ u v : ℝ, |max a u - max a v| ≤ |u - v| :=
      fun u v ↦ abs_sub_le_iff.mpr ⟨by grind, by grind⟩
    have hmin : ∀ u v : ℝ, |min u b - min v b| ≤ |u - v| :=
      fun u v ↦ abs_sub_le_iff.mpr ⟨by grind, by grind⟩
    have hxy := hw_lip.dist_le_mul x y; rw [Real.dist_eq] at hxy
    exact ((hmax _ _).trans (hmin _ _)).trans hxy
  have hcoarea := TauCeti.totalVariationOn_max_min_const_eq_lintegral_perimeter
    (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
    ((hw_lip.continuous.locallyIntegrable (μ := volume)).locallyIntegrableOn _) a b
  have htv := hw_tr_lip.locallyLipschitz.locallyLipschitzOn
    (s := (⊤ : Opens (EuclideanSpace ℝ (Fin n)))).totalVariationOn_eq_setLIntegral_enorm_fderiv
      (μ := volume)
  rw [Opens.coe_top, Measure.restrict_univ] at htv; rw [← hcoarea, htv]
  have hS_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | a < w x ∧ w x < b} :=
    (measurableSet_lt measurable_const hw_lip.continuous.measurable).inter
      (measurableSet_lt hw_lip.continuous.measurable measurable_const)
  rw [← lintegral_indicator hS_meas]
  refine lintegral_mono_ae ?_
  filter_upwards [hw_tr_lip.ae_differentiableAt, hgrad] with x _ hgx
  by_cases hxa : w x ≤ a
  · have hmin : IsLocalMin w_tr x := Filter.Eventually.of_forall fun y ↦ by
      dsimp only [w_tr]; rw [max_eq_left (min_le_of_left_le hxa)]; exact le_max_left _ _
    rw [hmin.fderiv_eq_zero, eNorm_zero]; exact bot_le
  · by_cases hxb : b ≤ w x
    · have hmax : IsLocalMax w_tr x := Filter.Eventually.of_forall fun y ↦ by
        dsimp only [w_tr]; rw [min_eq_right hxb, max_eq_right hab]
        exact max_le hab (min_le_right _ _)
      rw [hmax.fderiv_eq_zero, eNorm_zero]; exact bot_le
    · have hxS : x ∈ {x | a < w x ∧ w x < b} := ⟨lt_of_not_ge hxa, lt_of_not_ge hxb⟩
      have hev : w_tr =ᶠ[𝓝 x] w := by
        filter_upwards [(hw_lip.continuous.continuousAt.eventually (lt_mem_nhds hxS.1)).and
          (hw_lip.continuous.continuousAt.eventually (gt_mem_nhds hxS.2))] with y ⟨hy1, hy2⟩
        dsimp only [w_tr]; rw [min_eq_left hy2.le, max_eq_right hy1.le]
      rw [Set.indicator_of_mem hxS, hev.fderiv_eq]; exact hgx

private lemma subinterval_holder_isoperimetric {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : (n : ℝ) < p)
    {K U : Set (EuclideanSpace ℝ (Fin n))} (hK_pos : 0 < volume K)
    (hU_bdd : Bornology.IsBounded U) {w : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0}
    (hw_lip : LipschitzWith L w) (hw_K : ∀ x ∈ K, w x = 1) (hw_Uc : ∀ x ∉ U, w x = 0)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hρ_meas : Measurable ρ)
    (hρ_int : ∫⁻ x, ρ x ^ p < ⊤) (hgrad : ∀ᵐ x, ‖fderiv ℝ w x‖ₑ ≤ ρ x)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1) :
    (b - a) * ((n : ℝ) * Metric.unitBallVolume n ^ (n : ℝ)⁻¹ *
        volume.real {x | b < w x} ^ (1 - (n : ℝ)⁻¹)) ≤
      (∫⁻ x in {x | a < w x ∧ w x < b}, ρ x ^ p).toReal ^ p⁻¹ *
        (volume.real {x | a < w x} - volume.real {x | b < w x}) ^ ((p - 1) / p) := by
  have hp1 : 1 < p := lt_trans (by exact_mod_cast (by omega : 1 < n)) hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hω_nn := (Metric.unitBallVolume_pos n).le
  have hU_fin : volume U ≠ ⊤ := hU_bdd.measure_lt_top.ne
  have hsub_U : ∀ t : ℝ, 0 ≤ t → {x | t < w x} ⊆ U := fun t ht x hx ↦
    by_contra fun hxU ↦ (lt_of_le_of_lt ht hx).ne' (hw_Uc x hxU)
  have hmeas_sup : ∀ t : ℝ, MeasurableSet {x | t < w x} := fun t ↦
    measurableSet_lt measurable_const hw_lip.continuous.measurable
  let c₀ := (n : ℝ) * Metric.unitBallVolume n ^ (n : ℝ)⁻¹ *
    volume.real {x | b < w x} ^ (1 - (n : ℝ)⁻¹)
  have hc₀_nn : 0 ≤ c₀ := mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
    (Real.rpow_nonneg hω_nn _)) (Real.rpow_nonneg measureReal_nonneg _)
  have hisop : ∀ t ∈ Ico a b, ENNReal.ofReal c₀ ≤
      TauCeti.perimeter volume ⊤ {x | t < w x} := fun t ht ↦ by
    have hfin_t : volume {x | t < w x} ≠ ⊤ :=
      ne_top_of_le_ne_top hU_fin (measure_mono (hsub_U t (ha0.trans ht.1)))
    have hpos_t : volume {x | t < w x} ≠ 0 := ne_of_gt (lt_of_lt_of_le hK_pos
      (measure_mono fun x hx ↦ by change t < w x; rw [hw_K x hx]; exact ht.2.trans hb1))
    have hle_per := (hmeas_sup t).nullMeasurableSet.ofReal_mul_volume_real_rpow_mul_le_perimeter
      hfin_t hpos_t
    rw [finrank_euclideanSpace_fin, Metric.volume_real_unitBall_euclideanSpace] at hle_per
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hle_per
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg
      (measureReal_mono (fun x (hx : b < w x) ↦ ht.2.trans hx) hfin_t)
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n)))))
      (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hω_nn _))
  have hlhs_int : ENNReal.ofReal ((b - a) * c₀) ≤ ∫⁻ x in {x | a < w x ∧ w x < b}, ρ x := by
    calc ENNReal.ofReal ((b - a) * c₀)
        = ∫⁻ _ in Ico a b, ENNReal.ofReal c₀ := by
          rw [setLIntegral_const, Real.volume_Ico, mul_comm (b - a), ENNReal.ofReal_mul hc₀_nn]
      _ ≤ ∫⁻ t in Ico a b, TauCeti.perimeter volume ⊤ {x | t < w x} :=
          setLIntegral_mono' measurableSet_Ico hisop
      _ ≤ ∫⁻ x in {x | a < w x ∧ w x < b}, ρ x := lintegral_perimeter_Ico_le hw_lip hgrad hab.le
  set S : Set (EuclideanSpace ℝ (Fin n)) := {x | a < w x ∧ w x < b}
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
    ⟨hp1, by dsimp [q]; field_simp [hp0.ne', (sub_pos.mpr hp1).ne']; ring⟩
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hpq
    hρ_meas.aemeasurable aemeasurable_one
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    MeasurableSet.univ, Measure.restrict_apply, univ_inter] at hholder
  have hba_sub : {x | b < w x} ⊆ {x | a < w x} := fun x hx ↦ hab.trans hx
  have ha_fin : volume {x | a < w x} ≠ ⊤ :=
    ne_top_of_le_ne_top hU_fin (measure_mono (hsub_U a ha0))
  have hvol_S : volume S ≤ ENNReal.ofReal (volume.real {x | a < w x} -
      volume.real {x | b < w x}) := by
    calc volume S ≤ volume ({x | a < w x} \ {x | b < w x}) :=
          measure_mono fun x hx ↦ ⟨hx.1, not_lt.mpr hx.2.le⟩
      _ = ENNReal.ofReal (volume.real {x | a < w x} - volume.real {x | b < w x}) := by
          rw [← ofReal_measureReal (ne_top_of_le_ne_top ha_fin (measure_mono sdiff_subset)),
            measureReal_sdiff hba_sub (hmeas_sup b) ha_fin]
  have hdiff_nn := sub_nonneg.mpr (measureReal_mono hba_sub ha_fin)
  have hexp_nn := div_nonneg (sub_nonneg.mpr hp1.le) hp0.le
  have hcomb : ENNReal.ofReal ((b - a) * c₀) ≤ (∫⁻ x in S, ρ x ^ p) ^ p⁻¹ *
      ENNReal.ofReal ((volume.real {x | a < w x} - volume.real {x | b < w x}) ^
        ((p - 1) / p)) := by
    refine hlhs_int.trans (hholder.trans ?_)
    rw [show 1 / q = (p - 1) / p by dsimp [q]; rw [one_div_div], one_div,
      ← ENNReal.ofReal_rpow_of_nonneg hdiff_nn hexp_nn]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow hvol_S hexp_nn) _
  have hIp_rpow_fin : (∫⁻ x in S, ρ x ^ p) ^ p⁻¹ ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg
    (inv_nonneg.mpr hp0.le) ((setLIntegral_le_lintegral _ _).trans_lt hρ_int).ne).ne
  rw [← ENNReal.ofReal_toReal hIp_rpow_fin, ← ENNReal.toReal_rpow,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _)] at hcomb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (Real.rpow_nonneg hdiff_nn _))).mp hcomb

private lemma mvt_rpow_step_le {α η a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ (1 + η) * b) :
    (a - b) * b ^ (-(1 - α)) ≤ (1 + η) ^ (1 - α) * ((a ^ α - b ^ α) / α) := by
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simp
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun v : ℝ ↦ v ^ α)
    (fun v : ℝ ↦ α * v ^ (α - 1)) hlt
    (continuousOn_id.rpow_const fun v hv ↦ Or.inl (hb.trans_le hv.1).ne')
    (fun v hv ↦ Real.hasDerivAt_rpow_const (Or.inl (hb.trans hv.1).ne'))
  have hslope : (a ^ α - b ^ α) / (α * (a - b)) = ξ ^ (-(1 - α)) := by
    rw [mul_comm α, ← div_div, ← hmv, mul_div_cancel_left₀ _ hα0.ne',
      show α - 1 = -(1 - α) by ring]
  have hpow_ge : ((1 + η) * b) ^ (-(1 - α)) ≤ ξ ^ (-(1 - α)) :=
    Real.rpow_le_rpow_of_nonpos (hb.trans hξ.1) (hξ.2.le.trans ha)
      (neg_nonpos.mpr (sub_nonneg.mpr hα1.le))
  rw [Real.mul_rpow (by linarith) hb.le, ← hslope] at hpow_ge
  have hpos1 : (0 : ℝ) < (1 + η) ^ (1 - α) := Real.rpow_pos_of_pos (by linarith) _
  have hmul := mul_le_mul_of_nonneg_left hpow_ge (mul_nonneg hpos1.le (sub_pos.mpr hlt).le)
  have h1 : ((1 + η) ^ (1 - α) * (a - b)) * ((1 + η) ^ (-(1 - α)) * b ^ (-(1 - α))) =
      (a - b) * b ^ (-(1 - α)) := by rw [Real.rpow_neg (by linarith)]; field_simp [hpos1.ne']
  have h2 : ((1 + η) ^ (1 - α) * (a - b)) * ((a ^ α - b ^ α) / (α * (a - b))) =
      (1 + η) ^ (1 - α) * ((a ^ α - b ^ α) / α) := by
    field_simp [hα0.ne', (sub_pos.mpr hlt).ne']
  linarith [hmul]

private lemma grid_partition_condenser_bound {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : (n : ℝ) < p)
    {K U : Set (EuclideanSpace ℝ (Fin n))} (hK_pos : 0 < volume K)
    (hU_bdd : Bornology.IsBounded U) (hKU : K ⊆ U) (hVK_lt : volume.real K < volume.real U)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0} (hw_lip : LipschitzWith L w)
    (hw_K : ∀ x ∈ K, w x = 1) (hw_Uc : ∀ x ∉ U, w x = 0)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hρ_meas : Measurable ρ)
    (hρ_int : ∫⁻ x, ρ x ^ p < ⊤) (hgrad : ∀ᵐ x, ‖fderiv ℝ w x‖ₑ ≤ ρ x) :
    ENNReal.ofReal (unitSphereArea n * ((p - n) / (p - 1)) ^ (p - 1) *
      ((volume.real U / Metric.unitBallVolume n) ^ ((p - n) / (n * (p - 1))) -
       (volume.real K / Metric.unitBallVolume n) ^ ((p - n) / (n * (p - 1)))) ^ (1 - p)) ≤
      ∫⁻ x, ρ x ^ p := by
  have hn_pos : 0 < n := by omega
  have hp1 : 1 < p := lt_trans (by exact_mod_cast (by omega : 1 < n)) hp
  have hp0 := zero_lt_one.trans hp1; have hp_sub1 := sub_pos.mpr hp1
  have hω_pos := Metric.unitBallVolume_pos n
  have hU_fin : volume U ≠ ⊤ := hU_bdd.measure_lt_top.ne
  let V : ℝ → ℝ := fun t ↦ volume.real {x | t < w x}
  let V_K := volume.real K; let V_U := volume.real U
  have hVK_pos : 0 < V_K :=
    ENNReal.toReal_pos hK_pos.ne' (ne_top_of_le_ne_top hU_fin (measure_mono hKU))
  have hVU_le : ∀ t, 0 ≤ t → V t ≤ V_U := fun t ht ↦ measureReal_mono
    (fun x (hx : t < w x) ↦ by_contra fun hxU ↦ (lt_of_le_of_lt ht hx).ne' (hw_Uc x hxU)) hU_fin
  have hVK_le : ∀ t ∈ Ico (0 : ℝ) 1, V_K ≤ V t := fun t ht ↦
    measureReal_mono (fun x hx ↦ by change t < w x; rw [hw_K x hx]; exact ht.2)
      (ne_top_of_le_ne_top hU_fin (measure_mono fun x hx ↦
        by_contra fun hxU ↦ (lt_of_le_of_lt ht.1 hx).ne' (hw_Uc x hxU)))
  let α : ℝ := (p - n) / (n * (p - 1)); let γ : ℝ := 1 - α
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hp) (mul_pos (Nat.cast_pos.mpr hn_pos) hp_sub1)
  have hα_lt1 : α < 1 := by
    rw [div_lt_one (mul_pos (Nat.cast_pos.mpr hn_pos) hp_sub1)]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hγ_mul : γ * ((p - 1) / p) = 1 - (n : ℝ)⁻¹ := by
    dsimp [γ, α]; field_simp [(Nat.cast_pos.mpr hn_pos).ne', hp_sub1.ne', hp0.ne']; ring
  let I : ℝ := (∫⁻ x, ρ x ^ p).toReal; have hI_nn : 0 ≤ I := ENNReal.toReal_nonneg
  let C₀ : ℝ := unitSphereArea n * ((p - n) / (p - 1)) ^ (p - 1) *
    ((V_U / Metric.unitBallVolume n) ^ α - (V_K / Metric.unitBallVolume n) ^ α) ^ (1 - p)
  have hdiff_pos : 0 < V_U ^ α - V_K ^ α :=
    sub_pos.mpr (Real.rpow_lt_rpow hVK_pos.le hVK_lt hα_pos)
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
    ⟨hp1, by dsimp [q]; field_simp [hp0.ne', hp_sub1.ne']; ring⟩
  have hC₀_id : C₀ = (n : ℝ) ^ p * Metric.unitBallVolume n ^ (p / n) * α ^ (p - 1) *
      (V_U ^ α - V_K ^ α) ^ (1 - p) := by
    dsimp only [C₀]
    rw [unitSphereArea_eq_mul_unitBallVolume hn_pos, Real.div_rpow measureReal_nonneg hω_pos.le,
      Real.div_rpow measureReal_nonneg hω_pos.le, ← sub_div,
      Real.div_rpow hdiff_pos.le (Real.rpow_nonneg hω_pos.le α),
      div_eq_mul_inv ((V_U ^ α - V_K ^ α) ^ (1 - p)),
      ← Real.rpow_neg (Real.rpow_nonneg hω_pos.le α), ← Real.rpow_mul hω_pos.le,
      show (p - n) / (p - 1) = (n : ℝ) * α by
        dsimp [α]; field_simp [(Nat.cast_pos.mpr hn_pos).ne', hp_sub1.ne'],
      Real.mul_rpow (Nat.cast_nonneg n) hα_pos.le,
      show (n : ℝ) ^ p = (n : ℝ) * (n : ℝ) ^ (p - 1) by
        calc (n : ℝ) ^ p = (n : ℝ) ^ (1 + (p - 1)) := by congr 1; ring
          _ = (n : ℝ) * (n : ℝ) ^ (p - 1) := by
            rw [Real.rpow_add (Nat.cast_pos.mpr hn_pos), Real.rpow_one],
      show Metric.unitBallVolume n ^ (p / n) =
          Metric.unitBallVolume n * Metric.unitBallVolume n ^ (α * -(1 - p)) by
        calc Metric.unitBallVolume n ^ (p / n)
            = Metric.unitBallVolume n ^ (1 + α * -(1 - p)) := by
              congr 1; dsimp [α]; field_simp [(Nat.cast_pos.mpr hn_pos).ne', hp_sub1.ne']; ring
          _ = _ := by rw [Real.rpow_add hω_pos, Real.rpow_one]]
    ring
  suffices hreal : C₀ ≤ I from
    (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal hρ_int.ne)
  have hkey : ∀ T ∈ Ioo (0 : ℝ) 1, ∀ η > 0,
      T ^ p * C₀ ≤ (1 + η) ^ (p * ((n : ℝ) - 1) / n) * I := fun T hT η hη ↦ by
    have hdelta : ∀ δ ∈ Ioo 0 T,
        (T - δ) ^ p * C₀ ≤ (1 + η) ^ (p * ((n : ℝ) - 1) / n) * I := fun δ hδ ↦ by
      obtain ⟨N, hN_gt⟩ := exists_nat_gt (V_U / (η * V_K) * T / δ)
      have hN_pos : 0 < N := by
        by_contra h0; have hN0 := Nat.eq_zero_of_not_pos h0; subst hN0
        have hnn : 0 ≤ V_U / (η * V_K) * T / δ := div_nonneg (mul_nonneg
          (div_nonneg measureReal_nonneg (mul_pos hη hVK_pos).le) hT.1.le) hδ.1.le
        linarith
      let t : ℕ → ℝ := fun j ↦ (j : ℝ) / N * T
      let G : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦
        V (t j) - V (t (j + 1)) ≤ η * V_K
      have ht_nn : ∀ j : ℕ, 0 ≤ t j := fun j ↦
        mul_nonneg (div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg N)) hT.1.le
      have ht_mono : ∀ i j : ℕ, i ≤ j → t i ≤ t j := fun i j hij ↦
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij)
          (Nat.cast_nonneg N)) hT.1.le
      have ht_lt1 : ∀ j ≤ N, t j < 1 := fun j hj ↦ by
        have hjN : (j : ℝ) / N ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr
          (Nat.cast_le.mpr hj)
        dsimp [t]; nlinarith [hT.1, hT.2]
      have hV_anti : ∀ j : Fin N, V (t (j + 1)) ≤ V (t j) := fun j ↦
        measureReal_mono (fun x hx ↦ lt_of_le_of_lt (ht_mono j (j + 1) (Nat.le_succ j)) hx)
          (ne_top_of_le_ne_top hU_fin (measure_mono fun x hx ↦
            by_contra fun hxU ↦ (lt_of_le_of_lt (ht_nn j) hx).ne' (hw_Uc x hxU)))
      have hbad_card : ((Finset.univ \ G).card : ℝ) * (η * V_K) ≤ V_U := by
        calc ((Finset.univ \ G).card : ℝ) * (η * V_K)
            = ∑ _ ∈ Finset.univ \ G, η * V_K := by simp
          _ ≤ ∑ j ∈ Finset.univ \ G, (V (t j) - V (t (j + 1))) := Finset.sum_le_sum fun j hj ↦ by
              have hnot : ¬ (V (t j) - V (t (j + 1)) ≤ η * V_K) := by
                simpa [G] using (Finset.mem_sdiff.mp hj).2
              linarith
          _ ≤ ∑ j : Fin N, (V (t j) - V (t (j + 1))) :=
              Finset.sum_le_univ_sum_of_nonneg fun j ↦ sub_nonneg.mpr (hV_anti j)
          _ = V (t 0) - V (t N) := by
              rw [Fin.sum_univ_eq_sum_range (fun j ↦ V (t j) - V (t (j + 1))),
                Finset.sum_range_sub' (fun j ↦ V (t j)) N]
          _ ≤ V_U := by
              have h0 := hVU_le (t 0) (ht_nn 0)
              have hN_nn : 0 ≤ V (t N) := measureReal_nonneg; linarith
      have hlen_ge : T - δ ≤ ∑ _ ∈ G, T / N := by
        have hbad_le : ((Finset.univ \ G).card : ℝ) ≤ V_U / (η * V_K) :=
          (le_div_iff₀ (mul_pos hη hVK_pos)).mpr hbad_card
        have hpart : (G.card : ℝ) + ((Finset.univ \ G).card : ℝ) = N := by
          have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin N)) G
          rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast (add_comm G.card _ ▸ this)
        have hN_err : V_U / (η * V_K) * (T / N) ≤ δ := by
          rw [mul_div_assoc']
          exact (div_le_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr
            (by rw [mul_comm δ]; exact (div_le_iff₀ hδ.1).mp hN_gt.le)
        have hmul := mul_le_mul_of_nonneg_right hbad_le (div_nonneg hT.1.le (Nat.cast_nonneg N))
        have h1 : (G.card : ℝ) * (T / N) + ((Finset.univ \ G).card : ℝ) * (T / N) = T := by
          rw [← add_mul, hpart]; field_simp [(Nat.cast_pos.mpr hN_pos).ne']
        rw [show ∑ _ ∈ G, (T / N) = (G.card : ℝ) * (T / N) by simp]; linarith
      let fI : Fin N → ℝ := fun j ↦ (∫⁻ x in {x | t j < w x ∧ w x < t (j + 1)}, ρ x ^ p).toReal
      let gV : Fin N → ℝ := fun j ↦ V (t j) ^ α - V (t (j + 1)) ^ α
      have hf_nn : ∀ j, 0 ≤ fI j := fun _ ↦ ENNReal.toReal_nonneg
      have hg_nn : ∀ j : Fin N, 0 ≤ gV j := fun j ↦
        sub_nonneg.mpr (Real.rpow_le_rpow measureReal_nonneg (hV_anti j) hα_pos.le)
      have hsub_j : ∀ j ∈ G, (T / N) * ((n : ℝ) * Metric.unitBallVolume n ^ (n : ℝ)⁻¹) ≤
          (1 + η) ^ ((n : ℝ)⁻¹ * (n - 1)) * α ^ (-((p - 1) / p)) *
            (fI j ^ (1 / p) * gV j ^ ((p - 1) / p)) := fun j hj ↦ by
        have ht_lt : t j < t (j + 1) := by
          dsimp [t]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
          exact div_lt_div_of_pos_right (by push_cast; linarith [hT.1]) (Nat.cast_pos.mpr hN_pos)
        have hj_mem := (Finset.mem_filter.mp hj).2
        have hV_j1_pos : 0 < V (t (j + 1)) := lt_of_lt_of_le hVK_pos
          (hVK_le (t (j + 1)) ⟨ht_nn (j + 1), ht_lt1 (j + 1) j.isLt⟩)
        have hV_ratio : V (t j) ≤ (1 + η) * V (t (j + 1)) := by
          have := mul_le_mul_of_nonneg_left
            (hVK_le (t (j + 1)) ⟨ht_nn (j + 1), ht_lt1 (j + 1) j.isLt⟩) hη.le
          linarith
        have hisop_j := subinterval_holder_isoperimetric hn hp hK_pos hU_bdd hw_lip hw_K hw_Uc
          hρ_meas hρ_int hgrad (ht_nn j) ht_lt (ht_lt1 (j + 1) j.isLt)
        rw [show t (j + 1) - t j = T / N by dsimp [t]; push_cast; ring] at hisop_j
        have hmvt := mvt_rpow_step_le hα_pos hα_lt1 hη hV_j1_pos (hV_anti j) hV_ratio
        have hcancel : V (t (j + 1)) ^ (1 - (n : ℝ)⁻¹) * V (t (j + 1)) ^ (-(1 - (n : ℝ)⁻¹)) = 1 :=
          by rw [← Real.rpow_add hV_j1_pos, add_neg_cancel, Real.rpow_zero]
        have hmul_j : (T / N) * ((n : ℝ) * Metric.unitBallVolume n ^ (n : ℝ)⁻¹) ≤
            fI j ^ (1 / p) * ((V (t j) - V (t (j + 1))) * V (t (j + 1)) ^ (-γ)) ^
              ((p - 1) / p) := by
          have hle := mul_le_mul_of_nonneg_right hisop_j
            (Real.rpow_nonneg hV_j1_pos.le (-(1 - (n : ℝ)⁻¹)))
          rw [Real.mul_rpow (sub_nonneg.mpr (hV_anti j)) (Real.rpow_nonneg hV_j1_pos.le _),
            ← Real.rpow_mul hV_j1_pos.le, neg_mul, hγ_mul, one_div]
          calc (T / N) * ((n : ℝ) * Metric.unitBallVolume n ^ (n : ℝ)⁻¹)
              = T / N * ((n : ℝ) * Metric.unitBallVolume n ^ (n : ℝ)⁻¹ *
                  V (t (j + 1)) ^ (1 - (n : ℝ)⁻¹)) * V (t (j + 1)) ^ (-(1 - (n : ℝ)⁻¹)) := by
                rw [mul_assoc (T / N), mul_assoc ((n : ℝ) * _), hcancel, mul_one]
            _ ≤ _ := by simpa [mul_assoc] using hle
        have hr1 := Real.rpow_le_rpow (mul_nonneg (sub_nonneg.mpr (hV_anti j))
          (Real.rpow_nonneg hV_j1_pos.le _)) hmvt (div_nonneg hp_sub1.le hp0.le)
        rw [Real.mul_rpow (Real.rpow_nonneg (by linarith) _) (div_nonneg (hg_nn j) hα_pos.le),
          Real.div_rpow (hg_nn j) hα_pos.le, div_eq_mul_inv (gV j ^ _),
          ← Real.rpow_mul (by linarith), hγ_mul, ← Real.rpow_neg hα_pos.le,
          show (1 - (n : ℝ)⁻¹) = (n : ℝ)⁻¹ * ((n : ℝ) - 1) by
            field_simp [(Nat.cast_pos.mpr hn_pos).ne']] at hr1
        exact hmul_j.trans ((mul_le_mul_of_nonneg_left hr1
          (Real.rpow_nonneg (hf_nn j) _)).trans_eq (by ring))
      have hsum_step : (∑ _ ∈ G, (T / N)) * ((n : ℝ) * Metric.unitBallVolume n ^ (n : ℝ)⁻¹) ≤
          (1 + η) ^ ((n : ℝ)⁻¹ * (n - 1)) * α ^ (-((p - 1) / p)) *
            ∑ j ∈ G, fI j ^ (1 / p) * gV j ^ ((p - 1) / p) := by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_le_sum hsub_j
      have hholder_sum : ∑ j ∈ G, fI j ^ (1 / p) * gV j ^ ((p - 1) / p) ≤
          (∑ j ∈ G, fI j) ^ (1 / p) * (∑ j ∈ G, gV j) ^ ((p - 1) / p) := by
        have hh := Real.inner_le_Lp_mul_Lq_of_nonneg G
          (f := fun j ↦ fI j ^ (1 / p)) (g := fun j ↦ gV j ^ ((p - 1) / p)) hpq
          (fun j _ ↦ Real.rpow_nonneg (hf_nn j) _) (fun j _ ↦ Real.rpow_nonneg (hg_nn j) _)
        have hf_eq : ∑ j ∈ G, (fI j ^ (1 / p)) ^ p = ∑ j ∈ G, fI j := Finset.sum_congr rfl
          fun j _ ↦ by rw [← Real.rpow_mul (hf_nn j), one_div_mul_cancel hp0.ne', Real.rpow_one]
        have hg_eq : ∑ j ∈ G, (gV j ^ ((p - 1) / p)) ^ q = ∑ j ∈ G, gV j :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [← Real.rpow_mul (hg_nn j),
              show (p - 1) / p * q = 1 by dsimp [q]; field_simp [hp0.ne', hp_sub1.ne'],
              Real.rpow_one]
        rwa [hf_eq, hg_eq, show (1 : ℝ) / q = (p - 1) / p by dsimp [q]; rw [one_div_div]] at hh
      have hsum_fI : ∑ j ∈ G, fI j ≤ I := by
        let S : Fin N → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦
          {x | t j < w x ∧ w x < t (j + 1)}
        have hS_disj : Set.PairwiseDisjoint (↑G) S := fun i _ j _ hij ↦ by
          change Disjoint (S i) (S j); rw [Set.disjoint_left]; intro x hxi hxj
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · linarith [hxi.2, hxj.1, ht_mono (i + 1) j (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))]
          · linarith [hxj.2, hxi.1, ht_mono (j + 1) i (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))]
        have hlint_sum : (∑ j ∈ G, ∫⁻ x in S j, ρ x ^ p) ≤ ∫⁻ x, ρ x ^ p := by
          rw [← lintegral_biUnion_finset hS_disj fun j _ ↦
            (measurableSet_lt measurable_const hw_lip.continuous.measurable).inter
              (measurableSet_lt hw_lip.continuous.measurable measurable_const)]
          exact setLIntegral_le_lintegral _ _
        rw [show ∑ j ∈ G, fI j = (∑ j ∈ G, ∫⁻ x in S j, ρ x ^ p).toReal from
          (ENNReal.toReal_sum fun j _ ↦
            ((setLIntegral_le_lintegral _ _).trans_lt hρ_int).ne).symm]
        exact ENNReal.toReal_mono hρ_int.ne hlint_sum
      have hsum_gV : ∑ j ∈ G, gV j ≤ V_U ^ α - V_K ^ α := by
        calc ∑ j ∈ G, gV j ≤ ∑ j : Fin N, gV j := Finset.sum_le_univ_sum_of_nonneg hg_nn
          _ = V (t 0) ^ α - V (t N) ^ α := by
              rw [Fin.sum_univ_eq_sum_range (fun j ↦ V (t j) ^ α - V (t (j + 1)) ^ α),
                Finset.sum_range_sub' (fun j ↦ V (t j) ^ α) N]
          _ ≤ V_U ^ α - V_K ^ α := by
              have h0 := Real.rpow_le_rpow measureReal_nonneg (hVU_le (t 0) (ht_nn 0)) hα_pos.le
              have hN := Real.rpow_le_rpow hVK_pos.le
                (hVK_le (t N) ⟨ht_nn N, ht_lt1 N le_rfl⟩) hα_pos.le
              linarith
      have hmain : (T - δ) * ((n : ℝ) * Metric.unitBallVolume n ^ (n : ℝ)⁻¹) ≤
          (1 + η) ^ ((n : ℝ)⁻¹ * (n - 1)) * α ^ (-((p - 1) / p)) *
            (I ^ (1 / p) * (V_U ^ α - V_K ^ α) ^ ((p - 1) / p)) := by
        have hleft := mul_le_mul_of_nonneg_right hlen_ge (by positivity :
          0 ≤ (n : ℝ) * Metric.unitBallVolume n ^ (n : ℝ)⁻¹)
        have hpos_c : 0 ≤ (1 + η) ^ ((n : ℝ)⁻¹ * (n - 1)) * α ^ (-((p - 1) / p)) := by positivity
        have hright2 := mul_le_mul
          (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦ hf_nn j) hsum_fI
            (one_div_nonneg.mpr hp0.le))
          (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦ hg_nn j) hsum_gV
            (div_nonneg hp_sub1.le hp0.le))
          (Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ hg_nn j) _) (Real.rpow_nonneg hI_nn _)
        exact hleft.trans (hsum_step.trans ((mul_le_mul_of_nonneg_left hholder_sum hpos_c).trans
          (mul_le_mul_of_nonneg_left hright2 hpos_c)))
      have hpow_main := Real.rpow_le_rpow (mul_nonneg (sub_pos.mpr hδ.2).le (by positivity))
        hmain hp0.le
      rw [Real.mul_rpow (sub_pos.mpr hδ.2).le (by positivity),
        Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hω_pos.le _),
        ← Real.rpow_mul hω_pos.le, inv_mul_eq_div, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg hI_nn _) (Real.rpow_nonneg hdiff_pos.le _),
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul hα_pos.le, ← Real.rpow_mul hI_nn,
        ← Real.rpow_mul hdiff_pos.le, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one,
        div_mul_cancel₀ _ hp0.ne', neg_mul, div_mul_cancel₀ _ hp0.ne',
        show (n : ℝ)⁻¹ * ((n : ℝ) - 1) * p = p * ((n : ℝ) - 1) / n by ring] at hpow_main
      have hscaled := mul_le_mul_of_nonneg_right hpow_main
        (mul_pos (Real.rpow_pos_of_pos hα_pos (p - 1))
          (Real.rpow_pos_of_pos hdiff_pos (1 - p))).le
      have hαc : α ^ (-(p - 1)) * α ^ (p - 1) = 1 := by
        rw [← Real.rpow_add hα_pos, neg_add_cancel, Real.rpow_zero]
      have hAc : (V_U ^ α - V_K ^ α) ^ (p - 1) * (V_U ^ α - V_K ^ α) ^ (1 - p) = 1 := by
        rw [← Real.rpow_add hdiff_pos, show (p - 1) + (1 - p) = 0 by ring, Real.rpow_zero]
      calc (T - δ) ^ p * C₀
          = (T - δ) ^ p * ((n : ℝ) ^ p * Metric.unitBallVolume n ^ (p / n)) *
              (α ^ (p - 1) * (V_U ^ α - V_K ^ α) ^ (1 - p)) := by rw [hC₀_id]; ring
        _ ≤ ((1 + η) ^ (p * ((n : ℝ) - 1) / n) * α ^ (-(p - 1)) *
              (I * (V_U ^ α - V_K ^ α) ^ (p - 1))) *
              (α ^ (p - 1) * (V_U ^ α - V_K ^ α) ^ (1 - p)) := hscaled
        _ = (1 + η) ^ (p * ((n : ℝ) - 1) / n) * I * (α ^ (-(p - 1)) * α ^ (p - 1)) *
              ((V_U ^ α - V_K ^ α) ^ (p - 1) * (V_U ^ α - V_K ^ α) ^ (1 - p)) := by ring
        _ = (1 + η) ^ (p * ((n : ℝ) - 1) / n) * I := by rw [hαc, hAc, mul_one, mul_one]
    have hcont_δ : ContinuousAt (fun δ : ℝ ↦ (T - δ) ^ p * C₀) 0 :=
      (((continuousAt_const.sub continuousAt_id).rpow_const (by simpa using Or.inl hT.1.ne')).mul
        continuousAt_const)
    simpa using le_of_tendsto (hcont_δ.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hT.1) fun δ hδ ↦ hdelta δ hδ)
  have hT_lim : ∀ η > 0, C₀ ≤ (1 + η) ^ (p * ((n : ℝ) - 1) / n) * I := fun η hη ↦ by
    have hcont_T : ContinuousAt (fun T : ℝ ↦ T ^ p * C₀) 1 :=
      (continuousAt_id.rpow_const (Or.inl one_ne_zero)).mul continuousAt_const
    simpa using le_of_tendsto (hcont_T.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun T hT ↦ hkey T hT η hη)
  have hcont_η : ContinuousAt (fun η : ℝ ↦ (1 + η) ^ (p * ((n : ℝ) - 1) / n) * I) 0 :=
    ((continuousAt_const.add continuousAt_id).rpow_const (by simp)).mul continuousAt_const
  simpa using ge_of_tendsto (hcont_η.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)
      fun η hη ↦ hT_lim η hη)

/-- **Maz'ya--Gehring--Kruglikov condenser isoperimetric inequality for continuous admissible
densities.** For $p > n \ge 2$, a compact set $K \subseteq U$ of positive Lebesgue measure inside
a bounded connected open set $U \subseteq \mathbb{R}^n$, and any continuous finite density
$\rho \in \mathrm{Adm}(\Gamma(K, \partial U, U))$,
\[
  \omega_{n-1} \left(\frac{p-n}{p-1}\right)^{p-1}
  \left(\left(\frac{|U|}{\omega_n}\right)^{\frac{p-n}{n(p-1)}}
    - \left(\frac{|K|}{\omega_n}\right)^{\frac{p-n}{n(p-1)}}\right)^{1-p}
  \le \int_{\mathbb{R}^n} \rho^p \, dm.
\] -/
theorem continuous_admissible_condenser_isoperimetric {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : (n : ℝ) < p) {K U : Set (EuclideanSpace ℝ (Fin n))}
    (hK_cpt : IsCompact K) (hK_pos : 0 < volume K)
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (hU_bdd : Bornology.IsBounded U)
    (hKU : K ⊆ U) {ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hρ_meas : Measurable ρ)
    (hρ_cont : Continuous (fun x ↦ (ρ x).toReal)) (hρ_fin : ∀ x, ρ x ≠ ⊤)
    (hρ_adm : ρ ∈ admissibleDensities (Metric.connectingCurves K (frontier U) U)) :
    ENNReal.ofReal (unitSphereArea n * ((p - n) / (p - 1)) ^ (p - 1) *
      ((volume.real U / Metric.unitBallVolume n) ^ ((p - n) / (n * (p - 1))) -
       (volume.real K / Metric.unitBallVolume n) ^ ((p - n) / (n * (p - 1)))) ^ (1 - p)) ≤
      ∫⁻ x, ρ x ^ p := by
  rcases eq_or_lt_of_le (le_top : ∫⁻ x, ρ x ^ p ≤ ⊤) with htop | hρ_int
  · rw [htop]; exact le_top
  obtain ⟨w, L, hw_lip, _, _, hw_K, hw_Uc, hgrad⟩ := condenserPotential_props (by omega)
    hK_pos hU_open hU_conn hU_bdd hKU hρ_cont hρ_fin hρ_adm
  exact grid_partition_condenser_bound hn hp hK_pos hU_bdd hKU
    (volume_real_sdiff_pos_of_open_conn (by omega) hK_cpt hU_open hU_conn hU_bdd hKU)
    hw_lip hw_K hw_Uc hρ_meas hρ_int hgrad

end CoareaIsoperimetry

section MollificationAndModulus

private lemma curveELIntegral_sub_const {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (hγ : Metric.IsRectifiableCurve γ) :
    Metric.IsRectifiableCurve (fun t ↦ γ t - z) ∧
      curveELIntegral ρ (fun t ↦ γ t - z) = curveELIntegral (fun x ↦ ρ (x - z)) γ := by
  have hev : ∀ s : Set ℝ, eVariationOn (fun t ↦ γ t - z) s = eVariationOn γ s := fun s ↦ by
    refine le_antisymm ?_ ?_
    · calc eVariationOn (fun t ↦ γ t - z) s
          = eVariationOn ((fun x ↦ x - z) ∘ γ) s := rfl
        _ ≤ ↑(1 : ℝ≥0) * eVariationOn γ s :=
            ((LipschitzWith.of_dist_le_mul (K := 1)
              (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x - z) fun x y ↦ by simp).lipschitzOnWith
              (s := univ)).comp_eVariationOn_le (mapsTo_univ γ s)
        _ = eVariationOn γ s := by rw [ENNReal.coe_one, one_mul]
    · have h2 := ((LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by simp :
        LipschitzWith 1 fun x : EuclideanSpace ℝ (Fin n) ↦ x + z).lipschitzOnWith
        (s := univ)).comp_eVariationOn_le (mapsTo_univ (fun t ↦ γ t - z) s)
      simpa [Function.comp_def] using h2
  have hη : Metric.IsRectifiableCurve (fun t ↦ γ t - z) :=
    ⟨hγ.1.sub continuousOn_const, by rw [BoundedVariationOn, hev]; exact hγ.2⟩
  have hv : ∀ t ∈ Icc (0 : ℝ) 1,
      variationOnFromTo (fun u ↦ γ u - z) (Icc 0 1) 0 t = variationOnFromTo γ (Icc 0 1) 0 t :=
    fun t ht ↦ by
      rw [variationOnFromTo.eq_of_le _ _ ht.1, variationOnFromTo.eq_of_le _ _ ht.1, hev]
  have hnp := hη.eqOn_naturalParameterization
    (g := fun s ↦ naturalParameterization γ (Icc 0 1) 0 s - z) fun t ht ↦ by
      simp [Function.comp_apply, hv t ht, hγ.naturalParameterization_variationOnFromTo ht]
  refine ⟨hη, ?_⟩
  rw [hη.curveELIntegral_eq, hγ.curveELIntegral_eq, hev (Icc 0 1)]
  exact setLIntegral_congr_fun measurableSet_Icc fun s hs ↦
    congrArg ρ (hnp (by rwa [hev])).symm

private lemma kuratowski_condenser_minorized {n : ℕ}
    {U₁ V₂ : Set (EuclideanSpace ℝ (Fin n))} (hV₂_open : IsOpen V₂) (hU₁V₂ : closure U₁ ⊆ V₂) :
    Metric.CurveFamilyMinorized (Metric.connectingCurves U₁ V₂ᶜ univ)
      (Metric.connectingCurves (frontier U₁) (frontier V₂) (V₂ \ closure U₁)) := by
  have h1 := Metric.curveFamilyMinorized_connectingCurves_exit (D := univ) hV₂_open
    (subset_closure.trans hU₁V₂) disjoint_compl_left
  rw [inter_univ] at h1
  have h2 := Metric.curveFamilyMinorized_connectingCurves_entrance (E := U₁) (F := frontier V₂)
    (D := V₂) isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
    fun y hy hcl ↦ hy.2 (by rw [hV₂_open.interior_eq]; exact hU₁V₂ hcl)
  have h3 := Metric.curveFamilyMinorized_connectingCurves_mono
    (E₁ := frontier (closure U₁)ᶜ) (E₂ := frontier U₁) (F₁ := frontier V₂) (F₂ := frontier V₂)
    (D₁ := (closure U₁)ᶜ ∩ V₂) (D₂ := V₂ \ closure U₁)
    (by rw [frontier_compl]; exact frontier_closure_subset) Subset.rfl
    (by rw [inter_comm, Set.sdiff_eq])
  exact (h1.trans h2).trans h3

private lemma mollify_rpow_lintegral_le {n : ℕ} {p : ℝ} (hp1 : 1 < p)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) {ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hρ_meas : Measurable ρ) :
    (∫⁻ z, ENNReal.ofReal (φ.normed volume z)) = 1 ∧
      (∀ y, (∫⁻ z, ENNReal.ofReal (φ.normed volume z) * ρ (y - z)) ≤
        (∫⁻ z, ENNReal.ofReal (φ.normed volume z) * ρ (y - z) ^ p) ^ (1 / p)) ∧
      (∫⁻ y, (∫⁻ z, ENNReal.ofReal (φ.normed volume z) * ρ (y - z)) ^ p ≤ ∫⁻ x, ρ x ^ p) := by
  let k : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (φ.normed volume z)
  have hk_meas : Measurable k := φ.continuous_normed.measurable.ennreal_ofReal
  have hk_int : ∫⁻ z, k z = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
      (Filter.Eventually.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]
  have hp0 := zero_lt_one.trans hp1
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
    ⟨hp1, by dsimp [q]; field_simp [hp0.ne', (sub_pos.mpr hp1).ne']; ring⟩
  have hq0 : 0 < q := hpq.symm.pos
  have hpt : ∀ y, (∫⁻ z, k z * ρ (y - z)) ≤ (∫⁻ z, k z * ρ (y - z) ^ p) ^ (1 / p) := fun y ↦ by
    have hsplit : ∀ z, k z * ρ (y - z) = (k z ^ p⁻¹ * ρ (y - z)) * k z ^ q⁻¹ := fun z ↦ by
      rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ (inv_nonneg.mpr hp0.le)
        (inv_nonneg.mpr hq0.le), hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
    have hm1 : Measurable (fun z ↦ k z ^ p⁻¹ * ρ (y - z)) :=
      (hk_meas.pow_const p⁻¹).mul (hρ_meas.comp (measurable_const.sub measurable_id))
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hm1.aemeasurable
      (hk_meas.pow_const q⁻¹).aemeasurable
    have hlhs : ∫⁻ z, (k z ^ p⁻¹ * ρ (y - z)) ^ p = ∫⁻ z, k z * ρ (y - z) ^ p :=
      lintegral_congr fun z ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
    have hrhs : ∫⁻ z, (k z ^ q⁻¹) ^ q = 1 := by
      simpa [← ENNReal.rpow_mul, inv_mul_cancel₀ hq0.ne'] using hk_int
    simpa [← hsplit, hlhs, hrhs, ENNReal.one_rpow] using hh
  refine ⟨hk_int, hpt, ?_⟩
  have hpow : ∀ y, (∫⁻ z, k z * ρ (y - z)) ^ p ≤ ∫⁻ z, k z * ρ (y - z) ^ p := fun y ↦
    (ENNReal.rpow_le_rpow (hpt y) hp0.le).trans_eq
      (by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one])
  have hprod_meas : Measurable (Function.uncurry fun y z ↦ k z * ρ (y - z) ^ p) :=
    (hk_meas.comp measurable_snd).mul
      ((hρ_meas.comp (measurable_fst.sub measurable_snd)).pow_const p)
  calc ∫⁻ y, (∫⁻ z, k z * ρ (y - z)) ^ p
      ≤ ∫⁻ y, ∫⁻ z, k z * ρ (y - z) ^ p := lintegral_mono hpow
    _ = ∫⁻ z, ∫⁻ y, k z * ρ (y - z) ^ p := lintegral_lintegral_swap hprod_meas.aemeasurable
    _ = ∫⁻ z, k z * ∫⁻ x, ρ x ^ p := lintegral_congr fun z ↦ by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self (fun y ↦ ρ y ^ p) z]
    _ = (∫⁻ z, k z) * ∫⁻ x, ρ x ^ p := lintegral_mul_const _ hk_meas
    _ = ∫⁻ x, ρ x ^ p := by rw [hk_int, one_mul]

private lemma mollify_lipschitz_finite {n : ℕ} {p : ℝ} (hp1 : 1 < p)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) {ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hρ_meas : Measurable ρ) (hρ_int : ∫⁻ x, ρ x ^ p < ⊤) :
    let ρ_ε : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
      fun y ↦ ∫⁻ z, ENNReal.ofReal (φ.normed volume z) * ρ (y - z)
    (∀ y, ρ_ε y ≠ ⊤) ∧ Continuous (fun y ↦ (ρ_ε y).toReal) ∧ Measurable ρ_ε := by
  intro ρ_ε
  let k : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (φ.normed volume z)
  have hk_meas : Measurable k := φ.continuous_normed.measurable.ennreal_ofReal
  obtain ⟨_, hpt, _⟩ := mollify_rpow_lintegral_le hp1 φ hρ_meas
  have hfin : ∀ y, ρ_ε y ≠ ⊤ := fun y ↦ by
    let C : ℝ := 1 / volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) φ.rIn)
    have hint_lt : ∫⁻ z, k z * ρ (y - z) ^ p < ⊤ := by
      calc ∫⁻ z, k z * ρ (y - z) ^ p
          ≤ ∫⁻ z, ENNReal.ofReal C * ρ (y - z) ^ p := lintegral_mono fun z ↦ by
            dsimp only [k, C]
            exact mul_le_mul_left
              (ENNReal.ofReal_le_ofReal (φ.normed_le_div_measure_closedBall_rIn volume z)) _
        _ = ENNReal.ofReal C * ∫⁻ x, ρ x ^ p := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_sub_left_eq_self (fun x ↦ ρ x ^ p) y]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hρ_int
    exact ((hpt y).trans_lt (ENNReal.rpow_lt_top_of_nonneg
      (one_div_nonneg.mpr (zero_lt_one.trans hp1).le) hint_lt.ne)).ne
  obtain ⟨C_lip, hC_lip⟩ := (φ.contDiff_normed (μ := volume)).lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport_normed one_ne_zero
  have hcont : Continuous (fun y ↦ (ρ_ε y).toReal) := continuous_iff_continuousAt.mpr fun y₀ ↦ by
    let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall y₀ (φ.rOut + 1)
    let q := p / (p - 1); have hp0 := zero_lt_one.trans hp1
    have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
      ⟨hp1, by dsimp [q]; field_simp [hp0.ne', (sub_pos.mpr hp1).ne']; ring⟩
    have hB_int : ∫⁻ x in B, ρ x < ⊤ := by
      have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) hpq
        hρ_meas.aemeasurable aemeasurable_one
      simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
        MeasurableSet.univ, Measure.restrict_apply, univ_inter] at hh
      exact hh.trans_lt (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le)
          ((setLIntegral_le_lintegral _ _).trans_lt hρ_int).ne)
        (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hpq.symm.pos.le)
          (isCompact_closedBall y₀ (φ.rOut + 1)).measure_lt_top.ne))
    let M₀ : ℝ := (C_lip : ℝ) * (∫⁻ x in B, ρ x).toReal
    have hM₀_nn : 0 ≤ M₀ := mul_nonneg C_lip.coe_nonneg ENNReal.toReal_nonneg
    have hsub_le : ∀ y₁ ∈ Metric.ball y₀ 1, ∀ y₂ ∈ Metric.ball y₀ 1,
        (ρ_ε y₁).toReal - (ρ_ε y₂).toReal ≤ M₀ * dist y₁ y₂ := fun y₁ hy₁ y₂ hy₂ ↦ by
      have hrewrite : ∀ y, ρ_ε y = ∫⁻ x, k (y - x) * ρ x := fun y ↦ by
        dsimp only [ρ_ε, k]
        simpa [sub_sub_cancel] using lintegral_sub_left_eq_self (μ := volume)
          (fun x ↦ ENNReal.ofReal (φ.normed volume (y - x)) * ρ x) y
      have hsupp : ∀ y ∈ Metric.ball y₀ 1, ∀ x ∉ B, φ.normed volume (y - x) = 0 :=
        fun y hy x hxB ↦ by_contra fun hne ↦ by
          have hmem := subset_tsupport _ hne
          rw [φ.tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm,
            dist_comm] at hmem
          exact hxB (Metric.mem_closedBall.mpr
            (by linarith [dist_triangle x y y₀, Metric.mem_ball.mp hy]))
      have hpt_le : ∀ x, k (y₁ - x) * ρ x ≤ k (y₂ - x) * ρ x +
          ENNReal.ofReal ((C_lip : ℝ) * dist y₁ y₂) * (B.indicator 1 x * ρ x) := fun x ↦ by
        by_cases hxB : x ∈ B
        · have hd := hC_lip.dist_le_mul (y₁ - x) (y₂ - x)
          rw [Real.dist_eq, show dist (y₁ - x) (y₂ - x) = dist y₁ y₂ by simp] at hd
          have hof : ENNReal.ofReal (φ.normed volume (y₁ - x)) ≤
              ENNReal.ofReal (φ.normed volume (y₂ - x)) +
                ENNReal.ofReal ((C_lip : ℝ) * dist y₁ y₂) :=
            (ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hd).2])).trans
              ENNReal.ofReal_add_le
          rw [Set.indicator_of_mem hxB, Pi.one_apply, one_mul]
          exact (mul_le_mul' hof (le_refl (ρ x))).trans_eq (add_mul _ _ _)
        · rw [Set.indicator_of_notMem hxB, zero_mul, mul_zero, add_zero]
          simp [k, hsupp y₁ hy₁ x hxB]
      have hint_mono := (lintegral_mono (μ := volume) hpt_le).trans_eq
        (lintegral_add_left (μ := volume)
          ((hk_meas.comp (measurable_const.sub measurable_id)).mul hρ_meas) _)
      dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, id_eq] at hint_mono
      have hB_ind : (∫⁻ a, B.indicator 1 a * ρ a) = ∫⁻ a in B, ρ a := by
        rw [← lintegral_indicator measurableSet_closedBall]
        dsimp only [B]
        exact lintegral_congr fun x ↦ by
          by_cases hx : x ∈ Metric.closedBall y₀ (φ.rOut + 1)
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx]
      rw [← hrewrite y₁, ← hrewrite y₂, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        hB_ind] at hint_mono
      have htop_rhs : ρ_ε y₂ + ENNReal.ofReal ((C_lip : ℝ) * dist y₁ y₂) * ∫⁻ x in B, ρ x ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hfin y₂, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_int.ne⟩
      have htoReal := ENNReal.toReal_mono htop_rhs hint_mono
      rw [ENNReal.toReal_add (hfin y₂) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_int.ne),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg C_lip.coe_nonneg dist_nonneg)]
        at htoReal
      linarith [show (C_lip : ℝ) * dist y₁ y₂ * (∫⁻ x in B, ρ x).toReal = M₀ * dist y₁ y₂ by
        dsimp [M₀]; ring]
    have hcont_on : ContinuousOn (fun y ↦ (ρ_ε y).toReal) (Metric.ball y₀ 1) :=
      (LipschitzOnWith.of_dist_le_mul (K := ⟨M₀, hM₀_nn⟩) fun y₁ hy₁ y₂ hy₂ ↦ by
        rw [Real.dist_eq, abs_sub_le_iff]
        exact ⟨hsub_le y₁ hy₁ y₂ hy₂,
          by rw [dist_comm]; exact hsub_le y₂ hy₂ y₁ hy₁⟩).continuousOn
    exact hcont_on.continuousAt (Metric.ball_mem_nhds y₀ one_pos)
  exact ⟨hfin, hcont, (show ρ_ε = fun y ↦ ENNReal.ofReal (ρ_ε y).toReal from
    funext fun y ↦ (ENNReal.ofReal_toReal (hfin y)).symm) ▸
    (ENNReal.continuous_ofReal.comp hcont).measurable⟩

private lemma mollify_admissible_condenser {n : ℕ}
    {K₁ U₁ V₂ U₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hK₁_cpt : IsCompact K₁) (hU₁_open : IsOpen U₁) (hK₁U₁ : K₁ ⊆ U₁)
    (hV₂_open : IsOpen V₂) (hU₁V₂ : closure U₁ ⊆ V₂)
    (hU₂_open : IsOpen U₂) (hU₂_bdd : Bornology.IsBounded U₂) (hV₂U₂ : closure V₂ ⊆ U₂) :
    ∃ ε > 0, ∀ (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))), φ.rOut = ε →
      ∀ {ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞},
        ρ ∈ admissibleDensities
          (Metric.connectingCurves (frontier U₁) (frontier V₂) (V₂ \ closure U₁)) →
        (∀ γ ∈ Metric.connectingCurves K₁ (frontier U₂) U₂, Metric.IsRectifiableCurve γ →
          1 ≤ curveELIntegral
            (fun y ↦ ∫⁻ z, ENNReal.ofReal (φ.normed volume z) * ρ (y - z)) γ) := by
  obtain ⟨ε₁, hε₁, hth₁⟩ := hK₁_cpt.exists_thickening_subset_open hU₁_open hK₁U₁
  have hU₂_cl_cpt := Metric.isCompact_of_isClosed_isBounded isClosed_closure hU₂_bdd.closure
  obtain ⟨ε₂, hε₂, hth₂⟩ := (hU₂_cl_cpt.of_isClosed_subset isClosed_closure
    (hV₂U₂.trans subset_closure)).exists_thickening_subset_open hU₂_open hV₂U₂
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun φ hφ {ρ} hρ_adm γ hγ hrect ↦ ?_⟩
  let k : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (φ.normed volume z)
  have hk_meas : Measurable k := φ.continuous_normed.measurable.ennreal_ofReal
  have hk_int : ∫⁻ z, k z = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
      (Filter.Eventually.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]
  set L := (eVariationOn γ (Icc 0 1)).toReal
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    naturalParameterization γ (Icc 0 1) 0 (max 0 (min s L))
  have hγ₁_cont : Continuous γ₁ :=
    hrect.lipschitzOnWith_naturalParameterization.continuousOn.comp_continuous
      (continuous_const.max (continuous_id.min continuous_const)) fun s ↦
        ⟨le_max_left _ _, max_le ENNReal.toReal_nonneg (min_le_right _ _)⟩
  have hprod_meas : Measurable (Function.uncurry fun s z ↦ k z * ρ (γ₁ s - z)) :=
    (hk_meas.comp measurable_snd).mul
      (hρ_adm.1.comp ((hγ₁_cont.measurable.comp measurable_fst).sub measurable_snd))
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Icc 0 L)) (ν := volume)
    hprod_meas.aemeasurable
  have hcongr_el : curveELIntegral (fun y ↦ ∫⁻ z, k z * ρ (y - z)) γ =
      ∫⁻ s in Icc (0 : ℝ) L, ∫⁻ z, k z * ρ (γ₁ s - z) := by
    rw [hrect.curveELIntegral_eq]
    exact setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
      dsimp only [γ₁]; rw [min_eq_left hs.2, max_eq_right hs.1]
  have hel_z : ∀ z, (∫⁻ s in Icc (0 : ℝ) L, k z * ρ (γ₁ s - z)) =
      k z * curveELIntegral (fun x ↦ ρ (x - z)) γ := fun z ↦ by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hrect.curveELIntegral_eq]
    exact congrArg (k z * ·) (setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
      dsimp only [γ₁]; rw [min_eq_left hs.2, max_eq_right hs.1])
  have hsub_adm := admissibleDensities_subset_of_minorized
    (kuratowski_condenser_minorized hV₂_open hU₁V₂) hρ_adm
  have hball_adm : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) φ.rOut,
      1 ≤ curveELIntegral (fun x ↦ ρ (x - z)) γ := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right, hφ] at hz
    have h0 : γ 0 - z ∈ U₁ := hth₁ (Metric.mem_thickening_iff.mpr ⟨γ 0, hγ.2.1, by
      rw [dist_eq_norm, show γ 0 - z - γ 0 = -z by abel, norm_neg]
      exact hz.trans_le (min_le_left _ _)⟩)
    have h1 : γ 1 - z ∈ V₂ᶜ := fun hV₂ ↦ by
      have hmemU₂ : γ 1 ∈ U₂ := hth₂ (Metric.mem_thickening_iff.mpr
        ⟨γ 1 - z, subset_closure hV₂, by
          rw [dist_eq_norm, sub_sub_cancel]
          exact hz.trans_le (min_le_right _ _)⟩)
      rw [← hU₂_open.interior_eq] at hmemU₂
      exact hγ.2.2.1.2 hmemU₂
    obtain ⟨hη_rect, hη_eq⟩ := curveELIntegral_sub_const γ z ρ hrect
    rw [← hη_eq]
    exact hsub_adm.2 (fun t ↦ γ t - z) ⟨hη_rect.1, h0, h1, fun _ _ ↦ trivial⟩ hη_rect
  rw [hcongr_el, hswap]
  calc (1 : ℝ≥0∞) = ∫⁻ z, k z := hk_int.symm
    _ ≤ ∫⁻ z, k z * curveELIntegral (fun x ↦ ρ (x - z)) γ := lintegral_mono fun z ↦ by
        by_cases hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) φ.rOut
        · simpa using mul_le_mul' (le_refl (k z)) (hball_adm z hz)
        · have hz0 : φ.normed volume z = 0 := by
            rw [← φ.support_normed_eq (μ := volume)] at hz
            exact Function.notMem_support.mp hz
          simp [k, hz0]
    _ = ∫⁻ z, ∫⁻ s in Icc (0 : ℝ) L, k z * ρ (γ₁ s - z) := lintegral_congr fun z ↦ (hel_z z).symm

/-- **Maz'ya--Gehring--Kruglikov condenser isoperimetric inequality for the $p$-modulus.** For
$p > n \ge 2$ and nested open/compact sets $K_1 \subseteq U_1$,
$\overline{U_1} \subseteq V_2$, and $\overline{V_2} \subseteq U_2$ ($U_2$ bounded and connected),
\[
  \omega_{n-1} \left(\frac{p-n}{p-1}\right)^{p-1}
  \left(\left(\frac{|U_2|}{\omega_n}\right)^{\frac{p-n}{n(p-1)}}
    - \left(\frac{|K_1|}{\omega_n}\right)^{\frac{p-n}{n(p-1)}}\right)^{1-p}
  \le M_p\bigl(\Gamma(\partial U_1, \partial V_2, V_2 \setminus \overline{U_1})\bigr).
\] -/
theorem conformalPModulusExt_condenser_isoperimetric {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : (n : ℝ) < p) {K₁ U₁ V₂ U₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hK₁_cpt : IsCompact K₁) (hK₁_pos : 0 < volume K₁)
    (hU₁_open : IsOpen U₁) (hK₁U₁ : K₁ ⊆ U₁)
    (hV₂_open : IsOpen V₂) (hU₁V₂ : closure U₁ ⊆ V₂)
    (hU₂_open : IsOpen U₂) (hU₂_conn : IsConnected U₂) (hU₂_bdd : Bornology.IsBounded U₂)
    (hV₂U₂ : closure V₂ ⊆ U₂) :
    ENNReal.ofReal (unitSphereArea n * ((p - n) / (p - 1)) ^ (p - 1) *
      ((volume.real U₂ / Metric.unitBallVolume n) ^ ((p - n) / (n * (p - 1))) -
       (volume.real K₁ / Metric.unitBallVolume n) ^ ((p - n) / (n * (p - 1)))) ^ (1 - p)) ≤
      conformalPModulusExt n p
        (Metric.connectingCurves (frontier U₁) (frontier V₂) (V₂ \ closure U₁)) := by
  have hp1 : 1 < p := lt_trans (by exact_mod_cast (by omega : 1 < n)) hp
  obtain ⟨ε, hε_pos, hε_adm⟩ := mollify_admissible_condenser hK₁_cpt hU₁_open hK₁U₁ hV₂_open hU₁V₂
    hU₂_open hU₂_bdd hV₂U₂
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨ε / 2, ε, half_pos hε_pos, half_lt_self hε_pos⟩
  rw [conformalPModulusExt_def, curvePModulus_def]
  refine le_sInf ?_; rintro _ ⟨ρ, hρ_adm, rfl⟩
  by_cases htop : (∫⁻ x, ρ x ^ p) = ⊤
  · change _ ≤ ∫⁻ x, ρ x ^ p; rw [htop]; exact le_top
  have hρ_int : ∫⁻ x, ρ x ^ p < ⊤ := lt_top_iff_ne_top.mpr htop
  obtain ⟨hfin, hcont, hmeas⟩ := mollify_lipschitz_finite hp1 φ hρ_adm.1 hρ_int
  have hK₁U₂ : K₁ ⊆ U₂ :=
    hK₁U₁.trans (subset_closure.trans (hU₁V₂.trans (subset_closure.trans hV₂U₂)))
  have hbound := continuous_admissible_condenser_isoperimetric hn hp hK₁_cpt hK₁_pos hU₂_open
    hU₂_conn hU₂_bdd hK₁U₂ hmeas hcont hfin ⟨hmeas, hε_adm φ rfl hρ_adm⟩
  obtain ⟨_, _, hint_le⟩ := mollify_rpow_lintegral_le hp1 φ hρ_adm.1
  exact hbound.trans hint_le

end MollificationAndModulus

end MeasureTheory
