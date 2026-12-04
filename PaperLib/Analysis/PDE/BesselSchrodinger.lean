module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SobolevOperators
public import TauCeti.Analysis.PDE.Schrodinger.Basic

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Bessel-Potential Schrödinger Group and Abstract Duhamel Local Well-Posedness

This module develops abstract Banach-space Duhamel local well-posedness for strongly continuous
isometric groups and constructs the unitary free Schrödinger group, real-linear complex
conjugation, unitary spatial translation group, and continuous Banach-algebra multiplication on
`H^{s}(ℝ) = BesselPotentialSpace ℝ ℂ s 2`.

## Main declarations

* `TauCeti.PDE.IsStronglyContinuousIsometricGroup`,
  `TauCeti.PDE.isStronglyContinuousIsometricGroup_def`,
  `TauCeti.PDE.isStronglyContinuousIsometricGroup_iff`,
  `TauCeti.PDE.IsStronglyContinuousIsometricGroup.continuous_uncurry`,
  `TauCeti.PDE.isStronglyContinuousIsometricGroup_const_id`,
  `TauCeti.PDE.not_isStronglyContinuousIsometricGroup_two_smul_id`
* `TauCeti.PDE.IsDuhamelMildOn`, `TauCeti.PDE.isDuhamelMildOn_def`,
  `TauCeti.PDE.isDuhamelMildOn_iff`, `TauCeti.PDE.duhamelMild_unique_on_Icc`,
  `TauCeti.PDE.existsUnique_duhamelMild_of_localLip`, `TauCeti.PDE.duhamelMild_continuous_dep`
* `TauCeti.PDE.besselSchrodinger`, `TauCeti.PDE.toLp_besselSchrodinger`,
  `TauCeti.PDE.norm_besselSchrodinger`, `TauCeti.PDE.besselSchrodinger_zero`,
  `TauCeti.PDE.besselSchrodinger_add`, `TauCeti.PDE.continuous_besselSchrodinger_apply`,
  `TauCeti.PDE.isStronglyContinuousIsometricGroup_besselSchrodinger`
* `TauCeti.PDE.besselConj`, `TauCeti.PDE.norm_besselConj`, `TauCeti.PDE.besselConj_besselConj`,
  `TauCeti.PDE.toZeroAtInftyCLM_besselConj_apply`
* `TauCeti.PDE.besselTranslate`, `TauCeti.PDE.norm_besselTranslate`,
  `TauCeti.PDE.besselTranslate_zero`, `TauCeti.PDE.besselTranslate_add`,
  `TauCeti.PDE.isStronglyContinuousIsometricGroup_besselTranslate`,
  `TauCeti.PDE.toZeroAtInftyCLM_besselTranslate_apply`
* `TauCeti.PDE.besselMul`, `TauCeti.PDE.besselMul_comm`, `TauCeti.PDE.besselMul_assoc`,
  `TauCeti.PDE.toZeroAtInftyCLM_besselMul_apply`
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology FourierTransform TemperedDistribution BesselPotentialSpace
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace ZeroAtInfty RealInnerProductSpace

namespace TauCeti.PDE

/-! ### Strongly continuous isometric groups and abstract Duhamel local well-posedness -/

section BallLipschitz

variable {E : Type*} [NormedAddCommGroup E]

private theorem continuousOn_ball_of_lip {N : E → E} {R L : ℝ}
    (hLip : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖N x - N y‖ ≤ L * ‖x - y‖) :
    ContinuousOn N (Metric.closedBall (0 : E) R) := by
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  have hL' : 0 < max L 1 := lt_max_of_lt_right zero_lt_one
  refine ⟨ε / max L 1, div_pos hε hL', fun y hy hxy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy; rw [dist_eq_norm] at hxy ⊢
  calc ‖N y - N x‖ ≤ L * ‖y - x‖ := hLip y x hy hx
    _ ≤ max L 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _)
    _ < max L 1 * (ε / max L 1) := mul_lt_mul_of_pos_left hxy hL'
    _ = ε := mul_div_cancel₀ ε hL'.ne'

private theorem gronwall_zero_of_continuousOn_Icc {T L : ℝ} {g : ℝ → ℝ} (hL : 0 ≤ L)
    (hg_cont : ContinuousOn g (Icc 0 T))
    (hbound : ∀ t ∈ Icc 0 T, g t ≤ L * ∫ s in (0 : ℝ)..t, g s) :
    ∀ t ∈ Icc 0 T, g t ≤ 0 := fun t ht ↦ by
  let G : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, g s
  let h : ℝ → ℝ := fun u ↦ L * G u * Real.exp (-L * u)
  have hG_cont : ContinuousOn G (Icc 0 t) := by
    have hint : IntegrableOn g (uIcc 0 t) volume :=
      (hg_cont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).integrableOn_compact
        isCompact_uIcc
    simpa [uIcc_of_le ht.1] using intervalIntegral.continuousOn_primitive_interval hint
  have hh_cont : ContinuousOn h (Icc 0 t) := (continuousOn_const.mul hG_cont).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hh_deriv : ∀ u ∈ Ioo 0 t, HasDerivAt h (L * (g u - L * G u) * Real.exp (-L * u)) u :=
    fun u hu ↦ by
      have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
      have hG_d := intervalIntegral.integral_hasDerivAt_right
        ((hg_cont.mono (Icc_subset_Icc_right (hu.2.le.trans ht.2))).intervalIntegrable_of_Icc
          hu.1.le)
        ((hg_cont.mono hsub).stronglyMeasurableAtFilter isOpen_Ioo u hu)
        (hg_cont.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu) hsub))
      have hexp_d : HasDerivAt (fun s ↦ Real.exp (-L * s)) (-L * Real.exp (-L * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-L)).exp
      convert (hG_d.const_mul L).mul hexp_d using 1; ring
  have hh_le : h t ≤ 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [h, G]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h _ ht_pos hh_cont hh_deriv
      have hc_le : L * (g c - L * G c) * Real.exp (-L * c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hL
          (sub_nonpos.mpr (hbound c ⟨hc.1.le, hc.2.le.trans ht.2⟩))) (Real.exp_pos _).le
      have hsub : h t - h 0 ≤ 0 :=
        (div_nonpos_iff.mp (hslope.symm ▸ hc_le)).elim (fun h1 ↦ by linarith) (fun h2 ↦ h2.1)
      have hh0 : h 0 = 0 := by simp [h, G]
      linarith
  have hexp : Real.exp (-L * t) * Real.exp (L * t) = 1 := by rw [← Real.exp_add]; simp
  refine (hbound t ht).trans ?_
  calc L * G t = h t * Real.exp (L * t) := by dsimp [h]; rw [mul_assoc, hexp, mul_one]
    _ ≤ 0 * Real.exp (L * t) := mul_le_mul_of_nonneg_right hh_le (Real.exp_pos _).le
    _ = 0 := zero_mul _

end BallLipschitz

section AbstractDuhamel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A family `U : ℝ → (E →L[ℂ] E)` is a **strongly continuous isometric group** on a complex normed
space `E` if `U 0 = id`, `U (s + t) = U s ∘L U t`, every `U t` preserves norms, and every orbit
`t ↦ U t x` is continuous. -/
def IsStronglyContinuousIsometricGroup (U : ℝ → (E →L[ℂ] E)) : Prop :=
  U 0 = ContinuousLinearMap.id ℂ E ∧ (∀ s t, U (s + t) = (U s).comp (U t)) ∧
    (∀ t x, ‖U t x‖ = ‖x‖) ∧ (∀ x, Continuous fun t ↦ U t x)

/-- Definitional unfolding of `TauCeti.PDE.IsStronglyContinuousIsometricGroup`. -/
theorem isStronglyContinuousIsometricGroup_def {U : ℝ → (E →L[ℂ] E)} :
    IsStronglyContinuousIsometricGroup U ↔
      U 0 = ContinuousLinearMap.id ℂ E ∧ (∀ s t, U (s + t) = (U s).comp (U t)) ∧
        (∀ t x, ‖U t x‖ = ‖x‖) ∧ (∀ x, Continuous fun t ↦ U t x) := Iff.rfl

@[simp, grind =]
theorem isStronglyContinuousIsometricGroup_iff {U : ℝ → (E →L[ℂ] E)} :
    IsStronglyContinuousIsometricGroup U ↔
      U 0 = ContinuousLinearMap.id ℂ E ∧ (∀ s t, U (s + t) = (U s).comp (U t)) ∧
        (∀ t x, ‖U t x‖ = ‖x‖) ∧ (∀ x, Continuous fun t ↦ U t x) := Iff.rfl

namespace IsStronglyContinuousIsometricGroup

variable {U : ℝ → (E →L[ℂ] E)} (hU : IsStronglyContinuousIsometricGroup U)

include hU in
/-- At `t = 0`, a strongly continuous isometric group is the identity operator. -/
theorem map_zero : U 0 = ContinuousLinearMap.id ℂ E := hU.1

include hU in
theorem zero_apply (x : E) : U 0 x = x := by rw [hU.map_zero, ContinuousLinearMap.id_apply]

include hU in
/-- Group law `U (s + t) = U s ∘L U t`. -/
theorem map_add (s t : ℝ) : U (s + t) = (U s).comp (U t) := hU.2.1 s t

include hU in
theorem add_apply (s t : ℝ) (x : E) : U (s + t) x = U s (U t x) := by
  rw [hU.map_add, ContinuousLinearMap.comp_apply]

include hU in
/-- Isometric property `‖U t x‖ = ‖x‖`. -/
theorem norm_apply (t : ℝ) (x : E) : ‖U t x‖ = ‖x‖ := hU.2.2.1 t x

include hU in
/-- Strong continuity of each orbit `t ↦ U t x`. -/
theorem continuous_apply (x : E) : Continuous fun t ↦ U t x := hU.2.2.2 x

include hU in
theorem sub_apply (t τ : ℝ) (x : E) : U (t - τ) x = U t (U (-τ) x) := by
  rw [sub_eq_add_neg, hU.add_apply]

include hU in
/-- **Joint continuity** of `(t, x) ↦ U t x` for any strongly continuous isometric group. -/
theorem continuous_uncurry : Continuous fun p : ℝ × E ↦ U p.1 p.2 := by
  rw [Metric.continuous_iff]; rintro ⟨t₀, x₀⟩ ε hε
  obtain ⟨δ₁, hδ₁, ht⟩ :=
    Metric.continuousAt_iff.mp (hU.continuous_apply x₀).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun ⟨t, x⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq] at hdist
  have ht_lt : dist t t₀ < δ₁ :=
    (le_max_left _ _).trans_lt (lt_of_lt_of_le hdist (min_le_left _ _))
  have hx_lt : dist x x₀ < ε / 2 :=
    (le_max_right _ _).trans_lt (lt_of_lt_of_le hdist (min_le_right _ _))
  rw [dist_eq_norm, show U t x - U t₀ x₀ = U t (x - x₀) + (U t x₀ - U t₀ x₀) by
    rw [map_sub, sub_add_sub_cancel]]
  calc ‖U t (x - x₀) + (U t x₀ - U t₀ x₀)‖ ≤ ‖x - x₀‖ + dist (U t x₀) (U t₀ x₀) := by
        simpa only [hU.norm_apply, dist_eq_norm] using norm_add_le (U t (x - x₀)) (U t x₀ - U t₀ x₀)
    _ < ε / 2 + ε / 2 := add_lt_add (by rwa [← dist_eq_norm]) (ht ht_lt)
    _ = ε := add_halves ε

end IsStronglyContinuousIsometricGroup

/-- Positive witness: `t ↦ id` is a strongly continuous isometric group on `E`. -/
theorem isStronglyContinuousIsometricGroup_const_id :
    IsStronglyContinuousIsometricGroup (fun _ : ℝ ↦ ContinuousLinearMap.id ℂ E) :=
  ⟨rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ continuous_const⟩

/-- Negative witness: on nontrivial `E`, `t ↦ 2 • id` is not an isometric group. -/
theorem not_isStronglyContinuousIsometricGroup_two_smul_id [Nontrivial E] :
    ¬ IsStronglyContinuousIsometricGroup (fun _ : ℝ ↦ (2 : ℂ) • ContinuousLinearMap.id ℂ E) := by
  intro h; obtain ⟨x, hx⟩ := exists_ne (0 : E); have hnorm := h.norm_apply 0 x
  simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Complex.norm_ofNat] at hnorm
  linarith [norm_pos_iff.mpr hx]

/-- A curve `u : ℝ → E` is a **Duhamel mild solution** on `I : Set ℝ` with propagator `U`,
nonlinearity `N`, initial time `t₀`, and initial datum `u₀` if `u` is continuous on `I` and
satisfies `u t = U (t - t₀) u₀ + ∫ τ in t₀..t, U (t - τ) (N (u τ))` for every `t ∈ I`. -/
def IsDuhamelMildOn (U : ℝ → (E →L[ℂ] E)) (N : E → E) (t₀ : ℝ) (I : Set ℝ) (u₀ : E)
    (u : ℝ → E) : Prop :=
  ContinuousOn u I ∧ ∀ t ∈ I, u t = U (t - t₀) u₀ + ∫ τ in t₀..t, U (t - τ) (N (u τ))

/-- Definitional unfolding of `TauCeti.PDE.IsDuhamelMildOn`. -/
theorem isDuhamelMildOn_def {U : ℝ → (E →L[ℂ] E)} {N : E → E} {t₀ : ℝ} {I : Set ℝ} {u₀ : E}
    {u : ℝ → E} : IsDuhamelMildOn U N t₀ I u₀ u ↔
      ContinuousOn u I ∧ ∀ t ∈ I, u t = U (t - t₀) u₀ + ∫ τ in t₀..t, U (t - τ) (N (u τ)) :=
  Iff.rfl

@[simp, grind =]
theorem isDuhamelMildOn_iff {U : ℝ → (E →L[ℂ] E)} {N : E → E} {t₀ : ℝ} {I : Set ℝ} {u₀ : E}
    {u : ℝ → E} : IsDuhamelMildOn U N t₀ I u₀ u ↔
      ContinuousOn u I ∧ ∀ t ∈ I, u t = U (t - t₀) u₀ + ∫ τ in t₀..t, U (t - τ) (N (u τ)) :=
  Iff.rfl

/-- At `t₀ ∈ I`, a Duhamel mild solution evaluates to the initial datum `u₀`. -/
theorem IsDuhamelMildOn.apply_init {U : ℝ → (E →L[ℂ] E)} {N : E → E} {t₀ : ℝ} {I : Set ℝ} {u₀ : E}
    {u : ℝ → E} (hU : IsStronglyContinuousIsometricGroup U) (hu : IsDuhamelMildOn U N t₀ I u₀ u)
    (ht₀ : t₀ ∈ I) : u t₀ = u₀ := by
  rw [hu.2 t₀ ht₀, sub_self, hU.zero_apply, intervalIntegral.integral_same, add_zero]

private theorem norm_duhamelMild_sub_le_integral {U : ℝ → (E →L[ℂ] E)}
    (hU : IsStronglyContinuousIsometricGroup U) {N : E → E} {R L : ℝ}
    (hLip : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖N x - N y‖ ≤ L * ‖x - y‖)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {u₀ v₀ : E} {u v : ℝ → E}
    (hu : IsDuhamelMildOn U N t₀ (Icc a b) u₀ u) (hv : IsDuhamelMildOn U N t₀ (Icc a b) v₀ v)
    (huR : ∀ t ∈ Icc a b, ‖u t‖ ≤ R) (hvR : ∀ t ∈ Icc a b, ‖v t‖ ≤ R) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖u t - v t‖ ≤ ‖u₀ - v₀‖ + L * |∫ τ in t₀..t, ‖u τ - v τ‖| := by
  have hNu := (continuousOn_ball_of_lip hLip).comp hu.1 fun s hs ↦ by simp [huR s hs]
  have hNv := (continuousOn_ball_of_lip hLip).comp hv.1 fun s hs ↦ by simp [hvR s hs]
  have hsub : uIcc t₀ t ⊆ Icc a b := uIcc_subset_Icc ht₀ ht
  have hint_u : IntervalIntegrable (fun τ ↦ U (t - τ) (N (u τ))) volume t₀ t :=
    ((hU.continuous_uncurry.comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).prodMk hNu)).mono hsub).intervalIntegrable
  have hint_v : IntervalIntegrable (fun τ ↦ U (t - τ) (N (v τ))) volume t₀ t :=
    ((hU.continuous_uncurry.comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).prodMk hNv)).mono hsub).intervalIntegrable
  have hdiff : u t - v t = U (t - t₀) (u₀ - v₀) + ∫ τ in t₀..t, U (t - τ) (N (u τ) - N (v τ)) := by
    rw [hu.2 t ht, hv.2 t ht, add_sub_add_comm, ← map_sub,
      ← intervalIntegral.integral_sub hint_u hint_v]
    exact congrArg _ (intervalIntegral.integral_congr fun τ _ ↦ (map_sub (U (t - τ)) _ _).symm)
  have hfg_cont : ContinuousOn (fun τ ↦ ‖U (t - τ) (N (u τ) - N (v τ))‖) (uIcc t₀ t) :=
    (hU.continuous_uncurry.comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).prodMk (hNu.sub hNv))).norm.mono hsub
  have hnorm_cont : ContinuousOn (fun τ ↦ ‖u τ - v τ‖) (uIcc t₀ t) :=
    (hu.1.sub hv.1).norm.mono hsub
  have hmono_pt : ∀ {p q : ℝ} (hpq : p ≤ q), uIcc p q = uIcc t₀ t →
      ‖∫ τ in p..q, U (t - τ) (N (u τ) - N (v τ))‖ ≤ L * |∫ τ in p..q, ‖u τ - v τ‖| :=
    fun {p q} hpq heq ↦ by
      have hfg_pq := heq.symm ▸ hfg_cont
      have hnm_pq := heq.symm ▸ hnorm_cont
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hpq hfg_pq.intervalIntegrable
        (hnm_pq.const_mul L).intervalIntegrable fun τ hτ ↦ by
          have hτI : τ ∈ Icc a b := hsub (heq ▸ (uIcc_of_le hpq ▸ hτ))
          rw [hU.norm_apply]; exact hLip _ _ (huR τ hτI) (hvR τ hτI)
      have hnonneg : 0 ≤ ∫ τ in p..q, ‖u τ - v τ‖ :=
        intervalIntegral.integral_nonneg hpq fun _ _ ↦ norm_nonneg _
      rw [intervalIntegral.integral_const_mul] at hmono
      exact (intervalIntegral.norm_integral_le_integral_norm hpq).trans
        (hmono.trans_eq (by rw [abs_of_nonneg hnonneg]))
  rw [hdiff]; refine (norm_add_le _ _).trans ?_; rw [hU.norm_apply]; refine add_le_add le_rfl ?_
  rcases le_total t₀ t with hle | hle
  · exact hmono_pt hle rfl
  · rw [intervalIntegral.integral_symm, norm_neg,
      intervalIntegral.integral_symm (f := fun τ ↦ ‖u τ - v τ‖), abs_neg]
    exact hmono_pt hle (uIcc_comm t t₀)

/-- **Uniqueness of Duhamel mild solutions on `[a, b]`**: if `U` is a strongly continuous isometric
group and `N` is locally Lipschitz on closed balls, any two mild solutions on `[a, b]` sharing the
same initial datum at `t₀ ∈ [a, b]` agree everywhere on `[a, b]`. -/
theorem duhamelMild_unique_on_Icc {U : ℝ → (E →L[ℂ] E)}
    (hU : IsStronglyContinuousIsometricGroup U) {N : E → E}
    (hN : ∀ R ≥ 0, ∃ L ≥ 0, (∀ x, ‖x‖ ≤ R → ‖N x‖ ≤ L) ∧
      (∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖N x - N y‖ ≤ L * ‖x - y‖))
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {u₀ : E} {u v : ℝ → E}
    (hu : IsDuhamelMildOn U N t₀ (Icc a b) u₀ u) (hv : IsDuhamelMildOn U N t₀ (Icc a b) u₀ v) :
    ∀ t ∈ Icc a b, u t = v t := by
  obtain ⟨Ru, hRu⟩ := isCompact_Icc.bddAbove_image hu.1.norm
  obtain ⟨Rv, hRv⟩ := isCompact_Icc.bddAbove_image hv.1.norm
  let R : ℝ := max 0 (max Ru Rv)
  have huR : ∀ t ∈ Icc a b, ‖u t‖ ≤ R := fun t ht ↦
    (hRu ⟨t, ht, rfl⟩).trans ((le_max_left Ru Rv).trans (le_max_right 0 _))
  have hvR : ∀ t ∈ Icc a b, ‖v t‖ ≤ R := fun t ht ↦
    (hRv ⟨t, ht, rfl⟩).trans ((le_max_right Ru Rv).trans (le_max_right 0 _))
  obtain ⟨L, hL0, -, hLip⟩ := hN R (le_max_left _ _)
  have hdiff_cont : ContinuousOn (fun τ ↦ ‖u τ - v τ‖) (Icc a b) := (hu.1.sub hv.1).norm
  intro t ht; rcases le_total t₀ t with ht_ge | ht_le
  · let g : ℝ → ℝ := fun s ↦ ‖u (t₀ + s) - v (t₀ + s)‖
    have hg_map : MapsTo (fun s ↦ t₀ + s) (Icc 0 (b - t₀)) (Icc a b) := fun s hs ↦
      ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
    have hg_cont := hdiff_cont.comp (continuous_const.add continuous_id).continuousOn hg_map
    have hg_le : ∀ s ∈ Icc 0 (b - t₀), g s ≤ L * ∫ r in (0 : ℝ)..s, g r := fun s hs ↦ by
      have hstep := norm_duhamelMild_sub_le_integral hU hLip ht₀ hu hv huR hvR (hg_map hs)
      have hpos : 0 ≤ ∫ τ in t₀..(t₀ + s), ‖u τ - v τ‖ :=
        intervalIntegral.integral_nonneg (by linarith [hs.1]) fun _ _ ↦ norm_nonneg _
      rw [sub_self, norm_zero, zero_add, abs_of_nonneg hpos] at hstep
      refine hstep.trans_eq (congrArg (L * ·) ?_)
      simpa [g] using (intervalIntegral.integral_comp_add_left (fun τ ↦ ‖u τ - v τ‖) t₀
        (a := 0) (b := s)).symm
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by
      simpa [g, add_sub_cancel] using gronwall_zero_of_continuousOn_Icc hL0 hg_cont hg_le (t - t₀)
        ⟨sub_nonneg.mpr ht_ge, sub_le_sub_right ht.2 t₀⟩))
  · let g : ℝ → ℝ := fun s ↦ ‖u (t₀ - s) - v (t₀ - s)‖
    have hg_map : MapsTo (fun s ↦ t₀ - s) (Icc 0 (t₀ - a)) (Icc a b) := fun s hs ↦
      ⟨by linarith [hs.2], by linarith [ht₀.2, hs.1]⟩
    have hg_cont := hdiff_cont.comp (continuous_const.sub continuous_id).continuousOn hg_map
    have hg_le : ∀ s ∈ Icc 0 (t₀ - a), g s ≤ L * ∫ r in (0 : ℝ)..s, g r := fun s hs ↦ by
      have hstep := norm_duhamelMild_sub_le_integral hU hLip ht₀ hu hv huR hvR (hg_map hs)
      have hpos : 0 ≤ ∫ τ in (t₀ - s)..t₀, ‖u τ - v τ‖ :=
        intervalIntegral.integral_nonneg (by linarith [hs.1]) fun _ _ ↦ norm_nonneg _
      rw [sub_self, norm_zero, zero_add, intervalIntegral.integral_symm, abs_neg,
        abs_of_nonneg hpos] at hstep
      refine hstep.trans_eq (congrArg (L * ·) ?_)
      simpa [g] using (intervalIntegral.integral_comp_sub_left (fun τ ↦ ‖u τ - v τ‖) t₀
        (a := 0) (b := s)).symm
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by
      simpa [g, sub_sub_cancel] using gronwall_zero_of_continuousOn_Icc hL0 hg_cont hg_le (t₀ - t)
        ⟨sub_nonneg.mpr ht_le, sub_le_sub_left ht.1 t₀⟩))

/-- Quantitative Lipschitz continuous dependence on `[t₀ - T, t₀ + T]` for any two mild solutions
bounded by `B` when `L * T ≤ 1 / 2`. -/
theorem duhamelMild_norm_sub_le_two_mul {U : ℝ → (E →L[ℂ] E)}
    (hU : IsStronglyContinuousIsometricGroup U) {N : E → E} {B L T : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y, ‖x‖ ≤ B → ‖y‖ ≤ B → ‖N x - N y‖ ≤ L * ‖x - y‖)
    (hT : 0 ≤ T) (hLT : L * T ≤ 1 / 2) {t₀ : ℝ} {u₀ v₀ : E} {u v : ℝ → E}
    (hu : IsDuhamelMildOn U N t₀ (Icc (t₀ - T) (t₀ + T)) u₀ u)
    (hv : IsDuhamelMildOn U N t₀ (Icc (t₀ - T) (t₀ + T)) v₀ v)
    (huB : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖u t‖ ≤ B)
    (hvB : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖v t‖ ≤ B) :
    ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖u t - v t‖ ≤ 2 * ‖u₀ - v₀‖ := by
  have ht₀ : t₀ ∈ Icc (t₀ - T) (t₀ + T) := ⟨by linarith, by linarith⟩
  obtain ⟨t_max, ht_max, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀⟩ (ContinuousOn.norm (hu.1.sub hv.1))
  have hstep := norm_duhamelMild_sub_le_integral hU hLip ht₀ hu hv huB hvB ht_max
  have ht_abs : |t_max - t₀| ≤ T :=
    abs_sub_le_iff.mpr ⟨by linarith [ht_max.2], by linarith [ht_max.1]⟩
  have hint_le : |∫ τ in t₀..t_max, ‖u τ - v τ‖| ≤ ‖u t_max - v t_max‖ * |t_max - t₀| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hmax (uIcc_subset_Icc ht₀ ht_max (Ioc_subset_Icc_self hτ))
  have hM : ‖u t_max - v t_max‖ ≤ ‖u₀ - v₀‖ + (1 / 2) * ‖u t_max - v t_max‖ :=
    hstep.trans <| add_le_add le_rfl <| calc
      L * |∫ τ in t₀..t_max, ‖u τ - v τ‖|
        ≤ L * (‖u t_max - v t_max‖ * |t_max - t₀|) := mul_le_mul_of_nonneg_left hint_le hL
      _ = (L * |t_max - t₀|) * ‖u t_max - v t_max‖ := by ring
      _ ≤ (1 / 2) * ‖u t_max - v t_max‖ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left ht_abs hL).trans hLT) (norm_nonneg _)
  have hM' : ‖u t_max - v t_max‖ ≤ 2 * ‖u₀ - v₀‖ := by linarith
  exact fun t ht ↦ (hmax ht).trans hM'

section CompleteSpace

variable [CompleteSpace E]

private theorem exists_duhamelMild_ball {U : ℝ → (E →L[ℂ] E)}
    (hU : IsStronglyContinuousIsometricGroup U) {N : E → E} {R L T : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hBound : ∀ x, ‖x‖ ≤ R + 1 → ‖N x‖ ≤ L)
    (hLip : ∀ x y, ‖x‖ ≤ R + 1 → ‖y‖ ≤ R + 1 → ‖N x - N y‖ ≤ L * ‖x - y‖)
    (hT : 0 < T) (hLT : L * T ≤ 1 / 2) (t₀ : ℝ) {u₀ : E} (hu₀ : ‖u₀‖ ≤ R) :
    ∃ u : ℝ → E, Continuous u ∧ (∀ t, ‖u t‖ ≤ R + 1) ∧
      IsDuhamelMildOn U N t₀ (Icc (t₀ - T) (t₀ + T)) u₀ u := by
  let I : Set ℝ := Icc (t₀ - T) (t₀ + T)
  have hle : t₀ - T ≤ t₀ + T := by linarith
  let ρ : E → E := fun x ↦ ((R + 1) / max (R + 1) ‖x‖ : ℝ) • x
  have hρ_id : ∀ {x : E}, ‖x‖ ≤ R + 1 → ρ x = x := fun hx ↦ by
    dsimp [ρ]; rw [max_eq_left hx, div_self (by linarith), one_smul]
  have hρ_norm : ∀ x : E, ‖ρ x‖ ≤ R + 1 := fun x ↦ by
    rcases le_total ‖x‖ (R + 1) with hx | hx
    · rw [hρ_id hx]; exact hx
    · dsimp [ρ]
      rw [max_eq_right hx, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
        div_mul_cancel₀ _ (by linarith : ‖x‖ ≠ 0)]
  have hρ_cont : Continuous ρ :=
    (continuous_const.div (continuous_const.max continuous_norm) fun x ↦
      ne_of_gt (lt_of_lt_of_le (by linarith) (le_max_left (R + 1) ‖x‖))).smul continuous_id
  have hNρ_cont : Continuous fun x ↦ N (ρ x) :=
    (continuousOn_ball_of_lip hLip).comp_continuous hρ_cont fun x ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hρ_norm x
  let Φ_fun : C(I, E) → ℝ → E := fun w t ↦
    U (t - t₀) u₀ + ∫ τ in t₀..t, U (t - τ) (N (ρ (w (projIcc (t₀ - T) (t₀ + T) hle τ))))
  have hΦ_cont : ∀ w : C(I, E), Continuous (Φ_fun w) := fun w ↦ by
    have hg_cont : Continuous fun τ : ℝ ↦
        U (-τ) (N (ρ (w (projIcc (t₀ - T) (t₀ + T) hle τ)))) :=
      hU.continuous_uncurry.comp
        (continuous_neg.prodMk (hNρ_cont.comp (w.continuous.comp continuous_projIcc)))
    have hF_cont := intervalIntegral.continuous_primitive
      (fun a b ↦ hg_cont.intervalIntegrable (μ := volume) a b) t₀
    have h_eq : Φ_fun w = fun t ↦ U (t - t₀) u₀ +
        U t (∫ τ in t₀..t, U (-τ) (N (ρ (w (projIcc (t₀ - T) (t₀ + T) hle τ))))) := by
      ext t; dsimp [Φ_fun]; congr 1
      simpa only [Function.comp_def, ← hU.sub_apply] using
        (U t).intervalIntegral_comp_comm (hg_cont.intervalIntegrable (μ := volume) t₀ t)
    rw [h_eq]
    exact ((hU.continuous_apply u₀).comp (continuous_id.sub continuous_const)).add
      (hU.continuous_uncurry.comp (continuous_id.prodMk hF_cont))
  let Φ : C(I, E) → C(I, E) := fun w ↦
    ⟨fun t ↦ Φ_fun w t.1, (hΦ_cont w).comp continuous_subtype_val⟩
  let S : Set C(I, E) := Metric.closedBall 0 (R + 1)
  have hS_maps : MapsTo Φ S S := fun w _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, ContinuousMap.norm_le _ (by linarith)]; intro t
    have ht_abs : |t.1 - t₀| ≤ T := abs_sub_le_iff.mpr ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
    calc ‖(Φ w) t‖ ≤ ‖u₀‖ + L * |t.1 - t₀| := by
          refine (norm_add_le _ _).trans ?_; rw [hU.norm_apply]
          refine add_le_add le_rfl (intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ ?_)
          rw [hU.norm_apply]; exact hBound _ (hρ_norm _)
      _ ≤ R + L * T := add_le_add hu₀ (mul_le_mul_of_nonneg_left ht_abs hL)
      _ ≤ R + 1 := by linarith
  have hΦ_contract : ContractingWith ⟨1 / 2, by positivity⟩ (hS_maps.restrict Φ S S) := by
    refine ⟨by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1),
      LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    change dist (Φ w₁.1) (Φ w₂.1) ≤ (1 / 2 : ℝ) * dist w₁.1 w₂.1
    rw [dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]; intro t
    have ht_abs : |t.1 - t₀| ≤ T := abs_sub_le_iff.mpr ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
    have hw_norm : ∀ v : S, ∀ s : I, ‖v.1 s‖ ≤ R + 1 := fun v s ↦ by
      have hv : v.1 ∈ Metric.closedBall (0 : C(I, E)) (R + 1) := v.2
      rw [Metric.mem_closedBall, dist_zero_right] at hv
      exact (ContinuousMap.norm_coe_le_norm v.1 s).trans hv
    have hint : ∀ v : C(I, E), IntervalIntegrable
        (fun τ ↦ U (t.1 - τ) (N (ρ (v (projIcc (t₀ - T) (t₀ + T) hle τ))))) volume t₀ t.1 :=
      fun v ↦ (hU.continuous_uncurry.comp ((continuous_const.sub continuous_id).prodMk
        (hNρ_cont.comp (v.continuous.comp continuous_projIcc)))).intervalIntegrable t₀ t.1
    have hsub_apply : (Φ w₁.1 - Φ w₂.1) t = ∫ τ in t₀..t.1, U (t.1 - τ)
        (N (ρ (w₁.1 (projIcc (t₀ - T) (t₀ + T) hle τ))) -
          N (ρ (w₂.1 (projIcc (t₀ - T) (t₀ + T) hle τ)))) := by
      change Φ_fun w₁.1 t.1 - Φ_fun w₂.1 t.1 = _; dsimp [Φ_fun]
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hint w₁.1) (hint w₂.1)]
      exact intervalIntegral.integral_congr fun τ _ ↦ (map_sub (U (t.1 - τ)) _ _).symm
    rw [hsub_apply]
    calc ‖∫ τ in t₀..t.1, U (t.1 - τ)
            (N (ρ (w₁.1 (projIcc (t₀ - T) (t₀ + T) hle τ))) -
              N (ρ (w₂.1 (projIcc (t₀ - T) (t₀ + T) hle τ))))‖
        ≤ (L * dist w₁.1 w₂.1) * |t.1 - t₀| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ ?_
          set q : I := projIcc (t₀ - T) (t₀ + T) hle τ
          rw [hU.norm_apply, hρ_id (hw_norm w₁ q), hρ_id (hw_norm w₂ q)]
          refine (hLip _ _ (hw_norm w₁ q) (hw_norm w₂ q)).trans ?_; rw [← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist q) hL
      _ = (L * |t.1 - t₀|) * dist w₁.1 w₂.1 := by ring
      _ ≤ (1 / 2 : ℝ) * dist w₁.1 w₂.1 :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ht_abs hL).trans hLT) dist_nonneg
  have h0S : (0 : C(I, E)) ∈ S := by rw [Metric.mem_closedBall, dist_self]; linarith
  obtain ⟨w, hwS, hw_fix, -, -⟩ := hΦ_contract.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hS_maps h0S (edist_ne_top _ _)
  have hw_norm : ∀ s : I, ‖w s‖ ≤ R + 1 := fun s ↦ by
    have h : w ∈ Metric.closedBall (0 : C(I, E)) (R + 1) := hwS
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact (ContinuousMap.norm_coe_le_norm w s).trans h
  let u : ℝ → E := fun t ↦ w (projIcc (t₀ - T) (t₀ + T) hle t)
  refine ⟨u, w.continuous.comp continuous_projIcc, fun t ↦ hw_norm _,
    (w.continuous.comp continuous_projIcc).continuousOn, fun t ht ↦ ?_⟩
  have hwt : u t = (Φ w) ⟨t, ht⟩ := by dsimp [u]; rw [projIcc_of_mem hle ht, hw_fix.eq]
  rw [hwt]
  change U (t - t₀) u₀ + ∫ τ in t₀..t, U (t - τ) (N (ρ (w (projIcc (t₀ - T) (t₀ + T) hle τ)))) =
    U (t - t₀) u₀ + ∫ τ in t₀..t, U (t - τ) (N (u τ))
  refine congrArg _ (intervalIntegral.integral_congr fun τ _ ↦ ?_)
  dsimp [u]; rw [hρ_id (hw_norm _)]

/-- **Abstract Duhamel local existence and uniqueness**: for a strongly continuous isometric group
`U` on a complex Banach space `E` and a nonlinearity `N : E → E` that is bounded and Lipschitz on
every closed ball, each initial datum `u₀ : E` at initial time `t₀ : ℝ` admits `T > 0` and a
globally continuous curve `u : ℝ → E` that solves `IsDuhamelMildOn` on `[t₀ - T, t₀ + T]` and is
unique among all mild solutions on `[t₀ - T, t₀ + T]`. -/
theorem existsUnique_duhamelMild_of_localLip {U : ℝ → (E →L[ℂ] E)}
    (hU : IsStronglyContinuousIsometricGroup U) {N : E → E}
    (hN : ∀ R ≥ 0, ∃ L ≥ 0, (∀ x, ‖x‖ ≤ R → ‖N x‖ ≤ L) ∧
      (∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖N x - N y‖ ≤ L * ‖x - y‖))
    (t₀ : ℝ) (u₀ : E) :
    ∃ T > 0, ∃ u : ℝ → E, Continuous u ∧
      IsDuhamelMildOn U N t₀ (Icc (t₀ - T) (t₀ + T)) u₀ u ∧
      ∀ v : ℝ → E, IsDuhamelMildOn U N t₀ (Icc (t₀ - T) (t₀ + T)) u₀ v →
        ∀ t ∈ Icc (t₀ - T) (t₀ + T), v t = u t := by
  obtain ⟨L, hL, hBound, hLip⟩ := hN (‖u₀‖ + 1) (by positivity)
  let T : ℝ := (2 * L + 1)⁻¹
  have hT : 0 < T := inv_pos.mpr (by linarith)
  have hLT : L * T ≤ 1 / 2 := by
    dsimp [T]; rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
  obtain ⟨u, hu_cont, -, hu_mild⟩ :=
    exists_duhamelMild_ball hU (norm_nonneg u₀) hL hBound hLip hT hLT t₀ le_rfl
  exact ⟨T, hT, u, hu_cont, hu_mild, fun v hv ↦
    duhamelMild_unique_on_Icc hU hN ⟨by linarith, by linarith⟩ hv hu_mild⟩

/-- **Lipschitz continuous dependence on initial data**: for every radius `R ≥ 0` and initial time
`t₀`, there exists a uniform local existence time `T > 0` such that every initial datum `u₀` with
`‖u₀‖ ≤ R` admits a mild solution on `[t₀ - T, t₀ + T]`, and any two mild solutions `u, v` on
`[t₀ - T, t₀ + T]` with initial data `‖u₀‖ ≤ R` and `‖v₀‖ ≤ R` satisfy
`‖u t - v t‖ ≤ 2 * ‖u₀ - v₀‖` for all `t ∈ [t₀ - T, t₀ + T]`. -/
theorem duhamelMild_continuous_dep {U : ℝ → (E →L[ℂ] E)}
    (hU : IsStronglyContinuousIsometricGroup U) {N : E → E}
    (hN : ∀ R ≥ 0, ∃ L ≥ 0, (∀ x, ‖x‖ ≤ R → ‖N x‖ ≤ L) ∧
      (∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖N x - N y‖ ≤ L * ‖x - y‖))
    (t₀ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ T > 0,
      (∀ u₀ : E, ‖u₀‖ ≤ R → ∃ u : ℝ → E, Continuous u ∧
        IsDuhamelMildOn U N t₀ (Icc (t₀ - T) (t₀ + T)) u₀ u) ∧
      (∀ {u₀ v₀ : E} {u v : ℝ → E}, ‖u₀‖ ≤ R → ‖v₀‖ ≤ R →
        IsDuhamelMildOn U N t₀ (Icc (t₀ - T) (t₀ + T)) u₀ u →
        IsDuhamelMildOn U N t₀ (Icc (t₀ - T) (t₀ + T)) v₀ v →
        ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖u t - v t‖ ≤ 2 * ‖u₀ - v₀‖) := by
  obtain ⟨L, hL, hBound, hLip⟩ := hN (R + 1) (by linarith)
  let T : ℝ := (2 * L + 1)⁻¹
  have hT : 0 < T := inv_pos.mpr (by linarith)
  have hLT : L * T ≤ 1 / 2 := by
    dsimp [T]; rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
  refine ⟨T, hT, fun u₀ hu₀ ↦ ?_, fun {u₀ v₀ u v} hu₀ hv₀ hu hv t ht ↦ ?_⟩
  · obtain ⟨u, hu_cont, -, hu_mild⟩ := exists_duhamelMild_ball hU hR hL hBound hLip hT hLT t₀ hu₀
    exact ⟨u, hu_cont, hu_mild⟩
  · obtain ⟨u₁, -, hu₁_B, hu₁_mild⟩ := exists_duhamelMild_ball hU hR hL hBound hLip hT hLT t₀ hu₀
    obtain ⟨v₁, -, hv₁_B, hv₁_mild⟩ := exists_duhamelMild_ball hU hR hL hBound hLip hT hLT t₀ hv₀
    have ht₀ : t₀ ∈ Icc (t₀ - T) (t₀ + T) := ⟨by linarith, by linarith⟩
    rw [duhamelMild_unique_on_Icc hU hN ht₀ hu hu₁_mild t ht,
      duhamelMild_unique_on_Icc hU hN ht₀ hv hv₁_mild t ht]
    exact duhamelMild_norm_sub_le_two_mul hU hL hLip hT.le hLT hu₁_mild hv₁_mild
      (fun s _ ↦ hu₁_B s) (fun s _ ↦ hv₁_B s) t ht

end CompleteSpace

end AbstractDuhamel

/-! ### Unitary free Schrödinger group on `H^{s}(ℝ)` -/

section BesselSchrodingerGroup

/-- The **unitary free Schrödinger propagator** `e^{i t Δ}` on `H^{s}(ℝ)`, lifted from
`TauCeti.schrodingerPropagator ℂ t` through the linear isometry `BesselPotentialSpace.toLpₗᵢ`. -/
def besselSchrodinger (s t : ℝ) : H^{s}(ℝ) →L[ℂ] H^{s}(ℝ) :=
  ((toLpₗᵢ ℝ ℂ s 2).symm.toContinuousLinearEquiv : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] H^{s}(ℝ)) ∘L
    TauCeti.schrodingerPropagator ℂ t ∘L
      ((toLpₗᵢ ℝ ℂ s 2).toContinuousLinearEquiv : H^{s}(ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))

/-- Definitional unfolding of `TauCeti.PDE.besselSchrodinger`. -/
theorem besselSchrodinger_def (s t : ℝ) :
    besselSchrodinger s t =
      ((toLpₗᵢ ℝ ℂ s 2).symm.toContinuousLinearEquiv :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] H^{s}(ℝ)) ∘L
        TauCeti.schrodingerPropagator ℂ t ∘L
          ((toLpₗᵢ ℝ ℂ s 2).toContinuousLinearEquiv :
            H^{s}(ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) := by rfl

@[simp, grind =]
theorem toLp_besselSchrodinger (s t : ℝ) (u : H^{s}(ℝ)) :
    (besselSchrodinger s t u).toLp = TauCeti.schrodingerPropagator ℂ t u.toLp := by
  rw [besselSchrodinger_def]; simp [← toLpₗᵢ_apply]

@[simp, grind =]
theorem norm_besselSchrodinger (s t : ℝ) (u : H^{s}(ℝ)) : ‖besselSchrodinger s t u‖ = ‖u‖ := by
  rw [← norm_toLp_eq, toLp_besselSchrodinger, TauCeti.schrodingerPropagator_def,
    TauCeti.norm_phasePropagator_apply, norm_toLp_eq]

@[simp, grind =]
theorem besselSchrodinger_zero (s : ℝ) :
    besselSchrodinger s 0 = ContinuousLinearMap.id ℂ H^{s}(ℝ) := by
  ext1 u; apply injective_toLp ℝ ℂ s 2
  rw [toLp_besselSchrodinger, ContinuousLinearMap.id_apply, TauCeti.schrodingerPropagator_def,
    TauCeti.phasePropagator_zero, ContinuousLinearMap.id_apply]

/-- Group law `besselSchrodinger s (t₁ + t₂) = besselSchrodinger s t₁ ∘L besselSchrodinger s t₂`. -/
theorem besselSchrodinger_add (s t₁ t₂ : ℝ) :
    besselSchrodinger s (t₁ + t₂) = (besselSchrodinger s t₁).comp (besselSchrodinger s t₂) := by
  ext1 u; apply injective_toLp ℝ ℂ s 2
  rw [ContinuousLinearMap.comp_apply, toLp_besselSchrodinger, toLp_besselSchrodinger,
    toLp_besselSchrodinger, TauCeti.schrodingerPropagator_def,
    TauCeti.phasePropagator_add_apply, ← TauCeti.schrodingerPropagator_def]

theorem besselSchrodinger_add_apply (s t₁ t₂ : ℝ) (u : H^{s}(ℝ)) :
    besselSchrodinger s (t₁ + t₂) u = besselSchrodinger s t₁ (besselSchrodinger s t₂ u) := by
  rw [besselSchrodinger_add, ContinuousLinearMap.comp_apply]

/-- Strong continuity of `t ↦ besselSchrodinger s t u` in `H^{s}(ℝ)`. -/
theorem continuous_besselSchrodinger_apply (s : ℝ) (u : H^{s}(ℝ)) :
    Continuous fun t ↦ besselSchrodinger s t u := by
  have h_eq : (fun t ↦ besselSchrodinger s t u) =
      fun t ↦ (toLpₗᵢ ℝ ℂ s 2).symm
        (TauCeti.phasePropagator ℂ TauCeti.laplacianSymbol t u.toLp) := by
    ext1 t; rw [besselSchrodinger_def, TauCeti.schrodingerPropagator_def]; simp [← toLpₗᵢ_apply]
  rw [h_eq]
  exact (toLpₗᵢ ℝ ℂ s 2).symm.continuous.comp (TauCeti.continuous_phasePropagator_apply _ u.toLp)

/-- **The free Schrödinger propagator `besselSchrodinger s` is a strongly continuous isometric
group on `H^{s}(ℝ)`** for every `s : ℝ`. -/
theorem isStronglyContinuousIsometricGroup_besselSchrodinger (s : ℝ) :
    IsStronglyContinuousIsometricGroup (besselSchrodinger s) :=
  ⟨besselSchrodinger_zero s, besselSchrodinger_add s, norm_besselSchrodinger s,
    continuous_besselSchrodinger_apply s⟩

end BesselSchrodingerGroup

/-! ### Real-linear complex conjugation on `H^{s}(ℝ)` -/

section BesselConjugation

/-- The **real-linear conjugation operator** on `H^{s}(ℝ)`, lifted from pointwise complex
conjugation on `L²(ℝ, ℂ)` through `BesselPotentialSpace.toLpₗᵢ`. -/
def besselConj (s : ℝ) : H^{s}(ℝ) →L[ℝ] H^{s}(ℝ) :=
  ((toLpₗᵢ ℝ ℂ s 2).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) ∘L
    (Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ)) ∘L
      ((toLpₗᵢ ℝ ℂ s 2).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)

/-- Definitional unfolding of `TauCeti.PDE.besselConj`. -/
theorem besselConj_def (s : ℝ) :
    besselConj s =
      ((toLpₗᵢ ℝ ℂ s 2).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) ∘L
        (Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ)) ∘L
          ((toLpₗᵢ ℝ ℂ s 2).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) := by
  rfl

@[simp, grind =]
theorem toLp_besselConj (s : ℝ) (u : H^{s}(ℝ)) :
    (besselConj s u).toLp =
      Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ) u.toLp := by
  rw [besselConj_def]; simp [← toLpₗᵢ_apply]

@[simp, grind =]
theorem besselConj_besselConj (s : ℝ) (u : H^{s}(ℝ)) :
    besselConj s (besselConj s u) = u := by
  apply injective_toLp ℝ ℂ s 2; rw [toLp_besselConj, toLp_besselConj]; apply Lp.ext
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL
      (Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ) u.toLp),
    Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL u.toLp] with x h₁ h₂
  rw [h₁, h₂]; exact Complex.conj_conj (u.toLp x)

@[simp, grind =]
theorem norm_besselConj (s : ℝ) (u : H^{s}(ℝ)) : ‖besselConj s u‖ = ‖u‖ := by
  have hle : ∀ v : H^{s}(ℝ), ‖besselConj s v‖ ≤ ‖v‖ := fun v ↦ by
    rw [← norm_toLp_eq, toLp_besselConj, ← norm_toLp_eq]; refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL v.toLp] with x hx
    rw [hx, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, RCLike.norm_conj]
  exact le_antisymm (hle u) (by simpa only [besselConj_besselConj] using hle (besselConj s u))

private theorem fourier_conj_eq {f : ℝ → ℂ} (hf : Integrable f volume) (ξ : ℝ) :
    𝓕 (fun x ↦ Complex.conjCLE (f x)) ξ = Complex.conjCLE (𝓕 f (-ξ)) := by
  have hrhs : Complex.conjCLE (𝓕 f (-ξ)) = (Complex.conjCLE.toContinuousLinearMap)
      (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * -ξ) * Complex.I) • f v) := by
    rw [Real.fourier_real_eq_integral_exp_smul, ContinuousLinearEquiv.coe_coe]
  rw [Real.fourier_real_eq_integral_exp_smul, hrhs,
    ← (Complex.conjCLE.toContinuousLinearMap).integral_comp_comm]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, map_mul,
      ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal]
    congr 2; push_cast; ring
  · refine hf.norm.mono' ?_ (.of_forall fun x ↦ ?_)
    · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_id).mul continuous_const)).mul
        continuous_const)).aestronglyMeasurable.smul hf.aestronglyMeasurable
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem fourierInv_conj_eq {f : ℝ → ℂ} (hf : Integrable f volume) (x : ℝ) :
    𝓕⁻ (fun ξ ↦ Complex.conjCLE (f ξ)) x = Complex.conjCLE (𝓕⁻ f (-x)) := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg, fourier_conj_eq hf (-x),
    neg_neg]

/-- On Schwartz functions, `besselConj s` acts by pointwise complex conjugation. -/
theorem besselConj_toBesselPotentialSpaceCLM (s : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    besselConj s (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        (φ.postcompCLM Complex.conjCLE.toContinuousLinearMap) := by
  apply injective_toLp ℝ ℂ s 2
  rw [toLp_besselConj, SchwartzMap.toLp_toBesselPotentialSpaceCLM,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM]
  set w : ℝ → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  set ψ : 𝓢(ℝ, ℂ) := φ.postcompCLM Complex.conjCLE.toContinuousLinearMap
  apply Lp.ext
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL
      ((SchwartzMap.fourierMultiplierCLM ℂ w φ).toLp 2),
    (SchwartzMap.fourierMultiplierCLM ℂ w φ).coeFn_toLp 2 volume,
    (SchwartzMap.fourierMultiplierCLM ℂ w ψ).coeFn_toLp 2 volume] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, ContinuousLinearEquiv.coe_coe]
  simp only [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe]
  have hg_eq : (⇑(SchwartzMap.smulLeftCLM ℂ w (𝓕 ψ)) : ℝ → ℂ) =
      fun ξ ↦ Complex.conjCLE (SchwartzMap.smulLeftCLM ℂ w (𝓕 φ) (-ξ)) := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply hw, SchwartzMap.smulLeftCLM_apply_apply hw,
      SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
      show (⇑ψ : ℝ → ℂ) = fun y ↦ Complex.conjCLE (φ y) from rfl, fourier_conj_eq φ.integrable]
    simp only [smul_eq_mul, Complex.conjCLE_apply, map_mul, w, norm_neg, Complex.conj_ofReal]
  rw [hg_eq, fourierInv_conj_eq ((SchwartzMap.smulLeftCLM ℂ w (𝓕 φ)).integrable.comp_neg) x]
  congr 1
  rw [show (fun ξ : ℝ ↦ (SchwartzMap.smulLeftCLM ℂ w (𝓕 φ)) (-ξ)) =
    (⇑(SchwartzMap.smulLeftCLM ℂ w (𝓕 φ))) ∘ (LinearIsometryEquiv.neg ℝ) from rfl,
    Real.fourierInv_comp_linearIsometry]
  change 𝓕⁻ (⇑(SchwartzMap.smulLeftCLM ℂ w (𝓕 φ))) x =
    𝓕⁻ (⇑(SchwartzMap.smulLeftCLM ℂ w (𝓕 φ))) (- -x); rw [neg_neg]

/-- **Pointwise compatibility of `besselConj` on `C₀(ℝ, ℂ)`** for `s > 1 / 2`. -/
@[grind =]
theorem toZeroAtInftyCLM_besselConj_apply {s : ℝ}
    (hs' : Module.finrank ℝ ℝ < 2 * s)
    (u : H^{s}(ℝ)) (x : ℝ) :
    toZeroAtInftyCLM hs' (besselConj s u) x =
      Complex.conjCLE (toZeroAtInftyCLM hs' u x) := by
  have heval : Continuous fun g : C₀(ℝ, ℂ) ↦ g x :=
    (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  refine congrFun ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := ℝ) (F := ℂ) s
    (p := 2) ENNReal.ofNat_ne_top).equalizer
    (heval.comp ((toZeroAtInftyCLM hs').continuous.comp (besselConj s).continuous))
    (Complex.conjCLE.continuous.comp (heval.comp (toZeroAtInftyCLM hs').continuous))
    (funext fun φ ↦ ?_)) u
  dsimp only [Function.comp_apply]
  rw [besselConj_toBesselPotentialSpaceCLM, toZeroAtInftyCLM_toBesselPotentialSpaceCLM,
    toZeroAtInftyCLM_toBesselPotentialSpaceCLM]; rfl

end BesselConjugation

/-! ### Unitary spatial translation group on `H^{s}(ℝ)` -/

section BesselTranslation

/-- The **spatial translation operator** `(τ_y u)(x) = u(x - y)` on `H^{s}(ℝ)`, lifted from
translation `(· + (-y))` on `L²(ℝ, ℂ)` through `BesselPotentialSpace.toLpₗᵢ`. -/
def besselTranslate (s y : ℝ) : H^{s}(ℝ) →L[ℂ] H^{s}(ℝ) :=
  ((toLpₗᵢ ℝ ℂ s 2).symm.toContinuousLinearEquiv : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] H^{s}(ℝ)) ∘L
    (Lp.compMeasurePreservingₗᵢ ℂ (· + (-y))
      (measurePreserving_add_right volume (-y))).toContinuousLinearMap ∘L
      ((toLpₗᵢ ℝ ℂ s 2).toContinuousLinearEquiv : H^{s}(ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))

/-- Definitional unfolding of `TauCeti.PDE.besselTranslate`. -/
theorem besselTranslate_def (s y : ℝ) :
    besselTranslate s y =
      ((toLpₗᵢ ℝ ℂ s 2).symm.toContinuousLinearEquiv :
          Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] H^{s}(ℝ)) ∘L
        (Lp.compMeasurePreservingₗᵢ ℂ (· + (-y))
          (measurePreserving_add_right volume (-y))).toContinuousLinearMap ∘L
          ((toLpₗᵢ ℝ ℂ s 2).toContinuousLinearEquiv :
            H^{s}(ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) := by rfl

@[simp, grind =]
theorem toLp_besselTranslate (s y : ℝ) (u : H^{s}(ℝ)) :
    (besselTranslate s y u).toLp =
      Lp.compMeasurePreserving (· + (-y)) (measurePreserving_add_right volume (-y)) u.toLp := by
  rw [besselTranslate_def]; simp [← toLpₗᵢ_apply]

@[simp, grind =]
theorem norm_besselTranslate (s y : ℝ) (u : H^{s}(ℝ)) : ‖besselTranslate s y u‖ = ‖u‖ := by
  rw [← norm_toLp_eq, toLp_besselTranslate, Lp.norm_compMeasurePreserving, norm_toLp_eq]

@[simp, grind =]
theorem besselTranslate_zero (s : ℝ) :
    besselTranslate s 0 = ContinuousLinearMap.id ℂ H^{s}(ℝ) := by
  ext1 u; apply injective_toLp ℝ ℂ s 2
  rw [toLp_besselTranslate, ContinuousLinearMap.id_apply]; apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u.toLp
    (measurePreserving_add_right volume (-0))] with x hx
  simpa using hx

/-- Group law `besselTranslate s (y₁ + y₂) = besselTranslate s y₁ ∘L besselTranslate s y₂`. -/
theorem besselTranslate_add (s y₁ y₂ : ℝ) :
    besselTranslate s (y₁ + y₂) = (besselTranslate s y₁).comp (besselTranslate s y₂) := by
  ext1 u; apply injective_toLp ℝ ℂ s 2
  rw [ContinuousLinearMap.comp_apply, toLp_besselTranslate, toLp_besselTranslate,
    toLp_besselTranslate, ← Lp.compMeasurePreserving_comp_apply]; apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u.toLp
      (measurePreserving_add_right volume (-(y₁ + y₂))),
    Lp.coeFn_compMeasurePreserving u.toLp
      ((measurePreserving_add_right volume (-y₂)).comp
        (measurePreserving_add_right volume (-y₁)))] with x h₁ h₂
  rw [h₁, h₂]; dsimp only [Function.comp_apply]; congr 1; ring

theorem besselTranslate_add_apply (s y₁ y₂ : ℝ) (u : H^{s}(ℝ)) :
    besselTranslate s (y₁ + y₂) u = besselTranslate s y₁ (besselTranslate s y₂ u) := by
  rw [besselTranslate_add, ContinuousLinearMap.comp_apply]

/-- Strong continuity of `y ↦ besselTranslate s y u` in `H^{s}(ℝ)`. -/
theorem continuous_besselTranslate_apply (s : ℝ) (u : H^{s}(ℝ)) :
    Continuous fun y ↦ besselTranslate s y u := by
  have h_eq : (fun y ↦ besselTranslate s y u) =
      fun y ↦ (toLpₗᵢ ℝ ℂ s 2).symm
        (Lp.compMeasurePreserving (· + (-y))
          (measurePreserving_add_right volume (-y)) u.toLp) := by
    ext1 y; rw [besselTranslate_def]; simp [← toLpₗᵢ_apply]
  rw [h_eq]
  exact (toLpₗᵢ ℝ ℂ s 2).symm.continuous.comp
    ((Lp.continuous_compMeasurePreserving_add_right ENNReal.ofNat_ne_top u.toLp).comp
      continuous_neg)

/-- **Spatial translation `besselTranslate s` is a strongly continuous isometric group on
`H^{s}(ℝ)`** for every `s : ℝ`. -/
theorem isStronglyContinuousIsometricGroup_besselTranslate (s : ℝ) :
    IsStronglyContinuousIsometricGroup (besselTranslate s) :=
  ⟨besselTranslate_zero s, besselTranslate_add s, norm_besselTranslate s,
    continuous_besselTranslate_apply s⟩

/-- On Schwartz functions, `besselTranslate s y` acts by `(τ_y φ)(x) = φ(x - y)`. -/
theorem besselTranslate_toBesselPotentialSpaceCLM (s y : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    besselTranslate s y (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (φ.compSubConstCLM ℂ y) := by
  apply injective_toLp ℝ ℂ s 2
  rw [toLp_besselTranslate, SchwartzMap.toLp_toBesselPotentialSpaceCLM,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM]
  set w : ℝ → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
  have hw : w.HasTemperateGrowth := by fun_prop
  set ψ : 𝓢(ℝ, ℂ) := SchwartzMap.fourierMultiplierCLM ℂ w φ
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (ψ.toLp 2)
      (measurePreserving_add_right volume (-y)),
    (measurePreserving_add_right volume (-y)).quasiMeasurePreserving.ae_eq_comp
      (ψ.coeFn_toLp 2 volume),
    (SchwartzMap.fourierMultiplierCLM ℂ w (φ.compSubConstCLM ℂ y)).coeFn_toLp 2 volume]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]; dsimp only [Function.comp_apply, ψ]; rw [← sub_eq_add_neg]
  simp only [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierInv_coe]
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply hw, SchwartzMap.smulLeftCLM_apply_apply hw,
    SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  have htr : 𝓕 (⇑(φ.compSubConstCLM ℂ y)) ξ = 𝐞 (-⟪ξ, y⟫) • 𝓕 (⇑φ) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq]
    have hint := integral_add_right_eq_self (μ := volume)
      (fun v : ℝ ↦ 𝐞 (-⟪v, ξ⟫) • φ (v - y)) y
    have hsub : (fun v : ℝ ↦ 𝐞 (-⟪v + y, ξ⟫) • φ (v + y - y)) =
        fun v : ℝ ↦ 𝐞 (-⟪ξ, y⟫) • (𝐞 (-⟪v, ξ⟫) • φ v) := by
      ext v; rw [add_sub_cancel_right, smul_smul, ← Real.fourierChar.map_add_eq_mul]
      congr 2; rw [inner_add_left, real_inner_comm y ξ]; ring
    change ∫ v : ℝ, 𝐞 (-⟪v, ξ⟫) • φ (v - y) = 𝐞 (-⟪ξ, y⟫) • ∫ v : ℝ, 𝐞 (-⟪v, ξ⟫) • φ v
    rw [← hint, hsub]; simp only [Circle.smul_def, smul_eq_mul, integral_const_mul]
  rw [htr, show 𝐞 ⟪ξ, x - y⟫ = 𝐞 ⟪ξ, x⟫ * 𝐞 (-⟪ξ, y⟫) by
    rw [← Real.fourierChar.map_add_eq_mul, inner_sub_right, sub_eq_add_neg]]
  simp only [Circle.smul_def, smul_eq_mul, Circle.coe_mul]; ring

/-- **Pointwise compatibility of `besselTranslate` on `C₀(ℝ, ℂ)`** for `s > 1 / 2`. -/
@[grind =]
theorem toZeroAtInftyCLM_besselTranslate_apply {s : ℝ}
    (hs' : Module.finrank ℝ ℝ < 2 * s)
    (y : ℝ) (u : H^{s}(ℝ)) (x : ℝ) :
    toZeroAtInftyCLM hs' (besselTranslate s y u) x =
      toZeroAtInftyCLM hs' u (x - y) := by
  have heval : ∀ z : ℝ, Continuous fun g : C₀(ℝ, ℂ) ↦ g z := fun z ↦
    (BoundedContinuousFunction.evalCLM ℝ z).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  refine congrFun ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := ℝ) (F := ℂ) s
    (p := 2) ENNReal.ofNat_ne_top).equalizer
    ((heval x).comp ((toZeroAtInftyCLM hs').continuous.comp (besselTranslate s y).continuous))
    ((heval (x - y)).comp (toZeroAtInftyCLM hs').continuous) (funext fun φ ↦ ?_)) u
  dsimp only [Function.comp_apply]
  rw [besselTranslate_toBesselPotentialSpaceCLM, toZeroAtInftyCLM_toBesselPotentialSpaceCLM,
    toZeroAtInftyCLM_toBesselPotentialSpaceCLM]; rfl

end BesselTranslation

/-! ### Banach-algebra pointwise multiplication on `H^{s}(ℝ)` for `s > 1 / 2` -/

section BesselMultiplication

private theorem memSobolev_inclusion_zero {s : ℝ} (hs0 : 0 ≤ s) (u : H^{s}(ℝ)) :
    MemSobolev s 2 (((inclusion hs0 u).toLp : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
  have hd : (((inclusion hs0 u).toLp : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) = u.toDistr := by
    rw [← (inclusion hs0 u).bessel_toDistr_eq_toLp, besselPotential_zero,
      ContinuousLinearMap.id_apply, toDistr_inclusion]
  exact hd ▸ u.memSobolev_toDistr

private theorem toBesselPotentialSpace_memSobolev_inclusion_zero {s : ℝ} (hs0 : 0 ≤ s)
    (u : H^{s}(ℝ)) :
    (memSobolev_inclusion_zero hs0 u).toBesselPotentialSpace = u := by
  ext φ
  rw [MemSobolev.toBesselPotentialSpace_toDistr, ← (inclusion hs0 u).bessel_toDistr_eq_toLp,
    besselPotential_zero, ContinuousLinearMap.id_apply, toDistr_inclusion]

private def besselMulRaw {s : ℝ} (hs : 1 / 2 < s) (u v : H^{s}(ℝ)) : H^{s}(ℝ) :=
  have hs' : Module.finrank ℝ ℝ < 2 * s := by rw [Module.finrank_self]; push_cast; linarith
  have hs0 : 0 ≤ s := by linarith
  ((memSobolev_inclusion_zero hs0 u).mul hs'
    (memSobolev_inclusion_zero hs0 v)).toBesselPotentialSpace

private theorem ae_eq_inclusion_besselMulRaw {s : ℝ} (hs : 1 / 2 < s) (u v : H^{s}(ℝ)) :
    ((inclusion (by linarith : (0 : ℝ) ≤ s) (besselMulRaw hs u v)).toLp : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (inclusion (by linarith : (0 : ℝ) ≤ s) u).toLp x *
        (inclusion (by linarith : (0 : ℝ) ≤ s) v).toLp x := by
  have hs' : Module.finrank ℝ ℝ < 2 * s := by rw [Module.finrank_self]; push_cast; linarith
  have hs0 : 0 ≤ s := by linarith
  set hu := memSobolev_inclusion_zero hs0 u
  set wLp : Lp ℂ 2 (volume : Measure ℝ) := (hu.memLp_mul hs' (inclusion hs0 v).toLp).toLp _
  have hd : (((inclusion hs0 (besselMulRaw hs u v)).toLp : Lp ℂ 2 (volume : Measure ℝ)) :
      𝓢'(ℝ, ℂ)) = (wLp : 𝓢'(ℝ, ℂ)) := by
    rw [← (inclusion hs0 (besselMulRaw hs u v)).bessel_toDistr_eq_toLp, besselPotential_zero,
      ContinuousLinearMap.id_apply, toDistr_inclusion]
    dsimp [besselMulRaw]; rw [MemSobolev.toBesselPotentialSpace_toDistr]
  rw [LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot hd]
  exact (hu.memLp_mul hs' (inclusion hs0 v).toLp).coeFn_toLp

private theorem toZeroAtInftyCLM_besselMulRaw {s : ℝ} (hs : 1 / 2 < s)
    (hs' : Module.finrank ℝ ℝ < 2 * s) (u v : H^{s}(ℝ)) :
    toZeroAtInftyCLM hs' (besselMulRaw hs u v) =
      toZeroAtInftyCLM hs' u * toZeroAtInftyCLM hs' v := by
  rw [toZeroAtInftyCLM_eq_iff]
  filter_upwards [ae_eq_inclusion_besselMulRaw hs u v, ae_eq_toZeroAtInftyCLM hs' u,
    ae_eq_toZeroAtInftyCLM hs' v] with x hmul hu hv
  rw [hmul, hu, hv]; rfl

/-- **Continuous bilinear pointwise multiplication on `H^{s}(ℝ)`** for `s > 1 / 2`, built from the
Sobolev algebra theorem `TemperedDistribution.MemSobolev.mul` and
`TemperedDistribution.exists_norm_toBesselPotentialSpace_mul_le`. -/
def besselMul {s : ℝ} (hs : 1 / 2 < s) : H^{s}(ℝ) →L[ℂ] H^{s}(ℝ) →L[ℂ] H^{s}(ℝ) :=
  have hs' : Module.finrank ℝ ℝ < 2 * s := by rw [Module.finrank_self]; push_cast; linarith
  have hs0 : 0 ≤ s := by linarith
  let hex := TemperedDistribution.exists_norm_toBesselPotentialSpace_mul_le (E := ℝ) hs'
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (besselMulRaw hs)
      (fun u₁ u₂ v ↦ toZeroAtInftyCLM_injective hs' <| by
        simp [toZeroAtInftyCLM_besselMulRaw, add_mul])
      (fun c u v ↦ toZeroAtInftyCLM_injective hs' <| by
        ext x; simp [toZeroAtInftyCLM_besselMulRaw, mul_assoc])
      (fun u v₁ v₂ ↦ toZeroAtInftyCLM_injective hs' <| by
        simp [toZeroAtInftyCLM_besselMulRaw, mul_add])
      (fun c u v ↦ toZeroAtInftyCLM_injective hs' <| by
        ext x; simp [toZeroAtInftyCLM_besselMulRaw, mul_left_comm]))
    hex.choose fun u v ↦ by
      simp only [LinearMap.mk₂_apply]
      have hbound := hex.choose_spec.2 (memSobolev_inclusion_zero hs0 u)
        (memSobolev_inclusion_zero hs0 v)
      rwa [toBesselPotentialSpace_memSobolev_inclusion_zero hs0 u,
        toBesselPotentialSpace_memSobolev_inclusion_zero hs0 v] at hbound

private theorem besselMul_eq_raw {s : ℝ} (hs : 1 / 2 < s) (u v : H^{s}(ℝ)) :
    besselMul hs u v = besselMulRaw hs u v := by unfold besselMul; simp

/-- **Pointwise compatibility of `besselMul` on `C₀(ℝ, ℂ)`**. -/
@[simp, grind =]
theorem toZeroAtInftyCLM_besselMul_apply {s : ℝ} (hs : 1 / 2 < s)
    (hs' : Module.finrank ℝ ℝ < 2 * s := by rw [Module.finrank_self]; push_cast; linarith)
    (u v : H^{s}(ℝ)) (x : ℝ) :
    toZeroAtInftyCLM hs' (besselMul hs u v) x =
      toZeroAtInftyCLM hs' u x * toZeroAtInftyCLM hs' v x := by
  rw [besselMul_eq_raw, toZeroAtInftyCLM_besselMulRaw hs hs' u v]; rfl

/-- `C₀(ℝ, ℂ)` algebra homomorphism property of `toZeroAtInftyCLM` with respect to `besselMul`. -/
theorem toZeroAtInftyCLM_besselMul {s : ℝ} (hs : 1 / 2 < s)
    (hs' : Module.finrank ℝ ℝ < 2 * s := by rw [Module.finrank_self]; push_cast; linarith)
    (u v : H^{s}(ℝ)) :
    toZeroAtInftyCLM hs' (besselMul hs u v) =
      toZeroAtInftyCLM hs' u * toZeroAtInftyCLM hs' v := by
  ext x; exact toZeroAtInftyCLM_besselMul_apply hs hs' u v x

/-- Commutativity of `besselMul`. -/
theorem besselMul_comm {s : ℝ} (hs : 1 / 2 < s) (u v : H^{s}(ℝ)) :
    besselMul hs u v = besselMul hs v u := by
  have hs' : Module.finrank ℝ ℝ < 2 * s := by rw [Module.finrank_self]; push_cast; linarith
  apply toZeroAtInftyCLM_injective hs'
  ext x; simp only [toZeroAtInftyCLM_besselMul_apply hs hs', mul_comm]

/-- Associativity of `besselMul`. -/
theorem besselMul_assoc {s : ℝ} (hs : 1 / 2 < s) (u v w : H^{s}(ℝ)) :
    besselMul hs (besselMul hs u v) w = besselMul hs u (besselMul hs v w) := by
  have hs' : Module.finrank ℝ ℝ < 2 * s := by rw [Module.finrank_self]; push_cast; linarith
  apply toZeroAtInftyCLM_injective hs'
  ext x; simp only [toZeroAtInftyCLM_besselMul_apply hs hs', mul_assoc]

end BesselMultiplication

end TauCeti.PDE
