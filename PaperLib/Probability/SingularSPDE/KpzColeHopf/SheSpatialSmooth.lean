module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.SheMultiTime
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Coordinatewise Spatial Gaussian Smoothing of SHE Chaos Kernels

This module defines the coordinatewise spatial Gaussian smoothing operator `smoothSp` and the
spatially smoothed path-noise kernel `smoothPathNoiseKernel`, and establishes:

* `smoothSp_sheChaosKernel_eq`: exact Brownian representation of $S_\delta g_n(t, x)$ on the
  ordered simplex inside $(0, t)^n$.
* `smoothSp_sheApproxChaosKernel_eq`: Brownian representation of
  $S_\delta g_n^{(\varepsilon)}(t, x)$.
* `smoothPathNoiseKernel_eq_integral`, `abs_smoothPathNoiseKernel_le`, and
  `integral_smoothPathNoiseKernel_sub_sq_le`: unperiodized integral formula, uniform bound, and
  $L^2(\mathbb{P}_B)$ convergence rate $O(\sqrt{\varepsilon})$ to the periodic heat kernel.
-/

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace ProbabilityTheory.KpzColeHopf

section SpatialSmoothing

/-- Coordinatewise Gaussian spatial smoothing operator $S_\delta$ on $(\mathbb{R} \times
\mathbb{T}^1)^n$ with variance $2\delta$ in each spatial coordinate. -/
public noncomputable def smoothSp (δ : ℝ) (n : ℕ)
    (F : (Fin n → ℝ × UnitAddTorus (Fin 1)) → ℝ)
    (z : Fin n → ℝ × UnitAddTorus (Fin 1)) : ℝ :=
  ∫ v : Fin n → ℝ,
    F (fun j ↦ ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ v j))
    ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 (2 * δ).toNNReal)

/-- Definitional unfolding lemma for `smoothSp`. -/
public lemma smoothSp_apply (δ : ℝ) (n : ℕ)
    (F : (Fin n → ℝ × UnitAddTorus (Fin 1)) → ℝ)
    (z : Fin n → ℝ × UnitAddTorus (Fin 1)) :
    smoothSp δ n F z =
      ∫ v : Fin n → ℝ,
        F (fun j ↦ ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ v j))
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 (2 * δ).toNNReal) := by rfl

/-- At chaos order $n = 0$, spatial smoothing is the identity. -/
@[simp] public lemma smoothSp_zero (δ : ℝ) (F : (Fin 0 → ℝ × UnitAddTorus (Fin 1)) → ℝ)
    (z : Fin 0 → ℝ × UnitAddTorus (Fin 1)) :
    smoothSp δ 0 F z = F z := by
  rw [smoothSp_apply]
  have hfun : (fun v : Fin 0 → ℝ ↦
      F (fun j ↦ ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ v j))) = fun _ ↦ F z :=
    funext fun v ↦ congrArg F (funext fun j ↦ j.elim0)
  rw [hfun, integral_const, probReal_univ, one_smul]

/-- Centered Gaussian integration against `u ↦ f (x - u)` equals `torusHeatFlow1D f δ x`. -/
private lemma integral_torusQuotient_sub_gaussianReal {δ : ℝ} (hδ : 0 < δ)
    {f : UnitAddTorus (Fin 1) → ℝ} (hf : Continuous f) (x : UnitAddTorus (Fin 1)) :
    ∫ v : ℝ, f (x - torusQuotient 1 fun _ ↦ v) ∂gaussianReal 0 (2 * δ).toNNReal =
      torusHeatFlow1D f δ x := by
  have hnn : (2 * δ).toNNReal = ⟨2 * δ, by positivity⟩ := by
    ext; exact Real.coe_toNNReal (2 * δ) (by positivity)
  rw [hnn]
  have hneg : ∫ v : ℝ, f (x - torusQuotient 1 fun _ ↦ v) ∂gaussianReal 0 ⟨2 * δ, by positivity⟩ =
      ∫ v : ℝ, f (x + torusQuotient 1 fun _ ↦ v) ∂gaussianReal 0 ⟨2 * δ, by positivity⟩ := by
    have hmap : (gaussianReal 0 ⟨2 * δ, by positivity⟩).map (fun v : ℝ ↦ -v) =
        gaussianReal 0 ⟨2 * δ, by positivity⟩ := by
      simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := ⟨2 * δ, by positivity⟩)
    have hfc : Continuous fun v : ℝ ↦ f (x + torusQuotient 1 fun _ ↦ v) :=
      hf.comp (continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
        (continuous_pi fun _ ↦ continuous_id)))
    calc ∫ v : ℝ, f (x - torusQuotient 1 fun _ ↦ v) ∂gaussianReal 0 ⟨2 * δ, by positivity⟩
        = ∫ v : ℝ, f (x + torusQuotient 1 fun _ ↦ -v) ∂gaussianReal 0 ⟨2 * δ, by positivity⟩ :=
          integral_congr_ae (.of_forall fun v ↦ congrArg f (by
            have hq : torusQuotient 1 (fun _ ↦ -v) = -(torusQuotient 1 fun _ ↦ v) := by
              ext i; simp only [torusQuotient_apply, Pi.neg_apply, QuotientAddGroup.mk_neg]
            rw [hq, sub_eq_add_neg]))
      _ = ∫ v : ℝ, f (x + torusQuotient 1 fun _ ↦ v) ∂((gaussianReal 0 ⟨2 * δ, by positivity⟩).map
            (fun v : ℝ ↦ -v)) :=
          (integral_map measurable_neg.aemeasurable hfc.aestronglyMeasurable).symm
      _ = ∫ v : ℝ, f (x + torusQuotient 1 fun _ ↦ v) ∂gaussianReal 0 ⟨2 * δ, by positivity⟩ := by
          rw [hmap]
  rw [hneg]
  exact integral_torusQuotient_gaussianReal hδ hf x

/-- Joint continuity of `sheChaosKernel` in `(x, y)` when the time coordinates strictly increase
inside `(0, t)`. -/
public lemma continuous_sheChaosKernel_spatial {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Continuous w₀) :
    ∀ {n : ℕ} {t : ℝ} (s : Fin n → ℝ),
      StrictMono s → (∀ j, s j ∈ Ioo (0 : ℝ) t) →
      Continuous fun p : UnitAddTorus (Fin 1) × (Fin n → UnitAddTorus (Fin 1)) ↦
        sheChaosKernel w₀ t p.1 n (fun j ↦ (s j, p.2 j))
  | 0, t, s, _, _ => by
      have h : (fun p : UnitAddTorus (Fin 1) × (Fin 0 → UnitAddTorus (Fin 1)) ↦
          sheChaosKernel w₀ t p.1 0 (fun j ↦ (s j, p.2 j))) = fun p ↦ torusHeatFlow1D w₀ t p.1 :=
        funext fun p ↦ sheChaosKernel_zero w₀ t p.1 (fun j ↦ (s j, p.2 j))
      rw [h]
      by_cases ht : 0 < t
      · exact (continuous_torusHeatFlow1D_space
          (hw₀.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ht).comp
          continuous_fst
      · have h0 : (fun p : UnitAddTorus (Fin 1) × (Fin 0 → UnitAddTorus (Fin 1)) ↦
            torusHeatFlow1D w₀ t p.1) = fun p ↦ w₀ p.1 :=
          funext fun p ↦ torusHeatFlow1D_of_nonpos w₀ (not_lt.mp ht) p.1
        rw [h0]; exact hw₀.comp continuous_fst
  | n + 1, t, s, hs_mono, hs_mem => by
      have hlast := hs_mem (Fin.last n)
      have hts : 0 < t - s (Fin.last n) := sub_pos.mpr hlast.2
      have hs_init_mono : StrictMono (Fin.init s) := fun a b hab ↦
        hs_mono (Fin.castSucc_lt_castSucc_iff.mpr hab)
      have hs_init_mem : ∀ j : Fin n, Fin.init s j ∈ Ioo (0 : ℝ) (s (Fin.last n)) := fun j ↦
        ⟨(hs_mem j.castSucc).1, hs_mono (Fin.castSucc_lt_last j)⟩
      have hfun : (fun p : UnitAddTorus (Fin 1) × (Fin (n + 1) → UnitAddTorus (Fin 1)) ↦
          sheChaosKernel w₀ t p.1 (n + 1) (fun j ↦ (s j, p.2 j))) = fun p ↦
          torusHeatKernel1D (t - s (Fin.last n)) (p.1 - p.2 (Fin.last n)) *
            sheChaosKernel w₀ (s (Fin.last n)) (p.2 (Fin.last n)) n
              (fun j ↦ (Fin.init s j, Fin.init p.2 j)) := funext fun p ↦ by
        have hsn : (fun j : Fin (n + 1) ↦ (s j, p.2 j)) =
            Fin.snoc (fun j : Fin n ↦ (Fin.init s j, Fin.init p.2 j))
              (s (Fin.last n), p.2 (Fin.last n)) := by
          ext j <;> refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [Fin.init_def]
        rw [hsn, sheChaosKernel_succ_snoc]
        simp only [hlast.1, hlast.2, and_self, ↓reduceIte]
      rw [hfun]
      have hih := continuous_sheChaosKernel_spatial hw₀ (Fin.init s) hs_init_mono hs_init_mem
      have harg : Continuous fun p : UnitAddTorus (Fin 1) ×
          (Fin (n + 1) → UnitAddTorus (Fin 1)) ↦ (p.2 (Fin.last n), Fin.init p.2) :=
        ((continuous_apply (Fin.last n)).comp continuous_snd).prodMk
          (continuous_pi fun j ↦ (continuous_apply j.castSucc).comp continuous_snd)
      exact ((continuous_torusHeatKernel1D hts).comp
        (continuous_fst.sub ((continuous_apply (Fin.last n)).comp continuous_snd))).mul
        (hih.comp harg)

/-- Brownian representation of the spatially smoothed exact SHE chaos kernel: on the ordered
simplex inside $(0, t)^n$,
$$(S_\delta g_n(t, x))(z) = \mathbb{E}_B\!\Big[w_0(X_t) \prod_{j=0}^{n-1}
  p_\delta(X_{t - s_j} - y_j)\Big].$$ -/
public theorem smoothSp_sheChaosKernel_eq {δ : ℝ} (hδ : 0 < δ) {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : Continuous w₀) :
    ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → ∀ (x : UnitAddTorus (Fin 1))
      (z : Fin n → ℝ × UnitAddTorus (Fin 1)),
      z ∈ orderedSimplex n → (∀ j, (z j).1 ∈ Ioo (0 : ℝ) t) →
      smoothSp δ n (sheChaosKernel w₀ t x n) z =
        ∫ om, w₀ (torusBM x t om) *
          (∏ j : Fin n, torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2))
          ∂stdWienerInfinitePi
  | 0, t, ht, x, z, _, _ => by
      rw [smoothSp_zero, sheChaosKernel_zero]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      exact (integral_torusBM_eq_torusHeatFlow1D ht hw₀ x).symm
  | n + 1, t, ht, x, z, hz_ord, hz_mem => by
      let u := z (Fin.last n)
      let w : Fin n → ℝ × UnitAddTorus (Fin 1) := Fin.init z
      have hu : u.1 ∈ Ioo (0 : ℝ) t := hz_mem (Fin.last n)
      have hts : 0 < t - u.1 := sub_pos.mpr hu.2
      have hs_mono : StrictMono (fun j : Fin (n + 1) ↦ (z j).1) := fun a b hab ↦ hz_ord a b hab
      have hw_ord : w ∈ orderedSimplex n := fun a b hab ↦
        hz_ord a.castSucc b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hab)
      have hw_mem : ∀ j : Fin n, (w j).1 ∈ Ioo (0 : ℝ) u.1 := fun j ↦
        ⟨(hz_mem j.castSucc).1, hz_ord j.castSucc (Fin.last n) (Fin.castSucc_lt_last j)⟩
      -- Peel off the last Gaussian coordinate via `piFinSuccAbove (Fin.last n)`
      let μG : Measure ℝ := gaussianReal 0 (2 * δ).toNNReal
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
      have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ μG)
          (μG.prod (Measure.pi fun _ : Fin n ↦ μG)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μG) (Fin.last n)
      have hker_c := continuous_sheChaosKernel_spatial hw₀ (fun j ↦ (z j).1) hs_mono hz_mem
      obtain ⟨Mker, hMker⟩ := isCompact_univ.exists_bound_of_continuousOn hker_c.continuousOn
      let Φ : ℝ × (Fin n → ℝ) → ℝ := fun p ↦
        sheChaosKernel w₀ t x (n + 1)
          (Fin.snoc (fun j : Fin n ↦ ((w j).1, (w j).2 - torusQuotient 1 fun _ ↦ p.2 j))
            (u.1, u.2 - torusQuotient 1 fun _ ↦ p.1))
      have hΦ_eq : ∀ v : Fin (n + 1) → ℝ,
          sheChaosKernel w₀ t x (n + 1)
            (fun j ↦ ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ v j)) = Φ (e v) := fun v ↦ by
        congr 1; ext j <;> refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [u, e]
        · simp [w, Fin.init_def, e]
        · simp [u, e]
        · simp [w, Fin.init_def, e]
      have hΦ_cont : Continuous Φ := by
        have he_symm_c : ∀ j : Fin (n + 1), Continuous fun p : ℝ × (Fin n → ℝ) ↦ e.symm p j :=
          fun j ↦ Fin.lastCases
            (by
              have hlast : (fun p : ℝ × (Fin n → ℝ) ↦ e.symm p (Fin.last n)) = Prod.fst :=
                funext fun p ↦ by simp [e]
              rw [hlast]; exact continuous_fst)
            (fun i ↦ by
              have hi : (fun p : ℝ × (Fin n → ℝ) ↦ e.symm p i.castSucc) = fun p ↦ p.2 i :=
                funext fun p ↦ by simp [e]
              rw [hi]; exact (continuous_apply i).comp continuous_snd) j
        have harg : Continuous fun p : ℝ × (Fin n → ℝ) ↦
            (x, fun j : Fin (n + 1) ↦ (z j).2 - torusQuotient 1 fun _ ↦ e.symm p j) :=
          continuous_const.prodMk (continuous_pi fun j ↦
            continuous_const.sub ((isOpenQuotientMap_torusQuotient 1).continuous.comp
              (continuous_pi fun _ ↦ he_symm_c j)))
        have heq : Φ = fun p ↦ sheChaosKernel w₀ t x (n + 1)
            (fun j ↦ ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ e.symm p j)) :=
          funext fun p ↦ by rw [hΦ_eq (e.symm p), e.apply_symm_apply]
        rw [heq]; exact hker_c.comp harg
      have hΦ_int : Integrable Φ (μG.prod (Measure.pi fun _ : Fin n ↦ μG)) :=
        Integrable.of_bound hΦ_cont.aestronglyMeasurable Mker (.of_forall fun p ↦ by
          have heq : Φ p = sheChaosKernel w₀ t x (n + 1)
              (fun j ↦ ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ e.symm p j)) := by
            rw [hΦ_eq (e.symm p), e.apply_symm_apply]
          rw [heq]; exact hMker (x, _) (mem_univ _))
      -- Inner Brownian expectation `G y'`
      let G : UnitAddTorus (Fin 1) → ℝ := fun y' ↦
        ∫ om₂, w₀ (torusBM y' u.1 om₂) *
          (∏ j : Fin n, torusHeatKernel1D δ (torusBM y' (u.1 - (w j).1) om₂ - (w j).2))
          ∂stdWienerInfinitePi
      have hG_c : Continuous G :=
        continuous_integral_brownian_prod (fun j : Fin n ↦ u.1 - (w j).1)
          (fun j ↦ (continuous_torusHeatKernel1D hδ).comp (continuous_id.sub continuous_const)) hw₀
      have hstep1 : smoothSp δ (n + 1) (sheChaosKernel w₀ t x (n + 1)) z =
          ∫ v₁ : ℝ, torusHeatKernel1D (t - u.1) (x - (u.2 - torusQuotient 1 fun _ ↦ v₁)) *
            G (u.2 - torusQuotient 1 fun _ ↦ v₁) ∂μG := by
        rw [smoothSp_apply]
        change ∫ v : Fin (n + 1) → ℝ, sheChaosKernel w₀ t x (n + 1)
            (fun j ↦ ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ v j))
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ μG) = _
        rw [integral_congr_ae (.of_forall hΦ_eq), hmp.integral_comp' Φ, integral_prod _ hΦ_int]
        refine integral_congr_ae (.of_forall fun v₁ ↦ ?_)
        dsimp only [Φ]
        simp_rw [sheChaosKernel_succ_snoc]
        simp only [hu.1, hu.2, and_self, ↓reduceIte]
        rw [integral_const_mul]
        congr 1
        exact smoothSp_sheChaosKernel_eq hδ hw₀ n hu.1.le (u.2 - torusQuotient 1 fun _ ↦ v₁)
          w hw_ord hw_mem
      -- Convert Gaussian integral over `v₁` to `torusHeatFlow1D` at time `t - u.1`
      have hH_c : Continuous fun y' : UnitAddTorus (Fin 1) ↦
          torusHeatKernel1D (t - u.1) (x - y') * G y' :=
        ((continuous_torusHeatKernel1D hts).comp (continuous_const.sub continuous_id)).mul hG_c
      have hF_c : Continuous fun y' : UnitAddTorus (Fin 1) ↦
          torusHeatKernel1D δ (y' - u.2) * G y' :=
        ((continuous_torusHeatKernel1D hδ).comp (continuous_id.sub continuous_const)).mul hG_c
      have hstep2 : ∫ v₁ : ℝ, torusHeatKernel1D (t - u.1) (x - (u.2 - torusQuotient 1 fun _ ↦ v₁)) *
            G (u.2 - torusQuotient 1 fun _ ↦ v₁) ∂μG =
          ∫ om₁, torusHeatKernel1D δ (torusBM x (t - u.1) om₁ - u.2) *
            G (torusBM x (t - u.1) om₁) ∂stdWienerInfinitePi := by
        rw [integral_torusQuotient_sub_gaussianReal hδ hH_c u.2,
          torusHeatFlow1D_of_pos _ hδ u.2, integral_torusBM_eq_torusHeatFlow1D hts.le hF_c x,
          torusHeatFlow1D_of_pos _ hts x]
        refine integral_congr_ae (.of_forall fun y' ↦ ?_)
        dsimp only
        have hsym : torusHeatKernel1D δ (u.2 - y') = torusHeatKernel1D δ (y' - u.2) := by
          rw [← torusHeatKernel1D_neg δ (y' - u.2), neg_sub]
        rw [hsym]; ring
      -- Recombine the two independent Brownian segments via `integral_truncPath_shiftPath`
      let s₀ : ℝ := t - u.1
      let Ψ : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → ℝ := fun q ↦
        let y' : UnitAddTorus (Fin 1) := x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * q.1 s₀.toNNReal
        torusHeatKernel1D δ (y' - u.2) *
          (w₀ (y' + torusQuotient 1 fun _ ↦ Real.sqrt 2 * q.2 u.1.toNNReal) *
            ∏ j : Fin n, torusHeatKernel1D δ
              ((y' + torusQuotient 1 fun _ ↦ Real.sqrt 2 * q.2 (u.1 - (w j).1).toNNReal) -
                (w j).2))
      have hy'_c : Continuous fun q : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) ↦
          x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * q.1 s₀.toNNReal :=
        continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
          (continuous_pi fun _ ↦ continuous_const.mul
            ((continuous_eval_const s₀.toNNReal).comp continuous_fst)))
      have hΨ_c : Continuous Ψ :=
        ((continuous_torusHeatKernel1D hδ).comp (hy'_c.sub continuous_const)).mul
          ((hw₀.comp (hy'_c.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
            (continuous_pi fun _ ↦ continuous_const.mul
              ((continuous_eval_const u.1.toNNReal).comp continuous_snd))))).mul
          (continuous_finsetProd _ fun j _ ↦
            (continuous_torusHeatKernel1D hδ).comp
              ((hy'_c.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
                (continuous_pi fun _ ↦ continuous_const.mul
                  ((continuous_eval_const (u.1 - (w j).1).toNNReal).comp continuous_snd)))).sub
                continuous_const)))
      obtain ⟨Mw₀, hMw₀⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀.continuousOn
      let Mδ : ℝ := 1 + (2 * Real.sqrt (Real.pi * δ))⁻¹
      have hΨ_int : Integrable (fun p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) ↦
          Ψ (truncPath s₀.toNNReal (gluedWienerPath p.1), gluedWienerPath p.2))
          (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
        Integrable.of_bound
          (hΨ_c.measurable.comp (((measurable_truncPath s₀.toNNReal).comp
            (measurable_gluedWienerPath.comp measurable_fst)).prodMk
            (measurable_gluedWienerPath.comp measurable_snd))).aestronglyMeasurable
          (Mδ * (max 0 Mw₀ * Mδ ^ n)) (.of_forall fun p ↦ by
            dsimp only [Ψ]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod,
              abs_of_nonneg (torusHeatKernel1D_nonneg δ _)]
            exact mul_le_mul (torusHeatKernel1D_le hδ _)
              (mul_le_mul ((Real.norm_eq_abs _ ▸ hMw₀ _ (mem_univ _)).trans (le_max_right 0 Mw₀))
                ((Finset.prod_le_prod₀ (g := fun _ : Fin n ↦ Mδ)
                  (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
                  rw [abs_of_nonneg (torusHeatKernel1D_nonneg δ _)]
                  exact torusHeatKernel1D_le hδ _).trans_eq (by simp))
                (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (le_max_left 0 Mw₀))
              (by positivity) (by dsimp only [Mδ]; positivity))
      have hbm_split : ∀ (r : ℝ) (hr : s₀ ≤ r) (om : ℕ → C(unitInterval, ℝ)),
          torusBM x r om =
            (x + torusQuotient 1 fun _ ↦
              Real.sqrt 2 * truncPath s₀.toNNReal (gluedWienerPath om) s₀.toNNReal) +
            torusQuotient 1 fun _ ↦
              Real.sqrt 2 * shiftPath s₀.toNNReal (gluedWienerPath om) (r - s₀).toNNReal :=
        fun r hr om ↦ by
          have hr_eq : s₀.toNNReal + (r - s₀).toNNReal = r.toNNReal := by
            ext
            simp only [NNReal.coe_add, Real.coe_toNNReal s₀ hts.le,
              Real.coe_toNNReal (r - s₀) (sub_nonneg.mpr hr),
              Real.coe_toNNReal r (hts.le.trans hr)]
            ring
          rw [torusBM_apply, truncPath_apply, min_self, shiftPath_apply, hr_eq,
            gluedWienerPath_apply, gluedWienerPath_apply, add_assoc]
          congr 1; ext i
          simp only [torusQuotient_apply, Pi.add_apply, ← QuotientAddGroup.mk_add]
          congr 1; ring
      have hΨ_pt : ∀ om, w₀ (torusBM x t om) *
          (∏ j : Fin (n + 1), torusHeatKernel1D δ (torusBM x (t - (z j).1) om - (z j).2)) =
          Ψ (truncPath s₀.toNNReal (gluedWienerPath om),
            shiftPath s₀.toNNReal (gluedWienerPath om)) := fun om ↦ by
        rw [Fin.prod_univ_castSucc]
        dsimp only [Ψ]
        have ht_ge : s₀ ≤ t := by dsimp only [s₀]; linarith [hu.1]
        have ht_sub : t - s₀ = u.1 := by dsimp only [s₀]; ring
        have hlast_bm : torusBM x (t - (z (Fin.last n)).1) om =
            x + torusQuotient 1 fun _ ↦
              Real.sqrt 2 * truncPath s₀.toNNReal (gluedWienerPath om) s₀.toNNReal := by
          rw [torusBM_apply, truncPath_apply, min_self, gluedWienerPath_apply]
        rw [hbm_split t ht_ge om, ht_sub, hlast_bm]
        have hpr_eq : ∏ j : Fin n, torusHeatKernel1D δ
            (torusBM x (t - (z j.castSucc).1) om - (z j.castSucc).2) =
            ∏ j : Fin n, torusHeatKernel1D δ
              (((x + torusQuotient 1 fun _ ↦
                  Real.sqrt 2 * truncPath s₀.toNNReal (gluedWienerPath om) s₀.toNNReal) +
                torusQuotient 1 fun _ ↦
                  Real.sqrt 2 * shiftPath s₀.toNNReal (gluedWienerPath om)
                    (u.1 - (w j).1).toNNReal) - (w j).2) :=
          Finset.prod_congr rfl fun j _ ↦ by
            have hlt_j : (z j.castSucc).1 < u.1 := (hw_mem j).2
            have hj_ge : s₀ ≤ t - (z j.castSucc).1 := by
              dsimp only [s₀]; linarith
            have hj_sub : (t - (z j.castSucc).1) - s₀ = u.1 - (w j).1 := by
              dsimp only [s₀, w, u, Fin.init_def]; ring
            rw [hbm_split (t - (z j.castSucc).1) hj_ge om, hj_sub]; rfl
        rw [hpr_eq]; ring
      rw [hstep1, hstep2, integral_congr_ae (.of_forall hΨ_pt),
        integral_truncPath_shiftPath s₀.toNNReal hΨ_c.measurable hΨ_int]
      refine integral_congr_ae (.of_forall fun om₁ ↦ ?_)
      dsimp only [Ψ, G]
      have hy_eq : x + torusQuotient 1 (fun _ ↦
          Real.sqrt 2 * truncPath s₀.toNNReal (gluedWienerPath om₁) s₀.toNNReal) =
          torusBM x (t - u.1) om₁ := by
        rw [torusBM_apply, truncPath_apply, min_self, gluedWienerPath_apply]
      rw [hy_eq, integral_const_mul]
      congr 1
      exact integral_congr_ae (.of_forall fun om₂ ↦ by
        simp only [torusBM_apply, gluedWienerPath_apply])

/-- Spatially Gaussian-smoothed path-noise kernel
$(S_\delta \varphi_{\varepsilon, t, x, \gamma})(s, y) = \mathbb{E}_{V \sim \mathcal{N}(0, 2\delta)}
[\varphi_{\varepsilon, t, x, \gamma}(s, y - V)]$. -/
public noncomputable def smoothPathNoiseKernel (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε δ t : ℝ)
    (x : UnitAddTorus (Fin 1)) (γ : C(ℝ≥0, ℝ)) (sy : ℝ × UnitAddTorus (Fin 1)) : ℝ :=
  ∫ v : ℝ, pathNoiseKernel ρ ε t x γ (sy.1, sy.2 - torusQuotient 1 fun _ ↦ v)
    ∂gaussianReal 0 (2 * δ).toNNReal

/-- Definitional unfolding lemma for `smoothPathNoiseKernel`. -/
public lemma smoothPathNoiseKernel_apply (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε δ t : ℝ)
    (x : UnitAddTorus (Fin 1)) (γ : C(ℝ≥0, ℝ)) (sy : ℝ × UnitAddTorus (Fin 1)) :
    smoothPathNoiseKernel ρ ε δ t x γ sy =
      ∫ v : ℝ, pathNoiseKernel ρ ε t x γ (sy.1, sy.2 - torusQuotient 1 fun _ ↦ v)
        ∂gaussianReal 0 (2 * δ).toNNReal := by rfl

/-- Brownian representation of the spatially smoothed approximating SHE chaos kernel:
$$(S_\delta g_n^{(\varepsilon)}(t, x))(z) = \mathbb{E}_B\!\Big[w_0(X_t)\,\Phi_\varepsilon(t, B)
  \prod_{j=0}^{n-1} (S_\delta \varphi_{\varepsilon, t, x, B})(z_j)\Big].$$ -/
public theorem smoothSp_sheApproxChaosKernel_eq {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε δ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀) (x : UnitAddTorus (Fin 1))
    (n : ℕ) (z : Fin n → ℝ × UnitAddTorus (Fin 1)) :
    smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z =
      ∫ om, w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) *
        (∏ j : Fin n, smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) (z j))
        ∂stdWienerInfinitePi := by
  let μG : Measure ℝ := gaussianReal 0 (2 * δ).toNNReal
  let μPi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μG
  obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀.continuousOn
  obtain ⟨Er, hEr_nn, hEr⟩ := exists_bound_renormFactor hρ ε ht
  obtain ⟨Kp, hKp_nn, hKp⟩ := exists_bound_pathNoiseKernel hρ ε ht
  have hphi_c := continuous_renormFactor hρ ε ht
  have hpk_m := (continuous_pathNoiseKernel_joint hρ ε t x).measurable
  have hjoint_m : Measurable fun p : (Fin n → ℝ) × (ℕ → C(unitInterval, ℝ)) ↦
      w₀ (torusBM x t p.2) * renormFactor ρ ε t (gluedWienerPath p.2) *
        ∏ j : Fin n, pathNoiseKernel ρ ε t x (gluedWienerPath p.2)
          ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ p.1 j) := by
    refine ((hw₀.measurable.comp ((measurable_torusBM x t).comp measurable_snd)).mul
      ((hphi_c.measurable.comp (measurable_gluedWienerPath.comp measurable_snd)))).mul ?_
    refine Finset.measurable_prod _ fun j _ ↦ ?_
    exact hpk_m.comp (f := fun p : (Fin n → ℝ) × (ℕ → C(unitInterval, ℝ)) ↦
      (gluedWienerPath p.2, ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ p.1 j)))
      ((measurable_gluedWienerPath.comp measurable_snd).prodMk
        (measurable_const.prodMk (measurable_const.sub
          ((isOpenQuotientMap_torusQuotient 1).continuous.measurable.comp
            (Measurable.of_eval fun _ ↦ (measurable_pi_apply j).comp measurable_fst)))))
  have hjoint_int : Integrable (fun p : (Fin n → ℝ) × (ℕ → C(unitInterval, ℝ)) ↦
      w₀ (torusBM x t p.2) * renormFactor ρ ε t (gluedWienerPath p.2) *
        ∏ j : Fin n, pathNoiseKernel ρ ε t x (gluedWienerPath p.2)
          ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ p.1 j))
      (μPi.prod stdWienerInfinitePi) :=
    Integrable.of_bound hjoint_m.aestronglyMeasurable (max 0 Mw * Er * Kp ^ n)
      (.of_forall fun p ↦ by
      have hp : 0 < renormFactor ρ ε t (gluedWienerPath p.2) := by
        rw [renormFactor_apply]; exact Real.exp_pos _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp, Finset.abs_prod]
      exact mul_le_mul (mul_le_mul ((Real.norm_eq_abs _ ▸ hMw _ (mem_univ _)).trans
        (le_max_right 0 Mw)) (hEr _) hp.le (le_max_left 0 Mw))
        ((Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hKp _ _ _).trans_eq (by simp))
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
  rw [smoothSp_apply]
  simp_rw [sheApproxChaosKernel_apply]
  change ∫ v : Fin n → ℝ, (∫ om, w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om) *
      ∏ j : Fin n, pathNoiseKernel ρ ε t x (gluedWienerPath om)
        ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ v j) ∂stdWienerInfinitePi) ∂μPi = _
  rw [integral_integral_swap hjoint_int]
  refine integral_congr_ae (.of_forall fun om ↦ ?_)
  dsimp only
  rw [integral_const_mul]
  congr 1
  exact integral_fintype_prod_eq_prod
    (fun j (v : ℝ) ↦ pathNoiseKernel ρ ε t x (gluedWienerPath om)
      ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ v))

/-- Joint continuity of `(γ, sy) ↦ smoothPathNoiseKernel ρ ε δ t x γ sy`. -/
public lemma continuous_smoothPathNoiseKernel_joint {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε δ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin 1)) :
    Continuous fun p : C(ℝ≥0, ℝ) × (ℝ × UnitAddTorus (Fin 1)) ↦
      smoothPathNoiseKernel ρ ε δ t x p.1 p.2 := by
  obtain ⟨Kp, _, hKp⟩ := exists_bound_pathNoiseKernel hρ ε ht
  have hpk_c := continuous_pathNoiseKernel_joint hρ ε t x
  have heq : (fun p : C(ℝ≥0, ℝ) × (ℝ × UnitAddTorus (Fin 1)) ↦
      smoothPathNoiseKernel ρ ε δ t x p.1 p.2) = fun p ↦
      ∫ v : ℝ, pathNoiseKernel ρ ε t x p.1 (p.2.1, p.2.2 - torusQuotient 1 fun _ ↦ v)
        ∂gaussianReal 0 (2 * δ).toNNReal :=
    funext fun p ↦ smoothPathNoiseKernel_apply ρ ε δ t x p.1 p.2
  rw [heq]
  refine continuous_of_dominated (bound := fun _ ↦ Kp) (fun p ↦ ?_)
    (fun _ ↦ .of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hKp _ _ _)
    (integrable_const _) (.of_forall fun v ↦ ?_)
  · exact (hpk_c.comp (continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.sub ((isOpenQuotientMap_torusQuotient 1).continuous.comp
        (continuous_pi fun _ ↦ continuous_id)))))).aestronglyMeasurable
  · exact hpk_c.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (((continuous_snd.comp continuous_snd).sub continuous_const))))

/-- Exact unperiodized space-time integral representation of `smoothPathNoiseKernel`:
$$(S_\delta \varphi_{\varepsilon, t, x, \gamma})(s, y) = \int_0^t \int_{\mathbb{R}}
  p_\delta\big(x + \sqrt{2}\gamma_u - y - \xi\big)\,\rho_\varepsilon(t - u - s, \xi)\,
  \mathrm{d}\xi\,\mathrm{d}u.$$ -/
public theorem smoothPathNoiseKernel_eq_integral {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ)
    (x : UnitAddTorus (Fin 1)) (γ : C(ℝ≥0, ℝ)) (sy : ℝ × UnitAddTorus (Fin 1)) :
    smoothPathNoiseKernel ρ ε δ t x γ sy =
      ∫ u in Ioc (0 : ℝ) t, ∫ ξ : ℝ,
        torusHeatKernel1D δ
          ((x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) - sy.2 -
            torusQuotient 1 fun _ ↦ ξ) *
        parabolicRescale 1 ρ ε (t - u - sy.1, fun _ ↦ ξ) := by
  let μG : Measure ℝ := gaussianReal 0 (2 * δ).toNNReal
  have hper_c := continuous_torusPeriodizedKernel_of_continuous hρ.1.continuous hρ.2.1 ε
  obtain ⟨C, _, hC⟩ := exists_bound_torusPeriodizedKernel hρ.1.continuous hρ.2.1 ε
  have hγ_c : Continuous fun u : ℝ ↦ x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal :=
    continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
      (continuous_pi fun _ ↦ continuous_const.mul (γ.continuous.comp continuous_real_toNNReal)))
  have hjoint_c : Continuous fun p : ℝ × ℝ ↦ torusPeriodizedKernel 1 ρ ε
      (t - p.2 - sy.1, (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ p.2.toNNReal) -
        (sy.2 - torusQuotient 1 fun _ ↦ p.1)) :=
    hper_c.comp (((continuous_const.sub continuous_snd).sub continuous_const).prodMk
      ((hγ_c.comp continuous_snd).sub (continuous_const.sub
        ((isOpenQuotientMap_torusQuotient 1).continuous.comp
          (continuous_pi fun _ ↦ continuous_fst)))))
  have hjoint_int : Integrable (fun p : ℝ × ℝ ↦ torusPeriodizedKernel 1 ρ ε
      (t - p.2 - sy.1, (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ p.2.toNNReal) -
        (sy.2 - torusQuotient 1 fun _ ↦ p.1)))
      (μG.prod (volume.restrict (Ioc (0 : ℝ) t))) :=
    ((integrable_const (μ := μG) C).mul_prod
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))).mono'
      hjoint_c.aestronglyMeasurable (.of_forall fun _ ↦ by simpa only [mul_one] using hC _)
  rw [smoothPathNoiseKernel_apply]
  simp_rw [pathNoiseKernel_apply]
  change ∫ v : ℝ, (∫ u in Ioc (0 : ℝ) t, torusPeriodizedKernel 1 ρ ε
      (t - u - sy.1, (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) -
        (sy.2 - torusQuotient 1 fun _ ↦ v))) ∂μG = _
  rw [integral_integral_swap hjoint_int]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  let a : UnitAddTorus (Fin 1) := (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) - sy.2
  let τ : ℝ := t - u - sy.1
  have hsub_eq : ∀ v : ℝ, (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) -
      (sy.2 - torusQuotient 1 fun _ ↦ v) = a + torusQuotient 1 fun _ ↦ v := fun v ↦ by
    dsimp only [a]; abel
  have hnn : (2 * δ).toNNReal = ⟨2 * δ, by positivity⟩ := by
    ext; exact Real.coe_toNNReal (2 * δ) (by positivity)
  have hslice_c : Continuous fun w : UnitAddTorus (Fin 1) ↦ torusPeriodizedKernel 1 ρ ε (τ, w) :=
    hper_c.comp (continuous_const.prodMk continuous_id)
  calc ∫ v : ℝ, torusPeriodizedKernel 1 ρ ε
          (τ, (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) -
            (sy.2 - torusQuotient 1 fun _ ↦ v)) ∂μG
      = ∫ v : ℝ, torusPeriodizedKernel 1 ρ ε (τ, a + torusQuotient 1 fun _ ↦ v)
          ∂gaussianReal 0 ⟨2 * δ, by positivity⟩ := by
        dsimp only [μG]; rw [hnn]
        exact integral_congr_ae (.of_forall fun v ↦ by dsimp only; rw [hsub_eq v])
    _ = torusHeatFlow1D (fun w ↦ torusPeriodizedKernel 1 ρ ε (τ, w)) δ a :=
        integral_torusQuotient_gaussianReal hδ hslice_c a
    _ = ∫ w : UnitAddTorus (Fin 1), torusHeatKernel1D δ (a - w) *
          torusPeriodizedKernel 1 ρ ε (τ, w) := torusHeatFlow1D_of_pos _ hδ a
    _ = ∫ ξ : ℝ, torusHeatKernel1D δ (a - torusQuotient 1 fun _ ↦ ξ) *
          parabolicRescale 1 ρ ε (τ, fun _ ↦ ξ) := by
        let g : ℝ → ℝ := fun ξ ↦ torusHeatKernel1D δ (a - torusQuotient 1 fun _ ↦ ξ) *
          parabolicRescale 1 ρ ε (τ, fun _ ↦ ξ)
        have hpar_c : Continuous (parabolicRescale 1 ρ ε) :=
          (parabolicRescale_contDiff hρ.1 ε).continuous
        have hpar_cs : HasCompactSupport (parabolicRescale 1 ρ ε) :=
          parabolicRescale_hasCompactSupport hρ.2.1 ε
        have hg_c : Continuous g :=
          ((continuous_torusHeatKernel1D hδ).comp (continuous_const.sub
            ((isOpenQuotientMap_torusQuotient 1).continuous.comp
              (continuous_pi fun _ ↦ continuous_id)))).mul
          (hpar_c.comp (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id)))
        have hg_cs : HasCompactSupport g := by
          obtain ⟨R, hR⟩ := hpar_cs.isCompact.isBounded.subset_closedBall (0 : ℝ × (Fin 1 → ℝ))
          refine HasCompactSupport.of_support_subset_isCompact
            (isCompact_Icc (a := -(max 0 R)) (b := max 0 R)) fun ξ hξ ↦ ?_
          have hne : parabolicRescale 1 ρ ε (τ, fun _ ↦ ξ) ≠ 0 := right_ne_zero_of_mul hξ
          have hmem := hR (subset_tsupport _ hne)
          rw [Metric.mem_closedBall, dist_zero_right] at hmem
          have hnorm : |ξ| ≤ ‖(τ, (fun _ : Fin 1 ↦ ξ))‖ := by
            have h1 : ‖(fun _ : Fin 1 ↦ ξ)‖ ≤ ‖(τ, (fun _ : Fin 1 ↦ ξ))‖ := le_max_right _ _
            have h2 : |ξ| ≤ ‖(fun _ : Fin 1 ↦ ξ)‖ := by
              simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun _ : Fin 1 ↦ ξ) (0 : Fin 1)
            exact h2.trans h1
          have habs : |ξ| ≤ max 0 R := (hnorm.trans hmem).trans (le_max_right 0 R)
          exact abs_le.mp habs
        rw [← integral_periodized_eq_real hg_c hg_cs]
        refine integral_congr_ae (.of_forall fun w ↦ ?_)
        dsimp only
        rw [torusPeriodizedKernel_apply, ← tsum_mul_left]
        let e1 : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
        rw [← e1.tsum_eq]
        refine tsum_congr fun k ↦ ?_
        dsimp only [g, e1, Equiv.funUnique_apply]
        have hq : torusQuotient 1 (fun _ ↦ torusLift w 0 + (k 0 : ℝ)) = w := by
          have hadd : torusQuotient 1 (fun _ ↦ torusLift w 0 + (k 0 : ℝ)) =
              torusQuotient 1 (fun _ ↦ torusLift w 0) := by
            ext i
            have hi : i = 0 := Subsingleton.elim i 0; subst hi
            simp only [torusQuotient_apply]
            have hm : ((k 0 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
              rw [QuotientAddGroup.eq_zero_iff]; exact ⟨k 0, by simp⟩
            rw [QuotientAddGroup.mk_add, hm, add_zero]
          rw [hadd]
          have hfun : (fun _ : Fin 1 ↦ torusLift w 0) = torusLift w :=
            funext fun i ↦ congrArg (torusLift w) (Subsingleton.elim 0 i)
          rw [hfun, torusQuotient_torusLift]
        have harg : torusLift w + (fun i : Fin 1 ↦ (k i : ℝ)) =
            fun _ ↦ torusLift w 0 + (k 0 : ℝ) :=
          funext fun i ↦ by
            simp only [Pi.add_apply, Subsingleton.elim i (0 : Fin 1)]
        change torusHeatKernel1D δ (a - w) *
            parabolicRescale 1 ρ ε (τ, torusLift w + fun i ↦ (k i : ℝ)) =
          torusHeatKernel1D δ (a - torusQuotient 1 fun _ ↦ torusLift w 0 + (k 0 : ℝ)) *
            parabolicRescale 1 ρ ε (τ, fun _ ↦ torusLift w 0 + (k 0 : ℝ))
        rw [hq, harg]

/-- Parabolic rescaling preserves the $L^1$ norm of $\rho$ for $\varepsilon > 0$. -/
private lemma integral_abs_parabolicRescale {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {ε : ℝ} (hε : 0 < ε) :
    ∫ tx : ℝ × (Fin 1 → ℝ), |parabolicRescale 1 ρ ε tx| = ∫ tx : ℝ × (Fin 1 → ℝ), |ρ tx| := by
  have hint : Integrable (fun tx : ℝ × (Fin 1 → ℝ) ↦ |ρ (tx.1 / ε ^ 2, ε⁻¹ • tx.2)|) := by
    have h1 := ((parabolicRescale_contDiff hρ.1 ε).continuous.abs.integrable_of_hasCompactSupport
      (μ := volume) (parabolicRescale_hasCompactSupport hρ.2.1 ε).norm).const_mul (ε ^ (1 + 2))
    refine h1.congr (.of_forall fun tx ↦ ?_); dsimp only
    rw [parabolicRescale_of_pos ρ hε, abs_mul,
      abs_of_pos (inv_pos.mpr (pow_pos hε 3)), ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hε.ne'), one_mul]
  have hfun : (fun tx : ℝ × (Fin 1 → ℝ) ↦ |parabolicRescale 1 ρ ε tx|) =
      fun tx ↦ (ε ^ (1 + 2))⁻¹ * |ρ (tx.1 / ε ^ 2, ε⁻¹ • tx.2)| := funext fun tx ↦ by
    rw [parabolicRescale_of_pos ρ hε, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hε 3))]
  rw [hfun, integral_const_mul, Measure.volume_eq_prod, integral_prod _ hint]
  have hinner : ∀ s : ℝ, (∫ x : Fin 1 → ℝ, |ρ (s / ε ^ 2, ε⁻¹ • x)|) =
      ε ^ 1 * ∫ y : Fin 1 → ℝ, |ρ (s / ε ^ 2, y)| := fun s ↦ by
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun y ↦ |ρ (s / ε ^ 2, y)|) hε.le,
      Module.finrank_fin_fun, smul_eq_mul]
  simp_rw [hinner]
  rw [integral_const_mul, Measure.integral_comp_div (fun s ↦ ∫ y : Fin 1 → ℝ, |ρ (s, y)|),
    abs_of_pos (pow_pos hε 2), smul_eq_mul, ← integral_prod _ hρ.integrable.abs,
    ← Measure.volume_eq_prod]
  field_simp [hε.ne']

/-- Iterated `ℝ × ℝ` integral of `|parabolicRescale 1 ρ ε (t - u - s, fun _ ↦ ξ)|` equals
`∫ w, |ρ w|`. -/
private lemma integral_integral_abs_parabolicRescale_shift {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ |parabolicRescale 1 ρ ε (a - p.1, fun _ ↦ p.2)|) ∧
      ∫ u : ℝ, ∫ ξ : ℝ, |parabolicRescale 1 ρ ε (a - u, fun _ ↦ ξ)| =
        ∫ w : ℝ × (Fin 1 → ℝ), |ρ w| := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × (Fin 1 → ℝ)) :=
    (MeasurableEquiv.subLeft a).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hmp : MeasurePreserving e volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.subLeft a) volume volume :=
      Measure.measurePreserving_sub_left volume a
    have h2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm volume volume :=
      (volume_preserving_funUnique (Fin 1) ℝ).symm
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact h1.prod h2
  have hpar_int : Integrable (fun w : ℝ × (Fin 1 → ℝ) ↦ |parabolicRescale 1 ρ ε w|) :=
    (parabolicRescale_contDiff hρ.1 ε).continuous.abs.integrable_of_hasCompactSupport
      (parabolicRescale_hasCompactSupport hρ.2.1 ε).norm
  have hcomp_int : Integrable (fun p : ℝ × ℝ ↦ |parabolicRescale 1 ρ ε (e p)|) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hpar_int
  have he_eq : ∀ p : ℝ × ℝ, e p = (a - p.1, fun _ ↦ p.2) := fun _ ↦ rfl
  have hcomp_int' : Integrable (fun p : ℝ × ℝ ↦ |parabolicRescale 1 ρ ε (a - p.1, fun _ ↦ p.2)|) :=
    hcomp_int.congr (.of_forall fun p ↦ by dsimp only; rw [he_eq p])
  refine ⟨hcomp_int', ?_⟩
  rw [← integral_prod _ hcomp_int', ← Measure.volume_eq_prod]
  calc ∫ p : ℝ × ℝ, |parabolicRescale 1 ρ ε (a - p.1, fun _ ↦ p.2)|
      = ∫ p : ℝ × ℝ, |parabolicRescale 1 ρ ε (e p)| :=
        integral_congr_ae (.of_forall fun p ↦ by dsimp only; rw [he_eq p])
    _ = ∫ w : ℝ × (Fin 1 → ℝ), |parabolicRescale 1 ρ ε w| :=
        hmp.integral_comp' (fun w : ℝ × (Fin 1 → ℝ) ↦ |parabolicRescale 1 ρ ε w|)
    _ = ∫ w : ℝ × (Fin 1 → ℝ), |ρ w| := integral_abs_parabolicRescale hρ hε

/-- Uniform upper bound on `smoothPathNoiseKernel`, independent of $\varepsilon > 0$, $t \ge 0$,
$x$, $\gamma$, and $(s, y)$:
$$|(S_\delta \varphi_{\varepsilon, t, x, \gamma})(s, y)| \le
  \big(1 + (2\sqrt{\pi\delta})^{-1}\big) \|\rho\|_{L^1}.$$ -/
public theorem abs_smoothPathNoiseKernel_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (t : ℝ)
    (x : UnitAddTorus (Fin 1)) (γ : C(ℝ≥0, ℝ)) (sy : ℝ × UnitAddTorus (Fin 1)) :
    |smoothPathNoiseKernel ρ ε δ t x γ sy| ≤
      (1 + (2 * Real.sqrt (Real.pi * δ))⁻¹) * ∫ w : ℝ × (Fin 1 → ℝ), |ρ w| := by
  let Mδ : ℝ := 1 + (2 * Real.sqrt (Real.pi * δ))⁻¹
  have hMδ_nn : 0 ≤ Mδ := by dsimp only [Mδ]; positivity
  rw [smoothPathNoiseKernel_eq_integral hρ ε hδ t x γ sy]
  obtain ⟨hint_abs, heq_abs⟩ := integral_integral_abs_parabolicRescale_shift hρ hε (t - sy.1)
  have hshift_eq : ∀ u : ℝ, t - u - sy.1 = (t - sy.1) - u := fun u ↦ by ring
  have hinner_int : ∀ u : ℝ, Integrable (fun ξ : ℝ ↦
      |parabolicRescale 1 ρ ε ((t - sy.1) - u, fun _ ↦ ξ)|) := fun u ↦ by
    have hpar_c := (parabolicRescale_contDiff hρ.1 ε).continuous
    have hpar_cs := parabolicRescale_hasCompactSupport hρ.2.1 ε
    refine (hpar_c.comp (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id))).abs
      |>.integrable_of_hasCompactSupport ?_
    obtain ⟨R, hR⟩ := hpar_cs.isCompact.isBounded.subset_closedBall (0 : ℝ × (Fin 1 → ℝ))
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(max 0 R)) (b := max 0 R)) fun ξ hξ ↦ ?_
    have hne : parabolicRescale 1 ρ ε ((t - sy.1) - u, fun _ ↦ ξ) ≠ 0 := by
      intro h0; exact hξ (by simp [h0])
    have hmem := hR (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have h1 : ‖(fun _ : Fin 1 ↦ ξ)‖ ≤ ‖((t - sy.1) - u, (fun _ : Fin 1 ↦ ξ))‖ := le_max_right _ _
    have h2 : |ξ| ≤ ‖(fun _ : Fin 1 ↦ ξ)‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun _ : Fin 1 ↦ ξ) (0 : Fin 1)
    exact abs_le.mp ((h2.trans h1).trans (hmem.trans (le_max_right 0 R)))
  have houter_int : Integrable (fun u : ℝ ↦
      ∫ ξ : ℝ, |parabolicRescale 1 ρ ε ((t - sy.1) - u, fun _ ↦ ξ)|) :=
    hint_abs.integral_prod_left
  have hpt : ∀ u : ℝ, |∫ ξ : ℝ, torusHeatKernel1D δ
        ((x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) - sy.2 -
          torusQuotient 1 fun _ ↦ ξ) *
        parabolicRescale 1 ρ ε (t - u - sy.1, fun _ ↦ ξ)| ≤
      Mδ * ∫ ξ : ℝ, |parabolicRescale 1 ρ ε ((t - sy.1) - u, fun _ ↦ ξ)| := fun u ↦ by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    have hpar_c := (parabolicRescale_contDiff hρ.1 ε).continuous
    have hlhs_i : Integrable (fun ξ : ℝ ↦ |torusHeatKernel1D δ
        ((x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) - sy.2 -
          torusQuotient 1 fun _ ↦ ξ) *
        parabolicRescale 1 ρ ε (t - u - sy.1, fun _ ↦ ξ)|) :=
      ((hinner_int u).const_mul Mδ).mono'
        ((((continuous_torusHeatKernel1D hδ).comp (continuous_const.sub
          ((isOpenQuotientMap_torusQuotient 1).continuous.comp
            (continuous_pi fun _ ↦ continuous_id)))).mul
          (hpar_c.comp (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id)))).abs
          |>.aestronglyMeasurable) (.of_forall fun ξ ↦ by
            rw [Real.norm_eq_abs, abs_abs, abs_mul,
              abs_of_nonneg (torusHeatKernel1D_nonneg δ _), hshift_eq u]
            exact mul_le_mul_of_nonneg_right (torusHeatKernel1D_le hδ _) (abs_nonneg _))
    refine integral_mono hlhs_i ((hinner_int u).const_mul Mδ) fun ξ ↦ ?_
    rw [abs_mul, abs_of_nonneg (torusHeatKernel1D_nonneg δ _), hshift_eq u]
    exact mul_le_mul_of_nonneg_right (torusHeatKernel1D_le hδ _) (abs_nonneg _)
  have hγ_c : Continuous fun u : ℝ ↦ x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal :=
    continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
      (continuous_pi fun _ ↦ continuous_const.mul (γ.continuous.comp continuous_real_toNNReal)))
  have hpar_c := (parabolicRescale_contDiff hρ.1 ε).continuous
  have hfun_meas : AEStronglyMeasurable (fun u : ℝ ↦ ∫ ξ : ℝ,
      torusHeatKernel1D δ ((x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) - sy.2 -
        torusQuotient 1 fun _ ↦ ξ) * parabolicRescale 1 ρ ε (t - u - sy.1, fun _ ↦ ξ))
      (volume.restrict (Ioc (0 : ℝ) t)) :=
    (((continuous_torusHeatKernel1D hδ).comp (((hγ_c.comp continuous_fst).sub continuous_const).sub
      ((isOpenQuotientMap_torusQuotient 1).continuous.comp
        (continuous_pi fun _ ↦ continuous_snd)))).mul
      (hpar_c.comp (((continuous_const.sub continuous_fst).sub continuous_const).prodMk
        (continuous_pi fun _ ↦ continuous_snd)))).aestronglyMeasurable.integral_prod_right'
  have hlhs_int : Integrable (fun u : ℝ ↦ |∫ ξ : ℝ,
      torusHeatKernel1D δ ((x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) - sy.2 -
        torusQuotient 1 fun _ ↦ ξ) * parabolicRescale 1 ρ ε (t - u - sy.1, fun _ ↦ ξ)|)
      (volume.restrict (Ioc (0 : ℝ) t)) :=
    (houter_int.const_mul Mδ).integrableOn.mono' hfun_meas.norm (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact hpt u)
  calc |∫ u in Ioc (0 : ℝ) t, ∫ ξ : ℝ,
          torusHeatKernel1D δ ((x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) - sy.2 -
            torusQuotient 1 fun _ ↦ ξ) * parabolicRescale 1 ρ ε (t - u - sy.1, fun _ ↦ ξ)|
      ≤ ∫ u in Ioc (0 : ℝ) t, |∫ ξ : ℝ,
          torusHeatKernel1D δ ((x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) - sy.2 -
            torusQuotient 1 fun _ ↦ ξ) * parabolicRescale 1 ρ ε (t - u - sy.1, fun _ ↦ ξ)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ u in Ioc (0 : ℝ) t, Mδ * ∫ ξ : ℝ, |parabolicRescale 1 ρ ε ((t - sy.1) - u, fun _ ↦ ξ)| :=
        integral_mono hlhs_int (houter_int.const_mul Mδ).integrableOn hpt
    _ ≤ ∫ u : ℝ, Mδ * ∫ ξ : ℝ, |parabolicRescale 1 ρ ε ((t - sy.1) - u, fun _ ↦ ξ)| :=
        setIntegral_le_integral (houter_int.const_mul Mδ)
          (.of_forall fun u ↦ mul_nonneg hMδ_nn (integral_nonneg fun _ ↦ abs_nonneg _))
    _ = Mδ * ∫ w : ℝ × (Fin 1 → ℝ), |ρ w| := by rw [integral_const_mul, heq_abs]

/-- First absolute moment of a Brownian increment: $\mathbb{E}[|B_a - B_b|] \le \sqrt{|a - b|}$. -/
private lemma integral_abs_gluedWienerPath_sub_le (a b : ℝ≥0) :
    ∫ om, |gluedWienerPath om a - gluedWienerPath om b| ∂stdWienerInfinitePi ≤
      Real.sqrt |(a : ℝ) - (b : ℝ)| := by
  have haux : ∀ u v : ℝ≥0, u ≤ v →
      ∫ om, |gluedWienerPath om v - gluedWienerPath om u| ∂stdWienerInfinitePi ≤
        Real.sqrt ((v : ℝ) - (u : ℝ)) := fun u v huv ↦ by
    have hlaw := hasLaw_sub_gluedWienerProcess huv
    have heq : ∫ om, |gluedWienerPath om v - gluedWienerPath om u| ∂stdWienerInfinitePi =
        ∫ r : ℝ, |r| ∂gaussianReal 0 (v - u) := by
      have hcomp : ∀ om, |gluedWienerPath om v - gluedWienerPath om u| =
          (fun r : ℝ ↦ |r|) ((gluedWienerProcess v - gluedWienerProcess u) om) := fun om ↦ by
        simp only [Pi.sub_apply, gluedWienerPath_apply]
      calc ∫ om, |gluedWienerPath om v - gluedWienerPath om u| ∂stdWienerInfinitePi
          = ∫ om, (fun r : ℝ ↦ |r|) ((gluedWienerProcess v - gluedWienerProcess u) om)
              ∂stdWienerInfinitePi := integral_congr_ae (.of_forall hcomp)
        _ = ∫ r : ℝ, |r| ∂(stdWienerInfinitePi.map
              (gluedWienerProcess v - gluedWienerProcess u)) :=
            (integral_map hlaw.aemeasurable continuous_abs.aestronglyMeasurable).symm
        _ = ∫ r : ℝ, |r| ∂gaussianReal 0 (v - u) := by rw [hlaw.map_eq]
    rw [heq]
    have hvar : ∫ r : ℝ, r ^ 2 ∂gaussianReal 0 (v - u) = ((v - u : ℝ≥0) : ℝ) := by
      have h1 := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := v - u)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h1
      simpa only [sub_zero] using h1
    have hsq_int : Integrable (fun r : ℝ ↦ |r| ^ 2) (gaussianReal 0 (v - u)) := by
      have h2 := (memLp_id_gaussianReal (μ := 0) (v := v - u) 2).integrable_sq
      exact h2.congr (.of_forall fun r ↦ by simp [sq_abs])
    have hcs := integral_mul_le_sqrt_mul_sqrt (ν := gaussianReal 0 (v - u))
      (f := fun r : ℝ ↦ |r|) (g := fun _ : ℝ ↦ (1 : ℝ))
      (fun _ ↦ abs_nonneg _) (fun _ ↦ zero_le_one)
      ((memLp_two_iff_integrable_sq continuous_abs.aestronglyMeasurable).mpr hsq_int)
      (memLp_const (1 : ℝ))
    have hmul : ∫ r : ℝ, |r| * (1 : ℝ) ∂gaussianReal 0 (v - u) =
        ∫ r : ℝ, |r| ∂gaussianReal 0 (v - u) := by simp only [mul_one]
    rw [hmul] at hcs
    have hrhs : Real.sqrt (∫ r : ℝ, |r| ^ 2 ∂gaussianReal 0 (v - u)) *
        Real.sqrt (∫ _ : ℝ, (1 : ℝ) ^ 2 ∂gaussianReal 0 (v - u)) =
        Real.sqrt ((v : ℝ) - (u : ℝ)) := by
      simp_rw [sq_abs]
      rw [hvar, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one, mul_one,
        NNReal.coe_sub huv]
    exact hcs.trans_eq hrhs
  rcases le_total a b with hab | hba
  · calc ∫ om, |gluedWienerPath om a - gluedWienerPath om b| ∂stdWienerInfinitePi
        = ∫ om, |gluedWienerPath om b - gluedWienerPath om a| ∂stdWienerInfinitePi :=
          integral_congr_ae (.of_forall fun om ↦ abs_sub_comm _ _)
      _ ≤ Real.sqrt ((b : ℝ) - (a : ℝ)) := haux a b hab
      _ = Real.sqrt |(a : ℝ) - (b : ℝ)| := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]
  · calc ∫ om, |gluedWienerPath om a - gluedWienerPath om b| ∂stdWienerInfinitePi
        ≤ Real.sqrt ((a : ℝ) - (b : ℝ)) := haux b a hba
      _ = Real.sqrt |(a : ℝ) - (b : ℝ)| := by
          rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hba))]

/-- $L^2(\mathbb{P}_B)$ convergence rate of `smoothPathNoiseKernel` to the periodic heat kernel
$p_\delta(X_{t - s} - y)$ for interior times $s \in (R_0 \varepsilon^2, t - R_0 \varepsilon^2)$. -/
public theorem integral_smoothPathNoiseKernel_sub_sq_le {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) {R₀ ε δ t : ℝ} (hR₀ : 0 < R₀)
    (hsupp : ∀ w : ℝ × (Fin 1 → ℝ), (R₀ < |w.1| ∨ R₀ < |w.2 0|) → ρ w = 0)
    (hε : 0 < ε) (hδ : 0 < δ) (ht : 0 ≤ t) (x : UnitAddTorus (Fin 1))
    (sy : ℝ × UnitAddTorus (Fin 1)) (hs1 : R₀ * ε ^ 2 < sy.1) (hs2 : R₀ * ε ^ 2 < t - sy.1) :
    Integrable (fun om ↦
        (smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) sy -
          torusHeatKernel1D δ (torusBM x (t - sy.1) om - sy.2)) ^ 2) stdWienerInfinitePi ∧
      ∫ om, (smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) sy -
          torusHeatKernel1D δ (torusBM x (t - sy.1) om - sy.2)) ^ 2 ∂stdWienerInfinitePi ≤
        16 * (∫ w : ℝ × (Fin 1 → ℝ), |ρ w|) ^ 2 * δ ^ (-(3 / 2 : ℝ)) *
          (Real.sqrt 2 * Real.sqrt R₀ + R₀) * ε := by
  let L₁ : ℝ := ∫ w : ℝ × (Fin 1 → ℝ), |ρ w|
  have hL₁_nn : 0 ≤ L₁ := integral_nonneg fun _ ↦ abs_nonneg _
  let Mδ : ℝ := 1 + (2 * Real.sqrt (Real.pi * δ))⁻¹
  have hMδ_nn : 0 ≤ Mδ := by dsimp only [Mδ]; positivity
  have hdiff_m : Measurable fun om : ℕ → C(unitInterval, ℝ) ↦
      smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) sy -
        torusHeatKernel1D δ (torusBM x (t - sy.1) om - sy.2) :=
    ((continuous_smoothPathNoiseKernel_joint hρ ε δ ht x).measurable.comp
      (measurable_gluedWienerPath.prodMk measurable_const)).sub
      ((continuous_torusHeatKernel1D hδ).measurable.comp
        ((measurable_torusBM x (t - sy.1)).sub measurable_const))
  have hdiff_int : Integrable (fun om ↦
      (smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) sy -
        torusHeatKernel1D δ (torusBM x (t - sy.1) om - sy.2)) ^ 2) stdWienerInfinitePi :=
    Integrable.of_bound (hdiff_m.pow_const 2).aestronglyMeasurable
      ((Mδ * L₁ + Mδ) ^ 2) (.of_forall fun om ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := abs_smoothPathNoiseKernel_le hρ hε hδ t x (gluedWienerPath om) sy
        have h2 : |torusHeatKernel1D δ (torusBM x (t - sy.1) om - sy.2)| ≤ Mδ := by
          rw [abs_of_nonneg (torusHeatKernel1D_nonneg δ _)]; exact torusHeatKernel1D_le hδ _
        have h3 : |smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) sy -
            torusHeatKernel1D δ (torusBM x (t - sy.1) om - sy.2)| ≤ Mδ * L₁ + Mδ :=
          (abs_sub _ _).trans (add_le_add h1 h2)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h3 2)
  refine ⟨hdiff_int, ?_⟩
  -- Support of `parabolicRescale 1 ρ ε (t - u - sy.1, ·)` lies in `Ioc 0 t × [-R₀ ε, R₀ ε]`
  have hpar_zero : ∀ u ξ : ℝ, (R₀ * ε ^ 2 < |t - u - sy.1| ∨ R₀ * ε < |ξ|) →
      parabolicRescale 1 ρ ε (t - u - sy.1, fun _ ↦ ξ) = 0 := fun u ξ h ↦ by
    rw [parabolicRescale_of_pos ρ hε]
    have hρ0 : ρ ((t - u - sy.1) / ε ^ 2, ε⁻¹ • fun _ : Fin 1 ↦ ξ) = 0 := by
      refine hsupp _ ?_
      rcases h with h1 | h2
      · left; rw [abs_div, abs_of_pos (pow_pos hε 2)]; exact (lt_div_iff₀ (pow_pos hε 2)).mpr h1
      · right
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hε)]
        rw [inv_mul_eq_div]; exact (lt_div_iff₀ hε).mpr h2
    rw [hρ0, mul_zero]
  have hpar_Ioc : ∀ u ξ : ℝ, u ∉ Ioc (0 : ℝ) t →
      parabolicRescale 1 ρ ε (t - u - sy.1, fun _ ↦ ξ) = 0 := fun u ξ hu ↦ by
    refine hpar_zero u ξ (Or.inl ?_)
    have hRε : 0 < R₀ * ε ^ 2 := by positivity
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hu
    rcases hu with hu0 | hut
    · rw [abs_of_pos (by linarith : 0 < t - u - sy.1)]; linarith
    · rw [abs_of_neg (by linarith : t - u - sy.1 < 0)]; linarith
  -- Unit integral of shifted `parabolicRescale`
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × (Fin 1 → ℝ)) :=
    (MeasurableEquiv.subLeft (t - sy.1)).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hmp : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (Measure.measurePreserving_sub_left volume (t - sy.1)).prod
      (volume_preserving_funUnique (Fin 1) ℝ).symm
  have he_eq : ∀ p : ℝ × ℝ, e p = (t - p.1 - sy.1, fun _ ↦ p.2) := fun p ↦ by
    change (t - sy.1 - p.1, fun _ ↦ p.2) = (t - p.1 - sy.1, fun _ ↦ p.2)
    congr 1; ring
  have hpar_int_w : Integrable (parabolicRescale 1 ρ ε) :=
    (parabolicRescale_contDiff hρ.1 ε).continuous.integrable_of_hasCompactSupport
      (parabolicRescale_hasCompactSupport hρ.2.1 ε)
  have hpar_int_p : Integrable (fun p : ℝ × ℝ ↦
      parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)) :=
    ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hpar_int_w).congr
      (.of_forall fun p ↦ by dsimp only [Function.comp_apply]; rw [he_eq p])
  have hpar_one : ∫ p : ℝ × ℝ, parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2) = 1 := by
    have h1 : (fun p : ℝ × ℝ ↦ parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)) =
        fun p ↦ parabolicRescale 1 ρ ε (e p) := funext fun p ↦ by rw [he_eq p]
    rw [h1, hmp.integral_comp' _, parabolicRescale_integral_eq_one hρ hε]
  obtain ⟨hint_abs_shift, heq_abs_shift⟩ :=
    integral_integral_abs_parabolicRescale_shift hρ hε (t - sy.1)
  have hpar_abs_int : Integrable (fun p : ℝ × ℝ ↦
      |parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)|) := hpar_int_p.abs
  have hpar_abs_eq : ∫ p : ℝ × ℝ, |parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)| = L₁ := by
    rw [Measure.volume_eq_prod, integral_prod _ hpar_abs_int]
    refine (integral_congr_ae (.of_forall fun u ↦ integral_congr_ae (.of_forall fun ξ ↦ ?_))).trans
      heq_abs_shift
    congr 2; exact Prod.ext (by ring) rfl
  -- Pointwise squared error bound for each `om` via Cauchy–Schwarz + `torusHeatKernel1D_sub_le`
  let D : (ℕ → C(unitInterval, ℝ)) → ℝ × ℝ → ℝ := fun om p ↦
    torusHeatKernel1D δ ((x + torusQuotient 1 fun _ ↦ Real.sqrt 2 *
      gluedWienerPath om p.1.toNNReal) - sy.2 - torusQuotient 1 fun _ ↦ p.2) -
    torusHeatKernel1D δ (torusBM x (t - sy.1) om - sy.2)
  have hD_pt : ∀ om (p : ℝ × ℝ), D om p ^ 2 *
        |parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)| ≤
      (16 * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt 2 *
        |gluedWienerPath om (t - sy.1).toNNReal - gluedWienerPath om p.1.toNNReal| + R₀ * ε)) *
        |parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)| := fun om p ↦ by
    by_cases h0 : parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2) = 0
    · simp [h0]
    · have hp_bd : |p.2| ≤ R₀ * ε := by
        by_contra hgt; exact h0 (hpar_zero p.1 p.2 (Or.inr (not_le.mp hgt)))
      have harg_eq : (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 *
          gluedWienerPath om p.1.toNNReal) - sy.2 - torusQuotient 1 (fun _ ↦ p.2) =
          (torusBM x (t - sy.1) om - sy.2) - torusQuotient 1 (fun _ ↦
            Real.sqrt 2 * (gluedWienerPath om (t - sy.1).toNNReal -
              gluedWienerPath om p.1.toNNReal) + p.2) := by
        have hbm : torusBM x (t - sy.1) om =
            x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * gluedWienerPath om (t - sy.1).toNNReal := by
          rw [torusBM_apply, gluedWienerPath_apply]
        have hq : torusQuotient 1 (fun _ ↦
            Real.sqrt 2 * (gluedWienerPath om (t - sy.1).toNNReal -
              gluedWienerPath om p.1.toNNReal) + p.2) =
            (torusQuotient 1 fun _ ↦ Real.sqrt 2 * gluedWienerPath om (t - sy.1).toNNReal) -
            (torusQuotient 1 fun _ ↦ Real.sqrt 2 * gluedWienerPath om p.1.toNNReal) +
            torusQuotient 1 (fun _ ↦ p.2) := by
          ext i
          simp only [torusQuotient_apply, Pi.add_apply, Pi.sub_apply,
            ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add]
          congr 1; ring
        rw [hbm, hq]; abel
      have hhol := torusHeatKernel1D_sub_le hδ (torusBM x (t - sy.1) om - sy.2)
        (Real.sqrt 2 * (gluedWienerPath om (t - sy.1).toNNReal -
          gluedWienerPath om p.1.toNNReal) + p.2)
      rw [← harg_eq, abs_sub_comm] at hhol
      have hsq : D om p ^ 2 ≤ 16 * δ ^ (-(3 / 2 : ℝ)) *
          (Real.sqrt 2 * |gluedWienerPath om (t - sy.1).toNNReal -
            gluedWienerPath om p.1.toNNReal| + R₀ * ε) := by
        have hsq1 : D om p ^ 2 ≤ (4 * |Real.sqrt 2 * (gluedWienerPath om (t - sy.1).toNNReal -
            gluedWienerPath om p.1.toNNReal) + p.2| ^ (1 / 2 : ℝ) * δ ^ (-(3 / 4 : ℝ))) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hhol 2
        have hsq2 : (4 * |Real.sqrt 2 * (gluedWienerPath om (t - sy.1).toNNReal -
            gluedWienerPath om p.1.toNNReal) + p.2| ^ (1 / 2 : ℝ) * δ ^ (-(3 / 4 : ℝ))) ^ 2 =
            16 * δ ^ (-(3 / 2 : ℝ)) * |Real.sqrt 2 * (gluedWienerPath om (t - sy.1).toNNReal -
              gluedWienerPath om p.1.toNNReal) + p.2| := by
          have hr1 : (|Real.sqrt 2 * (gluedWienerPath om (t - sy.1).toNNReal -
              gluedWienerPath om p.1.toNNReal) + p.2| ^ (1 / 2 : ℝ)) ^ 2 =
              |Real.sqrt 2 * (gluedWienerPath om (t - sy.1).toNNReal -
                gluedWienerPath om p.1.toNNReal) + p.2| := by
            rw [← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (abs_nonneg _)]
            norm_num
          have hr2 : (δ ^ (-(3 / 4 : ℝ))) ^ 2 = δ ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast (_ ^ (-(3 / 4 : ℝ))) 2, ← Real.rpow_mul hδ.le]
            norm_num
          rw [mul_pow, mul_pow, hr1, hr2]; ring
        have htri : |Real.sqrt 2 * (gluedWienerPath om (t - sy.1).toNNReal -
            gluedWienerPath om p.1.toNNReal) + p.2| ≤
            Real.sqrt 2 * |gluedWienerPath om (t - sy.1).toNNReal -
              gluedWienerPath om p.1.toNNReal| + R₀ * ε := by
          refine (abs_add_le _ _).trans (add_le_add ?_ hp_bd)
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
        exact (hsq1.trans_eq hsq2).trans
          (mul_le_mul_of_nonneg_left htri (by positivity))
      exact mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
  have hpt_sq_le : ∀ om,
      (smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) sy -
        torusHeatKernel1D δ (torusBM x (t - sy.1) om - sy.2)) ^ 2 ≤
      L₁ * ∫ p : ℝ × ℝ, (16 * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt 2 *
        |gluedWienerPath om (t - sy.1).toNNReal - gluedWienerPath om p.1.toNNReal| + R₀ * ε)) *
        |parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)| := fun om ↦ by
    have hD_c : Continuous (D om) := by
      have hγ_c : Continuous fun u : ℝ ↦ x + torusQuotient 1 fun _ ↦
          Real.sqrt 2 * gluedWienerPath om u.toNNReal :=
        continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
          (continuous_pi fun _ ↦ continuous_const.mul
            ((gluedWienerPath om).continuous.comp continuous_real_toNNReal)))
      exact ((continuous_torusHeatKernel1D hδ).comp (((hγ_c.comp continuous_fst).sub
        continuous_const).sub ((isOpenQuotientMap_torusQuotient 1).continuous.comp
          (continuous_pi fun _ ↦ continuous_snd)))).sub continuous_const
    have hD_bd : ∀ p : ℝ × ℝ, |D om p| ≤ 2 * Mδ := fun p ↦ by
      dsimp only [D]
      have h1 : |torusHeatKernel1D δ ((x + torusQuotient 1 fun _ ↦
          Real.sqrt 2 * gluedWienerPath om p.1.toNNReal) - sy.2 -
          torusQuotient 1 fun _ ↦ p.2)| ≤ Mδ := by
        rw [abs_of_nonneg (torusHeatKernel1D_nonneg δ _)]; exact torusHeatKernel1D_le hδ _
      have h2 : |torusHeatKernel1D δ (torusBM x (t - sy.1) om - sy.2)| ≤ Mδ := by
        rw [abs_of_nonneg (torusHeatKernel1D_nonneg δ _)]; exact torusHeatKernel1D_le hδ _
      linarith [abs_sub (torusHeatKernel1D δ ((x + torusQuotient 1 fun _ ↦
        Real.sqrt 2 * gluedWienerPath om p.1.toNNReal) - sy.2 - torusQuotient 1 fun _ ↦ p.2))
        (torusHeatKernel1D δ (torusBM x (t - sy.1) om - sy.2))]
    have hDpar_int : Integrable (fun p : ℝ × ℝ ↦
        D om p * parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)) :=
      (hpar_abs_int.const_mul (2 * Mδ)).mono'
        (hD_c.aestronglyMeasurable.mul hpar_int_p.aestronglyMeasurable) (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hD_bd p) (abs_nonneg _))
    have hdiff_eq : smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) sy -
        torusHeatKernel1D δ (torusBM x (t - sy.1) om - sy.2) =
        ∫ p : ℝ × ℝ, D om p * parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2) := by
      have h1_int : Integrable (fun p : ℝ × ℝ ↦ torusHeatKernel1D δ ((x + torusQuotient 1
          fun _ ↦ Real.sqrt 2 * gluedWienerPath om p.1.toNNReal) - sy.2 -
          torusQuotient 1 fun _ ↦ p.2) * parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)) :=
        (hDpar_int.add (hpar_int_p.const_mul
          (torusHeatKernel1D δ (torusBM x (t - sy.1) om - sy.2)))).congr
          (.of_forall fun p ↦ by dsimp only [Pi.add_apply, D]; ring)
      have hsm_full : smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) sy =
          ∫ p : ℝ × ℝ, torusHeatKernel1D δ ((x + torusQuotient 1 fun _ ↦
            Real.sqrt 2 * gluedWienerPath om p.1.toNNReal) - sy.2 - torusQuotient 1 fun _ ↦ p.2) *
            parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2) := by
        rw [smoothPathNoiseKernel_eq_integral hρ ε hδ t x (gluedWienerPath om) sy,
          Measure.volume_eq_prod, integral_prod _ h1_int]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_
        exact integral_eq_zero_of_ae (.of_forall fun ξ ↦ by
          dsimp only [Pi.zero_apply]; rw [hpar_Ioc u ξ hu, mul_zero])
      rw [hsm_full]
      have h2 : torusHeatKernel1D δ (torusBM x (t - sy.1) om - sy.2) =
          ∫ p : ℝ × ℝ, torusHeatKernel1D δ (torusBM x (t - sy.1) om - sy.2) *
            parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2) := by
        rw [integral_const_mul, hpar_one, mul_one]
      rw [h2, ← integral_sub h1_int (hpar_int_p.const_mul _)]
      exact integral_congr_ae (.of_forall fun p ↦ by dsimp only [D]; ring)
    rw [hdiff_eq]
    have hcs_sq : (∫ p : ℝ × ℝ, D om p * parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)) ^ 2 ≤
        (∫ p : ℝ × ℝ, |parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)|) *
        (∫ p : ℝ × ℝ, D om p ^ 2 * |parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)|) := by
      let f1 : ℝ × ℝ → ℝ := fun p ↦
        |D om p| * Real.sqrt |parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)|
      let f2 : ℝ × ℝ → ℝ := fun p ↦
        Real.sqrt |parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)|
      have hf2_c : Continuous f2 :=
        ((parabolicRescale_contDiff hρ.1 ε).continuous.comp
          (((continuous_const.sub continuous_fst).sub continuous_const).prodMk
            (continuous_pi fun _ ↦ continuous_snd))).abs.sqrt
      have hf1_c : Continuous f1 := hD_c.abs.mul hf2_c
      have hf1_sq : Integrable (fun p ↦ f1 p ^ 2) :=
        (hpar_abs_int.const_mul ((2 * Mδ) ^ 2)).mono'
          (hf1_c.pow 2).aestronglyMeasurable (.of_forall fun p ↦ by
            dsimp only [f1]
            rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (abs_nonneg _)]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (hD_bd p) 2) (abs_nonneg _))
      have hf2_sq : Integrable (fun p ↦ f2 p ^ 2) :=
        hpar_abs_int.congr (.of_forall fun p ↦ by
          dsimp only [f2]; exact (Real.sq_sqrt (abs_nonneg _)).symm)
      have hcs := integral_mul_le_sqrt_mul_sqrt (f := f1) (g := f2)
        (fun p ↦ mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        (fun p ↦ Real.sqrt_nonneg _)
        ((memLp_two_iff_integrable_sq hf1_c.aestronglyMeasurable).mpr hf1_sq)
        ((memLp_two_iff_integrable_sq hf2_c.aestronglyMeasurable).mpr hf2_sq)
      have habs_le : |∫ p : ℝ × ℝ, D om p * parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)| ≤
          ∫ p : ℝ × ℝ, f1 p * f2 p := by
        refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (.of_forall fun p ↦ ?_))
        dsimp only [f1, f2]
        rw [abs_mul, mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have hle_sqrt := habs_le.trans hcs
      have hsq_both := pow_le_pow_left₀ (abs_nonneg _) hle_sqrt 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq_both
      refine hsq_both.trans_eq ?_
      have heq1 : ∫ p : ℝ × ℝ, f1 p ^ 2 =
          ∫ p : ℝ × ℝ, D om p ^ 2 * |parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)| :=
        integral_congr_ae (.of_forall fun p ↦ by
          dsimp only [f1]; rw [mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg _)])
      have heq2 : ∫ p : ℝ × ℝ, f2 p ^ 2 =
          ∫ p : ℝ × ℝ, |parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)| :=
        integral_congr_ae (.of_forall fun p ↦ by dsimp only [f2]; exact Real.sq_sqrt (abs_nonneg _))
      rw [heq1, heq2, mul_comm]
    rw [hpar_abs_eq] at hcs_sq
    refine hcs_sq.trans (mul_le_mul_of_nonneg_left ?_ hL₁_nn)
    have hrhs_c : Continuous fun p : ℝ × ℝ ↦
        (16 * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt 2 *
          |gluedWienerPath om (t - sy.1).toNNReal - gluedWienerPath om p.1.toNNReal| + R₀ * ε)) *
          |parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)| :=
      (continuous_const.mul ((continuous_const.mul ((continuous_const.sub
        ((gluedWienerPath om).continuous.comp
          (continuous_real_toNNReal.comp continuous_fst))).abs)).add continuous_const)).mul
        ((parabolicRescale_contDiff hρ.1 ε).continuous.comp
          (((continuous_const.sub continuous_fst).sub continuous_const).prodMk
            (continuous_pi fun _ ↦ continuous_snd))).abs
    have hrhs_cs : HasCompactSupport fun p : ℝ × ℝ ↦
        (16 * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt 2 *
          |gluedWienerPath om (t - sy.1).toNNReal - gluedWienerPath om p.1.toNNReal| + R₀ * ε)) *
          |parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)| := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := 0) (b := t)).prod (isCompact_Icc (a := -(R₀ * ε)) (b := R₀ * ε)))
        fun p hp ↦ ?_
      have hne : parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2) ≠ 0 := fun h0 ↦
        hp (by simp [h0])
      constructor
      · by_contra hnot
        have hu : p.1 ∉ Ioc (0 : ℝ) t := fun h ↦ hnot ⟨h.1.le, h.2⟩
        exact hne (hpar_Ioc p.1 p.2 hu)
      · by_contra hnot
        exact hne (hpar_zero p.1 p.2 (Or.inr (not_le.mp fun hle ↦ hnot (abs_le.mp hle))))
    have hDsq_int : Integrable (fun p : ℝ × ℝ ↦
        D om p ^ 2 * |parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)|) :=
      (hpar_abs_int.const_mul ((2 * Mδ) ^ 2)).mono'
        ((hD_c.pow 2).aestronglyMeasurable.mul hpar_abs_int.aestronglyMeasurable)
        (.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
          exact mul_le_mul_of_nonneg_right
            (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hD_bd p) 2)
            (abs_nonneg _))
    exact integral_mono hDsq_int (hrhs_c.integrable_of_hasCompactSupport hrhs_cs) (hD_pt om)
  -- Swap `∫ om` and `∫ p` on the RHS and apply `integral_abs_gluedWienerPath_sub_le`
  let G : (ℕ → C(unitInterval, ℝ)) × (ℝ × ℝ) → ℝ := fun q ↦
    (16 * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt 2 *
      |gluedWienerPath q.1 (t - sy.1).toNNReal - gluedWienerPath q.1 q.2.1.toNNReal| + R₀ * ε)) *
      |parabolicRescale 1 ρ ε (t - q.2.1 - sy.1, fun _ ↦ q.2.2)|
  have hG_m : Measurable G := by
    have hev1 : Measurable fun q : (ℕ → C(unitInterval, ℝ)) × (ℝ × ℝ) ↦
        gluedWienerPath q.1 (t - sy.1).toNNReal :=
      (continuous_eval_const (t - sy.1).toNNReal).measurable.comp
        (measurable_gluedWienerPath.comp measurable_fst)
    have hev2 : Measurable fun q : (ℕ → C(unitInterval, ℝ)) × (ℝ × ℝ) ↦
        gluedWienerPath q.1 q.2.1.toNNReal :=
      continuous_eval.measurable.comp
        ((measurable_gluedWienerPath.comp measurable_fst).prodMk
          (continuous_real_toNNReal.measurable.comp (measurable_fst.comp measurable_snd)))
    exact (measurable_const.mul ((measurable_const.mul
      (continuous_abs.measurable.comp (hev1.sub hev2))).add measurable_const)).mul
      (((parabolicRescale_contDiff hρ.1 ε).continuous.abs.measurable.comp
        (((measurable_const.sub (measurable_fst.comp measurable_snd)).sub measurable_const).prodMk
          (Measurable.of_eval fun _ ↦ measurable_snd.comp measurable_snd))))
  have hG_nn : ∀ q, 0 ≤ G q := fun q ↦ by dsimp only [G]; positivity
  have hsub_i : ∀ p : ℝ × ℝ, Integrable (fun om ↦ |gluedWienerPath om (t - sy.1).toNNReal -
      gluedWienerPath om p.1.toNNReal|) stdWienerInfinitePi := fun p ↦ by
    have hm := ((continuous_eval_const (t - sy.1).toNNReal).measurable.comp
      measurable_gluedWienerPath).sub
      ((continuous_eval_const p.1.toNNReal).measurable.comp measurable_gluedWienerPath)
    have hlaw_int : ∀ r : ℝ≥0, Integrable (fun om ↦ |gluedWienerPath om r|)
        stdWienerInfinitePi := fun r ↦ by
      have h0 := hasLaw_sub_gluedWienerProcess (s := 0) (t := r) bot_le
      have heq : gluedWienerProcess r - gluedWienerProcess 0 = gluedWienerProcess r := by
        ext om; simp [gluedWienerProcess_zero]
      rw [heq, tsub_zero] at h0
      have h1 := (memLp_id_gaussianReal (μ := 0) (v := r) 1).integrable le_rfl
      have h2 : Integrable (fun x : ℝ ↦ |x|) (stdWienerInfinitePi.map (gluedWienerProcess r)) := by
        rw [h0.map_eq]; exact h1.abs
      exact ((integrable_map_measure continuous_abs.aestronglyMeasurable h0.aemeasurable).mp h2)
        |>.congr (.of_forall fun om ↦ by simp only [Function.comp_apply, gluedWienerPath_apply])
    exact ((hlaw_int _).add (hlaw_int _)).mono'
      (continuous_abs.measurable.comp hm).aestronglyMeasurable
      (.of_forall fun om ↦ by rw [Real.norm_eq_abs, abs_abs]; exact abs_sub _ _)
  have hinner_bd : ∀ p : ℝ × ℝ, ∫ om, G (om, p) ∂stdWienerInfinitePi ≤
      (16 * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt 2 * Real.sqrt R₀ * ε + R₀ * ε)) *
        |parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)| := fun p ↦ by
    by_cases h0 : parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2) = 0
    · simp [G, h0]
    · have hRε : 0 < R₀ * ε ^ 2 := by positivity
      have hp1_bd : |t - p.1 - sy.1| ≤ R₀ * ε ^ 2 := by
        by_contra hgt; exact h0 (hpar_zero p.1 p.2 (Or.inl (not_le.mp hgt)))
      have hp1_nn : 0 ≤ p.1 := by linarith [(abs_le.mp hp1_bd).1, (abs_le.mp hp1_bd).2]
      have hts_nn : 0 ≤ t - sy.1 := by linarith
      have hgap : |((t - sy.1).toNNReal : ℝ) - (p.1.toNNReal : ℝ)| ≤ R₀ * ε ^ 2 := by
        rw [Real.coe_toNNReal _ hts_nn, Real.coe_toNNReal _ hp1_nn]
        have hre : (t - sy.1) - p.1 = t - p.1 - sy.1 := by ring
        rw [hre]; exact hp1_bd
      have hsqrt_gap : Real.sqrt |((t - sy.1).toNNReal : ℝ) - (p.1.toNNReal : ℝ)| ≤
          Real.sqrt R₀ * ε :=
        (Real.sqrt_le_sqrt hgap).trans_eq (by rw [Real.sqrt_mul hR₀.le, Real.sqrt_sq hε.le])
      dsimp only [G]
      rw [integral_mul_const, integral_const_mul,
        integral_add ((hsub_i p).const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      have h1 : Real.sqrt 2 * ∫ om, |gluedWienerPath om (t - sy.1).toNNReal -
          gluedWienerPath om p.1.toNNReal| ∂stdWienerInfinitePi ≤
          Real.sqrt 2 * Real.sqrt R₀ * ε := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((integral_abs_gluedWienerPath_sub_le _ _).trans hsqrt_gap) (Real.sqrt_nonneg 2)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (abs_nonneg _)
  have hG_int_swap : Integrable (fun q : (ℝ × ℝ) × (ℕ → C(unitInterval, ℝ)) ↦ G (q.2, q.1))
      (volume.prod stdWienerInfinitePi) := by
    refine (integrable_prod_iff (hG_m.comp measurable_swap).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine .of_forall fun p ↦ ?_
      change Integrable (fun om ↦ G (om, p)) stdWienerInfinitePi
      exact (((((hsub_i p).const_mul (Real.sqrt 2)).add
        (integrable_const (R₀ * ε))).const_mul (16 * δ ^ (-(3 / 2 : ℝ)))).mul_const
        |parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)|).congr
        (.of_forall fun om ↦ by dsimp only [G, Pi.add_apply])
    · refine (hpar_abs_int.const_mul
        (16 * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt 2 * Real.sqrt R₀ * ε + R₀ * ε))).mono'
        (hG_m.comp measurable_swap).aestronglyMeasurable.norm.integral_prod_right'
        (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hrew : ∀ om, ‖(G ∘ Prod.swap) (p, om)‖ = G (om, p) := fun om ↦
        Real.norm_of_nonneg (hG_nn (om, p))
      simp_rw [hrew]; exact hinner_bd p
  have hG_int : Integrable G (stdWienerInfinitePi.prod volume) := hG_int_swap.swap
  calc ∫ om, (smoothPathNoiseKernel ρ ε δ t x (gluedWienerPath om) sy -
          torusHeatKernel1D δ (torusBM x (t - sy.1) om - sy.2)) ^ 2 ∂stdWienerInfinitePi
      ≤ ∫ om, (L₁ * ∫ p : ℝ × ℝ, G (om, p)) ∂stdWienerInfinitePi :=
        integral_mono hdiff_int (hG_int.integral_prod_left.const_mul L₁) hpt_sq_le
    _ = L₁ * ∫ om, (∫ p : ℝ × ℝ, G (om, p)) ∂stdWienerInfinitePi := integral_const_mul _ _
    _ = L₁ * ∫ p : ℝ × ℝ, ∫ om, G (om, p) ∂stdWienerInfinitePi := by
        rw [integral_integral_swap hG_int]
    _ ≤ L₁ * ∫ p : ℝ × ℝ, (16 * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt 2 * Real.sqrt R₀ * ε + R₀ * ε)) *
          |parabolicRescale 1 ρ ε (t - p.1 - sy.1, fun _ ↦ p.2)| :=
        mul_le_mul_of_nonneg_left
          (integral_mono hG_int_swap.integral_prod_left (hpar_abs_int.const_mul _) hinner_bd) hL₁_nn
    _ = 16 * L₁ ^ 2 * δ ^ (-(3 / 2 : ℝ)) * (Real.sqrt 2 * Real.sqrt R₀ + R₀) * ε := by
        rw [integral_const_mul, hpar_abs_eq]; ring

end SpatialSmoothing

end ProbabilityTheory.KpzColeHopf
