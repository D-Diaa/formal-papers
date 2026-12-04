module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.SheSpatialSmooth
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Uniform Spatial Smoothing Bounds for Approximating SHE Chaos Kernels

This module collects spatial-translation invariance on `orderedSimplexMeasure n`, the
Jensen–Fubini smoothing inequality for `smoothSp δ n`, and the uniform-in-$\varepsilon$ bound
`exists_integral_smoothSp_sheApproxChaosKernel_sub_sq_le`:
$$\int_{\Delta_n} \big(S_\delta g_n^{(\varepsilon)}(t, x)(z) -
  g_n^{(\varepsilon)}(t, x)(z)\big)^2\,\mathrm{d}z \le K\,\delta^{1/8}$$
uniformly over $\varepsilon \in (0, 1]$, $t \in [0, T]$, and $x \in \mathbb{T}^1$.
-/

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace ProbabilityTheory.KpzColeHopf

section SmoothBoundHelpers

/-- Spatial translation equivalence on $(\mathbb{R} \times \mathbb{T}^1)^n$ by `-v`. -/
private def spatialShiftEquiv (n : ℕ) (v : Fin n → ℝ) :
    (Fin n → ℝ × UnitAddTorus (Fin 1)) ≃ᵐ (Fin n → ℝ × UnitAddTorus (Fin 1)) :=
  MeasurableEquiv.piCongrRight fun j ↦
    (MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.subRight (torusQuotient 1 fun _ ↦ v j))

/-- Spatial translation on $(\mathbb{R} \times \mathbb{T}^1)^n$ by `-v` preserves the time-ordered
simplex measure `orderedSimplexMeasure n`. -/
public lemma measurePreserving_spatialShift (n : ℕ) (v : Fin n → ℝ) :
    MeasurePreserving
      (fun z : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
        fun j ↦ ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ v j))
      (orderedSimplexMeasure n) (orderedSimplexMeasure n) := by
  let e := spatialShiftEquiv n v
  have hmp_pi : MeasurePreserving e
      (Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1)
      (Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1) := by
    have h := measurePreserving_pi
      (fun _ : Fin n ↦ torusSpaceTimeMeasure 1)
      (fun _ : Fin n ↦ torusSpaceTimeMeasure 1)
      (f := fun j ↦ Prod.map id (· - torusQuotient 1 fun _ ↦ v j)) fun j ↦ by
        change MeasurePreserving (Prod.map id (· - torusQuotient 1 fun _ ↦ v j))
          ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume)
        exact (MeasurePreserving.id volume).prod (measurePreserving_sub_right volume _)
    have he_eq : (e : (Fin n → ℝ × UnitAddTorus (Fin 1)) →
        (Fin n → ℝ × UnitAddTorus (Fin 1))) =
        fun a i ↦ Prod.map id (· - torusQuotient 1 fun _ ↦ v i) (a i) :=
      funext fun _ ↦ funext fun _ ↦ rfl
    rw [he_eq]
    exact h
  have hpre : e ⁻¹' orderedSimplex n = orderedSimplex n := Set.ext fun _ ↦ Iff.rfl
  have hres := hmp_pi.restrict_preimage_emb e.measurableEmbedding (orderedSimplex n)
  rw [hpre] at hres
  exact hres

/-- Spatial translation invariance of Bochner integrals on `orderedSimplexMeasure n`. -/
public lemma integral_spatialShift (n : ℕ) (v : Fin n → ℝ)
    (F : (Fin n → ℝ × UnitAddTorus (Fin 1)) → ℝ) :
    ∫ z, F (fun j ↦ ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ v j))
        ∂orderedSimplexMeasure n =
      ∫ z, F z ∂orderedSimplexMeasure n := by
  have hmp : MeasurePreserving (spatialShiftEquiv n v)
      (orderedSimplexMeasure n) (orderedSimplexMeasure n) :=
    measurePreserving_spatialShift n v
  exact hmp.integral_comp' F

/-- Coordinate marginal integration identity on an $n$-fold product of a real probability
measure. -/
public lemma integral_eval_pi_const {n : ℕ} (μG : Measure ℝ) [IsProbabilityMeasure μG]
    (k : Fin n) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f μG) :
    ∫ v : Fin n → ℝ, f (v k) ∂(Measure.pi fun _ : Fin n ↦ μG) = ∫ r : ℝ, f r ∂μG := by
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μG) k
  have hev : Measurable (Function.eval k : (Fin n → ℝ) → ℝ) := measurable_pi_apply k
  have hf' : AEStronglyMeasurable f
      (Measure.map (Function.eval k) (Measure.pi fun _ : Fin n ↦ μG)) := by
    rwa [hmp.map_eq]
  conv_rhs => rw [← hmp.map_eq]
  exact (MeasureTheory.integral_map hev.aemeasurable hf').symm

/-- A symmetric time-cylinder box `[-A, A]^n × (𝕋¹)^n` has finite `orderedSimplexMeasure n`
measure. -/
public lemma orderedSimplexMeasure_box_lt_top (n : ℕ) (A : ℝ) :
    let box : Set (Fin n → ℝ × UnitAddTorus (Fin 1)) :=
      Set.univ.pi fun _ : Fin n ↦ Icc (-A) A ×ˢ (univ : Set (UnitAddTorus (Fin 1)))
    MeasurableSet box ∧ orderedSimplexMeasure n box < ⊤ := by
  intro box
  refine ⟨MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc.prod MeasurableSet.univ, ?_⟩
  have hle : orderedSimplexMeasure n box ≤
      (Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1) box :=
    Measure.restrict_apply_le _ _
  refine lt_of_le_of_lt hle ?_
  rw [Measure.pi_pi]
  refine ENNReal.prod_lt_top fun _ _ ↦ ?_
  change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1))))
    (Icc (-A) A ×ˢ univ) < ⊤
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Icc_lt_top (measure_lt_top volume univ)

/-- Spatial smoothing `smoothSp δ n` preserves $L^2(\Delta_n)$ and satisfies the Jensen–Fubini
error bound
$$\int_{\Delta_n} (S_\delta F(z) - F(z))^2\,\mathrm{d}z \le
  \int_{\mathbb{R}^n} \int_{\Delta_n} (F(z - (0, v)) - F(z))^2\,\mathrm{d}z\,
  \mathrm{d}\mathcal{N}(0, 2\delta)^{\otimes n}(v).$$ -/
public lemma memLp_smoothSp_and_integral_sub_sq_le (δ : ℝ) (n : ℕ)
    {F : (Fin n → ℝ × UnitAddTorus (Fin 1)) → ℝ} (hF_m : Measurable F)
    (hF_lp : MemLp F 2 (orderedSimplexMeasure n)) :
    let μPi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 (2 * δ).toNNReal
    MemLp (smoothSp δ n F) 2 (orderedSimplexMeasure n) ∧
      Integrable (fun v : Fin n → ℝ ↦ ∫ z,
        (F (fun j ↦ ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ v j)) - F z) ^ 2
          ∂orderedSimplexMeasure n) μPi ∧
      ∫ z, (smoothSp δ n F z - F z) ^ 2 ∂orderedSimplexMeasure n ≤
        ∫ v : Fin n → ℝ, (∫ z,
          (F (fun j ↦ ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ v j)) - F z) ^ 2
            ∂orderedSimplexMeasure n) ∂μPi := by
  intro μPi
  let ν : Measure (Fin n → ℝ × UnitAddTorus (Fin 1)) := orderedSimplexMeasure n
  have hν_sf : SigmaFinite ν := by
    change SigmaFinite ((Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1).restrict _)
    infer_instance
  let shift : (Fin n → ℝ) → (Fin n → ℝ × UnitAddTorus (Fin 1)) →
      (Fin n → ℝ × UnitAddTorus (Fin 1)) := fun v z j ↦
    ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ v j)
  have hshift_m : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ × UnitAddTorus (Fin 1)) ↦
      shift p.1 p.2 :=
    Measurable.of_eval fun j ↦
      (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)).prodMk
        ((measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)).sub
          ((isOpenQuotientMap_torusQuotient 1).continuous.measurable.comp
            (Measurable.of_eval fun _ ↦ (measurable_pi_apply j).comp measurable_fst)))
  have hF_sq : Integrable (fun z ↦ F z ^ 2) ν := hF_lp.integrable_sq
  have hFsh_m : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ × UnitAddTorus (Fin 1)) ↦
      F (shift p.1 p.2) := hF_m.comp hshift_m
  have hFsh_sq_int : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ × UnitAddTorus (Fin 1)) ↦
      F (shift p.1 p.2) ^ 2) (μPi.prod ν) := by
    refine (integrable_prod_iff (hFsh_m.pow_const 2).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine .of_forall fun v ↦ ?_
      exact (measurePreserving_spatialShift n v).integrable_comp_of_integrable hF_sq
    · have hconst : (fun v : Fin n → ℝ ↦ ∫ z, ‖F (shift v z) ^ 2‖ ∂ν) =
          fun _ ↦ ∫ z, F z ^ 2 ∂ν := funext fun v ↦ by
        have hrew : (fun z ↦ ‖F (shift v z) ^ 2‖) = fun z ↦ F (shift v z) ^ 2 :=
          funext fun z ↦ Real.norm_of_nonneg (sq_nonneg _)
        rw [hrew]
        exact integral_spatialShift n v (fun z ↦ F z ^ 2)
      rw [hconst]; exact integrable_const _
  have hF0_sq_int : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ × UnitAddTorus (Fin 1)) ↦
      F p.2 ^ 2) (μPi.prod ν) := by
    have h1 := (integrable_const (μ := μPi) (1 : ℝ)).mul_prod hF_sq
    exact h1.congr (.of_forall fun p ↦ by simp)
  have hdiff_sq_int : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ × UnitAddTorus (Fin 1)) ↦
      (F (shift p.1 p.2) - F p.2) ^ 2) (μPi.prod ν) := by
    refine ((hFsh_sq_int.add hF0_sq_int).const_mul 2).mono'
      ((hFsh_m.sub (hF_m.comp measurable_snd)).pow_const 2).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (F (shift p.1 p.2) + F p.2)]
  have hsm_sm : StronglyMeasurable (smoothSp δ n F) := by
    have heq : smoothSp δ n F = fun z ↦ ∫ v, F (shift v z) ∂μPi :=
      funext fun z ↦ smoothSp_apply δ n F z
    rw [heq]
    exact hFsh_m.stronglyMeasurable.integral_prod_left
  have hslice_Fsh : ∀ᵐ z ∂ν, Integrable (fun v ↦ F (shift v z) ^ 2) μPi :=
    ((integrable_prod_iff
      ((hFsh_m.pow_const 2).comp measurable_swap).aestronglyMeasurable).mp hFsh_sq_int.swap).1
  have hslice_diff : ∀ᵐ z ∂ν, Integrable (fun v ↦ (F (shift v z) - F z) ^ 2) μPi :=
    ((integrable_prod_iff
      (((hFsh_m.sub (hF_m.comp measurable_snd)).pow_const 2).comp
        measurable_swap).aestronglyMeasurable).mp hdiff_sq_int.swap).1
  have hsm_sq_ae : ∀ᵐ z ∂ν, smoothSp δ n F z ^ 2 ≤ ∫ v, F (shift v z) ^ 2 ∂μPi := by
    filter_upwards [hslice_Fsh] with z hz
    rw [smoothSp_apply]
    have hmz : Measurable fun v : Fin n → ℝ ↦ F (shift v z) :=
      hFsh_m.comp (measurable_id.prodMk measurable_const)
    have hlp : MemLp (fun v : Fin n → ℝ ↦ |F (shift v z)|) 2 μPi := by
      refine (memLp_two_iff_integrable_sq
        (continuous_abs.measurable.comp hmz).aestronglyMeasurable).mpr ?_
      exact hz.congr (.of_forall fun v ↦ (sq_abs _).symm)
    have hcs := integral_mul_le_sqrt_mul_sqrt (ν := μPi)
      (f := fun v ↦ |F (shift v z)|) (g := fun _ ↦ (1 : ℝ))
      (fun _ ↦ abs_nonneg _) (fun _ ↦ zero_le_one) hlp (memLp_const 1)
    simp only [mul_one, sq_abs, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one]
      at hcs
    have hle := abs_integral_le_integral_abs.trans hcs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rwa [sq_abs, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
  have hsm_sq_int : Integrable (fun z ↦ smoothSp δ n F z ^ 2) ν :=
    hFsh_sq_int.swap.integral_prod_left.mono'
      (hsm_sm.pow 2).aestronglyMeasurable (by
        filter_upwards [hsm_sq_ae] with z hz
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hz)
  have hsm_lp : MemLp (smoothSp δ n F) 2 ν :=
    (memLp_two_iff_integrable_sq hsm_sm.aestronglyMeasurable).mpr hsm_sq_int
  have hsub_ae : ∀ᵐ z ∂ν, (smoothSp δ n F z - F z) ^ 2 ≤
      ∫ v, (F (shift v z) - F z) ^ 2 ∂μPi := by
    filter_upwards [hslice_Fsh, hslice_diff] with z hz1 hz2
    rw [smoothSp_apply]
    have hmz : Measurable fun v : Fin n → ℝ ↦ F (shift v z) :=
      hFsh_m.comp (measurable_id.prodMk measurable_const)
    have hi1 : Integrable (fun v ↦ F (shift v z)) μPi :=
      ((memLp_two_iff_integrable_sq hmz.aestronglyMeasurable).mpr hz1).integrable one_le_two
    have hrew : (∫ v, F (shift v z) ∂μPi) - F z = ∫ v, (F (shift v z) - F z) ∂μPi := by
      rw [integral_sub hi1 (integrable_const (F z)), integral_const, probReal_univ, one_smul]
    rw [hrew]
    have hlp : MemLp (fun v : Fin n → ℝ ↦ |F (shift v z) - F z|) 2 μPi := by
      refine (memLp_two_iff_integrable_sq
        (continuous_abs.measurable.comp (hmz.sub measurable_const)).aestronglyMeasurable).mpr ?_
      exact hz2.congr (.of_forall fun v ↦ (sq_abs _).symm)
    have hcs := integral_mul_le_sqrt_mul_sqrt (ν := μPi)
      (f := fun v ↦ |F (shift v z) - F z|) (g := fun _ ↦ (1 : ℝ))
      (fun _ ↦ abs_nonneg _) (fun _ ↦ zero_le_one) hlp (memLp_const 1)
    simp only [mul_one, sq_abs, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one]
      at hcs
    have hle := abs_integral_le_integral_abs.trans hcs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rwa [sq_abs, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
  refine ⟨hsm_lp, hdiff_sq_int.integral_prod_left, ?_⟩
  calc ∫ z, (smoothSp δ n F z - F z) ^ 2 ∂ν
      ≤ ∫ z, (∫ v, (F (shift v z) - F z) ^ 2 ∂μPi) ∂ν :=
        integral_mono_ae (hsm_lp.sub hF_lp).integrable_sq
          hdiff_sq_int.swap.integral_prod_left hsub_ae
    _ = ∫ v, (∫ z, (F (shift v z) - F z) ^ 2 ∂ν) ∂μPi :=
        integral_integral_swap hdiff_sq_int.swap

/-- Telescoping bound for finite products of uniformly bounded real numbers:
$$\Big|\prod_{j=0}^{n-1} a_j - \prod_{j=0}^{n-1} b_j\Big| \le
  C^{n - 1} \sum_{j=0}^{n-1} |a_j - b_j|.$$ -/
public lemma abs_prod_sub_prod_le {C : ℝ} (hC : 0 ≤ C) :
    ∀ {n : ℕ} (a b : Fin n → ℝ), (∀ j, |a j| ≤ C) → (∀ j, |b j| ≤ C) →
      |∏ j : Fin n, a j - ∏ j : Fin n, b j| ≤ C ^ (n - 1) * ∑ j : Fin n, |a j - b j|
  | 0, _, _, _, _ => by simp
  | 1, a, b, _, _ => by simp
  | m + 2, a, b, ha, hb => by
      rw [Fin.prod_univ_castSucc (f := a), Fin.prod_univ_castSucc (f := b), Fin.sum_univ_castSucc]
      have hrew : (∏ i : Fin (m + 1), a i.castSucc) * a (Fin.last (m + 1)) -
          (∏ i : Fin (m + 1), b i.castSucc) * b (Fin.last (m + 1)) =
          ((∏ i : Fin (m + 1), a i.castSucc) - (∏ i : Fin (m + 1), b i.castSucc)) *
            a (Fin.last (m + 1)) +
          (∏ i : Fin (m + 1), b i.castSucc) *
            (a (Fin.last (m + 1)) - b (Fin.last (m + 1))) := by ring
      rw [hrew]
      have hih := abs_prod_sub_prod_le hC (fun i : Fin (m + 1) ↦ a i.castSucc)
        (fun i : Fin (m + 1) ↦ b i.castSucc) (fun i ↦ ha i.castSucc) (fun i ↦ hb i.castSucc)
      have hb_prod : |∏ i : Fin (m + 1), b i.castSucc| ≤ C ^ (m + 1) := by
        rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (g := fun _ : Fin (m + 1) ↦ C) (fun _ _ ↦ abs_nonneg _)
          fun i _ ↦ hb i.castSucc).trans_eq (by simp)
      calc |((∏ i : Fin (m + 1), a i.castSucc) - (∏ i : Fin (m + 1), b i.castSucc)) *
              a (Fin.last (m + 1)) +
            (∏ i : Fin (m + 1), b i.castSucc) *
              (a (Fin.last (m + 1)) - b (Fin.last (m + 1)))|
          ≤ |∏ i : Fin (m + 1), a i.castSucc - ∏ i : Fin (m + 1), b i.castSucc| *
              |a (Fin.last (m + 1))| +
            |∏ i : Fin (m + 1), b i.castSucc| *
              |a (Fin.last (m + 1)) - b (Fin.last (m + 1))| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
        _ ≤ (C ^ m * ∑ i : Fin (m + 1), |a i.castSucc - b i.castSucc|) * C +
            C ^ (m + 1) * |a (Fin.last (m + 1)) - b (Fin.last (m + 1))| := by
            refine add_le_add (mul_le_mul hih (ha _) (abs_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_right hb_prod (abs_nonneg _))
        _ = C ^ (m + 1) * (∑ i : Fin (m + 1), |a i.castSucc - b i.castSucc| +
              |a (Fin.last (m + 1)) - b (Fin.last (m + 1))|) := by
            rw [pow_succ]; ring

/-- Quarter-power absolute moment bound for centered Gaussian $\mathcal{N}(0, 2\delta)$:
$\mathbb{E}[|V|^{1/4}] \le (2\delta)^{1/8}$. -/
private lemma integral_abs_rpow_quarter_gaussianReal_le {δ : ℝ} (hδ : 0 ≤ δ) :
    let μG : Measure ℝ := gaussianReal 0 (2 * δ).toNNReal
    Integrable (fun v : ℝ ↦ |v| ^ (1 / 4 : ℝ)) μG ∧
      ∫ v : ℝ, |v| ^ (1 / 4 : ℝ) ∂μG ≤ (2 * δ) ^ (1 / 8 : ℝ) := by
  intro μG
  have hv2 : ∫ v : ℝ, v ^ 2 ∂μG = 2 * δ := by
    have h1 := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (2 * δ).toNNReal)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h1
    simpa only [sub_zero, Real.coe_toNNReal (2 * δ) (by positivity)] using h1
  have hsq_int : Integrable (fun v : ℝ ↦ v ^ 2) μG :=
    (memLp_id_gaussianReal (μ := 0) (v := (2 * δ).toNNReal) 2).integrable_sq
  have h1_lp : MemLp (fun v : ℝ ↦ |v|) 2 μG := by
    refine (memLp_two_iff_integrable_sq continuous_abs.aestronglyMeasurable).mpr ?_
    exact hsq_int.congr (.of_forall fun v ↦ (sq_abs v).symm)
  have hI1 : ∫ v : ℝ, |v| ∂μG ≤ Real.sqrt (2 * δ) := by
    have hcs := integral_mul_le_sqrt_mul_sqrt (ν := μG)
      (f := fun v : ℝ ↦ |v|) (g := fun _ ↦ (1 : ℝ))
      (fun _ ↦ abs_nonneg _) (fun _ ↦ zero_le_one) h1_lp (memLp_const 1)
    simp only [mul_one, sq_abs, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one]
      at hcs
    rwa [hv2] at hcs
  have hhalf_c : Continuous fun v : ℝ ↦ |v| ^ (1 / 2 : ℝ) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)
  have hhalf_lp : MemLp (fun v : ℝ ↦ |v| ^ (1 / 2 : ℝ)) 2 μG := by
    refine (memLp_two_iff_integrable_sq hhalf_c.aestronglyMeasurable).mpr ?_
    exact (h1_lp.integrable one_le_two).congr (.of_forall fun v ↦ by
      dsimp only
      rw [← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (abs_nonneg v)]; norm_num)
  have hIhalf : ∫ v : ℝ, |v| ^ (1 / 2 : ℝ) ∂μG ≤ Real.sqrt (Real.sqrt (2 * δ)) := by
    have hcs := integral_mul_le_sqrt_mul_sqrt (ν := μG)
      (f := fun v : ℝ ↦ |v| ^ (1 / 2 : ℝ)) (g := fun _ ↦ (1 : ℝ))
      (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun _ ↦ zero_le_one) hhalf_lp (memLp_const 1)
    simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one] at hcs
    have hsq_eq : ∫ v : ℝ, (|v| ^ (1 / 2 : ℝ)) ^ 2 ∂μG = ∫ v : ℝ, |v| ∂μG :=
      integral_congr_ae (.of_forall fun v ↦ by
        dsimp only
        rw [← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (abs_nonneg v)]; norm_num)
    rw [hsq_eq] at hcs
    exact hcs.trans (Real.sqrt_le_sqrt hI1)
  have hq_c : Continuous fun v : ℝ ↦ |v| ^ (1 / 4 : ℝ) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)
  have hq_lp : MemLp (fun v : ℝ ↦ |v| ^ (1 / 4 : ℝ)) 2 μG := by
    refine (memLp_two_iff_integrable_sq hq_c.aestronglyMeasurable).mpr ?_
    exact (hhalf_lp.integrable one_le_two).congr (.of_forall fun v ↦ by
      dsimp only
      rw [← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (abs_nonneg v)]; norm_num)
  refine ⟨hq_lp.integrable one_le_two, ?_⟩
  have hcs := integral_mul_le_sqrt_mul_sqrt (ν := μG)
    (f := fun v : ℝ ↦ |v| ^ (1 / 4 : ℝ)) (g := fun _ ↦ (1 : ℝ))
    (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun _ ↦ zero_le_one) hq_lp (memLp_const 1)
  simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul, Real.sqrt_one] at hcs
  have hsq_eq : ∫ v : ℝ, (|v| ^ (1 / 4 : ℝ)) ^ 2 ∂μG = ∫ v : ℝ, |v| ^ (1 / 2 : ℝ) ∂μG :=
    integral_congr_ae (.of_forall fun v ↦ by
      dsimp only
      rw [← Real.rpow_natCast (_ ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (abs_nonneg v)]; norm_num)
  rw [hsq_eq] at hcs
  calc ∫ v : ℝ, |v| ^ (1 / 4 : ℝ) ∂μG
      ≤ Real.sqrt (Real.sqrt (Real.sqrt (2 * δ))) := hcs.trans (Real.sqrt_le_sqrt hIhalf)
    _ = (2 * δ) ^ (1 / 8 : ℝ) := by
        simp only [Real.sqrt_eq_rpow]
        rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
        norm_num

end SmoothBoundHelpers

section UniformApproxSmoothing

/-- Single-coordinate spatial shift identity for `pathNoiseKernel`: shifting the target torus point
$y \mapsto y - h$ is equivalent to shifting the starting point $x \mapsto x + h$. -/
private lemma pathNoiseKernel_sub_torus (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε t : ℝ)
    (x h : UnitAddTorus (Fin 1)) (γ : C(ℝ≥0, ℝ)) (sy : ℝ × UnitAddTorus (Fin 1)) :
    pathNoiseKernel ρ ε t x γ (sy.1, sy.2 - h) = pathNoiseKernel ρ ε t (x + h) γ sy := by
  simp only [pathNoiseKernel_apply]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  congr 2
  abel

/-- Negation commutes with `torusQuotient 1` on constant vectors. -/
private lemma torusQuotient_const_neg (r : ℝ) :
    -(torusQuotient 1 fun _ ↦ r) = torusQuotient 1 fun _ ↦ -r := by
  have h0 : (fun _ : Fin 1 ↦ r) + (fun _ : Fin 1 ↦ -r) = 0 := by ext; simp
  exact (eq_neg_of_add_eq_zero_right (by rw [← torusQuotient_add, h0, torusQuotient_zero])).symm

/-- **Uniform-in-$\varepsilon$ spatial smoothing error bound for `sheApproxChaosKernel`**:
for every spatially-even mollifier $\rho$, $T \ge 0$, continuous $w_0$, and chaos degree
$n \in \mathbb{N}$, there exists $K \ge 0$ such that for all $\varepsilon \in (0, 1]$,
$t \in [0, T]$, $x \in \mathbb{T}^1$, and $\delta > 0$,
$$\int_{\Delta_n} \big(S_\delta g_n^{(\varepsilon)}(t, x)(z) -
  g_n^{(\varepsilon)}(t, x)(z)\big)^2\,\mathrm{d}z \le K\,\delta^{1/8}.$$ -/
public theorem exists_integral_smoothSp_sheApproxChaosKernel_sub_sq_le
    {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsSpatiallyEvenMollifier 1 ρ) {T : ℝ} (hT : 0 ≤ T)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T,
      ∀ x : UnitAddTorus (Fin 1), ∀ δ : ℝ, 0 < δ →
        ∫ z, (smoothSp δ n (sheApproxChaosKernel ρ ε w₀ n t x) z -
            sheApproxChaosKernel ρ ε w₀ n t x z) ^ 2 ∂orderedSimplexMeasure n ≤
          K * δ ^ (1 / 8 : ℝ) := by
  rcases n with _ | m
  · refine ⟨0, le_rfl, fun ε _ t _ x δ _ ↦ ?_⟩
    simp [smoothSp_zero]
  obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀.continuousOn
  let M : ℝ := max 0 Mw
  have hM_nn : 0 ≤ M := le_max_left 0 Mw
  have hMw_le : ∀ y, |w₀ y| ≤ M := fun y ↦
    (Real.norm_eq_abs _ ▸ hMw y (mem_univ y)).trans (le_max_right 0 Mw)
  obtain ⟨C₄, hC₄_nn, hC₄⟩ := integral_renormFactor_prod_pow hρ.1 hT 4
  let L₁ : ℝ := ∫ w : ℝ × (Fin 1 → ℝ), |ρ w|
  have hL₁_nn : 0 ≤ L₁ := integral_nonneg fun _ ↦ abs_nonneg _
  let C_cov : ℝ := 128 * L₁ ^ 4 * (Real.sqrt T + 1) * T ^ (3 / 4 : ℝ)
  have hC_cov_nn : 0 ≤ C_cov := by dsimp only [C_cov]; positivity
  let C_rect : ℝ :=
    Real.sqrt (((4 * m).factorial : ℝ)) * (4 * (Real.sqrt T + 1) * L₁ ^ 2) ^ (4 * m) *
      T ^ (((4 * m : ℕ) : ℝ) / 2)
  have hC_rect_nn : 0 ≤ C_rect := by dsimp only [C_rect]; positivity
  let C_step : ℝ :=
    M ^ 2 * 2 * Real.sqrt (Real.sqrt (C₄ ^ 2)) * Real.sqrt C_cov * Real.sqrt (Real.sqrt C_rect)
  have hC_step_nn : 0 ≤ C_step := by dsimp only [C_step]; positivity
  let K : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * C_step * (2 : ℝ) ^ (1 / 8 : ℝ)
  refine ⟨K, by dsimp only [K]; positivity, fun ε hε t ht x δ hδ ↦ ?_⟩
  let g : (Fin (m + 1) → ℝ × UnitAddTorus (Fin 1)) → ℝ :=
    sheApproxChaosKernel ρ ε w₀ (m + 1) t x
  let ν : Measure (Fin (m + 1) → ℝ × UnitAddTorus (Fin 1)) := orderedSimplexMeasure (m + 1)
  let μfull : Measure (Fin (m + 1) → ℝ × UnitAddTorus (Fin 1)) :=
    Measure.pi fun _ : Fin (m + 1) ↦ torusSpaceTimeMeasure 1
  obtain ⟨hg_c, A, hA_nn, hA⟩ :=
    continuous_and_support_sheApproxChaosKernel hρ.1 ε ht.1 hw₀ x (m + 1)
  have hg_lp : MemLp g 2 ν := memLp_sheApproxChaosKernel hρ.1 ε ht.1 hw₀ x (m + 1)
  obtain ⟨Er, hEr_nn, hEr⟩ := exists_bound_renormFactor hρ.1 ε ht.1
  obtain ⟨Kp, hKp_nn, hKp⟩ := exists_bound_pathNoiseKernel hρ.1 ε ht.1
  obtain ⟨R, hR_nn, hR_zero⟩ := exists_time_support_torusPeriodizedKernel hρ.1.2.1 ε
  have hphi_c := continuous_renormFactor hρ.1 ε ht.1
  let shift : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ × UnitAddTorus (Fin 1)) →
      (Fin (m + 1) → ℝ × UnitAddTorus (Fin 1)) := fun v z j ↦
    ((z j).1, (z j).2 - torusQuotient 1 fun _ ↦ v j)
  let shift1 : Fin (m + 1) → ℝ → (Fin (m + 1) → ℝ × UnitAddTorus (Fin 1)) →
      (Fin (m + 1) → ℝ × UnitAddTorus (Fin 1)) := fun k r z j ↦
    ((z j).1, if j = k then (z j).2 - torusQuotient 1 fun _ ↦ r else (z j).2)
  -- Step 1: single-coordinate shift $L^2(\Delta_{m+1})$ bound `≤ C_step * |r|^(1/4)`
  have hsingle : ∀ (k : Fin (m + 1)) (r : ℝ),
      ∫ z, (g (shift1 k r z) - g z) ^ 2 ∂ν ≤ C_step * |r| ^ (1 / 4 : ℝ) := fun k r ↦ by
    let hr : UnitAddTorus (Fin 1) := torusQuotient 1 fun _ ↦ r
    let box : Set (Fin (m + 1) → ℝ × UnitAddTorus (Fin 1)) :=
      Set.univ.pi fun _ : Fin (m + 1) ↦
        Icc (-(max A (t + R) + 1)) (max A (t + R) + 1) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))
    have hbox_m : MeasurableSet box :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc.prod MeasurableSet.univ
    have hbox_fin : μfull box < ⊤ := by
      dsimp only [μfull, box]
      rw [Measure.pi_pi]
      refine ENNReal.prod_lt_top fun _ _ ↦ ?_
      change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1))))
        (Icc (-(max A (t + R) + 1)) (max A (t + R) + 1) ×ˢ univ) < ⊤
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top (measure_lt_top volume univ)
    have hshift1_c : Continuous (shift1 k r) :=
      continuous_pi fun j ↦ (continuous_fst.comp (continuous_apply j)).prodMk (by
        split_ifs
        · exact (continuous_snd.comp (continuous_apply j)).sub continuous_const
        · exact continuous_snd.comp (continuous_apply j))
    have hdiff_full_int : Integrable (fun z ↦ (g (shift1 k r z) - g z) ^ 2) μfull := by
      have hcomp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc.prod isCompact_univ
      obtain ⟨Cg, hCg⟩ := hcomp.exists_bound_of_continuousOn
        (((hg_c.comp hshift1_c).sub hg_c).pow 2).continuousOn
      have hind : Integrable (box.indicator fun _ ↦ max 0 Cg) μfull :=
        (integrable_indicator_iff hbox_m).mpr (integrableOn_const (hs := hbox_fin.ne))
      refine hind.mono' ((((hg_c.comp hshift1_c).sub hg_c).pow 2).measurable.aestronglyMeasurable)
        (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ box
      · rw [Set.indicator_of_mem hz]
        exact (hCg z hz).trans (le_max_right 0 Cg)
      · rw [Set.indicator_of_notMem hz]
        have hex : ∃ j : Fin (m + 1), A < |(z j).1| := by
          dsimp only [box] at hz
          simp only [mem_univ_pi, mem_prod, mem_Icc, mem_univ, and_true, not_forall, not_and_or,
            not_le] at hz
          obtain ⟨j, h1 | h2⟩ := hz
          · refine ⟨j, ?_⟩
            rw [abs_of_neg (by linarith [le_max_left A (t + R)])]
            linarith [le_max_left A (t + R)]
          · refine ⟨j, ?_⟩
            rw [abs_of_pos (by linarith [le_max_left A (t + R)])]
            linarith [le_max_left A (t + R)]
        have h1 : g (shift1 k r z) = 0 := hA _ hex
        have h2 : g z = 0 := hA _ hex
        rw [h1, h2, sub_zero, zero_pow (by norm_num), norm_zero]
    have hrelax : ∫ z, (g (shift1 k r z) - g z) ^ 2 ∂ν ≤
        ∫ z, (g (shift1 k r z) - g z) ^ 2 ∂μfull :=
      setIntegral_le_integral hdiff_full_int (.of_forall fun _ ↦ sq_nonneg _)
    -- Rewrite the `μfull` integral via Fubini against `kpzBM2Measure`
    let W : (ℕ → C(unitInterval, ℝ)) → ℝ := fun om ↦
      w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om)
    let φ : (ℕ → C(unitInterval, ℝ)) → Fin (m + 1) → ℝ × UnitAddTorus (Fin 1) → ℝ :=
      fun om j sy ↦
        if j = k then
          pathNoiseKernel ρ ε t (x + hr) (gluedWienerPath om) sy -
            pathNoiseKernel ρ ε t x (gluedWienerPath om) sy
        else pathNoiseKernel ρ ε t x (gluedWienerPath om) sy
    have hW_bd : ∀ om, |W om| ≤ M * Er := fun om ↦ by
      dsimp only [W]
      rw [abs_mul, abs_of_pos (a := renormFactor ρ ε t (gluedWienerPath om))
        (by rw [renormFactor_apply]; exact Real.exp_pos _)]
      exact mul_le_mul (hMw_le _) (hEr _)
        (by rw [renormFactor_apply]; exact (Real.exp_pos _).le) hM_nn
    have hW_m : Measurable W :=
      (hw₀.measurable.comp (measurable_torusBM x t)).mul
        (hphi_c.measurable.comp measurable_gluedWienerPath)
    have hgdiff_eq : ∀ z, g (shift1 k r z) - g z =
        ∫ om, W om * (∏ j : Fin (m + 1), φ om j (z j)) ∂stdWienerInfinitePi := fun z ↦ by
      have h1 : g (shift1 k r z) = ∫ om, W om *
          (∏ j : Fin (m + 1),
            if j = k then pathNoiseKernel ρ ε t (x + hr) (gluedWienerPath om) (z j)
            else pathNoiseKernel ρ ε t x (gluedWienerPath om) (z j)) ∂stdWienerInfinitePi := by
        dsimp only [g, W]
        rw [sheApproxChaosKernel_apply]
        refine integral_congr_ae (.of_forall fun om ↦ ?_)
        refine congrArg ((w₀ (torusBM x t om) * renormFactor ρ ε t (gluedWienerPath om)) * ·) ?_
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [shift1]
        split_ifs with hjk
        · exact pathNoiseKernel_sub_torus ρ ε t x hr (gluedWienerPath om) (z j)
        · rfl
      have h2 : g z = ∫ om, W om *
          (∏ j : Fin (m + 1), pathNoiseKernel ρ ε t x (gluedWienerPath om) (z j))
          ∂stdWienerInfinitePi := sheApproxChaosKernel_apply ρ ε w₀ (m + 1) t x z
      have hint1 : Integrable (fun om ↦ W om *
          ∏ j : Fin (m + 1),
            if j = k then pathNoiseKernel ρ ε t (x + hr) (gluedWienerPath om) (z j)
            else pathNoiseKernel ρ ε t x (gluedWienerPath om) (z j)) stdWienerInfinitePi := by
        have hm1 : Measurable fun om ↦ W om *
            ∏ j : Fin (m + 1),
              if j = k then pathNoiseKernel ρ ε t (x + hr) (gluedWienerPath om) (z j)
              else pathNoiseKernel ρ ε t x (gluedWienerPath om) (z j) :=
          hW_m.mul (Finset.measurable_prod _ fun j _ ↦ by
            split_ifs
            · exact (continuous_pathNoiseKernel_joint hρ.1 ε t (x + hr)).measurable.comp
                (measurable_gluedWienerPath.prodMk measurable_const)
            · exact (continuous_pathNoiseKernel_joint hρ.1 ε t x).measurable.comp
                (measurable_gluedWienerPath.prodMk measurable_const))
        refine Integrable.of_bound hm1.aestronglyMeasurable (M * Er * Kp ^ (m + 1))
          (.of_forall fun om ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        have hp : ∏ j : Fin (m + 1),
            |if j = k then pathNoiseKernel ρ ε t (x + hr) (gluedWienerPath om) (z j)
             else pathNoiseKernel ρ ε t x (gluedWienerPath om) (z j)| ≤ Kp ^ (m + 1) := by
          calc ∏ j : Fin (m + 1), _
              ≤ ∏ _j : Fin (m + 1), Kp := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
                fun j _ ↦ by split_ifs <;> exact hKp _ _ _
            _ = Kp ^ (m + 1) := by simp
        exact mul_le_mul (hW_bd om) hp (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
          (mul_nonneg hM_nn hEr_nn)
      have hint2 : Integrable (fun om ↦ W om *
          ∏ j : Fin (m + 1), pathNoiseKernel ρ ε t x (gluedWienerPath om) (z j))
          stdWienerInfinitePi := by
        refine Integrable.of_bound (hW_m.mul (Finset.measurable_prod _ fun j _ ↦
            (continuous_pathNoiseKernel_joint hρ.1 ε t x).measurable.comp
              (measurable_gluedWienerPath.prodMk measurable_const))).aestronglyMeasurable
          (M * Er * Kp ^ (m + 1)) (.of_forall fun om ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        have hp : ∏ j : Fin (m + 1), |pathNoiseKernel ρ ε t x (gluedWienerPath om) (z j)| ≤
            Kp ^ (m + 1) := by
          calc ∏ j : Fin (m + 1), _ ≤ ∏ _j : Fin (m + 1), Kp :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hKp _ _ _
            _ = Kp ^ (m + 1) := by simp
        exact mul_le_mul (hW_bd om) hp (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
          (mul_nonneg hM_nn hEr_nn)
      rw [h1, h2, ← integral_sub hint1 hint2]
      refine integral_congr_ae (.of_forall fun om ↦ ?_)
      dsimp only
      rw [← mul_sub]
      congr 1
      have hsplit : ∀ (a : Fin (m + 1) → ℝ),
          ∏ j : Fin (m + 1), a j = a k * ∏ j ∈ Finset.univ.erase k, a j := fun a ↦
        (Finset.mul_prod_erase Finset.univ a (Finset.mem_univ k)).symm
      rw [hsplit, hsplit, hsplit]
      have herase1 : (∏ j ∈ Finset.univ.erase k,
          if j = k then pathNoiseKernel ρ ε t (x + hr) (gluedWienerPath om) (z j)
          else pathNoiseKernel ρ ε t x (gluedWienerPath om) (z j)) =
          ∏ j ∈ Finset.univ.erase k, pathNoiseKernel ρ ε t x (gluedWienerPath om) (z j) :=
        Finset.prod_congr rfl fun j hj ↦ by simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
      have herase2 : (∏ j ∈ Finset.univ.erase k, φ om j (z j)) =
          ∏ j ∈ Finset.univ.erase k, pathNoiseKernel ρ ε t x (gluedWienerPath om) (z j) :=
        Finset.prod_congr rfl fun j hj ↦ by simp only [φ, Finset.ne_of_mem_erase hj, ↓reduceIte]
      simp only [φ, ↓reduceIte, herase1, herase2]
      ring
    -- Express `∫ z, (g (shift1 k r z) - g z)^2 ∂μfull` as a `kpzBM2Measure` integral
    let F2 : (Fin (m + 1) → ℝ × UnitAddTorus (Fin 1)) ×
        ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) → ℝ := fun qp ↦
      (W qp.2.1 * W qp.2.2) * ∏ j : Fin (m + 1), (φ qp.2.1 j (qp.1 j) * φ qp.2.2 j (qp.1 j))
    have hφ_m : ∀ j : Fin (m + 1), Measurable fun q : (ℕ → C(unitInterval, ℝ)) ×
        (ℝ × UnitAddTorus (Fin 1)) ↦ φ q.1 j q.2 := fun j ↦ by
      dsimp only [φ]
      split_ifs
      · exact ((continuous_pathNoiseKernel_joint hρ.1 ε t (x + hr)).measurable.comp
            (measurable_gluedWienerPath.prodMap measurable_id)).sub
          ((continuous_pathNoiseKernel_joint hρ.1 ε t x).measurable.comp
            (measurable_gluedWienerPath.prodMap measurable_id))
      · exact (continuous_pathNoiseKernel_joint hρ.1 ε t x).measurable.comp
          (measurable_gluedWienerPath.prodMap measurable_id)
    have hφ_bd : ∀ om j sy, |φ om j sy| ≤ 2 * Kp := fun om j sy ↦ by
      dsimp only [φ]; split_ifs
      · have h1 := hKp (x + hr) (gluedWienerPath om) sy
        have h2 := hKp x (gluedWienerPath om) sy
        exact (abs_sub _ _).trans (by linarith)
      · linarith [hKp x (gluedWienerPath om) sy, hKp_nn]
    have hφ_zero_time : ∀ om j sy, max A (t + R) + 1 < |sy.1| → φ om j sy = 0 :=
      fun om j sy hsy ↦ by
        have hpk0 : ∀ x', pathNoiseKernel ρ ε t x' (gluedWienerPath om) sy = 0 := fun x' ↦ by
          rw [pathNoiseKernel_apply]
          refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hR_zero _ ?_ _
          have htu : |t - u| ≤ t := abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
          have htri := abs_sub_abs_le_abs_sub sy.1 (t - u)
          rw [abs_sub_comm sy.1 (t - u)] at htri
          linarith [le_max_right A (t + R)]
        dsimp only [φ]
        split_ifs
        · rw [hpk0, hpk0, sub_self]
        · exact hpk0 _
    have hF2_m : Measurable F2 := by
      refine ((hW_m.comp (measurable_fst.comp measurable_snd)).mul
        (hW_m.comp (measurable_snd.comp measurable_snd))).mul ?_
      refine Finset.measurable_prod _ fun j _ ↦ ?_
      exact ((hφ_m j).comp ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_pi_apply j).comp measurable_fst))).mul
        ((hφ_m j).comp ((measurable_snd.comp measurable_snd).prodMk
          ((measurable_pi_apply j).comp measurable_fst)))
    have hF2_int : Integrable F2 (μfull.prod kpzBM2Measure) := by
      let B2 : ℝ := (M * Er) ^ 2 * (2 * Kp) ^ (2 * (m + 1))
      have hdom : Integrable (fun qp : (Fin (m + 1) → ℝ × UnitAddTorus (Fin 1)) ×
          ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) ↦
          box.indicator (fun _ ↦ B2) qp.1) (μfull.prod kpzBM2Measure) := by
        have h1 : Integrable (box.indicator fun _ ↦ B2) μfull :=
          (integrable_indicator_iff hbox_m).mpr (integrableOn_const (hs := hbox_fin.ne))
        exact (h1.mul_prod (integrable_const (μ := kpzBM2Measure) (1 : ℝ))).congr
          (.of_forall fun qp ↦ by simp)
      refine hdom.mono' hF2_m.aestronglyMeasurable (.of_forall fun qp ↦ ?_)
      by_cases hz : qp.1 ∈ box
      · rw [Set.indicator_of_mem hz, Real.norm_eq_abs]
        dsimp only [F2, B2]
        rw [abs_mul, abs_mul, Finset.abs_prod]
        have hp : ∏ j : Fin (m + 1), |φ qp.2.1 j (qp.1 j) * φ qp.2.2 j (qp.1 j)| ≤
            (2 * Kp) ^ (2 * (m + 1)) := by
          calc ∏ j : Fin (m + 1), |φ qp.2.1 j (qp.1 j) * φ qp.2.2 j (qp.1 j)|
              ≤ ∏ _j : Fin (m + 1), (2 * Kp) ^ 2 :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
                  rw [abs_mul, sq]
                  exact mul_le_mul (hφ_bd _ _ _) (hφ_bd _ _ _) (abs_nonneg _) (by positivity)
            _ = (2 * Kp) ^ (2 * (m + 1)) := by simp [← pow_mul]
        calc |W qp.2.1| * |W qp.2.2| *
              ∏ j : Fin (m + 1), |φ qp.2.1 j (qp.1 j) * φ qp.2.2 j (qp.1 j)|
            ≤ ((M * Er) * (M * Er)) * (2 * Kp) ^ (2 * (m + 1)) :=
              mul_le_mul (mul_le_mul (hW_bd qp.2.1) (hW_bd qp.2.2) (abs_nonneg _)
                  (mul_nonneg hM_nn hEr_nn)) hp
                (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
          _ = (M * Er) ^ 2 * (2 * Kp) ^ (2 * (m + 1)) := by ring
      · rw [Set.indicator_of_notMem hz]
        have hex : ∃ j : Fin (m + 1), max A (t + R) + 1 < |(qp.1 j).1| := by
          dsimp only [box] at hz
          simp only [mem_univ_pi, mem_prod, mem_Icc, mem_univ, and_true, not_forall, not_and_or,
            not_le] at hz
          obtain ⟨j, h1 | h2⟩ := hz
          · refine ⟨j, ?_⟩
            rw [abs_of_neg (by linarith [le_max_left A (t + R)])]; linarith
          · refine ⟨j, ?_⟩
            rw [abs_of_pos (by linarith [le_max_left A (t + R)])]; linarith
        obtain ⟨j, hj⟩ := hex
        dsimp only [F2]
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hφ_zero_time _ _ _ hj, zero_mul]),
          mul_zero, norm_zero]
    have hfull_eq : ∫ z, (g (shift1 k r z) - g z) ^ 2 ∂μfull =
        ∫ p, (W p.1 * W p.2) *
          (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ m *
            ((pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
              pairCov ρ ε t hr (gluedWienerPath p.1) (gluedWienerPath p.2)) +
             (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
              pairCov ρ ε t (-hr) (gluedWienerPath p.1) (gluedWienerPath p.2))))
        ∂kpzBM2Measure := by
      have hsq_eq : ∀ z, (g (shift1 k r z) - g z) ^ 2 = ∫ p, F2 (z, p) ∂kpzBM2Measure := fun z ↦ by
        rw [hgdiff_eq z, sq, kpzBM2Measure_def, ← integral_prod_mul]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        dsimp only [F2]
        rw [Finset.prod_mul_distrib]
        ring
      simp_rw [hsq_eq]
      rw [integral_integral_swap hF2_int]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only [F2]
      rw [integral_const_mul]
      congr 1
      dsimp only [μfull]
      rw [integral_fintype_prod_eq_prod (f := fun j sy ↦ φ p.1 j sy * φ p.2 j sy)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hpk_int : ∀ x₁ x₂ : UnitAddTorus (Fin 1), Integrable (fun sy : ℝ × UnitAddTorus (Fin 1) ↦
          pathNoiseKernel ρ ε t x₁ (gluedWienerPath p.1) sy *
            pathNoiseKernel ρ ε t x₂ (gluedWienerPath p.2) sy) (torusSpaceTimeMeasure 1) :=
        fun x₁ x₂ ↦ by
          let box1 : Set (ℝ × UnitAddTorus (Fin 1)) :=
            Icc (-(t + R + 1)) (t + R + 1) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))
          have hb1_m : MeasurableSet box1 := measurableSet_Icc.prod MeasurableSet.univ
          have hb1_fin : torusSpaceTimeMeasure 1 box1 < ⊤ := by
            change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1))))
              (Icc (-(t + R + 1)) (t + R + 1) ×ˢ univ) < ⊤
            rw [Measure.prod_prod]
            exact ENNReal.mul_lt_top measure_Icc_lt_top (measure_lt_top volume univ)
          refine ((integrable_indicator_iff hb1_m).mpr
              (integrableOn_const (C := Kp ^ 2) (hs := hb1_fin.ne))).mono'
            (((continuous_pathNoiseKernel_joint hρ.1 ε t x₁).measurable.comp
              (measurable_const.prodMk measurable_id)).mul
              ((continuous_pathNoiseKernel_joint hρ.1 ε t x₂).measurable.comp
                (measurable_const.prodMk measurable_id))).aestronglyMeasurable
            (.of_forall fun sy ↦ ?_)
          by_cases hsy : sy ∈ box1
          · rw [Set.indicator_of_mem hsy, Real.norm_eq_abs, abs_mul, sq]
            exact mul_le_mul (hKp _ _ _) (hKp _ _ _) (abs_nonneg _) hKp_nn
          · rw [Set.indicator_of_notMem hsy]
            have hbig : t + R + 1 < |sy.1| := by
              dsimp only [box1] at hsy
              simp only [mem_prod, mem_Icc, mem_univ, and_true, not_and_or, not_le] at hsy
              rcases hsy with h1 | h2
              · rw [abs_of_neg (by linarith [ht.1, hR_nn])]; linarith
              · rw [abs_of_pos (by linarith [ht.1, hR_nn])]; linarith
            have h0 : pathNoiseKernel ρ ε t x₁ (gluedWienerPath p.1) sy = 0 := by
              rw [pathNoiseKernel_apply]
              refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hR_zero _ ?_ _
              have htu : |t - u| ≤ t :=
                abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
              have htri := abs_sub_abs_le_abs_sub sy.1 (t - u)
              rw [abs_sub_comm sy.1 (t - u)] at htri
              linarith
            rw [h0, zero_mul, norm_zero]
      have hother : ∏ j ∈ Finset.univ.erase k,
          (∫ sy, φ p.1 j sy * φ p.2 j sy ∂torusSpaceTimeMeasure 1) =
          pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ m := by
        have hcongr : ∏ j ∈ Finset.univ.erase k,
            (∫ sy, φ p.1 j sy * φ p.2 j sy ∂torusSpaceTimeMeasure 1) =
            ∏ _j ∈ Finset.univ.erase k,
              pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : j ≠ k := Finset.ne_of_mem_erase hj
          simp only [φ, hne, ↓reduceIte]
          rw [integral_pathNoiseKernel_mul_eq_pairCov hρ hε.1 ht.1 x x, sub_self]
        rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
      have hk_term : ∫ sy, φ p.1 k sy * φ p.2 k sy ∂torusSpaceTimeMeasure 1 =
          (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
            pairCov ρ ε t hr (gluedWienerPath p.1) (gluedWienerPath p.2)) +
          (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
            pairCov ρ ε t (-hr) (gluedWienerPath p.1) (gluedWienerPath p.2)) := by
        simp only [φ, ↓reduceIte]
        have hexp : ∀ sy,
            (pathNoiseKernel ρ ε t (x + hr) (gluedWienerPath p.1) sy -
              pathNoiseKernel ρ ε t x (gluedWienerPath p.1) sy) *
            (pathNoiseKernel ρ ε t (x + hr) (gluedWienerPath p.2) sy -
              pathNoiseKernel ρ ε t x (gluedWienerPath p.2) sy) =
            (pathNoiseKernel ρ ε t (x + hr) (gluedWienerPath p.1) sy *
              pathNoiseKernel ρ ε t (x + hr) (gluedWienerPath p.2) sy -
             pathNoiseKernel ρ ε t (x + hr) (gluedWienerPath p.1) sy *
              pathNoiseKernel ρ ε t x (gluedWienerPath p.2) sy) +
            (pathNoiseKernel ρ ε t x (gluedWienerPath p.1) sy *
              pathNoiseKernel ρ ε t x (gluedWienerPath p.2) sy -
             pathNoiseKernel ρ ε t x (gluedWienerPath p.1) sy *
              pathNoiseKernel ρ ε t (x + hr) (gluedWienerPath p.2) sy) := fun _ ↦ by ring
        simp_rw [hexp]
        have hsub1 : Integrable (fun sy : ℝ × UnitAddTorus (Fin 1) ↦
            pathNoiseKernel ρ ε t (x + hr) (gluedWienerPath p.1) sy *
              pathNoiseKernel ρ ε t (x + hr) (gluedWienerPath p.2) sy -
            pathNoiseKernel ρ ε t (x + hr) (gluedWienerPath p.1) sy *
              pathNoiseKernel ρ ε t x (gluedWienerPath p.2) sy) (torusSpaceTimeMeasure 1) :=
          (hpk_int (x + hr) (x + hr)).sub (hpk_int (x + hr) x)
        have hsub2 : Integrable (fun sy : ℝ × UnitAddTorus (Fin 1) ↦
            pathNoiseKernel ρ ε t x (gluedWienerPath p.1) sy *
              pathNoiseKernel ρ ε t x (gluedWienerPath p.2) sy -
            pathNoiseKernel ρ ε t x (gluedWienerPath p.1) sy *
              pathNoiseKernel ρ ε t (x + hr) (gluedWienerPath p.2) sy) (torusSpaceTimeMeasure 1) :=
          (hpk_int x x).sub (hpk_int x (x + hr))
        rw [integral_add hsub1 hsub2,
          integral_sub (hpk_int (x + hr) (x + hr)) (hpk_int (x + hr) x),
          integral_sub (hpk_int x x) (hpk_int x (x + hr)),
          integral_pathNoiseKernel_mul_eq_pairCov hρ hε.1 ht.1 (x + hr) (x + hr),
          integral_pathNoiseKernel_mul_eq_pairCov hρ hε.1 ht.1 (x + hr) x,
          integral_pathNoiseKernel_mul_eq_pairCov hρ hε.1 ht.1 x x,
          integral_pathNoiseKernel_mul_eq_pairCov hρ hε.1 ht.1 x (x + hr)]
        have h1 : (x + hr) - (x + hr) = 0 := sub_self _
        have h2 : (x + hr) - x = hr := add_sub_cancel_left x hr
        have h3 : x - x = 0 := sub_self _
        have h4 : x - (x + hr) = -hr := by abel
        rw [h1, h2, h3, h4]
      rw [hother, hk_term, mul_comm]
    -- Bound the `kpzBM2Measure` integral by `(4, 2, 4)` Hölder
    let A4 : ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) → ℝ := fun p ↦
      renormFactor ρ ε t (gluedWienerPath p.1) * renormFactor ρ ε t (gluedWienerPath p.2)
    let C4 : ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) → ℝ := fun p ↦
      |pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ m
    obtain ⟨hA4_int, hA4_le⟩ := hC₄ ε hε t ht
    obtain ⟨Brc, hBrc_nn, hBrc⟩ := abs_rectPairCov_le_const hρ.1 ε ht.1 ht.1
    have hBpc : ∀ h γ₁ γ₂, |pairCov ρ ε t h γ₁ γ₂| ≤ Brc := fun h γ₁ γ₂ ↦ by
      rw [pairCov_apply]; exact hBrc h γ₁ γ₂
    have hA4_nn : ∀ p, 0 ≤ A4 p := fun p ↦ mul_nonneg
      (by rw [renormFactor_apply]; exact (Real.exp_pos _).le)
      (by rw [renormFactor_apply]; exact (Real.exp_pos _).le)
    have hA4_m : AEStronglyMeasurable A4 kpzBM2Measure :=
      ((hphi_c.measurable.comp (measurable_gluedWienerPath.comp measurable_fst)).mul
        (hphi_c.measurable.comp (measurable_gluedWienerPath.comp measurable_snd)))
        |>.aestronglyMeasurable
    have hC4_m : AEStronglyMeasurable C4 kpzBM2Measure := by
      have heq : C4 = fun p ↦
          |rectPairCov ρ ε t t 0 (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ m :=
        funext fun p ↦ by dsimp only [C4]; rw [pairCov_apply]
      rw [heq]
      exact (((continuous_rectPairCov hρ.1 ε t t 0).abs.pow m).measurable.comp
        ((measurable_gluedWienerPath.comp measurable_fst).prodMk
          (measurable_gluedWienerPath.comp measurable_snd))).aestronglyMeasurable
    have hC4_int : Integrable (fun p ↦ C4 p ^ 4) kpzBM2Measure :=
      Integrable.of_bound ((continuous_pow 4).comp_aestronglyMeasurable hC4_m) ((Brc ^ m) ^ 4)
        (.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (pow_nonneg (abs_nonneg _) _) _)]
          exact pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _)
            (pow_le_pow_left₀ (abs_nonneg _) (hBpc _ _ _) m) 4)
    have hC4_le : ∫ p, C4 p ^ 4 ∂kpzBM2Measure ≤ C_rect := by
      have heq : (fun p ↦ C4 p ^ 4) = fun p ↦
          |rectPairCov ρ ε t t 0 (gluedWienerPath p.1) (gluedWienerPath p.2)| ^ (4 * m) :=
        funext fun p ↦ by dsimp only [C4]; rw [pairCov_apply, ← pow_mul, mul_comm m 4]
      rw [heq]
      refine (integral_abs_rectPairCov_pow_le hρ.1 hε.1 ht.1 ht.2 ht.1 0 (4 * m)).trans ?_
      dsimp only [C_rect, L₁]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow ht.1 ht.2 (by positivity)
    have hholder : ∀ s : ℝ,
        let hs : UnitAddTorus (Fin 1) := torusQuotient 1 fun _ ↦ s
        let Bs : ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) → ℝ := fun p ↦
          |pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
            pairCov ρ ε t hs (gluedWienerPath p.1) (gluedWienerPath p.2)|
        Integrable (fun p ↦ A4 p * Bs p * C4 p) kpzBM2Measure ∧
          ∫ p, A4 p * Bs p * C4 p ∂kpzBM2Measure ≤
            Real.sqrt (Real.sqrt (C₄ ^ 2)) * Real.sqrt C_cov *
              Real.sqrt (Real.sqrt C_rect) * |s| ^ (1 / 4 : ℝ) := fun s ↦ by
      intro hs Bs
      have hBs_m : AEStronglyMeasurable Bs kpzBM2Measure := by
        have heq : Bs = fun p ↦
            |rectPairCov ρ ε t t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
              rectPairCov ρ ε t t hs (gluedWienerPath p.1) (gluedWienerPath p.2)| :=
          funext fun p ↦ by dsimp only [Bs]; rw [pairCov_apply, pairCov_apply]
        rw [heq]
        exact ((((continuous_rectPairCov hρ.1 ε t t 0).sub
          (continuous_rectPairCov hρ.1 ε t t hs)).abs).measurable.comp
          ((measurable_gluedWienerPath.comp measurable_fst).prodMk
            (measurable_gluedWienerPath.comp measurable_snd))).aestronglyMeasurable
      have hBs_le : ∀ p, Bs p ≤ 2 * Brc := fun p ↦ by
        have h1 := hBpc 0 (gluedWienerPath p.1) (gluedWienerPath p.2)
        have h2 := hBpc hs (gluedWienerPath p.1) (gluedWienerPath p.2)
        exact (abs_sub _ _).trans (by linarith)
      have hBs2_int : Integrable (fun p ↦ Bs p ^ 2) kpzBM2Measure :=
        Integrable.of_bound ((continuous_pow 2).comp_aestronglyMeasurable hBs_m) ((2 * Brc) ^ 2)
          (.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hBs_le p) 2)
      have hBs2_le : ∫ p, Bs p ^ 2 ∂kpzBM2Measure ≤ C_cov * |s| ^ (1 / 2 : ℝ) := by
        have heq : (fun p ↦ Bs p ^ 2) = fun p ↦
            (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
              pairCov ρ ε t hs (gluedWienerPath p.1) (gluedWienerPath p.2)) ^ 2 :=
          funext fun p ↦ sq_abs _
        rw [heq]
        exact integral_pairCov_sub_sq_le hρ.1 hT hε.1 ht.1 ht.2 s
      have hA4_lp : MemLp A4 2 kpzBM2Measure := by
        have hA2_lp : MemLp (fun p ↦ A4 p ^ 2) 2 kpzBM2Measure :=
          (memLp_two_iff_integrable_sq ((continuous_pow 2).comp_aestronglyMeasurable hA4_m)).mpr
            (by simpa only [← pow_mul] using hA4_int)
        exact (memLp_two_iff_integrable_sq hA4_m).mpr (hA2_lp.integrable one_le_two)
      have hprod_int : Integrable (fun p ↦ A4 p * Bs p * C4 p) kpzBM2Measure := by
        refine (hA4_lp.integrable one_le_two).const_mul (2 * Brc * Brc ^ m) |>.mono'
          ((hA4_m.mul hBs_m).mul hC4_m) (.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hA4_nn p) (abs_nonneg _))
          (pow_nonneg (abs_nonneg _) _))]
        have hC_le : C4 p ≤ Brc ^ m := pow_le_pow_left₀ (abs_nonneg _) (hBpc _ _ _) m
        calc A4 p * Bs p * C4 p ≤ A4 p * (2 * Brc) * Brc ^ m :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hBs_le p) (hA4_nn p)) hC_le
                (pow_nonneg (abs_nonneg _) _) (mul_nonneg (hA4_nn p) (by positivity))
          _ = (2 * Brc * Brc ^ m) * A4 p := by ring
      refine ⟨hprod_int, ?_⟩
      have h424 := integral_mul_mul_le_holder424 hA4_nn (fun _ ↦ abs_nonneg _)
        (fun _ ↦ pow_nonneg (abs_nonneg _) _) hA4_m hBs_m hC4_m hA4_int hBs2_int hC4_int
      have hsqrt_s : Real.sqrt (C_cov * |s| ^ (1 / 2 : ℝ)) =
          Real.sqrt C_cov * |s| ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_mul hC_cov_nn, Real.sqrt_eq_rpow (|s| ^ (1 / 2 : ℝ)),
          ← Real.rpow_mul (abs_nonneg s)]
        norm_num
      calc ∫ p, A4 p * Bs p * C4 p ∂kpzBM2Measure
          ≤ Real.sqrt (Real.sqrt (∫ p, A4 p ^ 4 ∂kpzBM2Measure)) *
            Real.sqrt (∫ p, Bs p ^ 2 ∂kpzBM2Measure) *
            Real.sqrt (Real.sqrt (∫ p, C4 p ^ 4 ∂kpzBM2Measure)) := h424
        _ ≤ Real.sqrt (Real.sqrt (C₄ ^ 2)) * Real.sqrt (C_cov * |s| ^ (1 / 2 : ℝ)) *
            Real.sqrt (Real.sqrt C_rect) := by
            refine mul_le_mul (mul_le_mul (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hA4_le))
                (Real.sqrt_le_sqrt hBs2_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hC4_le))
              (Real.sqrt_nonneg _) (by positivity)
        _ = Real.sqrt (Real.sqrt (C₄ ^ 2)) * Real.sqrt C_cov *
            Real.sqrt (Real.sqrt C_rect) * |s| ^ (1 / 4 : ℝ) := by rw [hsqrt_s]; ring
    obtain ⟨hpos_int, hpos_le⟩ := hholder r
    obtain ⟨hneg_int, hneg_le⟩ := hholder (-r)
    rw [abs_neg] at hneg_le
    calc ∫ z, (g (shift1 k r z) - g z) ^ 2 ∂ν
        ≤ ∫ z, (g (shift1 k r z) - g z) ^ 2 ∂μfull := hrelax
      _ = ∫ p, (W p.1 * W p.2) *
            (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ m *
              ((pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
                pairCov ρ ε t hr (gluedWienerPath p.1) (gluedWienerPath p.2)) +
               (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
                pairCov ρ ε t (-hr) (gluedWienerPath p.1) (gluedWienerPath p.2))))
          ∂kpzBM2Measure := hfull_eq
      _ ≤ |∫ p, (W p.1 * W p.2) *
            (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ m *
              ((pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
                pairCov ρ ε t hr (gluedWienerPath p.1) (gluedWienerPath p.2)) +
               (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
                pairCov ρ ε t (-hr) (gluedWienerPath p.1) (gluedWienerPath p.2))))
          ∂kpzBM2Measure| := le_abs_self _
      _ ≤ ∫ p, |(W p.1 * W p.2) *
            (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ m *
              ((pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
                pairCov ρ ε t hr (gluedWienerPath p.1) (gluedWienerPath p.2)) +
               (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
                pairCov ρ ε t (-hr) (gluedWienerPath p.1) (gluedWienerPath p.2))))|
          ∂kpzBM2Measure := abs_integral_le_integral_abs
      _ ≤ ∫ p, M ^ 2 * (A4 p *
            |pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
              pairCov ρ ε t hr (gluedWienerPath p.1) (gluedWienerPath p.2)| * C4 p +
            A4 p * |pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
              pairCov ρ ε t (torusQuotient 1 fun _ ↦ -r)
                (gluedWienerPath p.1) (gluedWienerPath p.2)| * C4 p)
          ∂kpzBM2Measure := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
            ((hpos_int.add hneg_int).const_mul (M ^ 2)) (.of_forall fun p ↦ ?_)
          have hW12 : |W p.1 * W p.2| ≤ M ^ 2 * A4 p := by
            dsimp only [W, A4]
            rw [abs_mul, abs_mul, abs_mul,
              abs_of_pos (a := renormFactor ρ ε t (gluedWienerPath p.1))
                (by rw [renormFactor_apply]; exact Real.exp_pos _),
              abs_of_pos (a := renormFactor ρ ε t (gluedWienerPath p.2))
                (by rw [renormFactor_apply]; exact Real.exp_pos _)]
            have h1 := mul_le_mul (hMw_le (torusBM x t p.1)) (hMw_le (torusBM x t p.2))
              (abs_nonneg _) hM_nn
            have h2 := mul_le_mul_of_nonneg_right h1 (hA4_nn p)
            calc |w₀ (torusBM x t p.1)| * renormFactor ρ ε t (gluedWienerPath p.1) *
                  (|w₀ (torusBM x t p.2)| * renormFactor ρ ε t (gluedWienerPath p.2))
                = (|w₀ (torusBM x t p.1)| * |w₀ (torusBM x t p.2)|) * A4 p := by
                    dsimp only [A4]; ring
              _ ≤ (M * M) * A4 p := h2
              _ = M ^ 2 * A4 p := by ring
          dsimp only
          rw [abs_mul (W p.1 * W p.2),
            abs_mul (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ m),
            abs_pow, torusQuotient_const_neg r]
          have htri := abs_add_le
            (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
              pairCov ρ ε t hr (gluedWienerPath p.1) (gluedWienerPath p.2))
            (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
              pairCov ρ ε t (torusQuotient 1 fun _ ↦ -r)
                (gluedWienerPath p.1) (gluedWienerPath p.2))
          calc |W p.1 * W p.2| * (C4 p * |(_ - _) + (_ - _)|)
              ≤ (M ^ 2 * A4 p) * (C4 p * (|pairCov ρ ε t 0 (gluedWienerPath p.1)
                  (gluedWienerPath p.2) - pairCov ρ ε t hr (gluedWienerPath p.1)
                  (gluedWienerPath p.2)| +
                |pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
                  pairCov ρ ε t (torusQuotient 1 fun _ ↦ -r) (gluedWienerPath p.1)
                  (gluedWienerPath p.2)|)) :=
                mul_le_mul hW12 (mul_le_mul_of_nonneg_left htri (pow_nonneg (abs_nonneg _) _))
                  (mul_nonneg (pow_nonneg (abs_nonneg _) _) (abs_nonneg _))
                  (mul_nonneg (sq_nonneg M) (hA4_nn p))
            _ = M ^ 2 * (A4 p * |pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
                  pairCov ρ ε t hr (gluedWienerPath p.1) (gluedWienerPath p.2)| * C4 p +
                A4 p * |pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
                  pairCov ρ ε t (torusQuotient 1 fun _ ↦ -r) (gluedWienerPath p.1)
                  (gluedWienerPath p.2)| * C4 p) := by ring
      _ = M ^ 2 * ((∫ p, A4 p * |pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
              pairCov ρ ε t hr (gluedWienerPath p.1) (gluedWienerPath p.2)| * C4 p
              ∂kpzBM2Measure) +
            (∫ p, A4 p * |pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) -
              pairCov ρ ε t (torusQuotient 1 fun _ ↦ -r) (gluedWienerPath p.1)
                (gluedWienerPath p.2)| * C4 p ∂kpzBM2Measure)) := by
          rw [integral_const_mul, integral_add hpos_int hneg_int]
      _ ≤ M ^ 2 * (Real.sqrt (Real.sqrt (C₄ ^ 2)) * Real.sqrt C_cov *
              Real.sqrt (Real.sqrt C_rect) * |r| ^ (1 / 4 : ℝ) +
            Real.sqrt (Real.sqrt (C₄ ^ 2)) * Real.sqrt C_cov *
              Real.sqrt (Real.sqrt C_rect) * |r| ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hpos_le hneg_le) (sq_nonneg _)
      _ = C_step * |r| ^ (1 / 4 : ℝ) := by dsimp only [C_step]; ring
  -- Step 2: telescope arbitrary shift `v : Fin (m + 1) → ℝ` coordinate by coordinate
  have hfull_shift : ∀ v : Fin (m + 1) → ℝ,
      ∫ z, (g (shift v z) - g z) ^ 2 ∂ν ≤
        ((m + 1 : ℕ) : ℝ) * C_step * ∑ k : Fin (m + 1), |v k| ^ (1 / 4 : ℝ) := fun v ↦ by
    let pref : Fin (m + 2) → Fin (m + 1) → ℝ := fun k j ↦
      if (j : ℕ) < (k : ℕ) then v j else 0
    have hstep_eq : ∀ (k : Fin (m + 1)) (z : Fin (m + 1) → ℝ × UnitAddTorus (Fin 1)),
        shift (pref k.succ) z = shift1 k (v k) (shift (pref k.castSucc) z) := fun k z ↦ by
      funext j
      dsimp only [shift, shift1, pref]
      ext1
      · rfl
      · by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, Fin.val_succ, lt_add_iff_pos_right, zero_lt_one,
            Fin.val_castSucc, lt_self_iff_false]
          have h0 : (torusQuotient 1 fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := torusQuotient_zero 1
          rw [h0, sub_zero]
        · have hiff : (j : ℕ) < (k : ℕ) + 1 ↔ (j : ℕ) < (k : ℕ) := by
            have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
            omega
          simp only [hjk, ↓reduceIte, Fin.val_succ, Fin.val_castSucc, hiff]
    have htel : ∀ z, g (shift v z) - g z =
        ∑ k : Fin (m + 1), (g (shift (pref k.succ) z) - g (shift (pref k.castSucc) z)) :=
      fun z ↦ by
        have hsum_tel : ∀ (n : ℕ) (F : Fin (n + 1) → ℝ),
            ∑ k : Fin n, (F k.succ - F k.castSucc) = F (Fin.last n) - F 0 := fun n ↦ by
          induction n with
          | zero => intro F; simp
          | succ n ih =>
            intro F
            rw [Fin.sum_univ_castSucc]
            simp_rw [← Fin.castSucc_succ]
            rw [ih (fun j ↦ F j.castSucc), Fin.succ_last, Fin.castSucc_zero]
            ring
        rw [hsum_tel (m + 1) (fun k : Fin (m + 2) ↦ g (shift (pref k) z))]
        have hlast : shift (pref (Fin.last (m + 1))) z = shift v z := by
          funext j; dsimp only [shift, pref]; simp [j.isLt]
        have hzero : shift (pref 0) z = z := by
          funext j; dsimp only [shift, pref]
          have h0 : (torusQuotient 1 fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := torusQuotient_zero 1
          simp [h0]
        rw [hlast, hzero]
    have hterm_int : ∀ k : Fin (m + 1),
        Integrable (fun z ↦ (g (shift (pref k.succ) z) - g (shift (pref k.castSucc) z)) ^ 2) ν :=
      fun k ↦ by
        have h1 : MemLp (fun z ↦ g (shift (pref k.succ) z)) 2 ν :=
          hg_lp.comp_measurePreserving (measurePreserving_spatialShift (m + 1) (pref k.succ))
        have h2 : MemLp (fun z ↦ g (shift (pref k.castSucc) z)) 2 ν :=
          hg_lp.comp_measurePreserving (measurePreserving_spatialShift (m + 1) (pref k.castSucc))
        exact (h1.sub h2).integrable_sq
    have hpt_sq : ∀ z, (g (shift v z) - g z) ^ 2 ≤
        ((m + 1 : ℕ) : ℝ) * ∑ k : Fin (m + 1),
          (g (shift (pref k.succ) z) - g (shift (pref k.castSucc) z)) ^ 2 := fun z ↦ by
      rw [htel z]
      let a : Fin (m + 1) → ℝ := fun k ↦
        g (shift (pref k.succ) z) - g (shift (pref k.castSucc) z)
      have h0 : 0 ≤ ∑ j : Fin (m + 1), ∑ k : Fin (m + 1), (a j - a k) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ j : Fin (m + 1), ∑ k : Fin (m + 1), (a j - a k) ^ 2 =
          2 * (((m + 1 : ℕ) : ℝ) * (∑ k : Fin (m + 1), a k ^ 2) -
            (∑ k : Fin (m + 1), a k) ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
          ← Finset.mul_sum]
        ring
      change (∑ k : Fin (m + 1), a k) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * ∑ k : Fin (m + 1), a k ^ 2
      linarith
    calc ∫ z, (g (shift v z) - g z) ^ 2 ∂ν
        ≤ ∫ z, ((m + 1 : ℕ) : ℝ) * ∑ k : Fin (m + 1),
            (g (shift (pref k.succ) z) - g (shift (pref k.castSucc) z)) ^ 2 ∂ν :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
            ((integrable_finsetSum _ fun k _ ↦ hterm_int k).const_mul _) (.of_forall hpt_sq)
      _ = ((m + 1 : ℕ) : ℝ) * ∑ k : Fin (m + 1),
            ∫ z, (g (shift (pref k.succ) z) - g (shift (pref k.castSucc) z)) ^ 2 ∂ν := by
          rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hterm_int k]
      _ = ((m + 1 : ℕ) : ℝ) * ∑ k : Fin (m + 1),
            ∫ z, (g (shift1 k (v k) z) - g z) ^ 2 ∂ν := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [hstep_eq k]
          exact integral_spatialShift (m + 1) (pref k.castSucc)
            (fun z ↦ (g (shift1 k (v k) z) - g z) ^ 2)
      _ ≤ ((m + 1 : ℕ) : ℝ) * ∑ k : Fin (m + 1), (C_step * |v k| ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hsingle k (v k)) (by positivity)
      _ = ((m + 1 : ℕ) : ℝ) * C_step * ∑ k : Fin (m + 1), |v k| ^ (1 / 4 : ℝ) := by
          rw [← Finset.mul_sum]; ring
  -- Step 3: integrate over `v` with respect to `gaussianReal 0 (2 * δ).toNNReal`
  let μG : Measure ℝ := gaussianReal 0 (2 * δ).toNNReal
  let μPi : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ μG
  obtain ⟨_, hΨ_int, hsm_le⟩ :=
    memLp_smoothSp_and_integral_sub_sq_le δ (m + 1) hg_c.measurable hg_lp
  obtain ⟨hq_int, hq_le⟩ := integral_abs_rpow_quarter_gaussianReal_le hδ.le
  have hev_int : ∀ k : Fin (m + 1), Integrable (fun v : Fin (m + 1) → ℝ ↦
      |v k| ^ (1 / 4 : ℝ)) μPi := fun k ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin (m + 1) ↦ μG) k)
      |>.integrable_comp_of_integrable hq_int
  calc ∫ z, (smoothSp δ (m + 1) g z - g z) ^ 2 ∂ν
      ≤ ∫ v, (∫ z, (g (shift v z) - g z) ^ 2 ∂ν) ∂μPi := hsm_le
    _ ≤ ∫ v, ((m + 1 : ℕ) : ℝ) * C_step * ∑ k : Fin (m + 1), |v k| ^ (1 / 4 : ℝ) ∂μPi :=
        integral_mono hΨ_int ((integrable_finsetSum _ fun k _ ↦ hev_int k).const_mul _)
          hfull_shift
    _ = ((m + 1 : ℕ) : ℝ) * C_step * ∑ k : Fin (m + 1),
          ∫ v, |v k| ^ (1 / 4 : ℝ) ∂μPi := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hev_int k]
    _ = ((m + 1 : ℕ) : ℝ) * C_step * ∑ _k : Fin (m + 1),
          ∫ r : ℝ, |r| ^ (1 / 4 : ℝ) ∂μG := by
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact integral_eval_pi_const μG k hq_int.aestronglyMeasurable
    _ ≤ ((m + 1 : ℕ) : ℝ) * C_step * ∑ _k : Fin (m + 1), (2 * δ) ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hq_le) (by positivity)
    _ = K * δ ^ (1 / 8 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K]
        rw [Real.mul_rpow (by norm_num) hδ.le]
        ring

end UniformApproxSmoothing

end ProbabilityTheory.KpzColeHopf
