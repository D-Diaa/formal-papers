module

public import PaperLib.Probability.RandomMatrixUniversality.AiryFredholmCore
public import PaperLib.Probability.RandomMatrixUniversality.AiryGoeDet
public import PaperLib.Probability.RandomMatrixUniversality.FredholmDyadic
public import PaperLib.Probability.RandomMatrixUniversality.AiryGoeIdentities
public import PaperLib.Probability.RandomMatrixUniversality.AiryHankelIter

/-!
# GOE Airy Fredholm Determinant Factorization

This module establishes the Tracy–Widom / Ferrari–Spohn Fredholm factorization for large `s`:
```
goeAiryFredholmDet s =
  airyHankelCdf s * measureFredholmDet (volume.restrict (Ioi 0)) (-airyHankelShift s) *
    airyPhiZero s
```
by chaining four explicit gauge-conjugated `kernelCompSub` factorizations on `twBlockMeas₁ 0`,
inverting `I - B_s²` via `airyEvenResolvent`, and evaluating the resulting rank-2 Sylvester
determinant.
-/

open scoped BigOperators Topology
open MeasureTheory Set Filter

public section

noncomputable section

namespace ProbabilityTheory

private lemma fin2_eq (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private def mkBlock (A B C D : ℝ → ℝ → ℝ) (p q : ℝ × Fin 2) : ℝ :=
  if p.2 = 0 then (if q.2 = 0 then A p.1 q.1 else B p.1 q.1)
  else (if q.2 = 0 then C p.1 q.1 else D p.1 q.1)

private def conjBlock (K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ) (p q : ℝ × Fin 2) : ℝ :=
  goeAiryGauge p * K p q * (goeAiryGauge q)⁻¹

private def conjScalar (W : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  Real.exp (x / 4) * W x y * Real.exp (-y / 4)

private lemma measureFredholmDet_conjBlock (K : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ) :
    measureFredholmDet (twBlockMeas₁ 0) (conjBlock K) = measureFredholmDet (twBlockMeas₁ 0) K :=
  measureFredholmDet_conj (twBlockMeas₁ 0) (fun p ↦ (goeAiryGauge_pos p).ne') K

private lemma conjBlock_kernelCompSub (A B : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ) (p q : ℝ × Fin 2) :
    kernelCompSub (twBlockMeas₁ 0) (conjBlock A) (conjBlock B) p q =
      conjBlock (kernelCompSub (twBlockMeas₁ 0) A B) p q := by
  dsimp only [conjBlock]
  rw [kernelCompSub_def, kernelCompSub_def, kernelMul_def, kernelMul_def]
  have hrw : (fun r ↦ conjBlock A p r * conjBlock B r q) =
      fun r ↦ goeAiryGauge p * (A p r * B r q) * (goeAiryGauge q)⁻¹ := funext fun r ↦ by
    dsimp only [conjBlock]
    have hne := (goeAiryGauge_pos r).ne'
    calc (goeAiryGauge p * A p r * (goeAiryGauge r)⁻¹) *
          (goeAiryGauge r * B r q * (goeAiryGauge q)⁻¹)
        = goeAiryGauge p * A p r * ((goeAiryGauge r)⁻¹ * goeAiryGauge r) * B r q *
            (goeAiryGauge q)⁻¹ := by ring
      _ = _ := by rw [inv_mul_cancel₀ hne]; ring
  rw [hrw, integral_mul_const, integral_const_mul]; dsimp only [conjBlock]; ring

private lemma measureFredholmDet_conjScalar (W : ℝ → ℝ → ℝ) :
    measureFredholmDet (volume.restrict (Ioi (0 : ℝ))) (conjScalar W) =
      measureFredholmDet (volume.restrict (Ioi (0 : ℝ))) W := by
  have hfun : conjScalar W = fun x y ↦ Real.exp (x / 4) * W x y * (Real.exp (y / 4))⁻¹ :=
    funext fun x ↦ funext fun y ↦ by rw [conjScalar, ← Real.exp_neg, neg_div]
  rw [hfun]
  exact measureFredholmDet_conj (volume.restrict (Ioi (0 : ℝ))) (fun x ↦ (Real.exp_pos _).ne') W

private lemma conjScalar_kernelCompSub (A B : ℝ → ℝ → ℝ) (x y : ℝ) :
    kernelCompSub (volume.restrict (Ioi (0 : ℝ))) (conjScalar A) (conjScalar B) x y =
      conjScalar (kernelCompSub (volume.restrict (Ioi (0 : ℝ))) A B) x y := by
  dsimp only [conjScalar]
  rw [kernelCompSub_def, kernelCompSub_def, kernelMul_def, kernelMul_def]
  have hrw : (fun z : ℝ ↦ conjScalar A x z * conjScalar B z y) =
      fun z ↦ Real.exp (x / 4) * (A x z * B z y) * Real.exp (-y / 4) := funext fun z ↦ by
    dsimp only [conjScalar]
    have hex : Real.exp (-z / 4) * Real.exp (z / 4) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    calc (Real.exp (x / 4) * A x z * Real.exp (-z / 4)) *
          (Real.exp (z / 4) * B z y * Real.exp (-y / 4))
        = Real.exp (x / 4) * A x z * (Real.exp (-z / 4) * Real.exp (z / 4)) * B z y *
            Real.exp (-y / 4) := by ring
      _ = _ := by rw [hex]; ring
  rw [hrw, integral_mul_const, integral_const_mul]; dsimp only [conjScalar]; ring

private lemma conjBlock_bound_mkBlock {A B C D : ℝ → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h00 : ∀ x > 0, ∀ y > 0, |A x y| ≤ M * Real.exp (-2 * x))
    (h01 : ∀ x > 0, ∀ y > 0, |B x y| ≤ M * Real.exp (-2 * x) * Real.exp (-2 * y))
    (h10 : ∀ x > 0, ∀ y > 0, |C x y| ≤ M)
    (h11 : ∀ x > 0, ∀ y > 0, |D x y| ≤ M * Real.exp (-2 * y)) :
    ∀ p q : ℝ × Fin 2, 0 < p.1 → 0 < q.1 →
      |conjBlock (mkBlock A B C D) p q| ≤
        M * Real.exp (-(1 / 4) * p.1) * Real.exp (-(1 / 4) * q.1) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ hx hy
  rw [conjBlock, abs_mul, abs_mul, abs_of_pos (goeAiryGauge_pos _),
    abs_of_pos (inv_pos.mpr (goeAiryGauge_pos _))]
  have e_pos : ∀ t > 0, Real.exp (t / 4) * Real.exp (-2 * t) ≤ Real.exp (-(1 / 4) * t) :=
    fun t ht ↦ by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have e_neg : ∀ t : ℝ, (Real.exp (t / 4))⁻¹ = Real.exp (-(1 / 4) * t) := fun t ↦ by
    rw [← Real.exp_neg]; congr 1; ring
  have e_inv : ∀ t : ℝ, (Real.exp (-t / 4))⁻¹ = Real.exp (t / 4) := fun t ↦ by
    rw [← Real.exp_neg]; congr 1; ring
  rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl
  · rw [goeAiryGauge_def, goeAiryGauge_def]; simp only [mkBlock, e_neg]
    calc Real.exp (x / 4) * |A x y| * Real.exp (-(1 / 4) * y)
        ≤ Real.exp (x / 4) * (M * Real.exp (-2 * x)) * Real.exp (-(1 / 4) * y) := by
          gcongr; exact h00 x hx y hy
      _ = M * (Real.exp (x / 4) * Real.exp (-2 * x)) * Real.exp (-(1 / 4) * y) := by ring
      _ ≤ M * Real.exp (-(1 / 4) * x) * Real.exp (-(1 / 4) * y) := by gcongr; exact e_pos x hx
  · rw [goeAiryGauge_def, goeAiryGauge_def]; simp only [mkBlock, e_inv, one_ne_zero, ↓reduceIte]
    calc Real.exp (x / 4) * |B x y| * Real.exp (y / 4)
        ≤ Real.exp (x / 4) * (M * Real.exp (-2 * x) * Real.exp (-2 * y)) * Real.exp (y / 4) := by
          gcongr; exact h01 x hx y hy
      _ = M * (Real.exp (x / 4) * Real.exp (-2 * x)) * (Real.exp (y / 4) * Real.exp (-2 * y)) := by
          ring
      _ ≤ M * Real.exp (-(1 / 4) * x) * Real.exp (-(1 / 4) * y) := by
          gcongr
          · exact e_pos x hx
          · exact e_pos y hy
  · rw [goeAiryGauge_def, goeAiryGauge_def]; simp only [mkBlock, e_neg, one_ne_zero, ↓reduceIte]
    rw [show Real.exp (-x / 4) = Real.exp (-(1 / 4) * x) by congr 1; ring]
    calc Real.exp (-(1 / 4) * x) * |C x y| * Real.exp (-(1 / 4) * y)
        ≤ Real.exp (-(1 / 4) * x) * M * Real.exp (-(1 / 4) * y) := by gcongr; exact h10 x hx y hy
      _ = _ := by ring
  · rw [goeAiryGauge_def, goeAiryGauge_def]; simp only [mkBlock, e_inv, one_ne_zero, ↓reduceIte]
    rw [show Real.exp (-x / 4) = Real.exp (-(1 / 4) * x) by congr 1; ring]
    calc Real.exp (-(1 / 4) * x) * |D x y| * Real.exp (y / 4)
        ≤ Real.exp (-(1 / 4) * x) * (M * Real.exp (-2 * y)) * Real.exp (y / 4) := by
          gcongr; exact h11 x hx y hy
      _ = M * Real.exp (-(1 / 4) * x) * (Real.exp (y / 4) * Real.exp (-2 * y)) := by ring
      _ ≤ M * Real.exp (-(1 / 4) * x) * Real.exp (-(1 / 4) * y) := by gcongr; exact e_pos y hy

private lemma tendsto_conjBlock_mkBlock {A B C D : ℝ → ℝ → ℝ}
    (hA : ∀ x > 0, ∀ y > 0,
      Tendsto (fun n ↦ A (twDyadicR n x) (twDyadicR n y)) atTop (𝓝 (A x y)))
    (hB : ∀ x > 0, ∀ y > 0,
      Tendsto (fun n ↦ B (twDyadicR n x) (twDyadicR n y)) atTop (𝓝 (B x y)))
    (hC : ∀ x > 0, ∀ y > 0,
      Tendsto (fun n ↦ C (twDyadicR n x) (twDyadicR n y)) atTop (𝓝 (C x y)))
    (hD : ∀ x > 0, ∀ y > 0,
      Tendsto (fun n ↦ D (twDyadicR n x) (twDyadicR n y)) atTop (𝓝 (D x y))) :
    ∀ a b : Fin 2, ∀ x > 0, ∀ y > 0,
      Tendsto (fun n ↦ conjBlock (mkBlock A B C D) (twDyadicR n x, a) (twDyadicR n y, b))
        atTop (𝓝 (conjBlock (mkBlock A B C D) (x, a) (y, b))) := by
  intro a b x hx y hy
  have hg : ∀ c : Fin 2, Continuous fun t : ℝ ↦ goeAiryGauge (t, c) := fun c ↦ by
    rcases fin2_eq c with rfl | rfl
    · exact (show (fun t : ℝ ↦ goeAiryGauge (t, 0)) = fun t ↦ Real.exp (t / 4) from
        funext fun t ↦ by rw [goeAiryGauge_def]) ▸
        Real.continuous_exp.comp (continuous_id.div_const 4)
    · exact (show (fun t : ℝ ↦ goeAiryGauge (t, 1)) = fun t ↦ Real.exp (-t / 4) from
        funext fun t ↦ by rw [goeAiryGauge_def]) ▸
        Real.continuous_exp.comp (continuous_id.neg.div_const 4)
  have hmid : Tendsto (fun n ↦ mkBlock A B C D (twDyadicR n x, a) (twDyadicR n y, b)) atTop
      (𝓝 (mkBlock A B C D (x, a) (y, b))) := by
    rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl
    · simpa [mkBlock] using hA x hx y hy
    · simpa [mkBlock] using hB x hx y hy
    · simpa [mkBlock] using hC x hx y hy
    · simpa [mkBlock] using hD x hx y hy
  exact (((hg a).continuousAt.tendsto.comp (tendsto_dyadicRight hx)).mul hmid).mul
    (((hg b).continuousAt.tendsto.comp (tendsto_dyadicRight hy)).inv₀ (goeAiryGauge_pos _).ne')

private lemma kernelMul_blockMeasure (A B : (ℝ × Fin 2) → (ℝ × Fin 2) → ℝ) (p q : ℝ × Fin 2)
    (h0 : IntegrableOn (fun t ↦ A p (t, 0) * B (t, 0) q) (Ioi 0))
    (h1 : IntegrableOn (fun t ↦ A p (t, 1) * B (t, 1) q) (Ioi 0)) :
    kernelMul (twBlockMeas₁ 0) A B p q =
      (∫ t in Ioi (0 : ℝ), A p (t, 0) * B (t, 0) q) +
        ∫ t in Ioi (0 : ℝ), A p (t, 1) * B (t, 1) q := by
  rw [kernelMul_def, twBlockMeas_def₁]
  have hint : Integrable (fun r : ℝ × Fin 2 ↦ A p r * B r q)
      ((volume.restrict (Ioi (0 : ℝ))).prod Measure.count) := by
    rw [integrable_prod_iff' (by
      have hf : (fun r : ℝ × Fin 2 ↦ A p r * B r q) = fun r ↦
          if r.2 = 0 then A p (r.1, 0) * B (r.1, 0) q else A p (r.1, 1) * B (r.1, 1) q :=
        funext fun ⟨_, a⟩ ↦ by rcases fin2_eq a with rfl | rfl <;> simp
      rw [hf]
      have hset : MeasurableSet {r : ℝ × Fin 2 | r.2 = 0} :=
        measurableSet_eq_fun measurable_snd measurable_const
      exact (h0.aestronglyMeasurable.comp_fst (ν := Measure.count)).restrict.piecewise
        hset.nullMeasurableSet
        (h1.aestronglyMeasurable.comp_fst (ν := Measure.count)).restrict)]
    refine ⟨Eventually.of_forall fun a ↦ by
      rcases fin2_eq a with rfl | rfl
      · exact h0
      · exact h1, Integrable.of_finite⟩
  rw [integral_prod_symm _ hint, integral_fintype (μ := Measure.count) Integrable.of_finite,
    Fin.sum_univ_two]
  simp

private lemma integrableOn_exp2 (f : ℝ → ℝ) {C : ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hbd : ∀ u > 0, |f u| ≤ C * Real.exp (-2 * u)) : IntegrableOn f (Ioi (0 : ℝ)) :=
  ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul C).mono' hm
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
      rw [Real.norm_eq_abs]; exact hbd u hu.out)

private lemma abs_integral_exp (f : ℝ → ℝ) {C a : ℝ} (ha : 0 < a)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hbd : ∀ u > 0, |f u| ≤ C * Real.exp (-a * u)) :
    |∫ u in Ioi (0 : ℝ), f u| ≤ C / a := by
  have hint : IntegrableOn f (Ioi (0 : ℝ)) :=
    ((integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0).const_mul C).mono' hm
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
        rw [Real.norm_eq_abs]; exact hbd u hu.out)
  have h1 : |∫ u in Ioi (0 : ℝ), f u| ≤ ∫ u in Ioi (0 : ℝ), |f u| := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) f
  have h2 : ∫ u in Ioi (0 : ℝ), |f u| ≤ ∫ u in Ioi (0 : ℝ), C * Real.exp (-a * u) :=
    setIntegral_mono_on hint.abs
      ((integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0).const_mul C)
      measurableSet_Ioi fun u hu ↦ hbd u hu.out
  calc |∫ u in Ioi (0 : ℝ), f u| ≤ ∫ u in Ioi (0 : ℝ), C * Real.exp (-a * u) := h1.trans h2
    _ = C / a := by
        rw [integral_const_mul, integral_exp_mul_Ioi (a := -a) (by linarith) 0]
        simp [div_eq_mul_inv, mul_comm]

private lemma tendsto_cont2_dyadic {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun n ↦ F (twDyadicR n x) (twDyadicR n y)) atTop (𝓝 (F x y)) :=
  hF.continuousAt.tendsto.comp ((tendsto_dyadicRight hx).prodMk_nhds (tendsto_dyadicRight hy))

private lemma rank2_sylvester_cancel (c q : ℝ) (hc : 1 - c ≠ 0) :
    let d := 2 * (1 - c)
    let M11 := ((1 - c + c ^ 2) * q - c * (2 * c - q)) / d
    let M12 := (-c * q + (2 * c - q)) / d
    let M21 := ((1 - c + c ^ 2) * (2 * c - q) - c * (q - 2 * c + 2 * c ^ 2)) / d
    let M22 := (-c * (2 * c - q) + (q - 2 * c + 2 * c ^ 2)) / d
    (1 - c) * ((1 - M11) * (1 - M22) - M12 * M21) = 1 - q := by
  dsimp only; field_simp [hc]; ring

private lemma goeAiry_det_K_and_R {C₀ s : ℝ} (hC₀ : 0 < C₀)
    (hAi1 : ∀ t : ℝ, |Real.airyAi t| ≤ C₀ * Real.exp (-t)) (hr2 : C₀ * Real.exp (-s) ≤ 1 / 2) :
    let μ := volume.restrict (Ioi (0 : ℝ))
    let K_s := kernelPow μ (airyHankelShift s) 1
    measureFredholmDet μ K_s =
      airyHankelCdf s * measureFredholmDet μ (fun x y ↦ -airyHankelShift s x y) ∧
    measureFredholmDet μ (conjScalar (airyEvenResolvent s)) * measureFredholmDet μ K_s = 1 := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  obtain ⟨hR_ct, hR_bd⟩ := airyEvenResolvent_bound_and_cont (s := s) hC₀ hAi1 hr2
  obtain ⟨hK_ct, hK_bd⟩ := kernelPow_airyHankel_bound (s := s) hC₀ hAi1 1
  refine ⟨?_, ?_⟩
  · have hK_comp : kernelCompSub μ (airyHankelShift s) (fun x y ↦ -airyHankelShift s x y) =
        kernelPow μ (airyHankelShift s) 1 := funext fun x ↦ funext fun y ↦ by
      rw [kernelCompSub_def, kernelMul_def]
      have hneg : ∫ z in Ioi (0 : ℝ), airyHankelShift s x z * (-airyHankelShift s z y) =
          -kernelPow μ (airyHankelShift s) 1 x y := by
        simp_rw [mul_neg, integral_neg]; congr 1
        rw [kernelPow_succ, kernelPow_zero, kernelMul_def]
      rw [hneg]; ring
    have hB_bd : ∀ x > 0, ∀ y > 0,
        |airyHankelShift s x y| ≤ C₀ * Real.exp (-s) * Real.exp (-1 * x) * Real.exp (-1 * y) :=
      fun x _ y _ ↦ by
        rw [airyHankelShift_def, neg_one_mul, neg_one_mul]
        exact (hAi1 _).trans_eq (by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring)
    have hB_lim : ∀ x > 0, ∀ y > 0,
        Tendsto (fun n ↦ airyHankelShift s (twDyadicR n x) (twDyadicR n y)) atTop
          (𝓝 (airyHankelShift s x y)) := fun x hx y hy ↦ by
      simp_rw [airyHankelShift_def]
      exact Real.continuous_airyAi.continuousAt.tendsto.comp
        (((tendsto_dyadicRight hx).add (tendsto_dyadicRight hy)).add tendsto_const_nhds)
    have hmult := measureFredholmDet_kernelCompSub_Ioi
      (A := airyHankelShift s) (B := fun x y ↦ -airyHankelShift s x y)
      (C := C₀ * Real.exp (-s)) (α := 1) (by positivity) zero_lt_one
      hB_bd (fun x hx y hy ↦ by rw [abs_neg]; exact hB_bd x hx y hy)
      hB_lim (fun x hx y hy ↦ (hB_lim x hx y hy).neg)
    rw [hK_comp] at hmult
    have hcdf : measureFredholmDet μ (airyHankelShift s) = airyHankelCdf s := by
      rw [airyHankelCdf_eq_measureFredholmDet]
      exact measureFredholmDet_congr_ae_Ioi fun x _ y _ ↦ airyHankelShift_def s x y
    rw [hcdf] at hmult; exact hmult
  · have hzero : kernelCompSub μ (conjScalar (airyEvenResolvent s))
        (conjScalar (kernelPow μ (airyHankelShift s) 1)) = fun _ _ ↦ 0 :=
      funext fun x ↦ funext fun y ↦ by
        rw [conjScalar_kernelCompSub, conjScalar,
          kernelCompSub_airyEvenResolvent_K hC₀ hAi1 hr2 x y]
        ring
    let MR : ℝ := 2 * (C₀ * Real.exp (-s)) ^ 2
    have hconj_bd : ∀ (F : ℝ → ℝ → ℝ),
        (∀ x y, |F x y| ≤ MR * Real.exp (-x) * Real.exp (-y)) →
        ∀ x > 0, ∀ y > 0,
          |conjScalar F x y| ≤ MR * Real.exp (-(1 / 4) * x) * Real.exp (-(1 / 4) * y) :=
      fun F hF x hx y hy ↦ by
        rw [conjScalar, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have he1 : Real.exp (x / 4) * Real.exp (-x) ≤ Real.exp (-(1 / 4) * x) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have he2 : Real.exp (-y) * Real.exp (-y / 4) ≤ Real.exp (-(1 / 4) * y) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        calc Real.exp (x / 4) * |F x y| * Real.exp (-y / 4)
            ≤ Real.exp (x / 4) * (MR * Real.exp (-x) * Real.exp (-y)) * Real.exp (-y / 4) := by
              gcongr; exact hF x y
          _ = MR * (Real.exp (x / 4) * Real.exp (-x)) * (Real.exp (-y) * Real.exp (-y / 4)) := by
              ring
          _ ≤ MR * Real.exp (-(1 / 4) * x) * Real.exp (-(1 / 4) * y) := by gcongr
    have hconj_lim : ∀ (F : ℝ → ℝ → ℝ), Continuous (Function.uncurry F) →
        ∀ x > 0, ∀ y > 0, Tendsto (fun n ↦ conjScalar F (twDyadicR n x) (twDyadicR n y))
          atTop (𝓝 (conjScalar F x y)) := fun F hF x hx y hy ↦
      (((Real.continuous_exp.comp (continuous_id.div_const 4)).continuousAt.tendsto.comp
        (tendsto_dyadicRight hx)).mul (tendsto_cont2_dyadic hF hx hy)).mul
        ((Real.continuous_exp.comp (continuous_id.neg.div_const 4)).continuousAt.tendsto.comp
          (tendsto_dyadicRight hy))
    have hmult := measureFredholmDet_kernelCompSub_Ioi
      (A := conjScalar (airyEvenResolvent s)) (B := conjScalar (kernelPow μ (airyHankelShift s) 1))
      (C := MR) (α := 1 / 4) (by positivity) (by norm_num) (hconj_bd _ hR_bd)
      (hconj_bd _ fun x y ↦ (hK_bd x y).trans (by
        rw [show (1 + 1 : ℕ) = 2 by rfl]
        have hnn : 0 ≤ (C₀ * Real.exp (-s)) ^ 2 * Real.exp (-x) * Real.exp (-y) := by positivity
        dsimp only [MR]; linarith))
      (hconj_lim _ hR_ct) (hconj_lim _ hK_ct)
    rw [hzero, measureFredholmDet_conjScalar (kernelPow μ (airyHankelShift s) 1)] at hmult
    have hdet0 : measureFredholmDet μ (fun _ _ ↦ (0 : ℝ)) = 1 := by
      rw [measureFredholmDet_def, tsum_eq_single 0]
      · rw [measureFredholmTerm_zero]; norm_num
      · intro k hk; rw [measureFredholmTerm_def]
        rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨m, rfl⟩
        have hzero_det : ∀ x : Fin (m + 1) → ℝ,
            (Matrix.of fun _ _ : Fin (m + 1) ↦ (0 : ℝ)).det = 0 :=
          fun _ ↦ Matrix.det_eq_zero_of_row_eq_zero 0 fun _ ↦ rfl
        have hzero_fun : (fun x : Fin (m + 1) → ℝ ↦
            (Matrix.of fun i j : Fin (m + 1) ↦ (fun _ _ : ℝ ↦ (0 : ℝ)) (x i) (x j)).det) =
            fun _ ↦ 0 := funext hzero_det
        rw [hzero_fun, integral_zero, mul_zero]
    rw [hdet0] at hmult; exact hmult.symm

private lemma goeAiry_block_reduction {C₀ s : ℝ} (hC₀ : 0 < C₀) (hs0 : 0 ≤ s)
    (hAi1 : ∀ t : ℝ, |Real.airyAi t| ≤ C₀ * Real.exp (-t))
    (hAi2 : ∀ t : ℝ, |Real.airyAi t| ≤ C₀ * Real.exp (-2 * t))
    (hdAi2 : ∀ t : ℝ, |deriv Real.airyAi t| ≤ C₀ * Real.exp (-2 * t))
    (hr : C₀ * Real.exp (-s) ≤ 1 / 4) :
    let c : ℝ := (1 / 2 : ℝ) * ∫ t in Ioi s, Real.airyAi t
    let D1 : ℝ → ℝ := fun x ↦ ∫ y in Ioi (0 : ℝ), goeAiryD (x + s) (y + s)
    let g : ℝ → ℝ := fun y ↦
      goeAiryISmooth s (y + s) + (1 / 2 : ℝ) * ∫ t in Ioi (y + s), Real.airyAi t
    let W : ℝ → ℝ → ℝ := fun x y ↦ goeAiryS (x + s) (y + s) + (1 / (2 * (1 - c))) * D1 x * g y
    goeAiryFredholmDet s =
      measureFredholmDet (volume.restrict (Ioi (0 : ℝ))) (conjScalar W) * (1 - c) ∧
    (∀ x ≥ 0, ∀ y ≥ 0, |W x y| ≤ 3 * (C₀ ^ 2 + C₀) * Real.exp (-2 * x)) ∧
    Continuous (Function.uncurry W) ∧ |c| ≤ 1 / 8 := by
  obtain ⟨hS_ct, hD_ct, hI_ct⟩ := continuous_goeAiry_components
  have hpsi_ct : Continuous fun a : ℝ ↦ ∫ t in Ioi a, Real.airyAi t :=
    continuous_iff_continuousAt.mpr fun a ↦ (hasDerivAt_airyPsi a).continuousAt
  let μ := volume.restrict (Ioi (0 : ℝ))
  let ψ : ℝ → ℝ := fun x ↦ ∫ t in Ioi (x + s), Real.airyAi t
  let c : ℝ := (1 / 2 : ℝ) * ∫ t in Ioi s, Real.airyAi t
  let h : ℝ → ℝ := fun y ↦ goeAiryS (y + s) s + (1 / 2 : ℝ) * Real.airyAi (y + s)
  let g : ℝ → ℝ := fun y ↦ goeAiryISmooth s (y + s) + (1 / 2 : ℝ) * ψ y
  let D1 : ℝ → ℝ := fun x ↦ ∫ y in Ioi (0 : ℝ), goeAiryD (x + s) (y + s)
  let W : ℝ → ℝ → ℝ := fun x y ↦ goeAiryS (x + s) (y + s) + (1 / (2 * (1 - c))) * D1 x * g y
  have hψ_bd : ∀ x ≥ 0, |ψ x| ≤ C₀ * Real.exp (-s) * Real.exp (-2 * x) := fun x _ ↦ by
    have h1 := abs_integral_exp (fun w ↦ Real.airyAi (w + (x + s))) (by norm_num : (0 : ℝ) < 2)
      (Real.continuous_airyAi.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (C := C₀ * Real.exp (-2 * (x + s))) fun w _ ↦ (hAi2 (w + (x + s))).trans_eq (by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    have hsh : ∫ w in Ioi (0 : ℝ), Real.airyAi (w + (x + s)) = ψ x := by
      have hm := (measurePreserving_add_right (volume : Measure ℝ) (x + s)).setIntegral_preimage_emb
        (measurableEmbedding_addRight (x + s)) Real.airyAi (Ioi (x + s))
      have hp : (fun w : ℝ ↦ w + (x + s)) ⁻¹' Ioi (x + s) = Ioi (0 : ℝ) := by ext w; simp
      rw [hp] at hm; exact hm
    rw [hsh] at h1
    have he : Real.exp (-2 * (x + s)) ≤ Real.exp (-s) * Real.exp (-2 * x) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hnn : 0 ≤ C₀ * Real.exp (-2 * (x + s)) := by positivity
    calc |ψ x| ≤ C₀ * Real.exp (-2 * (x + s)) / 2 := h1
      _ ≤ C₀ * Real.exp (-2 * (x + s)) := by linarith
      _ ≤ C₀ * (Real.exp (-s) * Real.exp (-2 * x)) := by gcongr
      _ = _ := by ring
  have hc_abs : |c| ≤ 1 / 8 := by
    have h0 := hψ_bd 0 le_rfl; simp only [mul_zero, Real.exp_zero, mul_one] at h0
    dsimp only [c]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [show ψ 0 = ∫ t in Ioi s, Real.airyAi t by simp [ψ]] at h0; linarith
  have h1c_ge : 1 / 2 ≤ 1 - c := by linarith [(abs_le.mp hc_abs).2]
  have h1c_ne : 1 - c ≠ 0 := by linarith
  have hK_bd2 : ∀ x ≥ 0, ∀ y ≥ 0,
      |(airyKernel ((x + s : ℝ) : ℂ) ((y + s : ℝ) : ℂ)).re| ≤
        C₀ ^ 2 * Real.exp (-2 * x) * Real.exp (-2 * y) := fun x _ y _ ↦ by
    rw [tw_re_aiKer_eq_int_Ioi₁]
    have h1 := abs_integral_exp (fun w ↦ Real.airyAi (x + s + w) * Real.airyAi (y + s + w))
      (by norm_num : (0 : ℝ) < 4)
      ((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
        (Real.continuous_airyAi.comp (continuous_const.add continuous_id))).aestronglyMeasurable
      (C := C₀ ^ 2 * Real.exp (-2 * (x + s) - 2 * (y + s))) fun w _ ↦ by
        rw [abs_mul]
        have hex : Real.exp (-2 * (x + s + w)) * Real.exp (-2 * (y + s + w)) =
            Real.exp (-2 * (x + s) - 2 * (y + s)) * Real.exp (-4 * w) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc _ ≤ (C₀ * Real.exp (-2 * (x + s + w))) * (C₀ * Real.exp (-2 * (y + s + w))) :=
              mul_le_mul (hAi2 _) (hAi2 _) (abs_nonneg _) (by positivity)
          _ = _ := by linear_combination C₀ ^ 2 * hex
    have he : Real.exp (-2 * (x + s) - 2 * (y + s)) ≤ Real.exp (-2 * x) * Real.exp (-2 * y) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hnn : 0 ≤ C₀ ^ 2 * Real.exp (-2 * (x + s) - 2 * (y + s)) := by positivity
    calc _ ≤ C₀ ^ 2 * Real.exp (-2 * (x + s) - 2 * (y + s)) / 4 := h1
      _ ≤ C₀ ^ 2 * Real.exp (-2 * (x + s) - 2 * (y + s)) := by linarith
      _ ≤ C₀ ^ 2 * (Real.exp (-2 * x) * Real.exp (-2 * y)) := by gcongr
      _ = _ := by ring
  have hD_bd2 : ∀ x ≥ 0, ∀ y ≥ 0,
      |goeAiryD (x + s) (y + s)| ≤ C₀ ^ 2 * Real.exp (-2 * x) * Real.exp (-2 * y) :=
    fun x _ y _ ↦ by
      have hcd : Continuous (deriv Real.airyAi) := by
        have hre : deriv Real.airyAi = fun t : ℝ ↦ (deriv TauCeti.airyAi (t : ℂ)).re :=
          funext fun t ↦ by
            have hc := congrArg Complex.re (TauCeti.deriv_airyAi_ofReal t)
            rw [Complex.ofReal_re] at hc; exact hc.symm
        rw [hre]
        have hd : Differentiable ℂ (deriv TauCeti.airyAi) := fun z ↦
          ((TauCeti.differentiable_airyAi.differentiableOn.analyticOnNhd isOpen_univ).deriv z
            (Set.mem_univ z)).differentiableAt
        exact Complex.continuous_re.comp (hd.continuous.comp Complex.continuous_ofReal)
      rw [goeAiryD_def, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1 := abs_integral_exp
        (fun w ↦ deriv Real.airyAi (x + s + w) * Real.airyAi (y + s + w) -
          Real.airyAi (x + s + w) * deriv Real.airyAi (y + s + w))
        (by norm_num : (0 : ℝ) < 4)
        (((hcd.comp (continuous_const.add continuous_id)).mul
          (Real.continuous_airyAi.comp (continuous_const.add continuous_id))).sub
        ((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
          (hcd.comp (continuous_const.add continuous_id)))).aestronglyMeasurable
        (C := 2 * C₀ ^ 2 * Real.exp (-2 * (x + s) - 2 * (y + s))) fun w _ ↦ by
          have hex : Real.exp (-2 * (x + s + w)) * Real.exp (-2 * (y + s + w)) =
              Real.exp (-2 * (x + s) - 2 * (y + s)) * Real.exp (-4 * w) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          have t1 : |deriv Real.airyAi (x + s + w) * Real.airyAi (y + s + w)| ≤
              C₀ ^ 2 * Real.exp (-2 * (x + s) - 2 * (y + s)) * Real.exp (-4 * w) := by
            rw [abs_mul]
            calc _ ≤ (C₀ * Real.exp (-2 * (x + s + w))) * (C₀ * Real.exp (-2 * (y + s + w))) :=
                  mul_le_mul (hdAi2 _) (hAi2 _) (abs_nonneg _) (by positivity)
              _ = _ := by linear_combination C₀ ^ 2 * hex
          have t2 : |Real.airyAi (x + s + w) * deriv Real.airyAi (y + s + w)| ≤
              C₀ ^ 2 * Real.exp (-2 * (x + s) - 2 * (y + s)) * Real.exp (-4 * w) := by
            rw [abs_mul]
            calc _ ≤ (C₀ * Real.exp (-2 * (x + s + w))) * (C₀ * Real.exp (-2 * (y + s + w))) :=
                  mul_le_mul (hAi2 _) (hdAi2 _) (abs_nonneg _) (by positivity)
              _ = _ := by linear_combination C₀ ^ 2 * hex
          exact (abs_sub _ _).trans (by linarith)
      have he : Real.exp (-2 * (x + s) - 2 * (y + s)) ≤ Real.exp (-2 * x) * Real.exp (-2 * y) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hnn : 0 ≤ C₀ ^ 2 * Real.exp (-2 * (x + s) - 2 * (y + s)) := by positivity
      calc (1 / 2 : ℝ) * |∫ w in Ioi (0 : ℝ), _|
          ≤ (1 / 2 : ℝ) * (2 * C₀ ^ 2 * Real.exp (-2 * (x + s) - 2 * (y + s)) / 4) := by gcongr
        _ ≤ C₀ ^ 2 * Real.exp (-2 * (x + s) - 2 * (y + s)) := by linarith
        _ ≤ C₀ ^ 2 * (Real.exp (-2 * x) * Real.exp (-2 * y)) := by gcongr
        _ = _ := by ring
  have hu_bd2 : ∀ x ≥ 0, |Real.airyAi (x + s)| ≤ C₀ * Real.exp (-2 * x) := fun x _ ↦
    (hAi2 (x + s)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC₀.le)
  have hv_bd : ∀ y ≥ 0, |1 - ψ y| ≤ 2 := fun y hy ↦ (abs_sub _ _).trans (by
    rw [abs_one]
    have h1 : |ψ y| ≤ C₀ * Real.exp (-s) :=
      (hψ_bd y hy).trans (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by linarith)))
    linarith)
  have hS_bd2 : ∀ x ≥ 0, ∀ y ≥ 0, |goeAiryS (x + s) (y + s)| ≤ (C₀ ^ 2 + C₀) * Real.exp (-2 * x) :=
    fun x hx y hy ↦ by
      rw [goeAiryS_def]
      have h1 : |(airyKernel ((x + s : ℝ) : ℂ) ((y + s : ℝ) : ℂ)).re| ≤
          C₀ ^ 2 * Real.exp (-2 * x) :=
        (hK_bd2 x hx y hy).trans (mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (by linarith)))
      have h2 : |(1 / 2 : ℝ) * Real.airyAi (x + s) * (1 - ψ y)| ≤ C₀ * Real.exp (-2 * x) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have := mul_le_mul (mul_le_mul_of_nonneg_left (hu_bd2 x hx) (by norm_num : (0 : ℝ) ≤ 1 / 2))
          (hv_bd y hy) (abs_nonneg _) (by positivity)
        linarith
      exact (abs_add_le _ _).trans (by linarith)
  have hh_bd2 : ∀ y ≥ 0, |h y| ≤ (C₀ ^ 2 + 2 * C₀) * Real.exp (-2 * y) := fun y hy ↦
    (abs_add_le _ _).trans (by
      have h1 := hS_bd2 y hy 0 le_rfl; rw [zero_add] at h1
      have h2 : |(1 / 2 : ℝ) * Real.airyAi (y + s)| ≤ C₀ * Real.exp (-2 * y) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hnn : 0 ≤ C₀ * Real.exp (-2 * y) := by positivity
        linarith [hu_bd2 y hy]
      linarith)
  have hD1_bd2 : ∀ x ≥ 0, |D1 x| ≤ (C₀ ^ 2 + C₀) * Real.exp (-2 * x) := fun x hx ↦ by
    have heq := integral_goeAiryD_one s x; change D1 x = _ at heq; rw [heq]
    have h1 := hK_bd2 x hx 0 le_rfl; simp only [zero_add, mul_zero, Real.exp_zero, mul_one] at h1
    have h2 : |c * Real.airyAi (x + s)| ≤ C₀ * Real.exp (-2 * x) := by
      rw [abs_mul]
      have hmul := mul_le_mul hc_abs (hu_bd2 x hx) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 8)
      have hnn : 0 ≤ C₀ * Real.exp (-2 * x) := by positivity
      linarith
    exact (abs_sub _ _).trans (by dsimp only [c] at h2; linarith)
  have hg_bd : ∀ y ≥ 0, |g y| ≤ 2 := fun y hy ↦ by
    have heq := goeAiryG_eq_Bv_sub_cv s y; change g y = _ at heq; rw [heq]
    have h1 := abs_integral_exp
      (fun w ↦ Real.airyAi (y + w + s) * (1 - ∫ u in Ioi (w + s), Real.airyAi u))
      zero_lt_one
      ((Real.continuous_airyAi.comp ((continuous_const.add continuous_id).add continuous_const)).mul
        (continuous_const.sub (hpsi_ct.comp (continuous_id.add continuous_const)))
        ).aestronglyMeasurable (C := 2 * (C₀ * Real.exp (-s))) fun w hw ↦ by
          rw [abs_mul, neg_one_mul]
          have hA : |Real.airyAi (y + w + s)| ≤ C₀ * Real.exp (-s) * Real.exp (-w) :=
            (hAi1 _).trans (by
              rw [mul_assoc, ← Real.exp_add]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC₀.le)
          have hvw : |1 - ∫ u in Ioi (w + s), Real.airyAi u| ≤ 2 := hv_bd w hw.le
          calc _ ≤ (C₀ * Real.exp (-s) * Real.exp (-w)) * 2 :=
                mul_le_mul hA hvw (abs_nonneg _) (by positivity)
            _ = _ := by ring
    have h2 : |c * (1 - ψ y)| ≤ 1 := by
      rw [abs_mul]
      calc |c| * |1 - ψ y| ≤ (1 / 8 : ℝ) * 2 :=
            mul_le_mul hc_abs (hv_bd y hy) (abs_nonneg _) (by norm_num)
        _ ≤ 1 := by norm_num
    exact (abs_sub _ _).trans (by dsimp only [c, ψ] at h2 ⊢; linarith)
  have hI_bd : ∀ x ≥ 0, ∀ y ≥ 0, |goeAiryISmooth (x + s) (y + s)| ≤ 2 * C₀ := fun x hx y hy ↦ by
    rw [goeAiryISmooth_def, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 := abs_integral_exp
      (fun w ↦ Real.airyAi (x + s + w) * (1 - ∫ t in Ioi (y + s + w), Real.airyAi t) -
        Real.airyAi (y + s + w) * (1 - ∫ t in Ioi (x + s + w), Real.airyAi t))
      (by norm_num : (0 : ℝ) < 2)
      (((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
        (continuous_const.sub (hpsi_ct.comp (continuous_const.add continuous_id)))).sub
      ((Real.continuous_airyAi.comp (continuous_const.add continuous_id)).mul
        (continuous_const.sub (hpsi_ct.comp (continuous_const.add continuous_id))))
        ).aestronglyMeasurable (C := 4 * C₀) fun w hw ↦ (abs_sub _ _).trans (by
          have hb : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
              |Real.airyAi (a + s + w) * (1 - ∫ t in Ioi (b + s + w), Real.airyAi t)| ≤
                2 * C₀ * Real.exp (-2 * w) := fun a b ha hb ↦ by
            rw [abs_mul]
            have hA : |Real.airyAi (a + s + w)| ≤ C₀ * Real.exp (-2 * w) :=
              (hAi2 _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC₀.le)
            have hv' : |1 - ∫ t in Ioi (b + s + w), Real.airyAi t| ≤ 2 := by
              simpa [ψ, show b + w + s = b + s + w by ring] using hv_bd (b + w) (by linarith)
            calc _ ≤ (C₀ * Real.exp (-2 * w)) * 2 :=
                  mul_le_mul hA hv' (abs_nonneg _) (by positivity)
              _ = _ := by ring
          linarith [hb x y hx hy, hb y x hy hx])
    linarith
  have hW_bd2 : ∀ x ≥ 0, ∀ y ≥ 0, |W x y| ≤ 3 * (C₀ ^ 2 + C₀) * Real.exp (-2 * x) :=
    fun x hx y hy ↦ by
      dsimp only [W]
      have hinv : 1 / (2 * (1 - c)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h2 : |(1 / (2 * (1 - c))) * D1 x * g y| ≤ 2 * (C₀ ^ 2 + C₀) * Real.exp (-2 * x) := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (1 - c)))]
        calc _ ≤ 1 * ((C₀ ^ 2 + C₀) * Real.exp (-2 * x)) * 2 :=
              mul_le_mul (mul_le_mul hinv (hD1_bd2 x hx) (abs_nonneg _) (by norm_num))
                (hg_bd y hy) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      exact (abs_add_le _ _).trans (by linarith [hS_bd2 x hx y hy])
  have hD1_ct : Continuous D1 := by
    have hfun : D1 = fun x ↦ (airyKernel ((x + s : ℝ) : ℂ) (s : ℂ)).re - c * Real.airyAi (x + s) :=
      funext fun x ↦ integral_goeAiryD_one s x
    have hK0_ct : Continuous fun x : ℝ ↦ (airyKernel ((x + s : ℝ) : ℂ) (s : ℂ)).re := by
      have h1 : (fun x : ℝ ↦ (airyKernel ((x + s : ℝ) : ℂ) (s : ℂ)).re) = fun x ↦
          goeAiryS (x + s) s -
            (1 / 2 : ℝ) * Real.airyAi (x + s) * (1 - ∫ u in Ioi s, Real.airyAi u) :=
        funext fun x ↦ by rw [goeAiryS_def]; ring
      rw [h1]
      exact (hS_ct.comp ((continuous_id.add continuous_const).prodMk continuous_const)).sub
        ((continuous_const.mul (Real.continuous_airyAi.comp
          (continuous_id.add continuous_const))).mul continuous_const)
    rw [hfun]
    exact hK0_ct.sub (continuous_const.mul (Real.continuous_airyAi.comp
      (continuous_id.add continuous_const)))
  have hh_ct : Continuous h :=
    (hS_ct.comp ((continuous_id.add continuous_const).prodMk continuous_const)).add
      (continuous_const.mul (Real.continuous_airyAi.comp (continuous_id.add continuous_const)))
  have hg_ct : Continuous g :=
    (hI_ct.comp (continuous_const.prodMk (continuous_id.add continuous_const))).add
      (continuous_const.mul (hpsi_ct.comp (continuous_id.add continuous_const)))
  have hW_ct : Continuous (Function.uncurry W) := by
    have hfun : Function.uncurry W = fun p : ℝ × ℝ ↦
        goeAiryS (p.1 + s) (p.2 + s) + (1 / (2 * (1 - c))) * D1 p.1 * g p.2 := funext fun _ ↦ rfl
    rw [hfun]
    exact (hS_ct.comp ((continuous_fst.add continuous_const).prodMk
      (continuous_snd.add continuous_const))).add
      ((continuous_const.mul (hD1_ct.comp continuous_fst)).mul (hg_ct.comp continuous_snd))
  have hint_h : ∫ y in Ioi (0 : ℝ), h y = 2 * c := by
    dsimp only [h, c]; rw [integral_goeAiryH s]; ring
  have hint_h_on : IntegrableOn h (Ioi (0 : ℝ)) :=
    integrableOn_exp2 h hh_ct.aestronglyMeasurable fun y hy ↦ hh_bd2 y hy.le
  let Z : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let K10 : ℝ → ℝ → ℝ := fun x y ↦ goeAiryISmooth (x + s) (y + s) - skewSign (x - y)
  let K_GOE := mkBlock (fun x y ↦ goeAiryS (x + s) (y + s)) (fun x y ↦ goeAiryD (x + s) (y + s))
    K10 (fun x y ↦ goeAiryS (y + s) (x + s))
  let L₀ := mkBlock Z Z (fun x y ↦ skewSign (x - y)) Z
  let H := mkBlock (fun x y ↦ goeAiryS (x + s) (y + s)) (fun x y ↦ goeAiryD (x + s) (y + s))
    (fun _ y ↦ (1 / 2 : ℝ) * g y) (fun _ y ↦ (1 / 2 : ℝ) * h y)
  let U₀ := mkBlock Z (fun x y ↦ -goeAiryD (x + s) (y + s) - (1 / (2 * (1 - c))) * D1 x * h y) Z Z
  let F := mkBlock W Z (fun _ y ↦ (1 / 2 : ℝ) * g y) (fun _ y ↦ (1 / 2 : ℝ) * h y)
  let F₁ := mkBlock W Z Z Z
  let F₂ := mkBlock Z Z Z (fun _ y ↦ (1 / 2 : ℝ) * h y)
  let F12 := mkBlock W Z Z (fun _ y ↦ (1 / 2 : ℝ) * h y)
  let F₃ := mkBlock Z Z (fun _ y ↦ (1 / (2 * (1 - c))) * g y) Z
  let M : ℝ := 4 * (C₀ ^ 2 + 2 * C₀ + 1) ^ 2
  have hM : 0 ≤ M := by positivity
  have hM1 : C₀ ^ 2 ≤ M := by dsimp only [M]; nlinarith
  have hM2 : C₀ ^ 2 + C₀ ≤ M := by dsimp only [M]; nlinarith
  have hM3 : 3 * (C₀ ^ 2 + C₀) ≤ M := by dsimp only [M]; nlinarith
  have hM4 : (1 / 2 : ℝ) * (C₀ ^ 2 + 2 * C₀) ≤ M := by dsimp only [M]; nlinarith
  have hM5 : C₀ ^ 2 + (C₀ ^ 2 + C₀) * (C₀ ^ 2 + 2 * C₀) ≤ M := by dsimp only [M]; nlinarith
  have hM6 : 2 * C₀ + 1 ≤ M := by dsimp only [M]; nlinarith
  have hM7 : (2 : ℝ) ≤ M := by dsimp only [M]; nlinarith
  have hZ00 : ∀ x > 0, ∀ y > 0, |Z x y| ≤ M * Real.exp (-2 * x) := fun _ _ _ _ ↦ by
    dsimp only [Z]; rw [abs_zero]; positivity
  have hZ01 : ∀ x > 0, ∀ y > 0, |Z x y| ≤ M * Real.exp (-2 * x) * Real.exp (-2 * y) :=
    fun _ _ _ _ ↦ by dsimp only [Z]; rw [abs_zero]; positivity
  have hZ10 : ∀ x > 0, ∀ y > 0, |Z x y| ≤ M := fun _ _ _ _ ↦ by
    dsimp only [Z]; rw [abs_zero]; exact hM
  have hZ11 : ∀ x > 0, ∀ y > 0, |Z x y| ≤ M * Real.exp (-2 * y) := fun _ _ _ _ ↦ by
    dsimp only [Z]; rw [abs_zero]; positivity
  have hZlim : ∀ x > 0, ∀ y > 0, Tendsto (fun n ↦ Z (twDyadicR n x) (twDyadicR n y))
      atTop (𝓝 (Z x y)) := fun _ _ _ _ ↦ tendsto_const_nhds
  -- Step 1: `kernelCompSub L₀ K_GOE = H`
  have hstep1 : goeAiryFredholmDet s = measureFredholmDet (twBlockMeas₁ 0) (conjBlock H) := by
    have hK_eq : goeAiryFredholmDet s = measureFredholmDet (twBlockMeas₁ 0) (conjBlock K_GOE) := by
      rw [goeAiryFredholmDet_eq_shift s, measureFredholmDet_conjBlock]
      refine measureFredholmDet_congr_ae_block fun ⟨x, a⟩ ⟨y, b⟩ _ _ ↦ ?_
      rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl
      · simp [K_GOE, mkBlock, goeAiryKernel2_def, blockKernel2_def]
      · simp [K_GOE, mkBlock, goeAiryKernel2_def, blockKernel2_def]
      · simp [K_GOE, K10, mkBlock, goeAiryKernel2_def, blockKernel2_def, goeAiryI_def,
          show (x + s) - (y + s) = x - y by ring]
      · simp [K_GOE, mkBlock, goeAiryKernel2_def, blockKernel2_def]
    have hcomp : ∀ p q : ℝ × Fin 2, 0 < p.1 → 0 < q.1 →
        kernelCompSub (twBlockMeas₁ 0) L₀ K_GOE p q = H p q := fun ⟨x, a⟩ ⟨y, b⟩ hx hy ↦ by
      rw [kernelCompSub_def, kernelMul_blockMeasure L₀ K_GOE (x, a) (y, b)
        (by
          rcases fin2_eq a with rfl | rfl
          · simp [L₀, mkBlock, Z]
          · refine integrableOn_exp2 (fun t ↦ L₀ (x, 1) (t, 0) * K_GOE (t, 0) (y, b))
              (C := C₀ ^ 2 + C₀) ?_ fun t ht ↦ ?_
            · have hms : Measurable fun t : ℝ ↦ skewSign (x - t) := by
                have hd : (fun u : ℝ ↦ skewSign u) = fun u ↦
                    if 0 < u then (1 / 2 : ℝ) else if u < 0 then -(1 / 2 : ℝ) else 0 :=
                  funext fun u ↦ by rw [skewSign_def]
                exact (hd ▸ Measurable.ite (measurableSet_lt measurable_const measurable_id)
                  measurable_const (Measurable.ite (measurableSet_lt measurable_id measurable_const)
                    measurable_const measurable_const)).comp (measurable_const.sub measurable_id)
              have hct : Continuous fun t : ℝ ↦ K_GOE (t, 0) (y, b) := by
                rcases fin2_eq b with rfl | rfl
                · exact (show (fun t : ℝ ↦ K_GOE (t, 0) (y, 0)) = fun t ↦ goeAiryS (t + s) (y + s)
                    from funext fun _ ↦ by simp [K_GOE, mkBlock]) ▸
                    hS_ct.comp ((continuous_id.add continuous_const).prodMk continuous_const)
                · exact (show (fun t : ℝ ↦ K_GOE (t, 0) (y, 1)) = fun t ↦ goeAiryD (t + s) (y + s)
                    from funext fun _ ↦ by simp [K_GOE, mkBlock]) ▸
                    hD_ct.comp ((continuous_id.add continuous_const).prodMk continuous_const)
              have hrw : (fun t : ℝ ↦ L₀ (x, 1) (t, 0) * K_GOE (t, 0) (y, b)) =
                  fun t ↦ skewSign (x - t) * K_GOE (t, 0) (y, b) :=
                funext fun _ ↦ by simp [L₀, mkBlock]
              rw [hrw]; exact hms.aestronglyMeasurable.mul hct.aestronglyMeasurable
            · simp only [L₀, mkBlock, one_ne_zero, ↓reduceIte]
              rw [abs_mul]
              have hsk : |skewSign (x - t)| ≤ 1 := by rw [skewSign_def]; split_ifs <;> norm_num
              have hK0 : |K_GOE (t, 0) (y, b)| ≤ (C₀ ^ 2 + C₀) * Real.exp (-2 * t) := by
                rcases fin2_eq b with rfl | rfl
                · simpa [K_GOE, mkBlock] using hS_bd2 t ht.le y hy.le
                · have h1 := hD_bd2 t ht.le y hy.le
                  have he : Real.exp (-2 * y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
                  have hle1 : C₀ ^ 2 * Real.exp (-2 * t) * Real.exp (-2 * y) ≤
                      C₀ ^ 2 * Real.exp (-2 * t) := mul_le_of_le_one_right (by positivity) he
                  have hle : C₀ ^ 2 * Real.exp (-2 * t) * Real.exp (-2 * y) ≤
                      (C₀ ^ 2 + C₀) * Real.exp (-2 * t) := by
                    nlinarith [Real.exp_pos (-2 * t), hC₀]
                  simpa [K_GOE, mkBlock] using h1.trans hle
              calc _ ≤ 1 * ((C₀ ^ 2 + C₀) * Real.exp (-2 * t)) :=
                    mul_le_mul hsk hK0 (abs_nonneg _) (by norm_num)
                _ = _ := by ring)
        (by
          have hz : (fun t : ℝ ↦ L₀ (x, a) (t, 1) * K_GOE (t, 1) (y, b)) = fun _ ↦ 0 :=
            funext fun _ ↦ by rcases fin2_eq a with rfl | rfl <;> simp [L₀, mkBlock, Z]
          rw [hz]; exact integrable_zero _ _ _)]
      rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl
      · simp [L₀, K_GOE, H, mkBlock, Z]
      · simp [L₀, K_GOE, H, mkBlock, Z]
      · simp only [L₀, K_GOE, K10, H, mkBlock, Z, one_ne_zero, ↓reduceIte, zero_mul, integral_zero,
          add_zero]
        rw [integral_skewSign_goeAiryS s hx.le]; dsimp only [g, ψ]; ring
      · simp only [L₀, K_GOE, H, mkBlock, Z, one_ne_zero, ↓reduceIte, zero_mul, integral_zero,
          add_zero]
        rw [integral_skewSign_goeAiryD s hx.le]; dsimp only [h]; ring
    have hK10_bd : ∀ x > 0, ∀ y > 0, |K10 x y| ≤ M := fun x hx y hy ↦ by
      dsimp only [K10]
      exact (abs_sub _ _).trans (by
        have : |skewSign (x - y)| ≤ 1 := by rw [skewSign_def]; split_ifs <;> norm_num
        linarith [hI_bd x hx.le y hy.le])
    have hK10_lim : ∀ x > 0, ∀ y > 0,
        Tendsto (fun n ↦ K10 (twDyadicR n x) (twDyadicR n y)) atTop (𝓝 (K10 x y)) :=
      fun x hx y hy ↦ (hI_ct.continuousAt.tendsto.comp
        (((tendsto_dyadicRight hx).add tendsto_const_nhds).prodMk_nhds
          ((tendsto_dyadicRight hy).add tendsto_const_nhds))).sub
        (tendsto_skewSign_dyadicRight hx hy)
    have hmult := measureFredholmDet_kernelCompSub_block hM (by norm_num : (0 : ℝ) < 1 / 4)
      (conjBlock_bound_mkBlock hM hZ00 hZ01
        (fun x _ y _ ↦ by
          have : |skewSign (x - y)| ≤ 1 := by rw [skewSign_def]; split_ifs <;> norm_num
          linarith) hZ11)
      (conjBlock_bound_mkBlock hM
        (fun x hx y hy ↦ (hS_bd2 x hx.le y hy.le).trans (by gcongr))
        (fun x hx y hy ↦ (hD_bd2 x hx.le y hy.le).trans (by gcongr))
        hK10_bd (fun x hx y hy ↦ (hS_bd2 y hy.le x hx.le).trans (by gcongr)))
      (tendsto_conjBlock_mkBlock hZlim hZlim (fun _ hx _ hy ↦ tendsto_skewSign_dyadicRight hx hy)
        hZlim)
      (tendsto_conjBlock_mkBlock
        (fun x hx y hy ↦ hS_ct.continuousAt.tendsto.comp
          (((tendsto_dyadicRight hx).add tendsto_const_nhds).prodMk_nhds
            ((tendsto_dyadicRight hy).add tendsto_const_nhds)))
        (fun x hx y hy ↦ hD_ct.continuousAt.tendsto.comp
          (((tendsto_dyadicRight hx).add tendsto_const_nhds).prodMk_nhds
            ((tendsto_dyadicRight hy).add tendsto_const_nhds)))
        hK10_lim
        (fun x hx y hy ↦ hS_ct.continuousAt.tendsto.comp
          (((tendsto_dyadicRight hy).add tendsto_const_nhds).prodMk_nhds
            ((tendsto_dyadicRight hx).add tendsto_const_nhds))))
    have hL : measureFredholmDet (twBlockMeas₁ 0) (conjBlock L₀) = 1 :=
      measureFredholmDet_strictLower_block fun ⟨_, a⟩ ⟨_, b⟩ hab ↦ by
        rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl
        · simp [conjBlock, L₀, mkBlock, Z]
        · simp [conjBlock, L₀, mkBlock, Z]
        · exact absurd hab (by simp)
        · simp [conjBlock, L₀, mkBlock, Z]
    rw [hK_eq, ← one_mul (measureFredholmDet _ _), ← hL, ← hmult]
    exact measureFredholmDet_congr_ae_block fun p q hp hq ↦ by
      rw [conjBlock_kernelCompSub, conjBlock, conjBlock, hcomp p q hp hq]
  -- Step 2: `kernelCompSub U₀ H = F`
  have hstep2 : measureFredholmDet (twBlockMeas₁ 0) (conjBlock H) =
      measureFredholmDet (twBlockMeas₁ 0) (conjBlock F) := by
    have hcomp : ∀ p q : ℝ × Fin 2, 0 < p.1 → 0 < q.1 →
        kernelCompSub (twBlockMeas₁ 0) U₀ H p q = F p q := fun ⟨x, a⟩ ⟨y, b⟩ hx hy ↦ by
      have hD_int : IntegrableOn (fun t : ℝ ↦ goeAiryD (x + s) (t + s)) (Ioi 0) :=
        integrableOn_exp2 (fun t ↦ goeAiryD (x + s) (t + s))
          (hD_ct.comp (continuous_const.prodMk (continuous_id.add continuous_const))
            ).aestronglyMeasurable fun t ht ↦ hD_bd2 x hx.le t ht.le
      rw [kernelCompSub_def, kernelMul_blockMeasure U₀ H (x, a) (y, b)
        (by
          have hz : (fun t : ℝ ↦ U₀ (x, a) (t, 0) * H (t, 0) (y, b)) = fun _ ↦ 0 :=
            funext fun _ ↦ by rcases fin2_eq a with rfl | rfl <;> simp [U₀, mkBlock, Z]
          rw [hz]; exact integrable_zero _ _ _)
        (by
          rcases fin2_eq a with rfl | rfl
          · have hfun : (fun t : ℝ ↦ U₀ (x, 0) (t, 1) * H (t, 1) (y, b)) = fun t ↦
                ((-goeAiryD (x + s) (t + s)) - (1 / (2 * (1 - c)) * D1 x) * h t) *
                  H (0, 1) (y, b) :=
              funext fun t ↦ by rcases fin2_eq b with rfl | rfl <;> simp [U₀, H, mkBlock, mul_assoc]
            rw [hfun]; exact (hD_int.neg.sub (hint_h_on.const_mul _)).mul_const _
          · simp [U₀, mkBlock, Z])]
      rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl
      · simp only [U₀, H, F, mkBlock, Z, one_ne_zero, ↓reduceIte, zero_mul, integral_zero, zero_add]
        have hD_neg : IntegrableOn (fun t ↦ -goeAiryD (x + s) (t + s)) (Ioi 0) := hD_int.neg
        have hmul : ∫ t in Ioi (0 : ℝ),
            (-goeAiryD (x + s) (t + s) - 1 / (2 * (1 - c)) * D1 x * h t) * ((1 / 2 : ℝ) * g y) =
            (-D1 x - (1 / (2 * (1 - c))) * D1 x * (2 * c)) * ((1 / 2 : ℝ) * g y) := by
          have hhc : IntegrableOn (fun t ↦ 1 / (2 * (1 - c)) * D1 x * h t) (Ioi 0) :=
            hint_h_on.const_mul (1 / (2 * (1 - c)) * D1 x)
          rw [integral_mul_const, integral_sub hD_neg hhc, integral_neg, integral_const_mul, hint_h]
        rw [hmul]; dsimp only [W]; field_simp [h1c_ne]; ring
      · simp only [U₀, H, F, mkBlock, Z, one_ne_zero, ↓reduceIte, zero_mul, integral_zero, zero_add]
        have hD_neg : IntegrableOn (fun t ↦ -goeAiryD (x + s) (t + s)) (Ioi 0) := hD_int.neg
        have hmul : ∫ t in Ioi (0 : ℝ),
            (-goeAiryD (x + s) (t + s) - 1 / (2 * (1 - c)) * D1 x * h t) * ((1 / 2 : ℝ) * h y) =
            (-D1 x - (1 / (2 * (1 - c))) * D1 x * (2 * c)) * ((1 / 2 : ℝ) * h y) := by
          have hhc : IntegrableOn (fun t ↦ 1 / (2 * (1 - c)) * D1 x * h t) (Ioi 0) :=
            hint_h_on.const_mul (1 / (2 * (1 - c)) * D1 x)
          rw [integral_mul_const, integral_sub hD_neg hhc, integral_neg, integral_const_mul, hint_h]
        rw [hmul]; field_simp [h1c_ne]; ring
      · simp [U₀, H, F, mkBlock, Z]
      · simp [U₀, H, F, mkBlock, Z]
    have hU01_bd : ∀ x > 0, ∀ y > 0,
        |-goeAiryD (x + s) (y + s) - 1 / (2 * (1 - c)) * D1 x * h y| ≤
          M * Real.exp (-2 * x) * Real.exp (-2 * y) := fun x hx y hy ↦ (abs_sub _ _).trans (by
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (1 - c)))]
      have hinv : 1 / (2 * (1 - c)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h2 : 1 / (2 * (1 - c)) * |D1 x| * |h y| ≤
          (C₀ ^ 2 + C₀) * (C₀ ^ 2 + 2 * C₀) * Real.exp (-2 * x) * Real.exp (-2 * y) := by
        calc _ ≤ 1 * ((C₀ ^ 2 + C₀) * Real.exp (-2 * x)) *
              ((C₀ ^ 2 + 2 * C₀) * Real.exp (-2 * y)) :=
              mul_le_mul (mul_le_mul hinv (hD1_bd2 x hx.le) (abs_nonneg _) (by norm_num))
                (hh_bd2 y hy.le) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      calc _ ≤ (C₀ ^ 2 + (C₀ ^ 2 + C₀) * (C₀ ^ 2 + 2 * C₀)) * Real.exp (-2 * x) *
            Real.exp (-2 * y) := by linarith [hD_bd2 x hx.le y hy.le]
        _ ≤ M * Real.exp (-2 * x) * Real.exp (-2 * y) := by gcongr)
    have hU01_lim : ∀ x > 0, ∀ y > 0, Tendsto
        (fun n ↦ -goeAiryD (twDyadicR n x + s) (twDyadicR n y + s) -
          1 / (2 * (1 - c)) * D1 (twDyadicR n x) * h (twDyadicR n y)) atTop
        (𝓝 (-goeAiryD (x + s) (y + s) - 1 / (2 * (1 - c)) * D1 x * h y)) := fun x hx y hy ↦
      ((hD_ct.continuousAt.tendsto.comp
        (((tendsto_dyadicRight hx).add tendsto_const_nhds).prodMk_nhds
          ((tendsto_dyadicRight hy).add tendsto_const_nhds))).neg).sub
        (((hD1_ct.continuousAt.tendsto.comp (tendsto_dyadicRight hx)).const_mul _).mul
          (hh_ct.continuousAt.tendsto.comp (tendsto_dyadicRight hy)))
    have hmult := measureFredholmDet_kernelCompSub_block hM (by norm_num : (0 : ℝ) < 1 / 4)
      (conjBlock_bound_mkBlock hM hZ00 hU01_bd hZ10 hZ11)
      (conjBlock_bound_mkBlock hM
        (fun x hx y hy ↦ (hS_bd2 x hx.le y hy.le).trans (by gcongr))
        (fun x hx y hy ↦ (hD_bd2 x hx.le y hy.le).trans (by gcongr))
        (fun _ _ y hy ↦ by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith [hg_bd y hy.le])
        (fun _ _ y hy ↦ by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          calc (1 / 2 : ℝ) * |h y| ≤ (1 / 2 : ℝ) * ((C₀ ^ 2 + 2 * C₀) * Real.exp (-2 * y)) := by
                gcongr; exact hh_bd2 y hy.le
            _ = ((1 / 2 : ℝ) * (C₀ ^ 2 + 2 * C₀)) * Real.exp (-2 * y) := by ring
            _ ≤ M * Real.exp (-2 * y) := by gcongr))
      (tendsto_conjBlock_mkBlock hZlim hU01_lim hZlim hZlim)
      (tendsto_conjBlock_mkBlock
        (fun x hx y hy ↦ hS_ct.continuousAt.tendsto.comp
          (((tendsto_dyadicRight hx).add tendsto_const_nhds).prodMk_nhds
            ((tendsto_dyadicRight hy).add tendsto_const_nhds)))
        (fun x hx y hy ↦ hD_ct.continuousAt.tendsto.comp
          (((tendsto_dyadicRight hx).add tendsto_const_nhds).prodMk_nhds
            ((tendsto_dyadicRight hy).add tendsto_const_nhds)))
        (fun _ _ y hy ↦ (hg_ct.continuousAt.tendsto.comp (tendsto_dyadicRight hy)).const_mul _)
        (fun _ _ y hy ↦ (hh_ct.continuousAt.tendsto.comp (tendsto_dyadicRight hy)).const_mul _))
    have hU : measureFredholmDet (twBlockMeas₁ 0) (conjBlock U₀) = 1 :=
      measureFredholmDet_strictUpper_block fun ⟨_, a⟩ ⟨_, b⟩ hab ↦ by
        rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl
        · simp [conjBlock, U₀, mkBlock, Z]
        · exact absurd hab (by simp)
        · simp [conjBlock, U₀, mkBlock, Z]
        · simp [conjBlock, U₀, mkBlock, Z]
    rw [← one_mul (measureFredholmDet _ (conjBlock H)), ← hU, ← hmult]
    exact measureFredholmDet_congr_ae_block fun p q hp hq ↦ by
      rw [conjBlock_kernelCompSub, conjBlock, conjBlock, hcomp p q hp hq]
  -- Step 3: `F = kernelCompSub F12 F₃`, `F12 = kernelCompSub F₁ F₂`, single-block reductions
  have hstep3 : measureFredholmDet (twBlockMeas₁ 0) (conjBlock F) =
      measureFredholmDet μ (conjScalar W) * (1 - c) := by
    let H11 : ℝ → ℝ → ℝ := fun _ y ↦ (1 / 2 : ℝ) * h y
    have hbd_W : ∀ x > 0, ∀ y > 0, |W x y| ≤ M * Real.exp (-2 * x) := fun x hx y hy ↦
      (hW_bd2 x hx.le y hy.le).trans (by gcongr)
    have hbd_h : ∀ x > 0, ∀ y > 0, |H11 x y| ≤ M * Real.exp (-2 * y) := fun _ _ y hy ↦ by
      dsimp only [H11]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc (1 / 2 : ℝ) * |h y| ≤ (1 / 2 : ℝ) * ((C₀ ^ 2 + 2 * C₀) * Real.exp (-2 * y)) := by
            gcongr; exact hh_bd2 y hy.le
        _ = ((1 / 2 : ℝ) * (C₀ ^ 2 + 2 * C₀)) * Real.exp (-2 * y) := by ring
        _ ≤ M * Real.exp (-2 * y) := by gcongr
    have hWlim : ∀ x > 0, ∀ y > 0, Tendsto (fun n ↦ W (twDyadicR n x) (twDyadicR n y))
        atTop (𝓝 (W x y)) := fun _ hx _ hy ↦ tendsto_cont2_dyadic hW_ct hx hy
    have hhlim : ∀ x > 0, ∀ y > 0, Tendsto (fun n ↦ H11 (twDyadicR n x) (twDyadicR n y))
        atTop (𝓝 (H11 x y)) := fun _ _ _ hy ↦
      (hh_ct.continuousAt.tendsto.comp (tendsto_dyadicRight hy)).const_mul _
    have hcomp1 : ∀ p q : ℝ × Fin 2, kernelCompSub (twBlockMeas₁ 0) F₁ F₂ p q = F12 p q :=
      fun ⟨x, a⟩ ⟨y, b⟩ ↦ by
        rw [kernelCompSub_def, kernelMul_blockMeasure F₁ F₂ (x, a) (y, b)
          (by have hz : (fun t : ℝ ↦ F₁ (x, a) (t, 0) * F₂ (t, 0) (y, b)) = fun _ ↦ 0 :=
                funext fun _ ↦ by
                  rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl <;>
                    simp [F₁, F₂, mkBlock, Z]
              rw [hz]; exact integrable_zero _ _ _)
          (by have hz : (fun t : ℝ ↦ F₁ (x, a) (t, 1) * F₂ (t, 1) (y, b)) = fun _ ↦ 0 :=
                funext fun _ ↦ by
                  rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl <;>
                    simp [F₁, F₂, mkBlock, Z]
              rw [hz]; exact integrable_zero _ _ _)]
        rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl <;>
          simp [F₁, F₂, F12, mkBlock, Z]
    have hcomp2 : ∀ p q : ℝ × Fin 2, kernelCompSub (twBlockMeas₁ 0) F12 F₃ p q = F p q :=
      fun ⟨x, a⟩ ⟨y, b⟩ ↦ by
        rw [kernelCompSub_def, kernelMul_blockMeasure F12 F₃ (x, a) (y, b)
          (by have hz : (fun t : ℝ ↦ F12 (x, a) (t, 0) * F₃ (t, 0) (y, b)) = fun _ ↦ 0 :=
                funext fun _ ↦ by
                  rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl <;>
                    simp [F12, F₃, mkBlock, Z]
              rw [hz]; exact integrable_zero _ _ _)
          (by
            rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl
            · simp [F12, F₃, mkBlock, Z]
            · simp [F12, F₃, mkBlock, Z]
            · have hf : (fun t : ℝ ↦ F12 (x, 1) (t, 1) * F₃ (t, 1) (y, 0)) = fun t ↦
                  ((1 / 2 : ℝ) * h t) * ((1 / (2 * (1 - c))) * g y) :=
                funext fun _ ↦ by simp [F12, F₃, mkBlock]
              rw [hf]; exact (hint_h_on.const_mul _).mul_const _
            · simp [F12, F₃, mkBlock, Z])]
        rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl
        · simp [F12, F₃, F, mkBlock, Z]
        · simp [F12, F₃, F, mkBlock, Z]
        · simp only [F12, F₃, F, mkBlock, Z, one_ne_zero, ↓reduceIte, zero_mul, integral_zero,
            zero_add]
          rw [integral_mul_const, integral_const_mul, hint_h]; field_simp [h1c_ne]
        · simp [F12, F₃, F, mkBlock, Z]
    have hm2 := measureFredholmDet_kernelCompSub_block hM (by norm_num : (0 : ℝ) < 1 / 4)
      (conjBlock_bound_mkBlock hM hbd_W hZ01 hZ10 hbd_h)
      (conjBlock_bound_mkBlock (C := fun _ y ↦ (1 / (2 * (1 - c))) * g y) hM hZ00 hZ01
        (fun _ _ y hy ↦ by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (1 - c)))]
          have hinv : 1 / (2 * (1 - c)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          calc _ ≤ 1 * 2 := mul_le_mul hinv (hg_bd y hy.le) (abs_nonneg _) (by norm_num)
            _ ≤ M := by linarith) hZ11)
      (tendsto_conjBlock_mkBlock hWlim hZlim hZlim hhlim)
      (tendsto_conjBlock_mkBlock (C := fun _ y ↦ (1 / (2 * (1 - c))) * g y) hZlim hZlim
        (fun _ _ _ hy ↦
          (hg_ct.continuousAt.tendsto.comp (tendsto_dyadicRight hy)).const_mul _) hZlim)
    have hm1 := measureFredholmDet_kernelCompSub_block hM (by norm_num : (0 : ℝ) < 1 / 4)
      (conjBlock_bound_mkBlock hM hbd_W hZ01 hZ10 hZ11)
      (conjBlock_bound_mkBlock hM hZ00 hZ01 hZ10 hbd_h)
      (tendsto_conjBlock_mkBlock hWlim hZlim hZlim hZlim)
      (tendsto_conjBlock_mkBlock hZlim hZlim hZlim hhlim)
    have hF3 : measureFredholmDet (twBlockMeas₁ 0) (conjBlock F₃) = 1 :=
      measureFredholmDet_strictLower_block fun ⟨_, a⟩ ⟨_, b⟩ hab ↦ by
        rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl
        · simp [conjBlock, F₃, mkBlock, Z]
        · simp [conjBlock, F₃, mkBlock, Z]
        · exact absurd hab (by simp)
        · simp [conjBlock, F₃, mkBlock, Z]
    have hdetF : measureFredholmDet (twBlockMeas₁ 0) (conjBlock F) =
        measureFredholmDet (twBlockMeas₁ 0) (conjBlock F₁) *
          measureFredholmDet (twBlockMeas₁ 0) (conjBlock F₂) := by
      have e1 : measureFredholmDet (twBlockMeas₁ 0) (conjBlock F) =
          measureFredholmDet (twBlockMeas₁ 0)
            (kernelCompSub (twBlockMeas₁ 0) (conjBlock F12) (conjBlock F₃)) :=
        measureFredholmDet_congr_ae_block fun p q _ _ ↦ by
          rw [conjBlock_kernelCompSub, conjBlock, conjBlock, hcomp2 p q]
      have e2 : measureFredholmDet (twBlockMeas₁ 0) (conjBlock F12) =
          measureFredholmDet (twBlockMeas₁ 0)
            (kernelCompSub (twBlockMeas₁ 0) (conjBlock F₁) (conjBlock F₂)) :=
        measureFredholmDet_congr_ae_block fun p q _ _ ↦ by
          rw [conjBlock_kernelCompSub, conjBlock, conjBlock, hcomp1 p q]
      rw [e1, hm2, hF3, mul_one, e2, hm1]
    have hdet_F₁ : measureFredholmDet (twBlockMeas₁ 0) (conjBlock F₁) =
        measureFredholmDet μ (conjScalar W) :=
      measureFredholmDet_blockDiag_single 0 hM (by norm_num : (0 : ℝ) < 1 / 4)
        (fun ⟨x, a⟩ ⟨y, b⟩ _ _ ↦ by
          rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl <;>
            simp [conjBlock, conjScalar, F₁, mkBlock, Z, goeAiryGauge_def, ← Real.exp_neg, neg_div])
        (fun x hx y hy ↦ by
          have h := conjBlock_bound_mkBlock hM hbd_W hZ01 hZ10 hZ11 (x, 0) (y, 0) hx hy
          simpa [conjBlock, conjScalar, mkBlock, goeAiryGauge_def, ← Real.exp_neg, neg_div] using h)
        (fun x hx y hy ↦ by
          have h := tendsto_conjBlock_mkBlock hWlim hZlim hZlim hZlim 0 0 x hx y hy
          simpa [conjBlock, conjScalar, mkBlock, goeAiryGauge_def, ← Real.exp_neg, neg_div] using h)
    have hdet_F₂ : measureFredholmDet (twBlockMeas₁ 0) (conjBlock F₂) = 1 - c := by
      let W₂ : ℝ → ℝ → ℝ := fun x y ↦ Real.exp (-x / 4) * ((1 / 2 : ℝ) * h y) * Real.exp (y / 4)
      have hblk : measureFredholmDet (twBlockMeas₁ 0) (conjBlock F₂) = measureFredholmDet μ W₂ :=
        measureFredholmDet_blockDiag_single 1 hM (by norm_num : (0 : ℝ) < 1 / 4)
          (fun ⟨x, a⟩ ⟨y, b⟩ _ _ ↦ by
            rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq b with rfl | rfl <;>
              simp [conjBlock, W₂, F₂, mkBlock, Z, goeAiryGauge_def, ← Real.exp_neg, neg_div])
          (fun x hx y hy ↦ by
            have h := conjBlock_bound_mkBlock hM hZ00 hZ01 hZ10 hbd_h (x, 1) (y, 1) hx hy
            simpa [conjBlock, W₂, H11, mkBlock, goeAiryGauge_def, ← Real.exp_neg, neg_div] using h)
          (fun x hx y hy ↦ by
            have h := tendsto_conjBlock_mkBlock hZlim hZlim hZlim hhlim 1 1 x hx y hy
            simpa [conjBlock, W₂, H11, mkBlock, goeAiryGauge_def, ← Real.exp_neg, neg_div] using h)
      rw [hblk]
      have hfun : W₂ = fun x y ↦ Real.exp (-x / 4) * ((1 / 2 : ℝ) * h y * Real.exp (y / 4)) :=
        funext fun _ ↦ funext fun _ ↦ by dsimp only [W₂]; ring
      rw [hfun, measureFredholmDet_rank1]
      have hcan : (fun x : ℝ ↦ Real.exp (-x / 4) * ((1 / 2 : ℝ) * h x * Real.exp (x / 4))) =
          fun x ↦ (1 / 2 : ℝ) * h x := funext fun x ↦ by
        have hex : Real.exp (-x / 4) * Real.exp (x / 4) = 1 := by
          rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
        calc _ = (1 / 2 : ℝ) * h x * (Real.exp (-x / 4) * Real.exp (x / 4)) := by ring
          _ = _ := by rw [hex, mul_one]
      rw [hcan, integral_const_mul, hint_h]; ring
    rw [hdetF, hdet_F₁, hdet_F₂]
  exact ⟨by rw [hstep1, hstep2, hstep3], hW_bd2, hW_ct, hc_abs⟩

private lemma goeAiry_rank2_reduction {C₀ s : ℝ} (hC₀ : 0 < C₀)
    (hAi1 : ∀ t : ℝ, |Real.airyAi t| ≤ C₀ * Real.exp (-t)) (hr : C₀ * Real.exp (-s) ≤ 1 / 4)
    (hc_abs : |(1 / 2 : ℝ) * ∫ t in Ioi s, Real.airyAi t| ≤ 1 / 8)
    (hW_bd2 : ∀ x ≥ 0, ∀ y ≥ 0,
      |goeAiryS (x + s) (y + s) +
        1 / (2 * (1 - (1 / 2 : ℝ) * ∫ t in Ioi s, Real.airyAi t)) *
          (∫ z in Ioi (0 : ℝ), goeAiryD (x + s) (z + s)) *
          (goeAiryISmooth s (y + s) + (1 / 2 : ℝ) * ∫ t in Ioi (y + s), Real.airyAi t)| ≤
        3 * (C₀ ^ 2 + C₀) * Real.exp (-2 * x))
    (hW_ct : Continuous (Function.uncurry fun x y : ℝ ↦
      goeAiryS (x + s) (y + s) +
        1 / (2 * (1 - (1 / 2 : ℝ) * ∫ t in Ioi s, Real.airyAi t)) *
          (∫ z in Ioi (0 : ℝ), goeAiryD (x + s) (z + s)) *
          (goeAiryISmooth s (y + s) + (1 / 2 : ℝ) * ∫ t in Ioi (y + s), Real.airyAi t))) :
    let μ := volume.restrict (Ioi (0 : ℝ))
    let c : ℝ := (1 / 2 : ℝ) * ∫ t in Ioi s, Real.airyAi t
    let W : ℝ → ℝ → ℝ := fun x y ↦ goeAiryS (x + s) (y + s) +
      1 / (2 * (1 - c)) * (∫ z in Ioi (0 : ℝ), goeAiryD (x + s) (z + s)) *
        (goeAiryISmooth s (y + s) + (1 / 2 : ℝ) * ∫ t in Ioi (y + s), Real.airyAi t)
    (1 - c) * (measureFredholmDet μ (conjScalar (airyEvenResolvent s)) *
      measureFredholmDet μ (conjScalar W)) = airyPhiZero s := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let c : ℝ := (1 / 2 : ℝ) * ∫ t in Ioi s, Real.airyAi t
  let v : ℝ → ℝ := fun x ↦ 1 - ∫ t in Ioi (x + s), Real.airyAi t
  let Bv : ℝ → ℝ := fun x ↦ airyHankelIterOne s 1 x - airyHankelIterOne s 2 x
  let W : ℝ → ℝ → ℝ := fun x y ↦ goeAiryS (x + s) (y + s) +
    1 / (2 * (1 - c)) * (∫ z in Ioi (0 : ℝ), goeAiryD (x + s) (z + s)) *
      (goeAiryISmooth s (y + s) + (1 / 2 : ℝ) * ∫ t in Ioi (y + s), Real.airyAi t)
  have h1c_ne : 1 - c ≠ 0 := by have := (abs_le.mp hc_abs).2; dsimp only [c]; linarith
  have hr2 : C₀ * Real.exp (-s) ≤ 1 / 2 := by linarith
  have hr_sq : (C₀ * Real.exp (-s)) ^ 2 ≤ 1 / 4 := by
    nlinarith [show 0 ≤ C₀ * Real.exp (-s) by positivity]
  obtain ⟨hR_ct, hR_bd⟩ := airyEvenResolvent_bound_and_cont (s := s) hC₀ hAi1 hr2
  obtain ⟨hK_ct, hK_bd⟩ := kernelPow_airyHankel_bound (s := s) hC₀ hAi1 1
  have hK_eq_re : ∀ x y : ℝ, kernelPow μ (airyHankelShift s) 1 x y =
      (airyKernel ((x + s : ℝ) : ℂ) ((y + s : ℝ) : ℂ)).re := fun x y ↦ by
    rw [tw_re_aiKer_eq_int_Ioi₁, kernelPow_succ, kernelPow_zero, kernelMul_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
      rw [airyHankelShift_def, airyHankelShift_def]; congr 1 <;> congr 1 <;> ring
  have hg_eq : ∀ y : ℝ, goeAiryISmooth s (y + s) + (1 / 2 : ℝ) * ∫ t in Ioi (y + s), Real.airyAi t =
      Bv y - c * v y := fun y ↦ by
    rw [goeAiryG_eq_Bv_sub_cv s y]; congr 1
    dsimp only [Bv]; rw [airyHankelIterOne_succ, airyHankelIterOne_succ]
    have h1 : IntegrableOn (fun w ↦ Real.airyAi (y + w + s) * airyHankelIterOne s 0 w) (Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul
        (C₀ * Real.exp (-s) * Real.exp (-y))).mono'
        ((Real.continuous_airyAi.comp
          ((continuous_const.add continuous_id).add continuous_const)).mul
          (airyHankelIterOne_bound (s := s) hC₀ hAi1 0).1).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun w _ ↦ by
          rw [Real.norm_eq_abs, airyHankelIterOne_zero, mul_one, neg_one_mul]
          exact (hAi1 _).trans_eq (by
            rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring))
    have h2 : IntegrableOn (fun w ↦ Real.airyAi (y + w + s) * airyHankelIterOne s 1 w) (Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul
        ((C₀ * Real.exp (-s)) ^ 2 * Real.exp (-y))).mono'
        ((Real.continuous_airyAi.comp
          ((continuous_const.add continuous_id).add continuous_const)).mul
          (airyHankelIterOne_bound (s := s) hC₀ hAi1 1).1).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun w hw ↦ by
          rw [Real.norm_eq_abs, abs_mul, neg_one_mul]
          have hA : |Real.airyAi (y + w + s)| ≤
              C₀ * Real.exp (-s) * Real.exp (-y) * Real.exp (-w) :=
            (hAi1 _).trans_eq (by
              rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring)
          have hI1 := (airyHankelIterOne_bound (s := s) hC₀ hAi1 1).2.1 w hw.out.le
          rw [pow_one] at hI1
          calc _ ≤ (C₀ * Real.exp (-s) * Real.exp (-y) * Real.exp (-w)) * (C₀ * Real.exp (-s)) :=
                mul_le_mul hA hI1 (abs_nonneg _) (by positivity)
            _ = _ := by ring)
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    rw [airyHankelIterOne_zero, airyHankelIterOne_one]; ring
  let α₁ : ℝ → ℝ := fun x ↦ ∑' m : ℕ, kernelPow μ (airyHankelShift s) (2 * m) x 0
  let α₂ : ℝ → ℝ := fun x ↦ ∑' m : ℕ, kernelPow μ (airyHankelShift s) (2 * m + 1) x 0
  let b₁ : ℝ → ℝ := fun y ↦
    ((1 - c + c ^ 2) / (2 * (1 - c))) * v y - (c / (2 * (1 - c))) * Bv y
  let b₂ : ℝ → ℝ := fun y ↦
    -(c / (2 * (1 - c))) * v y + (1 / (2 * (1 - c))) * Bv y
  let P₂ : ℝ → ℝ → ℝ := fun x y ↦ α₁ x * b₁ y + α₂ x * b₂ y
  have hW_decomp : ∀ x y : ℝ, W x y = kernelPow μ (airyHankelShift s) 1 x y +
      Real.airyAi (x + s) * b₁ y + kernelPow μ (airyHankelShift s) 1 x 0 * b₂ y := fun x y ↦ by
    dsimp only [W, b₁, b₂]
    have hK0 : (airyKernel ((x + s : ℝ) : ℂ) (s : ℂ)).re =
        kernelPow μ (airyHankelShift s) 1 x 0 := by
      simpa only [zero_add] using (hK_eq_re x 0).symm
    rw [goeAiryS_def, ← hK_eq_re, integral_goeAiryD_one s x, hK0, hg_eq y]
    have hc_eq : (1 / 2 : ℝ) * ∫ u in Ioi s, Real.airyAi u = c := rfl
    have hv_eq : 1 - ∫ u in Ioi (y + s), Real.airyAi u = v y := rfl
    rw [hc_eq, hv_eq]; field_simp [h1c_ne]; ring
  have hsum_α : ∀ (j : ℕ) (x : ℝ), Summable fun m : ℕ ↦
      kernelPow μ (airyHankelShift s) (2 * m + j) x 0 := fun j x ↦
    (((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      ((C₀ * Real.exp (-s)) ^ (j + 1))).mul_right (Real.exp (-x))).of_norm_bounded fun m ↦ by
        rw [Real.norm_eq_abs]
        have h1 := (kernelPow_airyHankel_bound (s := s) hC₀ hAi1 (2 * m + j)).2 x 0
        simp only [neg_zero, Real.exp_zero, mul_one] at h1
        have hp : (C₀ * Real.exp (-s)) ^ (2 * m + j + 1) ≤
            (C₀ * Real.exp (-s)) ^ (j + 1) * (1 / 4 : ℝ) ^ m := by
          rw [show 2 * m + j + 1 = (j + 1) + 2 * m by omega, pow_add, pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr_sq m) (by positivity)
        exact h1.trans (by gcongr)
  have hcomp_R_W : ∀ x y : ℝ, kernelCompSub μ (airyEvenResolvent s) W x y = P₂ x y := fun x y ↦ by
    have hintK : IntegrableOn (fun z ↦ airyEvenResolvent s x z *
        kernelPow μ (airyHankelShift s) 1 z y) (Ioi 0) :=
      integrableOn_exp2 _ ((hR_ct.comp (continuous_const.prodMk continuous_id)).mul
        (hK_ct.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
        (C := 2 * (C₀ * Real.exp (-s)) ^ 4 * Real.exp (-x) * Real.exp (-y)) fun z _ ↦ by
          rw [abs_mul]
          have ex : Real.exp (-z) * Real.exp (-z) = Real.exp (-2 * z) := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ ≤ (2 * (C₀ * Real.exp (-s)) ^ 2 * Real.exp (-x) * Real.exp (-z)) *
                ((C₀ * Real.exp (-s)) ^ 2 * Real.exp (-z) * Real.exp (-y)) :=
                mul_le_mul (hR_bd x z) (hK_bd z y) (abs_nonneg _) (by positivity)
            _ = 2 * (C₀ * Real.exp (-s)) ^ 4 * Real.exp (-x) * Real.exp (-y) *
                (Real.exp (-z) * Real.exp (-z)) := by ring
            _ = _ := by rw [ex]
    have hint1 : IntegrableOn (fun z ↦ airyEvenResolvent s x z * (Real.airyAi (z + s) * b₁ y))
        (Ioi 0) :=
      integrableOn_exp2 _ ((hR_ct.comp (continuous_const.prodMk continuous_id)).mul
        ((Real.continuous_airyAi.comp (continuous_id.add continuous_const)).mul
          continuous_const)).aestronglyMeasurable
        (C := 2 * (C₀ * Real.exp (-s)) ^ 3 * Real.exp (-x) * |b₁ y|) fun z _ ↦ by
          rw [abs_mul, abs_mul]
          have hA : |Real.airyAi (z + s)| ≤ C₀ * Real.exp (-s) * Real.exp (-z) :=
            (hAi1 _).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
          have ex : Real.exp (-z) * Real.exp (-z) = Real.exp (-2 * z) := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ ≤ (2 * (C₀ * Real.exp (-s)) ^ 2 * Real.exp (-x) * Real.exp (-z)) *
                ((C₀ * Real.exp (-s) * Real.exp (-z)) * |b₁ y|) :=
                mul_le_mul (hR_bd x z) (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
                  (by positivity) (by positivity)
            _ = 2 * (C₀ * Real.exp (-s)) ^ 3 * Real.exp (-x) * |b₁ y| *
                (Real.exp (-z) * Real.exp (-z)) := by ring
            _ = _ := by rw [ex]
    have hint2 : IntegrableOn (fun z ↦ airyEvenResolvent s x z *
        (kernelPow μ (airyHankelShift s) 1 z 0 * b₂ y)) (Ioi 0) :=
      integrableOn_exp2 _ ((hR_ct.comp (continuous_const.prodMk continuous_id)).mul
        ((hK_ct.comp (continuous_id.prodMk continuous_const)).mul
          continuous_const)).aestronglyMeasurable
        (C := 2 * (C₀ * Real.exp (-s)) ^ 4 * Real.exp (-x) * |b₂ y|) fun z _ ↦ by
          rw [abs_mul, abs_mul]
          have hK0 := hK_bd z 0; simp only [neg_zero, Real.exp_zero, mul_one] at hK0
          have ex : Real.exp (-z) * Real.exp (-z) = Real.exp (-2 * z) := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ ≤ (2 * (C₀ * Real.exp (-s)) ^ 2 * Real.exp (-x) * Real.exp (-z)) *
                (((C₀ * Real.exp (-s)) ^ 2 * Real.exp (-z)) * |b₂ y|) :=
                mul_le_mul (hR_bd x z) (mul_le_mul_of_nonneg_right hK0 (abs_nonneg _))
                  (by positivity) (by positivity)
            _ = 2 * (C₀ * Real.exp (-s)) ^ 4 * Real.exp (-x) * |b₂ y| *
                (Real.exp (-z) * Real.exp (-z)) := by ring
            _ = _ := by rw [ex]
    have hmulW : kernelMul μ (airyEvenResolvent s) W x y =
        kernelMul μ (airyEvenResolvent s) (kernelPow μ (airyHankelShift s) 1) x y +
          (∫ z in Ioi (0 : ℝ), airyEvenResolvent s x z * Real.airyAi (z + s)) * b₁ y +
          (∫ z in Ioi (0 : ℝ), airyEvenResolvent s x z *
            kernelPow μ (airyHankelShift s) 1 z 0) * b₂ y := by
      rw [kernelMul_def]
      have hfun : (fun z ↦ airyEvenResolvent s x z * W z y) = fun z ↦
          airyEvenResolvent s x z * kernelPow μ (airyHankelShift s) 1 z y +
            airyEvenResolvent s x z * (Real.airyAi (z + s) * b₁ y) +
            airyEvenResolvent s x z * (kernelPow μ (airyHankelShift s) 1 z 0 * b₂ y) :=
        funext fun z ↦ by rw [hW_decomp z y]; ring
      have hadd1 := integral_add (μ := μ) (hintK.add hint1) hint2
      dsimp only [Pi.add_apply] at hadd1
      have hadd2 := integral_add (μ := μ) hintK hint1
      rw [hfun, hadd1, hadd2]
      simp_rw [← mul_assoc, integral_mul_const]
      rw [← kernelMul_def]
    have hRu : ∫ z in Ioi (0 : ℝ), airyEvenResolvent s x z * Real.airyAi (z + s) =
        Real.airyAi (x + s) - α₁ x := by
      have hu0 : ∀ z, Real.airyAi (z + s) = kernelPow μ (airyHankelShift s) 0 z 0 := fun z ↦ by
        rw [kernelPow_zero, airyHankelShift_def, add_zero]
      simp_rw [hu0]; rw [integral_airyEvenResolvent_mul_pow hC₀ hAi1 hr2 0 x 0]
      have h0 : Summable fun m : ℕ ↦ kernelPow μ (airyHankelShift s) (2 * m) x 0 := by
        simpa only [add_zero] using hsum_α 0 x
      dsimp only [α₁]; rw [h0.tsum_eq_zero_add]
      simp only [mul_zero, add_zero, show ∀ m, 2 * (m + 1) = 2 * m + 2 by intro m; omega]
      ring
    have hRKu : ∫ z in Ioi (0 : ℝ), airyEvenResolvent s x z *
        kernelPow μ (airyHankelShift s) 1 z 0 = kernelPow μ (airyHankelShift s) 1 x 0 - α₂ x := by
      rw [integral_airyEvenResolvent_mul_pow hC₀ hAi1 hr2 1 x 0]
      dsimp only [α₂]; rw [(hsum_α 1 x).tsum_eq_zero_add]
      simp only [mul_zero, zero_add, show ∀ m, 2 * (m + 1) + 1 = 2 * m + 2 + 1 by intro m; omega]
      ring
    have hRK0 := kernelCompSub_airyEvenResolvent_K hC₀ hAi1 hr2 x y
    rw [kernelCompSub_def] at hRK0
    rw [kernelCompSub_def, hmulW, hRu, hRKu, hW_decomp x y]; dsimp only [P₂]; linarith
  have hdet_RW : measureFredholmDet μ (conjScalar (airyEvenResolvent s)) *
      measureFredholmDet μ (conjScalar W) = measureFredholmDet μ (conjScalar P₂) := by
    let MW : ℝ := max (2 * (C₀ * Real.exp (-s)) ^ 2) (3 * (C₀ ^ 2 + C₀))
    have hmult := measureFredholmDet_kernelCompSub_Ioi
      (A := conjScalar (airyEvenResolvent s)) (B := conjScalar W) (C := MW) (α := 1 / 4)
      (by positivity) (by norm_num)
      (fun x hx y hy ↦ by
        rw [conjScalar, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have he1 : Real.exp (x / 4) * Real.exp (-x) ≤ Real.exp (-(1 / 4) * x) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have he2 : Real.exp (-y) * Real.exp (-y / 4) ≤ Real.exp (-(1 / 4) * y) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have hm : 2 * (C₀ * Real.exp (-s)) ^ 2 ≤ MW := le_max_left _ _
        calc Real.exp (x / 4) * |airyEvenResolvent s x y| * Real.exp (-y / 4)
            ≤ Real.exp (x / 4) * (2 * (C₀ * Real.exp (-s)) ^ 2 * Real.exp (-x) * Real.exp (-y)) *
                Real.exp (-y / 4) := by gcongr; exact hR_bd x y
          _ = 2 * (C₀ * Real.exp (-s)) ^ 2 * (Real.exp (x / 4) * Real.exp (-x)) *
                (Real.exp (-y) * Real.exp (-y / 4)) := by ring
          _ ≤ MW * Real.exp (-(1 / 4) * x) * Real.exp (-(1 / 4) * y) := by gcongr)
      (fun x hx y hy ↦ by
        rw [conjScalar, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        have he1 : Real.exp (x / 4) * Real.exp (-2 * x) ≤ Real.exp (-(1 / 4) * x) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have hm : 3 * (C₀ ^ 2 + C₀) ≤ MW := le_max_right _ _
        rw [show Real.exp (-y / 4) = Real.exp (-(1 / 4) * y) by congr 1; ring]
        calc Real.exp (x / 4) * |W x y| * Real.exp (-(1 / 4) * y)
            ≤ Real.exp (x / 4) * (3 * (C₀ ^ 2 + C₀) * Real.exp (-2 * x)) *
                Real.exp (-(1 / 4) * y) := by gcongr; exact hW_bd2 x hx.le y hy.le
          _ = 3 * (C₀ ^ 2 + C₀) * (Real.exp (x / 4) * Real.exp (-2 * x)) *
                Real.exp (-(1 / 4) * y) := by ring
          _ ≤ MW * Real.exp (-(1 / 4) * x) * Real.exp (-(1 / 4) * y) := by gcongr)
      (fun x hx y hy ↦
        (((Real.continuous_exp.comp (continuous_id.div_const 4)).continuousAt.tendsto.comp
          (tendsto_dyadicRight hx)).mul (tendsto_cont2_dyadic hR_ct hx hy)).mul
          ((Real.continuous_exp.comp (continuous_id.neg.div_const 4)).continuousAt.tendsto.comp
            (tendsto_dyadicRight hy)))
      (fun x hx y hy ↦
        (((Real.continuous_exp.comp (continuous_id.div_const 4)).continuousAt.tendsto.comp
          (tendsto_dyadicRight hx)).mul (tendsto_cont2_dyadic hW_ct hx hy)).mul
          ((Real.continuous_exp.comp (continuous_id.neg.div_const 4)).continuousAt.tendsto.comp
            (tendsto_dyadicRight hy)))
    rw [← hmult]
    exact measureFredholmDet_congr_ae_Ioi fun x _ y _ ↦ by
      rw [conjScalar_kernelCompSub, conjScalar, conjScalar, hcomp_R_W x y]
  -- Continuity and exponential bound for `α_j` so `IntegrableOn (α_j * f_n) (Ioi 0)` is immediate
  have hα_int : ∀ (j n : ℕ),
      IntegrableOn (fun x ↦ (∑' m : ℕ, kernelPow μ (airyHankelShift s) (2 * m + j) x 0) *
        airyHankelIterOne s n x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (∑' m : ℕ, kernelPow μ (airyHankelShift s) (2 * m + j) x 0) *
        airyHankelIterOne s n x =
        ∑' m : ℕ, airyHankelIterOne s (2 * m + j + 1 + n) 0 := fun j n ↦ by
    have hsm_m : ∀ m : ℕ, IntegrableOn (fun x ↦
        kernelPow μ (airyHankelShift s) (2 * m + j) x 0 * airyHankelIterOne s n x) (Ioi 0) :=
      fun m ↦
      ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul
        ((C₀ * Real.exp (-s)) ^ (2 * m + j + 1 + n))).mono'
        (((kernelPow_airyHankel_bound (s := s) hC₀ hAi1 (2 * m + j)).1.comp
          (continuous_id.prodMk continuous_const)).mul
          (airyHankelIterOne_bound (s := s) hC₀ hAi1 n).1).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul, neg_one_mul]
          have h1 := (kernelPow_airyHankel_bound (s := s) hC₀ hAi1 (2 * m + j)).2 x 0
          simp only [neg_zero, Real.exp_zero, mul_one] at h1
          have h2 := (airyHankelIterOne_bound (s := s) hC₀ hAi1 n).2.1 x hx.out.le
          calc _ ≤ ((C₀ * Real.exp (-s)) ^ (2 * m + j + 1) * Real.exp (-x)) *
                (C₀ * Real.exp (-s)) ^ n := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ = _ := by rw [pow_add]; ring)
    have hnorm : ∀ m : ℕ, ∫ x in Ioi (0 : ℝ),
        ‖kernelPow μ (airyHankelShift s) (2 * m + j) x 0 * airyHankelIterOne s n x‖ ≤
        (C₀ * Real.exp (-s)) ^ (j + 1 + n) * (1 / 4 : ℝ) ^ m := fun m ↦ by
      have h1 : ∫ x in Ioi (0 : ℝ),
          |kernelPow μ (airyHankelShift s) (2 * m + j) x 0 * airyHankelIterOne s n x| ≤
          ∫ x in Ioi (0 : ℝ), (C₀ * Real.exp (-s)) ^ (2 * m + j + 1 + n) * Real.exp (-1 * x) :=
        setIntegral_mono_on (hsm_m m).abs
          ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul _) measurableSet_Ioi
          fun x hx ↦ by
            rw [abs_mul, neg_one_mul]
            have ha := (kernelPow_airyHankel_bound (s := s) hC₀ hAi1 (2 * m + j)).2 x 0
            simp only [neg_zero, Real.exp_zero, mul_one] at ha
            have hb := (airyHankelIterOne_bound (s := s) hC₀ hAi1 n).2.1 x hx.le
            calc _ ≤ ((C₀ * Real.exp (-s)) ^ (2 * m + j + 1) * Real.exp (-x)) *
                  (C₀ * Real.exp (-s)) ^ n := mul_le_mul ha hb (abs_nonneg _) (by positivity)
              _ = _ := by rw [pow_add]; ring
      have heval : ∫ x in Ioi (0 : ℝ),
          (C₀ * Real.exp (-s)) ^ (2 * m + j + 1 + n) * Real.exp (-1 * x) =
          (C₀ * Real.exp (-s)) ^ (2 * m + j + 1 + n) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (a := -1) (by norm_num) 0]
        simp
      rw [heval] at h1
      have hp : (C₀ * Real.exp (-s)) ^ (2 * m + j + 1 + n) ≤
          (C₀ * Real.exp (-s)) ^ (j + 1 + n) * (1 / 4 : ℝ) ^ m := by
        rw [show 2 * m + j + 1 + n = (j + 1 + n) + 2 * m by omega, pow_add, pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr_sq m) (by positivity)
      have h1' : ∫ x in Ioi (0 : ℝ), ‖kernelPow μ (airyHankelShift s) (2 * m + j) x 0 *
          airyHankelIterOne s n x‖ ≤ (C₀ * Real.exp (-s)) ^ (2 * m + j + 1 + n) := by
        simpa [Real.norm_eq_abs] using h1
      exact h1'.trans hp
    have hs_norm : Summable fun m : ℕ ↦
        ∫ x in Ioi (0 : ℝ), ‖kernelPow μ (airyHankelShift s) (2 * m + j) x 0 *
          airyHankelIterOne s n x‖ :=
      ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left _
        ).of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm
    have hfun : (fun x ↦ (∑' m : ℕ, kernelPow μ (airyHankelShift s) (2 * m + j) x 0) *
        airyHankelIterOne s n x) = fun x ↦
        ∑' m : ℕ, kernelPow μ (airyHankelShift s) (2 * m + j) x 0 * airyHankelIterOne s n x :=
      funext fun _ ↦ tsum_mul_right.symm
    have hcont_α : Continuous fun x : ℝ ↦
        ∑' m : ℕ, kernelPow μ (airyHankelShift s) (2 * m + j) x 0 :=
      continuous_iff_continuousAt.mpr fun x₀ ↦ by
        have hgeom : Summable fun m : ℕ ↦ (C₀ * Real.exp (-s)) ^ (j + 1) * (1 / 4 : ℝ) ^ m :=
          (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left _
        have hco : ContinuousOn (fun x : ℝ ↦
            ∑' m : ℕ, kernelPow μ (airyHankelShift s) (2 * m + j) x 0) (Metric.ball x₀ 1) := by
          refine (tendstoUniformlyOn_tsum_nat (u := fun m ↦
              ((C₀ * Real.exp (-s)) ^ (j + 1) * (1 / 4 : ℝ) ^ m) * Real.exp (-(x₀ - 1)))
            (hgeom.mul_right _) (fun m x hx ↦ ?_)).continuousOn ((Eventually.of_forall fun N ↦ by
              induction N with
              | zero => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) _)
              | succ N ih =>
                have hct : ContinuousOn
                    (fun x : ℝ ↦ kernelPow μ (airyHankelShift s) (2 * N + j) x 0)
                    (Metric.ball x₀ 1) :=
                  ((kernelPow_airyHankel_bound (s := s) hC₀ hAi1 (2 * N + j)).1.comp
                    (continuous_id.prodMk continuous_const)).continuousOn
                exact (ih.add hct).congr fun _ _ ↦ Finset.sum_range_succ _ _).frequently)
          have hx1 : x₀ - 1 ≤ x := by
            have := Metric.mem_ball.mp hx; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
          rw [Real.norm_eq_abs]
          have h1 := (kernelPow_airyHankel_bound (s := s) hC₀ hAi1 (2 * m + j)).2 x 0
          simp only [neg_zero, Real.exp_zero, mul_one] at h1
          have hp : (C₀ * Real.exp (-s)) ^ (2 * m + j + 1) ≤
              (C₀ * Real.exp (-s)) ^ (j + 1) * (1 / 4 : ℝ) ^ m := by
            rw [show 2 * m + j + 1 = (j + 1) + 2 * m by omega, pow_add, pow_mul]; gcongr
          have he : Real.exp (-x) ≤ Real.exp (-(x₀ - 1)) := Real.exp_le_exp.mpr (by linarith)
          exact h1.trans (by gcongr)
        exact hco.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    have hbd_α : ∀ x : ℝ, |∑' m : ℕ, kernelPow μ (airyHankelShift s) (2 * m + j) x 0| ≤
        (4 / 3 : ℝ) * (C₀ * Real.exp (-s)) ^ (j + 1) * Real.exp (-x) := fun x ↦ by
      have hgeom : Summable fun m : ℕ ↦ (C₀ * Real.exp (-s)) ^ (j + 1) * (1 / 4 : ℝ) ^ m :=
        (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left _
      have hnorm_le := norm_tsum_le_tsum_norm (hsum_α j x).norm
      have hle : ∑' m : ℕ, ‖kernelPow μ (airyHankelShift s) (2 * m + j) x 0‖ ≤
          ∑' m : ℕ, ((C₀ * Real.exp (-s)) ^ (j + 1) * (1 / 4 : ℝ) ^ m) * Real.exp (-x) :=
        (hsum_α j x).norm.tsum_le_tsum (fun m ↦ by
          rw [Real.norm_eq_abs]
          have h1 := (kernelPow_airyHankel_bound (s := s) hC₀ hAi1 (2 * m + j)).2 x 0
          simp only [neg_zero, Real.exp_zero, mul_one] at h1
          have hp : (C₀ * Real.exp (-s)) ^ (2 * m + j + 1) ≤
              (C₀ * Real.exp (-s)) ^ (j + 1) * (1 / 4 : ℝ) ^ m := by
            rw [show 2 * m + j + 1 = (j + 1) + 2 * m by omega, pow_add, pow_mul]; gcongr
          exact h1.trans (by gcongr)) (hgeom.mul_right _)
      rw [tsum_mul_right, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
      rw [← Real.norm_eq_abs]; exact hnorm_le.trans (hle.trans_eq (by ring))
    refine ⟨((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul
      ((4 / 3 : ℝ) * (C₀ * Real.exp (-s)) ^ (j + 1 + n))).mono'
      (hcont_α.mul (airyHankelIterOne_bound (s := s) hC₀ hAi1 n).1).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, neg_one_mul]
        calc _ ≤ ((4 / 3 : ℝ) * (C₀ * Real.exp (-s)) ^ (j + 1) * Real.exp (-x)) *
              (C₀ * Real.exp (-s)) ^ n :=
              mul_le_mul (hbd_α x) ((airyHankelIterOne_bound (s := s) hC₀ hAi1 n).2.1 x hx.out.le)
                (abs_nonneg _) (by positivity)
          _ = _ := by rw [pow_add]; ring), ?_⟩
    rw [hfun, ← integral_tsum_of_summable_integral_norm hsm_m hs_norm]
    congr 1; funext m; exact integral_kernelPow_zero_iterOne s (2 * m + j) n
  let f : ℕ → ℝ := fun k ↦ airyHankelIterOne s k 0
  have hsum_f : Summable f :=
    (summable_geometric_of_lt_one (r := C₀ * Real.exp (-s)) (by positivity) (by linarith)
      ).of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs]; exact (airyHankelIterOne_bound (s := s) hC₀ hAi1 k).2.1 0 le_rfl
  have hsum_even : ∀ d : ℕ, Summable fun m : ℕ ↦ f (2 * m + d) := fun d ↦
    hsum_f.comp_injective (fun _ _ h ↦ by omega)
  have hf1 : f 1 = 2 * c := by dsimp only [f, c]; rw [airyHankelIterOne_one, zero_add]; ring
  have hf2 : f 2 = 2 * c ^ 2 := by dsimp only [f, c]; rw [airyHankelIterOne_two_zero]; ring
  let q : ℝ := ∑' m : ℕ, (f (2 * m + 1) - f (2 * m + 2))
  have hq_sub : q = (∑' m : ℕ, f (2 * m + 1)) - ∑' m : ℕ, f (2 * m + 2) :=
    (hsum_even 1).tsum_sub (hsum_even 2)
  have hs1 : (∑' m : ℕ, f (2 * m + 1)) = 2 * c + ∑' m : ℕ, f (2 * m + 3) := by
    rw [(hsum_even 1).tsum_eq_zero_add, mul_zero, zero_add, hf1]
    exact congrArg (2 * c + ·) (tsum_congr fun m ↦ congrArg f (by omega))
  have hs2 : (∑' m : ℕ, f (2 * m + 2)) = 2 * c ^ 2 + ∑' m : ℕ, f (2 * m + 4) := by
    rw [(hsum_even 2).tsum_eq_zero_add, mul_zero, zero_add, hf2]
    exact congrArg (2 * c ^ 2 + ·) (tsum_congr fun m ↦ congrArg f (by omega))
  have hphi_eq : airyPhiZero s = 1 - q := by
    rw [airyPhiZero_def]
    have hsm_e : Summable fun m : ℕ ↦ (-1 : ℝ) ^ (2 * m) * f (2 * m) :=
      (hsum_even 0).norm.of_norm_bounded fun m ↦ by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, add_zero]
    have hsm_o : Summable fun m : ℕ ↦ (-1 : ℝ) ^ (2 * m + 1) * f (2 * m + 1) :=
      (hsum_even 1).norm.of_norm_bounded fun m ↦ by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hsplit : ∑' n : ℕ, (-1 : ℝ) ^ n * f n =
        (∑' m : ℕ, (-1 : ℝ) ^ (2 * m) * f (2 * m)) +
          ∑' m : ℕ, (-1 : ℝ) ^ (2 * m + 1) * f (2 * m + 1) :=
      (tsum_even_add_odd hsm_e hsm_o).symm
    have hev : (∑' m : ℕ, (-1 : ℝ) ^ (2 * m) * f (2 * m)) = 1 + ∑' m : ℕ, f (2 * m + 2) := by
      have h1 : (fun m : ℕ ↦ (-1 : ℝ) ^ (2 * m) * f (2 * m)) = fun m ↦ f (2 * m) :=
        funext fun m ↦ by rw [pow_mul]; norm_num
      have h0 : Summable fun m : ℕ ↦ f (2 * m) := by simpa only [add_zero] using hsum_even 0
      rw [h1, h0.tsum_eq_zero_add, mul_zero, show f 0 = 1 from airyHankelIterOne_zero s 0]
      exact congrArg (1 + ·) (tsum_congr fun m ↦ congrArg f (by omega))
    have hodd : (∑' m : ℕ, (-1 : ℝ) ^ (2 * m + 1) * f (2 * m + 1)) = -∑' m : ℕ, f (2 * m + 1) := by
      have h1 : (fun m : ℕ ↦ (-1 : ℝ) ^ (2 * m + 1) * f (2 * m + 1)) = fun m ↦ -f (2 * m + 1) :=
        funext fun m ↦ by rw [pow_succ, pow_mul]; norm_num
      rw [h1, tsum_neg]
    change ∑' n : ℕ, (-1 : ℝ) ^ n * f n = 1 - q
    rw [hsplit, hev, hodd, hq_sub]; ring
  have hip1 : IntegrableOn (fun x ↦ α₁ x * v x) (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), α₁ x * v x = q := by
    have h0 := hα_int 0 0; have h1 := hα_int 0 1; simp only [add_zero] at h0 h1
    have hf : (fun x ↦ α₁ x * v x) = fun x ↦ α₁ x * airyHankelIterOne s 0 x -
        α₁ x * airyHankelIterOne s 1 x := funext fun x ↦ by
      dsimp only [v]; rw [airyHankelIterOne_zero, airyHankelIterOne_one]; ring
    refine ⟨hf ▸ h0.1.sub h1.1, ?_⟩
    rw [hf, integral_sub h0.1 h1.1, h0.2, h1.2, hq_sub]
  have hip2 : IntegrableOn (fun x ↦ α₁ x * Bv x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), α₁ x * Bv x = 2 * c - q := by
    have h1 := hα_int 0 1; have h2 := hα_int 0 2; simp only [add_zero] at h1 h2
    have hf : (fun x ↦ α₁ x * Bv x) = fun x ↦ α₁ x * airyHankelIterOne s 1 x -
        α₁ x * airyHankelIterOne s 2 x := funext fun _ ↦ by dsimp only [Bv]; ring
    refine ⟨hf ▸ h1.1.sub h2.1, ?_⟩
    rw [hf, integral_sub h1.1 h2.1, h1.2, h2.2]
    have e1 : (∑' m : ℕ, airyHankelIterOne s (2 * m + 1 + 1) 0) = ∑' m : ℕ, f (2 * m + 2) := rfl
    have e2 : (∑' m : ℕ, airyHankelIterOne s (2 * m + 1 + 2) 0) = ∑' m : ℕ, f (2 * m + 3) := rfl
    rw [e1, e2, hq_sub, hs1]; ring
  have hip3 : IntegrableOn (fun x ↦ α₂ x * v x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), α₂ x * v x = 2 * c - q := by
    have h0 := hα_int 1 0; have h1 := hα_int 1 1
    have hf : (fun x ↦ α₂ x * v x) = fun x ↦ α₂ x * airyHankelIterOne s 0 x -
        α₂ x * airyHankelIterOne s 1 x := funext fun x ↦ by
      dsimp only [v]; rw [airyHankelIterOne_zero, airyHankelIterOne_one]; ring
    refine ⟨hf ▸ h0.1.sub h1.1, ?_⟩
    rw [hf, integral_sub h0.1 h1.1, h0.2, h1.2]
    have e1 : (∑' m : ℕ, airyHankelIterOne s (2 * m + 1 + 1 + 0) 0) = ∑' m : ℕ, f (2 * m + 2) := rfl
    have e2 : (∑' m : ℕ, airyHankelIterOne s (2 * m + 1 + 1 + 1) 0) = ∑' m : ℕ, f (2 * m + 3) := rfl
    rw [e1, e2, hq_sub, hs1]; ring
  have hip4 : IntegrableOn (fun x ↦ α₂ x * Bv x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), α₂ x * Bv x = q - 2 * c + 2 * c ^ 2 := by
    have h1 := hα_int 1 1; have h2 := hα_int 1 2
    have hf : (fun x ↦ α₂ x * Bv x) = fun x ↦ α₂ x * airyHankelIterOne s 1 x -
        α₂ x * airyHankelIterOne s 2 x := funext fun _ ↦ by dsimp only [Bv]; ring
    refine ⟨hf ▸ h1.1.sub h2.1, ?_⟩
    rw [hf, integral_sub h1.1 h2.1, h1.2, h2.2]
    have e1 : (∑' m : ℕ, airyHankelIterOne s (2 * m + 1 + 1 + 1) 0) = ∑' m : ℕ, f (2 * m + 3) := rfl
    have e2 : (∑' m : ℕ, airyHankelIterOne s (2 * m + 1 + 1 + 2) 0) = ∑' m : ℕ, f (2 * m + 4) := rfl
    rw [e1, e2, hq_sub, hs1, hs2]; ring
  dsimp only
  change (1 - c) * (measureFredholmDet μ (conjScalar (airyEvenResolvent s)) *
    measureFredholmDet μ (conjScalar W)) = airyPhiZero s
  rw [hdet_RW]
  have hfun : conjScalar P₂ = fun x y ↦
      (Real.exp (x / 4) * α₁ x) * (Real.exp (-y / 4) * b₁ y) +
      (Real.exp (x / 4) * α₂ x) * (Real.exp (-y / 4) * b₂ y) :=
    funext fun _ ↦ funext fun _ ↦ by dsimp only [conjScalar, P₂]; ring
  have hcan : ∀ (A B' : ℝ → ℝ),
      (fun x ↦ (Real.exp (x / 4) * A x) * (Real.exp (-x / 4) * B' x)) = fun x ↦ A x * B' x :=
    fun A B' ↦ funext fun x ↦ by
      have hex : Real.exp (x / 4) * Real.exp (-x / 4) = 1 := by
        rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
      calc _ = (Real.exp (x / 4) * Real.exp (-x / 4)) * (A x * B' x) := by ring
        _ = _ := by rw [hex, one_mul]
  have hlin : ∀ (α' : ℝ → ℝ) (p q' : ℝ) (r1 r2 : ℝ),
      IntegrableOn (fun x ↦ α' x * v x) (Ioi 0) → IntegrableOn (fun x ↦ α' x * Bv x) (Ioi 0) →
      ∫ x in Ioi (0 : ℝ), α' x * v x = r1 → ∫ x in Ioi (0 : ℝ), α' x * Bv x = r2 →
      IntegrableOn (fun x ↦ α' x * (p * v x + q' * Bv x)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), α' x * (p * v x + q' * Bv x) = p * r1 + q' * r2 :=
    fun α' p q' r1 r2 i1 i2 e1 e2 ↦ by
      have hf : (fun x ↦ α' x * (p * v x + q' * Bv x)) =
          fun x ↦ p * (α' x * v x) + q' * (α' x * Bv x) := funext fun _ ↦ by ring
      rw [hf]
      refine ⟨(i1.const_mul p).add (i2.const_mul q'), ?_⟩
      rw [integral_add (i1.const_mul p) (i2.const_mul q'), integral_const_mul, integral_const_mul,
        e1, e2]
  have hb1 : ∀ y, b₁ y = ((1 - c + c ^ 2) / (2 * (1 - c))) * v y + (-(c / (2 * (1 - c)))) * Bv y :=
    fun _ ↦ by dsimp only [b₁]; ring
  have m11 := hlin α₁ ((1 - c + c ^ 2) / (2 * (1 - c))) (-(c / (2 * (1 - c))))
    _ _ hip1.1 hip2.1 hip1.2 hip2.2
  have m12 := hlin α₁ (-(c / (2 * (1 - c)))) (1 / (2 * (1 - c))) _ _ hip1.1 hip2.1 hip1.2 hip2.2
  have m21 := hlin α₂ ((1 - c + c ^ 2) / (2 * (1 - c))) (-(c / (2 * (1 - c))))
    _ _ hip3.1 hip4.1 hip3.2 hip4.2
  have m22 := hlin α₂ (-(c / (2 * (1 - c)))) (1 / (2 * (1 - c))) _ _ hip3.1 hip4.1 hip3.2 hip4.2
  have i11 : IntegrableOn (fun x ↦ α₁ x * b₁ x) (Ioi 0) := by simpa only [hb1] using m11.1
  have i21 : IntegrableOn (fun x ↦ α₂ x * b₁ x) (Ioi 0) := by simpa only [hb1] using m21.1
  rw [hfun, measureFredholmDet_rank2 (hcan α₁ b₁ ▸ i11) (hcan α₁ b₂ ▸ m12.1)
    (hcan α₂ b₁ ▸ i21) (hcan α₂ b₂ ▸ m22.1), hcan, hcan, hcan, hcan]
  have e11 : ∫ x in Ioi (0 : ℝ), α₁ x * b₁ x =
      ((1 - c + c ^ 2) * q - c * (2 * c - q)) / (2 * (1 - c)) := by
    simp_rw [hb1]; rw [m11.2]; ring
  have e12 : ∫ x in Ioi (0 : ℝ), α₁ x * b₂ x = (-c * q + (2 * c - q)) / (2 * (1 - c)) := by
    rw [show (fun x ↦ α₁ x * b₂ x) = _ from rfl, m12.2]; ring
  have e21 : ∫ x in Ioi (0 : ℝ), α₂ x * b₁ x =
      ((1 - c + c ^ 2) * (2 * c - q) - c * (q - 2 * c + 2 * c ^ 2)) / (2 * (1 - c)) := by
    simp_rw [hb1]; rw [m21.2]; ring
  have e22 : ∫ x in Ioi (0 : ℝ), α₂ x * b₂ x =
      (-c * (2 * c - q) + (q - 2 * c + 2 * c ^ 2)) / (2 * (1 - c)) := by
    rw [show (fun x ↦ α₂ x * b₂ x) = _ from rfl, m22.2]; ring
  rw [e11, e12, e21, e22, hphi_eq]
  exact rank2_sylvester_cancel c q h1c_ne

/-- For sufficiently large `s`, the GOE Airy Fredholm determinant factors as
`F₂_Hankel(s) * det(I + B_s) * airyPhiZero s`. -/
theorem goeAiryFredholmDet_eq_det_mul_airyPhiZero :
    ∃ s₀ : ℝ, ∀ s ≥ s₀,
      goeAiryFredholmDet s =
        airyHankelCdf s *
          measureFredholmDet (volume.restrict (Ioi (0 : ℝ)))
            (fun x y ↦ -airyHankelShift s x y) *
          airyPhiZero s := by
  obtain ⟨C₁, hC₁, hA2⟩ := abs_airyAi_le_exp_mul (σ := 2) (by norm_num)
  obtain ⟨C₂, hC₂, hD2⟩ := abs_deriv_airyAi_le_exp_mul (σ := 2) (by norm_num)
  obtain ⟨C₃, hC₃, hA1⟩ := abs_airyAi_le_exp_mul (σ := 1) zero_lt_one
  let C₀ : ℝ := max (max C₁ C₂) C₃
  have hC₀ : 0 < C₀ := lt_of_lt_of_le (lt_of_lt_of_le hC₁ (le_max_left _ _)) (le_max_left _ _)
  have hAi1 : ∀ t : ℝ, |Real.airyAi t| ≤ C₀ * Real.exp (-t) := fun t ↦ by
    have h := hA1 t; rw [neg_one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hAi2 : ∀ t : ℝ, |Real.airyAi t| ≤ C₀ * Real.exp (-2 * t) := fun t ↦
    (hA2 t).trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₁ C₂).trans (le_max_left _ _)) (Real.exp_pos _).le)
  have hdAi2 : ∀ t : ℝ, |deriv Real.airyAi t| ≤ C₀ * Real.exp (-2 * t) := fun t ↦
    (hD2 t).trans (mul_le_mul_of_nonneg_right
      ((le_max_right C₁ C₂).trans (le_max_left _ _)) (Real.exp_pos _).le)
  refine ⟨max 0 (Real.log (4 * C₀)), fun s hs ↦ ?_⟩
  have hs0 : 0 ≤ s := (le_max_left _ _).trans hs
  have hr : C₀ * Real.exp (-s) ≤ 1 / 4 := by
    have hs1 : Real.log (4 * C₀) ≤ s := (le_max_right _ _).trans hs
    have h4 : 4 * C₀ ≤ Real.exp s := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * C₀)]; exact Real.exp_le_exp.mpr hs1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos s)]; linarith
  obtain ⟨hdet_K, hR_inv⟩ := goeAiry_det_K_and_R (s := s) hC₀ hAi1 (by linarith)
  obtain ⟨hblk, hW_bd2, hW_ct, hc_abs⟩ := goeAiry_block_reduction hC₀ hs0 hAi1 hAi2 hdAi2 hr
  have hr2 := goeAiry_rank2_reduction hC₀ hAi1 hr hc_abs hW_bd2 hW_ct
  set μ := volume.restrict (Ioi (0 : ℝ))
  set K_s := kernelPow μ (airyHankelShift s) 1
  set c : ℝ := (1 / 2 : ℝ) * ∫ t in Ioi s, Real.airyAi t
  set W : ℝ → ℝ → ℝ := fun x y ↦ goeAiryS (x + s) (y + s) +
    1 / (2 * (1 - c)) * (∫ z in Ioi (0 : ℝ), goeAiryD (x + s) (z + s)) *
      (goeAiryISmooth s (y + s) + (1 / 2 : ℝ) * ∫ t in Ioi (y + s), Real.airyAi t)
  calc goeAiryFredholmDet s
      = measureFredholmDet μ (conjScalar W) * (1 - c) := hblk
    _ = (measureFredholmDet μ (conjScalar (airyEvenResolvent s)) * measureFredholmDet μ K_s) *
          (measureFredholmDet μ (conjScalar W) * (1 - c)) := by rw [hR_inv, one_mul]
    _ = measureFredholmDet μ K_s *
          ((1 - c) * (measureFredholmDet μ (conjScalar (airyEvenResolvent s)) *
            measureFredholmDet μ (conjScalar W))) := by ring
    _ = measureFredholmDet μ K_s * airyPhiZero s := by rw [hr2]
    _ = airyHankelCdf s * measureFredholmDet μ (fun x y ↦ -airyHankelShift s x y) *
          airyPhiZero s := by rw [hdet_K]

end ProbabilityTheory

end
