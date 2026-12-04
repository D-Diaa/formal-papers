module

public import PaperLib.Analysis.SidonSet.Basic
public import PaperLib.Probability.GenericChaining.FerniqueTalagrand
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Subgaussian Increment Tails and Gaussian Random Sidon Bounds

Derives Talagrand-type subgaussian increment tails and Gaussian random Sidon lower bounds from
`UnitAddTorus.HasSubgaussianLambdaWith` on arbitrary finite-dimensional tori `UnitAddTorus d`:

1. **Markov-moment subgaussian increment tail**: any subset $S \subseteq (d \to \mathbb{Z})$
   satisfying `HasSubgaussianLambdaWith S C` yields `ProbabilityTheory.HasSubgaussianTailOn` for
   the real trigonometric process on `EuclideanSpace ℝ (F × Fin 2)`.
2. **Finite torus $\delta$-net**: explicit finite grid `torusGridFinset d M` on `UnitAddTorus d`
   approximating arbitrary points within $1/M$ per coordinate and giving uniform lower bounds on
   $\sup_{y \in D_M} \mathrm{Re}(P(x + y))$.
3. **Gaussian random Sidon inequality**: combining
   `ProbabilityTheory.integral_sup'_le_gamma2_of_centered`,
   `ProbabilityTheory.gamma2_le_const_mul_gaussianWidthFinset`, and
   `ProbabilityTheory.sudakov_fernique_le` shows that whenever `0 ∉ S` and
   `HasSubgaussianLambdaWith S C`, every $S$-polynomial satisfies
   $\sum_{\xi \in F} \|c_\xi\| \le K_{\mathrm{G}}(C)\,
   \mathbb{E}_g\bigl\|\sum_{\xi \in F} c_\xi G_\xi(g) e_\xi\bigr\|_\infty$ for i.i.d. complex
   standard normal coefficients $G_\xi(g) = g_{(\xi, 0)} + i\,g_{(\xi, 1)}$.

## Main declarations

* `UnitAddTorus.torusGridPoint`, `UnitAddTorus.torusGridFinset`,
  `UnitAddTorus.torusGridFinset_nonempty`, `UnitAddTorus.mem_torusGridFinset`,
  `UnitAddTorus.exists_torusGridFinset_norm_le`
* `UnitAddTorus.complexGaussCoeff`, `UnitAddTorus.gaussianSidonConst`,
  `UnitAddTorus.gaussianSidonConst_pos`
* `UnitAddTorus.HasSubgaussianLambdaWith.gaussian_sidon`
-/

public section

open scoped BigOperators ComplexConjugate ENNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace UnitAddTorus

section MarkovTail

variable {d : Type*} [Fintype d]

private noncomputable def trigPolyRe (F : Finset (d → ℤ))
    (v : EuclideanSpace ℝ (F × Fin 2)) (x : UnitAddTorus d) : ℝ :=
  ∑ ξ : F, (v (ξ, 0) * (mFourier ξ.1 x).re + v (ξ, 1) * (mFourier ξ.1 x).im)

private noncomputable def coeffOfVec (F : Finset (d → ℤ))
    (v : EuclideanSpace ℝ (F × Fin 2)) : (d → ℤ) → ℂ := fun η ↦
  if h : η ∈ F then (v (⟨η, h⟩, 0) : ℂ) - Complex.I * (v (⟨η, h⟩, 1) : ℂ) else 0

private lemma trigPolyRe_eq_re_trigPolyMap (F : Finset (d → ℤ))
    (v : EuclideanSpace ℝ (F × Fin 2)) (x : UnitAddTorus d) :
    trigPolyRe F v x = (trigPolyMap F (coeffOfVec F v) x).re := by
  classical
  rw [trigPolyRe, trigPolyMap_apply, Complex.re_sum, ← Finset.sum_coe_sort F]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  simp only [coeffOfVec, ξ.2, ↓reduceDIte, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im]
  ring

private lemma trigPolyRe_sub (F : Finset (d → ℤ))
    (v w : EuclideanSpace ℝ (F × Fin 2)) (x : UnitAddTorus d) :
    trigPolyRe F v x - trigPolyRe F w x = trigPolyRe F (v - w) x := by
  simp only [trigPolyRe, PiLp.sub_apply, sub_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ξ _ ↦ by ring

private lemma sum_norm_sq_coeffOfVec (F : Finset (d → ℤ))
    (v : EuclideanSpace ℝ (F × Fin 2)) :
    ∑ η ∈ F, ‖coeffOfVec F v η‖ ^ 2 = ‖v‖ ^ 2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [← Finset.sum_coe_sort F]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  simp only [coeffOfVec, ξ.2, ↓reduceDIte, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
  ring

private lemma continuous_trigPolyRe (F : Finset (d → ℤ))
    (v : EuclideanSpace ℝ (F × Fin 2)) : Continuous (trigPolyRe F v) := by
  have hfun : trigPolyRe F v = fun x ↦ (trigPolyMap F (coeffOfVec F v) x).re :=
    funext (trigPolyRe_eq_re_trigPolyMap F v)
  rw [hfun]
  exact Complex.continuous_re.comp (trigPolyMap F (coeffOfVec F v)).continuous

private lemma integrable_trigPolyRe (F : Finset (d → ℤ))
    (v : EuclideanSpace ℝ (F × Fin 2)) : Integrable (trigPolyRe F v) (haarMeasure d) :=
  (continuous_trigPolyRe F v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integral_trigPolyRe_eq_zero {F : Finset (d → ℤ)}
    (h0 : (0 : d → ℤ) ∉ F) (v : EuclideanSpace ℝ (F × Fin 2)) :
    ∫ x : UnitAddTorus d, trigPolyRe F v x ∂haarMeasure d = 0 := by
  have hfun : trigPolyRe F v = fun x ↦ (trigPolyMap F (coeffOfVec F v) x).re :=
    funext (trigPolyRe_eq_re_trigPolyMap F v)
  rw [hfun]
  have hint : Integrable (fun x ↦ trigPolyMap F (coeffOfVec F v) x) (haarMeasure d) :=
    (trigPolyMap F (coeffOfVec F v)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre : ∫ x, (trigPolyMap F (coeffOfVec F v) x).re ∂haarMeasure d =
      (∫ x, trigPolyMap F (coeffOfVec F v) x ∂haarMeasure d).re := by
    change ∫ x, RCLike.re (trigPolyMap F (coeffOfVec F v) x) ∂haarMeasure d =
      RCLike.re (∫ x, trigPolyMap F (coeffOfVec F v) x ∂haarMeasure d)
    exact integral_re hint
  rw [hre]
  have h0int : ∫ x : UnitAddTorus d, trigPolyMap F (coeffOfVec F v) x ∂haarMeasure d = 0 := by
    have := integral_conj_mFourier_mul_trigPolyMap F (coeffOfVec F v) 0
    simpa [mFourier_zero, h0] using this
  rw [h0int, Complex.zero_re]

private lemma integral_abs_pow_trigPolyRe_le {S : Set (d → ℤ)} {C : ℝ}
    (hC1 : 1 ≤ C) (hS : HasSubgaussianLambdaWith S C)
    {F : Finset (d → ℤ)} (hF : (F : Set (d → ℤ)) ⊆ S)
    (v : EuclideanSpace ℝ (F × Fin 2)) {m : ℕ} (hm : 1 ≤ m) :
    ∫ x : UnitAddTorus d, |trigPolyRe F v x| ^ (2 * m) ∂haarMeasure d ≤
      (2 * C ^ 2 * (m : ℝ) * ‖v‖ ^ 2) ^ m := by
  have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  have hint_le : ∫ x : UnitAddTorus d, |trigPolyRe F v x| ^ (2 * m) ∂haarMeasure d ≤
      ∫ x : UnitAddTorus d, ‖trigPolyMap F (coeffOfVec F v) x‖ ^ (2 * m) ∂haarMeasure d := by
    refine integral_mono ?_ ?_ fun x ↦ ?_
    · exact ((continuous_trigPolyRe F v).abs.pow (2 * m)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (((trigPolyMap F (coeffOfVec F v)).continuous.norm).pow
        (2 * m)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · rw [trigPolyRe_eq_re_trigPolyMap]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have hrpow : (fun x : UnitAddTorus d ↦ ‖trigPolyMap F (coeffOfVec F v) x‖ ^ (2 * m)) =
      fun x ↦ ‖trigPolyMap F (coeffOfVec F v) x‖ ^ (2 * m : ℝ) := by
    ext x; norm_cast
  have hl2 : torusLpNorm 2 (trigPolyMap F (coeffOfVec F v)) = ‖v‖ := by
    rw [torusLpNorm_two_trigPolyMap, sum_norm_sq_coeffOfVec, Real.sqrt_sq (norm_nonneg v)]
  have hnorm_le : torusLpNorm (2 * m : ℝ) (trigPolyMap F (coeffOfVec F v)) ≤
      C * Real.sqrt (2 * m : ℝ) * ‖v‖ := by
    by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.cast_one, mul_one]
      rw [hl2]
      have hC1' : 1 ≤ C * Real.sqrt 2 := by
        have h1le : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
        nlinarith
      nlinarith [norm_nonneg v]
    · have hm2 : 2 ≤ m := by omega
      have hp2 : (2 : ℝ) < (2 * m : ℝ) := by exact_mod_cast (by omega : 2 < 2 * m)
      simpa [hl2] using hS (2 * m : ℝ) hp2 F hF (coeffOfVec F v)
  have hpow : (torusLpNorm (2 * m : ℝ) (trigPolyMap F (coeffOfVec F v))) ^ (2 * m : ℝ) ≤
      (C * Real.sqrt (2 * m : ℝ) * ‖v‖) ^ (2 * m : ℝ) :=
    Real.rpow_le_rpow (torusLpNorm_nonneg _ _) hnorm_le h2m_pos.le
  rw [torusLpNorm_rpow h2m_pos] at hpow
  refine hint_le.trans ?_
  rw [hrpow]
  refine hpow.trans_eq ?_
  have hnat : (C * Real.sqrt (2 * m : ℝ) * ‖v‖) ^ (2 * m : ℝ) =
      (C * Real.sqrt (2 * m : ℝ) * ‖v‖) ^ (2 * m) := by norm_cast
  rw [hnat, pow_mul]
  simp_rw [mul_pow, Real.sq_sqrt h2m_pos.le]
  congr 1; ring

private lemma hasSubgaussianTailOn_trigPolyRe {S : Set (d → ℤ)} {C : ℝ}
    (hC1 : 1 ≤ C) (hS : HasSubgaussianLambdaWith S C)
    {F : Finset (d → ℤ)} (hF : (F : Set (d → ℤ)) ⊆ S) :
    HasSubgaussianTailOn (haarMeasure d) (trigPolyRe F) Set.univ
      (fun v w ↦ Real.sqrt (Real.exp 1) * C * dist v w) (Real.exp 1) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  set A : ℝ := 2 * Real.exp 1 * C ^ 2
  have hA : 0 < A := by positivity
  have halpha : 0 < A⁻¹ := inv_pos.mpr hA
  have htail : HasSubgaussianTailOn (haarMeasure d) (trigPolyRe F) Set.univ
      (fun v w ↦ dist v w / Real.sqrt (2 * A⁻¹)) (Real.exp 1) := by
    refine hasSubgaussianTailOn_of_exp_neg_alpha_div halpha (Real.exp_pos 1).le
      (fun _ _ _ _ ↦ dist_nonneg) (fun v _ w _ ↦ ?_)
    refine ⟨fun hdist ↦ ?_, fun hpos t ht ↦ ?_⟩
    · have heq : v = w := dist_eq_zero.mp hdist
      subst heq
      exact ae_of_all _ fun _ ↦ rfl
    · have hsub : {x : UnitAddTorus d | t < |trigPolyRe F v x - trigPolyRe F w x|} ⊆
          {x : UnitAddTorus d | t ≤ |trigPolyRe F v x - trigPolyRe F w x|} :=
        fun _ hx ↦ le_of_lt (by simpa using hx)
      refine (measureReal_mono hsub).trans ?_
      set u : ℝ := t / dist v w
      have hu : 0 < u := div_pos ht hpos
      have ht_eq : t = u * dist v w := by dsimp [u]; field_simp [hpos.ne']
      rw [ht_eq]
      have harg : -A⁻¹ * (u * dist v w) ^ 2 / dist v w ^ 2 = -(u ^ 2 / A) := by
        field_simp [hpos.ne', hA.ne']
      rw [harg]
      by_cases huA : u ^ 2 < A
      · have hprob : (haarMeasure d).real
            {x | u * dist v w ≤ |trigPolyRe F v x - trigPolyRe F w x|} ≤ 1 :=
          measureReal_le_one
        have hle1 : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-(u ^ 2 / A)) := by
          rw [← Real.exp_add]
          have h0le : 0 ≤ 1 + -(u ^ 2 / A) := by linarith [(div_lt_one hA).mpr huA]
          simpa using Real.one_le_exp h0le
        exact hprob.trans hle1
      · push Not at huA
        set m : ℕ := Nat.floor (u ^ 2 / A)
        have hm_ge1 : 1 ≤ m := Nat.floor_pos.mpr ((one_le_div hA).mpr huA)
        have hm_le : (m : ℝ) ≤ u ^ 2 / A := Nat.floor_le (div_nonneg (sq_nonneg u) hA.le)
        have hm_gt : u ^ 2 / A < (m : ℝ) + 1 := Nat.lt_floor_add_one (u ^ 2 / A)
        have hmarkov : (u * dist v w) ^ (2 * m) *
            (haarMeasure d).real {x | u * dist v w ≤ |trigPolyRe F v x - trigPolyRe F w x|} ≤
            ∫ x : UnitAddTorus d,
              |trigPolyRe F v x - trigPolyRe F w x| ^ (2 * m) ∂haarMeasure d := by
          have hint : Integrable (fun x : UnitAddTorus d ↦
              |trigPolyRe F v x - trigPolyRe F w x| ^ (2 * m)) (haarMeasure d) :=
            (((continuous_trigPolyRe F v).sub (continuous_trigPolyRe F w)).abs.pow
              (2 * m)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hnn : 0 ≤ᵐ[haarMeasure d] fun x : UnitAddTorus d ↦
              |trigPolyRe F v x - trigPolyRe F w x| ^ (2 * m) :=
            ae_of_all _ fun _ ↦ pow_nonneg (abs_nonneg _) _
          have hset : {x : UnitAddTorus d | u * dist v w ≤ |trigPolyRe F v x - trigPolyRe F w x|} =
              {x : UnitAddTorus d | (u * dist v w) ^ (2 * m) ≤
                |trigPolyRe F v x - trigPolyRe F w x| ^ (2 * m)} := by
            ext x; simp only [Set.mem_ofPred_eq]
            exact (pow_le_pow_iff_left₀ (mul_nonneg hu.le hpos.le) (abs_nonneg _)
              (by omega)).symm
          rw [hset]
          exact mul_meas_ge_le_integral_of_nonneg hnn hint ((u * dist v w) ^ (2 * m))
        have hint_bd : ∫ x : UnitAddTorus d,
            |trigPolyRe F v x - trigPolyRe F w x| ^ (2 * m) ∂haarMeasure d ≤
            (2 * C ^ 2 * (m : ℝ) * dist v w ^ 2) ^ m := by
          simp_rw [trigPolyRe_sub, dist_eq_norm]
          exact integral_abs_pow_trigPolyRe_le hC1 hS hF (v - w) hm_ge1
        have hpow_pos : 0 < (u * dist v w) ^ (2 * m) := pow_pos (mul_pos hu hpos) _
        have hdiv : (haarMeasure d).real
            {x | u * dist v w ≤ |trigPolyRe F v x - trigPolyRe F w x|} ≤
            (2 * C ^ 2 * (m : ℝ) / u ^ 2) ^ m := by
          have h1 := le_div_iff₀' hpow_pos |>.2 (hmarkov.trans hint_bd)
          refine h1.trans_eq ?_
          rw [pow_mul, ← div_pow]
          congr 1
          field_simp [hpos.ne', hu.ne']
        have hbase : 2 * C ^ 2 * (m : ℝ) / u ^ 2 ≤ Real.exp (-1) := by
          have h1 : 2 * C ^ 2 * (m : ℝ) / u ^ 2 ≤ 2 * C ^ 2 * (u ^ 2 / A) / u ^ 2 := by
            gcongr
          refine h1.trans_eq ?_
          rw [Real.exp_neg]
          dsimp [A]
          field_simp [hu.ne', hC0.ne', (Real.exp_pos 1).ne']
        have hpow_exp : (2 * C ^ 2 * (m : ℝ) / u ^ 2) ^ m ≤ (Real.exp (-1)) ^ m :=
          pow_le_pow_left₀ (by positivity) hbase m
        have hexp_m : (Real.exp (-1)) ^ m = Real.exp (-(m : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hexp_le : Real.exp (-(m : ℝ)) ≤ Real.exp 1 * Real.exp (-(u ^ 2 / A)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        exact hdiv.trans (hpow_exp.trans (hexp_m ▸ hexp_le))
  have hd_eq : (fun v w : EuclideanSpace ℝ (F × Fin 2) ↦ dist v w / Real.sqrt (2 * A⁻¹)) =
      fun v w ↦ Real.sqrt (Real.exp 1) * C * dist v w := by
    ext v w
    have hsq : Real.sqrt (2 * A⁻¹) = (Real.sqrt (Real.exp 1) * C)⁻¹ := by
      rw [← Real.sqrt_sq hC0.le, ← Real.sqrt_mul (Real.exp_pos 1).le, ← Real.sqrt_inv]
      congr 1; dsimp [A]; field_simp [hC0.ne', (Real.exp_pos 1).ne']
    rw [hsq, div_inv_eq_mul, mul_comm]
  exact hd_eq ▸ htail

end MarkovTail

section TorusNet

/-- Coordinatewise `1 / M` grid point on `UnitAddTorus d` indexed by `k : d → Fin M`. -/
@[expose] noncomputable def torusGridPoint (d : Type*) (M : ℕ) (k : d → Fin M) :
    UnitAddTorus d :=
  fun i ↦ (((k i : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle)

/-- Definitional unfolding of `UnitAddTorus.torusGridPoint`. -/
theorem torusGridPoint_def (d : Type*) (M : ℕ) (k : d → Fin M) :
    torusGridPoint d M k = fun i ↦ (((k i : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) := rfl

/-- Pointwise evaluation of `UnitAddTorus.torusGridPoint`. -/
@[simp, grind =]
theorem torusGridPoint_apply (d : Type*) (M : ℕ) (k : d → Fin M) (i : d) :
    torusGridPoint d M k i = (((k i : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) := rfl

/-- Finite `1 / M`-net on `UnitAddTorus d`. -/
@[expose] noncomputable def torusGridFinset (d : Type*) [Fintype d] (M : ℕ) :
    Finset (UnitAddTorus d) := by
  classical
  exact Finset.univ.image (torusGridPoint d M)

/-- Definitional unfolding of `UnitAddTorus.torusGridFinset`. -/
theorem torusGridFinset_def (d : Type*) [Fintype d] [DecidableEq d]
    [DecidableEq (UnitAddTorus d)] (M : ℕ) :
    torusGridFinset d M = Finset.univ.image (torusGridPoint d M) := by
  rw [torusGridFinset]
  convert rfl

/-- `UnitAddTorus.torusGridFinset d M` is nonempty whenever `1 ≤ M`. -/
theorem torusGridFinset_nonempty (d : Type*) [Fintype d] {M : ℕ} (hM : 1 ≤ M) :
    (torusGridFinset d M).Nonempty := by
  classical
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [torusGridFinset_def]
  exact Finset.image_nonempty.mpr Finset.univ_nonempty

variable {d : Type*} [Fintype d]

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sub_re, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im]
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * Real.sin (θ / 2) ^ 2 := by
      have hcs := Real.sin_sq_add_cos_sq (θ / 2)
      have h1 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul']
        linarith
      have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        simpa [two_mul] using Real.sin_two_mul (θ / 2)
      calc (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ
          = (-2 * Real.sin (θ / 2) ^ 2) ^ 2 +
              (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) ^ 2 := by rw [h1, h2]; ring
        _ = 4 * Real.sin (θ / 2) ^ 2 * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by ring
        _ = 4 * Real.sin (θ / 2) ^ 2 := by rw [hcs, mul_one]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    nlinarith [sq_abs θ]
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

private lemma norm_finset_prod_sub_one_le {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    ‖(∏ i ∈ s, z i) - 1‖ ≤ ∑ i ∈ s, ‖z i - 1‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha1 : ‖z a‖ = 1 := hz a (Finset.mem_insert_self a s)
    have hs1 : ∀ i ∈ s, ‖z i‖ = 1 := fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)
    have hmul : z a * (∏ i ∈ s, z i) - 1 = (z a - 1) * (∏ i ∈ s, z i) + ((∏ i ∈ s, z i) - 1) := by
      ring
    have hprod1 : ‖∏ i ∈ s, z i‖ = 1 := by
      rw [norm_prod]; exact Finset.prod_eq_one fun i hi ↦ hs1 i hi
    calc ‖z a * (∏ i ∈ s, z i) - 1‖
        ≤ ‖(z a - 1) * (∏ i ∈ s, z i)‖ + ‖(∏ i ∈ s, z i) - 1‖ := hmul ▸ norm_add_le _ _
      _ = ‖z a - 1‖ + ‖(∏ i ∈ s, z i) - 1‖ := by rw [norm_mul, hprod1, mul_one]
      _ ≤ ‖z a - 1‖ + ∑ i ∈ s, ‖z i - 1‖ := add_le_add_right (ih hs1) _

private lemma exists_addCircle_grid_close (t : UnitAddCircle) {M : ℕ} (hM : 1 ≤ M) :
    ∃ k : Fin M, ∃ δ : ℝ, |δ| ≤ (M : ℝ)⁻¹ ∧ t + (((k : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) =
      (δ : UnitAddCircle) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  let r : ℝ := (AddCircle.equivIco (1 : ℝ) 0 t).1
  have hr_mem : r ∈ Set.Ico (0 : ℝ) 1 := by
    simpa [r] using (AddCircle.equivIco (1 : ℝ) 0 t).2
  have ht_eq : (r : UnitAddCircle) = t := by
    simp [r]
  by_cases hr0 : r = 0
  · refine ⟨⟨0, hM⟩, 0, by simp, ?_⟩
    rw [← ht_eq, hr0]; simp
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_mem.1 (Ne.symm hr0)
    have hr1 : r < 1 := by simpa using hr_mem.2
    let k0 : ℕ := Nat.floor ((M : ℝ) * (1 - r))
    have hk0_lt : k0 < M := by
      rw [Nat.floor_lt (mul_nonneg hM0.le (by linarith))]
      nlinarith
    refine ⟨⟨k0, hk0_lt⟩, r + (k0 : ℝ) / (M : ℝ) - 1, ?_, ?_⟩
    · have hk0_le : (k0 : ℝ) ≤ (M : ℝ) * (1 - r) := Nat.floor_le (by positivity)
      have hk0_gt : (M : ℝ) * (1 - r) < (k0 : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlo : -((M : ℝ)⁻¹) < r + (k0 : ℝ) / (M : ℝ) - 1 := by
        have hdiv : 1 - r - (M : ℝ)⁻¹ < (k0 : ℝ) / (M : ℝ) := by
          rw [lt_div_iff₀ hM0]
          have : (1 - r - (M : ℝ)⁻¹) * (M : ℝ) = (M : ℝ) * (1 - r) - 1 := by
            field_simp [hM0.ne']
          linarith
        linarith
      have hhi : r + (k0 : ℝ) / (M : ℝ) - 1 ≤ (M : ℝ)⁻¹ := by
        have hdiv : (k0 : ℝ) / (M : ℝ) ≤ 1 - r :=
          (div_le_iff₀ hM0).mpr (hk0_le.trans_eq (mul_comm _ _))
        linarith [(inv_pos.mpr hM0).le]
      exact abs_le.mpr ⟨hlo.le, hhi⟩
    · rw [← ht_eq]
      have hper : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period (1 : ℝ)
      have hsub1 : ((r + (k0 : ℝ) / (M : ℝ) - 1 : ℝ) : UnitAddCircle) =
          ((r + (k0 : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) := by
        rw [AddCircle.coe_sub, hper, sub_zero]
      rw [hsub1, AddCircle.coe_add]

private lemma exists_torusGridPoint_mFourier_close (x : UnitAddTorus d) {M : ℕ} (hM : 1 ≤ M) :
    ∃ y ∈ torusGridFinset d M, ∀ ξ : d → ℤ,
      ‖mFourier ξ (x + y) - 1‖ ≤ 2 * Real.pi * (∑ i : d, |(ξ i : ℝ)|) / (M : ℝ) := by
  classical
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  choose k δ hδ_abs hδ_eq using fun i : d ↦ exists_addCircle_grid_close (x i) hM
  refine ⟨torusGridPoint d M k, ?_, fun ξ ↦ ?_⟩
  · rw [torusGridFinset_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  · have hprod : mFourier ξ (x + torusGridPoint d M k) =
        ∏ i : d, Complex.exp ((2 * Real.pi * (ξ i : ℝ) * δ i : ℝ) * Complex.I) := by
      simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, torusGridPoint_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hδ_eq i, fourier_coe_apply]
      congr 1; push_cast; ring
    rw [hprod]
    refine (norm_finset_prod_sub_one_le Finset.univ _ fun i _ ↦ ?_).trans ?_
    · rw [Complex.norm_exp_ofReal_mul_I]
    · calc ∑ i : d, ‖Complex.exp ((2 * Real.pi * (ξ i : ℝ) * δ i : ℝ) * Complex.I) - 1‖
          ≤ ∑ i : d, |2 * Real.pi * (ξ i : ℝ) * δ i| :=
            Finset.sum_le_sum fun i _ ↦ norm_exp_ofReal_mul_I_sub_one_le _
        _ ≤ ∑ i : d, (2 * Real.pi * |(ξ i : ℝ)|) / (M : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (hδ_abs i) (by positivity)
        _ = 2 * Real.pi * (∑ i : d, |(ξ i : ℝ)|) / (M : ℝ) := by
            rw [← Finset.sum_div, ← Finset.mul_sum]

/-- Membership characterization for `UnitAddTorus.torusGridFinset`. -/
theorem mem_torusGridFinset {M : ℕ} {x : UnitAddTorus d} :
    x ∈ torusGridFinset d M ↔ ∃ k : d → Fin M, torusGridPoint d M k = x := by
  classical
  rw [torusGridFinset_def, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]

/-- Given a finite frequency set `F`, there exists a finite grid `torusGridFinset d M` (`1 ≤ M`)
whose points approximate the uniform norm of every `F`-polynomial within a factor of `2`. -/
theorem exists_torusGridFinset_norm_le (F : Finset (d → ℤ)) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (a : (d → ℤ) → ℂ),
      ∃ y ∈ torusGridFinset d M, ‖trigPolyMap F a‖ ≤ 2 * ‖trigPolyMap F a y‖ := by
  let R : ℝ := ∑ ξ ∈ F, 2 * Real.pi * (∑ i : d, |(ξ i : ℝ)|)
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ by positivity
  let M : ℕ := Nat.ceil (2 * R) + 1
  have hM : 1 ≤ M := Nat.le_add_left 1 _
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hMR : R / (M : ℝ) ≤ 1 / 2 := by
    have hceil : 2 * R ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rw [div_le_iff₀ hM0]; linarith
  refine ⟨M, hM, fun a ↦ ?_⟩
  have hne : (torusGridFinset d M).Nonempty := torusGridFinset_nonempty d hM
  let S : ℝ := (torusGridFinset d M).sup' hne (fun y ↦ ‖trigPolyMap F a y‖)
  have hS0 : 0 ≤ S := by
    obtain ⟨y₀, hy₀⟩ := hne
    exact (norm_nonneg _).trans (Finset.le_sup' (fun y ↦ ‖trigPolyMap F a y‖) hy₀)
  have hpt : ∀ x : UnitAddTorus d,
      ‖trigPolyMap F a x‖ ≤ S + (1 / 2 : ℝ) * ‖trigPolyMap F a‖ := fun x ↦ by
    obtain ⟨y, hy, hclose⟩ := exists_torusGridPoint_mFourier_close (-x) hM
    have hyS : ‖trigPolyMap F a y‖ ≤ S := Finset.le_sup' (fun z ↦ ‖trigPolyMap F a z‖) hy
    have hdiff : ‖trigPolyMap F a x - trigPolyMap F a y‖ ≤
        (1 / 2 : ℝ) * ‖trigPolyMap F a‖ := by
      rw [trigPolyMap_apply, trigPolyMap_apply, ← Finset.sum_sub_distrib]
      refine (norm_sum_le F _).trans ?_
      calc ∑ ξ ∈ F, ‖a ξ * mFourier ξ x - a ξ * mFourier ξ y‖
          = ∑ ξ ∈ F, ‖a ξ‖ * ‖mFourier ξ (-x + y) - 1‖ := by
            refine Finset.sum_congr rfl fun ξ _ ↦ ?_
            have hm : mFourier ξ x - mFourier ξ y =
                -mFourier ξ x * (mFourier ξ (-x + y) - 1) := by
              calc mFourier ξ x - mFourier ξ y
                  = mFourier ξ x - mFourier ξ (x + (-x + y)) := by rw [add_neg_cancel_left]
                _ = -mFourier ξ x * (mFourier ξ (-x + y) - 1) := by
                    rw [mFourier_add_apply]; ring
            rw [← mul_sub, hm, norm_mul, norm_mul, norm_neg, norm_mFourier_apply, one_mul]
        _ ≤ ∑ ξ ∈ F, ‖trigPolyMap F a‖ * (2 * Real.pi * (∑ i : d, |(ξ i : ℝ)|) / (M : ℝ)) := by
            refine Finset.sum_le_sum fun ξ hξ ↦ mul_le_mul (norm_coeff_le_norm_trigPolyMap a hξ)
              (hclose ξ) (norm_nonneg _) (norm_nonneg _)
        _ = ‖trigPolyMap F a‖ * (R / (M : ℝ)) := by
            dsimp only [R]
            rw [Finset.sum_div, Finset.mul_sum]
        _ ≤ ‖trigPolyMap F a‖ * (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hMR (norm_nonneg _)
        _ = (1 / 2 : ℝ) * ‖trigPolyMap F a‖ := mul_comm _ _
    calc ‖trigPolyMap F a x‖
        = ‖trigPolyMap F a y + (trigPolyMap F a x - trigPolyMap F a y)‖ := by ring_nf
      _ ≤ ‖trigPolyMap F a y‖ + ‖trigPolyMap F a x - trigPolyMap F a y‖ := norm_add_le _ _
      _ ≤ S + (1 / 2 : ℝ) * ‖trigPolyMap F a‖ := add_le_add hyS hdiff
  have hnorm : ‖trigPolyMap F a‖ ≤ S + (1 / 2 : ℝ) * ‖trigPolyMap F a‖ :=
    (ContinuousMap.norm_le _ (by positivity)).mpr hpt
  have h2S : ‖trigPolyMap F a‖ ≤ 2 * S := by linarith
  obtain ⟨y, hy, hyS⟩ := Finset.exists_mem_eq_sup' hne (fun z ↦ ‖trigPolyMap F a z‖)
  exact ⟨y, hy, h2S.trans_eq (by dsimp only [S]; rw [hyS])⟩

private lemma exists_torusGridPoint_re_ge (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ x : UnitAddTorus d, ∃ y ∈ torusGridFinset d M,
      (1 / 2 : ℝ) * (∑ ξ ∈ F, ‖c ξ‖) ≤
        (trigPolyMap F (fun ξ ↦ (‖c ξ‖ : ℂ)) (x + y)).re := by
  by_cases hsum0 : ∑ ξ ∈ F, ‖c ξ‖ = 0
  · refine ⟨1, le_rfl, fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := torusGridFinset_nonempty d (M := 1) le_rfl
    have hc0 : ∀ ξ ∈ F, ‖c ξ‖ = 0 := fun ξ hξ ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)).1 hsum0 ξ hξ
    refine ⟨y, hy, ?_⟩
    rw [hsum0, mul_zero, trigPolyMap_apply, Complex.re_sum]
    have hz : ∑ ξ ∈ F, ((‖c ξ‖ : ℂ) * mFourier ξ (x + y)).re = 0 :=
      Finset.sum_eq_zero fun ξ hξ ↦ by simp [hc0 ξ hξ]
    linarith
  · have hsum_pos : 0 < ∑ ξ ∈ F, ‖c ξ‖ :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Ne.symm hsum0)
    set R : ℝ := ∑ ξ ∈ F, ‖c ξ‖ * (2 * Real.pi * ∑ i : d, |(ξ i : ℝ)|)
    have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ by positivity
    set M : ℕ := Nat.ceil (2 * R / (∑ ξ ∈ F, ‖c ξ‖)) + 1
    have hM1 : 1 ≤ M := Nat.le_add_left 1 _
    have hM_ge : 2 * R / (∑ ξ ∈ F, ‖c ξ‖) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
    refine ⟨M, hM1, fun x ↦ ?_⟩
    obtain ⟨y, hy, hclose⟩ := exists_torusGridPoint_mFourier_close x hM1
    refine ⟨y, hy, ?_⟩
    have hdiff : ‖trigPolyMap F (fun ξ ↦ (‖c ξ‖ : ℂ)) (x + y) -
        ∑ ξ ∈ F, (‖c ξ‖ : ℂ)‖ ≤ R / (M : ℝ) := by
      rw [trigPolyMap_apply, ← Finset.sum_sub_distrib]
      refine (norm_sum_le F _).trans ?_
      calc ∑ ξ ∈ F, ‖(‖c ξ‖ : ℂ) * mFourier ξ (x + y) - (‖c ξ‖ : ℂ)‖
          = ∑ ξ ∈ F, ‖c ξ‖ * ‖mFourier ξ (x + y) - 1‖ := by
            refine Finset.sum_congr rfl fun ξ _ ↦ ?_
            rw [show (‖c ξ‖ : ℂ) * mFourier ξ (x + y) - (‖c ξ‖ : ℂ) =
              (‖c ξ‖ : ℂ) * (mFourier ξ (x + y) - 1) by ring, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        _ ≤ ∑ ξ ∈ F, ‖c ξ‖ * (2 * Real.pi * (∑ i : d, |(ξ i : ℝ)|) / (M : ℝ)) :=
            Finset.sum_le_sum fun ξ _ ↦ mul_le_mul_of_nonneg_left (hclose ξ) (norm_nonneg _)
        _ = R / (M : ℝ) := by
            simp_rw [mul_div_assoc', ← Finset.sum_div, R]
    have hR_le : R / (M : ℝ) ≤ (1 / 2 : ℝ) * ∑ ξ ∈ F, ‖c ξ‖ := by
      rw [div_le_iff₀ hM0]
      have h1 := (div_le_iff₀ hsum_pos).mp hM_ge
      linarith
    have hre_sum : (∑ ξ ∈ F, (‖c ξ‖ : ℂ)).re = ∑ ξ ∈ F, ‖c ξ‖ := by
      rw [Complex.re_sum]; simp
    have hre_diff : |(trigPolyMap F (fun ξ ↦ (‖c ξ‖ : ℂ)) (x + y)).re -
        ∑ ξ ∈ F, ‖c ξ‖| ≤ (1 / 2 : ℝ) * ∑ ξ ∈ F, ‖c ξ‖ := by
      rw [← hre_sum, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (hdiff.trans (hR_le.trans_eq (by rw [hre_sum])))
    linarith [(abs_le.mp hre_diff).1]

end TorusNet

section GaussianSidon

variable {d : Type*} [Fintype d]

/-- Complex standard Gaussian weight `g (ξ, 0) + I * g (ξ, 1)` induced by a vector
`g : EuclideanSpace ℝ (F × Fin 2)`. -/
@[expose] noncomputable def complexGaussCoeff (F : Finset (d → ℤ))
    (g : EuclideanSpace ℝ (F × Fin 2)) (η : d → ℤ) : ℂ :=
  if h : η ∈ F then (g (⟨η, h⟩, 0) : ℂ) + Complex.I * (g (⟨η, h⟩, 1) : ℂ) else 0

/-- Definitional unfolding of `UnitAddTorus.complexGaussCoeff`. -/
theorem complexGaussCoeff_def (F : Finset (d → ℤ)) (g : EuclideanSpace ℝ (F × Fin 2))
    (η : d → ℤ) :
    complexGaussCoeff F g η =
      if h : η ∈ F then (g (⟨η, h⟩, 0) : ℂ) + Complex.I * (g (⟨η, h⟩, 1) : ℂ) else 0 := rfl

/-- Vanishing of `UnitAddTorus.complexGaussCoeff` outside the finite support `F`. -/
@[simp, grind =]
theorem complexGaussCoeff_apply_of_notMem {F : Finset (d → ℤ)}
    (g : EuclideanSpace ℝ (F × Fin 2)) {η : d → ℤ} (hη : η ∉ F) :
    complexGaussCoeff F g η = 0 := by
  rw [complexGaussCoeff_def, dite_eq_right hη]

/-- Zero Gaussian vector produces zero `UnitAddTorus.complexGaussCoeff`. -/
@[simp, grind =]
theorem complexGaussCoeff_zero (F : Finset (d → ℤ)) (η : d → ℤ) :
    complexGaussCoeff F 0 η = 0 := by
  simp [complexGaussCoeff_def]

private lemma complexGaussCoeff_mem {F : Finset (d → ℤ)} (g : EuclideanSpace ℝ (F × Fin 2))
    (ξ : F) :
    complexGaussCoeff F g ξ.1 = (g (ξ, 0) : ℂ) + Complex.I * (g (ξ, 1) : ℂ) := by
  rw [complexGaussCoeff_def]
  exact dite_eq_left ξ.2

/-- Explicit positive constant `36 * √(exp 1) * max C 1 * ferniqueTalagrandUpperConst` in the
Gaussian random Sidon inequality. -/
@[expose] noncomputable def gaussianSidonConst (C : ℝ) : ℝ :=
  36 * Real.sqrt (Real.exp 1) * max C 1 * ProbabilityTheory.ferniqueTalagrandUpperConst

/-- Definitional unfolding of `UnitAddTorus.gaussianSidonConst`. -/
theorem gaussianSidonConst_def (C : ℝ) :
    gaussianSidonConst C =
      36 * Real.sqrt (Real.exp 1) * max C 1 * ProbabilityTheory.ferniqueTalagrandUpperConst := rfl

/-- `UnitAddTorus.gaussianSidonConst C` is strictly positive for all `C : ℝ`. -/
theorem gaussianSidonConst_pos (C : ℝ) : 0 < gaussianSidonConst C := by
  rw [gaussianSidonConst_def]
  have h1 : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have h2 : 0 < ProbabilityTheory.ferniqueTalagrandUpperConst :=
    ProbabilityTheory.ferniqueTalagrandUpperConst_pos
  positivity

private noncomputable def embedTorusAbs (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ)
    (y : UnitAddTorus d) : EuclideanSpace ℝ (F × Fin 2) :=
  WithLp.toLp 2 fun p : F × Fin 2 ↦
    if p.2 = 0 then ‖c p.1.1‖ * (mFourier p.1.1 y).re else -(‖c p.1.1‖ * (mFourier p.1.1 y).im)

private noncomputable def embedTorusC (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ)
    (y : UnitAddTorus d) : EuclideanSpace ℝ (F × Fin 2) :=
  WithLp.toLp 2 fun p : F × Fin 2 ↦
    if p.2 = 0 then (c p.1.1 * mFourier p.1.1 y).re else -(c p.1.1 * mFourier p.1.1 y).im

private lemma trigPolyRe_embedTorusAbs (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ)
    (y x : UnitAddTorus d) :
    trigPolyRe F (embedTorusAbs F c y) x =
      (trigPolyMap F (fun ξ ↦ (‖c ξ‖ : ℂ)) (x + y)).re := by
  classical
  rw [trigPolyRe, trigPolyMap_apply, Complex.re_sum, ← Finset.sum_coe_sort F]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have h01 : ((1 : Fin 2) = 0) = False := by decide
  simp only [embedTorusAbs, ↓reduceIte, h01, mFourier_add_apply, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private lemma dist_embedTorusAbs_eq_dist_embedTorusC (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ)
    (y₁ y₂ : UnitAddTorus d) :
    dist (embedTorusAbs F c y₁) (embedTorusAbs F c y₂) =
      dist (embedTorusC F c y₁) (embedTorusC F c y₂) := by
  have hsq : ‖embedTorusAbs F c y₁ - embedTorusAbs F c y₂‖ ^ 2 =
      ‖embedTorusC F c y₁ - embedTorusC F c y₂‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    have h01 : ((1 : Fin 2) = 0) = False := by decide
    simp only [PiLp.sub_apply, embedTorusAbs, embedTorusC, ↓reduceIte, h01]
    have h1 : (‖c ξ.1‖ * (mFourier ξ.1 y₁).re - ‖c ξ.1‖ * (mFourier ξ.1 y₂).re) ^ 2 +
        (-(‖c ξ.1‖ * (mFourier ξ.1 y₁).im) - -(‖c ξ.1‖ * (mFourier ξ.1 y₂).im)) ^ 2 =
        ‖c ξ.1‖ ^ 2 * ‖mFourier ξ.1 y₁ - mFourier ξ.1 y₂‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq (mFourier ξ.1 y₁ - mFourier ξ.1 y₂), Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      ring
    have h2 : ((c ξ.1 * mFourier ξ.1 y₁).re - (c ξ.1 * mFourier ξ.1 y₂).re) ^ 2 +
        (-(c ξ.1 * mFourier ξ.1 y₁).im - -(c ξ.1 * mFourier ξ.1 y₂).im) ^ 2 =
        ‖c ξ.1 * (mFourier ξ.1 y₁ - mFourier ξ.1 y₂)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq (c ξ.1 * (mFourier ξ.1 y₁ - mFourier ξ.1 y₂)),
        Complex.normSq_apply]
      simp only [mul_sub, Complex.sub_re, Complex.sub_im]
      ring
    rw [h1, h2, norm_mul, mul_pow]
  rw [dist_eq_norm, dist_eq_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma inner_embedTorusC_eq (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ)
    (y : UnitAddTorus d) (g : EuclideanSpace ℝ (F × Fin 2)) :
    ⟪embedTorusC F c y, g⟫ =
      (trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ) y).re := by
  classical
  rw [PiLp.inner_apply]
  simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [trigPolyMap_apply, Complex.re_sum, ← Finset.sum_coe_sort F]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have h01 : ((1 : Fin 2) = 0) = False := by decide
  simp only [embedTorusC, complexGaussCoeff_mem g ξ, ↓reduceIte, h01,
    RCLike.inner_apply, conj_trivial]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.add_im]
  ring

private lemma continuous_norm_trigPolyMap_gauss (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) :
    Continuous (fun g : EuclideanSpace ℝ (F × Fin 2) ↦
      ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖) := by
  let L : ℝ := ∑ ξ : F, 2 * ‖c ξ.1‖
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / (L + 1), div_pos hε (by positivity), fun {g} hg ↦ ?_⟩
  have hdiff : |‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖ -
      ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g₀ ξ)‖| ≤
      ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ) -
        trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g₀ ξ)‖ :=
    abs_norm_sub_norm_le _ _
  have hpoly : ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ) -
      trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g₀ ξ)‖ ≤ L * dist g g₀ := by
    refine (ContinuousMap.norm_le _ (mul_nonneg hL dist_nonneg)).mpr fun y ↦ ?_
    rw [ContinuousMap.sub_apply, trigPolyMap_apply, trigPolyMap_apply, ← Finset.sum_sub_distrib,
      ← Finset.sum_coe_sort F]
    refine (norm_sum_le Finset.univ _).trans ?_
    calc ∑ ξ : F, ‖c ξ.1 * complexGaussCoeff F g ξ.1 * mFourier ξ.1 y -
            c ξ.1 * complexGaussCoeff F g₀ ξ.1 * mFourier ξ.1 y‖
        = ∑ ξ : F, ‖c ξ.1‖ * ‖complexGaussCoeff F g ξ.1 - complexGaussCoeff F g₀ ξ.1‖ := by
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [show c ξ.1 * complexGaussCoeff F g ξ.1 * mFourier ξ.1 y -
              c ξ.1 * complexGaussCoeff F g₀ ξ.1 * mFourier ξ.1 y =
              c ξ.1 * (complexGaussCoeff F g ξ.1 - complexGaussCoeff F g₀ ξ.1) *
                mFourier ξ.1 y by ring,
            norm_mul, norm_mul, norm_mFourier_apply, mul_one]
      _ ≤ ∑ ξ : F, ‖c ξ.1‖ * (2 * dist g g₀) := by
          refine Finset.sum_le_sum fun ξ _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [complexGaussCoeff_mem g ξ, complexGaussCoeff_mem g₀ ξ]
          have hsub : ((g (ξ, 0) : ℂ) + Complex.I * (g (ξ, 1) : ℂ)) -
              ((g₀ (ξ, 0) : ℂ) + Complex.I * (g₀ (ξ, 1) : ℂ)) =
              ((g (ξ, 0) - g₀ (ξ, 0) : ℝ) : ℂ) +
                Complex.I * ((g (ξ, 1) - g₀ (ξ, 1) : ℝ) : ℂ) := by
            push_cast; ring
          rw [hsub]
          have h0 : |g (ξ, 0) - g₀ (ξ, 0)| ≤ dist g g₀ := by
            rw [← PiLp.sub_apply, dist_eq_norm]
            exact PiLp.norm_apply_le (g - g₀) (ξ, 0)
          have h1 : |g (ξ, 1) - g₀ (ξ, 1)| ≤ dist g g₀ := by
            rw [← PiLp.sub_apply, dist_eq_norm]
            exact PiLp.norm_apply_le (g - g₀) (ξ, 1)
          calc ‖((g (ξ, 0) - g₀ (ξ, 0) : ℝ) : ℂ) +
                Complex.I * ((g (ξ, 1) - g₀ (ξ, 1) : ℝ) : ℂ)‖
              ≤ ‖((g (ξ, 0) - g₀ (ξ, 0) : ℝ) : ℂ)‖ +
                  ‖Complex.I * ((g (ξ, 1) - g₀ (ξ, 1) : ℝ) : ℂ)‖ := norm_add_le _ _
            _ = |g (ξ, 0) - g₀ (ξ, 0)| + |g (ξ, 1) - g₀ (ξ, 1)| := by
                rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ dist g g₀ + dist g g₀ := add_le_add h0 h1
            _ = 2 * dist g g₀ := by ring
      _ = L * dist g g₀ := by
          simp_rw [L, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlt : L * dist g g₀ < ε := by
    have h1 : L * dist g g₀ ≤ L * (ε / (L + 1)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hg) hL
    have h2 : L * (ε / (L + 1)) < (L + 1) * (ε / (L + 1)) :=
      mul_lt_mul_of_pos_right (lt_add_one L) (div_pos hε (by linarith))
    have h3 : (L + 1) * (ε / (L + 1)) = ε := mul_div_cancel₀ _ (by positivity)
    linarith
  exact (hdiff.trans hpoly).trans_lt hlt

private lemma integrable_finset_sup'_local {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hfun : (fun ω ↦ (insert a s).sup' hs (fun i ↦ f i ω)) =
          fun ω ↦ max (f a ω) (s.sup' hne (fun i ↦ f i ω)) := by
        ext ω; exact Finset.sup'_insert hne _
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).sup
        (ih hne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_norm_trigPolyMap_gauss (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) :
    Integrable (fun g : EuclideanSpace ℝ (F × Fin 2) ↦
      ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖)
      (stdGaussian (EuclideanSpace ℝ (F × Fin 2))) := by
  classical
  let dom : EuclideanSpace ℝ (F × Fin 2) → ℝ := fun g ↦
    ∑ ξ : F, ‖c ξ.1‖ * (|g (ξ, 0)| + |g (ξ, 1)|)
  have hinner_int (p : F × Fin 2) :
      Integrable (fun g : EuclideanSpace ℝ (F × Fin 2) ↦ ⟪EuclideanSpace.single p (1 : ℝ), g⟫)
        (stdGaussian (EuclideanSpace ℝ (F × Fin 2))) :=
    IsGaussian.integrable_dual (stdGaussian _) (innerSL ℝ (EuclideanSpace.single p (1 : ℝ)))
  have hdom : Integrable dom (stdGaussian (EuclideanSpace ℝ (F × Fin 2))) := by
    refine integrable_finsetSum Finset.univ fun ξ _ ↦ Integrable.const_mul ?_ _
    have h0 : Integrable (fun g : EuclideanSpace ℝ (F × Fin 2) ↦ |g (ξ, 0)|)
        (stdGaussian (EuclideanSpace ℝ (F × Fin 2))) := by
      simpa [EuclideanSpace.inner_single_left] using (hinner_int (ξ, 0)).abs
    have h1 : Integrable (fun g : EuclideanSpace ℝ (F × Fin 2) ↦ |g (ξ, 1)|)
        (stdGaussian (EuclideanSpace ℝ (F × Fin 2))) := by
      simpa [EuclideanSpace.inner_single_left] using (hinner_int (ξ, 1)).abs
    exact (h0.add h1).congr (ae_of_all _ fun _ ↦ rfl)
  refine hdom.mono' (continuous_norm_trigPolyMap_gauss F c).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (ContinuousMap.norm_le _ (Finset.sum_nonneg fun _ _ ↦ by positivity)).mpr fun y ↦ ?_
  rw [trigPolyMap_apply, ← Finset.sum_coe_sort F]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun ξ _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_mFourier_apply, mul_one, complexGaussCoeff_mem g ξ]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖(g (ξ, 0) : ℂ) + Complex.I * (g (ξ, 1) : ℂ)‖
      ≤ ‖(g (ξ, 0) : ℂ)‖ + ‖Complex.I * (g (ξ, 1) : ℂ)‖ := norm_add_le _ _
    _ = |g (ξ, 0)| + |g (ξ, 1)| := by
        rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]

/-- **Pisier's Gaussian random Sidon theorem (1978)**: if `S ⊆ (d → ℤ)` satisfies `0 ∉ S` and
`HasSubgaussianLambdaWith S C`, then every finite `S`-polynomial satisfies the Gaussian random
Sidon lower bound with constant `UnitAddTorus.gaussianSidonConst C`. -/
theorem HasSubgaussianLambdaWith.gaussian_sidon {S : Set (d → ℤ)} {C : ℝ}
    (hS : HasSubgaussianLambdaWith S C) (h0 : (0 : d → ℤ) ∉ S)
    (F : Finset (d → ℤ)) (hF : (F : Set (d → ℤ)) ⊆ S) (c : (d → ℤ) → ℂ) :
    ∑ ξ ∈ F, ‖c ξ‖ ≤ gaussianSidonConst C *
      ∫ g : EuclideanSpace ℝ (F × Fin 2),
        ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖
        ∂stdGaussian (EuclideanSpace ℝ (F × Fin 2)) := by
  classical
  by_cases hsum0 : ∑ ξ ∈ F, ‖c ξ‖ = 0
  · rw [hsum0]
    refine mul_nonneg (gaussianSidonConst_pos C).le (integral_nonneg fun _ ↦ norm_nonneg _)
  have hC1 : 1 ≤ max C 1 := le_max_right C 1
  have hSC1 : HasSubgaussianLambdaWith S (max C 1) := hS.mono_const (le_max_left C 1)
  have h0F : (0 : d → ℤ) ∉ F := fun hmem ↦ h0 (hF hmem)
  obtain ⟨M, hM, hnet⟩ := exists_torusGridPoint_re_ge F c
  let D : Finset (UnitAddTorus d) := torusGridFinset d M
  have hD : D.Nonempty := torusGridFinset_nonempty d hM
  let E := EuclideanSpace ℝ (F × Fin 2)
  let T : Finset E := D.image (embedTorusAbs F c)
  have hT : T.Nonempty := Finset.image_nonempty.mpr hD
  obtain ⟨y₀, hy₀⟩ := id hD
  have hx₀ : embedTorusAbs F c y₀ ∈ T := Finset.mem_image_of_mem _ hy₀
  have hlow : ∀ x : UnitAddTorus d,
      (1 / 2 : ℝ) * ∑ ξ ∈ F, ‖c ξ‖ ≤ T.sup' hT (fun v ↦ trigPolyRe F v x) := fun x ↦ by
    obtain ⟨y, hy, hyre⟩ := hnet x
    refine hyre.trans ?_
    rw [← trigPolyRe_embedTorusAbs F c y x]
    exact Finset.le_sup' (fun v ↦ trigPolyRe F v x) (Finset.mem_image_of_mem _ hy)
  have hint_low : (1 / 2 : ℝ) * ∑ ξ ∈ F, ‖c ξ‖ ≤
      ∫ x : UnitAddTorus d, T.sup' hT (fun v ↦ trigPolyRe F v x) ∂haarMeasure d := by
    have hint_sup : Integrable (fun x : UnitAddTorus d ↦ T.sup' hT (fun v ↦ trigPolyRe F v x))
        (haarMeasure d) :=
      integrable_finset_sup'_local hT fun v _ ↦ integrable_trigPolyRe F v
    calc (1 / 2 : ℝ) * ∑ ξ ∈ F, ‖c ξ‖
        = ∫ _x : UnitAddTorus d, (1 / 2 : ℝ) * ∑ ξ ∈ F, ‖c ξ‖ ∂haarMeasure d := by simp
      _ ≤ ∫ x : UnitAddTorus d, T.sup' hT (fun v ↦ trigPolyRe F v x) ∂haarMeasure d :=
          integral_mono (integrable_const _) hint_sup hlow
  let scale : ℝ := Real.sqrt (Real.exp 1) * max C 1
  have hscale : 0 ≤ scale := by positivity
  have htail := (hasSubgaussianTailOn_trigPolyRe hC1 hSC1 hF).mono_set (Set.subset_univ (T : Set E))
  have hfin : ennrealGamma2 (T : Set E) (fun v w ↦ scale * dist v w) ≠ ⊤ := by
    rw [ennrealGamma2_const_mul _ _ hscale]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (isPseudoQuasiMetric_dist.ennrealGamma2_lt_top_of_finite T.finite_toSet).ne
  have hchain : ∫ x : UnitAddTorus d, T.sup' hT (fun v ↦ trigPolyRe F v x) ∂haarMeasure d ≤
      6 * (1 + Real.sqrt (Real.log (max (Real.exp 1) 2))) *
        gamma2 (T : Set E) (fun v w ↦ scale * dist v w) :=
    integral_sup'_le_gamma2_of_centered hT hx₀ (Real.exp_pos 1).le
      (fun v _ ↦ (continuous_trigPolyRe F v).aemeasurable)
      (integrable_trigPolyRe F _) (integral_trigPolyRe_eq_zero h0F _) htail hfin
  have hlog : 6 * (1 + Real.sqrt (Real.log (max (Real.exp 1) 2))) = 12 := by
    have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [max_eq_left hexp2, Real.log_exp, Real.sqrt_one]; norm_num
  have hgamma : gamma2 (T : Set E) (fun v w ↦ scale * dist v w) ≤
      scale * ProbabilityTheory.ferniqueTalagrandUpperConst *
        ProbabilityTheory.gaussianWidthFinset T := by
    rw [gamma2_const_mul _ _ hscale]
    exact (mul_le_mul_of_nonneg_left (ProbabilityTheory.gamma2_le_const_mul_gaussianWidthFinset T)
      hscale).trans_eq (mul_assoc _ _ _).symm
  let e : Fin D.card ≃ D := D.equivFin.symm
  have hDpos : 0 < D.card := Finset.card_pos.mpr hD
  have : NeZero D.card := ⟨hDpos.ne'⟩
  have hsup_eq : ∀ g : E, T.sup' hT (fun v ↦ ⟪v, g⟫) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪embedTorusAbs F c (e i).1, g⟫) := fun g ↦ by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hT _ fun v hv ↦ ?_
      rw [Finset.mem_image] at hv
      obtain ⟨y, hy, rfl⟩ := hv
      let i : Fin D.card := D.equivFin ⟨y, hy⟩
      have hei : (e i).1 = y := by simp [e, i]
      rw [← hei]
      exact Finset.le_sup' (fun j ↦ ⟪embedTorusAbs F c (e j).1, g⟫) (Finset.mem_univ i)
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      exact Finset.le_sup' (fun v ↦ ⟪v, g⟫) (Finset.mem_image_of_mem _ (e i).2)
  have hwidth_le : ProbabilityTheory.gaussianWidthFinset T ≤
      ∫ g : E, ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖ ∂stdGaussian E := by
    rw [ProbabilityTheory.gaussianWidthFinset_of_nonempty hT]
    simp_rw [hsup_eq]
    have hsud : ∫ g : E, Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ ⟪embedTorusAbs F c (e i).1, g⟫) ∂stdGaussian E ≤
        ∫ g : E, Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ ⟪embedTorusC F c (e i).1, g⟫) ∂stdGaussian E :=
      ProbabilityTheory.sudakov_fernique_le (fun i ↦ embedTorusAbs F c (e i).1)
        (fun i ↦ embedTorusC F c (e i).1)
        (fun i j ↦ (dist_embedTorusAbs_eq_dist_embedTorusC F c (e i).1 (e j).1).le)
    refine hsud.trans ?_
    refine integral_mono ?_ (integrable_norm_trigPolyMap_gauss F c) fun g ↦ ?_
    · exact integrable_finset_sup'_local Finset.univ_nonempty fun i _ ↦
        IsGaussian.integrable_dual (stdGaussian E) (innerSL ℝ (embedTorusC F c (e i).1))
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [inner_embedTorusC_eq]
      exact (Complex.re_le_norm _).trans ((trigPolyMap F _).norm_coe_le_norm _)
  rw [hlog] at hchain
  have hcomb := hint_low.trans (hchain.trans (mul_le_mul_of_nonneg_left hgamma (by norm_num)))
  have hcomb2 : ∑ ξ ∈ F, ‖c ξ‖ ≤
      24 * scale * ProbabilityTheory.ferniqueTalagrandUpperConst *
        ∫ g : E, ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖ ∂stdGaussian E := by
    have hmul2 : ∑ ξ ∈ F, ‖c ξ‖ = 2 * ((1 / 2 : ℝ) * ∑ ξ ∈ F, ‖c ξ‖) := by ring
    have hcomb' : (1 / 2 : ℝ) * ∑ ξ ∈ F, ‖c ξ‖ ≤
        12 * scale * ProbabilityTheory.ferniqueTalagrandUpperConst *
          ∫ g : E, ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖ ∂stdGaussian E := by
      refine hcomb.trans ?_
      have hsf : 0 ≤ scale * ProbabilityTheory.ferniqueTalagrandUpperConst :=
        mul_nonneg hscale ProbabilityTheory.ferniqueTalagrandUpperConst_pos.le
      calc 12 * (scale * ProbabilityTheory.ferniqueTalagrandUpperConst *
            ProbabilityTheory.gaussianWidthFinset T)
          ≤ 12 * (scale * ProbabilityTheory.ferniqueTalagrandUpperConst *
              ∫ g : E,
                ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖ ∂stdGaussian E) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwidth_le hsf) (by norm_num)
        _ = 12 * scale * ProbabilityTheory.ferniqueTalagrandUpperConst *
              ∫ g : E, ‖trigPolyMap F (fun ξ ↦ c ξ * complexGaussCoeff F g ξ)‖
                ∂stdGaussian E := by
            ring
    rw [hmul2]
    exact (mul_le_mul_of_nonneg_left hcomb' (by positivity)).trans_eq (by ring)
  have hconst :
      24 * scale * ProbabilityTheory.ferniqueTalagrandUpperConst ≤ gaussianSidonConst C := by
    dsimp [scale, gaussianSidonConst]
    have hnonneg : 0 ≤ Real.sqrt (Real.exp 1) * max C 1 *
        ProbabilityTheory.ferniqueTalagrandUpperConst := by
      have := ProbabilityTheory.ferniqueTalagrandUpperConst_pos
      positivity
    calc 24 * (Real.sqrt (Real.exp 1) * max C 1) * ProbabilityTheory.ferniqueTalagrandUpperConst
        = 24 * (Real.sqrt (Real.exp 1) * max C 1 *
            ProbabilityTheory.ferniqueTalagrandUpperConst) := by ring
      _ ≤ 36 * (Real.sqrt (Real.exp 1) * max C 1 *
            ProbabilityTheory.ferniqueTalagrandUpperConst) :=
          mul_le_mul_of_nonneg_right (by norm_num) hnonneg
      _ = 36 * Real.sqrt (Real.exp 1) * max C 1 *
            ProbabilityTheory.ferniqueTalagrandUpperConst := by ring
  exact hcomb2.trans (mul_le_mul_of_nonneg_right hconst
    (integral_nonneg fun _ ↦ norm_nonneg _))

end GaussianSidon

end UnitAddTorus
