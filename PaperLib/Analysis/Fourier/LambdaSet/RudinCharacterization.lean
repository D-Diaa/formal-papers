module

public import PaperLib.Analysis.Fourier.LambdaSet.Basic

import PaperLib.Analysis.Fourier.LambdaSet.Extension
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Rudin's $L^p$–$L^q$ $\Lambda(p)$ Characterization and One-Dimensional Specialization

Develops Rudin's $L^p$–$L^q$ theory of $\Lambda(p)$ sets across the full exponent range
$0 < p < \infty$ and its one-dimensional `Set ℤ` specialization on $[0, 1]$, proved under
standard Lean axioms:

1. **Torus $L^p$ interpolation and Plancherel identity**: probability-measure exponent
   monotonicity, Littlewood log-convexity interpolation, and the finite Plancherel identity for
   `PaperLib.LambdaSet.torusLpNorm`.
2. **Rudin's $L^p$–$L^q$ $\Lambda(p)$ characterization**:
   `PaperLib.LambdaSet.IsRudinLambdaSetWithConst` and `PaperLib.LambdaSet.IsRudinLambdaSet`,
   finitely supported sequence reformulations, independence of $q \in (0, p)$, downward exponent
   monotonicity, equivalence with `PaperLib.LambdaSet.IsLambdaSet` for $p > 2$, triviality of the
   $L^p$–$\ell^2$ bound for $0 < p \le 2$, and failure of $\mathbb{Z}^d$ ($d \ge 1$) to be a Rudin
   $\Lambda(p)$ set for every $0 < p < \infty$.
3. **One-dimensional `Set ℤ` interface**: canonical embedding `PaperLib.LambdaSet.intVec1`,
   `PaperLib.LambdaSet.trigPoly1D`, `PaperLib.LambdaSet.torusLpNorm1D`, one-dimensional
   Riemann-sum convergence `PaperLib.LambdaSet.tendsto_riemannSum_Icc_zero_one`, and
   `PaperLib.LambdaSet.IsLambdaSet1D` with $L^p$–$L^q$ and $L^p$–$\ell^2$ equivalences.

## Main declarations

* `PaperLib.LambdaSet.torusLpNorm_mono_exponent`, `PaperLib.LambdaSet.torusLpNorm_interp_le`,
  `PaperLib.LambdaSet.integral_norm_trigPoly_sq`, `PaperLib.LambdaSet.torusLpNorm_two_trigPoly`:
  exponent monotonicity, log-convexity interpolation, and Plancherel identity on $[0, 1]^d$.
* `PaperLib.LambdaSet.IsRudinLambdaSetWithConst`, `PaperLib.LambdaSet.IsRudinLambdaSet`,
  `PaperLib.LambdaSet.isRudinLambdaSetWithConst_iff_finsupp`,
  `PaperLib.LambdaSet.isRudinLambdaSet_iff_finsupp`,
  `PaperLib.LambdaSet.isRudinLambdaSet_iff_forall_lt`,
  `PaperLib.LambdaSet.IsRudinLambdaSet.mono_exponent`,
  `PaperLib.LambdaSet.isRudinLambdaSetWithConst_two_iff_isLambdaSetWithConst`,
  `PaperLib.LambdaSet.isRudinLambdaSet_iff_isLambdaSet`,
  `PaperLib.LambdaSet.isLambdaSetWithConst_of_le_two`,
  `PaperLib.LambdaSet.not_isRudinLambdaSet_univ`:
  Rudin's $L^p$–$L^q$ $\Lambda(p)$ characterization across all $0 < p < \infty$.
* `PaperLib.LambdaSet.intVec1`, `PaperLib.LambdaSet.intVec1AddEquiv`,
  `PaperLib.LambdaSet.trigPoly1D`, `PaperLib.LambdaSet.torusLpNorm1D`,
  `PaperLib.LambdaSet.tendsto_riemannSum_Icc_zero_one`, `PaperLib.LambdaSet.IsLambdaSet1D`,
  `PaperLib.LambdaSet.isLambdaSet1D_iff`, `PaperLib.LambdaSet.isLambdaSet1D_iff_finsupp`,
  `PaperLib.LambdaSet.isLambdaSet1D_iff_forall_lt`, `PaperLib.LambdaSet.isLambdaSet1D_iff_l2`,
  `PaperLib.LambdaSet.isLambdaSet1D_iff_l2_finsupp`,
  `PaperLib.LambdaSet.isLambdaSet1D_iff_isLambdaSet`:
  canonical one-dimensional `Set ℤ` specialization and equivalences.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PaperLib.LambdaSet

/-! ### Torus $L^p$ monotonicity, log-convexity interpolation, and Plancherel identity -/

section TorusLpInterpolation

private lemma isProbabilityMeasure_restrict_unitCube (d : ℕ) :
    IsProbabilityMeasure (volume.restrict (unitCube d)) where
  measure_univ := by rw [Measure.restrict_apply_univ, volume_unitCube]

private lemma memLp_restrict_unitCube_of_continuous {d : ℕ} {F : (Fin d → ℝ) → ℂ}
    (hF : Continuous F) (r : ℝ≥0∞) :
    MemLp F r (volume.restrict (unitCube d)) := by
  have := isProbabilityMeasure_restrict_unitCube d
  obtain ⟨M, hM⟩ := (isCompact_unitCube d).exists_bound_of_continuousOn hF.continuousOn
  exact MemLp.of_bound hF.aestronglyMeasurable M
    (ae_restrict_of_forall_mem (measurableSet_unitCube d) hM)

private lemma lpNorm_restrict_unitCube_eq_torusLpNorm {d : ℕ} {r : ℝ} (hr : 0 < r)
    {F : (Fin d → ℝ) → ℂ} (hF : Continuous F) :
    lpNorm F (ENNReal.ofReal r) (volume.restrict (unitCube d)) = torusLpNorm d r F := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  rw [lpNorm_eq_integral_norm_rpow_toReal hr0 ENNReal.ofReal_ne_top hF.aestronglyMeasurable,
    ENNReal.toReal_ofReal hr.le, torusLpNorm_def, one_div]

private lemma integrableOn_norm_rpow_unitCube {d : ℕ} {s : ℝ} (hs : 0 < s)
    {F : (Fin d → ℝ) → ℂ} (hF : Continuous F) :
    IntegrableOn (fun t ↦ ‖F t‖ ^ s) (unitCube d) :=
  (hF.norm.rpow_const fun _ ↦ Or.inr hs.le).continuousOn.integrableOn_compact (isCompact_unitCube d)

/-- Probability-measure exponent monotonicity for `torusLpNorm`: for $0 < q \le p < \infty$ and
every continuous function $F \colon \mathbb{R}^d \to \mathbb{C}$,
$\|F\|_{L^q(\mathbb{T}^d)} \le \|F\|_{L^p(\mathbb{T}^d)}$. -/
theorem torusLpNorm_mono_exponent {d : ℕ} {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    {F : (Fin d → ℝ) → ℂ} (hF : Continuous F) :
    torusLpNorm d q F ≤ torusLpNorm d p F := by
  have := isProbabilityMeasure_restrict_unitCube d
  have hp : 0 < p := hq.trans_le hqp
  have hmem := memLp_restrict_unitCube_of_continuous hF (ENNReal.ofReal p)
  rw [← lpNorm_restrict_unitCube_eq_torusLpNorm hq hF,
    ← lpNorm_restrict_unitCube_eq_torusLpNorm hp hF, ← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hmem.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqp))

/-- Log-convexity interpolation (Littlewood's inequality) for `torusLpNorm`: for $0 < q < \infty$,
$0 < p < \infty$, $0 < \theta < 1$, and $1 / r = (1 - \theta) / q + \theta / p$, every continuous
function $F \colon \mathbb{R}^d \to \mathbb{C}$ satisfies
$\|F\|_{L^r(\mathbb{T}^d)} \le \|F\|_{L^q(\mathbb{T}^d)}^{1 - \theta}
\|F\|_{L^p(\mathbb{T}^d)}^\theta$. -/
theorem torusLpNorm_interp_le {d : ℕ} {q r p θ : ℝ}
    (hq : 0 < q) (hp : 0 < p) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hinv : 1 / r = (1 - θ) / q + θ / p)
    {F : (Fin d → ℝ) → ℂ} (hF : Continuous F) :
    torusLpNorm d r F ≤ (torusLpNorm d q F) ^ (1 - θ) * (torusLpNorm d p F) ^ θ := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ₁
  have hr : 0 < r := one_div_pos.1 (by rw [hinv]; positivity)
  let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
  let u : ℝ := q / ((1 - θ) * r)
  let v : ℝ := p / (θ * r)
  have hu_pos : 0 < u := by positivity
  have hv_pos : 0 < v := by positivity
  have huv_sum : 1 / u + 1 / v = 1 := by
    dsimp [u, v]
    have h1 : 1 / (q / ((1 - θ) * r)) + 1 / (p / (θ * r)) = r * ((1 - θ) / q + θ / p) := by
      field_simp [hq.ne', hp.ne', h1θ.ne', hθ₀.ne', hr.ne']
    rw [h1, ← hinv, mul_one_div_cancel hr.ne']
  have hu_gt : 1 < u := by
    have hlt : 1 / u < 1 := by linarith [one_div_pos.2 hv_pos]
    have hmul := mul_lt_mul_of_pos_right hlt hu_pos
    rwa [one_div_mul_cancel hu_pos.ne', one_mul] at hmul
  have huv : Real.HolderConjugate u v :=
    Real.holderConjugate_iff.2 ⟨hu_gt, by simpa only [one_div] using huv_sum⟩
  let g₁ : (Fin d → ℝ) → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (‖F t‖ ^ ((1 - θ) * r))
  let g₂ : (Fin d → ℝ) → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (‖F t‖ ^ (θ * r))
  have hg₁_meas : AEMeasurable g₁ μ :=
    ((hF.norm.rpow_const fun _ ↦ Or.inr (by positivity)).measurable.ennreal_ofReal).aemeasurable
  have hg₂_meas : AEMeasurable g₂ μ :=
    ((hF.norm.rpow_const fun _ ↦ Or.inr (by positivity)).measurable.ennreal_ofReal).aemeasurable
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ huv hg₁_meas hg₂_meas
  have hprod : ∀ t : Fin d → ℝ, g₁ t * g₂ t = ENNReal.ofReal (‖F t‖ ^ r) := fun t ↦ by
    dsimp [g₁, g₂]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases h0 : ‖F t‖ = 0
    · rw [h0, Real.zero_rpow (mul_pos h1θ hr).ne', zero_mul, Real.zero_rpow hr.ne']
    · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]; congr 2; ring
  have hpow₁ : ∀ t : Fin d → ℝ, g₁ t ^ u = ENNReal.ofReal (‖F t‖ ^ q) := fun t ↦ by
    dsimp [g₁]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hu_pos.le,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 2; dsimp [u]; field_simp [h1θ.ne', hr.ne']
  have hpow₂ : ∀ t : Fin d → ℝ, g₂ t ^ v = ENNReal.ofReal (‖F t‖ ^ p) := fun t ↦ by
    dsimp [g₂]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hv_pos.le,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 2; dsimp [v]; field_simp [hθ₀.ne', hr.ne']
  simp_rw [Pi.mul_apply, hprod, hpow₁, hpow₂] at hholder
  have hnn : ∀ s : ℝ, 0 ≤ᵐ[μ] fun t : Fin d → ℝ ↦ ‖F t‖ ^ s :=
    fun s ↦ Filter.Eventually.of_forall fun t ↦ Real.rpow_nonneg (norm_nonneg (F t)) s
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_rpow_unitCube hr hF) (hnn r),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_rpow_unitCube hq hF) (hnn q),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_rpow_unitCube hp hF) (hnn p)]
    at hholder
  have hIq_nn : 0 ≤ ∫ t in unitCube d, ‖F t‖ ^ q :=
    setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q
  have hIr_nn : 0 ≤ ∫ t in unitCube d, ‖F t‖ ^ r :=
    setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r
  have hIp_nn : 0 ≤ ∫ t in unitCube d, ‖F t‖ ^ p :=
    setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  rw [ENNReal.ofReal_rpow_of_nonneg hIq_nn (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hIp_nn (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hIq_nn _)] at hholder
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg hIq_nn _) (Real.rpow_nonneg hIp_nn _))).1 hholder
  rw [torusLpNorm_def, torusLpNorm_def, torusLpNorm_def]
  refine (Real.rpow_le_rpow hIr_nn hreal (one_div_nonneg.2 hr.le)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hIq_nn _) (Real.rpow_nonneg hIp_nn _),
    ← Real.rpow_mul hIq_nn, ← Real.rpow_mul hIp_nn,
    ← Real.rpow_mul hIq_nn, ← Real.rpow_mul hIp_nn]
  congr 1
  · congr 1; dsimp [u]; field_simp [hq.ne', h1θ.ne', hr.ne']
  · congr 1; dsimp [v]; field_simp [hp.ne', hθ₀.ne', hr.ne']

/-- Plancherel $L^2$ identity on $[0, 1]^d$ for finite trigonometric polynomials:
$\int_{[0, 1]^d} \|P_{A, a}(t)\|^2\,\mathrm{d}t = \sum_{n \in A} \|a_n\|^2$. -/
theorem integral_norm_trigPoly_sq {d : ℕ} (A : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    ∫ t in unitCube d, ‖trigPoly A a t‖ ^ 2 = ∑ n ∈ A, ‖a n‖ ^ 2 := by
  have hpt : ∀ t : Fin d → ℝ, ((‖trigPoly A a t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ A, ∑ m ∈ A, a n * starRingEnd ℂ (a m) * expTwoPiI (intRealDot (n - m) t) := fun t ↦ by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', trigPoly_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hconj : starRingEnd ℂ (expTwoPiI (intRealDot m t)) = expTwoPiI (-intRealDot m t) := by
      rw [expTwoPiI_def, expTwoPiI_def, ← Complex.exp_conj]; congr 1
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    rw [map_mul, hconj, mul_mul_mul_comm, ← expTwoPiI_add, sub_eq_add_neg,
      intRealDot_add_left, intRealDot_neg_left]
  have hint_sq : Integrable (fun t : Fin d → ℝ ↦ ‖trigPoly A a t‖ ^ 2)
      (volume.restrict (unitCube d)) :=
    ((continuous_trigPoly A a).norm.pow 2).continuousOn.integrableOn_compact (isCompact_unitCube d)
  have hofReal : ((∫ t in unitCube d, ‖trigPoly A a t‖ ^ 2 : ℝ) : ℂ) =
      ∫ t in unitCube d, ((‖trigPoly A a t‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.ofRealCLM.integral_comp_comm hint_sq).symm
  have hC : ((∫ t in unitCube d, ‖trigPoly A a t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ A, ((‖a n‖ ^ 2 : ℝ) : ℂ) := by
    rw [hofReal]
    simp_rw [hpt]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul, integral_expTwoPiI_intRealDot_unitCube]
        rw [Finset.sum_eq_single n (fun m _ hne ↦ by simp [sub_ne_zero.2 hne.symm])
          (fun hnot ↦ (hnot hn).elim)]
        simp [Complex.mul_conj']
      · intro m _
        exact (continuous_const.mul
          (continuous_expTwoPiI.comp (continuous_intRealDot _))).continuousOn.integrableOn_compact
          (isCompact_unitCube d)
    · intro n _
      exact (by fun_prop : Continuous fun t : Fin d → ℝ ↦
        ∑ m ∈ A, a n * starRingEnd ℂ (a m) * expTwoPiI (intRealDot (n - m) t)).continuousOn
        |>.integrableOn_compact (isCompact_unitCube d)
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using hC)

/-- Plancherel identity for `torusLpNorm` at exponent $2$:
$\|P_{A, a}\|_{L^2(\mathbb{T}^d)} = \|a\|_{\ell^2(A)}$. -/
@[simp]
theorem torusLpNorm_two_trigPoly {d : ℕ} (A : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    torusLpNorm d 2 (trigPoly A a) = l2CoeffNorm A a := by
  rw [torusLpNorm_def, l2CoeffNorm_eq_sqrt, Real.sqrt_eq_rpow]
  congr 1
  rw [setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ Real.rpow_two _,
    integral_norm_trigPoly_sq]

end TorusLpInterpolation

/-! ### Rudin's $L^p$–$L^q$ $\Lambda(p)$-set characterization across all $0 < p < \infty$ -/

section RudinLambdaSet

/-- Rudin's $L^p$–$L^q$ $\Lambda(p)$ set predicate with explicit constant $C \ge 0$:
every finite trigonometric polynomial supported in $\Gamma \subseteq \mathbb{Z}^d$ satisfies
$\|P_{A, a}\|_{L^p(\mathbb{T}^d)} \le C \|P_{A, a}\|_{L^q(\mathbb{T}^d)}$. -/
def IsRudinLambdaSetWithConst {d : ℕ} (Γ : Set (Fin d → ℤ)) (p q C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (A : Finset (Fin d → ℤ)), (A : Set (Fin d → ℤ)) ⊆ Γ →
    ∀ a : (Fin d → ℤ) → ℂ, torusLpNorm d p (trigPoly A a) ≤ C * torusLpNorm d q (trigPoly A a)

/-- Rudin's $\Lambda(p)$ set predicate (valid for all $0 < p < \infty$): there exist $0 < q < p$
and $C \ge 0$ such that `IsRudinLambdaSetWithConst Γ p q C` holds. -/
def IsRudinLambdaSet {d : ℕ} (Γ : Set (Fin d → ℤ)) (p : ℝ) : Prop :=
  ∃ q : ℝ, 0 < q ∧ q < p ∧ ∃ C : ℝ, IsRudinLambdaSetWithConst Γ p q C

theorem isRudinLambdaSetWithConst_def {d : ℕ} (Γ : Set (Fin d → ℤ)) (p q C : ℝ) :
    IsRudinLambdaSetWithConst Γ p q C ↔
      0 ≤ C ∧ ∀ (A : Finset (Fin d → ℤ)), (A : Set (Fin d → ℤ)) ⊆ Γ →
        ∀ a : (Fin d → ℤ) → ℂ,
          torusLpNorm d p (trigPoly A a) ≤ C * torusLpNorm d q (trigPoly A a) := by rfl

@[grind =]
theorem isRudinLambdaSetWithConst_iff {d : ℕ} {Γ : Set (Fin d → ℤ)} {p q C : ℝ} :
    IsRudinLambdaSetWithConst Γ p q C ↔
      0 ≤ C ∧ ∀ (A : Finset (Fin d → ℤ)), (A : Set (Fin d → ℤ)) ⊆ Γ →
        ∀ a : (Fin d → ℤ) → ℂ,
          torusLpNorm d p (trigPoly A a) ≤ C * torusLpNorm d q (trigPoly A a) := by rfl

theorem isRudinLambdaSet_def {d : ℕ} (Γ : Set (Fin d → ℤ)) (p : ℝ) :
    IsRudinLambdaSet Γ p ↔
      ∃ q : ℝ, 0 < q ∧ q < p ∧ ∃ C : ℝ, IsRudinLambdaSetWithConst Γ p q C := by rfl

@[grind =]
theorem isRudinLambdaSet_iff {d : ℕ} {Γ : Set (Fin d → ℤ)} {p : ℝ} :
    IsRudinLambdaSet Γ p ↔
      ∃ q : ℝ, 0 < q ∧ q < p ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (A : Finset (Fin d → ℤ)), (A : Set (Fin d → ℤ)) ⊆ Γ →
          ∀ a : (Fin d → ℤ) → ℂ,
            torusLpNorm d p (trigPoly A a) ≤ C * torusLpNorm d q (trigPoly A a) := by rfl

theorem IsRudinLambdaSetWithConst.nonneg {d : ℕ} {Γ : Set (Fin d → ℤ)} {p q C : ℝ}
    (h : IsRudinLambdaSetWithConst Γ p q C) : 0 ≤ C := h.1

theorem IsRudinLambdaSetWithConst.torusLpNorm_le {d : ℕ} {Γ : Set (Fin d → ℤ)} {p q C : ℝ}
    (h : IsRudinLambdaSetWithConst Γ p q C) {A : Finset (Fin d → ℤ)}
    (hA : (A : Set (Fin d → ℤ)) ⊆ Γ) (a : (Fin d → ℤ) → ℂ) :
    torusLpNorm d p (trigPoly A a) ≤ C * torusLpNorm d q (trigPoly A a) := h.2 A hA a

theorem IsRudinLambdaSetWithConst.isRudinLambdaSet {d : ℕ} {Γ : Set (Fin d → ℤ)} {p q C : ℝ}
    (hq : 0 < q) (hqp : q < p) (h : IsRudinLambdaSetWithConst Γ p q C) :
    IsRudinLambdaSet Γ p := ⟨q, hq, hqp, C, h⟩

theorem IsRudinLambdaSetWithConst.mono {d : ℕ} {Γ : Set (Fin d → ℤ)} {p q C₁ C₂ : ℝ}
    (h : IsRudinLambdaSetWithConst Γ p q C₁) (hC : C₁ ≤ C₂) :
    IsRudinLambdaSetWithConst Γ p q C₂ :=
  ⟨h.1.trans hC, fun A hA a ↦
    (h.2 A hA a).trans (mul_le_mul_of_nonneg_right hC (torusLpNorm_nonneg d q _))⟩

theorem IsRudinLambdaSetWithConst.mono_subset {d : ℕ} {Γ₁ Γ₂ : Set (Fin d → ℤ)} {p q C : ℝ}
    (h : IsRudinLambdaSetWithConst Γ₂ p q C) (hsub : Γ₁ ⊆ Γ₂) :
    IsRudinLambdaSetWithConst Γ₁ p q C :=
  ⟨h.1, fun A hA a ↦ h.2 A (hA.trans hsub) a⟩

theorem IsRudinLambdaSet.mono_subset {d : ℕ} {Γ₁ Γ₂ : Set (Fin d → ℤ)} {p : ℝ}
    (h : IsRudinLambdaSet Γ₂ p) (hsub : Γ₁ ⊆ Γ₂) : IsRudinLambdaSet Γ₁ p := by
  rcases (isRudinLambdaSet_def Γ₂ p).1 h with ⟨q, hq, hqp, C, hC⟩
  exact ⟨q, hq, hqp, C, hC.mono_subset hsub⟩

private lemma finsuppOnFinset_trigPoly_eq {d : ℕ} (A : Finset (Fin d → ℤ))
    (b : (Fin d → ℤ) → ℂ) :
    ∃ a : (Fin d → ℤ) →₀ ℂ,
      a.support ⊆ A ∧ trigPoly a.support a = trigPoly A b ∧
        ∑ n ∈ a.support, ‖a n‖ ^ 2 = ∑ n ∈ A, ‖b n‖ ^ 2 := by
  classical
  let a : (Fin d → ℤ) →₀ ℂ :=
    Finsupp.onFinset A (fun n ↦ if n ∈ A then b n else 0) fun n hn ↦ by
      by_contra hnot; exact hn (ite_eq_right hnot)
  have hsupp : a.support ⊆ A := Finsupp.support_onFinset_subset
  have hval : ∀ n ∈ A, a n = b n := fun n hn ↦ ite_eq_left hn
  refine ⟨a, hsupp, ?_, ?_⟩
  · ext t
    rw [trigPoly_def, trigPoly_def,
      Finset.sum_subset hsupp fun n _ hn ↦ by simp [Finsupp.notMem_support_iff.1 hn]]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [hval n hn]
  · rw [Finset.sum_subset hsupp fun n _ hn ↦ by simp [Finsupp.notMem_support_iff.1 hn]]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [hval n hn]

/-- Equivalence of `IsRudinLambdaSetWithConst` with finitely supported coefficient sequences
`a : (Fin d → ℤ) →₀ ℂ` satisfying `(a.support : Set (Fin d → ℤ)) ⊆ Γ`. -/
theorem isRudinLambdaSetWithConst_iff_finsupp {d : ℕ} {Γ : Set (Fin d → ℤ)} {p q C : ℝ} :
    IsRudinLambdaSetWithConst Γ p q C ↔
      0 ≤ C ∧ ∀ a : (Fin d → ℤ) →₀ ℂ, (a.support : Set (Fin d → ℤ)) ⊆ Γ →
        torusLpNorm d p (trigPoly a.support a) ≤ C * torusLpNorm d q (trigPoly a.support a) := by
  rw [isRudinLambdaSetWithConst_def]
  refine and_congr_right fun _ ↦ ⟨fun h a ha ↦ h a.support ha a, fun h A hA b ↦ ?_⟩
  rcases finsuppOnFinset_trigPoly_eq A b with ⟨a, hsupp, htrig, _⟩
  rw [← htrig]
  exact h a ((Finset.coe_subset.2 hsupp).trans hA)

/-- Equivalence of `IsRudinLambdaSet` with finitely supported coefficient sequences
`a : (Fin d → ℤ) →₀ ℂ` satisfying `(a.support : Set (Fin d → ℤ)) ⊆ Γ`. -/
theorem isRudinLambdaSet_iff_finsupp {d : ℕ} {Γ : Set (Fin d → ℤ)} {p : ℝ} :
    IsRudinLambdaSet Γ p ↔
      ∃ q : ℝ, 0 < q ∧ q < p ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ a : (Fin d → ℤ) →₀ ℂ, (a.support : Set (Fin d → ℤ)) ⊆ Γ →
          torusLpNorm d p (trigPoly a.support a) ≤
            C * torusLpNorm d q (trigPoly a.support a) := by
  rw [isRudinLambdaSet_def]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun _ ↦ isRudinLambdaSetWithConst_iff_finsupp

theorem isRudinLambdaSetWithConst_empty {d : ℕ} {p q C : ℝ} (hp : 0 < p) (hC : 0 ≤ C) :
    IsRudinLambdaSetWithConst (∅ : Set (Fin d → ℤ)) p q C := by
  refine ⟨hC, fun A hA a ↦ ?_⟩
  have hA0 : A = ∅ := Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hA)
  subst hA0
  have htrig : trigPoly (∅ : Finset (Fin d → ℤ)) a = 0 := by ext t; simp
  rw [htrig, torusLpNorm_zero hp]
  exact mul_nonneg hC (torusLpNorm_nonneg d q 0)

theorem isRudinLambdaSet_empty {d : ℕ} {p : ℝ} (hp : 0 < p) :
    IsRudinLambdaSet (∅ : Set (Fin d → ℤ)) p :=
  ⟨p / 2, by linarith, by linarith, 0, isRudinLambdaSetWithConst_empty hp le_rfl⟩

theorem isRudinLambdaSetWithConst_singleton {d : ℕ} (n : Fin d → ℤ) {p q C : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hC : 1 ≤ C) :
    IsRudinLambdaSetWithConst ({n} : Set (Fin d → ℤ)) p q C := by
  refine ⟨zero_le_one.trans hC, fun A hA a ↦ ?_⟩
  rcases Finset.subset_singleton_iff.1 (Finset.coe_subset.1 (by simpa using hA)) with rfl | rfl
  · have htrig : trigPoly (∅ : Finset (Fin d → ℤ)) a = 0 := by ext t; simp
    rw [htrig, torusLpNorm_zero hp, torusLpNorm_zero hq, mul_zero]
  · rw [torusLpNorm_trigPoly_singleton hp, torusLpNorm_trigPoly_singleton hq]
    exact le_mul_of_one_le_left (norm_nonneg _) hC

theorem isRudinLambdaSet_singleton {d : ℕ} (n : Fin d → ℤ) {p : ℝ} (hp : 0 < p) :
    IsRudinLambdaSet ({n} : Set (Fin d → ℤ)) p :=
  ⟨p / 2, by linarith, by linarith, 1,
    isRudinLambdaSetWithConst_singleton n hp (by linarith) le_rfl⟩

/-- Rudin's $q$-independence theorem: for $0 < p < \infty$, $\Gamma \subseteq \mathbb{Z}^d$ is a
Rudin $\Lambda(p)$ set if and only if the $L^p$–$L^q$ bound holds for *every* $0 < q < p$. -/
theorem isRudinLambdaSet_iff_forall_lt {d : ℕ} {Γ : Set (Fin d → ℤ)} {p : ℝ} (hp : 0 < p) :
    IsRudinLambdaSet Γ p ↔
      ∀ q : ℝ, 0 < q → q < p → ∃ C : ℝ, IsRudinLambdaSetWithConst Γ p q C := by
  rw [isRudinLambdaSet_def]
  refine ⟨fun ⟨q₀, hq₀, hq₀p, C₀, hC₀⟩ q hq hqp ↦ ?_, fun h ↦ ?_⟩
  · by_cases hle : q₀ ≤ q
    · refine ⟨C₀, hC₀.nonneg, fun A hA a ↦ (hC₀.torusLpNorm_le hA a).trans ?_⟩
      exact mul_le_mul_of_nonneg_left
        (torusLpNorm_mono_exponent hq₀ hle (continuous_trigPoly A a)) hC₀.nonneg
    · push Not at hle
      have hinv_lt : 1 / p < 1 / q₀ := one_div_lt_one_div_of_lt hq₀ hq₀p
      have hinv_lt' : 1 / q₀ < 1 / q := one_div_lt_one_div_of_lt hq hle
      let θ : ℝ := (1 / q - 1 / q₀) / (1 / q - 1 / p)
      have hden_pos : 0 < 1 / q - 1 / p := by linarith
      have hθ₀ : 0 < θ := div_pos (by linarith) hden_pos
      have hθ₁ : θ < 1 := (div_lt_one hden_pos).2 (by linarith)
      have h1θ : 0 < 1 - θ := sub_pos.2 hθ₁
      have hinv : 1 / q₀ = (1 - θ) / q + θ / p := by
        dsimp [θ]; field_simp [hq.ne', hp.ne', hq₀.ne', hden_pos.ne']; ring
      let C₁ : ℝ := max C₀ 1
      have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
      refine ⟨C₁ ^ (1 / (1 - θ)), Real.rpow_nonneg hC₁_pos.le _, fun A hA a ↦ ?_⟩
      set F := trigPoly A a
      by_cases hFp0 : torusLpNorm d p F = 0
      · rw [hFp0]
        exact mul_nonneg (Real.rpow_nonneg hC₁_pos.le _) (torusLpNorm_nonneg d q F)
      · have hFp_pos : 0 < torusLpNorm d p F :=
          lt_of_le_of_ne (torusLpNorm_nonneg d p F) (Ne.symm hFp0)
        have hinterp : torusLpNorm d p F ≤
            (C₁ * (torusLpNorm d q F) ^ (1 - θ)) * (torusLpNorm d p F) ^ θ := by
          calc
            torusLpNorm d p F ≤ C₀ * torusLpNorm d q₀ F := hC₀.torusLpNorm_le hA a
            _ ≤ C₁ * torusLpNorm d q₀ F :=
                mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (torusLpNorm_nonneg d q₀ F)
            _ ≤ C₁ * ((torusLpNorm d q F) ^ (1 - θ) * (torusLpNorm d p F) ^ θ) :=
                mul_le_mul_of_nonneg_left
                  (torusLpNorm_interp_le hq hp hθ₀ hθ₁ hinv (continuous_trigPoly A a)) hC₁_pos.le
            _ = _ := by ring
        conv_lhs at hinterp =>
          rw [show torusLpNorm d p F =
            (torusLpNorm d p F) ^ (1 - θ) * (torusLpNorm d p F) ^ θ by
              rw [← Real.rpow_add hFp_pos, sub_add_cancel, Real.rpow_one]]
        have hcancel := le_of_mul_le_mul_right hinterp (Real.rpow_pos_of_pos hFp_pos θ)
        have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hFp_pos.le _) hcancel
          (one_div_nonneg.2 h1θ.le)
        rwa [← Real.rpow_mul hFp_pos.le, mul_one_div_cancel h1θ.ne', Real.rpow_one,
          Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg (torusLpNorm_nonneg d q F) _),
          ← Real.rpow_mul (torusLpNorm_nonneg d q F), mul_one_div_cancel h1θ.ne',
          Real.rpow_one] at hrpow
  · rcases h (p / 2) (by linarith) (by linarith) with ⟨C, hC⟩
    exact ⟨p / 2, by linarith, by linarith, C, hC⟩

/-- Downward exponent monotonicity of Rudin $\Lambda(p)$ sets: if $0 < p_1 \le p_2 < \infty$ and
$\Gamma$ is a Rudin $\Lambda(p_2)$ set, then $\Gamma$ is a Rudin $\Lambda(p_1)$ set. -/
theorem IsRudinLambdaSet.mono_exponent {d : ℕ} {Γ : Set (Fin d → ℤ)} {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) (h : IsRudinLambdaSet Γ p₂) :
    IsRudinLambdaSet Γ p₁ := by
  rcases (isRudinLambdaSet_iff_forall_lt (hp₁.trans_le hp₁₂)).1 h (p₁ / 2) (by linarith)
    (by linarith) with ⟨C, hC⟩
  rw [isRudinLambdaSet_def]
  exact ⟨p₁ / 2, by linarith, by linarith, C, hC.nonneg, fun A hA a ↦
    (torusLpNorm_mono_exponent hp₁ hp₁₂ (continuous_trigPoly A a)).trans (hC.torusLpNorm_le hA a)⟩

/-- At $q = 2$, Rudin's $L^p$–$L^2$ predicate coincides identically with `IsLambdaSetWithConst`. -/
theorem isRudinLambdaSetWithConst_two_iff_isLambdaSetWithConst {d : ℕ}
    {Γ : Set (Fin d → ℤ)} {p C : ℝ} :
    IsRudinLambdaSetWithConst Γ p 2 C ↔ IsLambdaSetWithConst Γ p C := by
  simp [isRudinLambdaSetWithConst_def, isLambdaSetWithConst_iff]

/-- Equivalence of `IsRudinLambdaSet` with `IsLambdaSet` whenever $p > 2$. -/
theorem isRudinLambdaSet_iff_isLambdaSet {d : ℕ} {Γ : Set (Fin d → ℤ)} {p : ℝ} (hp : 2 < p) :
    IsRudinLambdaSet Γ p ↔ IsLambdaSet Γ p := by
  rw [isRudinLambdaSet_iff_forall_lt (by linarith : 0 < p), isLambdaSet_iff]
  refine ⟨fun h ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · rcases h 2 two_pos hp with ⟨C, hC⟩
    exact ⟨C, isRudinLambdaSetWithConst_two_iff_isLambdaSetWithConst.1 hC⟩
  · exact (isRudinLambdaSet_iff_forall_lt (by linarith : 0 < p)).1
      ((isRudinLambdaSet_def Γ p).2
        ⟨2, two_pos, hp, C, isRudinLambdaSetWithConst_two_iff_isLambdaSetWithConst.2 hC⟩)

/-- For $0 < p \le 2$, every subset $\Gamma \subseteq \mathbb{Z}^d$ satisfies `IsLambdaSetWithConst`
with constant $1$. -/
theorem isLambdaSetWithConst_of_le_two {d : ℕ} (Γ : Set (Fin d → ℤ)) {p : ℝ}
    (hp₀ : 0 < p) (hp₂ : p ≤ 2) :
    IsLambdaSetWithConst Γ p 1 :=
  isLambdaSetWithConst_iff.2 ⟨zero_le_one, fun A _ a ↦ by
    rw [one_mul, ← torusLpNorm_two_trigPoly]
    exact torusLpNorm_mono_exponent hp₀ hp₂ (continuous_trigPoly A a)⟩

private lemma exists_trigPoly_conj {d : ℕ} (A : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    ∃ (B : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ),
      ∀ t : Fin d → ℝ, trigPoly B b t = starRingEnd ℂ (trigPoly A a t) := by
  classical
  refine ⟨A.map ⟨fun n ↦ -n, neg_injective⟩, fun n ↦ starRingEnd ℂ (a (-n)), fun t ↦ ?_⟩
  rw [trigPoly_def, trigPoly_def, map_sum, Finset.sum_map]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hconj : starRingEnd ℂ (expTwoPiI (intRealDot n t)) = expTwoPiI (intRealDot (-n) t) := by
    rw [intRealDot_neg_left, expTwoPiI_def, expTwoPiI_def, ← Complex.exp_conj]; congr 1
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  simp [map_mul, hconj]

private lemma exists_trigPoly_mul {d : ℕ}
    (A₁ A₂ : Finset (Fin d → ℤ)) (a₁ a₂ : (Fin d → ℤ) → ℂ) :
    ∃ (B : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ),
      ∀ t : Fin d → ℝ, trigPoly B b t = trigPoly A₁ a₁ t * trigPoly A₂ a₂ t := by
  classical
  let P := A₁ ×ˢ A₂
  let addPair : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) := fun p ↦ p.1 + p.2
  refine ⟨P.image addPair, fun n ↦ ∑ p ∈ P.filter (fun p ↦ addPair p = n), a₁ p.1 * a₂ p.2,
    fun t ↦ ?_⟩
  rw [trigPoly_def, trigPoly_def, trigPoly_def, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (s := P) (t := P.image addPair) (g := addPair)
    (fun p hp ↦ Finset.mem_image_of_mem addPair hp)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← (Finset.mem_filter.1 hp).2, mul_assoc, mul_left_comm (expTwoPiI _), ← mul_assoc,
    ← expTwoPiI_add, ← intRealDot_add_left]

private lemma exists_trigPoly_pow {d : ℕ} (A : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ)
    (m : ℕ) :
    ∃ (B : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ),
      ∀ t : Fin d → ℝ, trigPoly B b t = (trigPoly A a t) ^ m := by
  induction m with
  | zero => exact ⟨{(0 : Fin d → ℤ)}, fun _ ↦ 1, fun t ↦ by simp⟩
  | succ k ih =>
    rcases ih with ⟨B₀, b₀, hb₀⟩
    rcases exists_trigPoly_mul B₀ A b₀ a with ⟨B, b, hb⟩
    exact ⟨B, b, fun t ↦ by rw [hb t, hb₀ t, pow_succ]⟩

private lemma fejer1D_trigPoly_bounds {d : ℕ} (hd : 1 ≤ d) {N : ℕ} (hN : 1 ≤ N) :
    ∃ F : (Fin d → ℝ) → ℂ,
      (∀ m : ℕ, ∃ (B : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ),
        ∀ t : Fin d → ℝ, trigPoly B b t = (F t) ^ m) ∧
      (∀ s : ℝ, 1 ≤ s → torusLpNorm d s F ≤ (N : ℝ) ^ (1 - 1 / s)) ∧
      (∀ s : ℝ, 0 < s →
        (1 / (8 * (N : ℝ))) ^ (1 / s) * ((N : ℝ) / 4) ≤ torusLpNorm d s F) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  let i0 : Fin d := ⟨0, hd⟩
  let vec : ℕ → Fin d → ℤ := fun k i ↦ if i = i0 then (k : ℤ) else 0
  have hvec_inj : Function.Injective vec := fun k₁ k₂ h ↦ by
    have h0 := congr_fun h i0; simp only [vec, ↓reduceIte] at h0; exact Int.ofNat.inj h0
  let AD : Finset (Fin d → ℤ) := (Finset.range N).image vec
  let D : (Fin d → ℝ) → ℂ := trigPoly AD (fun _ ↦ 1)
  let F : (Fin d → ℝ) → ℂ := fun t ↦ (N : ℂ)⁻¹ * (D t * starRingEnd ℂ (D t))
  have hF_cont : Continuous F := by
    have hD := continuous_trigPoly AD (fun _ ↦ (1 : ℂ))
    exact continuous_const.mul (hD.mul (Complex.conjCLE.continuous.comp hD))
  have hF_trig : ∀ m : ℕ, ∃ (B : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ),
      ∀ t : Fin d → ℝ, trigPoly B b t = (F t) ^ m := by
    rcases exists_trigPoly_conj AD (fun _ ↦ 1) with ⟨AC, aC, haC⟩
    rcases exists_trigPoly_mul AD AC (fun _ ↦ 1) aC with ⟨AF, aF, haF⟩
    intro m
    rcases exists_trigPoly_pow AF ((N : ℂ)⁻¹ • aF) m with ⟨B, b, hb⟩
    exact ⟨B, b, fun t ↦ (hb t).trans (by rw [trigPoly_smul_coeff, haF t, haC t])⟩
  have hF_norm : ∀ t : Fin d → ℝ, ‖F t‖ = (N : ℝ)⁻¹ * ‖D t‖ ^ 2 := fun t ↦ by
    dsimp [F]; rw [norm_mul, norm_inv, Complex.norm_natCast, norm_mul, RCLike.norm_conj, sq]
  have hF_le : ∀ t : Fin d → ℝ, ‖F t‖ ≤ (N : ℝ) := fun t ↦ by
    have hD_le : ‖D t‖ ≤ (N : ℝ) := by
      dsimp [D]; rw [trigPoly_def]
      refine (norm_sum_le AD _).trans ?_
      have h1 : ∀ n ∈ AD, ‖(1 : ℂ) * expTwoPiI (intRealDot n t)‖ = 1 := fun _ _ ↦ by simp
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp [AD, Finset.card_image_of_injective _ hvec_inj]
    rw [hF_norm t]
    calc (N : ℝ)⁻¹ * ‖D t‖ ^ 2
      _ ≤ (N : ℝ)⁻¹ * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
          (sq_le_sq' (by linarith [norm_nonneg (D t)]) hD_le) (inv_nonneg.2 hNR.le)
      _ = (N : ℝ) := by field_simp [hNR.ne']
  have hF_int1 : ∫ t in unitCube d, ‖F t‖ = 1 := by
    rw [show (fun t ↦ ‖F t‖) = fun t ↦ (N : ℝ)⁻¹ * ‖D t‖ ^ 2 from funext hF_norm,
      integral_const_mul, integral_norm_trigPoly_sq]
    have hsum : ∑ _n ∈ AD, ‖(1 : ℂ)‖ ^ 2 = (N : ℝ) := by
      simp [AD, Finset.card_image_of_injective _ hvec_inj]
    rw [hsum, inv_mul_cancel₀ hNR.ne']
  refine ⟨F, hF_trig, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hs0 : 0 < s := zero_lt_one.trans_le hs
    have hpt : ∀ t ∈ unitCube d, ‖F t‖ ^ s ≤ (N : ℝ) ^ (s - 1) * ‖F t‖ := fun t _ ↦ by
      by_cases h0 : ‖F t‖ = 0
      · rw [h0, Real.zero_rpow hs0.ne', mul_zero]
      · have hpos : 0 < ‖F t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        conv_lhs => rw [show s = (s - 1) + 1 by ring, Real.rpow_add_one hpos.ne']
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hpos.le (hF_le t) (sub_nonneg.2 hs)) hpos.le
    have hint_le : ∫ t in unitCube d, ‖F t‖ ^ s ≤ (N : ℝ) ^ (s - 1) := by
      calc ∫ t in unitCube d, ‖F t‖ ^ s
        _ ≤ ∫ t in unitCube d, (N : ℝ) ^ (s - 1) * ‖F t‖ :=
          setIntegral_mono_on (integrableOn_norm_rpow_unitCube hs0 hF_cont)
            ((hF_cont.norm.const_mul _).continuousOn.integrableOn_compact (isCompact_unitCube d))
            (measurableSet_unitCube d) hpt
        _ = (N : ℝ) ^ (s - 1) := by rw [integral_const_mul, hF_int1, mul_one]
    refine torusLpNorm_le_of_rpow_le hs0 (Real.rpow_nonneg hNR.le _) (hint_le.trans_eq ?_)
    rw [← Real.rpow_mul hNR.le]; congr 1; field_simp [hs0.ne']
  · let u : Fin d → ℝ := fun i ↦ if i = i0 then 1 / (8 * (N : ℝ)) else 1
    let S : Set (Fin d → ℝ) := Set.Icc (0 : Fin d → ℝ) u
    have hS_sub : S ⊆ unitCube d := fun t ht ↦ mem_unitCube_iff.2 fun i ↦ ⟨ht.1 i, (ht.2 i).trans <|
      by by_cases h : i = i0
         · simp only [u, h, ↓reduceIte]; rw [div_le_one (by positivity)]
           have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
           linarith
         · simp [u, h]⟩
    have hS_vol : volume.real S = 1 / (8 * (N : ℝ)) := by
      have hvol : volume S = ENNReal.ofReal (1 / (8 * (N : ℝ))) := by
        rw [Real.volume_Icc_pi]; simp only [Pi.zero_apply, sub_zero]
        rw [Finset.prod_eq_single i0 (fun i _ hi ↦ by simp [u, hi])
          (fun hi0 ↦ (hi0 (Finset.mem_univ i0)).elim)]
        simp [u]
      rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]
    have hpt : ∀ t ∈ S, ((N : ℝ) / 4) ^ s ≤ ‖F t‖ ^ s := fun t ht ↦ by
      have ht0 : 0 ≤ t i0 ∧ t i0 ≤ 1 / (8 * (N : ℝ)) := by
        simpa [u] using And.intro (ht.1 i0) (ht.2 i0)
      have hre : (N : ℝ) / 2 ≤ (D t).re := by
        dsimp [D]
        rw [trigPoly_def, Complex.re_sum, Finset.sum_image (fun x _ y _ hxy ↦ hvec_inj hxy)]
        have hterm : ∀ k : ℕ, ((1 : ℂ) * expTwoPiI (intRealDot (vec k) t)).re =
            Real.cos (2 * Real.pi * (k : ℝ) * t i0) := fun k ↦ by
          have hdot : intRealDot (vec k) t = (k : ℝ) * t i0 := by
            rw [intRealDot_def, Finset.sum_eq_single i0 (fun i _ hi ↦ by simp [vec, hi])
              (fun hi0 ↦ (hi0 (Finset.mem_univ i0)).elim)]
            simp [vec]
          rw [one_mul, expTwoPiI_def, hdot, show 2 * (Real.pi : ℂ) * Complex.I *
            ((k : ℝ) * t i0 : ℝ) = ((2 * Real.pi * (k : ℝ) * t i0 : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.exp_ofReal_mul_I_re]
        simp_rw [hterm]
        calc (N : ℝ) / 2 = ∑ _k ∈ Finset.range N, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
          _ ≤ ∑ k ∈ Finset.range N, Real.cos (2 * Real.pi * (k : ℝ) * t i0) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hklt : (k : ℝ) < (N : ℝ) := Nat.cast_lt.2 (Finset.mem_range.1 hk)
            have hnn_arg : 0 ≤ 2 * Real.pi * (k : ℝ) * t i0 :=
              mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (Nat.cast_nonneg k))
                ht0.1
            have hle : 2 * Real.pi * (k : ℝ) * t i0 ≤ Real.pi / 3 := by
              have h1 := mul_le_mul hklt.le ht0.2 ht0.1 hNR.le
              have h2 : (N : ℝ) * (1 / (8 * (N : ℝ))) = 1 / 8 := by field_simp [hNR.ne']
              nlinarith [Real.pi_pos]
            simpa [Real.cos_pi_div_three] using Real.strictAntiOn_cos.antitoneOn
              ⟨hnn_arg, hle.trans (by linarith [Real.pi_pos])⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
      have hF_ge : (N : ℝ) / 4 ≤ ‖F t‖ := by
        rw [hF_norm t]
        have hsq := sq_le_sq' (by linarith [norm_nonneg (D t)]) (hre.trans (Complex.re_le_norm _))
        calc (N : ℝ) / 4 = (N : ℝ)⁻¹ * ((N : ℝ) / 2) ^ 2 := by field_simp [hNR.ne']; ring
          _ ≤ (N : ℝ)⁻¹ * ‖D t‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 hNR.le)
      exact Real.rpow_le_rpow (by positivity) hF_ge hs.le
    have hint_cube := integrableOn_norm_rpow_unitCube hs hF_cont
    have hlower_int : (1 / (8 * (N : ℝ))) * ((N : ℝ) / 4) ^ s ≤ ∫ t in unitCube d, ‖F t‖ ^ s := by
      calc (1 / (8 * (N : ℝ))) * ((N : ℝ) / 4) ^ s = ∫ _t in S, ((N : ℝ) / 4) ^ s := by
            rw [setIntegral_const, hS_vol, smul_eq_mul]
        _ ≤ ∫ t in S, ‖F t‖ ^ s := setIntegral_mono_on (integrableOn_const (by
            rw [← lt_top_iff_ne_top]
            exact (measure_mono hS_sub).trans_lt
              (by rw [volume_unitCube]; exact ENNReal.one_lt_top)))
            (hint_cube.mono_set hS_sub) measurableSet_Icc hpt
        _ ≤ ∫ t in unitCube d, ‖F t‖ ^ s := setIntegral_mono_set hint_cube
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) s) hS_sub.eventuallySubset
    rw [torusLpNorm_def, show (1 / (8 * (N : ℝ))) ^ (1 / s) * ((N : ℝ) / 4) =
      ((1 / (8 * (N : ℝ))) * ((N : ℝ) / 4) ^ s) ^ (1 / s) by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) s),
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hs.ne', Real.rpow_one]]
    exact Real.rpow_le_rpow (by positivity) hlower_int (one_div_nonneg.2 hs.le)

/-- For every $d \ge 1$ and every $0 < p < \infty$, the full integer lattice $\mathbb{Z}^d$ is not a
Rudin $\Lambda(p)$ set. -/
theorem not_isRudinLambdaSet_univ {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) :
    ¬ IsRudinLambdaSet (Set.univ : Set (Fin d → ℤ)) p := by
  intro h
  rcases (isRudinLambdaSet_def (Set.univ : Set (Fin d → ℤ)) p).1 h with ⟨q, hq, hqp, C, hC⟩
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / q)
  have hm_pos : 0 < m := by
    by_contra hm0; have hm0' := Nat.eq_zero_of_not_pos hm0
    subst hm0'; linarith [one_div_pos.2 hq]
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  let s₁ : ℝ := (m : ℝ) * q
  let s₂ : ℝ := (m : ℝ) * p
  have hs₁_ge : 1 ≤ s₁ := by linarith [(div_lt_iff₀ hq).1 hm_gt]
  have hs₁_pos : 0 < s₁ := zero_lt_one.trans_le hs₁_ge
  have hs₁₂ : s₁ < s₂ := mul_lt_mul_of_pos_left hqp hmR_pos
  have hs₂_pos : 0 < s₂ := hs₁_pos.trans hs₁₂
  have hexp : 0 < 1 / s₁ - 1 / s₂ := sub_pos.2 (one_div_lt_one_div_of_lt hs₁_pos hs₁₂)
  let C₁ : ℝ := max C 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let K : ℝ := 4 * (8 : ℝ) ^ (1 / s₂) * C₁ ^ (1 / (m : ℝ))
  have hK_pos : 0 < K := by positivity
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (K ^ (1 / (1 / s₁ - 1 / s₂)))
  have hN_pos : 1 ≤ N := by
    by_contra h0; have hN0 : N = 0 := by omega
    subst hN0; linarith [Real.rpow_nonneg hK_pos.le (1 / (1 / s₁ - 1 / s₂))]
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
  rcases fejer1D_trigPoly_bounds hd hN_pos with ⟨F, hF_trig, hF_up, hF_low⟩
  rcases hF_trig m with ⟨B, b, hb⟩
  have hpow_norm : ∀ r : ℝ, 0 < r →
      torusLpNorm d r (trigPoly B b) = (torusLpNorm d ((m : ℝ) * r) F) ^ m := fun r hr ↦ by
    rw [torusLpNorm_def, torusLpNorm_def, setIntegral_congr_fun (measurableSet_unitCube d)
      fun t _ ↦ by rw [hb t, norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)],
      ← Real.rpow_natCast, ← Real.rpow_mul (setIntegral_nonneg (measurableSet_unitCube d)
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1; field_simp [hmR_pos.ne', hr.ne']
  have hbound := hC.torusLpNorm_le (A := B) (Set.subset_univ _) b
  rw [hpow_norm p hp, hpow_norm q hq] at hbound
  have hbound' : (torusLpNorm d s₂ F) ^ (m : ℝ) ≤ C₁ * (torusLpNorm d s₁ F) ^ (m : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 1)
      (pow_nonneg (torusLpNorm_nonneg d s₁ F) m))
  have hm_root := Real.rpow_le_rpow
    (Real.rpow_nonneg (torusLpNorm_nonneg d s₂ F) _) hbound' (one_div_nonneg.2 hmR_pos.le)
  rw [← Real.rpow_mul (torusLpNorm_nonneg d s₂ F), mul_one_div_cancel hmR_pos.ne', Real.rpow_one,
    Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg (torusLpNorm_nonneg d s₁ F) _),
    ← Real.rpow_mul (torusLpNorm_nonneg d s₁ F), mul_one_div_cancel hmR_pos.ne',
    Real.rpow_one] at hm_root
  have hcomb : (1 / (8 * (N : ℝ))) ^ (1 / s₂) * ((N : ℝ) / 4) ≤
      C₁ ^ (1 / (m : ℝ)) * (N : ℝ) ^ (1 - 1 / s₁) :=
    (hF_low s₂ hs₂_pos).trans <| hm_root.trans <|
      mul_le_mul_of_nonneg_left (hF_up s₁ hs₁_ge) (Real.rpow_nonneg hC₁_pos.le _)
  have hN_le : (N : ℝ) ^ (1 / s₁ - 1 / s₂) ≤ K := by
    have hsplit : (1 / (8 * (N : ℝ))) ^ (1 / s₂) =
        ((8 : ℝ) ^ (1 / s₂))⁻¹ * ((N : ℝ) ^ (1 / s₂))⁻¹ := by
      rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) hNR_pos.le, mul_inv]
    have h8pos : 0 < (8 : ℝ) ^ (1 / s₂) := Real.rpow_pos_of_pos (by norm_num) _
    have hNs2 : 0 < (N : ℝ) ^ (1 / s₂) := Real.rpow_pos_of_pos hNR_pos _
    have hNs1 : 0 < (N : ℝ) ^ (1 - 1 / s₁) := Real.rpow_pos_of_pos hNR_pos _
    rw [hsplit] at hcomb
    have hfac : 0 ≤ 4 * (8 : ℝ) ^ (1 / s₂) * (N : ℝ) ^ (1 / s₂) := by positivity
    have htmp := mul_le_mul_of_nonneg_left hcomb hfac
    have hlhs : 4 * (8 : ℝ) ^ (1 / s₂) * (N : ℝ) ^ (1 / s₂) *
        (((8 : ℝ) ^ (1 / s₂))⁻¹ * ((N : ℝ) ^ (1 / s₂))⁻¹ * ((N : ℝ) / 4)) = (N : ℝ) := by
      field_simp [h8pos.ne', hNs2.ne']
    rw [hlhs] at htmp
    have hN_eq : (N : ℝ) = (N : ℝ) ^ (1 / s₁ - 1 / s₂) *
        ((N : ℝ) ^ (1 / s₂) * (N : ℝ) ^ (1 - 1 / s₁)) := by
      rw [← Real.rpow_add hNR_pos, ← Real.rpow_add hNR_pos]; ring_nf; rw [Real.rpow_one]
    have hmul : (N : ℝ) ^ (1 / s₁ - 1 / s₂) * ((N : ℝ) ^ (1 / s₂) * (N : ℝ) ^ (1 - 1 / s₁)) ≤
        K * ((N : ℝ) ^ (1 / s₂) * (N : ℝ) ^ (1 - 1 / s₁)) := by
      rw [← hN_eq]; dsimp [K]; linarith
    exact le_of_mul_le_mul_right hmul (mul_pos hNs2 hNs1)
  have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg hK_pos.le _) hN_gt hexp
  rw [← Real.rpow_mul hK_pos.le, one_div_mul_cancel hexp.ne', Real.rpow_one] at hlt
  linarith

end RudinLambdaSet

/-! ### One-dimensional `Set ℤ` interface and equivalences -/

section OneDimInterface

/-- Canonical embedding $k \mapsto (k)$ of $\mathbb{Z}$ into $\mathbb{Z}^1 = \mathrm{Fin}\,1 \to
\mathbb{Z}$. -/
def intVec1 (k : ℤ) : Fin 1 → ℤ := fun _ ↦ k

theorem intVec1_def (k : ℤ) : intVec1 k = fun _ ↦ k := by rfl

@[simp, grind =] theorem intVec1_apply (k : ℤ) (i : Fin 1) : intVec1 k i = k := by rfl

@[simp] theorem intVec1_zero : intVec1 0 = 0 := by rfl

@[simp] theorem intVec1_add (j k : ℤ) : intVec1 (j + k) = intVec1 j + intVec1 k := by rfl

@[simp] theorem intVec1_neg (k : ℤ) : intVec1 (-k) = -intVec1 k := by rfl

theorem intVec1_injective : Function.Injective intVec1 := fun _ _ h ↦ congr_fun h 0

@[simp] theorem intVec1_inj {j k : ℤ} : intVec1 j = intVec1 k ↔ j = k := intVec1_injective.eq_iff

/-- Canonical additive group isomorphism $\mathbb{Z} \simeq_+ (\mathrm{Fin}\,1 \to \mathbb{Z})$. -/
def intVec1AddEquiv : ℤ ≃+ (Fin 1 → ℤ) where
  toFun := intVec1
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
  map_add' _ _ := rfl

theorem intVec1AddEquiv_def : (intVec1AddEquiv : ℤ → Fin 1 → ℤ) = intVec1 := by rfl

@[simp, grind =] theorem intVec1AddEquiv_apply (k : ℤ) : intVec1AddEquiv k = intVec1 k := by rfl

@[simp, grind =]
theorem intVec1AddEquiv_symm_apply (v : Fin 1 → ℤ) : intVec1AddEquiv.symm v = v 0 := by rfl

@[simp]
theorem intRealDot_intVec1 (k : ℤ) (t : Fin 1 → ℝ) :
    intRealDot (intVec1 k) t = (k : ℝ) * t 0 := by
  rw [intRealDot_def, Fin.sum_univ_one, intVec1_apply]

/-- One-dimensional trigonometric polynomial $\sum_{j \in A} a_j e(j\theta)$ on $\mathbb{R}$. -/
noncomputable def trigPoly1D (A : Finset ℤ) (a : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ j ∈ A, a j * expTwoPiI ((j : ℝ) * θ)

theorem trigPoly1D_def (A : Finset ℤ) (a : ℤ → ℂ) (θ : ℝ) :
    trigPoly1D A a θ = ∑ j ∈ A, a j * expTwoPiI ((j : ℝ) * θ) := by rfl

@[simp] theorem trigPoly1D_empty (a : ℤ → ℂ) (θ : ℝ) : trigPoly1D ∅ a θ = 0 := by simp [trigPoly1D]

@[simp]
theorem trigPoly1D_singleton (j : ℤ) (a : ℤ → ℂ) (θ : ℝ) :
    trigPoly1D {j} a θ = a j * expTwoPiI ((j : ℝ) * θ) := by simp [trigPoly1D]

@[simp]
theorem trigPoly1D_zero_coeff (A : Finset ℤ) (θ : ℝ) : trigPoly1D A 0 θ = 0 := by simp [trigPoly1D]

theorem trigPoly1D_add_coeff (A : Finset ℤ) (a b : ℤ → ℂ) (θ : ℝ) :
    trigPoly1D A (a + b) θ = trigPoly1D A a θ + trigPoly1D A b θ := by
  simp [trigPoly1D, add_mul, Finset.sum_add_distrib]

theorem trigPoly1D_smul_coeff (A : Finset ℤ) (c : ℂ) (a : ℤ → ℂ) (θ : ℝ) :
    trigPoly1D A (c • a) θ = c * trigPoly1D A a θ := by
  simp [trigPoly1D, Finset.mul_sum, mul_assoc]

theorem trigPoly1D_congr_coeff {A : Finset ℤ} {a b : ℤ → ℂ} (h : ∀ j ∈ A, a j = b j) (θ : ℝ) :
    trigPoly1D A a θ = trigPoly1D A b θ :=
  Finset.sum_congr rfl fun j hj ↦ by rw [h j hj]

@[fun_prop]
theorem continuous_trigPoly1D (A : Finset ℤ) (a : ℤ → ℂ) : Continuous (trigPoly1D A a) := by
  unfold trigPoly1D; fun_prop

/-- Identification of `trigPoly` on `Fin 1 → ℝ` along `intVec1` with `trigPoly1D`. -/
@[simp]
theorem trigPoly_map_intVec1 (A : Finset ℤ) (a : ℤ → ℂ) (t : Fin 1 → ℝ) :
    trigPoly (A.map ⟨intVec1, intVec1_injective⟩) (fun v ↦ a (v 0)) t = trigPoly1D A a (t 0) := by
  rw [trigPoly_def, trigPoly1D_def, Finset.sum_map]; simp

theorem trigPoly_one_eq_trigPoly1D (B : Finset (Fin 1 → ℤ)) (b : (Fin 1 → ℤ) → ℂ)
    (t : Fin 1 → ℝ) :
    trigPoly B b t =
      trigPoly1D (B.map intVec1AddEquiv.symm.toEmbedding) (fun j ↦ b (intVec1 j)) (t 0) := by
  rw [trigPoly_def, trigPoly1D_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hv : intVec1 (v 0) = v := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
  simp [hv, intRealDot_def]

/-- One-dimensional torus $L^p$ norm $(\int_0^1 \|F(\theta)\|^p\,\mathrm{d}\theta)^{1/p}$. -/
noncomputable def torusLpNorm1D (p : ℝ) (F : ℝ → ℂ) : ℝ :=
  (∫ θ in Set.Icc (0 : ℝ) 1, ‖F θ‖ ^ p) ^ (1 / p)

theorem torusLpNorm1D_def (p : ℝ) (F : ℝ → ℂ) :
    torusLpNorm1D p F = (∫ θ in Set.Icc (0 : ℝ) 1, ‖F θ‖ ^ p) ^ (1 / p) := by rfl

theorem torusLpNorm1D_nonneg (p : ℝ) (F : ℝ → ℂ) : 0 ≤ torusLpNorm1D p F :=
  Real.rpow_nonneg
    (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (1 / p)

theorem torusLpNorm1D_rpow {p : ℝ} (hp : 0 < p) (F : ℝ → ℂ) :
    (torusLpNorm1D p F) ^ p = ∫ θ in Set.Icc (0 : ℝ) 1, ‖F θ‖ ^ p := by
  rw [torusLpNorm1D, ← Real.rpow_mul
    (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma setIntegral_unitCube_one_comp_eval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    (∫ t in unitCube 1, g (t 0)) = ∫ θ in Set.Icc (0 : ℝ) 1, g θ := by
  have hmeas : volume.restrict (unitCube 1) =
      Measure.pi (fun _ : Fin 1 ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [unitCube_def, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  rw [hmeas]
  exact (measurePreserving_funUnique
    ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) (Fin 1)).integral_comp' g

/-- Measure-preserving identification between `torusLpNorm 1` and `torusLpNorm1D`. -/
@[simp]
theorem torusLpNorm_one_comp_eval (p : ℝ) (F : ℝ → ℂ) :
    torusLpNorm 1 p (fun t : Fin 1 → ℝ ↦ F (t 0)) = torusLpNorm1D p F := by
  rw [torusLpNorm_def, torusLpNorm1D_def]
  congr 1
  exact setIntegral_unitCube_one_comp_eval (fun θ ↦ ‖F θ‖ ^ p)

theorem torusLpNorm_one_eq_torusLpNorm1D (p : ℝ) (G : (Fin 1 → ℝ) → ℂ) :
    torusLpNorm 1 p G = torusLpNorm1D p (fun θ ↦ G (fun _ ↦ θ)) := by
  conv_lhs =>
    rw [show G = fun t : Fin 1 → ℝ ↦ G (fun _ ↦ t 0) from
      funext fun t ↦ congrArg G (funext fun i ↦ by rw [Fin.eq_zero i])]
  exact torusLpNorm_one_comp_eval p (fun θ ↦ G (fun _ ↦ θ))

theorem torusLpNorm1D_zero {p : ℝ} (hp : 0 < p) : torusLpNorm1D p 0 = 0 := by
  rw [← torusLpNorm_one_comp_eval]; exact torusLpNorm_zero hp

theorem torusLpNorm1D_trigPoly1D_singleton {p : ℝ} (hp : 0 < p) (j : ℤ) (a : ℤ → ℂ) :
    torusLpNorm1D p (trigPoly1D {j} a) = ‖a j‖ := by
  rw [← torusLpNorm_one_comp_eval, show (fun t : Fin 1 → ℝ ↦ trigPoly1D {j} a (t 0)) =
    trigPoly {intVec1 j} (fun v ↦ a (v 0)) from by ext t; simp,
    torusLpNorm_trigPoly_singleton hp, intVec1_apply]

theorem torusLpNorm1D_mono_exponent {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p)
    {F : ℝ → ℂ} (hF : Continuous F) :
    torusLpNorm1D q F ≤ torusLpNorm1D p F := by
  rw [← torusLpNorm_one_comp_eval, ← torusLpNorm_one_comp_eval]
  exact torusLpNorm_mono_exponent hq hqp (hF.comp (continuous_apply 0))

theorem torusLpNorm1D_interp_le {q r p θ : ℝ}
    (hq : 0 < q) (hp : 0 < p) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hinv : 1 / r = (1 - θ) / q + θ / p)
    {F : ℝ → ℂ} (hF : Continuous F) :
    torusLpNorm1D r F ≤ (torusLpNorm1D q F) ^ (1 - θ) * (torusLpNorm1D p F) ^ θ := by
  rw [← torusLpNorm_one_comp_eval, ← torusLpNorm_one_comp_eval, ← torusLpNorm_one_comp_eval]
  exact torusLpNorm_interp_le hq hp hθ₀ hθ₁ hinv (hF.comp (continuous_apply 0))

@[simp]
theorem torusLpNorm1D_two_trigPoly1D (A : Finset ℤ) (a : ℤ → ℂ) :
    torusLpNorm1D 2 (trigPoly1D A a) = Real.sqrt (∑ j ∈ A, ‖a j‖ ^ 2) := by
  rw [← torusLpNorm_one_comp_eval, show (fun t : Fin 1 → ℝ ↦ trigPoly1D A a (t 0)) =
    trigPoly (A.map ⟨intVec1, intVec1_injective⟩) (fun v ↦ a (v 0)) from
      funext fun t ↦ (trigPoly_map_intVec1 A a t).symm,
    torusLpNorm_two_trigPoly, l2CoeffNorm_eq_sqrt, Finset.sum_map]
  simp

/-- One-dimensional Riemann-sum convergence on $[0, 1]$: for every continuous $g \colon \mathbb{R}
\to \mathbb{R}$, $N^{-1} \sum_{m \in \mathrm{Fin}\,N} g(m / N) \to \int_0^1 g(\theta)\,
\mathrm{d}\theta$ as $N \to \infty$. -/
theorem tendsto_riemannSum_Icc_zero_one (g : ℝ → ℝ) (hg : Continuous g) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ m : Fin N, g (((m : ℕ) : ℝ) / (N : ℝ)))
      Filter.atTop (nhds (∫ θ in Set.Icc (0 : ℝ) 1, g θ)) := by
  have h1 := tendsto_riemannSum_unitCube (d := 1) (fun t : Fin 1 → ℝ ↦ g (t 0))
    (hg.comp (continuous_apply 0))
  rw [setIntegral_unitCube_one_comp_eval] at h1
  refine h1.congr fun N ↦ ?_
  rw [Nat.cast_one, Real.rpow_neg_one]
  congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N)) _ _ fun _ ↦ rfl

/-- One-dimensional $\Lambda(p)$ set predicate on `Set ℤ`, defined as `IsRudinLambdaSet` of its
canonical image in $\mathbb{Z}^1$. -/
def IsLambdaSet1D (S : Set ℤ) (p : ℝ) : Prop :=
  IsRudinLambdaSet (intVec1 '' S) p

theorem isLambdaSet1D_def (S : Set ℤ) (p : ℝ) :
    IsLambdaSet1D S p ↔ IsRudinLambdaSet (intVec1 '' S) p := by rfl

private lemma isRudinLambdaSetWithConst_image_intVec1_iff {S : Set ℤ} {p q C : ℝ} :
    IsRudinLambdaSetWithConst (intVec1 '' S) p q C ↔
      0 ≤ C ∧ ∀ (A : Finset ℤ), (A : Set ℤ) ⊆ S →
        ∀ a : ℤ → ℂ, torusLpNorm1D p (trigPoly1D A a) ≤ C * torusLpNorm1D q (trigPoly1D A a) := by
  rw [isRudinLambdaSetWithConst_def]
  refine and_congr_right fun _ ↦ ⟨fun h A hA a ↦ ?_, fun h B hB b ↦ ?_⟩
  · let B : Finset (Fin 1 → ℤ) := A.map ⟨intVec1, intVec1_injective⟩
    have hB : (B : Set (Fin 1 → ℤ)) ⊆ intVec1 '' S := fun v hv ↦ by
      rw [Finset.coe_map] at hv; exact Set.image_mono hA hv
    have hb := h B hB (fun v ↦ a (v 0))
    rwa [funext (trigPoly_map_intVec1 A a), torusLpNorm_one_comp_eval,
      torusLpNorm_one_comp_eval] at hb
  · let A : Finset ℤ := B.map intVec1AddEquiv.symm.toEmbedding
    have hA : (A : Set ℤ) ⊆ S := fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_map] at hj
      rcases hj with ⟨v, hvB, rfl⟩
      rcases hB (Finset.mem_coe.2 hvB) with ⟨k, hkS, hk_eq⟩
      have hvk : v 0 = k := by rw [← hk_eq, intVec1_apply]
      simpa [hvk] using hkS
    have htrig : trigPoly B b = fun t : Fin 1 → ℝ ↦ trigPoly1D A (fun j ↦ b (intVec1 j)) (t 0) :=
      funext (trigPoly_one_eq_trigPoly1D B b)
    rw [htrig, torusLpNorm_one_comp_eval, torusLpNorm_one_comp_eval]
    exact h A hA (fun j ↦ b (intVec1 j))

/-- Equivalence of `IsLambdaSet1D` with the 1D `Finset` $L^p$–$L^q$ bound on $[0, 1]$. -/
@[grind =]
theorem isLambdaSet1D_iff {S : Set ℤ} {p : ℝ} :
    IsLambdaSet1D S p ↔
      ∃ q : ℝ, 0 < q ∧ q < p ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (A : Finset ℤ), (A : Set ℤ) ⊆ S →
          ∀ a : ℤ → ℂ,
            torusLpNorm1D p (trigPoly1D A a) ≤ C * torusLpNorm1D q (trigPoly1D A a) := by
  rw [isLambdaSet1D_def, isRudinLambdaSet_def]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun _ ↦ isRudinLambdaSetWithConst_image_intVec1_iff

private lemma finsuppOnFinset1D_trigPoly_eq (A : Finset ℤ) (b : ℤ → ℂ) :
    ∃ a : ℤ →₀ ℂ,
      a.support ⊆ A ∧ trigPoly1D a.support a = trigPoly1D A b ∧
        ∑ j ∈ a.support, ‖a j‖ ^ 2 = ∑ j ∈ A, ‖b j‖ ^ 2 := by
  let a : ℤ →₀ ℂ :=
    Finsupp.onFinset A (fun j ↦ if j ∈ A then b j else 0) fun j hj ↦ by
      by_contra hnot; exact hj (ite_eq_right hnot)
  have hsupp : a.support ⊆ A := Finsupp.support_onFinset_subset
  have hval : ∀ j ∈ A, a j = b j := fun j hj ↦ ite_eq_left hj
  refine ⟨a, hsupp, ?_, ?_⟩
  · ext θ
    rw [trigPoly1D_def, trigPoly1D_def,
      Finset.sum_subset hsupp fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.1 hj]]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hval j hj]
  · rw [Finset.sum_subset hsupp fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.1 hj]]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hval j hj]

/-- Equivalence of `IsLambdaSet1D` with finitely supported coefficient sequences `a : ℤ →₀ ℂ`
whose support is contained in $S$. -/
theorem isLambdaSet1D_iff_finsupp {S : Set ℤ} {p : ℝ} :
    IsLambdaSet1D S p ↔
      ∃ q : ℝ, 0 < q ∧ q < p ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ a : ℤ →₀ ℂ, (a.support : Set ℤ) ⊆ S →
          torusLpNorm1D p (trigPoly1D a.support a) ≤
            C * torusLpNorm1D q (trigPoly1D a.support a) := by
  rw [isLambdaSet1D_iff]
  refine exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h a ha ↦ h a.support ha a, fun h A hA b ↦ ?_⟩
  rcases finsuppOnFinset1D_trigPoly_eq A b with ⟨a, hsupp, htrig, _⟩
  rw [← htrig]
  exact h a ((Finset.coe_subset.2 hsupp).trans hA)

/-- Independence of $q \in (0, p)$ in the one-dimensional $\Lambda(p)$ characterization. -/
theorem isLambdaSet1D_iff_forall_lt {S : Set ℤ} {p : ℝ} (hp : 0 < p) :
    IsLambdaSet1D S p ↔
      ∀ q : ℝ, 0 < q → q < p → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (A : Finset ℤ), (A : Set ℤ) ⊆ S →
          ∀ a : ℤ → ℂ,
            torusLpNorm1D p (trigPoly1D A a) ≤ C * torusLpNorm1D q (trigPoly1D A a) := by
  rw [isLambdaSet1D_def, isRudinLambdaSet_iff_forall_lt hp]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    exists_congr fun _ ↦ isRudinLambdaSetWithConst_image_intVec1_iff

/-- For $p > 2$, `IsLambdaSet1D S p` coincides with `IsLambdaSet (intVec1 '' S) p`. -/
theorem isLambdaSet1D_iff_isLambdaSet {S : Set ℤ} {p : ℝ} (hp : 2 < p) :
    IsLambdaSet1D S p ↔ IsLambdaSet (intVec1 '' S) p := by
  rw [isLambdaSet1D_def, isRudinLambdaSet_iff_isLambdaSet hp]

/-- Bridge rewriting `IsLambdaSet (intVec1 '' S) p` into the 1D $L^p$–$\ell^2$ form. -/
theorem isLambdaSet_image_intVec1_iff {S : Set ℤ} {p : ℝ} :
    IsLambdaSet (intVec1 '' S) p ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Finset ℤ), (A : Set ℤ) ⊆ S →
        ∀ a : ℤ → ℂ,
          torusLpNorm1D p (trigPoly1D A a) ≤ C * Real.sqrt (∑ j ∈ A, ‖a j‖ ^ 2) := by
  rw [isLambdaSet_iff]
  refine exists_congr fun C ↦ ?_
  rw [← isRudinLambdaSetWithConst_two_iff_isLambdaSetWithConst,
    isRudinLambdaSetWithConst_image_intVec1_iff]
  simp

/-- For $p > 2$, `IsLambdaSet1D S p` is equivalent to the one-dimensional `Finset` $L^p$–$\ell^2$
bound $\|P_{A, a}^{(1)}\|_{L^p([0, 1])} \le C (\sum_{j \in A} \|a_j\|^2)^{1/2}$. -/
theorem isLambdaSet1D_iff_l2 {S : Set ℤ} {p : ℝ} (hp : 2 < p) :
    IsLambdaSet1D S p ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Finset ℤ), (A : Set ℤ) ⊆ S →
        ∀ a : ℤ → ℂ,
          torusLpNorm1D p (trigPoly1D A a) ≤ C * Real.sqrt (∑ j ∈ A, ‖a j‖ ^ 2) := by
  rw [isLambdaSet1D_iff_isLambdaSet hp, isLambdaSet_image_intVec1_iff]

/-- For $p > 2$, `IsLambdaSet1D S p` is equivalent to the one-dimensional `Finsupp` $L^p$–$\ell^2$
bound for finitely supported sequences `a : ℤ →₀ ℂ` with `(a.support : Set ℤ) ⊆ S`. -/
theorem isLambdaSet1D_iff_l2_finsupp {S : Set ℤ} {p : ℝ} (hp : 2 < p) :
    IsLambdaSet1D S p ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℤ →₀ ℂ, (a.support : Set ℤ) ⊆ S →
        torusLpNorm1D p (trigPoly1D a.support a) ≤
          C * Real.sqrt (∑ j ∈ a.support, ‖a j‖ ^ 2) := by
  rw [isLambdaSet1D_iff_l2 hp]
  refine exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h a ha ↦ h a.support ha a, fun h A hA b ↦ ?_⟩
  rcases finsuppOnFinset1D_trigPoly_eq A b with ⟨a, hsupp, htrig, hsum⟩
  rw [← htrig, ← hsum]
  exact h a ((Finset.coe_subset.2 hsupp).trans hA)

/-- Subset monotonicity of `IsLambdaSet1D`. -/
theorem IsLambdaSet1D.mono_subset {S₁ S₂ : Set ℤ} {p : ℝ}
    (h : IsLambdaSet1D S₂ p) (hsub : S₁ ⊆ S₂) : IsLambdaSet1D S₁ p :=
  (isLambdaSet1D_def S₁ p).2 (((isLambdaSet1D_def S₂ p).1 h).mono_subset (Set.image_mono hsub))

/-- Downward exponent monotonicity of `IsLambdaSet1D`. -/
theorem IsLambdaSet1D.mono_exponent {S : Set ℤ} {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) (h : IsLambdaSet1D S p₂) :
    IsLambdaSet1D S p₁ :=
  (isLambdaSet1D_def S p₁).2 (((isLambdaSet1D_def S p₂).1 h).mono_exponent hp₁ hp₁₂)

theorem isLambdaSet1D_empty {p : ℝ} (hp : 0 < p) : IsLambdaSet1D ∅ p := by
  rw [isLambdaSet1D_def, Set.image_empty]; exact isRudinLambdaSet_empty hp

/-- Every singleton $\{j\} \subset \mathbb{Z}$ is a 1D $\Lambda(p)$ set for $p > 0$. -/
theorem isLambdaSet1D_singleton (j : ℤ) {p : ℝ} (hp : 0 < p) : IsLambdaSet1D {j} p := by
  rw [isLambdaSet1D_def, Set.image_singleton]; exact isRudinLambdaSet_singleton (intVec1 j) hp

/-- The full integer group $\mathbb{Z}$ is not a 1D $\Lambda(p)$ set for any $0 < p < \infty$. -/
theorem not_isLambdaSet1D_univ {p : ℝ} (hp : 0 < p) : ¬ IsLambdaSet1D Set.univ p := by
  rw [isLambdaSet1D_def, ← intVec1AddEquiv_def,
    Set.image_univ_of_surjective intVec1AddEquiv.surjective]
  exact not_isRudinLambdaSet_univ le_rfl hp

end OneDimInterface

end PaperLib.LambdaSet
