module

public import PaperLib.Analysis.MicrolocalRadialPropagation.CoordOpAlgebra
public import PaperLib.Analysis.MicrolocalRadialPropagation.BCoordField
public import PaperLib.Analysis.MicrolocalRadialPropagation.CollarBSymbol

/-!
# Scaled Drifting Weyl Profiles and Cylindrical Decay Bounds

Constructs 1D scaled drifting Schwartz profiles $\psi_{L, x_0}(x) = L^{-1/2} \psi_0((x - x_0)/L)$
and proves uniform cylindrical Bessel-potential norm bounds and $O(1/L)$ freeze-at-zero
normal-operator decay bounds for product waves.

## Main declarations

- `Microlocal.weylScaledBump`: scaled drifting 1D Schwartz bump.
- `Microlocal.exists_weylScaled_norm_bounds`: uniform lower/upper cylindrical Sobolev bounds.
- `Microlocal.exists_weylScaled_normal_decay`: $O(1/L)$ normal-operator decay bound.
-/

public section

noncomputable section

open scoped Manifold ContDiff Real InnerProductSpace FourierTransform SchwartzMap LineDeriv
open MeasureTheory Set Topology Filter Bundle
open TauCeti

namespace Microlocal

/-! ### Section 1: Scaled Drifting 1D Schwartz Bumps and Cylindrical Norm Bounds -/

section WeylBumps

/-- Compactly supported smooth $1$-dimensional Weyl base profile $\chi_0 \in \mathcal{S}(\mathbb{R},
\mathbb{C})$ supported in $[-1/2, 1/2]$ and equal to $1$ on $[-1/4, 1/4]$. -/
def weylBaseBump : 𝓢(ℝ, ℂ) :=
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

private lemma weylBaseBump_ne_zero : weylBaseBump ≠ 0 := by
  intro h0
  have hval : weylBaseBump 0 = 1 := by
    let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    have h1 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    change ((b 0 : ℝ) : ℂ) = 1
    rw [h1, Complex.ofReal_one]
  rw [h0] at hval
  norm_num at hval

private lemma weylBaseBump_eq_zero_of_abs_ge {x : ℝ} (hx : 1 / 2 ≤ |x|) :
    weylBaseBump x = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hnb : x ∉ Function.support b := by
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
    exact not_lt.mpr hx
  have hb0 : b x = 0 := Function.notMem_support.mp hnb
  change ((b x : ℝ) : ℂ) = 0
  rw [hb0, Complex.ofReal_zero]

/-- $L^2$-normalized dilated and translated Weyl radial bump
$x \mapsto L^{-1/2} \chi_0((x - x_0)/L)$ supported in $[x_0 - L/2, x_0 + L/2]$. -/
def weylScaledBump (L x₀ : ℝ) (hL : 1 ≤ L) : 𝓢(ℝ, ℂ) :=
  let f : ℝ → ℂ := fun x ↦ (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * weylBaseBump ((x - x₀) / L)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hcs : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_Icc (a := x₀ - L / 2) (b := x₀ + L / 2)) fun x hx ↦ by
      have habs : 1 / 2 ≤ |(x - x₀) / L| := by
        rw [abs_div, abs_of_pos hLpos, le_div_iff₀ hLpos]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      dsimp only [f]
      rw [weylBaseBump_eq_zero_of_abs_ge habs, mul_zero]
  have hcd : ContDiff ℝ ∞ f :=
    contDiff_const.mul (weylBaseBump.smooth'.comp
      ((contDiff_id.sub contDiff_const).div_const L))
  hcs.toSchwartzMap hcd

@[simp]
lemma weylScaledBump_apply (L x₀ : ℝ) (hL : 1 ≤ L) (x : ℝ) :
    weylScaledBump L x₀ hL x = (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * weylBaseBump ((x - x₀) / L) := by
  unfold weylScaledBump
  exact HasCompactSupport.toSchwartzMap_toFun _ _ x

lemma weylScaledBump_eq_zero_of_notMem_Icc (L x₀ : ℝ) (hL : 1 ≤ L) {x : ℝ}
    (hx : x ∉ Set.Icc (x₀ - L / 2) (x₀ + L / 2)) :
    weylScaledBump L x₀ hL x = 0 := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have habs : 1 / 2 ≤ |(x - x₀) / L| := by
    rw [abs_div, abs_of_pos hLpos, le_div_iff₀ hLpos]
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hlt | hgt
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [weylScaledBump_apply, weylBaseBump_eq_zero_of_abs_ge habs, mul_zero]

private lemma norm_fourier_weylScaledBump_sq (L x₀ : ℝ) (hL : 1 ≤ L) (θ : ℝ) :
    ‖𝓕 (weylScaledBump L x₀ hL) θ‖ ^ 2 = L * ‖𝓕 weylBaseBump (L * θ)‖ ^ 2 := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have h1 : 𝓕 (weylScaledBump L x₀ hL) θ =
      ∫ x : ℝ, 𝐞 (-(x * θ)) •
        ((((Real.sqrt L)⁻¹ : ℝ) : ℂ) * weylBaseBump ((x - x₀) / L)) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [weylScaledBump_apply, RCLike.inner_apply, conj_trivial]
    congr 2; ring
  have h2 : 𝓕 (weylScaledBump L x₀ hL) θ =
      ((L * (Real.sqrt L)⁻¹ : ℝ) : ℂ) * (𝐞 (-(x₀ * θ)) • 𝓕 weylBaseBump (L * θ)) := by
    rw [h1]
    have hshift := integral_add_right_eq_self (μ := volume)
      (fun x : ℝ ↦ 𝐞 (-(x * θ)) • ((((Real.sqrt L)⁻¹ : ℝ) : ℂ) * weylBaseBump ((x - x₀) / L))) x₀
    rw [← hshift]
    have hscale := Measure.integral_comp_mul_left
      (fun y : ℝ ↦ 𝐞 (-((y + x₀) * θ)) •
        ((((Real.sqrt L)⁻¹ : ℝ) : ℂ) * weylBaseBump ((y + x₀ - x₀) / L))) L
    have hinv : ∫ y : ℝ, 𝐞 (-((y + x₀) * θ)) •
        ((((Real.sqrt L)⁻¹ : ℝ) : ℂ) * weylBaseBump ((y + x₀ - x₀) / L)) =
        L • ∫ t : ℝ, 𝐞 (-((L * t + x₀) * θ)) •
          ((((Real.sqrt L)⁻¹ : ℝ) : ℂ) * weylBaseBump ((L * t + x₀ - x₀) / L)) := by
      rw [hscale, abs_inv, abs_of_pos hLpos, smul_smul, mul_inv_cancel₀ hLpos.ne', one_smul]
    rw [hinv, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
    congr 1
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, Circle.smul_def, smul_eq_mul,
      ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    have hdiv : (L * t + x₀ - x₀) / L = t := by
      rw [add_sub_cancel_right, mul_div_cancel_left₀ t hLpos.ne']
    rw [hdiv, RCLike.inner_apply, conj_trivial]
    have hexp : -((L * t + x₀) * θ) = -(x₀ * θ) + -(L * θ * t) := by ring
    rw [hexp, AddChar.map_add_eq_mul, mul_smul]
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [h2, norm_mul, Circle.norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    mul_pow, mul_pow, inv_pow, Real.sq_sqrt hLpos.le]
  field_simp [hLpos.ne']

private lemma cyl_peetre_le_weyl (ζ θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    1 + (ζ + θ) ^ 2 + r ≤ 2 * (1 + θ ^ 2) * (1 + ζ ^ 2 + r) := by
  nlinarith [sq_nonneg (ζ - θ), sq_nonneg (ζ * θ), mul_nonneg (sq_nonneg θ) hr]

private lemma paramSobolevNormSq_shift_bounds {n : ℕ} (s ζ θ : ℝ)
    (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    (2 * (1 + θ ^ 2)) ^ (-|s|) * paramSobolevNormSq s ζ g ≤
        paramSobolevNormSq s (θ + ζ) g ∧
      paramSobolevNormSq s (θ + ζ) g ≤
        (2 * (1 + θ ^ 2)) ^ |s| * paramSobolevNormSq s ζ g := by
  have hint_z : Integrable (fun η : TauCeti.CoordinateSpace n ↦
      (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s * ‖𝓕 g η‖ ^ 2) volume := by
    have h := integrable_paramSobolevNormSq_partialFourierX s (prodWave ζ weylBaseBump g)
    have h2 : Integrable (fun η : TauCeti.CoordinateSpace n ↦
        (1 + ‖η‖ ^ 2) ^ s * ‖𝓕 g η‖ ^ 2) volume := by
      have hL2 := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s g 2
      have h1 := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
      exact h1.congr (.of_forall fun η ↦ by
        dsimp only
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
          ← Real.rpow_natCast ((1 + ‖η‖ ^ 2) ^ (s / 2)) 2, ← Real.rpow_mul (by positivity)]
        congr 2; ring)
    refine (h2.const_mul ((2 * (1 + ζ ^ 2)) ^ |s|)).mono' ?_ (.of_forall fun η ↦ ?_)
    · exact (((continuous_const.add (continuous_norm.pow 2)).rpow_const fun η ↦
        Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ζ ^ 2 + ‖η‖ ^ 2))).mul
        ((𝓕 g).continuous.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hpe := cyl_peetre_le_weyl 0 ζ (sq_nonneg ‖η‖)
      have hpe' : 1 + ζ ^ 2 + ‖η‖ ^ 2 ≤ 2 * (1 + ζ ^ 2) * (1 + ‖η‖ ^ 2) := by
        simpa using hpe
      have hlo : 1 + ‖η‖ ^ 2 ≤ 1 + ζ ^ 2 + ‖η‖ ^ 2 := by nlinarith [sq_nonneg ζ]
      by_cases hs : 0 ≤ s
      · rw [abs_of_nonneg hs, ← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hpe' hs
      · have hs' : s ≤ 0 := le_of_not_ge hs
        rw [abs_of_nonpos hs']
        calc (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s
            ≤ (1 + ‖η‖ ^ 2) ^ s := Real.rpow_le_rpow_of_nonpos (by positivity) hlo hs'
          _ ≤ (2 * (1 + ζ ^ 2)) ^ (-s) * (1 + ‖η‖ ^ 2) ^ s :=
              le_mul_of_one_le_left (by positivity)
                (Real.one_le_rpow (by nlinarith [sq_nonneg ζ]) (by linarith))
  have hint_t : Integrable (fun η : TauCeti.CoordinateSpace n ↦
      (1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2) ^ s * ‖𝓕 g η‖ ^ 2) volume := by
    refine (hint_z.const_mul ((2 * (1 + θ ^ 2)) ^ |s|)).mono' ?_ (.of_forall fun η ↦ ?_)
    · exact (((continuous_const.add (continuous_norm.pow 2)).rpow_const fun η ↦
        Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2))).mul
        ((𝓕 g).continuous.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hup := cyl_peetre_le_weyl ζ θ (sq_nonneg ‖η‖)
      have hdn := cyl_peetre_le_weyl (θ + ζ) (-θ) (sq_nonneg ‖η‖)
      have hup' : 1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2 ≤ 2 * (1 + θ ^ 2) * (1 + ζ ^ 2 + ‖η‖ ^ 2) := by
        simpa [add_comm] using hup
      have hdn' : 1 + ζ ^ 2 + ‖η‖ ^ 2 ≤ 2 * (1 + θ ^ 2) * (1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2) := by
        simpa [add_assoc, neg_sq] using hdn
      by_cases hs : 0 ≤ s
      · rw [abs_of_nonneg hs, ← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hup' hs
      · have hs' : s ≤ 0 := le_of_not_ge hs
        rw [abs_of_nonpos hs']
        have hpos2 : (0 : ℝ) < 2 * (1 + θ ^ 2) := by positivity
        have hinv : (2 * (1 + θ ^ 2))⁻¹ * (1 + ζ ^ 2 + ‖η‖ ^ 2) ≤ 1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2 := by
          rw [inv_mul_le_iff₀ hpos2]; exact hdn'
        calc (1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2) ^ s
            ≤ ((2 * (1 + θ ^ 2))⁻¹ * (1 + ζ ^ 2 + ‖η‖ ^ 2)) ^ s :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hinv hs'
          _ = (2 * (1 + θ ^ 2)) ^ (-s) * (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s := by
              rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hpos2.le,
                ← Real.rpow_neg hpos2.le]
  rw [paramSobolevNormSq_def, paramSobolevNormSq_def, ← integral_const_mul, ← integral_const_mul]
  constructor
  · refine integral_mono (hint_z.const_mul _) hint_t fun η ↦ ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hup := cyl_peetre_le_weyl ζ θ (sq_nonneg ‖η‖)
    have hdn := cyl_peetre_le_weyl (θ + ζ) (-θ) (sq_nonneg ‖η‖)
    have hup' : 1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2 ≤ 2 * (1 + θ ^ 2) * (1 + ζ ^ 2 + ‖η‖ ^ 2) := by
      simpa [add_comm] using hup
    have hdn' : 1 + ζ ^ 2 + ‖η‖ ^ 2 ≤ 2 * (1 + θ ^ 2) * (1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2) := by
      simpa [add_assoc, neg_sq] using hdn
    have hpos2 : (0 : ℝ) < 2 * (1 + θ ^ 2) := by positivity
    by_cases hs : 0 ≤ s
    · rw [abs_of_nonneg hs, Real.rpow_neg hpos2.le, ← Real.inv_rpow hpos2.le,
        ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hs
      rw [inv_mul_le_iff₀ hpos2]; exact hdn'
    · have hs' : s ≤ 0 := le_of_not_ge hs
      rw [abs_of_nonpos hs', neg_neg, ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hup' hs'
  · refine integral_mono hint_t (hint_z.const_mul _) fun η ↦ ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hup := cyl_peetre_le_weyl ζ θ (sq_nonneg ‖η‖)
    have hdn := cyl_peetre_le_weyl (θ + ζ) (-θ) (sq_nonneg ‖η‖)
    have hup' : 1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2 ≤ 2 * (1 + θ ^ 2) * (1 + ζ ^ 2 + ‖η‖ ^ 2) := by
      simpa [add_comm] using hup
    have hdn' : 1 + ζ ^ 2 + ‖η‖ ^ 2 ≤ 2 * (1 + θ ^ 2) * (1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2) := by
      simpa [add_assoc, neg_sq] using hdn
    have hpos2 : (0 : ℝ) < 2 * (1 + θ ^ 2) := by positivity
    by_cases hs : 0 ≤ s
    · rw [abs_of_nonneg hs, ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hup' hs
    · have hs' : s ≤ 0 := le_of_not_ge hs
      rw [abs_of_nonpos hs']
      have hinv : (2 * (1 + θ ^ 2))⁻¹ * (1 + ζ ^ 2 + ‖η‖ ^ 2) ≤ 1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2 := by
        rw [inv_mul_le_iff₀ hpos2]; exact hdn'
      calc (1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2) ^ s
          ≤ ((2 * (1 + θ ^ 2))⁻¹ * (1 + ζ ^ 2 + ‖η‖ ^ 2)) ^ s :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hinv hs'
        _ = (2 * (1 + θ ^ 2)) ^ (-s) * (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s := by
            rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hpos2.le,
              ← Real.rpow_neg hpos2.le]

private lemma integrable_rpow_fourier_weylBaseBump (a : ℝ) :
    Integrable (fun t : ℝ ↦ (2 * (1 + t ^ 2)) ^ a * ‖𝓕 weylBaseBump t‖ ^ 2) volume := by
  have hL2 := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (max a 0) weylBaseBump 2
  have h1 := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
  have h2 : Integrable (fun t : ℝ ↦ (1 + t ^ 2) ^ (max a 0) * ‖𝓕 weylBaseBump t‖ ^ 2) volume :=
    h1.congr (.of_forall fun t ↦ by
      dsimp only
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
        ← Real.rpow_natCast ((1 + ‖t‖ ^ 2) ^ (max a 0 / 2)) 2, ← Real.rpow_mul (by positivity),
        Real.norm_eq_abs, sq_abs]
      congr 2; ring)
  refine (h2.const_mul (2 ^ max a 0)).mono' ?_ (.of_forall fun t ↦ ?_)
  · exact (((continuous_const.mul (continuous_const.add (continuous_pow 2))).rpow_const fun t ↦
      Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 2 * (1 + t ^ 2)))).mul
      ((𝓕 weylBaseBump).continuous.norm.pow 2)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), ← mul_assoc,
      ← Real.mul_rpow zero_le_two (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg t]) (le_max_left a 0))
      (sq_nonneg _)

/-- Uniform $H^s$ norm equivalence for `prodWave ζ (weylScaledBump L x₀ hL) g` across all
widths `L ≥ 1` and centers `x₀ : ℝ`. -/
lemma exists_weylScaled_norm_bounds {n : ℕ} (s : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (L x₀ : ℝ) (hL : 1 ≤ L) (ζ : ℝ) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)),
        c₁ * paramSobolevNormSq s ζ g ≤
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
            (prodWave ζ (weylScaledBump L x₀ hL) g)‖ ^ 2 ∧
        ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
            (prodWave ζ (weylScaledBump L x₀ hL) g)‖ ^ 2 ≤
          c₂ * paramSobolevNormSq s ζ g := by
  have hint_pos := integrable_rpow_fourier_weylBaseBump |s|
  have hint_neg := integrable_rpow_fourier_weylBaseBump (-|s|)
  have hF_ne : ∃ t₀ : ℝ, 𝓕 weylBaseBump t₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hF0 : 𝓕 weylBaseBump = 0 := by ext t; exact hall t
    have h0 : weylBaseBump = 0 := by
      have h1 : 𝓕⁻ (𝓕 weylBaseBump) = weylBaseBump := FourierPair.fourierInv_fourier_eq _
      have h2 : 𝓕⁻ (𝓕 (0 : 𝓢(ℝ, ℂ))) = 0 := FourierPair.fourierInv_fourier_eq 0
      have hF0' : 𝓕 (0 : 𝓢(ℝ, ℂ)) = 0 := FourierTransform.fourier_zero
      calc weylBaseBump = 𝓕⁻ (𝓕 weylBaseBump) := h1.symm
        _ = 𝓕⁻ (𝓕 (0 : 𝓢(ℝ, ℂ))) := congrArg 𝓕⁻ (hF0.trans hF0'.symm)
        _ = 0 := h2
    exact weylBaseBump_ne_zero h0
  let c₁ : ℝ := ∫ t : ℝ, (2 * (1 + t ^ 2)) ^ (-|s|) * ‖𝓕 weylBaseBump t‖ ^ 2
  let c₂ : ℝ := ∫ t : ℝ, (2 * (1 + t ^ 2)) ^ |s| * ‖𝓕 weylBaseBump t‖ ^ 2
  have hc₁_pos : 0 < c₁ := by
    obtain ⟨t₀, ht₀⟩ := hF_ne
    have hcont : Continuous (fun t : ℝ ↦ (2 * (1 + t ^ 2)) ^ (-|s|) * ‖𝓕 weylBaseBump t‖ ^ 2) :=
      ((continuous_const.mul (continuous_const.add (continuous_pow 2))).rpow_const fun t ↦
        Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 2 * (1 + t ^ 2)))).mul
        ((𝓕 weylBaseBump).continuous.norm.pow 2)
    have hpos₀ : 0 < (2 * (1 + t₀ ^ 2)) ^ (-|s|) * ‖𝓕 weylBaseBump t₀‖ ^ 2 :=
      mul_pos (Real.rpow_pos_of_pos (by positivity) _) (sq_pos_of_pos (norm_pos_iff.mpr ht₀))
    exact (integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity) hint_neg).mpr
      (hcont.isOpen_support.measure_pos volume ⟨t₀, hpos₀.ne'⟩)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁_pos <|
    integral_mono hint_neg hint_pos fun t ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg t]) (by linarith [abs_nonneg s]))
      (sq_nonneg _)
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun L x₀ hL ζ g ↦ ?_⟩
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let ψ := weylScaledBump L x₀ hL
  have hdis := norm_toBessel_sq_eq_integral_paramSobolevNormSq s (prodWave ζ ψ g)
  have hfactor : ∀ τ : ℝ, paramSobolevNormSq s τ (partialFourierX (prodWave ζ ψ g) τ) =
      ‖𝓕 ψ (τ - ζ)‖ ^ 2 * paramSobolevNormSq s τ g := fun τ ↦ by
    rw [paramSobolevNormSq_def, paramSobolevNormSq_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp only
    rw [fourier_partialFourierX, fourier_prodWave, norm_mul, mul_pow]
    ring
  have hint_dis := integrable_paramSobolevNormSq_partialFourierX s (prodWave ζ ψ g)
  have hint_θ : Integrable (fun θ : ℝ ↦
      ‖𝓕 ψ θ‖ ^ 2 * paramSobolevNormSq s (θ + ζ) g) volume :=
    (hint_dis.comp_add_right ζ).congr (.of_forall fun θ ↦ by
      dsimp only
      rw [hfactor (θ + ζ), add_sub_cancel_right])
  have hint_t : Integrable (fun t : ℝ ↦
      ‖𝓕 weylBaseBump t‖ ^ 2 * paramSobolevNormSq s (t / L + ζ) g) volume := by
    have h1 := hint_θ.comp_mul_left' (inv_ne_zero hLpos.ne')
    have h2 : Integrable (fun t : ℝ ↦
        L⁻¹ * (‖𝓕 ψ (L⁻¹ * t)‖ ^ 2 * paramSobolevNormSq s (L⁻¹ * t + ζ) g)) volume :=
      h1.const_mul L⁻¹
    refine h2.congr (.of_forall fun t ↦ ?_)
    dsimp only
    rw [norm_fourier_weylScaledBump_sq L x₀ hL (L⁻¹ * t), mul_inv_cancel_left₀ hLpos.ne',
      inv_mul_eq_div]
    field_simp [hLpos.ne']
  have hmain_eq : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (prodWave ζ ψ g)‖ ^ 2 =
      ∫ t : ℝ, ‖𝓕 weylBaseBump t‖ ^ 2 * paramSobolevNormSq s (t / L + ζ) g := by
    rw [hdis]
    have hsh : (∫ τ : ℝ, paramSobolevNormSq s τ (partialFourierX (prodWave ζ ψ g) τ)) =
        ∫ θ : ℝ, ‖𝓕 ψ θ‖ ^ 2 * paramSobolevNormSq s (θ + ζ) g := by
      rw [← integral_add_right_eq_self _ ζ]
      refine integral_congr_ae (.of_forall fun θ ↦ ?_)
      dsimp only
      rw [hfactor (θ + ζ), add_sub_cancel_right]
    rw [hsh]
    have hsc := Measure.integral_comp_mul_left
      (fun t : ℝ ↦ ‖𝓕 weylBaseBump t‖ ^ 2 * paramSobolevNormSq s (t / L + ζ) g) L
    have heq : (fun θ : ℝ ↦ ‖𝓕 ψ θ‖ ^ 2 * paramSobolevNormSq s (θ + ζ) g) =
        fun θ : ℝ ↦ L * (‖𝓕 weylBaseBump (L * θ)‖ ^ 2 *
          paramSobolevNormSq s (L * θ / L + ζ) g) := by
      funext θ
      rw [norm_fourier_weylScaledBump_sq L x₀ hL θ, mul_div_cancel_left₀ θ hLpos.ne', mul_assoc]
    rw [heq, integral_const_mul, hsc, abs_inv, abs_of_pos hLpos, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul]
  rw [hmain_eq]
  have hsq_le : ∀ t : ℝ, (t / L) ^ 2 ≤ t ^ 2 := fun t ↦ by
    rw [div_pow]
    exact div_le_self (sq_nonneg t) (by nlinarith)
  have hbase_le : ∀ t : ℝ, 2 * (1 + (t / L) ^ 2) ≤ 2 * (1 + t ^ 2) := fun t ↦ by
    linarith [hsq_le t]
  constructor
  · calc c₁ * paramSobolevNormSq s ζ g
        = ∫ t : ℝ, ((2 * (1 + t ^ 2)) ^ (-|s|) * ‖𝓕 weylBaseBump t‖ ^ 2) *
            paramSobolevNormSq s ζ g := (integral_mul_const _ _).symm
      _ ≤ ∫ t : ℝ, ‖𝓕 weylBaseBump t‖ ^ 2 * paramSobolevNormSq s (t / L + ζ) g := by
          refine integral_mono (hint_neg.mul_const _) hint_t fun t ↦ ?_
          have hlo := (paramSobolevNormSq_shift_bounds s ζ (t / L) g).1
          have hpow : (2 * (1 + t ^ 2)) ^ (-|s|) ≤ (2 * (1 + (t / L) ^ 2)) ^ (-|s|) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (hbase_le t) (neg_nonpos.mpr (abs_nonneg s))
          calc ((2 * (1 + t ^ 2)) ^ (-|s|) * ‖𝓕 weylBaseBump t‖ ^ 2) *
                paramSobolevNormSq s ζ g
              = ‖𝓕 weylBaseBump t‖ ^ 2 *
                  ((2 * (1 + t ^ 2)) ^ (-|s|) * paramSobolevNormSq s ζ g) := by ring
            _ ≤ ‖𝓕 weylBaseBump t‖ ^ 2 *
                  ((2 * (1 + (t / L) ^ 2)) ^ (-|s|) * paramSobolevNormSq s ζ g) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow ?_) (sq_nonneg _)
                rw [paramSobolevNormSq_def]
                exact integral_nonneg fun _ ↦ by positivity
            _ ≤ ‖𝓕 weylBaseBump t‖ ^ 2 * paramSobolevNormSq s (t / L + ζ) g :=
                mul_le_mul_of_nonneg_left hlo (sq_nonneg _)
  · calc ∫ t : ℝ, ‖𝓕 weylBaseBump t‖ ^ 2 * paramSobolevNormSq s (t / L + ζ) g
        ≤ ∫ t : ℝ, ((2 * (1 + t ^ 2)) ^ |s| * ‖𝓕 weylBaseBump t‖ ^ 2) *
            paramSobolevNormSq s ζ g := by
          refine integral_mono hint_t (hint_pos.mul_const _) fun t ↦ ?_
          have hup := (paramSobolevNormSq_shift_bounds s ζ (t / L) g).2
          have hpow : (2 * (1 + (t / L) ^ 2)) ^ |s| ≤ (2 * (1 + t ^ 2)) ^ |s| :=
            Real.rpow_le_rpow (by positivity) (hbase_le t) (abs_nonneg s)
          calc ‖𝓕 weylBaseBump t‖ ^ 2 * paramSobolevNormSq s (t / L + ζ) g
              ≤ ‖𝓕 weylBaseBump t‖ ^ 2 *
                  ((2 * (1 + (t / L) ^ 2)) ^ |s| * paramSobolevNormSq s ζ g) :=
                mul_le_mul_of_nonneg_left hup (sq_nonneg _)
            _ ≤ ‖𝓕 weylBaseBump t‖ ^ 2 *
                  ((2 * (1 + t ^ 2)) ^ |s| * paramSobolevNormSq s ζ g) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow ?_) (sq_nonneg _)
                rw [paramSobolevNormSq_def]
                exact integral_nonneg fun _ ↦ by positivity
            _ = ((2 * (1 + t ^ 2)) ^ |s| * ‖𝓕 weylBaseBump t‖ ^ 2) *
                  paramSobolevNormSq s ζ g := by ring
      _ = c₂ * paramSobolevNormSq s ζ g := integral_mul_const _ _

private lemma partialFourierX_prodWave {n : ℕ} (ζ₀ τ : ℝ) (ψ : 𝓢(ℝ, ℂ))
    (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    partialFourierX (prodWave ζ₀ ψ g) τ = 𝓕 ψ (τ - ζ₀) • g := by
  ext z
  rw [partialFourierX_apply, smul_apply, smul_eq_mul, SchwartzMap.fourier_coe,
    Real.fourier_eq, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [prodWave_apply, consCoord_zero, tailCoord_consCoord, RCLike.inner_apply, conj_trivial]
  have hexp : -(x * τ) + ζ₀ * x = -((τ - ζ₀) * x) := by ring
  simp only [Circle.smul_def, smul_eq_mul]
  calc (𝐞 (-(x * τ)) : ℂ) * ((𝐞 (ζ₀ * x) : ℂ) * ψ x * g z)
      = ((𝐞 (-(x * τ)) : ℂ) * (𝐞 (ζ₀ * x) : ℂ)) * ψ x * g z := by ring
    _ = (𝐞 (-(x * τ) + ζ₀ * x) : ℂ) * ψ x * g z := by
        rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    _ = (𝐞 (-((τ - ζ₀) * x)) : ℂ) * ψ x * g z := by rw [hexp]

private lemma norm_pow_sub_pow_le_linear (k d : ℕ) (hd : d ≤ k) (ζ₀ θ : ℝ) :
    ‖(2 * π * Complex.I * ((θ + ζ₀ : ℝ) : ℂ)) ^ d -
        (2 * π * Complex.I * (ζ₀ : ℂ)) ^ d‖ ≤
      (k : ℝ) * (2 * π * (1 + |ζ₀|)) ^ k * |θ| * (1 + θ ^ 2) ^ (k : ℝ) := by
  set a : ℂ := 2 * π * Complex.I * ((θ + ζ₀ : ℝ) : ℂ)
  set b : ℂ := 2 * π * Complex.I * (ζ₀ : ℂ)
  have hsub : a - b = 2 * π * Complex.I * (θ : ℂ) := by
    simp only [a, b, Complex.ofReal_add]; ring
  have hfac : a ^ d - b ^ d = (a - b) * ∑ j ∈ Finset.range d, a ^ j * b ^ (d - 1 - j) := by
    simpa [mul_comm] using (geom_sum₂_mul a b d).symm
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hab : ‖a - b‖ = 2 * π * |θ| := by
    rw [hsub, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hM : (1 : ℝ) ≤ 1 + |ζ₀| := by linarith [abs_nonneg ζ₀]
  have h1θ : (1 : ℝ) ≤ 1 + θ ^ 2 := by nlinarith [sq_nonneg θ]
  have hθ_le : |θ| ≤ 1 + θ ^ 2 := by nlinarith [sq_nonneg (|θ| - 1), sq_abs θ]
  have ha_le : ‖a‖ ≤ (2 * π * (1 + |ζ₀|)) * (1 + θ ^ 2) := by
    have hna : ‖a‖ = 2 * π * |θ + ζ₀| := by
      rw [show a = ((2 * π : ℝ) : ℂ) * Complex.I * ((θ + ζ₀ : ℝ) : ℂ) by
            simp only [a, Complex.ofReal_mul, Complex.ofReal_ofNat],
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2π.le, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hna]
    have htri : |θ + ζ₀| ≤ (1 + |ζ₀|) * (1 + θ ^ 2) := by
      calc |θ + ζ₀| ≤ |θ| + |ζ₀| := abs_add_le θ ζ₀
        _ ≤ (1 + θ ^ 2) + |ζ₀| * (1 + θ ^ 2) :=
            add_le_add hθ_le (le_mul_of_one_le_right (abs_nonneg ζ₀) h1θ)
        _ = (1 + |ζ₀|) * (1 + θ ^ 2) := by ring
    calc 2 * π * |θ + ζ₀| ≤ 2 * π * ((1 + |ζ₀|) * (1 + θ ^ 2)) :=
          mul_le_mul_of_nonneg_left htri h2π.le
      _ = (2 * π * (1 + |ζ₀|)) * (1 + θ ^ 2) := by ring
  have hb_le : ‖b‖ ≤ (2 * π * (1 + |ζ₀|)) * (1 + θ ^ 2) := by
    have hnb : ‖b‖ = 2 * π * |ζ₀| := by
      rw [show b = ((2 * π : ℝ) : ℂ) * Complex.I * (ζ₀ : ℂ) by
            simp only [b, Complex.ofReal_mul, Complex.ofReal_ofNat],
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2π.le, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hnb]
    calc 2 * π * |ζ₀| ≤ 2 * π * (1 + |ζ₀|) := by nlinarith
      _ ≤ (2 * π * (1 + |ζ₀|)) * (1 + θ ^ 2) := le_mul_of_one_le_right (by positivity) h1θ
  cases d with
  | zero =>
    simp only [pow_zero, sub_self, norm_zero]
    positivity
  | succ d' =>
    have h2πM_ge1 : (1 : ℝ) ≤ 2 * π * (1 + |ζ₀|) := by
      have hpi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
      nlinarith
    have hsum_le : ‖∑ j ∈ Finset.range (d' + 1), a ^ j * b ^ (d' - j)‖ ≤
        ((d' + 1 : ℕ) : ℝ) * ((2 * π * (1 + |ζ₀|)) * (1 + θ ^ 2)) ^ d' := by
      calc ‖∑ j ∈ Finset.range (d' + 1), a ^ j * b ^ (d' - j)‖
          ≤ ∑ j ∈ Finset.range (d' + 1), ‖a ^ j * b ^ (d' - j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (d' + 1), ((2 * π * (1 + |ζ₀|)) * (1 + θ ^ 2)) ^ d' := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [norm_mul, norm_pow, norm_pow]
            calc ‖a‖ ^ j * ‖b‖ ^ (d' - j)
                ≤ ((2 * π * (1 + |ζ₀|)) * (1 + θ ^ 2)) ^ j *
                    ((2 * π * (1 + |ζ₀|)) * (1 + θ ^ 2)) ^ (d' - j) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha_le _)
                    (pow_le_pow_left₀ (norm_nonneg _) hb_le _) (by positivity) (by positivity)
              _ = ((2 * π * (1 + |ζ₀|)) * (1 + θ ^ 2)) ^ (j + (d' - j)) := (pow_add _ _ _).symm
              _ = ((2 * π * (1 + |ζ₀|)) * (1 + θ ^ 2)) ^ d' := by rw [Nat.add_sub_cancel' hj_le]
        _ = ((d' + 1 : ℕ) : ℝ) * ((2 * π * (1 + |ζ₀|)) * (1 + θ ^ 2)) ^ d' := by
            simp
    rw [hfac, norm_mul, hab]
    have hcast : ((d' + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hd
    have hpow_M : (2 * π * (1 + |ζ₀|)) ^ (d' + 1) ≤ (2 * π * (1 + |ζ₀|)) ^ k :=
      pow_le_pow_right₀ h2πM_ge1 hd
    have hpow_θ : (1 + θ ^ 2) ^ d' ≤ (1 + θ ^ 2) ^ (k : ℝ) := by
      rw [Real.rpow_natCast]
      exact pow_le_pow_right₀ h1θ (Nat.le_of_succ_le hd)
    calc 2 * π * |θ| * ‖∑ j ∈ Finset.range (d' + 1), a ^ j * b ^ (d' + 1 - 1 - j)‖
        ≤ 2 * π * |θ| * (((d' + 1 : ℕ) : ℝ) * ((2 * π * (1 + |ζ₀|)) * (1 + θ ^ 2)) ^ d') :=
          mul_le_mul_of_nonneg_left
            (by simpa only [Nat.add_sub_cancel] using hsum_le) (by positivity)
      _ = ((d' + 1 : ℕ) : ℝ) * (2 * π * (2 * π * (1 + |ζ₀|)) ^ d') * |θ| * (1 + θ ^ 2) ^ d' := by
          rw [mul_pow]; ring
      _ ≤ (k : ℝ) * (2 * π * (1 + |ζ₀|)) ^ (d' + 1) * |θ| * (1 + θ ^ 2) ^ d' := by
          have h2pi_le : 2 * π * (2 * π * (1 + |ζ₀|)) ^ d' ≤ (2 * π * (1 + |ζ₀|)) ^ (d' + 1) := by
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
            (by positivity)
          exact mul_le_mul hcast h2pi_le (by positivity) (by positivity)
      _ ≤ (k : ℝ) * (2 * π * (1 + |ζ₀|)) ^ k * |θ| * (1 + θ ^ 2) ^ (k : ℝ) := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_M (by positivity)) (abs_nonneg _))
            hpow_θ (by positivity) (by positivity)

private lemma paramSobolevNormSq_sum_le {n : ℕ} {ι : Type*} [Fintype ι] (s τ : ℝ)
    (c : ι → ℂ) (f : ι → 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    paramSobolevNormSq s τ (∑ α : ι, c α • f α) ≤
      (Fintype.card ι : ℝ) * ∑ α : ι, ‖c α‖ ^ 2 * paramSobolevNormSq s τ (f α) := by
  have hint_f : ∀ α : ι, Integrable (fun η : TauCeti.CoordinateSpace n ↦
      (1 + τ ^ 2 + ‖η‖ ^ 2) ^ s * ‖𝓕 (f α) η‖ ^ 2) volume := fun α ↦ by
    have hL2 := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s (f α) 2
    have h1 := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
    have h2 : Integrable (fun η : TauCeti.CoordinateSpace n ↦
        (1 + ‖η‖ ^ 2) ^ s * ‖𝓕 (f α) η‖ ^ 2) volume :=
      h1.congr (.of_forall fun η ↦ by
        dsimp only
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
          ← Real.rpow_natCast ((1 + ‖η‖ ^ 2) ^ (s / 2)) 2, ← Real.rpow_mul (by positivity)]
        congr 2; ring)
    refine (h2.const_mul ((2 * (1 + τ ^ 2)) ^ |s|)).mono' ?_ (.of_forall fun η ↦ ?_)
    · exact (((continuous_const.add (continuous_norm.pow 2)).rpow_const fun η ↦
        Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + τ ^ 2 + ‖η‖ ^ 2))).mul
        ((𝓕 (f α)).continuous.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hpe' : 1 + τ ^ 2 + ‖η‖ ^ 2 ≤ 2 * (1 + τ ^ 2) * (1 + ‖η‖ ^ 2) := by
        simpa using cyl_peetre_le_weyl 0 τ (sq_nonneg ‖η‖)
      have hlo : 1 + ‖η‖ ^ 2 ≤ 1 + τ ^ 2 + ‖η‖ ^ 2 := by nlinarith [sq_nonneg τ]
      by_cases hs : 0 ≤ s
      · rw [abs_of_nonneg hs, ← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hpe' hs
      · have hs' : s ≤ 0 := le_of_not_ge hs
        rw [abs_of_nonpos hs']
        calc (1 + τ ^ 2 + ‖η‖ ^ 2) ^ s
            ≤ (1 + ‖η‖ ^ 2) ^ s := Real.rpow_le_rpow_of_nonpos (by positivity) hlo hs'
          _ ≤ (2 * (1 + τ ^ 2)) ^ (-s) * (1 + ‖η‖ ^ 2) ^ s :=
              le_mul_of_one_le_left (by positivity)
                (Real.one_le_rpow (by nlinarith [sq_nonneg τ]) (by linarith))
  have hint_lhs : Integrable (fun η : TauCeti.CoordinateSpace n ↦
      (1 + τ ^ 2 + ‖η‖ ^ 2) ^ s * ‖𝓕 (∑ α : ι, c α • f α) η‖ ^ 2) volume := by
    have hL2 := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s (∑ α : ι, c α • f α) 2
    have h1 := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
    have h2 : Integrable (fun η : TauCeti.CoordinateSpace n ↦
        (1 + ‖η‖ ^ 2) ^ s * ‖𝓕 (∑ α : ι, c α • f α) η‖ ^ 2) volume :=
      h1.congr (.of_forall fun η ↦ by
        dsimp only
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
          ← Real.rpow_natCast ((1 + ‖η‖ ^ 2) ^ (s / 2)) 2, ← Real.rpow_mul (by positivity)]
        congr 2; ring)
    refine (h2.const_mul ((2 * (1 + τ ^ 2)) ^ |s|)).mono' ?_ (.of_forall fun η ↦ ?_)
    · exact (((continuous_const.add (continuous_norm.pow 2)).rpow_const fun η ↦
        Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + τ ^ 2 + ‖η‖ ^ 2))).mul
        ((𝓕 (∑ α : ι, c α • f α)).continuous.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hpe' : 1 + τ ^ 2 + ‖η‖ ^ 2 ≤ 2 * (1 + τ ^ 2) * (1 + ‖η‖ ^ 2) := by
        simpa using cyl_peetre_le_weyl 0 τ (sq_nonneg ‖η‖)
      have hlo : 1 + ‖η‖ ^ 2 ≤ 1 + τ ^ 2 + ‖η‖ ^ 2 := by nlinarith [sq_nonneg τ]
      by_cases hs : 0 ≤ s
      · rw [abs_of_nonneg hs, ← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hpe' hs
      · have hs' : s ≤ 0 := le_of_not_ge hs
        rw [abs_of_nonpos hs']
        calc (1 + τ ^ 2 + ‖η‖ ^ 2) ^ s
            ≤ (1 + ‖η‖ ^ 2) ^ s := Real.rpow_le_rpow_of_nonpos (by positivity) hlo hs'
          _ ≤ (2 * (1 + τ ^ 2)) ^ (-s) * (1 + ‖η‖ ^ 2) ^ s :=
              le_mul_of_one_le_left (by positivity)
                (Real.one_le_rpow (by nlinarith [sq_nonneg τ]) (by linarith))
  have hrhs : (Fintype.card ι : ℝ) * ∑ α : ι, ‖c α‖ ^ 2 * paramSobolevNormSq s τ (f α) =
      ∫ η : TauCeti.CoordinateSpace n,
        (Fintype.card ι : ℝ) * ∑ α : ι,
          ‖c α‖ ^ 2 * ((1 + τ ^ 2 + ‖η‖ ^ 2) ^ s * ‖𝓕 (f α) η‖ ^ 2) := by
    simp only [paramSobolevNormSq_def]
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum _ (fun α _ ↦ (hint_f α).const_mul _)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_const_mul]
  rw [paramSobolevNormSq_def, hrhs]
  refine integral_mono hint_lhs
    ((integrable_finsetSum _ fun α _ ↦ (hint_f α).const_mul _).const_mul _) fun η ↦ ?_
  have hF_sum : 𝓕 (∑ α : ι, c α • f α) η = ∑ α : ι, c α * 𝓕 (f α) η := by
    have h1 : 𝓕 (∑ α : ι, c α • f α) = ∑ α : ι, c α • 𝓕 (f α) := by
      let hlin := SchwartzMap.fourierTransformCLM (V := TauCeti.CoordinateSpace n) (E := ℂ) ℂ
      exact (map_sum hlin (fun α ↦ c α • f α) Finset.univ).trans
        (Finset.sum_congr rfl fun α _ ↦ map_smul hlin (c α) (f α))
    rw [h1]
    change (∑ α : ι, c α • 𝓕 (f α) : 𝓢(TauCeti.CoordinateSpace n, ℂ)) η = _
    induction (Finset.univ : Finset ι) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, add_apply, smul_apply,
        smul_eq_mul, ih]
  have hcs : ‖∑ α : ι, c α * 𝓕 (f α) η‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ α : ι, ‖c α‖ ^ 2 * ‖𝓕 (f α) η‖ ^ 2 := by
    calc ‖∑ α : ι, c α * 𝓕 (f α) η‖ ^ 2
        ≤ (∑ α : ι, ‖c α * 𝓕 (f α) η‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (∑ _α : ι, (1 : ℝ) ^ 2) * ∑ α : ι, ‖c α * 𝓕 (f α) η‖ ^ 2 := by
          simpa only [one_mul] using
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ))
              (fun α ↦ ‖c α * 𝓕 (f α) η‖)
      _ = (Fintype.card ι : ℝ) * ∑ α : ι, ‖c α‖ ^ 2 * ‖𝓕 (f α) η‖ ^ 2 := by
          simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            norm_mul, mul_pow]
  rw [hF_sum]
  calc (1 + τ ^ 2 + ‖η‖ ^ 2) ^ s * ‖∑ α : ι, c α * 𝓕 (f α) η‖ ^ 2
      ≤ (1 + τ ^ 2 + ‖η‖ ^ 2) ^ s *
          ((Fintype.card ι : ℝ) * ∑ α : ι, ‖c α‖ ^ 2 * ‖𝓕 (f α) η‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (Fintype.card ι : ℝ) *
          ∑ α : ι, ‖c α‖ ^ 2 * ((1 + τ ^ 2 + ‖η‖ ^ 2) ^ s * ‖𝓕 (f α) η‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ by ring

/-- $O(1 / L)$ Bessel-potential norm decay of `wtS * N (prodWave ζ₀ (weylScaledBump L x₀ hL) g0)`
whenever `wtS * (N.sliceOp ζ₀) g0 = 0`. -/
lemma exists_weylScaled_normal_decay {n k : ℕ} (N : CoordDiffOp (n + 1) k)
    (hN_bdd : ∀ α m, ∃ C, ∀ p, ‖iteratedFDeriv ℝ m (N.coeff α) p‖ ≤ C)
    (hN_indep : ∀ α x z, N.coeff α (consCoord x z) = N.coeff α (consCoord 0 z))
    (wtS g0 : 𝓢(TauCeti.CoordinateSpace n, ℂ)) (ζ₀ r : ℝ)
    (hker : ∀ z, wtS z * (N.sliceOp ζ₀).applySchwartz g0 z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L x₀ : ℝ) (hL : 1 ≤ L),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
        (SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ wtS (tailCoord p))
          (N.applySchwartzMap (prodWave ζ₀ (weylScaledBump L x₀ hL) g0)))‖ ≤
        C / L := by
  have hwt_tail := bounded_derivs_comp_tail (bounded_derivs_schwartz wtS).1
    (bounded_derivs_schwartz wtS).2
  have hwt_tg := hasTemperateGrowth_of_bounded_derivs hwt_tail.1 hwt_tail.2
  have hN0_tg : ∀ α : MultiWord (n + 1) k,
      Function.HasTemperateGrowth (fun z : TauCeti.CoordinateSpace n ↦
        N.coeff α (consCoord 0 z)) := fun α ↦ by
    let tailEmb : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace (n + 1) :=
      (consCoordCLM n).comp (ContinuousLinearMap.inr ℝ ℝ (TauCeti.CoordinateSpace n))
    have hcomp : (fun z : TauCeti.CoordinateSpace n ↦ N.coeff α (consCoord 0 z)) =
        (N.coeff α) ∘ tailEmb := by
      funext z; rfl
    refine hasTemperateGrowth_of_bounded_derivs
      (by rw [hcomp]; exact (N.smooth α).comp tailEmb.contDiff) fun m ↦ ?_
    obtain ⟨C, hC⟩ := hN_bdd α m
    refine ⟨max C 0 * ‖tailEmb‖ ^ m, fun z ↦ ?_⟩
    rw [hcomp]
    have h1 : ‖iteratedFDeriv ℝ m (N.coeff α ∘ tailEmb) z‖ ≤
        ‖iteratedFDeriv ℝ m (N.coeff α) (tailEmb z)‖ * ‖tailEmb‖ ^ m := by
      rw [tailEmb.iteratedFDeriv_comp_right (N.smooth α) z (by exact_mod_cast le_top)]
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ m (N.coeff α) (tailEmb z)) (fun _ : Fin m ↦ tailEmb)
    exact h1.trans (mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) (by positivity))
  let fTerm : MultiWord (n + 1) k → 𝓢(TauCeti.CoordinateSpace n, ℂ) := fun α ↦
    SchwartzMap.smulLeftCLM ℂ (wtS : TauCeti.CoordinateSpace n → ℂ)
      (SchwartzMap.smulLeftCLM ℂ (fun z ↦ N.coeff α (consCoord 0 z))
        (∂^{fun i : Fin (splitWord α.2).2.1 ↦
          EuclideanSpace.single ((splitWord α.2).2.2 i) (1 : ℝ)} g0))
  have hfTerm_apply : ∀ α z, fTerm α z =
      wtS z * (N.coeff α (consCoord 0 z) *
        ∂^{fun i : Fin (splitWord α.2).2.1 ↦
          EuclideanSpace.single ((splitWord α.2).2.2 i) (1 : ℝ)} g0 z) := fun α z ↦ by
    dsimp only [fTerm]
    rw [SchwartzMap.smulLeftCLM_apply_apply wtS.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (hN0_tg α), smul_eq_mul, smul_eq_mul]
  let S_f : ℝ := ∑ α : MultiWord (n + 1) k, paramSobolevNormSq (r - (k : ℝ)) ζ₀ (fTerm α)
  have hSf_nn : 0 ≤ S_f := Finset.sum_nonneg fun α _ ↦ by
    rw [paramSobolevNormSq_def]; exact integral_nonneg fun _ ↦ by positivity
  let A_c : ℝ := ((k : ℝ) * (2 * π * (1 + |ζ₀|)) ^ k) ^ 2
  let M_int : ℝ := ∫ t : ℝ, (2 * (1 + t ^ 2)) ^ (1 + 2 * (k : ℝ) + |r - (k : ℝ)|) *
      ‖𝓕 weylBaseBump t‖ ^ 2
  have hint_M := integrable_rpow_fourier_weylBaseBump (1 + 2 * (k : ℝ) + |r - (k : ℝ)|)
  have hM_nn : 0 ≤ M_int := integral_nonneg fun _ ↦ by positivity
  let C_sq : ℝ := (Fintype.card (MultiWord (n + 1) k) : ℝ) * A_c * S_f * M_int
  have hCsq_nn : 0 ≤ C_sq := by positivity
  refine ⟨√C_sq, Real.sqrt_nonneg _, fun L x₀ hL ↦ ?_⟩
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let ψ := weylScaledBump L x₀ hL
  let F : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ wtS (tailCoord p))
      (N.applySchwartzMap (prodWave ζ₀ ψ g0))
  have hpF : ∀ τ : ℝ, partialFourierX F τ =
      ∑ α : MultiWord (n + 1) k,
        (𝓕 ψ (τ - ζ₀) *
          ((2 * π * Complex.I * (τ : ℂ)) ^ (splitWord α.2).1 -
            (2 * π * Complex.I * (ζ₀ : ℂ)) ^ (splitWord α.2).1)) • fTerm α := fun τ ↦ by
    ext z
    have hsum_apply : (∑ α : MultiWord (n + 1) k,
          (𝓕 ψ (τ - ζ₀) *
            ((2 * π * Complex.I * (τ : ℂ)) ^ (splitWord α.2).1 -
              (2 * π * Complex.I * (ζ₀ : ℂ)) ^ (splitWord α.2).1)) • fTerm α) z =
        ∑ α : MultiWord (n + 1) k,
          (𝓕 ψ (τ - ζ₀) *
            ((2 * π * Complex.I * (τ : ℂ)) ^ (splitWord α.2).1 -
              (2 * π * Complex.I * (ζ₀ : ℂ)) ^ (splitWord α.2).1)) * fTerm α z := by
      induction (Finset.univ : Finset (MultiWord (n + 1) k)) using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, add_apply, smul_apply,
          smul_eq_mul, ih]
    rw [hsum_apply, partialFourierX_apply]
    have hF_eval : ∀ x : ℝ, 𝐞 (-(x * τ)) • F (consCoord x z) =
        wtS z * (𝐞 (-(x * τ)) • N.applySchwartz (prodWave ζ₀ ψ g0) (consCoord x z)) := fun x ↦ by
      dsimp only [F]
      rw [SchwartzMap.smulLeftCLM_apply_apply hwt_tg, tailCoord_consCoord,
        N.applySchwartzMap_apply hN_bdd, smul_eq_mul]
      simp only [Circle.smul_def, smul_eq_mul]; ring
    simp_rw [hF_eval]
    rw [integral_const_mul, ← N.sliceOp_applySchwartz_partialFourierX hN_indep _ τ z,
      partialFourierX_prodWave]
    have hiter_smul : ∀ {m : ℕ} (v : Fin m → TauCeti.CoordinateSpace n) (c : ℂ)
        (h : 𝓢(TauCeti.CoordinateSpace n, ℂ)), ∂^{v} (c • h) = c • ∂^{v} h := by
      intro m
      induction m with
      | zero =>
        intro v c h
        simp [LineDeriv.iteratedLineDerivOp_fin_zero]
      | succ m ih =>
        intro v c h
        rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
          ih, LineDeriv.lineDerivOp_smul]
    have hlin : (N.sliceOp τ).applySchwartz (𝓕 ψ (τ - ζ₀) • g0) z =
        𝓕 ψ (τ - ζ₀) * (N.sliceOp τ).applySchwartz g0 z := by
      simp only [CoordDiffOp.sliceOp_applySchwartz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hiter_smul, smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    have hzero_term : wtS z * (N.sliceOp ζ₀).applySchwartz g0 z = 0 := hker z
    have hdiff : wtS z * (𝓕 ψ (τ - ζ₀) * (N.sliceOp τ).applySchwartz g0 z) =
        𝓕 ψ (τ - ζ₀) * (wtS z * (N.sliceOp τ).applySchwartz g0 z -
          wtS z * (N.sliceOp ζ₀).applySchwartz g0 z) := by
      rw [hzero_term, sub_zero]; ring
    rw [hdiff, CoordDiffOp.sliceOp_applySchwartz, CoordDiffOp.sliceOp_applySchwartz,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hfTerm_apply]; ring
  have hsq_bd : ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2 F‖ ^ 2 ≤
      (√C_sq / L) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hCsq_nn]
    rw [norm_toBessel_sq_eq_integral_paramSobolevNormSq]
    have hint_F := integrable_paramSobolevNormSq_partialFourierX (r - (k : ℝ)) F
    have hsh : (∫ τ : ℝ, paramSobolevNormSq (r - (k : ℝ)) τ (partialFourierX F τ)) =
        ∫ θ : ℝ, paramSobolevNormSq (r - (k : ℝ)) (θ + ζ₀) (partialFourierX F (θ + ζ₀)) :=
      (integral_add_right_eq_self _ ζ₀).symm
    rw [hsh]
    have hpt : ∀ θ : ℝ, paramSobolevNormSq (r - (k : ℝ)) (θ + ζ₀) (partialFourierX F (θ + ζ₀)) ≤
        (Fintype.card (MultiWord (n + 1) k) : ℝ) * A_c * S_f *
          (‖𝓕 ψ θ‖ ^ 2 * θ ^ 2 * (2 * (1 + θ ^ 2)) ^ (2 * (k : ℝ) + |r - (k : ℝ)|)) := fun θ ↦ by
      rw [hpF (θ + ζ₀), add_sub_cancel_right]
      have hsum := paramSobolevNormSq_sum_le (r - (k : ℝ)) (θ + ζ₀)
        (fun α : MultiWord (n + 1) k ↦
          𝓕 ψ θ * ((2 * π * Complex.I * ((θ + ζ₀ : ℝ) : ℂ)) ^ (splitWord α.2).1 -
            (2 * π * Complex.I * (ζ₀ : ℂ)) ^ (splitWord α.2).1)) fTerm
      refine hsum.trans ?_
      have hterm_le : ∀ α : MultiWord (n + 1) k,
          ‖𝓕 ψ θ * ((2 * π * Complex.I * ((θ + ζ₀ : ℝ) : ℂ)) ^ (splitWord α.2).1 -
            (2 * π * Complex.I * (ζ₀ : ℂ)) ^ (splitWord α.2).1)‖ ^ 2 *
            paramSobolevNormSq (r - (k : ℝ)) (θ + ζ₀) (fTerm α) ≤
          A_c * (‖𝓕 ψ θ‖ ^ 2 * θ ^ 2 * (2 * (1 + θ ^ 2)) ^ (2 * (k : ℝ) + |r - (k : ℝ)|)) *
            paramSobolevNormSq (r - (k : ℝ)) ζ₀ (fTerm α) := fun α ↦ by
        have hd_le : (splitWord α.2).1 ≤ k := by
          have hlen := splitWord_sum α.2
          have ha : α.1.1 ≤ k := Nat.le_of_lt_succ α.1.2
          omega
        have hdiff_bd := norm_pow_sub_pow_le_linear k (splitWord α.2).1 hd_le ζ₀ θ
        have h1θ : (1 : ℝ) ≤ 1 + θ ^ 2 := by nlinarith [sq_nonneg θ]
        have h2θ : 1 + θ ^ 2 ≤ 2 * (1 + θ ^ 2) := by linarith
        have hsq_diff : ‖(2 * π * Complex.I * ((θ + ζ₀ : ℝ) : ℂ)) ^ (splitWord α.2).1 -
              (2 * π * Complex.I * (ζ₀ : ℂ)) ^ (splitWord α.2).1‖ ^ 2 ≤
            A_c * θ ^ 2 * (2 * (1 + θ ^ 2)) ^ (2 * (k : ℝ)) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) hdiff_bd 2
          calc ‖(2 * π * Complex.I * ((θ + ζ₀ : ℝ) : ℂ)) ^ (splitWord α.2).1 -
                (2 * π * Complex.I * (ζ₀ : ℂ)) ^ (splitWord α.2).1‖ ^ 2
              ≤ ((k : ℝ) * (2 * π * (1 + |ζ₀|)) ^ k * |θ| * (1 + θ ^ 2) ^ (k : ℝ)) ^ 2 := h1
            _ = A_c * θ ^ 2 * ((1 + θ ^ 2) ^ (k : ℝ)) ^ 2 := by
                dsimp only [A_c]; rw [mul_pow, mul_pow, mul_pow, sq_abs]
            _ = A_c * θ ^ 2 * (1 + θ ^ 2) ^ (2 * (k : ℝ)) := by
                rw [← Real.rpow_natCast ((1 + θ ^ 2) ^ (k : ℝ)) 2, ← Real.rpow_mul (by positivity)]
                congr 2; push_cast; ring
            _ ≤ A_c * θ ^ 2 * (2 * (1 + θ ^ 2)) ^ (2 * (k : ℝ)) := by
                refine mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (by positivity) h2θ (by positivity)) (by positivity)
        have hsh_f := (paramSobolevNormSq_shift_bounds (r - (k : ℝ)) ζ₀ θ (fTerm α)).2
        have hpf_nn : 0 ≤ paramSobolevNormSq (r - (k : ℝ)) ζ₀ (fTerm α) := by
          rw [paramSobolevNormSq_def]; exact integral_nonneg fun _ ↦ by positivity
        rw [norm_mul, mul_pow]
        calc ‖𝓕 ψ θ‖ ^ 2 * ‖(2 * π * Complex.I * ((θ + ζ₀ : ℝ) : ℂ)) ^ (splitWord α.2).1 -
                (2 * π * Complex.I * (ζ₀ : ℂ)) ^ (splitWord α.2).1‖ ^ 2 *
              paramSobolevNormSq (r - (k : ℝ)) (θ + ζ₀) (fTerm α)
            ≤ ‖𝓕 ψ θ‖ ^ 2 * (A_c * θ ^ 2 * (2 * (1 + θ ^ 2)) ^ (2 * (k : ℝ))) *
                ((2 * (1 + θ ^ 2)) ^ |r - (k : ℝ)| *
                  paramSobolevNormSq (r - (k : ℝ)) ζ₀ (fTerm α)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsq_diff (sq_nonneg _)) hsh_f
                (by rw [paramSobolevNormSq_def]; exact integral_nonneg fun _ ↦ by positivity)
                (by positivity)
          _ = A_c * (‖𝓕 ψ θ‖ ^ 2 * θ ^ 2 *
                ((2 * (1 + θ ^ 2)) ^ (2 * (k : ℝ)) * (2 * (1 + θ ^ 2)) ^ |r - (k : ℝ)|)) *
                paramSobolevNormSq (r - (k : ℝ)) ζ₀ (fTerm α) := by ring
          _ = A_c * (‖𝓕 ψ θ‖ ^ 2 * θ ^ 2 *
                (2 * (1 + θ ^ 2)) ^ (2 * (k : ℝ) + |r - (k : ℝ)|)) *
                paramSobolevNormSq (r - (k : ℝ)) ζ₀ (fTerm α) := by
              rw [← Real.rpow_add (by positivity)]
      calc (Fintype.card (MultiWord (n + 1) k) : ℝ) * ∑ α : MultiWord (n + 1) k,
              ‖𝓕 ψ θ * ((2 * π * Complex.I * ((θ + ζ₀ : ℝ) : ℂ)) ^ (splitWord α.2).1 -
                (2 * π * Complex.I * (ζ₀ : ℂ)) ^ (splitWord α.2).1)‖ ^ 2 *
                paramSobolevNormSq (r - (k : ℝ)) (θ + ζ₀) (fTerm α)
          ≤ (Fintype.card (MultiWord (n + 1) k) : ℝ) * ∑ α : MultiWord (n + 1) k,
              A_c * (‖𝓕 ψ θ‖ ^ 2 * θ ^ 2 *
                (2 * (1 + θ ^ 2)) ^ (2 * (k : ℝ) + |r - (k : ℝ)|)) *
                paramSobolevNormSq (r - (k : ℝ)) ζ₀ (fTerm α) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ hterm_le α) (by positivity)
        _ = (Fintype.card (MultiWord (n + 1) k) : ℝ) * A_c * S_f *
              (‖𝓕 ψ θ‖ ^ 2 * θ ^ 2 * (2 * (1 + θ ^ 2)) ^ (2 * (k : ℝ) + |r - (k : ℝ)|)) := by
            rw [← Finset.mul_sum]; dsimp only [S_f]; ring
    have hdom_θ : ∀ θ : ℝ, ‖𝓕 ψ θ‖ ^ 2 * θ ^ 2 *
          (2 * (1 + θ ^ 2)) ^ (2 * (k : ℝ) + |r - (k : ℝ)|) ≤
        L⁻¹ * ((2 * (1 + (L * θ) ^ 2)) ^ (1 + 2 * (k : ℝ) + |r - (k : ℝ)|) *
          ‖𝓕 weylBaseBump (L * θ)‖ ^ 2) := fun θ ↦ by
      rw [norm_fourier_weylScaledBump_sq L x₀ hL θ]
      have h1θ_le : 2 * (1 + θ ^ 2) ≤ 2 * (1 + (L * θ) ^ 2) := by
        have hsq : θ ^ 2 ≤ (L * θ) ^ 2 := by
          rw [mul_pow]
          exact le_mul_of_one_le_left (sq_nonneg θ) (one_le_pow₀ hL)
        linarith
      have h2θ_lt : (L * θ) ^ 2 ≤ 2 * (1 + (L * θ) ^ 2) := by nlinarith
      have hpow1 : (2 * (1 + θ ^ 2)) ^ (2 * (k : ℝ) + |r - (k : ℝ)|) ≤
          (2 * (1 + (L * θ) ^ 2)) ^ (2 * (k : ℝ) + |r - (k : ℝ)|) :=
        Real.rpow_le_rpow (by positivity) h1θ_le (by positivity)
      have hpow2 : (2 * (1 + (L * θ) ^ 2)) ^ (1 + 2 * (k : ℝ) + |r - (k : ℝ)|) =
          (2 * (1 + (L * θ) ^ 2)) *
            (2 * (1 + (L * θ) ^ 2)) ^ (2 * (k : ℝ) + |r - (k : ℝ)|) := by
        rw [add_assoc, Real.rpow_add (by positivity), Real.rpow_one]
      have hfacL : L * ‖𝓕 weylBaseBump (L * θ)‖ ^ 2 * θ ^ 2 =
          L⁻¹ * ((L * θ) ^ 2 * ‖𝓕 weylBaseBump (L * θ)‖ ^ 2) := by
        field_simp [hLpos.ne']
      rw [hpow2, hfacL]
      calc L⁻¹ * ((L * θ) ^ 2 * ‖𝓕 weylBaseBump (L * θ)‖ ^ 2) *
            (2 * (1 + θ ^ 2)) ^ (2 * (k : ℝ) + |r - (k : ℝ)|)
          ≤ L⁻¹ * ((2 * (1 + (L * θ) ^ 2)) * ‖𝓕 weylBaseBump (L * θ)‖ ^ 2) *
              (2 * (1 + (L * θ) ^ 2)) ^ (2 * (k : ℝ) + |r - (k : ℝ)|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h2θ_lt (sq_nonneg _)) (by positivity))
              hpow1 (by positivity) (by positivity)
        _ = L⁻¹ * ((2 * (1 + (L * θ) ^ 2)) *
              (2 * (1 + (L * θ) ^ 2)) ^ (2 * (k : ℝ) + |r - (k : ℝ)|) *
              ‖𝓕 weylBaseBump (L * θ)‖ ^ 2) := by ring
    have hint_sub : Integrable (fun θ : ℝ ↦
        L⁻¹ * ((2 * (1 + (L * θ) ^ 2)) ^ (1 + 2 * (k : ℝ) + |r - (k : ℝ)|) *
          ‖𝓕 weylBaseBump (L * θ)‖ ^ 2)) volume :=
      (hint_M.comp_mul_left' hLpos.ne').const_mul L⁻¹
    have hint_l : Integrable (fun θ : ℝ ↦ ‖𝓕 ψ θ‖ ^ 2 * θ ^ 2 *
        (2 * (1 + θ ^ 2)) ^ (2 * (k : ℝ) + |r - (k : ℝ)|)) volume := by
      refine hint_sub.mono' ?_ (.of_forall fun θ ↦ ?_)
      · exact ((((𝓕 ψ).continuous.norm.pow 2).mul (continuous_pow 2)).mul
          ((continuous_const.mul (continuous_const.add (continuous_pow 2))).rpow_const fun θ ↦
            Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 2 * (1 + θ ^ 2))))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        exact hdom_θ θ
    have hint_rhs_θ := hint_l.const_mul ((Fintype.card (MultiWord (n + 1) k) : ℝ) * A_c * S_f)
    have hstep1 := integral_mono (hint_F.comp_add_right ζ₀) hint_rhs_θ hpt
    refine hstep1.trans ?_
    rw [integral_const_mul]
    have hsc := Measure.integral_comp_mul_left
      (fun t : ℝ ↦ (2 * (1 + t ^ 2)) ^ (1 + 2 * (k : ℝ) + |r - (k : ℝ)|) *
        ‖𝓕 weylBaseBump t‖ ^ 2) L
    have hint_core : ∫ θ : ℝ, ‖𝓕 ψ θ‖ ^ 2 * θ ^ 2 *
          (2 * (1 + θ ^ 2)) ^ (2 * (k : ℝ) + |r - (k : ℝ)|) ≤
        M_int / L ^ 2 := by
      have hmono := integral_mono hint_l hint_sub hdom_θ
      refine hmono.trans ?_
      rw [integral_const_mul, hsc, abs_inv, abs_of_pos hLpos, smul_eq_mul, ← mul_assoc]
      dsimp only [M_int]
      exact le_of_eq (by rw [← inv_mul_eq_div, sq, mul_inv])
    calc (Fintype.card (MultiWord (n + 1) k) : ℝ) * A_c * S_f *
          ∫ θ : ℝ, ‖𝓕 ψ θ‖ ^ 2 * θ ^ 2 *
            (2 * (1 + θ ^ 2)) ^ (2 * (k : ℝ) + |r - (k : ℝ)|)
        ≤ (Fintype.card (MultiWord (n + 1) k) : ℝ) * A_c * S_f * (M_int / L ^ 2) :=
          mul_le_mul_of_nonneg_left hint_core (by positivity)
      _ = C_sq / L ^ 2 := by dsimp only [C_sq]; ring
  exact le_of_sq_le_sq hsq_bd (by positivity)

end WeylBumps

end Microlocal
