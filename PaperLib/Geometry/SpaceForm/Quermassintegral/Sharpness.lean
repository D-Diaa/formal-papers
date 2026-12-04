module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Space-Form Quermassintegrals: Conjecture Consequences and Sharpness Witnesses

Conditional monotonicity/specialization theorems (under standard Lean axioms) for
`SpaceForm.DeSitterQuermassConjecture` paired with exact base-case and sharpness counterexamples:
* Closed-hemisphere spherical dual degeneracy (`sphereDual B_{π/2} = {-z}` of zero volume) and
  emptiness of `sphereDual B_r` for `r ∈ (π/2, π)`.
* Dimension sharpness (`n < 3` precludes `3 ≤ n` and truncates `n - 3` to `0`).
* Smooth non-convex spacelike curve $\rho(\theta) = \frac{1}{10} + \frac{1}{20}\cos(10\theta)$ in
  $\mathbb{S}_+^{1,1}$ satisfying `IsSmoothDeSitterGraph ρ` yet $W_1(K) < \pi = f_1(0)$.

## Main declarations

* `SpaceForm.deSitterQuermassConjecture_at`,
  `SpaceForm.deSitterQuermassConjectureAt_of_stronger_convexity`: conditional (in Lean with standard
  axioms) consequences of `SpaceForm.DeSitterQuermassConjecture`.
* `SpaceForm.sphereDual_closedHemisphere_sharpness`, `SpaceForm.sphereDual_gt_pi_div_two_empty`,
  `SpaceForm.dimension_sharpness_lt_three`: spherical dual and dimension sharpness witnesses.
* `SpaceForm.wavyDeSitterNonConvexProfile`,
  `SpaceForm.isSmoothDeSitterGraph_wavyDeSitterNonConvexProfile`,
  `SpaceForm.deSitterQuermass_one_wavyDeSitterNonConvex_lt`: non-convex spacelike area-threshold
  counterexample in $\mathbb{S}_+^{1,1}$.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set TauCeti
open scoped RealInnerProductSpace Topology

namespace SpaceForm

/-- Specialization of the global `DeSitterQuermassConjecture` to any admissible `(n, l, k)`. -/
theorem deSitterQuermassConjecture_at (n l k : ℕ) (hn : 1 ≤ n) (hlk : l < k) (hkn : k ≤ n)
    (h : DeSitterQuermassConjecture) : DeSitterQuermassConjectureAt n l k :=
  h n l k hn hlk hkn

/-- Strengthening the curvature assumption from `(k - 1)`-convexity to `m`-convexity (`k - 1 ≤ m`)
preserves `DeSitterQuermassConjectureAt n l k` (under standard Lean axioms). -/
theorem deSitterQuermassConjectureAt_of_stronger_convexity {n l k m : ℕ} (hm : k - 1 ≤ m)
    (h : DeSitterQuermassConjectureAt n l k) (K : Set (DeSitterAmbient n))
    (hK : IsDeSitterMConvex m K)
    (h0 : deSitterSliceProfile n l 0 ≤ deSitterQuermass n l K) :
    deSitterQuermass n k K ≤ deSitterSliceProfile n k (deSitterMeanRadius n l K) ∧
      (deSitterQuermass n k K = deSitterSliceProfile n k (deSitterMeanRadius n l K) ↔
        IsIsometricDeSitterSlice K) :=
  h K ⟨hK.1, fun θ i hi1 hi2 ↦ hK.2 θ i hi1 (hi2.trans hm)⟩ h0

private lemma sphere_halfspace_mem_iff {n : ℕ} (z x : SphereAmbient n) :
    x ∈ sphereGeodesicBall z (Real.pi / 2) ↔
      0 ≤ ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
        (z.val : EuclideanSpace ℝ (Fin (n + 2)))⟫ := by
  rw [sphereGeodesicBall_def, mem_closedBall]
  have hdist := SphereSpace.cos_sqrt_mul_dist zero_lt_one x z
  rw [Real.sqrt_one, one_mul] at hdist
  have hle_pi : dist x z ≤ Real.pi := by simpa using SphereSpace.dist_le_pi_div_sqrt zero_lt_one x z
  rw [← Real.cos_pi_div_two, ← hdist]
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨dist_nonneg, hle_pi⟩).symm

/-- **Hemisphere sharpness counterexample** (under standard Lean axioms): the closed hemisphere
`sphereGeodesicBall z (π / 2) ⊂ 𝕊^{n+1}` has polar dual `{-z}` of zero `(n + 1)`-volume. -/
theorem sphereDual_closedHemisphere_sharpness (n : ℕ) (z : SphereAmbient n) :
    sphereDual (sphereGeodesicBall z (Real.pi / 2)) = {-z} ∧
      sphereVol (sphereDual (sphereGeodesicBall z (Real.pi / 2))) = 0 := by
  have hdual : sphereDual (sphereGeodesicBall z (Real.pi / 2)) = {-z} := by
    let E := EuclideanSpace ℝ (Fin (n + 2))
    ext y; rw [mem_sphereDual_iff, mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy x hx ↦ ?_⟩
    · by_contra hne
      have hy_ne_neg : (y.val : E) ≠ -(z.val : E) := fun hval ↦ hne
        (SphereSpace.ext (Subtype.ext (by simpa using hval)))
      set d : E := (y.val : E) - ⟪(y.val : E), (z.val : E)⟫ • (z.val : E)
      have hdz : ⟪d, (z.val : E)⟫ = 0 := by
        simp [d, inner_sub_left, real_inner_smul_left, z.norm_val]
      by_cases hd0 : d = 0
      · have hy_smul : (y.val : E) = ⟪(y.val : E), (z.val : E)⟫ • (z.val : E) := sub_eq_zero.mp hd0
        have hc_sq : ⟪(y.val : E), (z.val : E)⟫ ^ 2 = 1 := by
          have hn := congrArg (fun v ↦ ‖v‖ ^ 2) hy_smul
          rw [y.norm_val, one_pow, norm_smul, z.norm_val, mul_one, Real.norm_eq_abs, sq_abs] at hn
          exact hn.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hc_sq.trans (one_pow 2).symm) with h1 | h1
        · have hyz : y = z := SphereSpace.ext (Subtype.ext (by simpa [h1] using hy_smul))
          have hself := hy z ((sphere_halfspace_mem_iff z z).mpr (by
            rw [real_inner_self_eq_norm_sq, z.norm_val]; norm_num))
          rw [hyz, real_inner_self_eq_norm_sq, z.norm_val, one_pow] at hself; linarith
        · exact absurd (by simpa [h1] using hy_smul) hy_ne_neg
      · have hdn_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
        let x₀ : SphereAmbient n := ⟨⟨‖d‖⁻¹ • d, by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hdn_pos.le), inv_mul_cancel₀ hdn_pos.ne']⟩⟩
        have hle0 := hy x₀ ((sphere_halfspace_mem_iff z x₀).mpr (by
          change 0 ≤ ⟪‖d‖⁻¹ • d, (z.val : E)⟫; rw [real_inner_smul_left, hdz, mul_zero]))
        have hpos_ip : 0 < ⟪(x₀.val : E), (y.val : E)⟫ := by
          change 0 < ⟪‖d‖⁻¹ • d, (y.val : E)⟫
          rw [real_inner_smul_left, real_inner_comm]
          have h0 : ⟪(y.val : E) - d, d⟫ = 0 := by
            rw [show (y.val : E) - d = ⟪(y.val : E), (z.val : E)⟫ • (z.val : E) by simp [d],
              real_inner_smul_left, real_inner_comm (z.val : E), real_inner_comm d (z.val : E),
              hdz, mul_zero]
          rw [inner_sub_left] at h0
          have hsqd : ⟪(y.val : E), d⟫ = ‖d‖ ^ 2 := by
            rw [real_inner_self_eq_norm_sq d] at h0; linarith
          rw [hsqd]; positivity
        linarith
    · rw [hy, SphereSpace.coe_val_neg, inner_neg_right]
      linarith [(sphere_halfspace_mem_iff z x).mp hx]
  refine ⟨hdual, ?_⟩
  rw [hdual]
  have hsphVol : sphereVol ({-z} : Set (SphereAmbient n)) =
      (μHE[n + 1] ({-z} : Set (SphereAmbient n))).toReal := rfl
  rw [hsphVol]
  have hnull : NullSingletonClass (μH[((n : ℝ) + 1)] : Measure (SphereAmbient n)) :=
    Measure.nullSingletonClass_hausdorff (SphereAmbient n) (by positivity)
  rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure]
  simp [Nat.cast_add, Nat.cast_one, hnull.measure_singleton]

/-- **Super-hemispherical ball sharpness** (under standard Lean axioms): every spherical geodesic
ball of radius $r \in (\pi/2, \pi)$ has empty polar dual. -/
theorem sphereDual_gt_pi_div_two_empty {n : ℕ} {z : SphereAmbient n} {r : ℝ}
    (hr1 : Real.pi / 2 < r) (hr2 : r < Real.pi) :
    sphereDual (sphereGeodesicBall z r) = ∅ := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  have hdual_sub : sphereDual (sphereGeodesicBall z r) ⊆
      sphereDual (sphereGeodesicBall z (Real.pi / 2)) :=
    fun y hy x hx ↦ hy x (Metric.closedBall_subset_closedBall hr1.le hx)
  rw [(sphereDual_closedHemisphere_sharpness n z).1] at hdual_sub
  ext y; simp only [mem_empty_iff_false, iff_false]; intro hy
  have hy_eq : y = -z := mem_singleton_iff.mp (hdual_sub hy)
  have hdim : 0 < Module.finrank ℝ (ℝ ∙ (z.val : E))ᗮ := by
    have h := (ℝ ∙ (z.val : E)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (fun h0 ↦ by have := z.norm_val; simp [h0] at this),
      finrank_euclideanSpace_fin] at h; omega
  have : Nontrivial (ℝ ∙ (z.val : E))ᗮ := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨w, hw⟩ := exists_norm_eq (ℝ ∙ (z.val : E))ᗮ zero_le_one
  have hwz : ⟪(w : E), (z.val : E)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
  have hzw : ⟪(z.val : E), (w : E)⟫ = 0 := by rw [real_inner_comm]; exact hwz
  let s : ℝ := (Real.pi / 2 + r) / 2
  have hs0 : 0 < s := by dsimp [s]; linarith [Real.pi_pos]
  have hsp : s < Real.pi := by dsimp [s]; linarith
  have hnorm_x : ‖Real.cos s • (z.val : E) + Real.sin s • (w : E)‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, @norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hzw,
      mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, z.norm_val,
      show ‖(w : E)‖ = 1 from hw, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  let x : SphereAmbient n := ⟨⟨Real.cos s • (z.val : E) + Real.sin s • (w : E),
    mem_sphere_zero_iff_norm.mpr hnorm_x⟩⟩
  have hinner : ⟪(x.val : E), (z.val : E)⟫ = Real.cos s := by
    change ⟪Real.cos s • (z.val : E) + Real.sin s • (w : E), (z.val : E)⟫ = Real.cos s
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hwz, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, z.norm_val, one_pow, mul_one]
  have hdist : dist x z = s := by
    have hcos := SphereSpace.cos_sqrt_mul_dist zero_lt_one x z
    rw [Real.sqrt_one, one_mul] at hcos
    exact Real.injOn_cos
      ⟨dist_nonneg, by simpa using SphereSpace.dist_le_pi_div_sqrt zero_lt_one x z⟩
      ⟨hs0.le, hsp.le⟩ (hcos.trans hinner)
  have hle0 := (mem_sphereDual_iff.mp hy) x
    (by rw [sphereGeodesicBall_def, mem_closedBall, hdist]; dsimp [s]; linarith)
  rw [hy_eq, SphereSpace.coe_val_neg, inner_neg_right, hinner] at hle0
  have hcos_lt : Real.cos s < 0 := by
    rw [← Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨hs0.le, hsp.le⟩ (by dsimp [s]; linarith)
  linarith

/-- **Dimension sharpness** (under standard Lean axioms): when $n < 3$, `3 ≤ n` fails and `n - 3`
truncates to `0`. -/
theorem dimension_sharpness_lt_three {n : ℕ} (hn : n < 3) : ¬ (3 ≤ n) ∧ n - 3 = 0 :=
  ⟨by omega, by omega⟩

/-- Smooth non-convex spacelike curve $\rho(\theta) = \frac{1}{10} + \frac{1}{20}\cos(10\theta)$
on $S^1 \subset \mathbb{R}^2$ via the Chebyshev polynomial $T_{10}(\theta_0)$. -/
def wavyDeSitterNonConvexProfile (θ : Metric.sphere (0 : EuclideanAmbient 1) 1) : ℝ :=
  1 / 10 + 1 / 20 * (Polynomial.Chebyshev.T ℝ 10).eval ((θ : EuclideanAmbient 1) 0)

private lemma sphere_fin2_angle (θ : Metric.sphere (0 : EuclideanAmbient 1) 1) :
    ∃ t : ℝ, (θ : EuclideanAmbient 1) 0 = Real.cos t ∧ (θ : EuclideanAmbient 1) 1 = Real.sin t := by
  have h2 := congrArg (· ^ 2) (norm_eq_of_mem_sphere θ)
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h2
  have hsq : (θ : EuclideanAmbient 1) 0 ^ 2 + (θ : EuclideanAmbient 1) 1 ^ 2 = 1 := by
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have hle1 : -1 ≤ (θ : EuclideanAmbient 1) 0 ∧ (θ : EuclideanAmbient 1) 0 ≤ 1 :=
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ((θ : EuclideanAmbient 1) 1)]) (by norm_num)
  let t0 := Real.arccos ((θ : EuclideanAmbient 1) 0)
  have hcos0 : Real.cos t0 = (θ : EuclideanAmbient 1) 0 := Real.cos_arccos hle1.1 hle1.2
  have hsin_sq : Real.sin t0 ^ 2 = (θ : EuclideanAmbient 1) 1 ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t0, hcos0, hsq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hpos | hneg
  · exact ⟨t0, hcos0.symm, hpos.symm⟩
  · exact ⟨-t0, by rw [Real.cos_neg, hcos0], by rw [Real.sin_neg]; linarith⟩

private lemma wavy_cheb_deriv_id (t : ℝ) :
    (Polynomial.Chebyshev.T ℝ 10).derivative.eval (Real.cos t) * (-Real.sin t) =
      -10 * Real.sin (10 * t) := by
  let p : Polynomial ℝ := Polynomial.Chebyshev.T ℝ 10
  have hc := (p.hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t)
  have hs := (Real.hasDerivAt_cos (10 * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul (10 : ℝ))
  have hfun : (fun s : ℝ ↦ p.eval (Real.cos s)) = fun s ↦ Real.cos (10 * s) := funext fun s ↦ by
    simp [p, Polynomial.Chebyshev.T_real_cos]
  have hc' : HasDerivAt (fun s : ℝ ↦ Real.cos (10 * s))
      (p.derivative.eval (Real.cos t) * (-Real.sin t)) t := by
    simpa [Function.comp_def, hfun] using hc
  linarith [hc'.unique hs]

private lemma wavyDeSitterNonConvexProfile_eq_cos (t : ℝ)
    (θ : Metric.sphere (0 : EuclideanAmbient 1) 1)
    (hθ0 : (θ : EuclideanAmbient 1) 0 = Real.cos t) :
    wavyDeSitterNonConvexProfile θ = 1 / 10 + 1 / 20 * Real.cos (10 * t) := by
  rw [wavyDeSitterNonConvexProfile, hθ0, show (10 : ℤ) = (10 : ℕ) from rfl,
    Polynomial.Chebyshev.T_real_cos]
  simp

private lemma fderiv_radial_wavy_norm (t : ℝ)
    (θ : Metric.sphere (0 : EuclideanAmbient 1) 1)
    (hθ0 : (θ : EuclideanAmbient 1) 0 = Real.cos t)
    (hθ1 : (θ : EuclideanAmbient 1) 1 = Real.sin t) :
    sphereGradNorm wavyDeSitterNonConvexProfile θ = (1 / 2 : ℝ) * |Real.sin (10 * t)| := by
  let E := EuclideanAmbient 1; let p : Polynomial ℝ := Polynomial.Chebyshev.T ℝ 10
  let F : E → ℝ := fun x ↦ 1 / 10 + 1 / 20 * p.eval (x 0 / ‖x‖)
  have hθne : (θ : E) ≠ 0 := fun h0 ↦ by have := norm_eq_of_mem_sphere θ; simp [h0] at this
  have hEq : sphereRadialExt wavyDeSitterNonConvexProfile =ᶠ[𝓝 (θ : E)] F := by
    filter_upwards [isOpen_ne.mem_nhds hθne] with x hx
    simp only [sphereRadialExt_def, hx, ↓reduceDIte, wavyDeSitterNonConvexProfile, F, p,
      PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul, mul_comm]
  have hnormθ : ‖(θ : E)‖ = 1 := norm_eq_of_mem_sphere θ
  let L₀ : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hnorm : HasFDerivAt (fun x : E ↦ ‖x‖) (innerSL ℝ (θ : E)) (θ : E) := by
    have hsq : ‖(θ : E)‖ ^ 2 = 1 := by rw [hnormθ, one_pow]
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖(θ : E)‖ ^ 2))) (‖(θ : E)‖ ^ 2) := by
      rw [hsq]; exact Real.hasDerivAt_sqrt one_ne_zero
    have hc := hsqrt.comp_hasFDerivAt (θ : E)
      (by simpa [two_smul] using (hasFDerivAt_id (θ : E)).norm_sq)
    have hfn : (Real.sqrt ∘ fun x : E ↦ ‖x‖ ^ 2) = fun x : E ↦ ‖x‖ := funext fun x ↦
      Real.sqrt_sq (norm_nonneg x)
    rw [hfn, hnormθ, one_pow, Real.sqrt_one, mul_one, one_div] at hc
    refine hc.congr_fderiv ?_
    ext v; simp; ring
  have hinv_norm : HasFDerivAt (fun x : E ↦ (‖x‖)⁻¹) (-(innerSL ℝ (θ : E))) (θ : E) := by
    have hi := (hasDerivAt_inv (by rw [hnormθ]; norm_num : (‖(θ : E)‖ : ℝ) ≠ 0)).comp_hasFDerivAt
      (θ : E) hnorm
    rwa [hnormθ, one_pow, inv_one, neg_one_smul] at hi
  have hdiv : HasFDerivAt (fun x : E ↦ x 0 / ‖x‖) (L₀ - (θ : E) 0 • innerSL ℝ (θ : E)) (θ : E) := by
    refine ((L₀.hasFDerivAt.mul hinv_norm).congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by
        change L₀ x * ‖x‖⁻¹ = x 0 / ‖x‖
        rw [show L₀ x = x 0 from rfl, div_eq_mul_inv])
    ext v; change (θ : E) 0 * (-⟪(θ : E), v⟫) + (‖(θ : E)‖)⁻¹ * L₀ v =
      L₀ v - (θ : E) 0 * ⟪(θ : E), v⟫
    rw [hnormθ, inv_one, one_mul]; ring
  have hF : HasFDerivAt F
      ((1 / 20 * p.derivative.eval ((θ : E) 0)) •
        (L₀ - (θ : E) 0 • innerSL ℝ (θ : E))) (θ : E) := by
    have hp0 : HasDerivAt (fun t : ℝ ↦ p.eval t) (p.derivative.eval ((θ : E) 0))
        ((θ : E) 0 / ‖(θ : E)‖) := by
      rw [hnormθ, div_one]; exact p.hasDerivAt ((θ : E) 0)
    have hm := (hp0.comp_hasFDerivAt (θ : E) hdiv).const_mul (1 / 20 : ℝ)
    simpa [F, p, Function.comp_def, smul_smul, mul_assoc] using hm.const_add (1 / 10 : ℝ)
  have hL_norm : ‖L₀ - (θ : E) 0 • innerSL ℝ (θ : E)‖ = |Real.sin t| := by
    let v : E := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0] - (θ : E) 0 • (θ : E)
    have hDual : (InnerProductSpace.toDual ℝ E).symm (L₀ - (θ : E) 0 • innerSL ℝ (θ : E)) = v := by
      apply ext_inner_right ℝ; intro w
      change ((InnerProductSpace.toDual ℝ E)
        ((InnerProductSpace.toDual ℝ E).symm (L₀ - (θ : E) 0 • innerSL ℝ (θ : E)))) w = ⟪v, w⟫
      rw [LinearIsometryEquiv.apply_symm_apply]
      change L₀ w - (θ : E) 0 * ⟪(θ : E), w⟫ = ⟪v, w⟫
      rw [inner_sub_left, real_inner_smul_left]; congr 1
      change w 0 = ⟪(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0], w⟫
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, conj_trivial]
    rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E).symm, hDual]
    have hv_sq : ‖v‖ ^ 2 = Real.sin t ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [v, Fin.sum_univ_two, hθ0, hθ1]
      nlinarith [Real.sin_sq_add_cos_sq t]
    rw [← Real.sqrt_sq (norm_nonneg v), hv_sq, Real.sqrt_sq_eq_abs]
  rw [sphereGradNorm_def, hEq.fderiv_eq, hF.fderiv, norm_smul, hL_norm, Real.norm_eq_abs, hθ0,
    show |(1 / 20 : ℝ) * p.derivative.eval (Real.cos t)| * |Real.sin t| =
      (1 / 20 : ℝ) * |p.derivative.eval (Real.cos t) * (-Real.sin t)| by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)]; ring,
    wavy_cheb_deriv_id t, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  ring

private lemma contDiff_polynomial_eval (q : Polynomial ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ q.eval t) := by
  induction q using Polynomial.induction_on with
  | C a => simpa using contDiff_const
  | add f g hf hg => simpa only [Polynomial.eval_add] using hf.add hg
  | monomial k a hk =>
      have hk' : ContDiff ℝ ⊤
          (fun t : ℝ ↦ Polynomial.eval t (Polynomial.C a * Polynomial.X ^ k) * t) :=
        hk.mul contDiff_id
      simpa only [Polynomial.eval_mul, Polynomial.eval_X, pow_succ, mul_assoc] using hk'

/-- `wavyDeSitterNonConvexProfile` defines a smooth strictly positive spacelike graph in
$\mathbb{S}_+^{1,1}$ (under standard Lean axioms). -/
theorem isSmoothDeSitterGraph_wavyDeSitterNonConvexProfile :
    IsSmoothDeSitterGraph wavyDeSitterNonConvexProfile := by
  let E := EuclideanAmbient 1; rw [isSmoothDeSitterGraph_iff]
  refine ⟨?_, fun θ ↦ ?_⟩
  · have hEq : EqOn (sphereRadialExt wavyDeSitterNonConvexProfile)
        (fun x : E ↦ 1 / 10 + 1 / 20 * (Polynomial.Chebyshev.T ℝ 10).eval (x 0 / ‖x‖))
        {x | x ≠ 0} := fun x hx ↦ by
      have hx' : x ≠ 0 := hx
      simp only [sphereRadialExt_def, hx', ↓reduceDIte, wavyDeSitterNonConvexProfile,
        PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul, mul_comm]
    have hnorm_cd : ContDiffOn ℝ ⊤ (fun x : E ↦ ‖x‖) {x | x ≠ 0} :=
      ((contDiff_norm_sq ℝ).contDiffOn.sqrt fun x hx ↦
        pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)).congr
        fun x _ ↦ (Real.sqrt_sq (norm_nonneg x)).symm
    have hdiv_cd : ContDiffOn ℝ ⊤ (fun x : E ↦ x 0 / ‖x‖) {x | x ≠ 0} :=
      ((EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).contDiff.contDiffOn).div hnorm_cd
        fun x hx ↦ norm_ne_zero_iff.mpr hx
    exact (contDiffOn_const.add (contDiffOn_const.mul
      ((contDiff_polynomial_eval _).comp_contDiffOn hdiv_cd))).congr hEq
  · obtain ⟨t, ht0, ht1⟩ := sphere_fin2_angle θ
    rw [wavyDeSitterNonConvexProfile_eq_cos t θ ht0, fderiv_radial_wavy_norm t θ ht0 ht1]
    exact ⟨by linarith [Real.neg_one_le_cos (10 * t)],
      lt_of_lt_of_le (by nlinarith [Real.abs_sin_le_one (10 * t)]) (Real.one_le_cosh _)⟩

private lemma wavy_integrand_bound (t : ℝ) :
    Real.cosh (1 / 10 + 1 / 20 * Real.cos (10 * t)) *
        Real.sqrt (1 - ((1 / 2 : ℝ) * |Real.sin (10 * t)| /
          Real.cosh (1 / 10 + 1 / 20 * Real.cos (10 * t))) ^ 2) ≤
      (409 : ℝ) / 400 - (100 : ℝ) / 818 * Real.sin (10 * t) ^ 2 := by
  let r : ℝ := 1 / 10 + 1 / 20 * Real.cos (10 * t)
  have hch_ge : 1 ≤ Real.cosh r := Real.one_le_cosh r
  have hch_le : Real.cosh r ≤ 409 / 400 := by
    have h1 : Real.cosh r ≤ Real.cosh (3 / 20) := Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (by dsimp [r]; linarith [Real.neg_one_le_cos (10 * t)]),
        abs_of_nonneg (by norm_num)]; dsimp [r]; linarith [Real.cos_le_one (10 * t)])
    have h2 : Real.cosh (3 / 20) ≤ Real.exp ((3 / 20 : ℝ) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
    have hexp : Real.exp (9 / 800 : ℝ) ≤ 1 + (9 / 800 : ℝ) + (9 / 800 : ℝ) ^ 2 := by
      have h0 := Real.exp_bound (x := (9 / 800 : ℝ)) (n := 2) (by norm_num) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h0
      norm_num [Nat.factorial] at h0; linarith [(abs_le.mp h0).2]
    nlinarith
  set u : ℝ := Real.sin (10 * t) ^ 2 / 4
  have hch_pos : 0 < Real.cosh r := Real.cosh_pos r
  have hprod_eq : Real.cosh r *
        Real.sqrt (1 - ((1 / 2 : ℝ) * |Real.sin (10 * t)| / Real.cosh r) ^ 2) =
      Real.sqrt (Real.cosh r ^ 2 - u) := by
    conv_lhs => rw [← Real.sqrt_sq hch_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt (sq_nonneg _)]
    field_simp [hch_pos.ne']; dsimp [u]; ring
  have hsqrt_le : Real.sqrt (Real.cosh r ^ 2 - u) ≤ Real.cosh r - u / (2 * Real.cosh r) := by
    have hnonneg : 0 ≤ Real.cosh r - u / (2 * Real.cosh r) := by
      have : u / (2 * Real.cosh r) ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        have : u ≤ 1 / 4 := by dsimp [u]; linarith [Real.sin_sq_le_one (10 * t)]
        nlinarith
      linarith
    refine (Real.sqrt_le_left hnonneg).mpr ?_
    have hsq : (Real.cosh r - u / (2 * Real.cosh r)) ^ 2 =
        Real.cosh r ^ 2 - u + (u / (2 * Real.cosh r)) ^ 2 := by
      field_simp [hch_pos.ne']; ring
    linarith [sq_nonneg (u / (2 * Real.cosh r))]
  have hdiv_ge : (100 : ℝ) / 818 * Real.sin (10 * t) ^ 2 ≤ u / (2 * Real.cosh r) := by
    dsimp [u]; rw [show Real.sin (10 * t) ^ 2 / 4 / (2 * Real.cosh r) =
      (1 / (8 * Real.cosh r)) * Real.sin (10 * t) ^ 2 by ring]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  rw [hprod_eq]; linarith

private noncomputable def complexIsoEuclidean1 : ℂ ≃ₗᵢ[ℝ] EuclideanAmbient 1 where
  toFun z := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.re, z.im]
  invFun x := ⟨x 0, x 1⟩
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' c z := by ext i; fin_cases i <;> simp [Complex.real_smul]
  norm_map' z := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]; simp [sq])

private lemma wavy_sphere_eq_intervalIntegral :
    (∫ θ : Metric.sphere (0 : EuclideanAmbient 1) 1,
      Real.cosh (wavyDeSitterNonConvexProfile θ) *
        Real.sqrt (1 - (sphereGradNorm wavyDeSitterNonConvexProfile θ /
          Real.cosh (wavyDeSitterNonConvexProfile θ)) ^ 2)
      ∂(volume : Measure (EuclideanAmbient 1)).toSphere) =
    ∫ t in (-Real.pi)..Real.pi, Real.cosh (1 / 10 + 1 / 20 * Real.cos (10 * t)) *
      Real.sqrt (1 - ((1 / 2 : ℝ) * |Real.sin (10 * t)| /
        Real.cosh (1 / 10 + 1 / 20 * Real.cos (10 * t))) ^ 2) := by
  let E := EuclideanAmbient 1; let p := Polynomial.Chebyshev.T ℝ 10
  let fS : Metric.sphere (0 : E) 1 → ℝ := fun θ ↦ Real.cosh (wavyDeSitterNonConvexProfile θ) *
    Real.sqrt (1 - (sphereGradNorm wavyDeSitterNonConvexProfile θ /
      Real.cosh (wavyDeSitterNonConvexProfile θ)) ^ 2)
  let G : E → ℝ := fun x ↦ let c := x 0 / ‖x‖; let ρv := 1 / 10 + 1 / 20 * p.eval c
    Real.cosh ρv * Real.sqrt (1 - ((1 / 20 : ℝ) * |p.derivative.eval c| * |x 1 / ‖x‖| /
      Real.cosh ρv) ^ 2)
  have hG_smul : ∀ (r : ℝ) (hr : 0 < r) (θ : Metric.sphere (0 : E) 1), G (r • (θ : E)) = fS θ := by
    intro r hr θ; obtain ⟨t, ht0, ht1⟩ := sphere_fin2_angle θ
    have hnorm : ‖r • (θ : E)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.le]
    have h0 : (r • (θ : E)) 0 / ‖r • (θ : E)‖ = (θ : E) 0 := by
      rw [PiLp.smul_apply, smul_eq_mul, hnorm, mul_div_cancel_left₀ _ hr.ne']
    have h1 : (r • (θ : E)) 1 / ‖r • (θ : E)‖ = (θ : E) 1 := by
      rw [PiLp.smul_apply, smul_eq_mul, hnorm, mul_div_cancel_left₀ _ hr.ne']
    dsimp [G, fS]
    rw [h0, h1, wavyDeSitterNonConvexProfile, fderiv_radial_wavy_norm t θ ht0 ht1, ht0, ht1]
    have habs : (1 / 20 : ℝ) * |p.derivative.eval (Real.cos t)| * |Real.sin t| =
        (1 / 2 : ℝ) * |Real.sin (10 * t)| := by
      rw [show (1 / 20 : ℝ) * |p.derivative.eval (Real.cos t)| * |Real.sin t| =
        (1 / 20 : ℝ) * |p.derivative.eval (Real.cos t) * (-Real.sin t)| by
          rw [abs_mul, abs_neg]; ring,
        wavy_cheb_deriv_id t, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      ring
    rw [habs]
  have hG_cont : ContinuousOn G {x : E | x ≠ 0} := by
    have h0 : ContinuousOn (fun x : E ↦ x 0 / ‖x‖) {x | x ≠ 0} :=
      ((EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).continuous.continuousOn).div
        continuous_norm.continuousOn (fun x hx ↦ norm_ne_zero_iff.mpr hx)
    have h1 : ContinuousOn (fun x : E ↦ x 1 / ‖x‖) {x | x ≠ 0} :=
      ((EuclideanSpace.proj (1 : Fin 2) : E →L[ℝ] ℝ).continuous.continuousOn).div
        continuous_norm.continuousOn (fun x hx ↦ norm_ne_zero_iff.mpr hx)
    refine ContinuousOn.mul
      (Real.continuous_cosh.continuousOn.comp
        (continuousOn_const.add (continuousOn_const.mul (p.continuous.continuousOn.comp h0
          (mapsTo_univ _ _)))) (mapsTo_univ _ _))
      (Real.continuous_sqrt.continuousOn.comp (continuousOn_const.sub (ContinuousOn.pow
        (ContinuousOn.div ((continuousOn_const.mul (continuous_abs.continuousOn.comp
          (p.derivative.continuous.continuousOn.comp h0 (mapsTo_univ _ _))
          (mapsTo_univ _ _))).mul (continuous_abs.continuousOn.comp h1 (mapsTo_univ _ _)))
          (Real.continuous_cosh.continuousOn.comp (continuousOn_const.add
            (continuousOn_const.mul (p.continuous.continuousOn.comp h0 (mapsTo_univ _ _))))
            (mapsTo_univ _ _)) fun _ _ ↦ (Real.cosh_pos _).ne') 2)) (mapsTo_univ _ _))
  let e := complexIsoEuclidean1; let A : Set ℂ := {z : ℂ | 1 / 2 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1}
  let AE : Set E := {x : E | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hAe_eq : e '' A = AE := by
    ext x; refine ⟨fun ⟨z, hz, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [← hx]; change 1 / 2 ≤ ‖e z‖ ∧ ‖e z‖ ≤ 1
      change 1 / 2 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1 at hz
      simpa [e.norm_map] using hz
    · refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      change 1 / 2 ≤ ‖e.symm x - 0‖ ∧ ‖e.symm x - 0‖ ≤ 1
      change 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 at hx
      simpa [e.norm_map] using hx
  have hG_cont_A : ContinuousOn (fun z : ℂ ↦ G (e z)) A := hG_cont.comp e.continuous.continuousOn
    fun z hz h0 ↦ by have := congrArg (‖·‖) h0; simp only [e.norm_map, norm_zero] at this
                     have hnz : (1 / 2 : ℝ) ≤ ‖z‖ := by simpa [A] using hz.1
                     linarith
  have hpolar_C : (∫ z in A, G (e z)) = (∫ r in (1 / 2 : ℝ)..1, r) *
      ∫ t in (-Real.pi)..Real.pi, Real.cosh (1 / 10 + 1 / 20 * Real.cos (10 * t)) *
        Real.sqrt (1 - ((1 / 2 : ℝ) * |Real.sin (10 * t)| /
          Real.cosh (1 / 10 + 1 / 20 * Real.cos (10 * t))) ^ 2) := by
    rw [TauCeti.integral_annulus_eq_integral_circleMap (by norm_num) (by norm_num) hG_cont_A]
    simp_rw [smul_eq_mul]
    rw [intervalIntegral.integral_congr fun r hr ↦ ?_, intervalIntegral.integral_mul_const]
    have hrpos : 0 < r := by rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hr; linarith [hr.1]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    let θ : Metric.sphere (0 : E) 1 := ⟨(WithLp.equiv 2 _).symm ![Real.cos t, Real.sin t], by
      rw [mem_sphere_zero_iff_norm]
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.cos_sq_add_sin_sq]⟩
    have hcm : e (circleMap 0 r t) = r • (θ : E) := by
      ext i; fin_cases i
      · change (circleMap 0 r t).re = r * Real.cos t
        simp [circleMap, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      · change (circleMap 0 r t).im = r * Real.sin t
        simp [circleMap, Complex.exp_mul_I, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [hcm, hG_smul r hrpos θ]; change fS θ = _
    dsimp [fS]; rw [wavyDeSitterNonConvexProfile_eq_cos t θ rfl,
      fderiv_radial_wavy_norm t θ rfl rfl]
  have hAE_meas : MeasurableSet AE :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hG_int_AE : IntegrableOn G AE volume :=
    (hG_cont.mono fun x hx h0 ↦ by
      have := hx.1; rw [h0, norm_zero] at this; norm_num at this).integrableOn_compact
      (IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E) 1)
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) fun _ hx ↦ by
            simpa [mem_closedBall_zero_iff] using hx.2)
  have hpolar_E : (∫ x in AE, G x) =
      (∫ r in Ioo (1 / 2 : ℝ) 1, r) * ∫ θ, fS θ ∂(volume : Measure E).toSphere := by
    rw [← integral_indicator hAE_meas, TauCeti.integral_eq_integral_Ioi_integral_toSphere
      (AE.indicator G) ((integrable_indicator_iff hAE_meas).mpr hG_int_AE)]
    have hfin : Module.finrank ℝ E - 1 = 1 := by simp [E]
    simp_rw [hfin, pow_one, smul_eq_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_,
      setIntegral_indicator measurableSet_Icc,
      show Ioi (0 : ℝ) ∩ Icc (1 / 2 : ℝ) 1 = Icc (1 / 2 : ℝ) 1 from by
        ext s; simp only [mem_inter_iff, mem_Ioi, mem_Icc]
        exact ⟨And.right, fun h ↦ ⟨by linarith [h.1], h⟩⟩,
      setIntegral_congr_set Ioo_ae_eq_Icc.symm, integral_mul_const]
    by_cases hrm : r ∈ Icc (1 / 2 : ℝ) 1
    · rw [indicator_of_mem hrm]; congr 1
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      have hmem : r • (θ : E) ∈ AE := by
        change 1 / 2 ≤ ‖r • (θ : E)‖ ∧ ‖r • (θ : E)‖ ≤ 1
        rwa [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg (mem_Ioi.mp hr).le]
      change AE.indicator G (r • (θ : E)) = fS θ
      rw [indicator_of_mem hmem, hG_smul r hr θ]
    · rw [indicator_of_notMem hrm,
        show (fun θ : Metric.sphere (0 : E) 1 ↦ AE.indicator G (r • (θ : E))) =
          fun _ ↦ (0 : ℝ) from funext fun θ ↦ indicator_of_notMem (fun hm ↦ hrm (by
            change 1 / 2 ≤ ‖r • (θ : E)‖ ∧ ‖r • (θ : E)‖ ≤ 1 at hm
            rwa [norm_smul, norm_eq_of_mem_sphere θ, mul_one,
              Real.norm_of_nonneg (mem_Ioi.mp hr).le] at hm)) G,
        integral_zero, mul_zero]
  have hmul : (∫ r in Ioo (1 / 2 : ℝ) 1, r) * ∫ θ, fS θ ∂(volume : Measure E).toSphere =
      (∫ r in (1 / 2 : ℝ)..1, r) *
        ∫ t in (-Real.pi)..Real.pi, Real.cosh (1 / 10 + 1 / 20 * Real.cos (10 * t)) *
          Real.sqrt (1 - ((1 / 2 : ℝ) * |Real.sin (10 * t)| /
            Real.cosh (1 / 10 + 1 / 20 * Real.cos (10 * t))) ^ 2) := by
    rw [← hpolar_E, ← hAe_eq, e.measurePreserving.setIntegral_image_emb
      e.toHomeomorph.measurableEmbedding, hpolar_C]
  have hrad_val : (∫ r in (1 / 2 : ℝ)..1, r) = 3 / 8 := by rw [integral_id]; norm_num
  have hrad_Ioo : (∫ r in Ioo (1 / 2 : ℝ) 1, r) = 3 / 8 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num), hrad_val]
  rw [hrad_val, hrad_Ioo] at hmul
  exact mul_left_cancel₀ (by norm_num : (3 / 8 : ℝ) ≠ 0) hmul

/-- **Non-convex spacelike area-threshold counterexample in $\mathbb{S}_+^{1,1}$** (in Lean with
standard axioms): the smooth spacelike graph
$\rho(\theta) = \frac{1}{10} + \frac{1}{20}\cos(10\theta)$ satisfies $W_1(K) < \pi = f_1(0)$,
showing convexity cannot be dropped from the area-threshold bound. -/
theorem deSitterQuermass_one_wavyDeSitterNonConvex_lt :
    deSitterQuermass 1 1 (deSitterCoordSlab wavyDeSitterNonConvexProfile) < Real.pi := by
  have hw := isSmoothDeSitterGraph_wavyDeSitterNonConvexProfile
  have harea_eq : deSitterArea (deSitterCoordSlab wavyDeSitterNonConvexProfile) =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1,
        Real.cosh (deSitterRadialHeight (deSitterCoordSlab wavyDeSitterNonConvexProfile) θ) ^ 1 *
          deSitterTilt (deSitterRadialHeight (deSitterCoordSlab wavyDeSitterNonConvexProfile)) θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (1 + 1)))).toSphere := rfl
  rw [deSitterQuermass_one, harea_eq]
  have hrad : deSitterRadialHeight (deSitterCoordSlab wavyDeSitterNonConvexProfile) =
      wavyDeSitterNonConvexProfile := funext fun θ ↦ by
    rw [deSitterRadialHeight_def]
    have hset : {r : ℝ | 0 ≤ r ∧
        deSitterCoordPt r θ ∈ deSitterCoordSlab wavyDeSitterNonConvexProfile} =
        Icc 0 (wavyDeSitterNonConvexProfile θ) := by
      ext r; simp only [mem_ofPred_eq, deSitterCoordSlab_def, mem_Icc]
      refine ⟨fun ⟨hr0, θ', r', _, hr'le, heq⟩ ↦ ?_,
        fun ⟨hr0, hrle⟩ ↦ ⟨hr0, θ, r, hr0, hrle, rfl⟩⟩
      have hp := deSitterCoordPt_injective (a₁ := (r, θ)) (a₂ := (r', θ')) heq
      have hr_eq : r = r' := congrArg Prod.fst hp
      have hθ_eq : θ = θ' := congrArg Prod.snd hp
      exact ⟨hr0, by rwa [hr_eq, hθ_eq]⟩
    rw [hset, csSup_Icc (hw.2 θ).1.le]
  simp_rw [hrad, pow_one, deSitterTilt_def]; rw [wavy_sphere_eq_intervalIntegral]
  have hcont_r : Continuous fun t : ℝ ↦ 1 / 10 + 1 / 20 * Real.cos (10 * t) := by fun_prop
  have hcont_t : Continuous fun t : ℝ ↦ Real.cosh (1 / 10 + 1 / 20 * Real.cos (10 * t)) *
      Real.sqrt (1 - ((1 / 2 : ℝ) * |Real.sin (10 * t)| /
        Real.cosh (1 / 10 + 1 / 20 * Real.cos (10 * t))) ^ 2) :=
    (Real.continuous_cosh.comp hcont_r).mul (Real.continuous_sqrt.comp (continuous_const.sub
      ((Continuous.div (continuous_const.mul (continuous_abs.comp (by fun_prop)))
        (Real.continuous_cosh.comp hcont_r) fun t ↦ (Real.cosh_pos _).ne').pow 2)))
  have hbound : (∫ t in (-Real.pi)..Real.pi, Real.cosh (1 / 10 + 1 / 20 * Real.cos (10 * t)) *
        Real.sqrt (1 - ((1 / 2 : ℝ) * |Real.sin (10 * t)| /
          Real.cosh (1 / 10 + 1 / 20 * Real.cos (10 * t))) ^ 2)) ≤
      ∫ t in (-Real.pi)..Real.pi, ((409 : ℝ) / 400 - (100 : ℝ) / 818 * Real.sin (10 * t) ^ 2) :=
    intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mpr
        (hcont_t.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mpr
        ((by fun_prop : Continuous fun t : ℝ ↦
            (409 : ℝ) / 400 - (100 : ℝ) / 818 * Real.sin (10 * t) ^ 2).continuousOn
          |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
      fun t _ ↦ wavy_integrand_bound t
  have hrhs : (∫ t in (-Real.pi)..Real.pi,
        ((409 : ℝ) / 400 - (100 : ℝ) / 818 * Real.sin (10 * t) ^ 2)) =
      (409 / 400 * 2 - 100 / 818) * Real.pi := by
    have hint_sin : (∫ t in (-Real.pi)..Real.pi, Real.sin (10 * t) ^ 2) = Real.pi := by
      have hsub := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u ^ 2)
        (by norm_num : (10 : ℝ) ≠ 0) (a := -Real.pi) (b := Real.pi)
      have hsin10 : ∫ u in (10 * -Real.pi)..(10 * Real.pi), Real.sin u ^ 2 = 10 * Real.pi := by
        rw [integral_sin_sq, show Real.sin (10 * -Real.pi) = 0 by
            rw [show (10 * -Real.pi : ℝ) = ((-10 : ℤ) : ℝ) * Real.pi by push_cast; ring]
            exact Real.sin_int_mul_pi (-10),
          show Real.sin (10 * Real.pi) = 0 by
            rw [show (10 * Real.pi : ℝ) = ((10 : ℤ) : ℝ) * Real.pi by push_cast; ring]
            exact Real.sin_int_mul_pi 10]
        ring
      rw [hsin10, smul_eq_mul] at hsub; linarith
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun t : ℝ ↦
          (100 : ℝ) / 818 * Real.sin (10 * t) ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_sin, smul_eq_mul]
    ring
  nlinarith [Real.pi_pos]

end SpaceForm
