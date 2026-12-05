module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.Convex.Deriv

/-!
# Fermi Coordinates and Hyperbolic Quadrilateral Area Bounds

Global Fermi coordinates along $i \mathbb{R}_{>0}$ in `UpperHalfPlane` (`ℍ`), the exact hyperbolic
area formula for Fermi subgraphs via the Jacobian change-of-variables formula, strict convexity of
geodesic Fermi height profiles, and the sharp midpoint area lower bound for hyperbolic
quadrilaterals together with its curvature-$-k^2$ rescaling.

## Main declarations

* `UpperHalfPlane.fermiCoord`, `UpperHalfPlane.fermiCoordInv`,
  `UpperHalfPlane.fermiCoordHomeomorph`: global Fermi chart $\mathbb{R} \times \mathbb{R} \simeq_t
  \mathbb{H}$ and inverse.
* `UpperHalfPlane.cosh_dist_fermiCoord`, `UpperHalfPlane.dist_fermiCoord_zero`,
  `UpperHalfPlane.dist_fermiCoord_same_first`, `UpperHalfPlane.abs_le_dist_fermiCoord_zero`,
  `UpperHalfPlane.dist_fermiCoord_zero_eq_abs_iff`: geodesic distance identities.
* `UpperHalfPlane.fermiSubgraph`, `UpperHalfPlane.volume_fermiSubgraph`,
  `UpperHalfPlane.volume_real_fermiSubgraph`,
  `UpperHalfPlane.integral_le_volume_real_fermiSubgraph`: exact area $\int_a^b \sinh h(t)\,dt$
  and lower bound $\int_a^b h(t)\,dt$.
* `UpperHalfPlane.geodesicFermiHeight`, `UpperHalfPlane.fermiCoord_geodesicFermiHeight_vertical`,
  `UpperHalfPlane.fermiCoord_geodesicFermiHeight_semicircle`,
  `UpperHalfPlane.strictConvexOn_geodesicFermiHeight`,
  `UpperHalfPlane.convexOn_geodesicFermiHeight`: geodesic profiles and strict convexity.
* `UpperHalfPlane.two_mul_le_volume_real_fermiSubgraph_of_convexOn`,
  `UpperHalfPlane.two_mul_le_volume_real_fermiSubgraph_geodesic`,
  `UpperHalfPlane.two_mul_le_rescaled_fermiSubgraph_geodesic`: midpoint area lower bounds.
* `UpperHalfPlane.volume_real_fermiSubgraph_const`, `UpperHalfPlane.fermiSubgraph_geodesic_witness`,
  `UpperHalfPlane.fermiSubgraph_nonconvex_counterexample`: witnesses and sharpness counterexample.
-/

@[expose] public section

open MeasureTheory Set
open scoped UpperHalfPlane NNReal Topology

namespace UpperHalfPlane

/-! ### Fermi coordinates along the vertical geodesic `i ℝ_{>0}` -/

/-- Fermi (geodesic normal) coordinates `(t, u) ↦ e^t (tanh u + i / cosh u)` along the vertical
geodesic `i ℝ_{>0}` in the upper half-plane, where `t` is arc length along the imaginary axis and
`u` is signed hyperbolic distance along the orthogonal geodesic through `i e^t`. -/
noncomputable def fermiCoord (t u : ℝ) : ℍ :=
  ⟨⟨Real.exp t * Real.tanh u, Real.exp t / Real.cosh u⟩, by positivity⟩

theorem fermiCoord_def (t u : ℝ) :
    fermiCoord t u = ⟨⟨Real.exp t * Real.tanh u, Real.exp t / Real.cosh u⟩, by positivity⟩ := rfl

@[simp] theorem fermiCoord_re (t u : ℝ) : (fermiCoord t u).re = Real.exp t * Real.tanh u := rfl

@[simp] theorem fermiCoord_im (t u : ℝ) : (fermiCoord t u).im = Real.exp t / Real.cosh u := rfl

@[simp]
theorem fermiCoord_zero_right (t : ℝ) : fermiCoord t 0 = ⟨⟨0, Real.exp t⟩, Real.exp_pos t⟩ := by
  apply ext_re_im <;> simp

/-- Every orthogonal geodesic `u ↦ fermiCoord t u` lies on the Euclidean semicircle of radius
`e^t` centered at the origin. -/
theorem normSq_coe_fermiCoord (t u : ℝ) :
    Complex.normSq (fermiCoord t u : ℂ) = Real.exp (2 * t) := by
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  rw [Complex.normSq_apply, coe_re, coe_im, fermiCoord_re, fermiCoord_im,
    Real.tanh_eq_sinh_div_cosh, two_mul, Real.exp_add]
  field_simp [hc]
  nlinarith [Real.cosh_sq_sub_sinh_sq u]

private lemma fermiCoord_re_sq_add_im_sq (t u : ℝ) :
    (fermiCoord t u).re ^ 2 + (fermiCoord t u).im ^ 2 = Real.exp (2 * t) := by
  have h := normSq_coe_fermiCoord t u
  rw [Complex.normSq_apply, coe_re, coe_im] at h
  linarith [sq (fermiCoord t u).re, sq (fermiCoord t u).im]

/-- Inverse of `fermiCoord`, sending `z ∈ ℍ` to
`((1 / 2) * log (z.re ^ 2 + z.im ^ 2), arsinh (z.re / z.im))`. -/
noncomputable def fermiCoordInv (z : ℍ) : ℝ × ℝ :=
  ((1 / 2) * Real.log (z.re ^ 2 + z.im ^ 2), Real.arsinh (z.re / z.im))

theorem fermiCoordInv_def (z : ℍ) :
    fermiCoordInv z = ((1 / 2) * Real.log (z.re ^ 2 + z.im ^ 2), Real.arsinh (z.re / z.im)) := rfl

@[simp]
theorem fermiCoordInv_fst (z : ℍ) :
    (fermiCoordInv z).1 = (1 / 2) * Real.log (z.re ^ 2 + z.im ^ 2) := rfl

@[simp] theorem fermiCoordInv_snd (z : ℍ) : (fermiCoordInv z).2 = Real.arsinh (z.re / z.im) := rfl

@[simp]
theorem fermiCoordInv_fermiCoord (t u : ℝ) : fermiCoordInv (fermiCoord t u) = (t, u) := by
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have he : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  ext
  · simp only [fermiCoordInv_fst, fermiCoord_re_sq_add_im_sq, Real.log_exp]; ring
  · simp only [fermiCoordInv_snd, fermiCoord_re, fermiCoord_im, Real.tanh_eq_sinh_div_cosh]
    rw [show Real.exp t * (Real.sinh u / Real.cosh u) / (Real.exp t / Real.cosh u) =
      Real.sinh u by field_simp [hc, he], Real.arsinh_sinh]

theorem fermiCoord_fermiCoordInv (z : ℍ) :
    fermiCoord (fermiCoordInv z).1 (fermiCoordInv z).2 = z := by
  have him : 0 < z.im := z.im_pos
  have hnorm_pos : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
  have hexp : Real.exp ((1 / 2) * Real.log (z.re ^ 2 + z.im ^ 2)) =
      Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
    rw [one_div_mul_eq_div, ← Real.log_sqrt hnorm_pos.le,
      Real.exp_log (Real.sqrt_pos.mpr hnorm_pos)]
  have hcosh : Real.cosh (Real.arsinh (z.re / z.im)) = Real.sqrt (z.re ^ 2 + z.im ^ 2) / z.im := by
    rw [Real.cosh_arsinh,
      show 1 + (z.re / z.im) ^ 2 = (z.re ^ 2 + z.im ^ 2) / z.im ^ 2 by field_simp [him.ne']; ring,
      Real.sqrt_div hnorm_pos.le, Real.sqrt_sq him.le]
  have hsqrt_ne : Real.sqrt (z.re ^ 2 + z.im ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hnorm_pos).ne'
  apply ext_re_im
  · simp only [fermiCoord_re, fermiCoordInv_fst, fermiCoordInv_snd, hexp,
      Real.tanh_eq_sinh_div_cosh, Real.sinh_arsinh, hcosh]; field_simp [him.ne', hsqrt_ne]
  · simp only [fermiCoord_im, fermiCoordInv_fst, fermiCoordInv_snd, hexp, hcosh]
    field_simp [him.ne', hsqrt_ne]

/-- The Fermi coordinate chart as a homeomorphism `ℝ × ℝ ≃ₜ ℍ`. -/
noncomputable def fermiCoordHomeomorph : ℝ × ℝ ≃ₜ ℍ where
  toFun p := fermiCoord p.1 p.2
  invFun := fermiCoordInv
  left_inv p := fermiCoordInv_fermiCoord p.1 p.2
  right_inv := fermiCoord_fermiCoordInv
  continuous_toFun := by
    refine continuous_induced_rng.mpr ?_
    have htanh : Continuous Real.tanh := by
      rw [show Real.tanh = fun u ↦ Real.sinh u / Real.cosh u by
        ext u; exact Real.tanh_eq_sinh_div_cosh u]
      exact Real.continuous_sinh.div Real.continuous_cosh fun u ↦ (Real.cosh_pos u).ne'
    exact Complex.equivRealProdCLM.symm.continuous.comp <| Continuous.prodMk
      ((Real.continuous_exp.comp continuous_fst).mul (htanh.comp continuous_snd))
      ((Real.continuous_exp.comp continuous_fst).div (Real.continuous_cosh.comp continuous_snd)
        fun p ↦ (Real.cosh_pos p.2).ne')
  continuous_invFun := Continuous.prodMk
    (continuous_const.mul <| Continuous.log
      ((UpperHalfPlane.continuous_re.pow 2).add (UpperHalfPlane.continuous_im.pow 2))
      fun z ↦ by have := z.im_pos; positivity)
    (Real.continuous_arsinh.comp <|
      UpperHalfPlane.continuous_re.div UpperHalfPlane.continuous_im fun z ↦ z.im_ne_zero)

@[simp]
theorem fermiCoordHomeomorph_apply (p : ℝ × ℝ) : fermiCoordHomeomorph p = fermiCoord p.1 p.2 := rfl

@[simp]
theorem fermiCoordHomeomorph_symm_apply (z : ℍ) : fermiCoordHomeomorph.symm z = fermiCoordInv z :=
  rfl

/-! ### Geodesic metric identities in Fermi coordinates -/

/-- Exact hyperbolic cosine of the distance between two points in Fermi coordinates:
`cosh (dist (fermiCoord t u) (fermiCoord s v))` equals
`cosh (t - s) * cosh u * cosh v - sinh u * sinh v`. -/
theorem cosh_dist_fermiCoord (t u s v : ℝ) :
    Real.cosh (dist (fermiCoord t u) (fermiCoord s v)) =
      Real.cosh (t - s) * Real.cosh u * Real.cosh v - Real.sinh u * Real.sinh v := by
  have hcu := (Real.cosh_pos u).ne'; have hcv := (Real.cosh_pos v).ne'
  have het := (Real.exp_pos t).ne'; have hes := (Real.exp_pos s).ne'
  have hnum : ((fermiCoord t u).re - (fermiCoord s v).re) ^ 2 + (fermiCoord t u).im ^ 2 +
      (fermiCoord s v).im ^ 2 = Real.exp (2 * t) + Real.exp (2 * s) -
        2 * Real.exp t * Real.exp s * Real.tanh u * Real.tanh v := by
    have h1 := fermiCoord_re_sq_add_im_sq t u; have h2 := fermiCoord_re_sq_add_im_sq s v
    have h3 : 2 * (fermiCoord t u).re * (fermiCoord s v).re =
        2 * Real.exp t * Real.exp s * Real.tanh u * Real.tanh v := by
      simp only [fermiCoord_re]; ring
    linear_combination h1 + h2 - h3
  rw [cosh_dist', hnum, fermiCoord_im, fermiCoord_im, Real.cosh_eq (t - s), Real.exp_sub,
    Real.exp_neg, Real.exp_sub, inv_div, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    two_mul, Real.exp_add, two_mul, Real.exp_add]
  field_simp [hcu, hcv, het, hes]

/-- The vertical curve `t ↦ fermiCoord t 0` is a unit-speed geodesic along `i ℝ_{>0}`. -/
theorem dist_fermiCoord_zero (s t : ℝ) : dist (fermiCoord s 0) (fermiCoord t 0) = |s - t| := by
  have h := cosh_dist_fermiCoord s 0 t 0
  simp only [Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, sub_zero] at h
  rw [← Real.cosh_abs (s - t)] at h
  exact Real.cosh_strictMonoOn.injOn dist_nonneg (abs_nonneg _) h

/-- Every transverse curve `u ↦ fermiCoord t u` is a unit-speed geodesic orthogonal to
`i ℝ_{>0}`. -/
theorem dist_fermiCoord_same_first (t u v : ℝ) :
    dist (fermiCoord t u) (fermiCoord t v) = |u - v| := by
  have h := cosh_dist_fermiCoord t u t v
  rw [sub_self, Real.cosh_zero, one_mul, ← Real.cosh_sub, ← Real.cosh_abs (u - v)] at h
  exact Real.cosh_strictMonoOn.injOn dist_nonneg (abs_nonneg _) h

/-- The second Fermi coordinate `u` gives the exact hyperbolic distance from `fermiCoord t u` to
the vertical geodesic `i ℝ_{>0}`. -/
theorem abs_le_dist_fermiCoord_zero (t u s : ℝ) :
    |u| ≤ dist (fermiCoord t u) (fermiCoord s 0) := by
  have h := cosh_dist_fermiCoord t u s 0
  simp only [Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, sub_zero] at h
  have hle : Real.cosh |u| ≤ Real.cosh (dist (fermiCoord t u) (fermiCoord s 0)) := by
    rw [Real.cosh_abs, h]
    exact le_mul_of_one_le_left (Real.cosh_pos u).le (Real.one_le_cosh (t - s))
  exact (Real.cosh_strictMonoOn.le_iff_le (abs_nonneg u) dist_nonneg).mp hle

/-- The foot `fermiCoord t 0` is the unique closest point to `fermiCoord t u` on the vertical
geodesic `i ℝ_{>0}`. -/
theorem dist_fermiCoord_zero_eq_abs_iff (t u s : ℝ) :
    dist (fermiCoord t u) (fermiCoord s 0) = |u| ↔ s = t := by
  constructor
  · intro heq
    have h := cosh_dist_fermiCoord t u s 0
    simp only [Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, sub_zero] at h
    rw [heq, Real.cosh_abs] at h
    have h1 : Real.cosh (t - s) = 1 := mul_right_cancel₀ (Real.cosh_pos u).ne' (by linarith)
    have h2 : Real.cosh |t - s| = Real.cosh 0 := by rw [Real.cosh_abs, Real.cosh_zero, h1]
    linarith [abs_eq_zero.mp (Real.cosh_strictMonoOn.injOn (abs_nonneg _) le_rfl h2)]
  · rintro rfl; simpa using dist_fermiCoord_same_first s u 0

/-! ### Hyperbolic area of a Fermi subgraph -/

/-- The Fermi subgraph over `[a, b]` beneath a height profile `h : ℝ → ℝ`: the image under
`fermiCoord` of `{(t, u) | a ≤ t ≤ b ∧ 0 ≤ u ≤ h t}`. -/
noncomputable def fermiSubgraph (a b : ℝ) (h : ℝ → ℝ) : Set ℍ :=
  (fun p : ℝ × ℝ ↦ fermiCoord p.1 p.2) '' {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc 0 (h p.1)}

theorem fermiSubgraph_def (a b : ℝ) (h : ℝ → ℝ) :
    fermiSubgraph a b h =
      (fun p : ℝ × ℝ ↦ fermiCoord p.1 p.2) '' {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc 0 (h p.1)} :=
  rfl

@[simp]
theorem mem_fermiSubgraph_iff {a b : ℝ} {h : ℝ → ℝ} {z : ℍ} :
    z ∈ fermiSubgraph a b h ↔
      (fermiCoordInv z).1 ∈ Icc a b ∧ (fermiCoordInv z).2 ∈ Icc 0 (h (fermiCoordInv z).1) := by
  constructor
  · rintro ⟨⟨t, u⟩, hp, rfl⟩; simpa [fermiCoordInv_fermiCoord] using hp
  · intro hz; exact ⟨fermiCoordInv z, hz, fermiCoord_fermiCoordInv z⟩

private noncomputable def fermiRealMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp p.1 * Real.tanh p.2, Real.exp p.1 / Real.cosh p.2)

private noncomputable def fermiRealDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((Real.exp p.1 * Real.tanh p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (Real.exp p.1 / Real.cosh p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((Real.exp p.1 / Real.cosh p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(Real.exp p.1 * Real.sinh p.2 / Real.cosh p.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hasDerivAt_tanh_real (u : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh u ^ 2) u := by
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) hc
  rw [show (Real.sinh / Real.cosh : ℝ → ℝ) = Real.tanh by
    ext x; exact (Real.tanh_eq_sinh_div_cosh x).symm] at h
  exact h.congr_deriv (by field_simp [hc]; linarith [Real.cosh_sq_sub_sinh_sq u])

private lemma hasFDerivAt_fermiRealMap (p : ℝ × ℝ) :
    HasFDerivAt fermiRealMap (fermiRealDeriv p) p := by
  have hc : Real.cosh p.2 ≠ 0 := (Real.cosh_pos p.2).ne'
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.exp q.1)
      (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_exp p.1).comp_hasFDerivAt p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.tanh q.2)
      ((1 / Real.cosh p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasDerivAt_tanh_real p.2).comp_hasFDerivAt p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : ℝ × ℝ ↦ (Real.cosh q.2)⁻¹)
      ((-(Real.sinh p.2 / Real.cosh p.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (((Real.hasDerivAt_cosh p.2).inv hc).congr_deriv (neg_div _ _)).comp_hasFDerivAt p
      hasFDerivAt_snd
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.exp q.1 * Real.tanh q.2)
      ((Real.exp p.1 * Real.tanh p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Real.exp p.1 / Real.cosh p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    convert h1.mul h2 using 1; apply ContinuousLinearMap.ext; rintro ⟨dt, du⟩
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
      smul_eq_mul]; ring
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.exp q.1 / Real.cosh q.2)
      ((Real.exp p.1 / Real.cosh p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(Real.exp p.1 * Real.sinh p.2 / Real.cosh p.2 ^ 2)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    convert h1.mul h3 using 1
    · ext q; exact div_eq_mul_inv _ _
    · apply ContinuousLinearMap.ext; rintro ⟨dt, du⟩
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
        smul_eq_mul]; field_simp [hc]; ring
  exact hfst.prodMk hsnd

private lemma det_fermiRealDeriv (p : ℝ × ℝ) :
    (fermiRealDeriv p).det = -(Real.exp (2 * p.1) / Real.cosh p.2) := by
  have hc : Real.cosh p.2 ≠ 0 := (Real.cosh_pos p.2).ne'
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, ContinuousLinearMap.coe_coe, fermiRealDeriv,
    ContinuousLinearMap.prod_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Real.tanh_eq_sinh_div_cosh, two_mul, Real.exp_add]
  field_simp [hc]
  linear_combination Real.cosh p.2 * Real.cosh_sq_sub_sinh_sq p.2

private lemma isClosed_fermiParamRegion {a b : ℝ} {h : ℝ → ℝ} (hcont : ContinuousOn h (Icc a b)) :
    IsClosed {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc 0 (h p.1)} := by
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc 0 (h p.1)}
  change IsClosed S; rw [← closure_subset_iff_isClosed]; intro p hp
  have h1 : p.1 ∈ Icc a b := ((isClosed_Icc.prod isClosed_univ).closure_subset_iff.mpr
    (fun (q : ℝ × ℝ) (hq : q ∈ S) ↦ ⟨hq.1, trivial⟩) hp).1
  have h2 : 0 ≤ p.2 := ((isClosed_univ.prod isClosed_Ici).closure_subset_iff.mpr
    (fun (q : ℝ × ℝ) (hq : q ∈ S) ↦ ⟨trivial, hq.2.1⟩) hp).2
  have hf : ContinuousWithinAt (fun q : ℝ × ℝ ↦ h q.1 - q.2) ((Icc a b) ×ˢ univ) p :=
    ((hcont p.1 h1).comp continuous_fst.continuousWithinAt
      fun (q : ℝ × ℝ) (hq : q ∈ (Icc a b) ×ˢ (univ : Set ℝ)) ↦ hq.1).sub
      continuous_snd.continuousWithinAt
  have hne : (𝓝[S] p).NeBot := mem_closure_iff_clusterPt.mp hp
  have hcl : h p.1 - p.2 ∈ Ici (0 : ℝ) :=
    isClosed_Ici.mem_of_tendsto (hf.mono fun (q : ℝ × ℝ) (hq : q ∈ S) ↦ ⟨hq.1, trivial⟩)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun (q : ℝ × ℝ) (hq : q ∈ S) ↦
        sub_nonneg.mpr hq.2.2)
  exact ⟨h1, h2, by linarith [show 0 ≤ h p.1 - p.2 from hcl]⟩

/-- Exact hyperbolic area of a Fermi subgraph:
`volume (fermiSubgraph a b h) = ENNReal.ofReal (∫ t in a..b, Real.sinh (h t))`. -/
theorem volume_fermiSubgraph {a b : ℝ} {h : ℝ → ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn h (Icc a b)) (hnonneg : ∀ t ∈ Icc a b, 0 ≤ h t) :
    volume (fermiSubgraph a b h) = ENNReal.ofReal (∫ t in a..b, Real.sinh (h t)) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc 0 (h p.1)}
  have hS_meas : MeasurableSet S := (isClosed_fermiParamRegion hcont).measurableSet
  have hHaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [← Complex.volume_preserving_equiv_real_prod.map_eq]
    exact Measure.MapLinearEquiv.isAddHaarMeasure (μ := volume)
      Complex.equivRealProdCLM.toLinearEquiv
  have hvol_eq : volume (fermiSubgraph a b h) =
      ∫⁻ p in fermiRealMap '' S, (↑((1 / ‖p.2‖₊) ^ 2 : ℝ≥0) : ENNReal) := by
    rw [volume_eq_lintegral, fermiSubgraph_def,
      show ((↑) : ℍ → ℂ) '' ((fun p : ℝ × ℝ ↦ fermiCoord p.1 p.2) '' S) =
        Complex.measurableEquivRealProd.symm '' (fermiRealMap '' S) by
        rw [Set.image_image, Set.image_image]; rfl,
      ← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding]
    rfl
  have hinj : InjOn fermiRealMap S := fun p _ q _ hpq ↦ by
    simpa [fermiCoordInv_fermiCoord] using congrArg fermiCoordInv
      (ext_re_im (congrArg Prod.fst hpq) (congrArg Prod.snd hpq) :
        fermiCoord p.1 p.2 = fermiCoord q.1 q.2)
  rw [hvol_eq, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas
    (fun p _ ↦ (hasFDerivAt_fermiRealMap p).hasFDerivWithinAt) hinj]
  have hcongr : ∫⁻ p in S, ENNReal.ofReal |(fermiRealDeriv p).det| *
      (↑((1 / ‖(fermiRealMap p).2‖₊) ^ 2 : ℝ≥0) : ENNReal) =
      ∫⁻ p in S, ENNReal.ofReal (Real.cosh p.2) := by
    refine setLIntegral_congr_fun hS_meas fun p _ ↦ ?_
    have hc_pos := Real.cosh_pos p.2; have he_pos := Real.exp_pos p.1
    rw [det_fermiRealDeriv, abs_neg, abs_of_pos (div_pos (Real.exp_pos _) hc_pos)]
    have hnorm : (↑((1 / ‖(fermiRealMap p).2‖₊) ^ 2 : ℝ≥0) : ENNReal) =
        ENNReal.ofReal ((1 / (Real.exp p.1 / Real.cosh p.2)) ^ 2) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]
      congr 1; ext; simp [fermiRealMap, abs_of_pos hc_pos]
    rw [hnorm, ← ENNReal.ofReal_mul (div_pos (Real.exp_pos _) hc_pos).le]
    congr 1; rw [two_mul, Real.exp_add]; field_simp [hc_pos.ne', he_pos.ne']
  have hmeas_ind : Measurable (S.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.cosh p.2))) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_cosh.comp continuous_snd)).measurable.indicator
      hS_meas
  rw [hcongr, ← lintegral_indicator hS_meas,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.lintegral_prod _ hmeas_ind.aemeasurable]
  have hinner : ∀ t : ℝ,
      ∫⁻ u : ℝ, S.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.cosh p.2)) (t, u) =
        (Icc a b).indicator (fun t ↦ ENNReal.ofReal (Real.sinh (h t))) t := fun t ↦ by
    by_cases ht : t ∈ Icc a b
    · rw [indicator_of_mem ht]
      have hslice : (fun u : ℝ ↦ S.indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.cosh p.2)) (t, u)) =
          (Icc 0 (h t)).indicator (fun u : ℝ ↦ ENNReal.ofReal (Real.cosh u)) := by
        ext u; by_cases hu : u ∈ Icc 0 (h t)
        · rw [indicator_of_mem (show (t, u) ∈ S from ⟨ht, hu⟩), indicator_of_mem hu]
        · rw [indicator_of_notMem (fun hm : (t, u) ∈ S ↦ hu hm.2), indicator_of_notMem hu]
      rw [hslice, lintegral_indicator measurableSet_Icc,
        ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
          Real.continuous_cosh.continuousOn.integrableOn_Icc
          (Filter.Eventually.of_forall fun u ↦ (Real.cosh_pos u).le),
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (hnonneg t ht)]
      congr 1
      simpa [Real.sinh_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := Real.sinh) (f' := Real.cosh) (a := 0) (b := h t)
        (fun x _ ↦ Real.hasDerivAt_sinh x) (Real.continuous_cosh.intervalIntegrable _ _)
    · rw [indicator_of_notMem ht]
      have hzero : (fun u : ℝ ↦ S.indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.cosh p.2)) (t, u)) = fun _ ↦ 0 := by
        ext u; exact indicator_of_notMem (fun hm : (t, u) ∈ S ↦ ht hm.1) _
      rw [hzero]; exact lintegral_zero
  simp_rw [hinner]
  have hsinh_int : IntegrableOn (fun t ↦ Real.sinh (h t)) (Icc a b) volume :=
    (Real.continuous_sinh.comp_continuousOn hcont).integrableOn_Icc
  rw [lintegral_indicator measurableSet_Icc,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hsinh_int
      ((ae_restrict_iff' measurableSet_Icc).mpr <| Filter.Eventually.of_forall fun t ht ↦
        Real.sinh_nonneg_iff.mpr (hnonneg t ht)),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

/-- Real-valued hyperbolic area of a Fermi subgraph:
`volume.real (fermiSubgraph a b h) = ∫ t in a..b, Real.sinh (h t)`. -/
theorem volume_real_fermiSubgraph {a b : ℝ} {h : ℝ → ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn h (Icc a b)) (hnonneg : ∀ t ∈ Icc a b, 0 ≤ h t) :
    volume.real (fermiSubgraph a b h) = ∫ t in a..b, Real.sinh (h t) := by
  rw [Measure.real, volume_fermiSubgraph hab hcont hnonneg]
  exact ENNReal.toReal_ofReal <|
    intervalIntegral.integral_nonneg hab fun t ht ↦ Real.sinh_nonneg_iff.mpr (hnonneg t ht)

/-- The hyperbolic area of a nonnegative Fermi subgraph dominates the Euclidean integral of its
height profile: `∫ t in a..b, h t ≤ volume.real (fermiSubgraph a b h)`. -/
theorem integral_le_volume_real_fermiSubgraph {a b : ℝ} {h : ℝ → ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn h (Icc a b)) (hnonneg : ∀ t ∈ Icc a b, 0 ≤ h t) :
    ∫ t in a..b, h t ≤ volume.real (fermiSubgraph a b h) := by
  rw [volume_real_fermiSubgraph hab hcont hnonneg]
  exact intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable_of_Icc hab)
    ((Real.continuous_sinh.comp_continuousOn hcont).intervalIntegrable_of_Icc hab)
    fun t ht ↦ Real.self_le_sinh_iff.mpr (hnonneg t ht)

/-! ### Geodesic height profiles, strict convexity, and hyperbolic quadrilateral area bounds -/

/-- The Fermi height profile `t ↦ artanh (α * e^t + β * e^(-t))` of a hyperbolic geodesic in the
upper half-plane (`α = 0, β > 0` for a vertical geodesic `Re(z) = β`; `α > 0, β ≥ 0` for a
semicircular geodesic centered at `1 / (2 * α)`). -/
noncomputable def geodesicFermiHeight (α β t : ℝ) : ℝ :=
  Real.artanh (α * Real.exp t + β * Real.exp (-t))

theorem geodesicFermiHeight_def (α β t : ℝ) :
    geodesicFermiHeight α β t = Real.artanh (α * Real.exp t + β * Real.exp (-t)) := rfl

/-- Real part of a point on a geodesic Fermi profile:
`(fermiCoord t (geodesicFermiHeight α β t)).re = α * e^(2 * t) + β`. -/
theorem fermiCoord_geodesicFermiHeight_re {α β t : ℝ}
    (ht : α * Real.exp t + β * Real.exp (-t) ∈ Ioo (-1) 1) :
    (fermiCoord t (geodesicFermiHeight α β t)).re = α * Real.exp (2 * t) + β := by
  rw [fermiCoord_re, geodesicFermiHeight_def, Real.tanh_artanh ht, mul_add,
    show Real.exp t * (α * Real.exp t) = α * Real.exp (2 * t) by rw [two_mul, Real.exp_add]; ring,
    show Real.exp t * (β * Real.exp (-t)) = β by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]]

/-- When `α = 0` and `β > 0`, the curve `t ↦ fermiCoord t (geodesicFermiHeight 0 β t)` lies on the
vertical geodesic `z.re = β`. -/
theorem fermiCoord_geodesicFermiHeight_vertical {β t : ℝ} (hβ : 0 < β)
    (ht : β * Real.exp (-t) < 1) :
    (fermiCoord t (geodesicFermiHeight 0 β t)).re = β := by
  have hmem : 0 * Real.exp t + β * Real.exp (-t) ∈ Ioo (-1) 1 :=
    ⟨by linarith [mul_pos hβ (Real.exp_pos (-t))], by simpa using ht⟩
  simpa using fermiCoord_geodesicFermiHeight_re hmem

/-- When `α > 0` and `β ≥ 0`, the curve `t ↦ fermiCoord t (geodesicFermiHeight α β t)` lies on the
semicircular geodesic `(z.re - c)^2 + z.im^2 = R^2` with center `c = 1 / (2 * α)` and radius
`R = √(c^2 - β / α) > 0` (so `c^2 - R^2 = β / α`). -/
theorem fermiCoord_geodesicFermiHeight_semicircle {α β t : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (ht : α * Real.exp t + β * Real.exp (-t) < 1) :
    0 < (1 / (2 * α)) ^ 2 - β / α ∧
      ((fermiCoord t (geodesicFermiHeight α β t)).re - 1 / (2 * α)) ^ 2 +
        (fermiCoord t (geodesicFermiHeight α β t)).im ^ 2 = (1 / (2 * α)) ^ 2 - β / α := by
  have hpos : 0 < α * Real.exp t + β * Real.exp (-t) := by positivity
  have hre := fermiCoord_geodesicFermiHeight_re ⟨by linarith, ht⟩
  have hsq := fermiCoord_re_sq_add_im_sq t (geodesicFermiHeight α β t)
  constructor
  · have h4ab : 4 * α * β < 1 := by
      have hmul : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [sq_nonneg (α * Real.exp t - β * Real.exp (-t))]
    rw [show (1 / (2 * α)) ^ 2 - β / α = (1 - 4 * α * β) / (4 * α ^ 2) by
      field_simp [hα.ne']; ring]
    exact div_pos (by linarith) (by positivity)
  · calc ((fermiCoord t (geodesicFermiHeight α β t)).re - 1 / (2 * α)) ^ 2 +
            (fermiCoord t (geodesicFermiHeight α β t)).im ^ 2
        = ((fermiCoord t (geodesicFermiHeight α β t)).re ^ 2 +
            (fermiCoord t (geodesicFermiHeight α β t)).im ^ 2) -
            2 * (1 / (2 * α)) * (fermiCoord t (geodesicFermiHeight α β t)).re +
            (1 / (2 * α)) ^ 2 := by ring
      _ = Real.exp (2 * t) - 2 * (1 / (2 * α)) * (α * Real.exp (2 * t) + β) +
            (1 / (2 * α)) ^ 2 := by rw [hsq, hre]
      _ = (1 / (2 * α)) ^ 2 - β / α := by field_simp [hα.ne']; ring

private lemma hasDerivAt_artanh_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt Real.artanh (1 / (1 - x ^ 2)) x := by
  have h1p : 0 < 1 + x := by linarith [hx.1]
  have h1m : 0 < 1 - x := by linarith [hx.2]
  have h1m2 : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hdiv : HasDerivAt (fun y : ℝ ↦ (1 / 2) * Real.log ((1 + y) / (1 - y)))
      (1 / (1 - x ^ 2)) x := by
    have hq : HasDerivAt (fun y : ℝ ↦ (1 + y) / (1 - y))
        ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
      ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) h1m.ne'
    exact ((hq.log (div_pos h1p h1m).ne').const_mul (1 / 2 : ℝ)).congr_deriv
      (by field_simp [h1p.ne', h1m.ne', h1m2]; ring)
  exact hdiv.congr_of_eventuallyEq <|
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
      Real.artanh_eq_half_log (Ioo_subset_Icc_self hy)

private lemma hasDerivAt_expCombo (α β t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ α * Real.exp τ + β * Real.exp (-τ))
      (α * Real.exp t - β * Real.exp (-t)) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ α * Real.exp τ) (α * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul α
  have h2 : HasDerivAt (fun τ : ℝ ↦ β * Real.exp (-τ)) (β * (Real.exp (-t) * -1)) t :=
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_mul β
  exact (h1.add h2).congr_deriv (by ring)

private lemma hasDerivAt_geodesicFermiHeight {α β t : ℝ}
    (ht : α * Real.exp t + β * Real.exp (-t) ∈ Ioo (-1) 1) :
    HasDerivAt (geodesicFermiHeight α β)
      ((α * Real.exp t - β * Real.exp (-t)) /
        (1 - (α * Real.exp t + β * Real.exp (-t)) ^ 2)) t :=
  ((hasDerivAt_artanh_of_mem_Ioo ht).comp t (hasDerivAt_expCombo α β t)).congr_deriv (by ring)

/-- Continuity of `geodesicFermiHeight α β` on any set where `α * e^t + β * e^(-t) ∈ (-1, 1)`. -/
theorem continuousOn_geodesicFermiHeight {α β : ℝ} {s : Set ℝ}
    (hs : ∀ t ∈ s, α * Real.exp t + β * Real.exp (-t) ∈ Ioo (-1) 1) :
    ContinuousOn (geodesicFermiHeight α β) s :=
  fun t ht ↦ (hasDerivAt_geodesicFermiHeight (hs t ht)).continuousAt.continuousWithinAt

/-- Strict convexity of `geodesicFermiHeight α β` on any convex set where
`0 < α * e^t + β * e^(-t) < 1`. -/
theorem strictConvexOn_geodesicFermiHeight {α β : ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, 0 < α * Real.exp t + β * Real.exp (-t) ∧
      α * Real.exp t + β * Real.exp (-t) < 1) :
    StrictConvexOn ℝ s (geodesicFermiHeight α β) := by
  have hmem : ∀ t ∈ s, α * Real.exp t + β * Real.exp (-t) ∈ Ioo (-1) 1 :=
    fun t ht ↦ ⟨by linarith [(hf t ht).1], (hf t ht).2⟩
  refine strictConvexOn_of_deriv2_pos' hs (continuousOn_geodesicFermiHeight hmem) fun t ht ↦ ?_
  set f : ℝ → ℝ := fun τ ↦ α * Real.exp τ + β * Real.exp (-τ)
  set f' : ℝ → ℝ := fun τ ↦ α * Real.exp τ - β * Real.exp (-τ)
  have hf_cont : Continuous f :=
    (continuous_const.mul Real.continuous_exp).add
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
  have hderiv_eq : deriv (geodesicFermiHeight α β) =ᶠ[𝓝 t] fun τ ↦ f' τ / (1 - f τ ^ 2) :=
    Filter.eventually_of_mem ((isOpen_Ioo.preimage hf_cont).mem_nhds (hmem t ht)) fun τ hτ ↦
      (hasDerivAt_geodesicFermiHeight hτ).deriv
  have h1m_pos : 0 < 1 - f t ^ 2 := by nlinarith [(hf t ht).1, (hf t ht).2]
  have hdf' : HasDerivAt f' (f t) t :=
    (((Real.hasDerivAt_exp t).const_mul α).sub
      (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_mul β)).congr_deriv
      (by simp only [f]; ring)
  have hden : HasDerivAt (fun τ ↦ 1 - f τ ^ 2) (-(2 * f t * f' t)) t :=
    (((hasDerivAt_expCombo α β t).pow 2).const_sub 1).congr_deriv (by ring)
  have hd2 : HasDerivAt (deriv (geodesicFermiHeight α β))
      ((f t * (1 - f t ^ 2) + 2 * f t * f' t ^ 2) / (1 - f t ^ 2) ^ 2) t :=
    ((hdf'.div hden h1m_pos.ne').congr_deriv (by ring)).congr_of_eventuallyEq hderiv_eq
  change 0 < deriv (deriv (geodesicFermiHeight α β)) t; rw [hd2.deriv]
  exact div_pos (by nlinarith [mul_pos (hf t ht).1 h1m_pos, sq_nonneg (f' t)])
    (sq_pos_of_pos h1m_pos)

/-- Convexity of `geodesicFermiHeight α β` where `0 < α * e^t + β * e^(-t) < 1`. -/
theorem convexOn_geodesicFermiHeight {α β : ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, 0 < α * Real.exp t + β * Real.exp (-t) ∧
      α * Real.exp t + β * Real.exp (-t) < 1) :
    ConvexOn ℝ s (geodesicFermiHeight α β) :=
  (strictConvexOn_geodesicFermiHeight hs hf).convexOn

/-- Midpoint area lower bound for a convex nonnegative Fermi subgraph:
`2 * δ * h t₀ ≤ volume.real (fermiSubgraph (t₀ - δ) (t₀ + δ) h)`. -/
theorem two_mul_le_volume_real_fermiSubgraph_of_convexOn {t₀ δ : ℝ} {h : ℝ → ℝ} (hδ : 0 ≤ δ)
    (hcont : ContinuousOn h (Icc (t₀ - δ) (t₀ + δ)))
    (hconv : ConvexOn ℝ (Icc (t₀ - δ) (t₀ + δ)) h)
    (hnonneg : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), 0 ≤ h t) :
    2 * δ * h t₀ ≤ volume.real (fermiSubgraph (t₀ - δ) (t₀ + δ) h) := by
  have hab : t₀ - δ ≤ t₀ + δ := by linarith
  have hle_vol := integral_le_volume_real_fermiSubgraph hab hcont hnonneg
  have hrefl : ∫ t in (t₀ - δ)..(t₀ + δ), h (2 * t₀ - t) = ∫ t in (t₀ - δ)..(t₀ + δ), h t := by
    rw [intervalIntegral.integral_comp_sub_left h (2 * t₀)]; congr 1 <;> ring
  have hint_h := hcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hint_r : IntervalIntegrable (fun t ↦ h (2 * t₀ - t)) volume (t₀ - δ) (t₀ + δ) :=
    (hcont.comp (continuous_const.sub continuous_id).continuousOn fun t ht ↦
      ⟨by dsimp; linarith [ht.2], by dsimp; linarith [ht.1]⟩).intervalIntegrable_of_Icc hab
  have hmid : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), 2 * h t₀ ≤ h t + h (2 * t₀ - t) := fun t ht ↦ by
    have ht' : 2 * t₀ - t ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcv := hconv.2 ht ht' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [show (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • (2 * t₀ - t) = t₀ by
      simp only [smul_eq_mul]; ring] at hcv
    simp only [smul_eq_mul] at hcv; linarith
  have hint_le := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (hint_h.add hint_r) hmid
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add hint_h hint_r, hrefl] at hint_le; linarith

/-- Hyperbolic quadrilateral area lower bound: for a geodesic top edge `geodesicFermiHeight α β`
remaining strictly in `(0, 1)` on `[t₀ - δ, t₀ + δ]`, the hyperbolic area of the Fermi
quadrilateral is at least `2 * δ * geodesicFermiHeight α β t₀`. -/
theorem two_mul_le_volume_real_fermiSubgraph_geodesic {α β t₀ δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      0 < α * Real.exp t + β * Real.exp (-t) ∧ α * Real.exp t + β * Real.exp (-t) < 1) :
    2 * δ * geodesicFermiHeight α β t₀ ≤
      volume.real (fermiSubgraph (t₀ - δ) (t₀ + δ) (geodesicFermiHeight α β)) :=
  two_mul_le_volume_real_fermiSubgraph_of_convexOn hδ
    (continuousOn_geodesicFermiHeight fun t ht ↦ ⟨by linarith [(hf t ht).1], (hf t ht).2⟩)
    (convexOn_geodesicFermiHeight (convex_Icc _ _) hf)
    fun t ht ↦ Real.artanh_nonneg (hf t ht).1.le

/-- Curvature-`-k^2` rescaled hyperbolic quadrilateral area lower bound: under metric scaling by
`1 / k` (`k > 0`), the rescaled base half-width `δ` and rescaled midpoint height
`(1 / k) * geodesicFermiHeight α β (k * t₀)` satisfy
`2 * δ * ((1 / k) * geodesicFermiHeight α β (k * t₀)) ≤ k⁻¹ ^ 2 * area`. -/
theorem two_mul_le_rescaled_fermiSubgraph_geodesic {k α β t₀ δ : ℝ} (hk : 0 < k) (hδ : 0 ≤ δ)
    (hf : ∀ t ∈ Icc (k * t₀ - k * δ) (k * t₀ + k * δ),
      0 < α * Real.exp t + β * Real.exp (-t) ∧ α * Real.exp t + β * Real.exp (-t) < 1) :
    2 * δ * ((1 / k) * geodesicFermiHeight α β (k * t₀)) ≤
      k⁻¹ ^ 2 * volume.real (fermiSubgraph (k * t₀ - k * δ) (k * t₀ + k * δ)
        (geodesicFermiHeight α β)) := by
  have hmul := mul_le_mul_of_nonneg_left
    (two_mul_le_volume_real_fermiSubgraph_geodesic (mul_nonneg hk.le hδ) hf) (sq_nonneg k⁻¹)
  rwa [show k⁻¹ ^ 2 * (2 * (k * δ) * geodesicFermiHeight α β (k * t₀)) =
    2 * δ * ((1 / k) * geodesicFermiHeight α β (k * t₀)) by field_simp [hk.ne']] at hmul

/-! ### Concrete witnesses and sharpness counterexample -/

/-- Exact hyperbolic area of a constant-height Fermi rectangle over `[0, 1]`. -/
theorem volume_real_fermiSubgraph_const {c : ℝ} (hc : 0 ≤ c) :
    volume.real (fermiSubgraph 0 1 (fun _ ↦ c)) = Real.sinh c := by
  rw [volume_real_fermiSubgraph (by norm_num) continuousOn_const fun _ _ ↦ hc]; simp

/-- Nontrivial geodesic quadrilateral witness for the vertical geodesic `α = 0, β = 1 / 4` over
`[-1 / 2, 1 / 2]`. -/
theorem fermiSubgraph_geodesic_witness :
    0 < geodesicFermiHeight 0 (1 / 4) 0 ∧
      2 * (1 / 2) * geodesicFermiHeight 0 (1 / 4) 0 ≤
        volume.real (fermiSubgraph (-1 / 2) (1 / 2) (geodesicFermiHeight 0 (1 / 4))) := by
  refine ⟨by rw [geodesicFermiHeight_def]; exact Real.artanh_pos (by norm_num), ?_⟩
  have hf : ∀ t ∈ Icc ((0 : ℝ) - 1 / 2) ((0 : ℝ) + 1 / 2),
      0 < (0 : ℝ) * Real.exp t + (1 / 4) * Real.exp (-t) ∧
        (0 : ℝ) * Real.exp t + (1 / 4) * Real.exp (-t) < 1 := fun t ht ↦ ⟨by positivity, by
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [← inv_inv (Real.exp (1 / 2 : ℝ)), ← Real.exp_neg]
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))] : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)))
    linarith [Real.exp_le_exp.mpr (by linarith [ht.1] : -t ≤ 1 / 2)]⟩
  have h := two_mul_le_volume_real_fermiSubgraph_geodesic (α := 0) (β := 1 / 4) (t₀ := 0)
    (δ := 1 / 2) (by norm_num) hf
  rwa [zero_sub, zero_add, ← neg_div] at h

/-- Sharpness counterexample showing convexity is essential: for `h(t) = (1 / 4) * (1 - t ^ 2)` on
`[-1, 1]`, the hyperbolic area of the Fermi subgraph is strictly smaller than `2 * 1 * h 0`. -/
theorem fermiSubgraph_nonconvex_counterexample :
    volume.real (fermiSubgraph (-1) 1 (fun t ↦ (1 / 4 : ℝ) * (1 - t ^ 2))) <
      2 * 1 * ((1 / 4 : ℝ) * (1 - (0 : ℝ) ^ 2)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 / 4 : ℝ) * (1 - t ^ 2)) (Icc (-1) 1) :=
    (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).continuousOn
  have hnn : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ (1 / 4 : ℝ) * (1 - t ^ 2) := fun t ht ↦ by
    nlinarith [ht.1, ht.2]
  rw [volume_real_fermiSubgraph (by norm_num) hcont hnn]
  have hsinh_le : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 4 → Real.sinh x ≤ (4 / 3) * x := fun x hx0 hx1 ↦ by
    have h1mx : 0 < 1 - x := by linarith
    have hexp : Real.exp x ≤ (1 - x)⁻¹ := by
      rw [← inv_inv (Real.exp x), ← Real.exp_neg]
      exact inv_anti₀ h1mx (by linarith [Real.add_one_le_exp (-x)])
    have hdiv : (1 - (1 - x) ^ 2) / (1 - x) ≤ (8 / 3) * x := (div_le_iff₀ h1mx).mpr (by nlinarith)
    have hrew : (1 - (1 - x) ^ 2) / (1 - x) = (1 - x)⁻¹ - (1 - x) := by field_simp [h1mx.ne']
    rw [Real.sinh_eq]; linarith [Real.add_one_le_exp (-x)]
  have hmono : ∫ t in (-1 : ℝ)..1, Real.sinh ((1 / 4 : ℝ) * (1 - t ^ 2)) ≤
      ∫ t in (-1 : ℝ)..1, ((1 / 3 : ℝ) * (1 - t ^ 2)) :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((Real.continuous_sinh.comp_continuousOn hcont).intervalIntegrable_of_Icc (by norm_num))
      ((continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).intervalIntegrable _ _)
      fun t ht ↦ by linarith [hsinh_le _ (hnn t ht) (by nlinarith [sq_nonneg t])]
  have heval : ∫ t in (-1 : ℝ)..1, ((1 / 3 : ℝ) * (1 - t ^ 2)) = 4 / 9 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ (1 / 3 : ℝ) * (t - t ^ 3 / 3))
      (f' := fun t : ℝ ↦ (1 / 3 : ℝ) * (1 - t ^ 2)) (a := -1) (b := 1)
      (fun x _ ↦ (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).const_mul
        (1 / 3 : ℝ)).congr_deriv (by norm_num))
      ((continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).intervalIntegrable _ _)]
    norm_num
  linarith [hmono, heval]

end UpperHalfPlane
