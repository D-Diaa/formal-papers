module

public import PaperLib.Geometry.Hyperbolic.Horoconvex
public import PaperLib.Geometry.HyperbolicPolyhedra.Horosphere

/-!
# Horospherical Support Functions, h-Convex Bodies, and the Horospherical Tensor

Coordinate-free theory of horospherical support functions, horospherically convex (`h`-convex)
sets and bodies, parallel sets of horoballs, and the algebraic horospherical tensor on
`TauCeti.hyperboloid E` over an arbitrary real inner product space `E`, together with the
homeomorphism `hyperboloidHomeomorph : HyperboloidSpace E ≃ₜ hyperboloid E` and bridge lemmas
connecting `Hyperboloid.IsHConvex` and `HyperboloidSpace.IsHConvex`.

## Main declarations

- `TauCeti.Hyperboloid.continuous_toHyperboloid`, `TauCeti.Hyperboloid.continuous_ofHyperboloid`,
  `TauCeti.Hyperboloid.hyperboloidHomeomorph`,
  `TauCeti.Hyperboloid.isCompact_preimage_toHyperboloid`: homeomorphism between
  `HyperboloidSpace E` and `hyperboloid E`, and compactness of preimages.
- `TauCeti.Hyperboloid.lightVec`, `TauCeti.Hyperboloid.lightVec_mem_positiveLightCone`,
  `TauCeti.Hyperboloid.horoSupportKernel`, `TauCeti.Hyperboloid.horoSupportKernelExt`,
  `TauCeti.Hyperboloid.log_horoSupportKernel_eq_busemann`,
  `TauCeti.Hyperboloid.convexOn_horoSupportKernelExt`,
  `TauCeti.Hyperboloid.hasFDerivAt_horoSupportKernelExt`,
  `TauCeti.Hyperboloid.eq_of_horoSupportKernelExt_grad_eq`: unit-time light-cone vectors `(1, e)`,
  horospherical support kernels $f_\xi(e) = -\langle \xi, (1, e)\rangle_{\mathrm{L}}$, Busemann
  bridge, convex $1$-homogeneous extensions, Fréchet derivatives away from $0$, and gradient point
  recovery.
- `TauCeti.Hyperboloid.horoExpSupport`, `TauCeti.Hyperboloid.horoSupport`,
  `TauCeti.Hyperboloid.horoExpSupportExt`, `TauCeti.Hyperboloid.convexOn_horoExpSupportExt`,
  `TauCeti.Hyperboloid.horoExpSupport_closedBall`: exponential and logarithmic support functions,
  convexity of the $1$-homogeneous extension, and constant support of closed geodesic balls.
- `TauCeti.Hyperboloid.horoballDir`, `TauCeti.Hyperboloid.preimage_horoballDir`,
  `TauCeti.Hyperboloid.IsHConvex`, `TauCeti.Hyperboloid.isHConvex_iff_preimage`,
  `TauCeti.Hyperboloid.IsHConvexBody`, `TauCeti.Hyperboloid.horoDualSet`,
  `TauCeti.Hyperboloid.IsHConvex.eq_horoDualSet_horoExpSupport`,
  `TauCeti.Hyperboloid.cthickening_horoball_eq`, `TauCeti.Hyperboloid.innerParallel`,
  `TauCeti.Hyperboloid.innerParallel_horoball_eq`,
  `TauCeti.Hyperboloid.innerParallel_biInter_horoball`: `h`-convex sets and bodies, horospherical
  polarity, concentric thickening of horoballs, and inner parallels of horoball intersections.
- `TauCeti.Hyperboloid.horoTensorScalar`, `TauCeti.Hyperboloid.horoTensorAt`,
  `TauCeti.Hyperboloid.horoTensorScalar_convex_comb`,
  `TauCeti.Hyperboloid.horoTensorAt_convex_comb`,
  `TauCeti.Hyperboloid.horoTensorScalar_single_point_eq_zero`,
  `TauCeti.Hyperboloid.isHConvexBody_closedBall_one_witness`,
  `TauCeti.Hyperboloid.not_isHConvex_pair_witness`: algebraic horospherical tensor, exact concavity
  identity, single-point vanishing, and positive/negative witnesses.
-/

public section
open PaperLib.Geometry.Hyperbolic
open Set
open scoped InnerProductSpace Matrix

namespace TauCeti.Hyperboloid

/-! ### Ambient sheet homeomorphism of `HyperboloidSpace` -/

section HyperboloidTopology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Continuity of `HyperboloidSpace.toHyperboloid` from the intrinsic hyperbolic metric to the
subspace topology on `hyperboloid E`. -/
@[fun_prop] theorem continuous_toHyperboloid :
    Continuous (HyperboloidSpace.toHyperboloid (E := E)) := by
  rw [continuous_induced_rng]; refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  rw [ContinuousAt, Prod.tendsto_iff, Metric.tendsto_nhds, Metric.tendsto_nhds]
  have hcosh : Filter.Tendsto (fun q : HyperboloidSpace E ↦ Real.cosh (dist p q))
      (nhds p) (nhds 1) := by
    have hc : ContinuousAt (fun q : HyperboloidSpace E ↦ Real.cosh (dist p q)) p :=
      (Real.continuous_cosh.comp (continuous_const.dist continuous_id)).continuousAt
    simpa only [ContinuousAt, dist_self, Real.cosh_zero] using hc
  have hsinh : Filter.Tendsto (fun q : HyperboloidSpace E ↦ Real.sinh (dist p q))
      (nhds p) (nhds 0) := by
    have hs : ContinuousAt (fun q : HyperboloidSpace E ↦ Real.sinh (dist p q)) p :=
      (Real.continuous_sinh.comp (continuous_const.dist continuous_id)).continuousAt
    simpa only [ContinuousAt, dist_self, Real.sinh_zero] using hs
  have ht : Filter.Tendsto (fun q : HyperboloidSpace E ↦
      |(q.toHyperboloid : ℝ × E).1 - (p.toHyperboloid : ℝ × E).1|) (nhds p) (nhds 0) := by
    let o : HyperboloidSpace E := HyperboloidSpace.origin
    refine squeeze_zero (g := fun q : HyperboloidSpace E ↦
        (p.toHyperboloid : ℝ × E).1 * (Real.cosh (dist p q) - 1) +
          Real.sinh (dist o p) * Real.sinh (dist p q))
      (fun _ ↦ abs_nonneg _) (fun q ↦ ?_) ?_
    · have hq_le : (q.toHyperboloid : ℝ × E).1 ≤ Real.cosh (dist o p + dist p q) :=
        HyperboloidSpace.cosh_dist_origin_left q ▸ Real.cosh_le_cosh.mpr (by
          rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
          exact dist_triangle o p q)
      have hq_ge : Real.cosh (dist o p - dist p q) ≤ (q.toHyperboloid : ℝ × E).1 :=
        HyperboloidSpace.cosh_dist_origin_left q ▸ Real.cosh_le_cosh.mpr (by
          rw [abs_of_nonneg dist_nonneg]; exact abs_le.mpr
            ⟨by linarith [dist_triangle p o q, dist_comm p o],
             by linarith [dist_triangle o q p, dist_comm q p]⟩)
      rw [Real.cosh_add, HyperboloidSpace.cosh_dist_origin_left] at hq_le
      rw [Real.cosh_sub, HyperboloidSpace.cosh_dist_origin_left] at hq_ge
      have hso := Real.sinh_nonneg_iff.mpr (dist_nonneg (x := o) (y := p))
      have hsq := Real.sinh_nonneg_iff.mpr (dist_nonneg (x := p) (y := q))
      exact abs_le.mpr ⟨by nlinarith [Real.one_le_cosh (dist p q), p.time_pos],
        by nlinarith [Real.one_le_cosh (dist p q), p.time_pos]⟩
    · simpa using (((hcosh.sub_const 1).const_mul (p.toHyperboloid : ℝ × E).1).add
        (hsinh.const_mul (Real.sinh (dist o p))))
  refine ⟨fun ε hε ↦ (tendsto_order.mp ht).2 ε hε, fun ε hε ↦ ?_⟩
  have hsq : Filter.Tendsto (fun q : HyperboloidSpace E ↦
      ‖(q.toHyperboloid : ℝ × E).2 - (p.toHyperboloid : ℝ × E).2‖ ^ 2) (nhds p) (nhds 0) := by
    have hId : (fun q : HyperboloidSpace E ↦
        ‖(q.toHyperboloid : ℝ × E).2 - (p.toHyperboloid : ℝ × E).2‖ ^ 2) = fun q ↦
        |(q.toHyperboloid : ℝ × E).1 - (p.toHyperboloid : ℝ × E).1| ^ 2 +
          2 * (Real.cosh (dist p q) - 1) := funext fun q ↦ by
      have hcd := HyperboloidSpace.cosh_dist p q
      rw [lorentzForm_apply, real_inner_comm] at hcd; rw [norm_sub_sq_real, sq_abs]
      linarith [p.time_sq, q.time_sq]
    rw [hId]; simpa using (ht.pow 2).add ((hcosh.sub_const 1).const_mul 2)
  filter_upwards [(tendsto_order.mp hsq).2 (ε ^ 2) (sq_pos_of_pos hε)] with q hq
  rw [Function.comp_apply, Function.comp_apply, dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hq

/-- Continuity of `HyperboloidSpace.ofHyperboloid` from the subspace topology on `hyperboloid E` to
the intrinsic hyperbolic metric on `HyperboloidSpace E`. -/
@[fun_prop] theorem continuous_ofHyperboloid :
    Continuous (HyperboloidSpace.ofHyperboloid (E := E)) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hη : 0 < Real.cosh ε - 1 := by
    have h := Real.cosh_lt_cosh.mpr (show |0| < |ε| by simpa [abs_of_pos hε])
    rw [Real.cosh_zero] at h; linarith
  have hcont : ContinuousAt (fun q : hyperboloid E ↦ -lorentzForm (p : ℝ × E) q) p := by
    rw [show (fun q : hyperboloid E ↦ -lorentzForm (p : ℝ × E) q) = fun q : hyperboloid E ↦
        (p : ℝ × E).1 * (q : ℝ × E).1 - ⟪(p : ℝ × E).2, (q : ℝ × E).2⟫_ℝ from
      funext fun q ↦ by rw [lorentzForm_apply]; ring]
    exact ((continuous_const.mul (continuous_fst.comp continuous_subtype_val)).sub
      (continuous_const.inner (continuous_snd.comp continuous_subtype_val))).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (Real.cosh ε - 1) hη
  refine ⟨δ, hδ, fun {q} hq ↦ ?_⟩
  have hlt := hball hq; rw [lorentzForm_self_eq_neg_one, neg_neg, Real.dist_eq] at hlt
  have habs := Real.cosh_lt_cosh.mp (show Real.cosh (dist (HyperboloidSpace.ofHyperboloid q)
      (HyperboloidSpace.ofHyperboloid p)) < Real.cosh ε by
    rw [dist_comm, HyperboloidSpace.cosh_dist, HyperboloidSpace.toHyperboloid_ofHyperboloid,
      HyperboloidSpace.toHyperboloid_ofHyperboloid]; linarith [(abs_lt.mp hlt).2])
  rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hε.le] at habs

/-- The canonical homeomorphism between `HyperboloidSpace E` and `hyperboloid E`. -/
def hyperboloidHomeomorph : HyperboloidSpace E ≃ₜ hyperboloid E :=
  ⟨HyperboloidSpace.toHyperboloid, continuous_toHyperboloid, continuous_ofHyperboloid⟩

theorem hyperboloidHomeomorph_def :
    (hyperboloidHomeomorph (E := E)).toEquiv = HyperboloidSpace.toHyperboloid := by rfl

@[simp, grind =] theorem hyperboloidHomeomorph_apply (p : HyperboloidSpace E) :
    hyperboloidHomeomorph p = p.toHyperboloid := by rfl

@[simp, grind =] theorem hyperboloidHomeomorph_symm_apply (p : hyperboloid E) :
    hyperboloidHomeomorph.symm p = HyperboloidSpace.ofHyperboloid p := by rfl

/-- The preimage of a compact subset of `hyperboloid E` under `HyperboloidSpace.toHyperboloid` is
compact in `HyperboloidSpace E`. -/
theorem isCompact_preimage_toHyperboloid {Ω : Set (hyperboloid E)} (hΩ : IsCompact Ω) :
    IsCompact (HyperboloidSpace.toHyperboloid ⁻¹' Ω) :=
  hyperboloidHomeomorph.isCompact_preimage.mpr hΩ
end HyperboloidTopology

/-! ### Ideal light-cone vectors and horospherical support kernels -/

section LightVecBase
variable {E : Type*}
/-- The ideal light-cone vector `(1, e)` in `ℝ × E` associated with a direction `e : E`. -/
def lightVec (e : E) : ℝ × E := (1, e)

lemma lightVec_def (e : E) : lightVec e = (1, e) := by rfl

@[simp, grind =] lemma fst_lightVec (e : E) : (lightVec e).1 = 1 := by rfl

@[simp, grind =] lemma snd_lightVec (e : E) : (lightVec e).2 = e := by rfl
end LightVecBase

section LightVecNorm
variable {E : Type*} [NormedAddCommGroup E]
/-- For any unit vector `e : E`, `lightVec e` lies on `positiveLightCone E`. -/
theorem lightVec_mem_positiveLightCone {e : E} (he : ‖e‖ = 1) :
    lightVec e ∈ positiveLightCone E := by
  rw [mem_positiveLightCone, fst_lightVec, minkowskiNormSq_def, fst_lightVec, snd_lightVec, he]
  exact ⟨zero_lt_one, by norm_num⟩
end LightVecNorm

section SupportKernel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- The horospherical exponential support kernel `f_ξ(e) = -lorentzForm ξ (lightVec e)` of a point
`ξ : hyperboloid E` in direction `e : E`. -/
noncomputable def horoSupportKernel (ξ : hyperboloid E) (e : E) : ℝ :=
  -lorentzForm (ξ : ℝ × E) (lightVec e)

lemma horoSupportKernel_def (ξ : hyperboloid E) (e : E) :
    horoSupportKernel ξ e = -lorentzForm (ξ : ℝ × E) (lightVec e) := by rfl

/-- Coordinate formula `horoSupportKernel ξ e = ξ.1 - ⟪ξ.2, e⟫_ℝ`. -/
theorem horoSupportKernel_eq (ξ : hyperboloid E) (e : E) :
    horoSupportKernel ξ e = (ξ : ℝ × E).1 - ⟪(ξ : ℝ × E).2, e⟫_ℝ := by
  rw [horoSupportKernel_def, lorentzForm_apply, fst_lightVec, snd_lightVec, mul_one, neg_sub]

/-- For unit `e : E`, `horoSupportKernel ξ e` is strictly positive. -/
theorem horoSupportKernel_pos (ξ : hyperboloid E) {e : E} (he : ‖e‖ = 1) :
    0 < horoSupportKernel ξ e := by
  rw [horoSupportKernel_def, neg_pos]
  exact lorentzForm_lt_zero_of_mem_positiveLightCone ξ (lightVec_mem_positiveLightCone he)

/-- At the hyperboloid origin `(1, 0)`, `horoSupportKernel` is identically `1`. -/
@[simp, grind =] theorem horoSupportKernel_origin (e : E) :
    horoSupportKernel (HyperboloidSpace.origin (E := E)).toHyperboloid e = 1 := by
  rw [horoSupportKernel_eq, HyperboloidSpace.fst_origin, HyperboloidSpace.snd_origin,
    inner_zero_left, sub_zero]

/-- The logarithm of `horoSupportKernel ξ e` equals `sdistPointHorosphere ξ (lightVec e)`. -/
theorem log_horoSupportKernel_eq_sdistPointHorosphere (ξ : hyperboloid E) (e : E) :
    Real.log (horoSupportKernel ξ e) = sdistPointHorosphere ξ (lightVec e) := by
  rw [horoSupportKernel_def, sdistPointHorosphere_def]

/-- Bridge with `HyperboloidSpace.busemann`: for unit `e : E`,
`Real.log (horoSupportKernel p.toHyperboloid e) = HyperboloidSpace.busemann e p`. -/
theorem log_horoSupportKernel_eq_busemann {e : E} (he : ‖e‖ = 1) (p : HyperboloidSpace E) :
    Real.log (horoSupportKernel p.toHyperboloid e) = HyperboloidSpace.busemann e p := by
  rw [horoSupportKernel_eq, ← HyperboloidSpace.exp_busemann he p, Real.log_exp]

@[fun_prop] theorem continuous_horoSupportKernel_left (e : E) :
    Continuous (fun ξ : hyperboloid E ↦ horoSupportKernel ξ e) := by
  rw [show (fun ξ : hyperboloid E ↦ horoSupportKernel ξ e) =
      fun ξ : hyperboloid E ↦ (ξ : ℝ × E).1 - ⟪(ξ : ℝ × E).2, e⟫_ℝ from
    funext fun ξ ↦ horoSupportKernel_eq ξ e]
  exact (continuous_fst.comp continuous_subtype_val).sub
    ((continuous_snd.comp continuous_subtype_val).inner continuous_const)

/-- The `1`-homogeneous extension `x ↦ ξ.1 * ‖x‖ - ⟪ξ.2, x⟫_ℝ` of `horoSupportKernel ξ`. -/
noncomputable def horoSupportKernelExt (ξ : hyperboloid E) (x : E) : ℝ :=
  (ξ : ℝ × E).1 * ‖x‖ - ⟪(ξ : ℝ × E).2, x⟫_ℝ

lemma horoSupportKernelExt_def (ξ : hyperboloid E) (x : E) :
    horoSupportKernelExt ξ x = (ξ : ℝ × E).1 * ‖x‖ - ⟪(ξ : ℝ × E).2, x⟫_ℝ := by rfl

@[simp, grind =] theorem horoSupportKernelExt_zero (ξ : hyperboloid E) :
    horoSupportKernelExt ξ 0 = 0 := by simp [horoSupportKernelExt_def]

/-- On unit vectors `‖e‖ = 1`, `horoSupportKernelExt ξ e` equals `horoSupportKernel ξ e`. -/
theorem horoSupportKernelExt_of_norm_eq_one (ξ : hyperboloid E) {e : E} (he : ‖e‖ = 1) :
    horoSupportKernelExt ξ e = horoSupportKernel ξ e := by
  rw [horoSupportKernelExt_def, horoSupportKernel_eq, he, mul_one]

/-- Positive `1`-homogeneity of `horoSupportKernelExt ξ`. -/
theorem horoSupportKernelExt_smul_of_nonneg (ξ : hyperboloid E) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    horoSupportKernelExt ξ (c • x) = c * horoSupportKernelExt ξ x := by
  rw [horoSupportKernelExt_def, horoSupportKernelExt_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc, real_inner_smul_right]; ring

/-- `horoSupportKernelExt ξ x` is nonnegative for every `x : E`. -/
theorem horoSupportKernelExt_nonneg (ξ : hyperboloid E) (x : E) :
    0 ≤ horoSupportKernelExt ξ x := by
  have hfc := (TauCeti.mem_futureCone.mp (hyperboloid_subset_futureCone ξ.2)).le
  rw [horoSupportKernelExt_def]; nlinarith [real_inner_le_norm (ξ : ℝ × E).2 x, norm_nonneg x]

/-- `horoSupportKernelExt ξ x` is strictly positive for every nonzero `x : E`. -/
theorem horoSupportKernelExt_pos (ξ : hyperboloid E) {x : E} (hx : x ≠ 0) :
    0 < horoSupportKernelExt ξ x := by
  have hfc := TauCeti.mem_futureCone.mp (hyperboloid_subset_futureCone ξ.2)
  rw [horoSupportKernelExt_def]
  nlinarith [real_inner_le_norm (ξ : ℝ × E).2 x, norm_pos_iff.mpr hx]

@[fun_prop] theorem continuous_horoSupportKernelExt_left (x : E) :
    Continuous (fun ξ : hyperboloid E ↦ horoSupportKernelExt ξ x) := by
  rw [show (fun ξ : hyperboloid E ↦ horoSupportKernelExt ξ x) =
      fun ξ : hyperboloid E ↦ (ξ : ℝ × E).1 * ‖x‖ - ⟪(ξ : ℝ × E).2, x⟫_ℝ from
    funext fun ξ ↦ horoSupportKernelExt_def ξ x]
  exact ((continuous_fst.comp continuous_subtype_val).mul continuous_const).sub
    ((continuous_snd.comp continuous_subtype_val).inner continuous_const)

/-- The `1`-homogeneous support kernel `horoSupportKernelExt ξ` is convex on all of `E`. -/
theorem convexOn_horoSupportKernelExt (ξ : hyperboloid E) :
    ConvexOn ℝ Set.univ (horoSupportKernelExt ξ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [horoSupportKernelExt_def, smul_eq_mul, inner_add_right, real_inner_smul_right]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
        abs_of_nonneg hb])
  nlinarith [time_pos ξ]

/-- Fréchet derivative of `horoSupportKernelExt ξ` at any nonzero `x : E`:
`v ↦ ⟪((ξ.1 / ‖x‖) • x - ξ.2), v⟫_ℝ`. -/
theorem hasFDerivAt_horoSupportKernelExt (ξ : hyperboloid E) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (horoSupportKernelExt ξ)
      (innerSL ℝ (((ξ : ℝ × E).1 / ‖x‖) • x - (ξ : ℝ × E).2)) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsqrt := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hnx.ne')
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y‖) ((‖x‖⁻¹) • innerSL ℝ x) x := by
    rw [show (fun y : E ↦ √(‖y‖ ^ 2)) = (fun y : E ↦ ‖y‖) from
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y)] at hsqrt
    refine hsqrt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Real.sqrt_sq hnx.le]
    field_simp [hnx.ne']
  rw [show horoSupportKernelExt ξ = fun y : E ↦ (ξ : ℝ × E).1 * ‖y‖ - ⟪(ξ : ℝ × E).2, y⟫_ℝ from
    funext (horoSupportKernelExt_def ξ)]
  refine ((hnorm.const_mul (ξ : ℝ × E).1).sub (innerSL ℝ (ξ : ℝ × E).2).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sub_apply, smul_apply, innerSL_apply_apply, inner_sub_left,
    real_inner_smul_left, smul_eq_mul, div_eq_mul_inv]; ring

/-- Point recovery from the ambient gradient of `horoSupportKernelExt` at a unit vector `e`:
if `ξ₁.1 • e - ξ₁.2 = ξ₂.1 • e - ξ₂.2`, then `ξ₁ = ξ₂`. -/
theorem eq_of_horoSupportKernelExt_grad_eq {e : E} (he : ‖e‖ = 1) {ξ₁ ξ₂ : hyperboloid E}
    (h : (ξ₁ : ℝ × E).1 • e - (ξ₁ : ℝ × E).2 = (ξ₂ : ℝ × E).1 • e - (ξ₂ : ℝ × E).2) :
    ξ₁ = ξ₂ := by
  have hinner : ∀ ξ : hyperboloid E,
      ⟪(ξ : ℝ × E).1 • e - (ξ : ℝ × E).2, e⟫_ℝ = horoSupportKernel ξ e := fun ξ ↦ by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
      horoSupportKernel_eq]
  have hf_eq : horoSupportKernel ξ₁ e = horoSupportKernel ξ₂ e := by
    rw [← hinner ξ₁, ← hinner ξ₂, h]
  have hnorm_sq : ∀ ξ : hyperboloid E,
      ‖(ξ : ℝ × E).1 • e - (ξ : ℝ × E).2‖ ^ 2 + 1 =
        2 * (ξ : ℝ × E).1 * horoSupportKernel ξ e := fun ξ ↦ by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (time_pos ξ), he, mul_one,
      real_inner_smul_left, horoSupportKernel_eq, real_inner_comm e (ξ : ℝ × E).2]
    nlinarith [time_sq ξ]
  have h2 : 2 * (ξ₁ : ℝ × E).1 * horoSupportKernel ξ₁ e =
      2 * (ξ₂ : ℝ × E).1 * horoSupportKernel ξ₂ e := by rw [← hnorm_sq ξ₁, ← hnorm_sq ξ₂, h]
  have ht_eq : (ξ₁ : ℝ × E).1 = (ξ₂ : ℝ × E).1 := by
    rw [hf_eq] at h2
    exact mul_right_cancel₀
      (mul_ne_zero two_ne_zero (horoSupportKernel_pos ξ₂ he).ne') (by linarith)
  have hx_eq : (ξ₁ : ℝ × E).2 = (ξ₂ : ℝ × E).2 := by
    rw [ht_eq] at h
    exact neg_injective (add_left_cancel (a := (ξ₂ : ℝ × E).1 • e)
      (by simpa only [sub_eq_add_neg] using h))
  exact Subtype.ext (Prod.ext ht_eq hx_eq)
end SupportKernel

/-! ### Horospherical support functions of subsets of the hyperboloid -/

section SupportFunction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- The horospherical exponential support function `sSup {horoSupportKernel ξ e | ξ ∈ Ω}`
of a subset `Ω : Set (hyperboloid E)` in direction `e : E`. -/
noncomputable def horoExpSupport (Ω : Set (hyperboloid E)) (e : E) : ℝ :=
  sSup ((fun ξ ↦ horoSupportKernel ξ e) '' Ω)

lemma horoExpSupport_def (Ω : Set (hyperboloid E)) (e : E) :
    horoExpSupport Ω e = sSup ((fun ξ ↦ horoSupportKernel ξ e) '' Ω) := by rfl

/-- The horospherical logarithmic support function `u_Ω(e) = log (horoExpSupport Ω e)` of `Ω`. -/
noncomputable def horoSupport (Ω : Set (hyperboloid E)) (e : E) : ℝ :=
  Real.log (horoExpSupport Ω e)

lemma horoSupport_def (Ω : Set (hyperboloid E)) (e : E) :
    horoSupport Ω e = Real.log (horoExpSupport Ω e) := by rfl

/-- The `1`-homogeneous extension `x ↦ sSup {horoSupportKernelExt ξ x | ξ ∈ Ω}` of
`horoExpSupport Ω` to `E`. -/
noncomputable def horoExpSupportExt (Ω : Set (hyperboloid E)) (x : E) : ℝ :=
  sSup ((fun ξ ↦ horoSupportKernelExt ξ x) '' Ω)

lemma horoExpSupportExt_def (Ω : Set (hyperboloid E)) (x : E) :
    horoExpSupportExt Ω x = sSup ((fun ξ ↦ horoSupportKernelExt ξ x) '' Ω) := by rfl

private lemma bddAbove_horoSupportKernel_image {Ω : Set (hyperboloid E)} (hΩ : IsCompact Ω)
    (e : E) : BddAbove ((fun ξ ↦ horoSupportKernel ξ e) '' Ω) :=
  (hΩ.image (continuous_horoSupportKernel_left e)).bddAbove

private lemma bddAbove_horoSupportKernelExt_image {Ω : Set (hyperboloid E)} (hΩ : IsCompact Ω)
    (x : E) : BddAbove ((fun ξ ↦ horoSupportKernelExt ξ x) '' Ω) :=
  (hΩ.image (continuous_horoSupportKernelExt_left x)).bddAbove

private lemma mem_closedBall_origin_iff {r : ℝ} (hr : 0 ≤ r) (ξ : hyperboloid E) :
    HyperboloidSpace.ofHyperboloid ξ ∈
      Metric.closedBall (HyperboloidSpace.origin (E := E)) r ↔ (ξ : ℝ × E).1 ≤ Real.cosh r := by
  have hcosh_eq : Real.cosh (dist (HyperboloidSpace.origin (E := E))
      (HyperboloidSpace.ofHyperboloid ξ)) = (ξ : ℝ × E).1 := by
    rw [HyperboloidSpace.cosh_dist_origin_left, HyperboloidSpace.val_toHyperboloid_ofHyperboloid]
  rw [Metric.mem_closedBall, dist_comm]
  refine ⟨fun h ↦ hcosh_eq ▸
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hr]; exact h),
    fun h ↦ ?_⟩
  have habs := Real.cosh_le_cosh.mp (hcosh_eq.symm ▸ h)
  rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hr] at habs

omit [InnerProductSpace ℝ E] in
private lemma norm_snd_le_sinh_of_fst_le_cosh {r : ℝ} (hr : 0 ≤ r) {ξ : hyperboloid E}
    (ht : (ξ : ℝ × E).1 ≤ Real.cosh r) : ‖(ξ : ℝ × E).2‖ ≤ Real.sinh r :=
  (sq_le_sq₀ (norm_nonneg _) (Real.sinh_nonneg_iff.mpr hr)).mp (by
    have := pow_le_pow_left₀ (time_pos ξ).le ht 2; linarith [time_sq ξ, Real.cosh_sq_sub_sinh_sq r])

private lemma horoSupportKernel_le_exp_of_mem_closedBall {r : ℝ} (hr : 0 ≤ r) {e : E}
    (he : ‖e‖ = 1) {ξ : hyperboloid E}
    (hξ : HyperboloidSpace.ofHyperboloid ξ ∈
      Metric.closedBall (HyperboloidSpace.origin (E := E)) r) :
    horoSupportKernel ξ e ≤ Real.exp r := by
  have hnorm := norm_snd_le_sinh_of_fst_le_cosh hr ((mem_closedBall_origin_iff hr ξ).mp hξ)
  have hcs : -⟪(ξ : ℝ × E).2, e⟫_ℝ ≤ ‖(ξ : ℝ × E).2‖ := by
    have := abs_real_inner_le_norm (ξ : ℝ × E).2 e
    rw [he, mul_one] at this; linarith [neg_abs_le ⟪(ξ : ℝ × E).2, e⟫_ℝ]
  rw [horoSupportKernel_eq, ← Real.cosh_add_sinh]
  linarith [(mem_closedBall_origin_iff hr ξ).mp hξ]

/-- On unit vectors `‖e‖ = 1`, `horoExpSupportExt Ω e` agrees with `horoExpSupport Ω e`. -/
theorem horoExpSupportExt_eq_horoExpSupport (Ω : Set (hyperboloid E)) {e : E} (he : ‖e‖ = 1) :
    horoExpSupportExt Ω e = horoExpSupport Ω e := by
  rw [horoExpSupportExt_def, horoExpSupport_def]; congr 1; ext r
  simp [horoSupportKernelExt_of_norm_eq_one _ he]

/-- At `x = 0`, `horoExpSupportExt Ω 0 = 0` for any nonempty `Ω`. -/
@[simp, grind =] theorem horoExpSupportExt_zero {Ω : Set (hyperboloid E)} (hne : Ω.Nonempty) :
    horoExpSupportExt Ω 0 = 0 := by
  rw [horoExpSupportExt_def]
  have himg : ((fun ξ ↦ horoSupportKernelExt ξ 0) '' Ω) = {0} := by
    ext r; simp only [mem_image, horoSupportKernelExt_zero, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ by obtain ⟨ξ, hξ⟩ := hne; exact ⟨ξ, hξ, h.symm⟩⟩
  rw [himg, csSup_singleton]

/-- Positive `1`-homogeneity of `horoExpSupportExt Ω` for compact nonempty `Ω`. -/
theorem horoExpSupportExt_smul_of_nonneg {Ω : Set (hyperboloid E)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    horoExpSupportExt Ω (c • x) = c * horoExpSupportExt Ω x := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [horoExpSupportExt_zero hne]
  · rw [horoExpSupportExt_def, horoExpSupportExt_def]
    have himg : ((fun ξ ↦ horoSupportKernelExt ξ (c • x)) '' Ω) =
        (fun r ↦ c * r) '' ((fun ξ ↦ horoSupportKernelExt ξ x) '' Ω) := by
      ext r; simp only [mem_image, horoSupportKernelExt_smul_of_nonneg _ hcpos.le]
      exact ⟨fun ⟨ξ, hξ, hr⟩ ↦ ⟨horoSupportKernelExt ξ x, ⟨ξ, hξ, rfl⟩, hr⟩,
        fun ⟨_, ⟨ξ, hξ, rfl⟩, hr⟩ ↦ ⟨ξ, hξ, hr⟩⟩
    rw [himg]
    have hmon : Monotone (fun r : ℝ ↦ c * r) :=
      fun _ _ h ↦ mul_le_mul_of_nonneg_left h hcpos.le
    exact (hmon.map_csSup_of_continuousAt (continuous_const.mul continuous_id).continuousAt
      (hne.image _) (bddAbove_horoSupportKernelExt_image hΩ x)).symm

/-- For compact `Ω` and `ξ ∈ Ω`, `horoSupportKernel ξ e ≤ horoExpSupport Ω e`. -/
theorem horoSupportKernel_le_horoExpSupport {Ω : Set (hyperboloid E)} (hΩ : IsCompact Ω)
    {ξ : hyperboloid E} (hξ : ξ ∈ Ω) (e : E) : horoSupportKernel ξ e ≤ horoExpSupport Ω e :=
  le_csSup (bddAbove_horoSupportKernel_image hΩ e) ⟨ξ, hξ, rfl⟩

/-- For compact nonempty `Ω` and unit `e`, `horoExpSupport Ω e` is strictly positive. -/
theorem horoExpSupport_pos {Ω : Set (hyperboloid E)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    {e : E} (he : ‖e‖ = 1) : 0 < horoExpSupport Ω e :=
  let ⟨ξ, hξ⟩ := hne
  (horoSupportKernel_pos ξ he).trans_le (horoSupportKernel_le_horoExpSupport hΩ hξ e)

/-- For compact nonempty `Ω` and unit `e`, `exp (horoSupport Ω e) = horoExpSupport Ω e`. -/
theorem exp_horoSupport_eq_horoExpSupport {Ω : Set (hyperboloid E)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) {e : E} (he : ‖e‖ = 1) :
    Real.exp (horoSupport Ω e) = horoExpSupport Ω e :=
  Real.exp_log (horoExpSupport_pos hΩ hne he)

/-- For compact nonempty `Ω` and unit `e`, `horoSupport Ω e` equals the supremum of
`log (horoSupportKernel ξ e)` over `ξ ∈ Ω`. -/
theorem horoSupport_eq_sSup_log {Ω : Set (hyperboloid E)} (hΩ : IsCompact Ω) (hne : Ω.Nonempty)
    {e : E} (he : ‖e‖ = 1) :
    horoSupport Ω e = sSup ((fun ξ ↦ Real.log (horoSupportKernel ξ e)) '' Ω) := by
  have hcomp := hΩ.image (continuous_horoSupportKernel_left e)
  have hbdd := hcomp.bddAbove
  have hbdd_log : BddAbove ((fun ξ ↦ Real.log (horoSupportKernel ξ e)) '' Ω) :=
    ⟨Real.log (sSup ((fun ξ ↦ horoSupportKernel ξ e) '' Ω)), fun _ ⟨ξ, hξ, hEq⟩ ↦
      hEq ▸ Real.log_le_log (horoSupportKernel_pos ξ he) (le_csSup hbdd ⟨ξ, hξ, rfl⟩)⟩
  rw [horoSupport_def, horoExpSupport_def]; apply le_antisymm
  · obtain ⟨r, hr_mem, hr_max⟩ := hcomp.exists_isMaxOn (hne.image _) continuousOn_id
    have hr_eq : sSup ((fun ξ ↦ horoSupportKernel ξ e) '' Ω) = r :=
      le_antisymm (csSup_le (hne.image _) fun y hy ↦ hr_max hy) (le_csSup hbdd hr_mem)
    obtain ⟨ξ, hξ, rfl⟩ := hr_mem; rw [hr_eq]; exact le_csSup hbdd_log ⟨ξ, hξ, rfl⟩
  · exact csSup_le (hne.image _) fun _ ⟨ξ, hξ, hEq⟩ ↦
      hEq ▸ Real.log_le_log (horoSupportKernel_pos ξ he) (le_csSup hbdd ⟨ξ, hξ, rfl⟩)

/-- Inclusion monotonicity of `horoExpSupport` for compact sets with nonempty smaller set. -/
theorem horoExpSupport_mono {Ω₁ Ω₂ : Set (hyperboloid E)} (hne₁ : Ω₁.Nonempty)
    (hΩ₂ : IsCompact Ω₂) (hsub : Ω₁ ⊆ Ω₂) (e : E) :
    horoExpSupport Ω₁ e ≤ horoExpSupport Ω₂ e :=
  csSup_le_csSup (bddAbove_horoSupportKernel_image hΩ₂ e) (hne₁.image _) (image_mono hsub)

/-- For a singleton `{ξ}`, `horoExpSupport {ξ} e = horoSupportKernel ξ e`. -/
@[simp, grind =] theorem horoExpSupport_singleton (ξ : hyperboloid E) (e : E) :
    horoExpSupport ({ξ} : Set (hyperboloid E)) e = horoSupportKernel ξ e := by
  simp [horoExpSupport_def]

/-- **Convexity of the 1-homogeneous horospherical support extension**: for any compact nonempty
`Ω : Set (hyperboloid E)`, `horoExpSupportExt Ω` is convex on `E`. -/
theorem convexOn_horoExpSupportExt {Ω : Set (hyperboloid E)} (hΩ : IsCompact Ω)
    (hne : Ω.Nonempty) : ConvexOn ℝ Set.univ (horoExpSupportExt Ω) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [horoExpSupportExt_def, smul_eq_mul]
  refine csSup_le (hne.image _) fun _ ⟨ξ, hξ, hEq⟩ ↦ hEq ▸ ?_
  have hconv := (convexOn_horoSupportKernelExt ξ).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hx_le := le_csSup (bddAbove_horoSupportKernelExt_image hΩ x) ⟨ξ, hξ, rfl⟩
  have hy_le := le_csSup (bddAbove_horoSupportKernelExt_image hΩ y) ⟨ξ, hξ, rfl⟩
  nlinarith

/-- For a closed geodesic ball of radius `r ≥ 0` centered at `HyperboloidSpace.origin`, the
horospherical exponential support function equals `Real.exp r` on all unit directions `e`. -/
theorem horoExpSupport_closedBall {r : ℝ} (hr : 0 ≤ r) {e : E} (he : ‖e‖ = 1) :
    horoExpSupport (HyperboloidSpace.ofHyperboloid ⁻¹'
      Metric.closedBall (HyperboloidSpace.origin (E := E)) r) e = Real.exp r := by
  let ξ₀ : hyperboloid E := ⟨(Real.cosh r, (-Real.sinh r) • e), by
    rw [mem_hyperboloid, minkowskiNormSq_def]
    refine ⟨Real.cosh_pos r, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hr), he,
      mul_one]; exact Real.cosh_sq_sub_sinh_sq r⟩
  have hξ₀_mem : ξ₀ ∈ HyperboloidSpace.ofHyperboloid ⁻¹'
      Metric.closedBall (HyperboloidSpace.origin (E := E)) r :=
    (mem_closedBall_origin_iff hr ξ₀).mpr le_rfl
  have hξ₀_val : horoSupportKernel ξ₀ e = Real.exp r := by
    rw [horoSupportKernel_eq, ← Real.cosh_add_sinh]
    simp only [ξ₀, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]; ring
  rw [horoExpSupport_def]
  exact le_antisymm
    (csSup_le ⟨horoSupportKernel ξ₀ e, ⟨ξ₀, hξ₀_mem, rfl⟩⟩ fun _ ⟨ξ, hξ, hEq⟩ ↦
      hEq ▸ horoSupportKernel_le_exp_of_mem_closedBall hr he hξ)
    (hξ₀_val ▸ le_csSup ⟨Real.exp r, fun _ ⟨ξ, hξ, hEq⟩ ↦
      hEq ▸ horoSupportKernel_le_exp_of_mem_closedBall hr he hξ⟩ ⟨ξ₀, hξ₀_mem, rfl⟩)
end SupportFunction

/-! ### Horospherically convex (`h`-convex) sets, bodies, and parallel sets -/

section HConvex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- The closed horoball `{ξ | horoSupportKernel ξ e ≤ exp r}` associated with direction `e : E`
and logarithmic support parameter `r : ℝ`. -/
def horoballDir (e : E) (r : ℝ) : Set (hyperboloid E) :=
  {ξ | horoSupportKernel ξ e ≤ Real.exp r}

lemma horoballDir_def (e : E) (r : ℝ) :
    horoballDir e r = {ξ | horoSupportKernel ξ e ≤ Real.exp r} := by rfl

@[simp, grind =] theorem mem_horoballDir {e : E} {r : ℝ} {ξ : hyperboloid E} :
    ξ ∈ horoballDir e r ↔ horoSupportKernel ξ e ≤ Real.exp r := by rfl

private lemma lorentzForm_smul_lightVec (ξ : hyperboloid E) (c : ℝ) (e : E) :
    lorentzForm (ξ : ℝ × E) (c • lightVec e) = -c * horoSupportKernel ξ e := by
  rw [horoSupportKernel_eq]
  simp only [lorentzForm_apply, Prod.smul_fst, Prod.smul_snd, fst_lightVec, snd_lightVec,
    smul_eq_mul, mul_one, real_inner_smul_right]; ring

/-- For unit `e : E`, `horoballDir e r` coincides with `horoball (Real.exp (-r) • lightVec e)`. -/
theorem horoballDir_eq_horoball {e : E} (he : ‖e‖ = 1) (r : ℝ) :
    horoballDir e r = horoball (Real.exp (-r) • lightVec e) := by
  ext ξ; rw [mem_horoballDir, mem_horoball, lorentzForm_smul_lightVec]
  have hpos := horoSupportKernel_pos ξ he
  refine ⟨fun h ↦ ⟨?_, by nlinarith [Real.exp_pos (-r)]⟩, fun h ↦ ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (-r)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith
  · have hmul := mul_le_mul_of_nonneg_left h.1 (Real.exp_pos r).le
    have hmul2 : Real.exp r * (-Real.exp (-r) * horoSupportKernel ξ e) =
        -horoSupportKernel ξ e := by
      rw [show Real.exp r * (-Real.exp (-r) * horoSupportKernel ξ e) =
        -(Real.exp r * Real.exp (-r)) * horoSupportKernel ξ e by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, neg_one_mul]
    linarith

/-- A subset `Ω : Set (hyperboloid E)` is **horospherically convex (`h`-convex)** if it is an
intersection of closed horoballs `horoball l` with `l ∈ positiveLightCone E`. -/
def IsHConvex (Ω : Set (hyperboloid E)) : Prop :=
  ∃ I : Set (ℝ × E), (∀ l ∈ I, l ∈ positiveLightCone E) ∧ Ω = ⋂ l ∈ I, horoball l

lemma isHConvex_def (Ω : Set (hyperboloid E)) :
    IsHConvex Ω = (∃ I : Set (ℝ × E),
      (∀ l ∈ I, l ∈ positiveLightCone E) ∧ Ω = ⋂ l ∈ I, horoball l) := by rfl

theorem isHConvex_iff {Ω : Set (hyperboloid E)} :
    IsHConvex Ω ↔ ∃ I : Set (ℝ × E),
      (∀ l ∈ I, l ∈ positiveLightCone E) ∧ Ω = ⋂ l ∈ I, horoball l := by rfl

/-- Bridge with `HyperboloidSpace.closedHoroball`: for unit `e : E`, the preimage of
`horoballDir e r` under `toHyperboloid` is `HyperboloidSpace.closedHoroball e r`. -/
theorem preimage_horoballDir {e : E} (he : ‖e‖ = 1) (r : ℝ) :
    HyperboloidSpace.toHyperboloid ⁻¹' horoballDir e r = HyperboloidSpace.closedHoroball e r := by
  ext p
  rw [mem_preimage, mem_horoballDir, HyperboloidSpace.mem_closedHoroball_iff,
    ← log_horoSupportKernel_eq_busemann he p]
  exact ⟨fun h ↦ (Real.log_le_iff_le_exp (horoSupportKernel_pos _ he)).mpr h,
    fun h ↦ (Real.log_le_iff_le_exp (horoSupportKernel_pos _ he)).mp h⟩

/-- A subset `Ω ⊆ hyperboloid E` is `h`-convex in the Minkowski light-cone sense iff its
preimage under `HyperboloidSpace.toHyperboloid` is `HyperboloidSpace.IsHConvex`. -/
theorem isHConvex_iff_preimage {Ω : Set (hyperboloid E)} :
    IsHConvex Ω ↔ HyperboloidSpace.IsHConvex (HyperboloidSpace.toHyperboloid ⁻¹' Ω) := by
  rw [HyperboloidSpace.isHConvex_iff]
  constructor
  · rintro ⟨I, hI, rfl⟩ q hq
    simp only [mem_preimage, mem_iInter, not_forall] at hq
    obtain ⟨l, hlI, hql⟩ := hq
    have hlpos : l ∈ positiveLightCone E := hI l hlI
    rw [mem_positiveLightCone, minkowskiNormSq_def] at hlpos
    have hl1_pos : 0 < l.1 := hlpos.1
    have hnorm : ‖l.2‖ = l.1 := by
      have hsq : ‖l.2‖ ^ 2 = l.1 ^ 2 := by linarith [hlpos.2]
      exact (sq_eq_sq₀ (norm_nonneg _) hl1_pos.le).mp hsq
    have hu : ‖l.1⁻¹ • l.2‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hl1_pos.le, hnorm, inv_mul_cancel₀ hl1_pos.ne']
    have heq_l : l = l.1 • lightVec (l.1⁻¹ • l.2) := by
      ext <;> simp [lightVec, smul_smul, hl1_pos.ne']
    have hhb : HyperboloidSpace.toHyperboloid ⁻¹' horoball l =
        HyperboloidSpace.closedHoroball (l.1⁻¹ • l.2) (-Real.log l.1) := by
      rw [← preimage_horoballDir hu, horoballDir_eq_horoball hu (-Real.log l.1)]
      simp [Real.exp_log hl1_pos, ← heq_l]
    refine ⟨l.1⁻¹ • l.2, hu, -Real.log l.1, fun x hx ↦ ?_, ?_⟩
    · rw [← HyperboloidSpace.mem_closedHoroball_iff, ← hhb, mem_preimage]
      exact (mem_iInter₂.mp hx) l hlI
    · rw [← not_le, ← HyperboloidSpace.mem_closedHoroball_iff, ← hhb, mem_preimage]
      exact hql
  · intro h
    let I : Set (ℝ × E) := {l | l ∈ positiveLightCone E ∧ Ω ⊆ horoball l}
    refine ⟨I, fun _ hl ↦ hl.1, ?_⟩
    ext ξ; rw [mem_iInter₂]
    refine ⟨fun hξ l hl ↦ hl.2 hξ, fun hξ ↦ ?_⟩
    by_contra hnot
    obtain ⟨u, hu, c, hAc, hcq⟩ := h (HyperboloidSpace.ofHyperboloid ξ) (by
      simpa [HyperboloidSpace.toHyperboloid_ofHyperboloid] using hnot)
    let l : ℝ × E := Real.exp (-c) • lightVec u
    have hlI : l ∈ I := by
      refine ⟨smul_mem_positiveLightCone (Real.exp_pos _)
        (lightVec_mem_positiveLightCone hu), fun ζ hζ ↦ ?_⟩
      have hmem0 : HyperboloidSpace.ofHyperboloid ζ ∈ HyperboloidSpace.closedHoroball u c := by
        rw [HyperboloidSpace.mem_closedHoroball_iff]
        exact hAc _ (by simpa [HyperboloidSpace.toHyperboloid_ofHyperboloid] using hζ)
      rw [← preimage_horoballDir hu, horoballDir_eq_horoball hu c, mem_preimage,
        HyperboloidSpace.toHyperboloid_ofHyperboloid] at hmem0
      exact hmem0
    have hmem : HyperboloidSpace.ofHyperboloid ξ ∈ HyperboloidSpace.closedHoroball u c := by
      rw [← preimage_horoballDir hu, horoballDir_eq_horoball hu c, mem_preimage,
        HyperboloidSpace.toHyperboloid_ofHyperboloid]
      exact hξ l hlI
    rw [HyperboloidSpace.mem_closedHoroball_iff] at hmem
    linarith

/-- An **`h`-convex body** in `hyperboloid E` is a compact `h`-convex set with nonempty interior. -/
def IsHConvexBody (Ω : Set (hyperboloid E)) : Prop :=
  IsHConvex Ω ∧ IsCompact Ω ∧ (interior Ω).Nonempty

lemma isHConvexBody_def (Ω : Set (hyperboloid E)) :
    IsHConvexBody Ω = (IsHConvex Ω ∧ IsCompact Ω ∧ (interior Ω).Nonempty) := by rfl

@[simp, grind =] theorem isHConvexBody_iff {Ω : Set (hyperboloid E)} :
    IsHConvexBody Ω ↔ IsHConvex Ω ∧ IsCompact Ω ∧ (interior Ω).Nonempty := by rfl

/-- Every closed horoball `horoball l` (`l ∈ positiveLightCone E`) is closed in `hyperboloid E`. -/
theorem isClosed_horoball {l : ℝ × E} (hl : l ∈ positiveLightCone E) :
    IsClosed (horoball l) := by
  have heq : horoball l = {ξ : hyperboloid E | -1 ≤ lorentzForm (ξ : ℝ × E) l} := by
    ext ξ; rw [mem_horoball, mem_ofPred_eq]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lorentzForm_lt_zero_of_mem_positiveLightCone ξ hl⟩⟩
  rw [heq]
  have hcont : Continuous (fun ξ : hyperboloid E ↦ lorentzForm (ξ : ℝ × E) l) := by
    rw [show (fun ξ : hyperboloid E ↦ lorentzForm (ξ : ℝ × E) l) =
        fun ξ : hyperboloid E ↦ ⟪(ξ : ℝ × E).2, l.2⟫_ℝ - (ξ : ℝ × E).1 * l.1 from
      funext fun ξ ↦ lorentzForm_apply (ξ : ℝ × E) l]
    exact ((continuous_snd.comp continuous_subtype_val).inner continuous_const).sub
      ((continuous_fst.comp continuous_subtype_val).mul continuous_const)
  exact isClosed_le continuous_const hcont

/-- Every `h`-convex set is closed in `hyperboloid E`. -/
theorem IsHConvex.isClosed {Ω : Set (hyperboloid E)} (hΩ : IsHConvex Ω) : IsClosed Ω := by
  obtain ⟨I, hI, rfl⟩ := hΩ; exact isClosed_biInter fun l hl ↦ isClosed_horoball (hI l hl)

/-- Every closed horoball `horoball l` (`l ∈ positiveLightCone E`) is `h`-convex. -/
theorem isHConvex_horoball {l : ℝ × E} (hl : l ∈ positiveLightCone E) :
    IsHConvex (horoball l) := ⟨{l}, by intro m hm; rwa [mem_singleton_iff.mp hm], by simp⟩

/-- Any intersection of `h`-convex sets is `h`-convex. -/
theorem isHConvex_sInter {S : Set (Set (hyperboloid E))} (hS : ∀ Ω ∈ S, IsHConvex Ω) :
    IsHConvex (⋂₀ S) := by
  choose I hI_cone hI_eq using fun Ω : S ↦ hS Ω.1 Ω.2
  refine ⟨⋃ Ω : S, I Ω, fun l hl ↦ ?_, ?_⟩
  · obtain ⟨Ω, hΩ⟩ := mem_iUnion.mp hl; exact hI_cone Ω l hΩ
  · ext ξ; simp only [mem_sInter, mem_iInter, mem_iUnion]
    refine ⟨fun h l ⟨Ω, hl⟩ ↦ ?_, fun h Ω hΩ ↦ ?_⟩
    · have hξ : ξ ∈ Ω.1 := h Ω.1 Ω.2; rw [hI_eq Ω] at hξ; exact mem_iInter₂.mp hξ l hl
    · have hEq : Ω = ⋂ l ∈ I ⟨Ω, hΩ⟩, horoball l := hI_eq ⟨Ω, hΩ⟩
      rw [hEq]; exact mem_iInter₂.mpr fun l hl ↦ h l ⟨⟨Ω, hΩ⟩, hl⟩

/-- Every singleton `{ξ}` in `hyperboloid E` is `h`-convex (for nontrivial `E`). -/
theorem isHConvex_singleton [Nontrivial E] (ξ : hyperboloid E) :
    IsHConvex ({ξ} : Set (hyperboloid E)) := by
  let I : Set (ℝ × E) :=
    (fun e : E ↦ (horoSupportKernel ξ e)⁻¹ • lightVec e) '' {e : E | ‖e‖ = 1}
  refine ⟨I, ?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    exact smul_mem_positiveLightCone (inv_pos.mpr (horoSupportKernel_pos ξ he))
      (lightVec_mem_positiveLightCone he)
  · ext ζ; simp only [mem_singleton_iff, mem_iInter]
    refine ⟨fun h l hl ↦ ?_, fun h ↦ ?_⟩
    · rcases h with rfl; obtain ⟨e, he, rfl⟩ := hl
      rw [mem_horoball, lorentzForm_smul_lightVec, neg_mul,
        inv_mul_cancel₀ (horoSupportKernel_pos ζ he).ne']
      exact ⟨le_rfl, by norm_num⟩
    · have hle : ∀ e : E, ‖e‖ = 1 → horoSupportKernel ζ e ≤ horoSupportKernel ξ e := fun e he ↦ by
        have hpos := horoSupportKernel_pos ξ he
        have hbd := (mem_horoball.mp (h _ ⟨e, he, rfl⟩)).1
        rw [lorentzForm_smul_lightVec] at hbd
        have hmul := mul_le_mul_of_nonneg_left hbd hpos.le
        have : horoSupportKernel ξ e * (-(horoSupportKernel ξ e)⁻¹ * horoSupportKernel ζ e) =
            -horoSupportKernel ζ e := by field_simp [hpos.ne']
        linarith
      by_contra hne
      obtain ⟨u, hu⟩ := exists_ne (0 : E)
      have he₀ : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
      have ht_le : (ζ : ℝ × E).1 ≤ (ξ : ℝ × E).1 := by
        have h1 := hle (‖u‖⁻¹ • u) he₀; have h2 := hle (-(‖u‖⁻¹ • u)) (by rwa [norm_neg])
        rw [horoSupportKernel_eq, horoSupportKernel_eq] at h1 h2
        simp only [inner_neg_right, sub_neg_eq_add] at h2; linarith
      set d : E := (ξ : ℝ × E).2 - (ζ : ℝ × E).2
      have hnorm_diff : ‖d‖ ≤ (ξ : ℝ × E).1 - (ζ : ℝ × E).1 := by
        by_cases hd : d = 0
        · rw [hd, norm_zero]; linarith
        · have hed : ‖‖d‖⁻¹ • d‖ = 1 := by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
          have h1 := hle (‖d‖⁻¹ • d) hed; rw [horoSupportKernel_eq, horoSupportKernel_eq] at h1
          have hinner : ⟪d, ‖d‖⁻¹ • d⟫_ℝ = ‖d‖ := by
            rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
            field_simp [(norm_pos_iff.mpr hd).ne']
          have hsub : ⟪d, ‖d‖⁻¹ • d⟫_ℝ =
              ⟪(ξ : ℝ × E).2, ‖d‖⁻¹ • d⟫_ℝ - ⟪(ζ : ℝ × E).2, ‖d‖⁻¹ • d⟫_ℝ := inner_sub_left _ _ _
          linarith
      have hdt_ge : ‖(ξ : ℝ × E).2‖ - ‖(ζ : ℝ × E).2‖ ≤ (ξ : ℝ × E).1 - (ζ : ℝ × E).1 :=
        (norm_sub_norm_le _ _).trans hnorm_diff
      rcases eq_or_lt_of_le (sub_nonneg.mpr ht_le) with heq | hlt
      · have hd0 : ‖d‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
        exact hne (Subtype.ext (Prod.ext (by linarith) (sub_eq_zero.mp (norm_eq_zero.mp hd0)).symm))
      · have hsq_eq : (ξ : ℝ × E).1 ^ 2 - (ζ : ℝ × E).1 ^ 2 =
            ‖(ξ : ℝ × E).2‖ ^ 2 - ‖(ζ : ℝ × E).2‖ ^ 2 := by linarith [time_sq ξ, time_sq ζ]
        have hlt_sum := add_lt_add (TauCeti.mem_futureCone.mp (hyperboloid_subset_futureCone ξ.2))
          (TauCeti.mem_futureCone.mp (hyperboloid_subset_futureCone ζ.2))
        nlinarith [norm_nonneg (ξ : ℝ × E).2, norm_nonneg (ζ : ℝ × E).2]

/-- Every closed geodesic ball centered at `HyperboloidSpace.origin` of radius `r ≥ 0` is
`h`-convex. -/
theorem isHConvex_closedBall {r : ℝ} (hr : 0 ≤ r) :
    IsHConvex (HyperboloidSpace.ofHyperboloid ⁻¹'
      Metric.closedBall (HyperboloidSpace.origin (E := E)) r) := by
  by_cases hnt : Nontrivial E
  · rw [isHConvex_iff_preimage]
    have hpre : HyperboloidSpace.toHyperboloid ⁻¹' (HyperboloidSpace.ofHyperboloid ⁻¹'
        Metric.closedBall (HyperboloidSpace.origin (E := E)) r) =
        Metric.closedBall (HyperboloidSpace.origin (E := E)) r := by
      ext p; simp [HyperboloidSpace.ofHyperboloid_toHyperboloid]
    rw [hpre]
    exact HyperboloidSpace.isHConvex_closedBall HyperboloidSpace.origin hr
  · have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨∅, by simp, ?_⟩
    have hinj : Function.Injective (HyperboloidSpace.toHyperboloid (E := E)) :=
      Function.LeftInverse.injective HyperboloidSpace.ofHyperboloid_toHyperboloid
    have hsubH : Subsingleton (HyperboloidSpace E) := ⟨fun a b ↦ hinj (Subtype.ext (Prod.ext
      (by
        have ha := time_sq a.toHyperboloid; have hb := time_sq b.toHyperboloid
        rw [Subsingleton.elim (a.toHyperboloid : ℝ × E).2 0] at ha
        rw [Subsingleton.elim (b.toHyperboloid : ℝ × E).2 0] at hb
        simp only [norm_zero, sq, mul_zero, add_zero] at ha hb
        nlinarith [time_pos a.toHyperboloid, time_pos b.toHyperboloid])
      (Subsingleton.elim _ _)))⟩
    ext ξ
    simp [Subsingleton.elim (HyperboloidSpace.ofHyperboloid ξ) HyperboloidSpace.origin, hr]

/-- In a finite-dimensional real inner product space, every closed geodesic ball of
positive radius `r > 0` around `HyperboloidSpace.origin` is an `h`-convex body. -/
theorem isHConvexBody_closedBall [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r) :
    IsHConvexBody (HyperboloidSpace.ofHyperboloid ⁻¹'
      Metric.closedBall (HyperboloidSpace.origin (E := E)) r) := by
  refine ⟨isHConvex_closedBall hr.le, ?_, ?_⟩
  · exact hyperboloidHomeomorph.symm.isCompact_preimage.mpr
      (isCompact_closedBall (HyperboloidSpace.origin (E := E)) r)
  · refine ⟨(HyperboloidSpace.origin (E := E)).toHyperboloid, mem_interior.mpr
      ⟨HyperboloidSpace.ofHyperboloid ⁻¹' Metric.ball (HyperboloidSpace.origin (E := E)) r,
        preimage_mono Metric.ball_subset_closedBall,
        Metric.isOpen_ball.preimage continuous_ofHyperboloid, ?_⟩⟩
    simpa [Metric.mem_ball, HyperboloidSpace.ofHyperboloid_toHyperboloid] using hr

/-- The **horospherical dual set** `{ξ | ∀ e, ‖e‖ = 1 → horoSupportKernel ξ e ≤ φ e}`
determined by a support profile `φ : E → ℝ`. -/
def horoDualSet (φ : E → ℝ) : Set (hyperboloid E) :=
  {ξ | ∀ e : E, ‖e‖ = 1 → horoSupportKernel ξ e ≤ φ e}

lemma horoDualSet_def (φ : E → ℝ) :
    horoDualSet φ = {ξ | ∀ e : E, ‖e‖ = 1 → horoSupportKernel ξ e ≤ φ e} := by rfl

@[simp, grind =] theorem mem_horoDualSet {φ : E → ℝ} {ξ : hyperboloid E} :
    ξ ∈ horoDualSet φ ↔ ∀ e : E, ‖e‖ = 1 → horoSupportKernel ξ e ≤ φ e := by rfl

/-- For `φ : E → ℝ` strictly positive on the unit sphere, `horoDualSet φ` is `h`-convex. -/
theorem isHConvex_horoDualSet {φ : E → ℝ} (hφ : ∀ e : E, ‖e‖ = 1 → 0 < φ e) :
    IsHConvex (horoDualSet φ) := by
  let I : Set (ℝ × E) := (fun e : E ↦ (φ e)⁻¹ • lightVec e) '' {e : E | ‖e‖ = 1}
  refine ⟨I, fun _ ⟨e, he, hEq⟩ ↦ hEq ▸ smul_mem_positiveLightCone (inv_pos.mpr (hφ e he))
    (lightVec_mem_positiveLightCone he), ?_⟩
  ext ξ; simp only [mem_horoDualSet, mem_iInter]
  refine ⟨fun h l ⟨e, he, hEq⟩ ↦ ?_, fun h e he ↦ ?_⟩
  · subst hEq; dsimp only
    rw [show (φ e)⁻¹ = Real.exp (-Real.log (φ e)) by rw [Real.exp_neg, Real.exp_log (hφ e he)],
      ← horoballDir_eq_horoball he (Real.log (φ e)), mem_horoballDir, Real.exp_log (hφ e he)]
    exact h e he
  · have hmem : ξ ∈ horoball ((φ e)⁻¹ • lightVec e) := h _ ⟨e, he, rfl⟩
    rw [show (φ e)⁻¹ = Real.exp (-Real.log (φ e)) by rw [Real.exp_neg, Real.exp_log (hφ e he)],
      ← horoballDir_eq_horoball he (Real.log (φ e)), mem_horoballDir,
      Real.exp_log (hφ e he)] at hmem; exact hmem

/-- **Horospherical bipolar theorem**: any compact nonempty `h`-convex set `Ω` coincides with
`horoDualSet (horoExpSupport Ω)`. -/
theorem IsHConvex.eq_horoDualSet_horoExpSupport {Ω : Set (hyperboloid E)} (hconv : IsHConvex Ω)
    (hΩ : IsCompact Ω) (hne : Ω.Nonempty) : Ω = horoDualSet (horoExpSupport Ω) := by
  refine Subset.antisymm (fun ξ hξ e _ ↦ horoSupportKernel_le_horoExpSupport hΩ hξ e) ?_
  obtain ⟨I, hI, rfl⟩ := hconv; intro ξ hξ; refine mem_iInter₂.mpr fun l hl ↦ ?_
  have hcone := hI l hl; have ht := time_pos_of_mem_positiveLightCone hcone
  let e : E := l.1⁻¹ • l.2
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht,
      norm_snd_eq_fst_of_mem_positiveLightCone hcone, inv_mul_cancel₀ ht.ne']
  have hl_eq : l = l.1 • lightVec e := Prod.ext (by simp [lightVec_def])
    (by simp [lightVec_def, e, smul_smul, mul_inv_cancel₀ ht.ne'])
  have hsup_le : horoExpSupport (⋂ m ∈ I, horoball m) e ≤ l.1⁻¹ := by
    rw [horoExpSupport_def]; refine csSup_le (hne.image _) ?_; rintro _ ⟨ζ, hζ, rfl⟩
    have hbd := (mem_horoball.mp (mem_iInter₂.mp hζ l hl)).1
    rw [hl_eq, lorentzForm_smul_lightVec] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd (inv_pos.mpr ht).le
    have : l.1⁻¹ * (-l.1 * horoSupportKernel ζ e) = -horoSupportKernel ζ e := by field_simp [ht.ne']
    linarith
  have hξe : horoSupportKernel ξ e ≤ l.1⁻¹ := (mem_horoDualSet.mp hξ e he).trans hsup_le
  rw [mem_horoball]; refine ⟨?_, lorentzForm_lt_zero_of_mem_positiveLightCone ξ hcone⟩
  rw [hl_eq, lorentzForm_smul_lightVec]
  have hmul := mul_le_mul_of_nonneg_left hξe ht.le; rw [mul_inv_cancel₀ ht.ne'] at hmul; linarith

private lemma sdistPointHorosphere_le_hyperboloidDist_of_mem_horoball
    {l : ℝ × E} (hl : l ∈ positiveLightCone E) {x y : hyperboloid E} (hy : y ∈ horoball l) :
    sdistPointHorosphere x l ≤ hyperboloidDist x y := by
  have hsy := (sdistPointHorosphere_nonpos_iff_mem_horoball y hl).mpr hy
  let l' : ℝ × E := Real.exp (-sdistPointHorosphere y l) • l
  have hl' : l' ∈ positiveLightCone E := smul_mem_positiveLightCone (Real.exp_pos _) hl
  have hy_sph : y ∈ horosphere l' := by
    rw [← sdistPointHorosphere_eq_zero_iff_mem_horosphere y hl',
      sdistPointHorosphere_smul y hl, add_neg_cancel]
  have hdist := le_hyperboloidDist_of_mem_horosphere x hl' hy_sph
  rw [sdistPointHorosphere_smul x hl, ← sub_eq_add_neg] at hdist
  exact (show sdistPointHorosphere x l ≤ sdistPointHorosphere x l - sdistPointHorosphere y l by
    linarith).trans ((le_abs_self _).trans hdist)

/-- **Concentric thickening of a horoball**: in `HyperboloidSpace E`, the closed `ε`-thickening
(`ε ≥ 0`) of `horoball l` equals `horoball (Real.exp (-ε) • l)`. -/
theorem cthickening_horoball_eq {l : ℝ × E} (hl : l ∈ positiveLightCone E)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.cthickening ε (HyperboloidSpace.toHyperboloid ⁻¹' horoball l) =
      HyperboloidSpace.toHyperboloid ⁻¹' horoball (Real.exp (-ε) • l) := by
  have hl' := smul_mem_positiveLightCone (Real.exp_pos (-ε)) hl
  ext x; rw [Metric.mem_cthickening_iff, mem_preimage]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← sdistPointHorosphere_nonpos_iff_mem_horoball _ hl', sdistPointHorosphere_smul _ hl]
    by_contra hgt; push Not at hgt
    have hle : ENNReal.ofReal (sdistPointHorosphere x.toHyperboloid l) ≤
        Metric.infEDist x (HyperboloidSpace.toHyperboloid ⁻¹' horoball l) := by
      rw [Metric.le_infEDist]; intro y hy; rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal
        (sdistPointHorosphere_le_hyperboloidDist_of_mem_horoball hl hy)
    have := (ENNReal.ofReal_le_ofReal_iff hε).mp (hle.trans hx); linarith
  · rw [← sdistPointHorosphere_nonpos_iff_mem_horoball _ hl', sdistPointHorosphere_smul _ hl] at hx
    by_cases hmem : x.toHyperboloid ∈ horoball l
    · have hxmem : x ∈ HyperboloidSpace.toHyperboloid ⁻¹' horoball l := hmem
      rw [Metric.infEDist_zero_of_mem hxmem]; exact zero_le
    · have hspos := (sdistPointHorosphere_pos_iff_notMem_horoball _ hl).mpr hmem
      let y : HyperboloidSpace E :=
        HyperboloidSpace.ofHyperboloid (horosphereProj x.toHyperboloid hl)
      have hy : y ∈ HyperboloidSpace.toHyperboloid ⁻¹' horoball l :=
        horosphere_subset_horoball l (horosphereProj_mem_horosphere x.toHyperboloid hl)
      have hdist : dist x y = sdistPointHorosphere x.toHyperboloid l := by
        rw [HyperboloidSpace.dist_eq, HyperboloidSpace.toHyperboloid_ofHyperboloid,
          hyperboloidDist_horosphereProj, abs_of_pos hspos]
      exact (Metric.infEDist_le_edist_of_mem hy).trans
        (by rw [edist_dist, hdist]; exact ENNReal.ofReal_le_ofReal (by linarith))

/-- The **inner `ε`-parallel** `{x | closedBall x ε ⊆ Ω}` of `Ω : Set (HyperboloidSpace E)`. -/
def innerParallel (ε : ℝ) (Ω : Set (HyperboloidSpace E)) : Set (HyperboloidSpace E) :=
  {x | Metric.closedBall x ε ⊆ Ω}

lemma innerParallel_def (ε : ℝ) (Ω : Set (HyperboloidSpace E)) :
    innerParallel ε Ω = {x | Metric.closedBall x ε ⊆ Ω} := by rfl

@[simp, grind =] theorem mem_innerParallel {ε : ℝ} {Ω : Set (HyperboloidSpace E)}
    {x : HyperboloidSpace E} :
    x ∈ innerParallel ε Ω ↔ Metric.closedBall x ε ⊆ Ω := by rfl

/-- The inner `ε`-parallel (`ε ≥ 0`) of `horoball l` equals `horoball (Real.exp ε • l)`. -/
theorem innerParallel_horoball_eq {l : ℝ × E} (hl : l ∈ positiveLightCone E)
    {ε : ℝ} (hε : 0 ≤ ε) :
    innerParallel ε (HyperboloidSpace.toHyperboloid ⁻¹' horoball l) =
      HyperboloidSpace.toHyperboloid ⁻¹' horoball (Real.exp ε • l) := by
  have hl' := smul_mem_positiveLightCone (Real.exp_pos ε) hl
  ext x; rw [mem_innerParallel, mem_preimage, ← sdistPointHorosphere_nonpos_iff_mem_horoball _ hl',
    sdistPointHorosphere_smul _ hl]
  refine ⟨fun h ↦ ?_, fun h y hy ↦ ?_⟩
  · by_contra hgt; push Not at hgt
    let s : ℝ := -lorentzForm (x.toHyperboloid : ℝ × E) l
    have hs_pos : 0 < s := neg_pos.mpr (lorentzForm_lt_zero_of_mem_positiveLightCone _ hl)
    have hxl : lorentzForm (x.toHyperboloid : ℝ × E) l = -s := by simp [s]
    have hll := lorentzForm_self_eq_zero_of_mem_positiveLightCone hl
    let v_vec : ℝ × E := (x.toHyperboloid : ℝ × E) - s⁻¹ • l
    have hv_tan : v_vec ∈ tangent x.toHyperboloid := by
      rw [mem_tangent]
      have h0 : lorentzForm (x.toHyperboloid : ℝ × E) v_vec = 0 := by
        simp only [v_vec, map_sub, map_smul, lorentzForm_self_eq_neg_one, hxl, smul_eq_mul]
        field_simp [hs_pos.ne']; ring
      rwa [lorentzForm_apply, sub_eq_zero] at h0
    let v : tangent x.toHyperboloid := ⟨v_vec, hv_tan⟩
    have hv_unit : lorentzForm (v : ℝ × E) v = 1 := by
      have hlx : lorentzForm l (x.toHyperboloid : ℝ × E) = -s := by rw [lorentzForm_comm, hxl]
      simp only [v, v_vec, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        lorentzForm_self_eq_neg_one, hxl, hlx, hll]; field_simp [hs_pos.ne']; ring
    let y : HyperboloidSpace E := HyperboloidSpace.geodesicLine x v hv_unit ε
    have hdist_xy : dist x y = ε := by
      have h1 := HyperboloidSpace.dist_geodesicLine x v hv_unit 0 ε
      rwa [HyperboloidSpace.geodesicLine_zero, zero_sub, abs_neg, abs_of_nonneg hε] at h1
    have hy_ball : y ∈ Metric.closedBall x ε := by rw [Metric.mem_closedBall, dist_comm, hdist_xy]
    have hy_mem : y.toHyperboloid ∈ horoball l := h hy_ball
    have hyl : lorentzForm (y.toHyperboloid : ℝ × E) l = -Real.exp ε * s := by
      have hvl : lorentzForm (v : ℝ × E) l = -s := by
        simp only [v, v_vec, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hxl, hll,
          mul_zero, sub_zero]
      rw [HyperboloidSpace.val_geodesicLine]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hxl, hvl]
      rw [← Real.cosh_add_sinh]; ring
    have hy_sdist : sdistPointHorosphere y.toHyperboloid l =
        sdistPointHorosphere x.toHyperboloid l + ε := by
      rw [sdistPointHorosphere_def, sdistPointHorosphere_def, hyl, neg_mul, neg_neg,
        Real.log_mul (Real.exp_pos ε).ne' hs_pos.ne', Real.log_exp, add_comm]
    linarith [(sdistPointHorosphere_nonpos_iff_mem_horoball _ hl).mpr hy_mem]
  · rw [mem_preimage, ← sdistPointHorosphere_nonpos_iff_mem_horoball _ hl]
    have hdist : hyperboloidDist y.toHyperboloid x.toHyperboloid ≤ ε := by
      simpa [HyperboloidSpace.dist_eq] using Metric.mem_closedBall.mp hy
    let l₀ : ℝ × E := Real.exp (-sdistPointHorosphere x.toHyperboloid l) • l
    have hl₀ : l₀ ∈ positiveLightCone E := smul_mem_positiveLightCone (Real.exp_pos _) hl
    have hx_mem : x.toHyperboloid ∈ horoball l₀ := by
      rw [← sdistPointHorosphere_nonpos_iff_mem_horoball _ hl₀,
        sdistPointHorosphere_smul _ hl, add_neg_cancel]
    have hle := sdistPointHorosphere_le_hyperboloidDist_of_mem_horoball hl₀
      (x := y.toHyperboloid) hx_mem
    rw [sdistPointHorosphere_smul _ hl] at hle; linarith

/-- **Inner parallel of an intersection of horoballs**: for any family `I ⊆ positiveLightCone E`
and `ε ≥ 0`, the inner `ε`-parallel of `⋂ l ∈ I, horoball l` equals the intersection of the
shrunk horoballs `⋂ l ∈ I, horoball (Real.exp ε • l)` (and hence is `h`-convex). -/
theorem innerParallel_biInter_horoball {I : Set (ℝ × E)}
    (hI : ∀ l ∈ I, l ∈ positiveLightCone E) {ε : ℝ} (hε : 0 ≤ ε) :
    innerParallel ε (HyperboloidSpace.toHyperboloid ⁻¹' (⋂ l ∈ I, horoball l)) =
      HyperboloidSpace.toHyperboloid ⁻¹' (⋂ l ∈ I, horoball (Real.exp ε • l)) := by
  ext x; simp only [mem_innerParallel, mem_preimage, mem_iInter]
  refine ⟨fun h l hl ↦ ?_, fun h y hy ↦ mem_iInter₂.mpr fun l hl ↦ ?_⟩
  · have hx : x ∈ innerParallel ε (HyperboloidSpace.toHyperboloid ⁻¹' horoball l) :=
      fun y hy ↦ mem_iInter₂.mp (h hy) l hl
    rwa [innerParallel_horoball_eq (hI l hl) hε] at hx
  · have hx : x ∈ HyperboloidSpace.toHyperboloid ⁻¹' horoball (Real.exp ε • l) := h l hl
    rw [← innerParallel_horoball_eq (hI l hl) hε] at hx; exact hx hy
end HConvex

/-! ### Algebraic horospherical tensor and exact concavity identity -/

section HoroTensor
/-- The scalar curvature-shift term `(φ - φ⁻¹) / 2 - ‖g‖ ^ 2 / (2 * φ)` appearing in the
horospherical tensor `A[φ] = ∇²φ + horoTensorScalar φ (∇φ) • g`. -/
noncomputable def horoTensorScalar {V : Type*} [NormedAddCommGroup V] (φ : ℝ) (g : V) : ℝ :=
  (φ - φ⁻¹) / 2 - ‖g‖ ^ 2 / (2 * φ)

lemma horoTensorScalar_def {V : Type*} [NormedAddCommGroup V] (φ : ℝ) (g : V) :
    horoTensorScalar φ g = (φ - φ⁻¹) / 2 - ‖g‖ ^ 2 / (2 * φ) := by rfl

/-- The pointwise algebraic horospherical tensor `H + horoTensorScalar φ g • 1` on `ℝⁿ`. -/
noncomputable def horoTensorAt {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (φ : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  H + horoTensorScalar φ g • (1 : Matrix (Fin n) (Fin n) ℝ)

lemma horoTensorAt_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (φ : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    horoTensorAt H φ g = H + horoTensorScalar φ g • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

private lemma convex_comb_pos {φ₁ φ₂ t : ℝ} (h₁ : 0 < φ₁) (h₂ : 0 < φ₂)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < t * φ₁ + (1 - t) * φ₂ := by
  rcases ht0.eq_or_lt with rfl | htpos
  · simpa using h₂
  · exact add_pos_of_pos_of_nonneg (mul_pos htpos h₁) (mul_nonneg (sub_nonneg.mpr ht1) h₂.le)

/-- **Exact concavity identity for `horoTensorScalar`**: for `φ₁, φ₂ > 0`, `t ∈ [0, 1]`, and
`g₁, g₂` in a real inner product space `V`, the excess of `horoTensorScalar` over the convex
combination equals `t*(1-t)*(‖φ₁•g₂ - φ₂•g₁‖^2 + (φ₁ - φ₂)^2) / (2*φ₁*φ₂*φ_t)`. -/
theorem horoTensorScalar_convex_comb {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {φ₁ φ₂ t : ℝ} (h₁ : 0 < φ₁) (h₂ : 0 < φ₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (g₁ g₂ : V) :
    horoTensorScalar (t * φ₁ + (1 - t) * φ₂) (t • g₁ + (1 - t) • g₂) =
      t * horoTensorScalar φ₁ g₁ + (1 - t) * horoTensorScalar φ₂ g₂ +
        t * (1 - t) * (‖φ₁ • g₂ - φ₂ • g₁‖ ^ 2 + (φ₁ - φ₂) ^ 2) /
          (2 * φ₁ * φ₂ * (t * φ₁ + (1 - t) * φ₂)) := by
  have hφt := convex_comb_pos h₁ h₂ ht0 ht1
  have hn1 : ‖t • g₁ + (1 - t) • g₂‖ ^ 2 =
      t ^ 2 * ‖g₁‖ ^ 2 + 2 * t * (1 - t) * ⟪g₁, g₂⟫_ℝ + (1 - t) ^ 2 * ‖g₂‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1), real_inner_smul_left,
      real_inner_smul_right]; ring
  have hn2 : ‖φ₁ • g₂ - φ₂ • g₁‖ ^ 2 =
      φ₁ ^ 2 * ‖g₂‖ ^ 2 - 2 * φ₁ * φ₂ * ⟪g₁, g₂⟫_ℝ + φ₂ ^ 2 * ‖g₁‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos h₁, abs_of_pos h₂, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm g₂ g₁]; ring
  rw [horoTensorScalar_def, horoTensorScalar_def, horoTensorScalar_def, hn1, hn2]
  field_simp [h₁.ne', h₂.ne', hφt.ne']; ring

/-- **Concavity inequality for `horoTensorScalar`**: for `φ₁, φ₂ > 0` and `t ∈ [0, 1]`,
`t * horoTensorScalar φ₁ g₁ + (1 - t) * horoTensorScalar φ₂ g₂` is bounded above by
`horoTensorScalar (t * φ₁ + (1 - t) * φ₂) (t • g₁ + (1 - t) • g₂)`. -/
theorem horoTensorScalar_concave {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {φ₁ φ₂ t : ℝ} (h₁ : 0 < φ₁) (h₂ : 0 < φ₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (g₁ g₂ : V) :
    t * horoTensorScalar φ₁ g₁ + (1 - t) * horoTensorScalar φ₂ g₂ ≤
      horoTensorScalar (t * φ₁ + (1 - t) * φ₂) (t • g₁ + (1 - t) • g₂) := by
  rw [horoTensorScalar_convex_comb h₁ h₂ ht0 ht1 g₁ g₂]
  have hφt := convex_comb_pos h₁ h₂ ht0 ht1
  have hrem : 0 ≤ t * (1 - t) * (‖φ₁ • g₂ - φ₂ • g₁‖ ^ 2 + (φ₁ - φ₂) ^ 2) /
      (2 * φ₁ * φ₂ * (t * φ₁ + (1 - t) * φ₂)) :=
    div_nonneg (mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (by positivity)) (by positivity)
  linarith

/-- **Exact concavity identity for `horoTensorAt`**: for `φ₁, φ₂ > 0` and `t ∈ [0, 1]`,
`horoTensorAt` at the convex combination equals the convex combination of `horoTensorAt` plus a
nonnegative scalar multiple of the identity matrix. -/
theorem horoTensorAt_convex_comb {n : ℕ} {φ₁ φ₂ t : ℝ} (h₁ : 0 < φ₁) (h₂ : 0 < φ₂)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ)
    (g₁ g₂ : EuclideanSpace ℝ (Fin n)) :
    horoTensorAt (t • H₁ + (1 - t) • H₂) (t * φ₁ + (1 - t) * φ₂) (t • g₁ + (1 - t) • g₂) =
      t • horoTensorAt H₁ φ₁ g₁ + (1 - t) • horoTensorAt H₂ φ₂ g₂ +
        (t * (1 - t) * (‖φ₁ • g₂ - φ₂ • g₁‖ ^ 2 + (φ₁ - φ₂) ^ 2) /
          (2 * φ₁ * φ₂ * (t * φ₁ + (1 - t) * φ₂))) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp only [horoTensorAt_def, horoTensorScalar_convex_comb h₁ h₂ ht0 ht1 g₁ g₂,
    smul_add, add_smul, mul_smul]; abel

/-- Adding a positive constant `η > 0` to `φ > 0` strictly increases `horoTensorScalar φ g`. -/
theorem horoTensorScalar_add_pos {V : Type*} [NormedAddCommGroup V] {φ η : ℝ} (hφ : 0 < φ)
    (hη : 0 < η) (g : V) : horoTensorScalar φ g < horoTensorScalar (φ + η) g := by
  have hinv : (φ + η)⁻¹ < φ⁻¹ := (inv_lt_inv₀ (add_pos hφ hη) hφ).mpr (by linarith)
  have h2 : ‖g‖ ^ 2 / (2 * (φ + η)) ≤ ‖g‖ ^ 2 / (2 * φ) :=
    div_le_div_of_nonneg_left (sq_nonneg ‖g‖) (mul_pos two_pos hφ) (by linarith)
  rw [horoTensorScalar_def, horoTensorScalar_def]; linarith

/-- Exponential outer-parallel scaling law for `horoTensorScalar`: scaling `(φ, g)` by `exp ε`
produces `exp ε * horoTensorScalar φ g + (exp ε - exp (-ε)) / (2 * φ)`. -/
theorem horoTensorScalar_exp_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : ℝ} (hφ : 0 < φ) (ε : ℝ) (g : V) :
    horoTensorScalar (Real.exp ε * φ) (Real.exp ε • g) =
      Real.exp ε * horoTensorScalar φ g + (Real.exp ε - Real.exp (-ε)) / (2 * φ) := by
  have hexp := Real.exp_pos ε
  rw [horoTensorScalar_def, horoTensorScalar_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos hexp, mul_pow, Real.exp_neg]; field_simp [hφ.ne', hexp.ne']; ring

/-- Convex combination with the constant-`1` unit-ball support profile (`φ₂ = 1, g₂ = 0`): for
`φ > 0` and `lam ∈ (0, 1)`, `lam * horoTensorScalar φ g` is bounded above by
`horoTensorScalar (lam * φ + (1 - lam)) (lam • g)`. -/
theorem horoTensorScalar_lambda_shift {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {φ lam : ℝ} (hφ : 0 < φ) (h0 : 0 < lam) (h1 : lam < 1) (g : V) :
    lam * horoTensorScalar φ g ≤ horoTensorScalar (lam * φ + (1 - lam)) (lam • g) := by
  have hzero : horoTensorScalar (1 : ℝ) (0 : V) = 0 := by simp [horoTensorScalar_def]
  simpa [hzero, mul_one, smul_zero, add_zero] using
    horoTensorScalar_concave hφ zero_lt_one h0.le h1.le g (0 : V)

/-- **Single-point vanishing identity**: for any `ξ : hyperboloid E` and unit direction `e : E`,
setting `g = ξ.2 - ⟪ξ.2, e⟫_ℝ • e` (the tangential projection of `ξ.2`), we have
`⟪ξ.2, e⟫_ℝ + horoTensorScalar (horoSupportKernel ξ e) g = 0`. -/
theorem horoTensorScalar_single_point_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ : hyperboloid E) {e : E} (he : ‖e‖ = 1) :
    ⟪(ξ : ℝ × E).2, e⟫_ℝ + horoTensorScalar (horoSupportKernel ξ e)
        ((ξ : ℝ × E).2 - ⟪(ξ : ℝ × E).2, e⟫_ℝ • e) = 0 := by
  set φ : ℝ := horoSupportKernel ξ e; have hφ : 0 < φ := horoSupportKernel_pos ξ he
  have hgnorm : ‖(ξ : ℝ × E).2 - ⟪(ξ : ℝ × E).2, e⟫_ℝ • e‖ ^ 2 =
      (ξ : ℝ × E).1 ^ 2 - 1 - ⟪(ξ : ℝ × E).2, e⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs,
      real_inner_smul_right]; nlinarith [time_sq ξ]
  rw [horoTensorScalar_def, hgnorm]
  have hmul : 2 * φ * (⟪(ξ : ℝ × E).2, e⟫_ℝ + ((φ - φ⁻¹) / 2 -
      ((ξ : ℝ × E).1 ^ 2 - 1 - ⟪(ξ : ℝ × E).2, e⟫_ℝ ^ 2) / (2 * φ))) = 0 := by
    field_simp [hφ.ne']
    rw [show φ = (ξ : ℝ × E).1 - ⟪(ξ : ℝ × E).2, e⟫_ℝ from horoSupportKernel_eq ξ e]; ring
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hφ.ne')
end HoroTensor

/-! ### Positive and negative witnesses -/

section Witnesses
/-- Positive witness: the closed geodesic ball of radius `1` at `origin` in
`HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` is an `h`-convex body whose horospherical
exponential support function is identically `Real.exp 1` on unit directions. -/
theorem isHConvexBody_closedBall_one_witness :
    IsHConvexBody (HyperboloidSpace.ofHyperboloid ⁻¹'
      Metric.closedBall (HyperboloidSpace.origin (E := EuclideanSpace ℝ (Fin 2))) 1) ∧
    ∀ e : EuclideanSpace ℝ (Fin 2), ‖e‖ = 1 →
      horoExpSupport (HyperboloidSpace.ofHyperboloid ⁻¹'
        Metric.closedBall (HyperboloidSpace.origin (E := EuclideanSpace ℝ (Fin 2))) 1) e =
        Real.exp 1 :=
  ⟨isHConvexBody_closedBall zero_lt_one, fun _ he ↦ horoExpSupport_closedBall zero_le_one he⟩

/-- Negative witness: in `hyperboloid (EuclideanSpace ℝ (Fin 2))`, a two-point set `{origin, p}`
with `p ≠ origin` is not `h`-convex (it fails to contain the geodesic midpoint). -/
theorem not_isHConvex_pair_witness :
    ∃ p : hyperboloid (EuclideanSpace ℝ (Fin 2)),
      p ≠ (HyperboloidSpace.origin (E := EuclideanSpace ℝ (Fin 2))).toHyperboloid ∧
      ¬ IsHConvex ({(HyperboloidSpace.origin (E := EuclideanSpace ℝ (Fin 2))).toHyperboloid, p} :
        Set (hyperboloid (EuclideanSpace ℝ (Fin 2)))) := by
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let p : hyperboloid (EuclideanSpace ℝ (Fin 2)) := parametrization e
  let o : hyperboloid (EuclideanSpace ℝ (Fin 2)) :=
    (HyperboloidSpace.origin (E := EuclideanSpace ℝ (Fin 2))).toHyperboloid
  have hp_ne : p ≠ o := fun h ↦ by
    have he0 : e = 0 := by
      simpa [p, o, coe_parametrization, HyperboloidSpace.snd_origin] using congrArg
        (fun q : hyperboloid (EuclideanSpace ℝ (Fin 2)) ↦ (q : ℝ × EuclideanSpace ℝ (Fin 2)).2) h
    simp [he0] at he
  refine ⟨p, hp_ne, fun ⟨I, hI, hEq⟩ ↦ ?_⟩
  let op : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) := HyperboloidSpace.ofHyperboloid o
  let pp : HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) := HyperboloidSpace.ofHyperboloid p
  let m : hyperboloid (EuclideanSpace ℝ (Fin 2)) := (HyperboloidSpace.midpoint op pp).toHyperboloid
  have hm_mem : m ∈ ({o, p} : Set (hyperboloid (EuclideanSpace ℝ (Fin 2)))) := by
    rw [hEq]; refine mem_iInter₂.mpr fun l hl ↦ ?_
    have ho := mem_horoball.mp (mem_iInter₂.mp (by rw [← hEq]; exact Or.inl rfl) l hl)
    have hp := mem_horoball.mp (mem_iInter₂.mp (by rw [← hEq]; exact Or.inr rfl) l hl)
    rw [mem_horoball]; refine ⟨?_, lorentzForm_lt_zero_of_mem_positiveLightCone m (hI l hl)⟩
    set vsum : ℝ × EuclideanSpace ℝ (Fin 2) := (o : ℝ × _) + (p : ℝ × _)
    have hm_val : (m : ℝ × EuclideanSpace ℝ (Fin 2)) = hyperboloidNormalize vsum :=
      HyperboloidSpace.val_midpoint op pp
    have hmink : 4 ≤ minkowskiNormSq vsum := by
      have hsq : minkowskiNormSq vsum = (2 * Real.cosh (dist op pp / 2)) ^ 2 := by
        simpa [vsum, op, pp, HyperboloidSpace.val_toHyperboloid_ofHyperboloid] using
          HyperboloidSpace.minkowskiNormSq_add op pp
      nlinarith [Real.one_le_cosh (dist op pp / 2)]
    have hsqrt : 2 ≤ Real.sqrt (minkowskiNormSq vsum) :=
      (Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)) ▸ Real.sqrt_le_sqrt (by linarith)
    have hadd : lorentzForm vsum l = lorentzForm (o : ℝ × _) l + lorentzForm (p : ℝ × _) l := by
      simp [vsum, lorentzForm_apply]
    have hml : lorentzForm (m : ℝ × EuclideanSpace ℝ (Fin 2)) l =
        (Real.sqrt (minkowskiNormSq vsum))⁻¹ * lorentzForm vsum l := by
      rw [hm_val, hyperboloidNormalize_def]; simp [lorentzForm_apply]
    rw [hml]; have := (inv_le_inv₀ (by linarith) two_pos).mpr hsqrt; nlinarith [ho.1, hp.1, ho.2]
  have hd_pos : 0 < dist op pp :=
    dist_pos.mpr fun h ↦ hp_ne (HyperboloidSpace.ofHyperboloid.injective h).symm
  have hd_l : dist op (HyperboloidSpace.ofHyperboloid m) = dist op pp / 2 :=
    HyperboloidSpace.dist_midpoint_left op pp
  have hd_r : dist (HyperboloidSpace.ofHyperboloid m) pp = dist op pp / 2 :=
    HyperboloidSpace.dist_midpoint_right op pp
  rcases hm_mem with hmo | hmp
  · rw [hmo, dist_self] at hd_l; linarith
  · rw [mem_singleton_iff.mp hmp, dist_self] at hd_r; linarith
end Witnesses

end TauCeti.Hyperboloid
