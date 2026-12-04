module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.BarycenterMap
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Visual Measures and the Besson–Courtois–Gallot Natural Map

This module constructs the visual (harmonic) probability measures on the unit sphere
`Metric.sphere (0 : V) 1 = ∂∞ ℍⁿ` and the Besson–Courtois–Gallot (BCG) natural map on both
`TauCeti.hyperboloid V` and `TauCeti.UpperHalfSpace E`:

1. **Visual (harmonic) measures**:
   - `TauCeti.sphereProbMeasure`: the `O(V)`-invariant Borel probability measure on `S(V)`.
   - `TauCeti.map_sphereProbMeasure_smul`: conformal Jacobian formula under `O⁺(V)`.
   - `TauCeti.visualDensity`, `TauCeti.visualMeasure`, and `O⁺(V)`-equivariance
     `TauCeti.map_visualMeasure_smul`.
   - `TauCeti.integral_inner_busemannGrad_mul_visualMeasure`: isotropy of `∇B_θ(p)` under
     `visualMeasure p`.
2. **BCG natural map and equivariance**:
   - `TauCeti.bcgMap`, `TauCeti.bcgMapCoord`, `TauCeti.bcgMap_smul`.
   - `TauCeti.bcgMapUpperHalfSpace`, `TauCeti.bcgMapUpperHalfSpace_lorentz`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace TauCeti

/-! ### 1. Visual (harmonic) measures, conformal Jacobian on `S^{n-1}`, and isotropy -/

section VisualMeasure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable (V) in
/-- The unique `O(V)`-invariant Borel probability measure on `Metric.sphere (0 : V) 1`. -/
abbrev sphereProbMeasure : Measure (Metric.sphere (0 : V) 1) :=
  TauCeti.Probability.uniformSphereMeasure V

private def gSphereAmbient (g : OrthochronousLorentz V) (x : V) : V :=
  ((g (1, x)).1)⁻¹ • (g (1, x)).2

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem hasFDerivAt_gSphereAmbient (g : OrthochronousLorentz V) {x : V} (hx : ‖x‖ = 1) :
    let w := g (1, x)
    let L : V →L[ℝ] V :=
      (w.1)⁻¹ • ((ContinuousLinearMap.snd ℝ ℝ V).comp
          (g.toCLM.comp (ContinuousLinearMap.inr ℝ ℝ V))) -
        (((w.1)⁻¹ ^ 2 • ((ContinuousLinearMap.fst ℝ ℝ V).comp
          (g.toCLM.comp (ContinuousLinearMap.inr ℝ ℝ V)))).smulRight w.2)
    HasFDerivAt (gSphereAmbient g) L x := by
  have hw_pos : 0 < (g (1, x)).1 := g.lightlike_time_pos ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
  have h1 : HasFDerivAt (fun y : V ↦ g (1, y)) (g.toCLM.comp (ContinuousLinearMap.inr ℝ ℝ V)) x :=
    g.toCLM.hasFDerivAt.comp x ((hasFDerivAt_const (1 : ℝ) x).prodMk (hasFDerivAt_id x))
  have hfst := (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp x h1
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt.comp x h1
  refine (((hasDerivAt_inv hw_pos.ne').comp_hasFDerivAt x hfst).smul hsnd).congr_fderiv ?_
  ext u
  simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply, inv_pow, neg_smul,
    sub_eq_add_neg]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem inner_fderiv_gSphereAmbient (g : OrthochronousLorentz V)
    {x u₁ u₂ : V} (hx : ‖x‖ = 1) (hu₁ : ⟪x, u₁⟫_ℝ = 0) (hu₂ : ⟪x, u₂⟫_ℝ = 0) :
    ⟪fderiv ℝ (gSphereAmbient g) x u₁, fderiv ℝ (gSphereAmbient g) x u₂⟫_ℝ =
      ((g (1, x)).1)⁻¹ ^ 2 * ⟪u₁, u₂⟫_ℝ := by
  have hfd := (hasFDerivAt_gSphereAmbient g hx).fderiv
  have hw_pos : 0 < (g (1, x)).1 := g.lightlike_time_pos ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩
  set w := g (1, x)
  have hlift : ∀ u : V, ((0 : ℝ), fderiv ℝ (gSphereAmbient g) x u) =
      g ((w.1)⁻¹ • ((0 : ℝ), u) - ((w.1)⁻¹ ^ 2 * (g (0, u)).1) • ((1 : ℝ), x)) := fun u ↦ by
    rw [map_sub, map_smul, map_smul, hfd]; apply Prod.ext
    · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; field_simp [hw_pos.ne']; ring
    · simp [w]
  have h1 : ⟪fderiv ℝ (gSphereAmbient g) x u₁, fderiv ℝ (gSphereAmbient g) x u₂⟫_ℝ =
      lorentzForm ((0 : ℝ), fderiv ℝ (gSphereAmbient g) x u₁)
        ((0 : ℝ), fderiv ℝ (gSphereAmbient g) x u₂) := by simp [lorentzForm_apply]
  rw [h1, hlift u₁, hlift u₂, g.lorentzForm_map]
  have hxx : lorentzForm ((1 : ℝ), x) ((1 : ℝ), x) = 0 := by
    rw [lorentzForm_apply, real_inner_self_eq_norm_sq, hx]; ring
  have hxu₁ : lorentzForm ((0 : ℝ), u₁) ((1 : ℝ), x) = 0 := by
    rw [lorentzForm_apply, real_inner_comm, hu₁]; ring
  have hxu₂ : lorentzForm ((1 : ℝ), x) ((0 : ℝ), u₂) = 0 := by
    rw [lorentzForm_apply, hu₂]; ring
  simp only [map_sub, map_smul, sub_apply, smul_apply, hxx, hxu₁, hxu₂, smul_eq_mul, mul_zero,
    sub_zero, lorentzForm_apply]; ring

/-- **Conformal Jacobian identity for the Lorentz action on the unit sphere**. -/
theorem map_sphereProbMeasure_smul [Nontrivial V] (g : OrthochronousLorentz V) :
    (sphereProbMeasure V).map (g • ·) =
      (sphereProbMeasure V).withDensity (fun θ ↦
        ENNReal.ofReal ((g⁻¹ (1, (θ : V))).1 ^ (-((Module.finrank ℝ V - 1 : ℕ) : ℝ)))) := by
  have htoSphere_key : ∀ (h : OrthochronousLorentz V) {v : V} (hv : ‖v‖ = 1)
      {s : Set (Metric.sphere (0 : V) 1)}, MeasurableSet s → (∀ θ ∈ s, (θ : V) ≠ v) →
      (volume : Measure V).toSphere ((h • ·) '' s) =
        ∫⁻ θ in s, ENNReal.ofReal (((h (1, (θ : V))).1)⁻¹ ^ (Module.finrank ℝ V - 1))
          ∂(volume : Measure V).toSphere := by
    intro h v hv s hs hvs
    set W := (ℝ ∙ v)ᗮ; set ψ : W → V := stereoInvFunAux v ∘ ((↑) : W → V)
    set Φ : W → V := gSphereAmbient h ∘ ψ
    have hdimW : Module.finrank ℝ W = Module.finrank ℝ V - 1 := by
      have hadd := (ℝ ∙ v).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton (by rintro rfl; simp at hv)] at hadd; dsimp only [W]; omega
    have hψ_norm : ∀ w : W, ‖ψ w‖ = 1 := fun w ↦
      mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv w.2)
    have hψ_diff : Differentiable ℝ ψ :=
      (contDiff_stereoInvFunAux.comp (ℝ ∙ v)ᗮ.subtypeL.contDiff).differentiable one_ne_zero
    have hψ_orth : ∀ w a : W, ⟪ψ w, fderiv ℝ ψ w a⟫_ℝ = 0 := fun w ↦
      IsLocalExtr.inner_fderiv_eq_zero
        (Or.inl (Eventually.of_forall fun y ↦ (hψ_norm w).trans_le (hψ_norm y).ge))
    have hΦ_diff : ∀ w : W, DifferentiableAt ℝ Φ w := fun w ↦
      (hasFDerivAt_gSphereAmbient h (hψ_norm w)).differentiableAt.comp w (hψ_diff w)
    have hΦ_fderiv : ∀ w : W, fderiv ℝ Φ w =
        (fderiv ℝ (gSphereAmbient h) (ψ w)).comp (fderiv ℝ ψ w) := fun w ↦
      ((hasFDerivAt_gSphereAmbient h (hψ_norm w)).comp w (hψ_diff w).hasFDerivAt).fderiv.trans
        (by rw [(hasFDerivAt_gSphereAmbient h (hψ_norm w)).fderiv])
    have hΦ_normDet : ∀ w : W, (fderiv ℝ Φ w).normDet =
        ((h (1, ψ w)).1)⁻¹ ^ (Module.finrank ℝ V - 1) * (fderiv ℝ ψ w).normDet := fun w ↦ by
      let bW := stdOrthonormalBasis ℝ W
      have hpos : 0 < ((h (1, ψ w)).1)⁻¹ :=
        inv_pos.mpr (h.lightlike_time_pos ⟨ψ w, mem_sphere_zero_iff_norm.mpr (hψ_norm w)⟩)
      refine (sq_eq_sq₀ (LinearMap.normDet_nonneg _)
        (mul_nonneg (pow_nonneg hpos.le _) (LinearMap.normDet_nonneg _))).mp ?_
      have h1 := LinearMap.normDet_sq_eq_det_gram (fderiv ℝ Φ w).toLinearMap bW
      have h2 := LinearMap.normDet_sq_eq_det_gram (fderiv ℝ ψ w).toLinearMap bW
      simp only [RCLike.ofReal_real_eq_id, id_eq] at h1 h2; rw [h1, mul_pow, h2]
      have hgram : Matrix.gram ℝ (fun i ↦ (fderiv ℝ Φ w).toLinearMap (bW i)) =
          (((h (1, ψ w)).1)⁻¹ ^ 2) • Matrix.gram ℝ (fun i ↦ (fderiv ℝ ψ w).toLinearMap (bW i)) := by
        ext i j; simp only [Matrix.gram_apply, Matrix.smul_apply, smul_eq_mul,
          ContinuousLinearMap.coe_coe, hΦ_fderiv w, ContinuousLinearMap.comp_apply]
        exact inner_fderiv_gSphereAmbient h (hψ_norm w) (hψ_orth w (bW i)) (hψ_orth w (bW j))
      have hpow : (((h (1, ψ w)).1)⁻¹ ^ 2) ^ Module.finrank ℝ W =
          (((h (1, ψ w)).1)⁻¹ ^ (Module.finrank ℝ V - 1)) ^ 2 := by
        rw [hdimW, ← pow_mul, ← pow_mul, mul_comm]
      rw [hgram, Matrix.det_smul, Fintype.card_fin, hpow]
    have hΦ_inj_deriv : ∀ w : W, Function.Injective (fderiv ℝ Φ w) := fun w ↦ by
      have hψ_nd : (fderiv ℝ ψ w).normDet ≠ 0 := fun h0 ↦
        (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h0)
          (LinearMap.ker_eq_bot.mpr (injective_fderiv_stereoInvFunAux_comp_coe hv w))
      have hpos : ((h (1, ψ w)).1)⁻¹ ≠ 0 :=
        (inv_pos.mpr (h.lightlike_time_pos ⟨ψ w, mem_sphere_zero_iff_norm.mpr (hψ_norm w)⟩)).ne'
      exact LinearMap.ker_eq_bot.mp (not_not.mp (mt LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr
        (by rw [hΦ_normDet w]; exact mul_ne_zero (pow_ne_zero _ hpos) hψ_nd)))
    have hψ_injOn : Set.InjOn ψ Set.univ :=
      (Function.LeftInverse.injective (stereo_right_inv hv)).injOn
    have hΦ_injOn : Set.InjOn Φ Set.univ := fun w₁ _ w₂ _ hEq ↦ by
      let s₁ : Metric.sphere (0 : V) 1 := ⟨ψ w₁, mem_sphere_zero_iff_norm.mpr (hψ_norm w₁)⟩
      let s₂ : Metric.sphere (0 : V) 1 := ⟨ψ w₂, mem_sphere_zero_iff_norm.mpr (hψ_norm w₂)⟩
      have hsp : h • s₁ = h • s₂ :=
        Subtype.ext ((h.coe_smul_sphere s₁).trans (hEq.trans (h.coe_smul_sphere s₂).symm))
      exact hψ_injOn (Set.mem_univ w₁) (Set.mem_univ w₂)
        (congrArg Subtype.val ((MulAction.injective h) hsp))
    set A : Set V := ((↑) : Metric.sphere (0 : V) 1 → V) '' s
    have hs_sphere : MeasurableSet (Metric.sphere (0 : V) 1) :=
      (isClosed_sphere (x := (0 : V)) (ε := 1)).measurableSet
    have hemb := MeasurableEmbedding.subtype_coe hs_sphere
    have hpre_meas : MeasurableSet (ψ ⁻¹' A) :=
      (hemb.measurableSet_image.mpr hs).preimage hψ_diff.continuous.measurable
    have hψ_im : ψ '' (ψ ⁻¹' A) = A := Set.image_preimage_eq_of_subset fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨stereoToFun v y, congrArg Subtype.val (stereo_left_inv hv (hvs y hy))⟩
    have hΦ_im : Φ '' (ψ ⁻¹' A) = ((↑) : Metric.sphere (0 : V) 1 → V) '' ((h • ·) '' s) := by
      rw [Set.image_comp (gSphereAmbient h) ψ, hψ_im]
      ext x; simp only [Set.mem_image, A, exists_exists_and_eq_and]
      exact ⟨by rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, hθ, (h.coe_smul_sphere θ).symm⟩,
        by rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, hθ, h.coe_smul_sphere θ⟩⟩
    rw [toSphere_volume_eq_comap_euclideanHausdorffMeasure, hemb.comap_apply, ← hΦ_im, ← hdimW]
    have harea1 := lintegral_image_eq_lintegral_normDet_fderiv_mul (f := Φ) hpre_meas
      (fun w _ ↦ hΦ_diff w) (fun w _ ↦ hΦ_inj_deriv w) (hΦ_injOn.mono (Set.subset_univ _))
      (fun _ ↦ (1 : ℝ≥0∞))
    simp only [setLIntegral_one, mul_one] at harea1; rw [harea1]
    let fac : V → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (((h (1, x)).1)⁻¹ ^ (Module.finrank ℝ V - 1))
    have hcongr : ∫⁻ w in ψ ⁻¹' A, ENNReal.ofReal (fderiv ℝ Φ w).normDet =
        ∫⁻ w in ψ ⁻¹' A, ENNReal.ofReal (fderiv ℝ ψ w).normDet * fac (ψ w) :=
      setLIntegral_congr_fun hpre_meas fun w _ ↦ by
        have hpos : 0 ≤ ((h (1, ψ w)).1)⁻¹ ^ (Module.finrank ℝ V - 1) :=
          pow_nonneg (inv_nonneg.mpr (h.lightlike_time_pos
            ⟨ψ w, mem_sphere_zero_iff_norm.mpr (hψ_norm w)⟩).le) _
        dsimp only [fac]; rw [hΦ_normDet w, ENNReal.ofReal_mul hpos, mul_comm]
    have harea2 := lintegral_image_eq_lintegral_normDet_fderiv_mul (f := ψ) hpre_meas
      (fun w _ ↦ hψ_diff w) (fun w _ ↦ injective_fderiv_stereoInvFunAux_comp_coe hv w)
      (hψ_injOn.mono (Set.subset_univ _)) fac
    rw [hcongr, ← harea2, hψ_im, hdimW]; exact (setLIntegral_subtype hs_sphere s fac).symm
  have htoSphere_all : ∀ (h : OrthochronousLorentz V) {s : Set (Metric.sphere (0 : V) 1)},
      MeasurableSet s → (volume : Measure V).toSphere ((h • ·) '' s) =
        ∫⁻ θ in s, ENNReal.ofReal (((h (1, (θ : V))).1)⁻¹ ^ (Module.finrank ℝ V - 1))
          ∂(volume : Measure V).toSphere := fun h s hs ↦ by
    obtain ⟨v, hv⟩ := exists_norm_eq V zero_le_one
    have hvneg : v ≠ -v := fun hEq ↦ by
      have h₂ := congrArg (‖· + v‖) hEq
      simp only [neg_add_cancel, norm_zero, ← two_smul ℝ v, norm_smul, hv] at h₂; norm_num at h₂
    let t : Set (Metric.sphere (0 : V) 1) := {θ | (θ : V) = v}
    have ht : MeasurableSet t := measurableSet_eq_fun measurable_subtype_coe measurable_const
    have hdisj_s : Disjoint (s ∩ t) (s \ t) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hmeas_im : MeasurableSet ((h • ·) '' (s \ t)) := by
      have heq : (h • ·) '' (s \ t) = (fun θ : Metric.sphere (0 : V) 1 ↦ h⁻¹ • θ) ⁻¹' (s \ t) := by
        ext θ; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨by rintro ⟨η, hη, rfl⟩; simpa [inv_smul_smul] using hη,
          fun hθ ↦ ⟨h⁻¹ • θ, hθ, smul_inv_smul h θ⟩⟩
      rw [heq]; exact (continuous_smul_sphere_const h⁻¹).measurable (hs.diff ht)
    rw [show (h • ·) '' s = (h • ·) '' (s ∩ t) ∪ (h • ·) '' (s \ t) by
        rw [← Set.image_union, Set.inter_union_sdiff],
      measure_union (Set.disjoint_image_of_injective (MulAction.injective h) hdisj_s) hmeas_im,
      htoSphere_key h (v := -v) (by simpa using hv) (hs.inter ht) fun θ hθ ↦ hθ.2.symm ▸ hvneg,
      htoSphere_key h hv (hs.diff ht) fun θ hθ ↦ hθ.2,
      ← lintegral_union (hs.diff ht) hdisj_s, Set.inter_union_sdiff]
  ext s hs
  rw [Measure.map_apply (continuous_smul_sphere_const g).measurable hs, withDensity_apply _ hs]
  have hpre : (fun θ : Metric.sphere (0 : V) 1 ↦ g • θ) ⁻¹' s = (g⁻¹ • ·) '' s := by
    ext θ; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hθ ↦ ⟨g • θ, hθ, inv_smul_smul g θ⟩, by rintro ⟨η, hη, rfl⟩; simpa [smul_inv_smul]⟩
  rw [hpre, sphereProbMeasure, TauCeti.Probability.uniformSphereMeasure_def, smul_apply,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, htoSphere_all g⁻¹ hs]
  congr 1; refine setLIntegral_congr_fun hs fun θ _ ↦ ?_
  rw [Real.rpow_neg (g⁻¹.lightlike_time_pos θ).le, Real.rpow_natCast, inv_pow]

/-- The visual density `visualDensity p θ = exp (-(dim V - 1) * busemann θ p)`. -/
def visualDensity (p : hyperboloid V) (θ : Metric.sphere (0 : V) 1) : ℝ :=
  Real.exp (-((Module.finrank ℝ V - 1 : ℕ) : ℝ) * busemann θ p)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem visualDensity_def (p : hyperboloid V) (θ : Metric.sphere (0 : V) 1) :
    visualDensity p θ = Real.exp (-((Module.finrank ℝ V - 1 : ℕ) : ℝ) * busemann θ p) := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem visualDensity_pos (p : hyperboloid V) (θ : Metric.sphere (0 : V) 1) :
    0 < visualDensity p θ := Real.exp_pos _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem visualDensity_basePoint (θ : Metric.sphere (0 : V) 1) :
    visualDensity (hyperboloidBasePoint V) θ = 1 := by simp [visualDensity]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem visualDensity_eq_rpow (p : hyperboloid V) (θ : Metric.sphere (0 : V) 1) :
    visualDensity p θ =
      (-lorentzForm (p : ℝ × V) (1, (θ : V))) ^ (-((Module.finrank ℝ V - 1 : ℕ) : ℝ)) := by
  rw [visualDensity, busemann_def, Real.rpow_def_of_pos (neg_lorentzForm_lightlike_pos θ p),
    mul_comm]

/-- The visual (harmonic) probability measure on `S(V)` seen from `p ∈ hyperboloid V`. -/
def visualMeasure (p : hyperboloid V) : Measure (Metric.sphere (0 : V) 1) :=
  (sphereProbMeasure V).withDensity fun θ ↦ ENNReal.ofReal (visualDensity p θ)

theorem visualMeasure_def (p : hyperboloid V) :
    visualMeasure p =
      (sphereProbMeasure V).withDensity fun θ ↦ ENNReal.ofReal (visualDensity p θ) := rfl

@[simp] theorem visualMeasure_basePoint :
    visualMeasure (hyperboloidBasePoint V) = sphereProbMeasure V := by simp [visualMeasure]

theorem visualMeasure_absolutelyContinuous (p : hyperboloid V) :
    visualMeasure p ≪ sphereProbMeasure V := withDensity_absolutelyContinuous _ _

/-- `O⁺(V)`-equivariance of the visual measures:
`(visualMeasure p).map (g • ·) = visualMeasure (g • p)`. -/
theorem map_visualMeasure_smul [Nontrivial V] (g : OrthochronousLorentz V) (p : hyperboloid V) :
    (visualMeasure p).map (g • ·) = visualMeasure (g • p) := by
  have hdens_meas : Measurable (fun θ : Metric.sphere (0 : V) 1 ↦
      ENNReal.ofReal (visualDensity p (g⁻¹ • θ))) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_busemann.comp
      ((continuous_smul_sphere_const g⁻¹).prodMk continuous_const)))).measurable).ennreal_ofReal
  have hjac_meas : Measurable (fun θ : Metric.sphere (0 : V) 1 ↦
      ENNReal.ofReal ((g⁻¹ (1, (θ : V))).1 ^ (-((Module.finrank ℝ V - 1 : ℕ) : ℝ)))) :=
    (((continuous_fst.comp (g⁻¹.toCLM.continuous.comp
      (continuous_const.prodMk continuous_subtype_val))).rpow_const
      fun θ ↦ Or.inl (g⁻¹.lightlike_time_pos θ).ne').measurable).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply (continuous_smul_sphere_const g).measurable hs, visualMeasure,
    visualMeasure, withDensity_apply _ ((continuous_smul_sphere_const g).measurable hs),
    withDensity_apply _ hs]
  have h1 : ∫⁻ η in (fun θ : Metric.sphere (0 : V) 1 ↦ g • θ) ⁻¹' s,
        ENNReal.ofReal (visualDensity p η) ∂(sphereProbMeasure V) =
      ∫⁻ θ in s, ENNReal.ofReal (visualDensity p (g⁻¹ • θ))
        ∂((sphereProbMeasure V).map (g • ·)) := by
    rw [setLIntegral_map hs hdens_meas (continuous_smul_sphere_const g).measurable]
    exact setLIntegral_congr_fun ((continuous_smul_sphere_const g).measurable hs) fun η _ ↦ by
      simp [inv_smul_smul]
  rw [h1, map_sphereProbMeasure_smul g,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hjac_meas hdens_meas hs]
  refine setLIntegral_congr_fun hs fun θ _ ↦ ?_
  dsimp only [Pi.mul_apply]
  have hpos1 : 0 < (g⁻¹ (1, (θ : V))).1 := g⁻¹.lightlike_time_pos θ
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hpos1.le _)]; congr 1
  rw [visualDensity_eq_rpow, visualDensity_eq_rpow,
    ← Real.mul_rpow hpos1.le (neg_lorentzForm_lightlike_pos (g⁻¹ • θ) p).le]; congr 1
  rw [g⁻¹.lightlike_smul_sphere θ, map_smul, smul_eq_mul,
    show -(((g⁻¹ (1, (θ : V))).1)⁻¹ * lorentzForm (p : ℝ × V) (g⁻¹ (1, (θ : V)))) =
      ((g⁻¹ (1, (θ : V))).1)⁻¹ * (-lorentzForm (p : ℝ × V) (g⁻¹ (1, (θ : V)))) by ring,
    ← mul_assoc, mul_inv_cancel₀ hpos1.ne', one_mul]
  have hp : (p : ℝ × V) = g⁻¹ (g (p : ℝ × V)) := (g.inv_apply_apply _).symm
  rw [hp, g⁻¹.lorentzForm_map]; rfl

/-- For every `p ∈ hyperboloid V` (`Nontrivial V`), `visualMeasure p` is a probability measure. -/
instance isProbabilityMeasure_visualMeasure [Nontrivial V] (p : hyperboloid V) :
    IsProbabilityMeasure (visualMeasure p) := by
  have heq : visualMeasure p = (sphereProbMeasure V).map (lorentzPureBoost p • ·) := by
    rw [← visualMeasure_basePoint, map_visualMeasure_smul, lorentzPureBoost_smul_basePoint]
  rw [heq]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_smul_sphere_const _).measurable.aemeasurable).mpr inferInstance

/-- **Isotropy of the Busemann gradient under `visualMeasure p`** at every `p ∈ hyperboloid V`. -/
theorem integral_inner_busemannGrad_mul_visualMeasure [Nontrivial V] (p : hyperboloid V)
    (u w : HyperboloidTangent p) :
    ∫ θ, ⟪u, busemannGrad θ p⟫_ℝ * ⟪w, busemannGrad θ p⟫_ℝ ∂(visualMeasure p) =
      (Module.finrank ℝ V : ℝ)⁻¹ * ⟪u, w⟫_ℝ := by
  let g := lorentzPureBoost p
  have hp : g • hyperboloidBasePoint V = p := lorentzPureBoost_smul_basePoint p
  have hvis : visualMeasure p = (sphereProbMeasure V).map (g • ·) := by
    rw [← visualMeasure_basePoint, map_visualMeasure_smul, hp]
  have hprod_meas : AEStronglyMeasurable
      (fun θ : Metric.sphere (0 : V) 1 ↦ ⟪u, busemannGrad θ p⟫_ℝ * ⟪w, busemannGrad θ p⟫_ℝ)
      ((sphereProbMeasure V).map (g • ·)) :=
    ((continuous_inner_busemannGrad p u).mul
      (continuous_inner_busemannGrad p w)).aestronglyMeasurable
  rw [hvis, integral_map (continuous_smul_sphere_const g).measurable.aemeasurable hprod_meas]
  let L : HyperboloidTangent (hyperboloidBasePoint V) ≃ₗᵢ[ℝ] HyperboloidTangent p :=
    (HyperboloidTangent.lorentzMap g (hyperboloidBasePoint V)).trans (HyperboloidTangent.cast hp)
  set u₀ := L.symm u; set w₀ := L.symm w
  have hinner_eq : ∀ z : HyperboloidTangent p, ∀ θ : Metric.sphere (0 : V) 1,
      ⟪z, busemannGrad (g • θ) p⟫_ℝ = -⟪(L.symm z).val.1.2, (θ : V)⟫_ℝ := fun z θ ↦ by
    have hbg : busemannGrad (g • θ) p = L (busemannGrad θ (hyperboloidBasePoint V)) := by
      ext1; apply Subtype.ext
      change ((busemannGrad (g • θ) p).val : ℝ × V) =
        ((HyperboloidTangent.lorentzMap g (hyperboloidBasePoint V)
          (busemannGrad θ (hyperboloidBasePoint V))).val : ℝ × V)
      rw [← busemannGrad_smul, coe_busemannGrad, coe_busemannGrad, hp]
    calc ⟪z, busemannGrad (g • θ) p⟫_ℝ
        = ⟪L (L.symm z), L (busemannGrad θ (hyperboloidBasePoint V))⟫_ℝ := by
            rw [hbg, L.apply_symm_apply]
      _ = ⟪L.symm z, busemannGrad θ (hyperboloidBasePoint V)⟫_ℝ := L.inner_map_map _ _
      _ = -⟪(L.symm z).val.1.2, (θ : V)⟫_ℝ := by
            rw [HyperboloidTangent.inner_def, coe_busemannGrad_basePoint, lorentzForm_apply,
              mul_zero, sub_zero, inner_neg_right]
  have hfun : (fun θ : Metric.sphere (0 : V) 1 ↦
        ⟪u, busemannGrad (g • θ) p⟫_ℝ * ⟪w, busemannGrad (g • θ) p⟫_ℝ) =
      fun θ : Metric.sphere (0 : V) 1 ↦
        ⟪(u₀.val : ℝ × V).2, (θ : V)⟫_ℝ * ⟪(w₀.val : ℝ × V).2, (θ : V)⟫_ℝ :=
    funext fun θ ↦ by rw [hinner_eq u θ, hinner_eq w θ, neg_mul_neg]
  rw [hfun, sphereProbMeasure,
    TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure, div_eq_inv_mul]
  congr 1
  have huw : ⟪u, w⟫_ℝ = ⟪u₀, w₀⟫_ℝ := by
    calc ⟪u, w⟫_ℝ = ⟪L u₀, L w₀⟫_ℝ := by rw [L.apply_symm_apply, L.apply_symm_apply]
      _ = ⟪u₀, w₀⟫_ℝ := L.inner_map_map _ _
  rw [huw, HyperboloidTangent.inner_def, lorentzForm_apply]
  have hu01 : (u₀.val : ℝ × V).1 = 0 := by
    simpa using Hyperboloid.time_eq (hyperboloidBasePoint V) u₀.val
  rw [hu01, zero_mul, sub_zero]

end VisualMeasure

/-! ### 2. The BCG natural map on `hyperboloid V` and `UpperHalfSpace E` -/

section BCGMapDefs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- If `(sphereProbMeasure V).map f` has no atoms, then `(visualMeasure p).map f` has no heavy
atoms for every `p : hyperboloid V`. -/
theorem hasNoHeavyAtom_map_visualMeasure_of_noAtoms
    {f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1} (hf : Measurable f)
    (hnoatom : ∀ θ, ((sphereProbMeasure V).map f) {θ} = 0) (p : hyperboloid V) :
    HasNoHeavyAtom ((visualMeasure p).map f) := fun θ ↦ by
  have h0 : ((visualMeasure p).map f) {θ} = 0 := by
    rw [Measure.map_apply hf (measurableSet_singleton θ)]
    have h0' : (sphereProbMeasure V) (f ⁻¹' {θ}) = 0 := by
      have := hnoatom θ; rwa [Measure.map_apply hf (measurableSet_singleton θ)] at this
    exact visualMeasure_absolutelyContinuous p h0'
  rw [h0]; norm_num

/-- The **Besson–Courtois–Gallot natural map** `F(p) = bar (f_* ν_p)` on `hyperboloid V`. -/
def bcgMap (f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1) (p : hyperboloid V) :
    hyperboloid V := barycenter ((visualMeasure p).map f)

theorem bcgMap_def (f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1) (p : hyperboloid V) :
    bcgMap f p = barycenter ((visualMeasure p).map f) := rfl

/-- Spatial coordinate representation `bcgMapCoord f : V → V` of `bcgMap f`. -/
def bcgMapCoord (f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1) (x : V) : V :=
  (bcgMap f (Hyperboloid.parametrization x) : ℝ × V).2

theorem bcgMapCoord_def (f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1) (x : V) :
    bcgMapCoord f x = (bcgMap f (Hyperboloid.parametrization x) : ℝ × V).2 := rfl

theorem parametrization_bcgMapCoord (f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1)
    (x : V) :
    Hyperboloid.parametrization (bcgMapCoord f x) = bcgMap f (Hyperboloid.parametrization x) := by
  rw [bcgMapCoord, ← Hyperboloid.parametrization_symm_apply]
  exact Hyperboloid.parametrization.apply_symm_apply _

/-- Equivariance of `bcgMap f` under almost-everywhere boundary intertwiners. -/
theorem bcgMap_smul [Nontrivial V] {f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1}
    (hf : Measurable f) (hnoatom : ∀ p : hyperboloid V, HasNoHeavyAtom ((visualMeasure p).map f))
    {g g' : OrthochronousLorentz V}
    (heq : ∀ᵐ θ ∂(sphereProbMeasure V), f (g • θ) = g' • f θ) (p : hyperboloid V) :
    bcgMap f (g • p) = g' • bcgMap f p := by
  let _ : IsProbabilityMeasure ((visualMeasure p).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hmap : (visualMeasure (g • p)).map f = ((visualMeasure p).map f).map (g' • ·) := by
    rw [← map_visualMeasure_smul g p,
      Measure.map_map hf (continuous_smul_sphere_const g).measurable,
      Measure.map_map (continuous_smul_sphere_const g').measurable hf]
    exact Measure.map_congr (visualMeasure_absolutelyContinuous p heq)
  rw [bcgMap, hmap, barycenter_map_smul (hnoatom p) g', bcgMap]

end BCGMapDefs

section BCGMapUpperHalfSpaceDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The **Besson–Courtois–Gallot natural map** transported to `UpperHalfSpace E`. -/
def bcgMapUpperHalfSpace
    (f : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1)
    (p : UpperHalfSpace E) : UpperHalfSpace E :=
  hyperboloidToUpperHalfSpace (bcgMap f (cayleyToHyperboloid p))

theorem bcgMapUpperHalfSpace_def
    (f : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1)
    (p : UpperHalfSpace E) :
    bcgMapUpperHalfSpace f p = hyperboloidToUpperHalfSpace (bcgMap f (cayleyToHyperboloid p)) :=
  rfl

@[simp] theorem cayleyToHyperboloid_bcgMapUpperHalfSpace
    (f : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1)
    (p : UpperHalfSpace E) :
    cayleyToHyperboloid (bcgMapUpperHalfSpace f p) = bcgMap f (cayleyToHyperboloid p) :=
  cayley_hyperboloidToUpperHalfSpace _

/-- Equivariance of `bcgMapUpperHalfSpace f` under Lorentz isometries of `UpperHalfSpace E`. -/
theorem bcgMapUpperHalfSpace_lorentz
    {f : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1}
    (hf : Measurable f)
    (hnoatom : ∀ p : hyperboloid (WithLp 2 (E × ℝ)), HasNoHeavyAtom ((visualMeasure p).map f))
    {g g' : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (heq : ∀ᵐ θ ∂(sphereProbMeasure (WithLp 2 (E × ℝ))), f (g • θ) = g' • f θ)
    (p : UpperHalfSpace E) :
    bcgMapUpperHalfSpace f (lorentzToUpperHalfSpaceIsom g p) =
      lorentzToUpperHalfSpaceIsom g' (bcgMapUpperHalfSpace f p) := by
  have _ : Nontrivial (WithLp 2 (E × ℝ)) :=
    ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (0, 1), by intro h; simpa using congrArg WithLp.ofLp h⟩⟩
  simp only [bcgMapUpperHalfSpace, lorentzToUpperHalfSpaceIsom_apply,
    cayley_hyperboloidToUpperHalfSpace, bcgMap_smul hf hnoatom heq]

end BCGMapUpperHalfSpaceDefs

end TauCeti
end
