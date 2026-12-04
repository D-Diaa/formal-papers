module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.BarycenterInequality
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.VisualMeasure

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Smoothness, Implicit Differential, and Sharp Jacobian Inequality of the BCG Natural Map

This module establishes the analytic core of the Besson–Courtois–Gallot (1995) barycenter method
on real hyperbolic space `ℍⁿ` (`TauCeti.hyperboloid V` and `TauCeti.UpperHalfSpace E`), building
on `BarycenterMap.lean`, `VisualMeasure.lean`, and `BarycenterInequality.lean`:

1. **Covariance operator**: `TauCeti.busemannCovarOp` and its spectral properties
   (`TauCeti.isSymmetric_busemannCovarOp`, `TauCeti.inner_busemannCovarOp_self_nonneg`,
   `TauCeti.trace_busemannCovarOp`, `TauCeti.inner_id_sub_busemannCovarOp_pos`).
2. **`C^∞` smoothness and implicit differential on `hyperboloid V`**:
   - `TauCeti.contDiff_bcgMapCoord`: `bcgMapCoord f` is `C^∞` on `V` via the parametric integral
     on the compact graph `S(V) × S(V)` and the `C^∞` implicit function theorem.
   - `TauCeti.bcgTangentDeriv` and `TauCeti.inner_bcgTangentDeriv_eq`: exact implicit differential
     identity `⟪(I - K)(d_p F u), w⟫ = (n - 1) ∫ ⟪u, ∇B_θ(p)⟫ ⟪w, ∇B_{f θ}(q)⟫ dν_p(θ)`.
   - `TauCeti.bcgTangentDeriv_normDet_le_one` and `TauCeti.bcgTangentDeriv_normDet_eq_one_iff`
     (`dim V ≥ 3`): `|(det d_p F)| ≤ 1` with equality iff `d_p F` is a linear isometry.
3. **Smoothness and sharp Jacobian inequality on `UpperHalfSpace E` (`dim E ≥ 2`)**:
   - `TauCeti.cayleyTangentIsometry`, `TauCeti.contMDiff_bcgMapUpperHalfSpace`,
     `TauCeti.mfderiv_bcgMapUpperHalfSpace_normDet_le_one`, and
     `TauCeti.mfderiv_bcgMapUpperHalfSpace_normDet_eq_one_iff`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology Bundle
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace Manifold

namespace TauCeti

/-! ### 1. `C^∞` smoothness, implicit differential, and sharp BCG Jacobian on `hyperboloid V` -/

section BCGSmoothnessAndJacobian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
private theorem continuous_busemannGrad (q : hyperboloid V) :
    Continuous (fun η : Metric.sphere (0 : V) 1 ↦ busemannGrad η q) := by
  have h1 : (fun η : Metric.sphere (0 : V) 1 ↦ busemannGrad η q) =
      (HyperboloidTangent.toModelEquiv q).symm.toContinuousLinearEquiv ∘
        (Prod.snd ∘ fun η ↦ ((busemannGrad η q).val : ℝ × V)) := funext fun η ↦ by
    apply (HyperboloidTangent.toModelEquiv q).injective
    change HyperboloidTangent.toModelEquiv q (busemannGrad η q) =
      (HyperboloidTangent.toModelEquiv q)
        ((HyperboloidTangent.toModelEquiv q).symm ((busemannGrad η q).val : ℝ × V).2)
    rw [(HyperboloidTangent.toModelEquiv q).apply_symm_apply, HyperboloidTangent.toModelEquiv_apply]
  rw [h1]
  exact (HyperboloidTangent.toModelEquiv q).symm.toContinuousLinearEquiv.continuous.comp
    (continuous_snd.comp (continuous_coe_busemannGrad q))

private theorem integrable_busemannCovarIntegrand (σ : Measure (Metric.sphere (0 : V) 1))
    [IsFiniteMeasure σ] (q : hyperboloid V) (v : HyperboloidTangent q) :
    Integrable (fun η ↦ ⟪v, busemannGrad η q⟫_ℝ • busemannGrad η q) σ :=
  Integrable.of_bound
    ((continuous_inner_busemannGrad q v).smul (continuous_busemannGrad q)).aestronglyMeasurable
    ‖v‖ (ae_of_all _ fun η ↦ by
      rw [norm_smul, Real.norm_eq_abs, norm_busemannGrad, mul_one]
      simpa [norm_busemannGrad] using abs_real_inner_le_norm v (busemannGrad η q))

/-- The symmetric covariance operator `K_q(v) = ∫ ⟪v, ∇B_η(q)⟫ ∇B_η(q) dσ(η)` on
`HyperboloidTangent q`. -/
def busemannCovarOp (σ : Measure (Metric.sphere (0 : V) 1)) [IsFiniteMeasure σ]
    (q : hyperboloid V) : HyperboloidTangent q →ₗ[ℝ] HyperboloidTangent q where
  toFun v := ∫ η, ⟪v, busemannGrad η q⟫_ℝ • busemannGrad η q ∂σ
  map_add' u v := by
    simp_rw [inner_add_left, add_smul]
    exact integral_add (integrable_busemannCovarIntegrand σ q u)
      (integrable_busemannCovarIntegrand σ q v)
  map_smul' c v := by
    simp only [inner_smul_left, RCLike.conj_to_real, mul_smul, integral_smul, RingHom.id_apply]

theorem inner_busemannCovarOp (σ : Measure (Metric.sphere (0 : V) 1)) [IsFiniteMeasure σ]
    (q : hyperboloid V) (v w : HyperboloidTangent q) :
    ⟪busemannCovarOp σ q v, w⟫_ℝ =
      ∫ η, ⟪v, busemannGrad η q⟫_ℝ * ⟪w, busemannGrad η q⟫_ℝ ∂σ := by
  change ⟪∫ η, ⟪v, busemannGrad η q⟫_ℝ • busemannGrad η q ∂σ, w⟫_ℝ = _
  rw [real_inner_comm]
  change (innerSL ℝ w) (∫ η, ⟪v, busemannGrad η q⟫_ℝ • busemannGrad η q ∂σ) = _
  rw [← (innerSL ℝ w).integral_comp_comm (integrable_busemannCovarIntegrand σ q v)]
  exact integral_congr_ae (ae_of_all _ fun η ↦ by
    change ⟪w, ⟪v, busemannGrad η q⟫_ℝ • busemannGrad η q⟫_ℝ = _
    rw [inner_smul_right])

theorem isSymmetric_busemannCovarOp (σ : Measure (Metric.sphere (0 : V) 1)) [IsFiniteMeasure σ]
    (q : hyperboloid V) : (busemannCovarOp σ q).IsSymmetric := fun u v ↦ by
  rw [inner_busemannCovarOp, real_inner_comm, inner_busemannCovarOp]
  exact integral_congr_ae (ae_of_all _ fun η ↦ mul_comm _ _)

theorem inner_busemannCovarOp_self_nonneg (σ : Measure (Metric.sphere (0 : V) 1))
    [IsFiniteMeasure σ] (q : hyperboloid V) (w : HyperboloidTangent q) :
    0 ≤ ⟪busemannCovarOp σ q w, w⟫_ℝ := by
  rw [inner_busemannCovarOp]; exact integral_nonneg fun η ↦ mul_self_nonneg _

theorem trace_busemannCovarOp (σ : Measure (Metric.sphere (0 : V) 1)) [IsProbabilityMeasure σ]
    (q : hyperboloid V) :
    LinearMap.trace ℝ (HyperboloidTangent q) (busemannCovarOp σ q) = 1 := by
  let b := stdOrthonormalBasis ℝ (HyperboloidTangent q)
  rw [trace_eq_sum_inner_orthonormalBasis b]
  have hterm : ∀ i, ⟪b i, busemannCovarOp σ q (b i)⟫_ℝ =
      ∫ η, ⟪b i, busemannGrad η q⟫_ℝ * ⟪b i, busemannGrad η q⟫_ℝ ∂σ := fun i ↦ by
    rw [real_inner_comm, inner_busemannCovarOp]
  simp_rw [hterm]
  have hint : ∀ i, Integrable
      (fun η ↦ ⟪b i, busemannGrad η q⟫_ℝ * ⟪b i, busemannGrad η q⟫_ℝ) σ := fun i ↦
    Integrable.of_bound
      ((continuous_inner_busemannGrad q (b i)).mul
        (continuous_inner_busemannGrad q (b i))).aestronglyMeasurable 1
      (ae_of_all _ fun η ↦ by
        rw [Real.norm_eq_abs, abs_mul, ← sq]
        have h := abs_real_inner_le_norm (b i) (busemannGrad η q)
        rw [b.orthonormal.1 i, norm_busemannGrad, mul_one] at h
        nlinarith [abs_nonneg ⟪b i, busemannGrad η q⟫_ℝ])
  rw [← integral_finsetSum _ fun i _ ↦ hint i]
  have hsum : (fun η : Metric.sphere (0 : V) 1 ↦
      ∑ i, ⟪b i, busemannGrad η q⟫_ℝ * ⟪b i, busemannGrad η q⟫_ℝ) = fun _ ↦ (1 : ℝ) :=
    funext fun η ↦ by
      have h := b.sum_sq_norm_inner_right (busemannGrad η q)
      simp only [Real.norm_eq_abs, sq_abs, norm_busemannGrad, one_pow] at h
      simpa only [sq] using h
  rw [hsum, integral_const, probReal_univ, one_smul]

theorem inner_id_sub_busemannCovarOp_pos {σ : Measure (Metric.sphere (0 : V) 1)}
    [IsProbabilityMeasure σ] (hσ : HasNoHeavyAtom σ) (q : hyperboloid V)
    {w : HyperboloidTangent q} (hw : w ≠ 0) :
    0 < ⟪w - busemannCovarOp σ q w, w⟫_ℝ := by
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u : HyperboloidTangent q := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have h1 : ⟪w - busemannCovarOp σ q w, w⟫_ℝ =
      ‖w‖ ^ 2 * ∫ η, (1 - ⟪u, busemannGrad η q⟫_ℝ ^ 2) ∂σ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, inner_busemannCovarOp]
    have hint2 : Integrable (fun η ↦ ⟪u, busemannGrad η q⟫_ℝ ^ 2) σ :=
      Integrable.of_bound ((continuous_inner_busemannGrad q u).pow 2).aestronglyMeasurable 1
        (ae_of_all _ fun η ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h := abs_real_inner_le_norm u (busemannGrad η q)
          rw [hu, norm_busemannGrad, mul_one] at h; nlinarith [abs_nonneg ⟪u, busemannGrad η q⟫_ℝ])
    rw [integral_sub (integrable_const 1) hint2, integral_const, probReal_univ, one_smul,
      mul_sub, mul_one, ← integral_const_mul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    dsimp only [u]; rw [inner_smul_left, RCLike.conj_to_real, mul_pow, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hnorm_pos.ne'), one_mul, sq]
  rw [h1]
  exact mul_pos (sq_pos_of_pos hnorm_pos) (integral_one_sub_inner_busemannGrad_sq_pos hσ q u hu)

private theorem integral_visualMeasure_eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (p : hyperboloid V) (φ : Metric.sphere (0 : V) 1 → E') :
    ∫ θ, φ θ ∂(visualMeasure p) = ∫ θ, visualDensity p θ • φ θ ∂(sphereProbMeasure V) := by
  have hmeas : Measurable (fun θ : Metric.sphere (0 : V) 1 ↦ ENNReal.ofReal (visualDensity p θ)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_busemann.comp
      (continuous_id.prodMk continuous_const)))).measurable.ennreal_ofReal
  rw [visualMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun θ ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (visualDensity_pos p θ).le])

private def bcgKernel (n : ℕ) (xy : V × V) (ab : V × V) : V :=
  (Real.sqrt (1 + ‖xy.1‖ ^ 2) - ⟪xy.1, ab.1⟫_ℝ) ^ (-((n - 1 : ℕ) : ℝ)) •
    (xy.2 - (Real.sqrt (1 + ‖xy.2‖ ^ 2) - ⟪xy.2, ab.2⟫_ℝ)⁻¹ • ab.2)

private def bcgGraphMeasure (f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1) :
    Measure (V × V) :=
  (sphereProbMeasure V).map (fun θ : Metric.sphere (0 : V) 1 ↦ ((θ : V), (f θ : V)))

private def bcgImplicitEq (f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1)
    (xy : V × V) : V :=
  ∫ z in (Metric.sphere (0 : V) 1 ×ˢ Metric.sphere (0 : V) 1),
    bcgKernel (Module.finrank ℝ V) xy z ∂(bcgGraphMeasure f)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem sqrt_one_add_norm_sq_sub_inner_pos (x a : V) (ha : ‖a‖ = 1) :
    0 < Real.sqrt (1 + ‖x‖ ^ 2) - ⟪x, a⟫_ℝ := by
  have hcs : ⟪x, a⟫_ℝ ≤ ‖x‖ := by simpa [ha] using real_inner_le_norm x a
  have hlt : ‖x‖ < Real.sqrt (1 + ‖x‖ ^ 2) :=
    calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
      _ < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (lt_one_add _)
  linarith

private theorem contDiff_bcgImplicitEq [Nontrivial V]
    {f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1} (hf : Measurable f) :
    ContDiff ℝ ∞ (bcgImplicitEq f) := by
  let k : Set (V × V) := Metric.sphere (0 : V) 1 ×ˢ Metric.sphere (0 : V) 1
  have hk : IsCompact k := (isCompact_sphere (0 : V) 1).prod (isCompact_sphere (0 : V) 1)
  have hmap_meas : Measurable (fun θ : Metric.sphere (0 : V) 1 ↦ ((θ : V), (f θ : V))) :=
    measurable_subtype_coe.prodMk (measurable_subtype_coe.comp hf)
  let _ : IsProbabilityMeasure (bcgGraphMeasure f) := by
    unfold bcgGraphMeasure
    exact (Measure.isProbabilityMeasure_map_iff hmap_meas.aemeasurable).mpr inferInstance
  have hK : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (bcgKernel (Module.finrank ℝ V)).uncurry
      (Set.univ ×ˢ k) := by
    rintro ⟨⟨x, y⟩, ⟨a, b⟩⟩ hp
    have ha : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2.1
    have hb : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2.2
    have hcd_x : ContDiffAt ℝ ∞ (fun q : (V × V) × (V × V) ↦ q.1.1) ((x, y), (a, b)) :=
      contDiffAt_fst.comp _ contDiffAt_fst
    have hcd_y : ContDiffAt ℝ ∞ (fun q : (V × V) × (V × V) ↦ q.1.2) ((x, y), (a, b)) :=
      contDiffAt_snd.comp _ contDiffAt_fst
    have hcd_a : ContDiffAt ℝ ∞ (fun q : (V × V) × (V × V) ↦ q.2.1) ((x, y), (a, b)) :=
      contDiffAt_fst.comp _ contDiffAt_snd
    have hcd_b : ContDiffAt ℝ ∞ (fun q : (V × V) × (V × V) ↦ q.2.2) ((x, y), (a, b)) :=
      contDiffAt_snd.comp _ contDiffAt_snd
    have hnsq : ∀ (g : (V × V) × (V × V) → V), ContDiffAt ℝ ∞ g ((x, y), (a, b)) →
        ContDiffAt ℝ ∞ (fun q ↦ Real.sqrt (1 + ‖g q‖ ^ 2)) ((x, y), (a, b)) := fun g hg ↦ by
      have h1 : (fun q ↦ Real.sqrt (1 + ‖g q‖ ^ 2)) = fun q ↦ Real.sqrt (1 + ⟪g q, g q⟫_ℝ) :=
        funext fun q ↦ by rw [real_inner_self_eq_norm_sq]
      rw [h1]; exact (contDiffAt_const.add (hg.inner ℝ hg)).sqrt
        (by rw [real_inner_self_eq_norm_sq]; positivity)
    have hcd1 := (hnsq _ hcd_x).sub (hcd_x.inner ℝ hcd_a)
    have hcd2 := (hnsq _ hcd_y).sub (hcd_y.inner ℝ hcd_b)
    exact ((hcd1.rpow_const_of_ne (sqrt_one_add_norm_sq_sub_inner_pos x a ha).ne').smul
      (hcd_y.sub ((hcd2.inv (sqrt_one_add_norm_sq_sub_inner_pos y b hb).ne').smul
        hcd_b))).contDiffWithinAt
  exact contDiffOn_univ.mp (ContDiffOn.parametric_integral (𝕜 := ℝ) (n := (⊤ : ℕ∞)) isOpen_univ hk
    Subset.rfl hK (measure_ne_top (bcgGraphMeasure f) k))

private theorem bcgImplicitEq_eq_integral [Nontrivial V]
    {f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1} (hf : Measurable f) (x y : V) :
    bcgImplicitEq f (x, y) =
      (∫ η, ((busemannGrad η (Hyperboloid.parametrization y)).val : ℝ × V)
        ∂((visualMeasure (Hyperboloid.parametrization x)).map f)).2 := by
  let k : Set (V × V) := Metric.sphere (0 : V) 1 ×ˢ Metric.sphere (0 : V) 1
  have hk_meas : MeasurableSet k :=
    (isClosed_sphere (x := (0 : V)) (ε := 1)).measurableSet.prod
      (isClosed_sphere (x := (0 : V)) (ε := 1)).measurableSet
  have hmap_meas : Measurable (fun θ : Metric.sphere (0 : V) 1 ↦ ((θ : V), (f θ : V))) :=
    measurable_subtype_coe.prodMk (measurable_subtype_coe.comp hf)
  have hcompl : bcgGraphMeasure f kᶜ = 0 := by
    rw [bcgGraphMeasure, Measure.map_apply hmap_meas hk_meas.compl]
    have hemp : (fun θ : Metric.sphere (0 : V) 1 ↦ ((θ : V), (f θ : V))) ⁻¹' kᶜ = ∅ := by
      ext θ; simp [k]
    rw [hemp, measure_empty]
  have hrest : (bcgGraphMeasure f).restrict k = bcgGraphMeasure f :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hcompl)
  rw [bcgImplicitEq, hrest]
  have hK_aem : AEStronglyMeasurable (bcgKernel (Module.finrank ℝ V) (x, y))
      (bcgGraphMeasure f) := by
    have hcont : ContinuousOn (bcgKernel (Module.finrank ℝ V) (x, y)) k := fun ab hab ↦ by
      have ha : ‖ab.1‖ = 1 := mem_sphere_zero_iff_norm.mp hab.1
      have hb : ‖ab.2‖ = 1 := mem_sphere_zero_iff_norm.mp hab.2
      have h1 : ContinuousAt (fun z : V × V ↦ Real.sqrt (1 + ‖x‖ ^ 2) - ⟪x, z.1⟫_ℝ) ab :=
        continuousAt_const.sub (continuousAt_const.inner continuousAt_fst)
      have h2 : ContinuousAt (fun z : V × V ↦ Real.sqrt (1 + ‖y‖ ^ 2) - ⟪y, z.2⟫_ℝ) ab :=
        continuousAt_const.sub (continuousAt_const.inner continuousAt_snd)
      exact ((h1.rpow_const (Or.inl (sqrt_one_add_norm_sq_sub_inner_pos x ab.1 ha).ne')).smul
        (continuousAt_const.sub
          ((h2.inv₀ (sqrt_one_add_norm_sq_sub_inner_pos y ab.2 hb).ne').smul
            continuousAt_snd))).continuousWithinAt
    exact hrest ▸ hcont.aestronglyMeasurable hk_meas
  rw [bcgGraphMeasure, integral_map hmap_meas.aemeasurable hK_aem]
  have hker_eq : (fun θ : Metric.sphere (0 : V) 1 ↦
      bcgKernel (Module.finrank ℝ V) (x, y) ((θ : V), (f θ : V))) =
      fun θ ↦ visualDensity (Hyperboloid.parametrization x) θ •
        ((busemannGrad (f θ) (Hyperboloid.parametrization y)).val : ℝ × V).2 :=
    funext fun θ ↦ by
      simp only [bcgKernel, visualDensity_eq_rpow, coe_busemannGrad,
        Hyperboloid.coe_parametrization, lorentzForm_apply, mul_one, neg_sub, Prod.snd_sub,
        Prod.smul_snd]
  rw [hker_eq, ← integral_visualMeasure_eq]
  have hm : AEStronglyMeasurable
      (fun η : Metric.sphere (0 : V) 1 ↦
        ((busemannGrad η (Hyperboloid.parametrization y)).val : ℝ × V).2)
      ((visualMeasure (Hyperboloid.parametrization x)).map f) :=
    (continuous_snd.comp (continuous_coe_busemannGrad
      (Hyperboloid.parametrization y))).aestronglyMeasurable
  rw [← integral_map hf.aemeasurable hm]
  let _ : IsProbabilityMeasure ((visualMeasure (Hyperboloid.parametrization x)).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  exact (ContinuousLinearMap.snd ℝ ℝ V).integral_comp_comm
    (integrable_coe_busemannGrad _ (Hyperboloid.parametrization y))

private theorem bcgImplicitEq_eq_zero_iff [Nontrivial V]
    {f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1} (hf : Measurable f)
    (hnoatom : ∀ p : hyperboloid V, HasNoHeavyAtom ((visualMeasure p).map f)) (x y : V) :
    bcgImplicitEq f (x, y) = 0 ↔ y = bcgMapCoord f x := by
  set p := Hyperboloid.parametrization x; set q := Hyperboloid.parametrization y
  let _ : IsProbabilityMeasure ((visualMeasure p).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hmem : (∫ η, ((busemannGrad η q).val : ℝ × V) ∂((visualMeasure p).map f)) ∈
      Hyperboloid.tangent q := mem_tangent_of_lorentzForm_eq_zero <| by
    rw [← (lorentzForm (q : ℝ × V)).integral_comp_comm (integrable_coe_busemannGrad _ q)]
    have h0 : (fun η : Metric.sphere (0 : V) 1 ↦
        lorentzForm (q : ℝ × V) ((busemannGrad η q).val : ℝ × V)) = fun _ ↦ 0 :=
      funext fun η ↦ Hyperboloid.lorentzForm_eq_zero_of_mem_tangent q (busemannGrad η q).val.2
    rw [h0, integral_zero]
  rw [bcgImplicitEq_eq_integral hf x y]
  constructor
  · intro h0
    have hI0 : (∫ η, ((busemannGrad η q).val : ℝ × V) ∂((visualMeasure p).map f)) = 0 := by
      have hI : (⟨_, hmem⟩ : Hyperboloid.tangent q) = 0 :=
        (Hyperboloid.tangentEquiv q).injective (by
          rw [Hyperboloid.tangentEquiv_apply, map_zero]; exact h0)
      exact congrArg Subtype.val hI
    have hq_eq : q = bcgMap f p := eq_barycenter_of_integral_busemannGrad_eq_zero (hnoatom p) hI0
    have h2 := congrArg (fun r : hyperboloid V ↦ (r : ℝ × V).2) hq_eq
    simpa only [q, p, bcgMapCoord_def, Hyperboloid.coe_parametrization] using h2
  · intro hy
    have hq_eq : q = bcgMap f p := by rw [show q = Hyperboloid.parametrization y from rfl, hy]
                                      exact parametrization_bcgMapCoord f x
    change (∫ η, ((busemannGrad η q).val : ℝ × V) ∂((visualMeasure p).map f)).2 = 0
    rw [hq_eq, bcgMap_def, integral_busemannGrad_barycenter (hnoatom p), Prod.snd_zero]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem hasDerivAt_hypGeodesic_snd (r : hyperboloid V) (u : HyperboloidTangent r)
    (hu : ‖u‖ = 1) :
    HasDerivAt (fun t : ℝ ↦ (hypGeodesic r u hu t : ℝ × V).2)
      (HyperboloidTangent.toModelEquiv r u) 0 := by
  have h := ((Real.hasDerivAt_cosh 0).smul_const (r : ℝ × V)).add
    ((Real.hasDerivAt_sinh 0).smul_const (u.val : ℝ × V))
  have h2 := (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt.comp_hasDerivAt 0 h
  have hfun : (⇑(ContinuousLinearMap.snd ℝ ℝ V) ∘
      ((fun y ↦ Real.cosh y • (r : ℝ × V)) + fun y ↦ Real.sinh y • (u.val : ℝ × V))) =
      fun t ↦ (hypGeodesic r u hu t : ℝ × V).2 := rfl
  rw [hfun] at h2
  exact h2.congr_deriv (by
    simp only [ContinuousLinearMap.coe_snd', Real.sinh_zero, Real.cosh_zero, zero_smul, one_smul,
      zero_add, HyperboloidTangent.toModelEquiv_apply])

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem hasDerivAt_busemannGrad_hypGeodesic (η : Metric.sphere (0 : V) 1)
    (q : hyperboloid V) (v : HyperboloidTangent q) (hv : ‖v‖ = 1) (t : ℝ) :
    let a := -lorentzForm (q : ℝ × V) (1, (η : V))
    let b := -lorentzForm (v.val : ℝ × V) (1, (η : V))
    let D : ℝ → ℝ × V := fun s ↦
      (Real.sinh s • (q : ℝ × V) + Real.cosh s • (v.val : ℝ × V)) +
        ((a * Real.sinh s + b * Real.cosh s) / (a * Real.cosh s + b * Real.sinh s) ^ 2) •
          ((1 : ℝ), (η : V))
    HasDerivAt (fun s ↦ ((busemannGrad η (hypGeodesic q v hv s)).val : ℝ × V)) (D t) t := by
  set a := -lorentzForm (q : ℝ × V) (1, (η : V)); set b := -lorentzForm (v.val : ℝ × V) (1, (η : V))
  have hden_eq : ∀ s : ℝ, -lorentzForm (hypGeodesic q v hv s : ℝ × V) (1, (η : V)) =
      a * Real.cosh s + b * Real.sinh s := fun s ↦ by
    change -lorentzForm (Real.cosh s • (q : ℝ × V) + Real.sinh s • (v.val : ℝ × V))
      (1, (η : V)) = _
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, a, b]; ring
  have hden_pos : ∀ s : ℝ, 0 < a * Real.cosh s + b * Real.sinh s := fun s ↦
    hden_eq s ▸ neg_lorentzForm_lightlike_pos η (hypGeodesic q v hv s)
  have hcurve : HasDerivAt (fun s ↦ (hypGeodesic q v hv s : ℝ × V))
      (Real.sinh t • (q : ℝ × V) + Real.cosh t • (v.val : ℝ × V)) t :=
    ((Real.hasDerivAt_cosh t).smul_const (q : ℝ × V)).add
      ((Real.hasDerivAt_sinh t).smul_const (v.val : ℝ × V))
  have hden_d : HasDerivAt (fun s ↦ a * Real.cosh s + b * Real.sinh s)
      (a * Real.sinh t + b * Real.cosh t) t :=
    ((Real.hasDerivAt_cosh t).const_mul a).add ((Real.hasDerivAt_sinh t).const_mul b)
  have hinv_d : HasDerivAt (fun s ↦ (a * Real.cosh s + b * Real.sinh s)⁻¹)
      (-(a * Real.sinh t + b * Real.cosh t) / (a * Real.cosh t + b * Real.sinh t) ^ 2) t :=
    (hden_d.inv (hden_pos t).ne').congr_deriv (by rw [neg_div])
  have heq : (fun s ↦ ((busemannGrad η (hypGeodesic q v hv s)).val : ℝ × V)) =
      fun s ↦ (hypGeodesic q v hv s : ℝ × V) -
        (a * Real.cosh s + b * Real.sinh s)⁻¹ • ((1 : ℝ), (η : V)) :=
    funext fun s ↦ by rw [coe_busemannGrad, hden_eq s]
  rw [heq]
  exact (hcurve.sub (hinv_d.smul_const ((1 : ℝ), (η : V)))).congr_deriv
    (by rw [neg_div, neg_smul, sub_neg_eq_add])

private theorem fderiv_bcgImplicitEq_snd [Nontrivial V]
    {f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1} (hf : Measurable f)
    (hnoatom : ∀ p : hyperboloid V, HasNoHeavyAtom ((visualMeasure p).map f))
    (x₀ : V) (v : HyperboloidTangent (bcgMap f (Hyperboloid.parametrization x₀))) :
    let _ : IsProbabilityMeasure ((visualMeasure (Hyperboloid.parametrization x₀)).map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    fderiv ℝ (bcgImplicitEq f) (x₀, bcgMapCoord f x₀)
        (0, HyperboloidTangent.toModelEquiv _ v) =
      HyperboloidTangent.toModelEquiv _
        (v - busemannCovarOp ((visualMeasure (Hyperboloid.parametrization x₀)).map f)
          (bcgMap f (Hyperboloid.parametrization x₀)) v) := by
  dsimp only
  let p := Hyperboloid.parametrization x₀; let y₀ := bcgMapCoord f x₀; let q := bcgMap f p
  have hqy : Hyperboloid.parametrization y₀ = q := parametrization_bcgMapCoord f x₀
  let σ := (visualMeasure p).map f
  let _ : IsProbabilityMeasure σ :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  suffices hunit : ∀ u : HyperboloidTangent q, ‖u‖ = 1 →
      fderiv ℝ (bcgImplicitEq f) (x₀, y₀) (0, HyperboloidTangent.toModelEquiv q u) =
        HyperboloidTangent.toModelEquiv q (u - busemannCovarOp σ q u) by
    by_cases hv : v = 0
    · rw [hv, map_zero, map_zero, sub_self, map_zero]
      change fderiv ℝ (bcgImplicitEq f) (x₀, y₀) (0 : V × V) = 0; rw [map_zero]
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : HyperboloidTangent q := ‖v‖⁻¹ • v
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      have hvu : v = ‖v‖ • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      calc fderiv ℝ (bcgImplicitEq f) (x₀, y₀) (0, HyperboloidTangent.toModelEquiv q v)
          = fderiv ℝ (bcgImplicitEq f) (x₀, y₀)
              (‖v‖ • (0, HyperboloidTangent.toModelEquiv q u)) := by
              rw [Prod.smul_mk, smul_zero, ← map_smul, ← hvu]
        _ = ‖v‖ • HyperboloidTangent.toModelEquiv q (u - busemannCovarOp σ q u) := by
              rw [map_smul, hunit u hu]
        _ = HyperboloidTangent.toModelEquiv q (v - busemannCovarOp σ q v) := by
              rw [← map_smul, smul_sub, ← map_smul, ← hvu]
  intro u hu
  let γ : ℝ → V := fun t ↦ (hypGeodesic q u hu t : ℝ × V).2
  have hγ0 : γ 0 = y₀ := by
    dsimp only [γ]; rw [hypGeodesic_zero, ← hqy, Hyperboloid.coe_parametrization]
  have hG_diff : HasFDerivAt (bcgImplicitEq f) (fderiv ℝ (bcgImplicitEq f) (x₀, y₀)) (x₀, γ 0) := by
    rw [hγ0]; exact ((contDiff_bcgImplicitEq hf).differentiable (by simp) (x₀, y₀)).hasFDerivAt
  have hpair_d : HasDerivAt (fun t ↦ (x₀, γ t)) (0, HyperboloidTangent.toModelEquiv q u) 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) x₀).hasFDerivAt.prodMk
      (hasDerivAt_hypGeodesic_snd q u hu).hasFDerivAt).hasDerivAt
  have hLHS : HasDerivAt (fun t ↦ bcgImplicitEq f (x₀, γ t))
      (fderiv ℝ (bcgImplicitEq f) (x₀, y₀) (0, HyperboloidTangent.toModelEquiv q u)) 0 := by
    simpa only [Function.comp_def] using hG_diff.comp_hasDerivAt 0 hpair_d
  have hG_eq : (fun t ↦ bcgImplicitEq f (x₀, γ t)) =
      fun t ↦ ∫ η, ((busemannGrad η (hypGeodesic q u hu t)).val : ℝ × V).2 ∂σ := funext fun t ↦ by
    have hpγ : Hyperboloid.parametrization (γ t) = hypGeodesic q u hu t := by
      dsimp only [γ]; rw [← Hyperboloid.parametrization_symm_apply]
      exact Hyperboloid.parametrization.apply_symm_apply _
    rw [bcgImplicitEq_eq_integral hf x₀ (γ t), hpγ]
    exact ((ContinuousLinearMap.snd ℝ ℝ V).integral_comp_comm
      (integrable_coe_busemannGrad σ (hypGeodesic q u hu t))).symm
  let a : Metric.sphere (0 : V) 1 → ℝ := fun η ↦ -lorentzForm (q : ℝ × V) (1, (η : V))
  let b : Metric.sphere (0 : V) 1 → ℝ := fun η ↦ -lorentzForm (u.val : ℝ × V) (1, (η : V))
  let D : ℝ → Metric.sphere (0 : V) 1 → V := fun s η ↦
    ((Real.sinh s • (q : ℝ × V) + Real.cosh s • (u.val : ℝ × V)) +
      ((a η * Real.sinh s + b η * Real.cosh s) /
        (a η * Real.cosh s + b η * Real.sinh s) ^ 2) • ((1 : ℝ), (η : V))).2
  have ha_cont : Continuous a :=
    ((lorentzForm (q : ℝ × V)).continuous.comp (continuous_const.prodMk continuous_subtype_val)).neg
  have hb_cont : Continuous b :=
    ((lorentzForm (u.val : ℝ × V)).continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).neg
  have hden_pos : ∀ s η, 0 < a η * Real.cosh s + b η * Real.sinh s := fun s η ↦ by
    have heq : -lorentzForm (hypGeodesic q u hu s : ℝ × V) (1, (η : V)) =
        a η * Real.cosh s + b η * Real.sinh s := by
      change -lorentzForm (Real.cosh s • (q : ℝ × V) + Real.sinh s • (u.val : ℝ × V))
        (1, (η : V)) = _
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, a, b]; ring
    rw [← heq]; exact neg_lorentzForm_lightlike_pos η (hypGeodesic q u hu s)
  have hD_cont : Continuous (fun r : ℝ × Metric.sphere (0 : V) 1 ↦ D r.1 r.2) := by
    have h1 : Continuous (fun r : ℝ × Metric.sphere (0 : V) 1 ↦
        Real.sinh r.1 • (q : ℝ × V) + Real.cosh r.1 • (u.val : ℝ × V)) :=
      ((Real.continuous_sinh.comp continuous_fst).smul continuous_const).add
        ((Real.continuous_cosh.comp continuous_fst).smul continuous_const)
    have hnum : Continuous (fun r : ℝ × Metric.sphere (0 : V) 1 ↦
        a r.2 * Real.sinh r.1 + b r.2 * Real.cosh r.1) :=
      ((ha_cont.comp continuous_snd).mul (Real.continuous_sinh.comp continuous_fst)).add
        ((hb_cont.comp continuous_snd).mul (Real.continuous_cosh.comp continuous_fst))
    have hden : Continuous (fun r : ℝ × Metric.sphere (0 : V) 1 ↦
        a r.2 * Real.cosh r.1 + b r.2 * Real.sinh r.1) :=
      ((ha_cont.comp continuous_snd).mul (Real.continuous_cosh.comp continuous_fst)).add
        ((hb_cont.comp continuous_snd).mul (Real.continuous_sinh.comp continuous_fst))
    exact continuous_snd.comp (h1.add ((hnum.div (hden.pow 2)
      fun r ↦ pow_ne_zero 2 (hden_pos r.1 r.2).ne').smul
        (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))))
  have hcomp_prod : IsCompact
      (Metric.closedBall (0 : ℝ) 1 ×ˢ (Set.univ : Set (Metric.sphere (0 : V) 1))) :=
    (isCompact_closedBall (0 : ℝ) 1).prod
      (by simpa using (isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : V) 1)))
  obtain ⟨C, hC⟩ := hcomp_prod.exists_bound_of_continuousOn hD_cont.continuousOn
  have hRHS := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s η ↦ ((busemannGrad η (hypGeodesic q u hu s)).val : ℝ × V).2)
    (F' := D) (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun s ↦
      (continuous_snd.comp (continuous_coe_busemannGrad _)).aestronglyMeasurable)
    ((ContinuousLinearMap.snd ℝ ℝ V).integrable_comp (integrable_coe_busemannGrad σ _))
    (hD_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun η s hs ↦ hC (s, η) ⟨Metric.ball_subset_closedBall hs, Set.mem_univ _⟩)
    (integrable_const C)
    (ae_of_all _ fun η s _ ↦
      (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_busemannGrad_hypGeodesic η q u hu s))).2
  rw [← hG_eq] at hRHS; rw [hLHS.unique hRHS]
  have hD0 : ∀ η, D 0 η =
      ((u.val : ℝ × V).2 - ⟪u, busemannGrad η q⟫_ℝ • ((busemannGrad η q).val : ℝ × V).2) +
        ⟪u, busemannGrad η q⟫_ℝ • (q : ℝ × V).2 := fun η ↦ by
    dsimp only [D]
    simp only [Real.sinh_zero, Real.cosh_zero, mul_zero, zero_add, mul_one, add_zero, zero_smul,
      one_smul, Prod.snd_add, Prod.smul_snd, coe_busemannGrad, Prod.snd_sub, smul_sub,
      inner_busemannGrad, smul_smul]
    have hcoeff : b η / a η ^ 2 = b η / a η * (a η)⁻¹ := by
      field_simp [(neg_lorentzForm_lightlike_pos η q).ne']
    change (u.val : ℝ × V).2 + (b η / a η ^ 2) • (η : V) =
      ((u.val : ℝ × V).2 - ((b η / a η) • (q : ℝ × V).2 - (b η / a η * (a η)⁻¹) • (η : V))) +
        (b η / a η) • (q : ℝ × V).2
    rw [hcoeff]; abel
  have hq_zero : ∫ η, ⟪u, busemannGrad η q⟫_ℝ • (q : ℝ × V).2 ∂σ = 0 := by
    rw [integral_smul_const]
    have hbar0 : ∫ η, ⟪u, busemannGrad η q⟫_ℝ ∂σ = 0 := by
      change ∫ η, lorentzForm (u.val : ℝ × V) ((busemannGrad η q).val : ℝ × V) ∂σ = 0
      rw [(lorentzForm (u.val : ℝ × V)).integral_comp_comm (integrable_coe_busemannGrad σ q)]
      change (lorentzForm (u.val : ℝ × V))
        (∫ η, ((busemannGrad η (barycenter ((visualMeasure p).map f))).val : ℝ × V)
          ∂((visualMeasure p).map f)) = 0
      rw [integral_busemannGrad_barycenter (hnoatom p), map_zero]
    rw [hbar0, zero_smul]
  have heq_f : (fun η ↦ ⟪u, busemannGrad η q⟫_ℝ • ((busemannGrad η q).val : ℝ × V).2) =
      fun η ↦ (HyperboloidTangent.toModelEquiv q).toContinuousLinearEquiv.toContinuousLinearMap
        (⟪u, busemannGrad η q⟫_ℝ • busemannGrad η q) := funext fun η ↦ by
    change _ = HyperboloidTangent.toModelEquiv q (⟪u, busemannGrad η q⟫_ℝ • busemannGrad η q)
    rw [map_smul, HyperboloidTangent.toModelEquiv_apply]
  have hint1 : Integrable
      (fun η ↦ ⟪u, busemannGrad η q⟫_ℝ • ((busemannGrad η q).val : ℝ × V).2) σ :=
    heq_f ▸ ((HyperboloidTangent.toModelEquiv q).toContinuousLinearEquiv.toContinuousLinearMap
      |>.integrable_comp (integrable_busemannCovarIntegrand σ q u))
  have hint2 : Integrable (fun η ↦ ⟪u, busemannGrad η q⟫_ℝ • (q : ℝ × V).2) σ :=
    (Integrable.of_bound (continuous_inner_busemannGrad q u).aestronglyMeasurable 1
      (ae_of_all _ fun η ↦ by
        rw [Real.norm_eq_abs]; have h := abs_real_inner_le_norm u (busemannGrad η q)
        rwa [hu, norm_busemannGrad, mul_one] at h)).smul_const _
  have hsub_int : Integrable
      (fun η ↦ (u.val : ℝ × V).2 - ⟪u, busemannGrad η q⟫_ℝ • ((busemannGrad η q).val : ℝ × V).2)
      σ := (integrable_const _).sub hint1
  simp_rw [hD0]
  rw [integral_add hsub_int hint2, hq_zero, add_zero, integral_sub (integrable_const _) hint1,
    integral_const, probReal_univ, one_smul, map_sub, HyperboloidTangent.toModelEquiv_apply]
  congr 1; rw [heq_f]
  exact (HyperboloidTangent.toModelEquiv
    q).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    (integrable_busemannCovarIntegrand σ q u)

private theorem fderiv_bcgImplicitEq_fst [Nontrivial V]
    {f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1} (hf : Measurable f)
    (x₀ : V) (u : HyperboloidTangent (Hyperboloid.parametrization x₀)) :
    let p := Hyperboloid.parametrization x₀
    let q := bcgMap f p
    fderiv ℝ (bcgImplicitEq f) (x₀, bcgMapCoord f x₀)
        (HyperboloidTangent.toModelEquiv p u, 0) =
      -((Module.finrank ℝ V - 1 : ℕ) : ℝ) •
        (∫ θ, ⟪u, busemannGrad θ p⟫_ℝ • ((busemannGrad (f θ) q).val : ℝ × V).2
          ∂(visualMeasure p)) := by
  dsimp only
  let p := Hyperboloid.parametrization x₀; let y₀ := bcgMapCoord f x₀; let q := bcgMap f p
  have hqy : Hyperboloid.parametrization y₀ = q := parametrization_bcgMapCoord f x₀
  suffices hunit : ∀ z : HyperboloidTangent p, ‖z‖ = 1 →
      fderiv ℝ (bcgImplicitEq f) (x₀, y₀) (HyperboloidTangent.toModelEquiv p z, 0) =
        -((Module.finrank ℝ V - 1 : ℕ) : ℝ) •
          (∫ θ, ⟪z, busemannGrad θ p⟫_ℝ • ((busemannGrad (f θ) q).val : ℝ × V).2
            ∂(visualMeasure p)) by
    by_cases hu : u = 0
    · rw [hu, map_zero]
      simp only [inner_zero_left, zero_smul, integral_zero, smul_zero]
      change fderiv ℝ (bcgImplicitEq f) (x₀, y₀) (0 : V × V) = 0; rw [map_zero]
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let z : HyperboloidTangent p := ‖u‖⁻¹ • u
      have hz : ‖z‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      have huz : u = ‖u‖ • z := by
        dsimp only [z]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      rw [huz, map_smul,
        show (‖u‖ • HyperboloidTangent.toModelEquiv p z, (0 : V)) =
          ‖u‖ • (HyperboloidTangent.toModelEquiv p z, (0 : V)) by simp,
        map_smul, hunit z hz]
      simp_rw [inner_smul_left, RCLike.conj_to_real, mul_smul, integral_smul]; rw [smul_comm]
  intro z hz
  let γ : ℝ → V := fun t ↦ (hypGeodesic p z hz t : ℝ × V).2
  have hγ0 : γ 0 = x₀ := by dsimp only [γ]; rw [hypGeodesic_zero, Hyperboloid.coe_parametrization]
  have hG_diff : HasFDerivAt (bcgImplicitEq f) (fderiv ℝ (bcgImplicitEq f) (x₀, y₀)) (γ 0, y₀) := by
    rw [hγ0]; exact ((contDiff_bcgImplicitEq hf).differentiable (by simp) (x₀, y₀)).hasFDerivAt
  have hpair_d : HasDerivAt (fun t ↦ (γ t, y₀)) (HyperboloidTangent.toModelEquiv p z, 0) 0 := by
    simpa using ((hasDerivAt_hypGeodesic_snd p z hz).hasFDerivAt.prodMk
      (hasDerivAt_const (0 : ℝ) y₀).hasFDerivAt).hasDerivAt
  have hLHS : HasDerivAt (fun t ↦ bcgImplicitEq f (γ t, y₀))
      (fderiv ℝ (bcgImplicitEq f) (x₀, y₀) (HyperboloidTangent.toModelEquiv p z, 0)) 0 := by
    simpa only [Function.comp_def] using hG_diff.comp_hasDerivAt 0 hpair_d
  have hG_eq : (fun t ↦ bcgImplicitEq f (γ t, y₀)) =
      fun t ↦ ∫ θ, visualDensity (hypGeodesic p z hz t) θ •
        ((busemannGrad (f θ) q).val : ℝ × V).2 ∂(sphereProbMeasure V) := funext fun t ↦ by
    have hpγ : Hyperboloid.parametrization (γ t) = hypGeodesic p z hz t := by
      dsimp only [γ]; rw [← Hyperboloid.parametrization_symm_apply]
      exact Hyperboloid.parametrization.apply_symm_apply _
    rw [bcgImplicitEq_eq_integral hf (γ t) y₀, hpγ, hqy]
    let _ : IsProbabilityMeasure ((visualMeasure (hypGeodesic p z hz t)).map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    change (ContinuousLinearMap.snd ℝ ℝ V)
        (∫ η, ((busemannGrad η q).val : ℝ × V) ∂((visualMeasure (hypGeodesic p z hz t)).map f)) = _
    rw [← (ContinuousLinearMap.snd ℝ ℝ V).integral_comp_comm (integrable_coe_busemannGrad _ q)]
    have hm : AEStronglyMeasurable
        (fun η : Metric.sphere (0 : V) 1 ↦ ((busemannGrad η q).val : ℝ × V).2)
        ((visualMeasure (hypGeodesic p z hz t)).map f) :=
      (continuous_snd.comp (continuous_coe_busemannGrad q)).aestronglyMeasurable
    change (∫ η, ((busemannGrad η q).val : ℝ × V).2
      ∂((visualMeasure (hypGeodesic p z hz t)).map f)) = _
    rw [integral_map hf.aemeasurable hm, integral_visualMeasure_eq]
  set c : ℝ := -((Module.finrank ℝ V - 1 : ℕ) : ℝ)
  let a : Metric.sphere (0 : V) 1 → ℝ := fun θ ↦ -lorentzForm (p : ℝ × V) (1, (θ : V))
  let b : Metric.sphere (0 : V) 1 → ℝ := fun θ ↦ -lorentzForm (z.val : ℝ × V) (1, (θ : V))
  let f' : ℝ → Metric.sphere (0 : V) 1 → ℝ := fun s θ ↦
    (a θ * Real.sinh s + b θ * Real.cosh s) / (a θ * Real.cosh s + b θ * Real.sinh s)
  let D : ℝ → Metric.sphere (0 : V) 1 → V := fun s θ ↦
    (c * f' s θ * visualDensity (hypGeodesic p z hz s) θ) •
      ((busemannGrad (f θ) q).val : ℝ × V).2
  have hcomp_sph : IsCompact (Set.univ : Set (Metric.sphere (0 : V) 1)) := by
    simpa using (isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : V) 1))
  obtain ⟨Cg, hCg⟩ := hcomp_sph.exists_bound_of_continuousOn
    (continuous_snd.comp (continuous_coe_busemannGrad q)).continuousOn
  have hvis_bound : ∀ s ∈ Metric.ball (0 : ℝ) 1, ∀ θ : Metric.sphere (0 : V) 1,
      visualDensity (hypGeodesic p z hz s) θ ≤
        Real.exp (|c| * (Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) p + 1)) := by
    intro s hs θ
    have hs1 : |s| ≤ 1 := by
      have h := Metric.mem_ball.mp hs; rw [dist_zero_right, Real.norm_eq_abs] at h; exact h.le
    have hdist_le : Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) (hypGeodesic p z hz s) ≤
        Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) p + 1 := by
      have htri := Hyperboloid.hyperboloidDist_triangle (hyperboloidBasePoint V) p
        (hypGeodesic p z hz s)
      have hps : Hyperboloid.hyperboloidDist p (hypGeodesic p z hz s) = |s| := by
        have hcosh : Real.cosh (Hyperboloid.hyperboloidDist p (hypGeodesic p z hz s)) =
            Real.cosh |s| := by
          rw [Hyperboloid.cosh_hyperboloidDist, Real.cosh_abs]
          change -lorentzForm (p : ℝ × V)
            (Real.cosh s • (p : ℝ × V) + Real.sinh s • (z.val : ℝ × V)) = _
          simp only [map_add, map_smul, Hyperboloid.lorentzForm_self_eq_neg_one,
            Hyperboloid.lorentzForm_eq_zero_of_mem_tangent p z.val.property, smul_eq_mul,
            mul_zero, add_zero]; ring
        exact Real.cosh_strictMonoOn.injOn (Hyperboloid.hyperboloidDist_nonneg _ _) (abs_nonneg s)
          hcosh
      linarith
    rw [visualDensity_def]; refine Real.exp_le_exp.mpr ?_
    have habs := abs_busemann_le_hyperboloidDist θ (hypGeodesic p z hz s)
    calc c * busemann θ (hypGeodesic p z hz s)
        ≤ |c * busemann θ (hypGeodesic p z hz s)| := le_abs_self _
      _ = |c| * |busemann θ (hypGeodesic p z hz s)| := abs_mul _ _
      _ ≤ |c| * (Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) p + 1) :=
          mul_le_mul_of_nonneg_left (habs.trans hdist_le) (abs_nonneg c)
  have hmeas_g : Measurable (fun θ : Metric.sphere (0 : V) 1 ↦
      ((busemannGrad (f θ) q).val : ℝ × V).2) :=
    (continuous_snd.comp (continuous_coe_busemannGrad q)).measurable.comp hf
  have hmeas_vis : ∀ s, Continuous (fun θ : Metric.sphere (0 : V) 1 ↦
      visualDensity (hypGeodesic p z hz s) θ) := fun s ↦
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_busemann.comp (continuous_id.prodMk continuous_const)))
  have hmeas_f'0 : Continuous (f' 0) := by
    have : f' 0 = fun θ ↦ ⟪z, busemannGrad θ p⟫_ℝ := funext fun θ ↦ by
      simp [f', inner_busemannGrad, a, b]
    rw [this]; exact continuous_inner_busemannGrad p z
  have hRHS := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s θ ↦ visualDensity (hypGeodesic p z hz s) θ •
      ((busemannGrad (f θ) q).val : ℝ × V).2)
    (F' := D) (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun s ↦ ((hmeas_vis s).measurable.smul hmeas_g).aestronglyMeasurable)
    (Integrable.of_bound (((hmeas_vis 0).measurable.smul hmeas_g).aestronglyMeasurable)
      (Real.exp (|c| * (Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) p + 1)) * Cg)
      (ae_of_all _ fun θ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (visualDensity_pos _ _)]
        exact mul_le_mul (hvis_bound 0 (Metric.mem_ball_self zero_lt_one) θ)
          (hCg (f θ) (Set.mem_univ _)) (norm_nonneg _) (Real.exp_pos _).le))
    (((continuous_const.mul hmeas_f'0).mul
      (hmeas_vis 0)).measurable.smul hmeas_g).aestronglyMeasurable
    (ae_of_all _ fun θ s hs ↦ by
      dsimp only [D]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (visualDensity_pos _ _)]
      have hf'1 : |f' s θ| ≤ 1 := (hasDerivAt_busemann_hypGeodesic θ p z hz s).2.2.1
      have h1 : |c| * |f' s θ| * visualDensity (hypGeodesic p z hz s) θ ≤
          |c| * Real.exp (|c| * (Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) p + 1)) := by
        have h1a : |c| * |f' s θ| ≤ |c| := by nlinarith [abs_nonneg c]
        exact mul_le_mul h1a (hvis_bound s hs θ) (visualDensity_pos _ _).le (abs_nonneg c)
      exact mul_le_mul h1 (hCg (f θ) (Set.mem_univ _)) (norm_nonneg _)
        (mul_nonneg (abs_nonneg c) (Real.exp_pos _).le))
    (integrable_const (μ := sphereProbMeasure V) (|c| * Real.exp (|c| *
      (Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) p + 1)) * Cg))
    (ae_of_all _ fun θ s _ ↦ by
      have hd_bus := (hasDerivAt_busemann_hypGeodesic θ p z hz s).1
      have hd_vis : HasDerivAt (fun t ↦ visualDensity (hypGeodesic p z hz t) θ)
          (c * f' s θ * visualDensity (hypGeodesic p z hz s) θ) s :=
        ((hd_bus.const_mul c).exp).congr_deriv (by rw [visualDensity_def]; ring)
      exact hd_vis.smul_const ((busemannGrad (f θ) q).val : ℝ × V).2)).2
  rw [← hG_eq] at hRHS; rw [hLHS.unique hRHS]
  have hD0 : (fun θ ↦ D 0 θ) = fun θ ↦
      c • (visualDensity p θ •
        (⟪z, busemannGrad θ p⟫_ℝ • ((busemannGrad (f θ) q).val : ℝ × V).2)) :=
    funext fun θ ↦ by
      dsimp only [D]; rw [hypGeodesic_zero, smul_smul, smul_smul]; congr 1
      simp only [f', Real.sinh_zero, mul_zero, zero_add, Real.cosh_zero, mul_one, add_zero,
        inner_busemannGrad, a, b]; ring
  rw [hD0, integral_smul, integral_visualMeasure_eq]

/-- **Infinite smoothness of the BCG natural map** in hyperboloid spatial coordinates `V → V`. -/
theorem contDiff_bcgMapCoord [Nontrivial V]
    {f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1} (hf : Measurable f)
    (hnoatom : ∀ p : hyperboloid V, HasNoHeavyAtom ((visualMeasure p).map f)) :
    ContDiff ℝ ∞ (bcgMapCoord f) := by
  rw [contDiff_iff_contDiffAt]; intro x₀
  set p := Hyperboloid.parametrization x₀; set y₀ := bcgMapCoord f x₀; set q := bcgMap f p
  let _ : IsProbabilityMeasure ((visualMeasure p).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hG_cd : ContDiffAt ℝ ∞ (bcgImplicitEq f) (x₀, y₀) :=
    (contDiff_bcgImplicitEq hf).contDiffAt
  have h_inj : Function.Injective
      (fderiv ℝ (bcgImplicitEq f) (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ V V) := by
    intro w₁ w₂ hw
    set v := (HyperboloidTangent.toModelEquiv q).symm (w₁ - w₂)
    suffices hv0 : v = 0 by
      have h0 : w₁ - w₂ = 0 := by
        have h := congrArg (HyperboloidTangent.toModelEquiv q) hv0
        rwa [LinearEquiv.apply_symm_apply, map_zero] at h
      exact sub_eq_zero.mp h0
    by_contra hne
    have hpos := inner_id_sub_busemannCovarOp_pos (hnoatom p) q hne
    have hmap0 : HyperboloidTangent.toModelEquiv q
        (v - busemannCovarOp ((visualMeasure p).map f) q v) = 0 := by
      rw [← fderiv_bcgImplicitEq_snd hf hnoatom x₀ v]
      have hv_eq : HyperboloidTangent.toModelEquiv q v = w₁ - w₂ :=
        (HyperboloidTangent.toModelEquiv q).apply_symm_apply _
      rw [hv_eq]
      have : fderiv ℝ (bcgImplicitEq f) (x₀, y₀) (0, w₁ - w₂) =
          (fderiv ℝ (bcgImplicitEq f) (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ V V) w₁ -
          (fderiv ℝ (bcgImplicitEq f) (x₀, y₀) ∘L ContinuousLinearMap.inr ℝ V V) w₂ := by
        simp [← map_sub]
      rw [this, hw, sub_self]
    have hsub0 : v - busemannCovarOp ((visualMeasure p).map f) q v = 0 :=
      (HyperboloidTangent.toModelEquiv q).injective (by rw [hmap0, map_zero])
    rw [hsub0, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
  have h_inv : (fderiv ℝ (bcgImplicitEq f) (x₀, y₀) ∘L
      ContinuousLinearMap.inr ℝ V V).IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo _ h_inj).toContinuousLinearEquiv, rfl⟩
  let ψ := hG_cd.implicitFunction (by simp) h_inv
  have hψ_eq : bcgMapCoord f =ᶠ[𝓝 x₀] ψ := by
    filter_upwards [hG_cd.eventually_apply_implicitFunction (by simp) h_inv] with x hx
    have h0 : bcgImplicitEq f (x₀, y₀) = 0 := (bcgImplicitEq_eq_zero_iff hf hnoatom x₀ y₀).mpr rfl
    rw [h0] at hx; exact ((bcgImplicitEq_eq_zero_iff hf hnoatom x (ψ x)).mp hx).symm
  exact (hG_cd.contDiffAt_implicitFunction (by simp) h_inv).congr_of_eventuallyEq hψ_eq

/-- The intrinsic tangent differential `d_p F : T_p ℍⁿ →ₗ[ℝ] T_{F(p)} ℍⁿ` of `bcgMap f`. -/
def bcgTangentDeriv (f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1) (p : hyperboloid V) :
    HyperboloidTangent p →ₗ[ℝ] HyperboloidTangent (bcgMap f p) :=
  (HyperboloidTangent.toModelEquiv (bcgMap f p)).symm.toLinearMap ∘ₗ
    (fderiv ℝ (bcgMapCoord f) (p : ℝ × V).2).toLinearMap ∘ₗ
      (HyperboloidTangent.toModelEquiv p).toLinearMap

@[simp] theorem bcgTangentDeriv_val_snd
    (f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1) (p : hyperboloid V)
    (v : HyperboloidTangent p) :
    ((bcgTangentDeriv f p v).val : ℝ × V).2 =
      fderiv ℝ (bcgMapCoord f) (p : ℝ × V).2 (v.val : ℝ × V).2 := by
  have h : HyperboloidTangent.toModelEquiv (bcgMap f p) (bcgTangentDeriv f p v) =
      fderiv ℝ (bcgMapCoord f) (p : ℝ × V).2 (HyperboloidTangent.toModelEquiv p v) := by
    simp [bcgTangentDeriv]
  simpa only [HyperboloidTangent.toModelEquiv_apply] using h

private theorem inner_bcgTangentDeriv_eq_param [Nontrivial V]
    {f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1} (hf : Measurable f)
    (hnoatom : ∀ p : hyperboloid V, HasNoHeavyAtom ((visualMeasure p).map f))
    (x₀ : V) (u : HyperboloidTangent (Hyperboloid.parametrization x₀))
    (w : HyperboloidTangent (bcgMap f (Hyperboloid.parametrization x₀))) :
    let p := Hyperboloid.parametrization x₀
    let q := bcgMap f p
    let _ : IsProbabilityMeasure ((visualMeasure p).map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    ⟪bcgTangentDeriv f p u - busemannCovarOp ((visualMeasure p).map f) q (bcgTangentDeriv f p u),
        w⟫_ℝ =
      ((Module.finrank ℝ V - 1 : ℕ) : ℝ) *
        ∫ θ, ⟪u, busemannGrad θ p⟫_ℝ * ⟪w, busemannGrad (f θ) q⟫_ℝ ∂(visualMeasure p) := by
  dsimp only
  let p := Hyperboloid.parametrization x₀; let q := bcgMap f p
  let _ : IsProbabilityMeasure ((visualMeasure p).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hcomp0 : (fun x ↦ bcgImplicitEq f (x, bcgMapCoord f x)) = fun _ ↦ (0 : V) :=
    funext fun x ↦ (bcgImplicitEq_eq_zero_iff hf hnoatom x (bcgMapCoord f x)).mpr rfl
  have hF_diff : HasFDerivAt (bcgMapCoord f) (fderiv ℝ (bcgMapCoord f) x₀) x₀ :=
    ((contDiff_bcgMapCoord hf hnoatom).differentiable (by simp) x₀).hasFDerivAt
  have hG_diff : HasFDerivAt (bcgImplicitEq f) (fderiv ℝ (bcgImplicitEq f) (x₀, bcgMapCoord f x₀))
      (x₀, bcgMapCoord f x₀) :=
    ((contDiff_bcgImplicitEq hf).differentiable (by simp) _).hasFDerivAt
  have hchain := (hG_diff.comp x₀ ((hasFDerivAt_id x₀).prodMk hF_diff)).unique
    (hcomp0 ▸ hasFDerivAt_const (0 : V) x₀)
  have hsum0 : fderiv ℝ (bcgImplicitEq f) (x₀, bcgMapCoord f x₀)
      (HyperboloidTangent.toModelEquiv p u, 0) +
      fderiv ℝ (bcgImplicitEq f) (x₀, bcgMapCoord f x₀)
        (0, HyperboloidTangent.toModelEquiv q (bcgTangentDeriv f p u)) = 0 := by
    have hv := congrArg (fun L : V →L[ℝ] V ↦ L (HyperboloidTangent.toModelEquiv p u)) hchain
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply] at hv
    have htd : HyperboloidTangent.toModelEquiv q (bcgTangentDeriv f p u) =
        fderiv ℝ (bcgMapCoord f) x₀ (HyperboloidTangent.toModelEquiv p u) := by
      simp [bcgTangentDeriv, p, Hyperboloid.coe_parametrization]
    rw [htd, ← map_add, Prod.mk_add_mk, add_zero, zero_add]; exact hv
  rw [fderiv_bcgImplicitEq_fst hf x₀ u, fderiv_bcgImplicitEq_snd hf hnoatom x₀] at hsum0
  have hvec_eq : HyperboloidTangent.toModelEquiv q
      (bcgTangentDeriv f p u - busemannCovarOp ((visualMeasure p).map f) q
        (bcgTangentDeriv f p u)) =
      ((Module.finrank ℝ V - 1 : ℕ) : ℝ) •
        (∫ θ, ⟪u, busemannGrad θ p⟫_ℝ • ((busemannGrad (f θ) q).val : ℝ × V).2
          ∂(visualMeasure p)) := by
    rw [neg_smul, neg_add_eq_zero] at hsum0; exact hsum0.symm
  have htan_int : Integrable (fun θ ↦ ⟪u, busemannGrad θ p⟫_ℝ • busemannGrad (f θ) q)
      (visualMeasure p) := by
    have hsm : AEStronglyMeasurable (fun θ : Metric.sphere (0 : V) 1 ↦
        ⟪u, busemannGrad θ p⟫_ℝ • busemannGrad (f θ) q) (visualMeasure p) :=
      (continuous_inner_busemannGrad p u).aestronglyMeasurable.smul
        ((continuous_busemannGrad q).aestronglyMeasurable.comp_measurable hf)
    exact Integrable.of_bound hsm ‖u‖ (ae_of_all _ fun θ ↦ by
      rw [norm_smul, Real.norm_eq_abs, norm_busemannGrad, mul_one]
      simpa [norm_busemannGrad] using abs_real_inner_le_norm u (busemannGrad θ p))
  have htan_eq : bcgTangentDeriv f p u -
      busemannCovarOp ((visualMeasure p).map f) q (bcgTangentDeriv f p u) =
      ((Module.finrank ℝ V - 1 : ℕ) : ℝ) •
        ∫ θ, ⟪u, busemannGrad θ p⟫_ℝ • busemannGrad (f θ) q ∂(visualMeasure p) := by
    apply (HyperboloidTangent.toModelEquiv q).injective
    rw [hvec_eq, map_smul]; congr 1
    have heq_f : (fun θ ↦ ⟪u, busemannGrad θ p⟫_ℝ • ((busemannGrad (f θ) q).val : ℝ × V).2) =
        fun θ ↦ (HyperboloidTangent.toModelEquiv q).toContinuousLinearEquiv.toContinuousLinearMap
          (⟪u, busemannGrad θ p⟫_ℝ • busemannGrad (f θ) q) := funext fun θ ↦ by
      change _ = HyperboloidTangent.toModelEquiv q (⟪u, busemannGrad θ p⟫_ℝ • busemannGrad (f θ) q)
      rw [map_smul, HyperboloidTangent.toModelEquiv_apply]
    rw [heq_f]
    exact (HyperboloidTangent.toModelEquiv
      q).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm htan_int
  rw [htan_eq, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
  change ((Module.finrank ℝ V - 1 : ℕ) : ℝ) *
      (innerSL ℝ w) (∫ θ, ⟪u, busemannGrad θ p⟫_ℝ • busemannGrad (f θ) q ∂(visualMeasure p)) = _
  rw [← (innerSL ℝ w).integral_comp_comm htan_int]
  congr 1; exact integral_congr_ae (ae_of_all _ fun θ ↦ by
    change ⟪w, ⟪u, busemannGrad θ p⟫_ℝ • busemannGrad (f θ) q⟫_ℝ = _; rw [inner_smul_right])

/-- **Exact BCG implicit differential identity** at any `p : hyperboloid V`. -/
theorem inner_bcgTangentDeriv_eq [Nontrivial V]
    {f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1} (hf : Measurable f)
    (hnoatom : ∀ p : hyperboloid V, HasNoHeavyAtom ((visualMeasure p).map f))
    (p : hyperboloid V) (u : HyperboloidTangent p) (w : HyperboloidTangent (bcgMap f p)) :
    let q := bcgMap f p
    let _ : IsProbabilityMeasure ((visualMeasure p).map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    ⟪bcgTangentDeriv f p u - busemannCovarOp ((visualMeasure p).map f) q (bcgTangentDeriv f p u),
        w⟫_ℝ =
      ((Module.finrank ℝ V - 1 : ℕ) : ℝ) *
        ∫ θ, ⟪u, busemannGrad θ p⟫_ℝ * ⟪w, busemannGrad (f θ) q⟫_ℝ ∂(visualMeasure p) := by
  have hp : ∃ x₀ : V, Hyperboloid.parametrization x₀ = p :=
    ⟨(p : ℝ × V).2, by rw [← Hyperboloid.parametrization_symm_apply p]
                       exact Hyperboloid.parametrization.apply_symm_apply p⟩
  rcases hp with ⟨x₀, rfl⟩
  exact inner_bcgTangentDeriv_eq_param hf hnoatom x₀ u w

private theorem integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha2 : Integrable (fun x ↦ a x ^ 2) μ) (hb2 : Integrable (fun x ↦ b x ^ 2) μ)
    (hab : Integrable (fun x ↦ a x * b x) μ) :
    (∫ x, a x * b x ∂μ) ^ 2 ≤ (∫ x, a x ^ 2 ∂μ) * (∫ x, b x ^ 2 ∂μ) := by
  set A := ∫ x, a x ^ 2 ∂μ; set B := ∫ x, b x ^ 2 ∂μ; set C := ∫ x, a x * b x ∂μ
  have hq : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * C * t + B := fun t ↦ by
    have h1 : 0 ≤ ∫ x, (t * a x - b x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have hexp : (fun x ↦ (t * a x - b x) ^ 2) =
        fun x ↦ (t ^ 2 * a x ^ 2 - 2 * t * (a x * b x)) + b x ^ 2 := funext fun x ↦ by ring
    have hsub : Integrable (fun x ↦ t ^ 2 * a x ^ 2 - 2 * t * (a x * b x)) μ :=
      (ha2.const_mul _).sub (hab.const_mul _)
    rw [hexp, integral_add hsub hb2, integral_sub (ha2.const_mul _) (hab.const_mul _),
      integral_const_mul, integral_const_mul] at h1
    linarith
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg _
  by_cases hA0 : A = 0
  · by_contra hlt; push Not at hlt; rw [hA0, zero_mul] at hlt
    have hC0 : C ≠ 0 := fun h0 ↦ by rw [h0] at hlt; norm_num at hlt
    have := hq ((B + 1) / (2 * C)); rw [hA0, zero_mul, zero_sub] at this
    have hmul : 2 * C * ((B + 1) / (2 * C)) = B + 1 := by field_simp [hC0]
    linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hval := hq (C / A)
    have hsim : A * (C / A) ^ 2 - 2 * C * (C / A) + B = (A * B - C ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hsim, div_nonneg_iff] at hval
    rcases hval with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

private theorem bcgTangentDeriv_adjoint_bound [Nontrivial V]
    {f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1} (hf : Measurable f)
    (hnoatom : ∀ p : hyperboloid V, HasNoHeavyAtom ((visualMeasure p).map f))
    (p : hyperboloid V) (w : HyperboloidTangent (bcgMap f p)) :
    let q := bcgMap f p
    let _ : IsProbabilityMeasure ((visualMeasure p).map f) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    let K := busemannCovarOp ((visualMeasure p).map f) q
    ‖(((LinearMap.id - K) ∘ₗ bcgTangentDeriv f p).adjoint w)‖ ^ 2 ≤
      (((Module.finrank ℝ (HyperboloidTangent p) : ℝ) - 1) ^ 2 /
        (Module.finrank ℝ (HyperboloidTangent p) : ℝ)) * ⟪K w, w⟫_ℝ := by
  dsimp only
  let _ : IsProbabilityMeasure ((visualMeasure p).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let q := bcgMap f p; let K := busemannCovarOp ((visualMeasure p).map f) q
  let A : HyperboloidTangent p →ₗ[ℝ] HyperboloidTangent q :=
    (LinearMap.id - K) ∘ₗ bcgTangentDeriv f p
  let u := A.adjoint w
  have hn_pos : (0 : ℝ) < Module.finrank ℝ V := Nat.cast_pos.mpr Module.finrank_pos
  have hn1 : ((Module.finrank ℝ V - 1 : ℕ) : ℝ) = (Module.finrank ℝ V : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt Module.finrank_pos), Nat.cast_one]
  rw [HyperboloidTangent.finrank_eq p]
  change ‖u‖ ^ 2 ≤ ((Module.finrank ℝ V : ℝ) - 1) ^ 2 / (Module.finrank ℝ V : ℝ) * ⟪K w, w⟫_ℝ
  by_cases hu0 : u = 0
  · rw [hu0, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (div_nonneg (sq_nonneg _) hn_pos.le) (inner_busemannCovarOp_self_nonneg _ q w)
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have hnorm_eq : ‖u‖ ^ 2 = ((Module.finrank ℝ V : ℝ) - 1) *
      ∫ θ, ⟪u, busemannGrad θ p⟫_ℝ * ⟪w, busemannGrad (f θ) q⟫_ℝ ∂(visualMeasure p) := by
    have h1 : ‖u‖ ^ 2 = ⟪A u, w⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_left, real_inner_comm]
    rw [h1, ← hn1]; exact inner_bcgTangentDeriv_eq hf hnoatom p u w
  have ha2 : Integrable (fun θ ↦ ⟪u, busemannGrad θ p⟫_ℝ ^ 2) (visualMeasure p) :=
    Integrable.of_bound ((continuous_inner_busemannGrad p u).pow 2).aestronglyMeasurable (‖u‖ ^ 2)
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h := abs_real_inner_le_norm u (busemannGrad θ p)
        rw [norm_busemannGrad, mul_one] at h; nlinarith [abs_nonneg ⟪u, busemannGrad θ p⟫_ℝ])
  have hb2 : Integrable (fun θ ↦ ⟪w, busemannGrad (f θ) q⟫_ℝ ^ 2) (visualMeasure p) :=
    Integrable.of_bound
      ((((continuous_inner_busemannGrad q w).pow 2).measurable.comp hf).aestronglyMeasurable)
      (‖w‖ ^ 2) (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h := abs_real_inner_le_norm w (busemannGrad (f θ) q)
        rw [norm_busemannGrad, mul_one] at h; nlinarith [abs_nonneg ⟪w, busemannGrad (f θ) q⟫_ℝ])
  have hab : Integrable (fun θ ↦ ⟪u, busemannGrad θ p⟫_ℝ * ⟪w, busemannGrad (f θ) q⟫_ℝ)
      (visualMeasure p) :=
    Integrable.of_bound
      (((continuous_inner_busemannGrad p u).measurable.mul
        ((continuous_inner_busemannGrad q w).measurable.comp hf)).aestronglyMeasurable)
      (‖u‖ * ‖w‖) (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul
          (by simpa [norm_busemannGrad] using abs_real_inner_le_norm u (busemannGrad θ p))
          (by simpa [norm_busemannGrad] using abs_real_inner_le_norm w (busemannGrad (f θ) q))
          (abs_nonneg _) (norm_nonneg _))
  have hcs := integral_mul_sq_le ha2 hb2 hab
  have hI1 : ∫ θ, ⟪u, busemannGrad θ p⟫_ℝ ^ 2 ∂(visualMeasure p) =
      (Module.finrank ℝ V : ℝ)⁻¹ * ‖u‖ ^ 2 := by
    calc ∫ θ, ⟪u, busemannGrad θ p⟫_ℝ ^ 2 ∂(visualMeasure p)
        = ∫ θ, ⟪u, busemannGrad θ p⟫_ℝ * ⟪u, busemannGrad θ p⟫_ℝ ∂(visualMeasure p) := by
            simp_rw [sq]
      _ = (Module.finrank ℝ V : ℝ)⁻¹ * ‖u‖ ^ 2 := by
            rw [integral_inner_busemannGrad_mul_visualMeasure p u u, real_inner_self_eq_norm_sq]
  have hI2 : ∫ θ, ⟪w, busemannGrad (f θ) q⟫_ℝ ^ 2 ∂(visualMeasure p) = ⟪K w, w⟫_ℝ := by
    have hm : AEStronglyMeasurable
        (fun η : Metric.sphere (0 : V) 1 ↦ ⟪w, busemannGrad η q⟫_ℝ * ⟪w, busemannGrad η q⟫_ℝ)
        ((visualMeasure p).map f) :=
      ((continuous_inner_busemannGrad q w).mul
        (continuous_inner_busemannGrad q w)).aestronglyMeasurable
    rw [inner_busemannCovarOp, integral_map hf.aemeasurable hm]
    simp_rw [sq]
  rw [hI1, hI2] at hcs
  have hsq : ‖u‖ ^ 2 * ‖u‖ ^ 2 ≤
      (((Module.finrank ℝ V : ℝ) - 1) ^ 2 / (Module.finrank ℝ V : ℝ)) * ⟪K w, w⟫_ℝ * ‖u‖ ^ 2 := by
    calc ‖u‖ ^ 2 * ‖u‖ ^ 2
        = ((Module.finrank ℝ V : ℝ) - 1) ^ 2 *
            (∫ θ, ⟪u, busemannGrad θ p⟫_ℝ * ⟪w, busemannGrad (f θ) q⟫_ℝ
              ∂(visualMeasure p)) ^ 2 := by
              rw [← sq, hnorm_eq, mul_pow]
      _ ≤ ((Module.finrank ℝ V : ℝ) - 1) ^ 2 *
            ((Module.finrank ℝ V : ℝ)⁻¹ * ‖u‖ ^ 2 * ⟪K w, w⟫_ℝ) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (((Module.finrank ℝ V : ℝ) - 1) ^ 2 / (Module.finrank ℝ V : ℝ)) *
            ⟪K w, w⟫_ℝ * ‖u‖ ^ 2 := by rw [div_eq_mul_inv]; ring
  exact le_of_mul_le_mul_right hsq hu_pos

/-- **Sharp Besson–Courtois–Gallot Jacobian inequality on `hyperboloid V`** (`dim V ≥ 3`):
`|(det d_p F)| ≤ 1` at every `p ∈ hyperboloid V`. -/
theorem bcgTangentDeriv_normDet_le_one (hn : 3 ≤ Module.finrank ℝ V)
    {f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1} (hf : Measurable f)
    (hnoatom : ∀ p : hyperboloid V, HasNoHeavyAtom ((visualMeasure p).map f))
    (p : hyperboloid V) : (bcgTangentDeriv f p).normDet ≤ 1 := by
  have _ : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let _ : IsProbabilityMeasure ((visualMeasure p).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  exact bcg_normDet_le_one (by rw [HyperboloidTangent.finrank_eq]; exact hn)
    (by rw [HyperboloidTangent.finrank_eq, HyperboloidTangent.finrank_eq])
    (isSymmetric_busemannCovarOp _ _) (inner_busemannCovarOp_self_nonneg _ _)
    (trace_busemannCovarOp _ _) (fun _ hw ↦ inner_id_sub_busemannCovarOp_pos (hnoatom p) _ hw)
    (bcgTangentDeriv_adjoint_bound hf hnoatom p)

/-- **Equality case of the BCG Jacobian inequality on `hyperboloid V`** (`dim V ≥ 3`):
`|(det d_p F)| = 1` if and only if `d_p F` is a linear isometry. -/
theorem bcgTangentDeriv_normDet_eq_one_iff (hn : 3 ≤ Module.finrank ℝ V)
    {f : Metric.sphere (0 : V) 1 → Metric.sphere (0 : V) 1} (hf : Measurable f)
    (hnoatom : ∀ p : hyperboloid V, HasNoHeavyAtom ((visualMeasure p).map f))
    (p : hyperboloid V) :
    (bcgTangentDeriv f p).normDet = 1 ↔
      ∀ u v : HyperboloidTangent p,
        ⟪bcgTangentDeriv f p u, bcgTangentDeriv f p v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have _ : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let _ : IsProbabilityMeasure ((visualMeasure p).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  exact bcg_normDet_eq_one_iff (by rw [HyperboloidTangent.finrank_eq]; exact hn)
    (by rw [HyperboloidTangent.finrank_eq, HyperboloidTangent.finrank_eq])
    (isSymmetric_busemannCovarOp _ _) (inner_busemannCovarOp_self_nonneg _ _)
    (trace_busemannCovarOp _ _) (fun _ hw ↦ inner_id_sub_busemannCovarOp_pos (hnoatom p) _ hw)
    (bcgTangentDeriv_adjoint_bound hf hnoatom p)

end BCGSmoothnessAndJacobian

/-! ### 2. Smoothness and sharp Jacobian inequality on `UpperHalfSpace E` -/

section UpperHalfSpaceJacobian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem normDet_conj_linearIsometryEquiv {U₁ U₂ W₁ W₂ : Type*}
    [NormedAddCommGroup U₁] [InnerProductSpace ℝ U₁] [FiniteDimensional ℝ U₁]
    [NormedAddCommGroup U₂] [InnerProductSpace ℝ U₂] [FiniteDimensional ℝ U₂]
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
    (L₁ : U₁ ≃ₗᵢ[ℝ] U₂) (L₂ : W₁ ≃ₗᵢ[ℝ] W₂) (T : U₁ →ₗ[ℝ] W₁) :
    (L₂.toLinearMap ∘ₗ T ∘ₗ L₁.symm.toLinearMap).normDet = T.normDet := by
  refine (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (LinearMap.normDet_nonneg _)).mp ?_
  let b₁ := stdOrthonormalBasis ℝ U₁
  have h1 := LinearMap.normDet_sq_eq_det_gram (L₂.toLinearMap ∘ₗ T ∘ₗ L₁.symm.toLinearMap)
    (b₁.map L₁)
  have h2 := LinearMap.normDet_sq_eq_det_gram T b₁
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h1 h2
  rw [h1, h2]; congr 1; ext i j; simp [Matrix.gram_apply, L₂.inner_map_map]

/-- The Cayley differential gives a linear isometry equivalence
`T_p (UpperHalfSpace E) ≃ₗᵢ[ℝ] HyperboloidTangent (cayleyToHyperboloid p)`. -/
def cayleyTangentIsometry (p : UpperHalfSpace E) :
    TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) p ≃ₗᵢ[ℝ]
      HyperboloidTangent (cayleyToHyperboloid p) := by
  have hp : 0 < (p : WithLp 2 (E × ℝ)).snd :=
    UpperHalfSpace.snd_coe p ▸ UpperHalfSpace.height_pos p
  have hmem : ∀ v : WithLp 2 (E × ℝ),
      cayleyDeriv (p : WithLp 2 (E × ℝ)) v ∈ Hyperboloid.tangent (cayleyToHyperboloid p) :=
    fun v ↦ mem_tangent_of_lorentzForm_eq_zero <| by
      have hconst : (fun q : WithLp 2 (E × ℝ) ↦ minkowskiNormSq (cayleyAmbient q))
          =ᶠ[𝓝 (p : WithLp 2 (E × ℝ))] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const (WithLp.sndL 2 ℝ E ℝ).continuous).mem_nhds hp]
          with q hq
        exact (mem_hyperboloid.mp (cayleyAmbient_mem_hyperboloid hq)).2
      have hcomp := (hasFDerivAt_minkowskiNormSq (cayleyAmbient (p : WithLp 2 (E × ℝ)))).comp
        (p : WithLp 2 (E × ℝ)) (hasFDerivAt_cayleyAmbient hp)
      have h0 := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ)
        (p : WithLp 2 (E × ℝ))).congr_of_eventuallyEq hconst
      have heq := congrArg (fun L : WithLp 2 (E × ℝ) →L[ℝ] ℝ ↦ L v) (hcomp.unique h0)
      simp only [ContinuousLinearMap.comp_apply, neg_smul, two_smul, zero_apply] at heq
      change -((lorentzForm (cayleyToHyperboloid p : ℝ × WithLp 2 (E × ℝ))
          (cayleyDeriv (p : WithLp 2 (E × ℝ)) v)) +
        (lorentzForm (cayleyToHyperboloid p : ℝ × WithLp 2 (E × ℝ))
          (cayleyDeriv (p : WithLp 2 (E × ℝ)) v))) = 0 at heq
      linarith
  let f : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) p →ₗᵢ[ℝ]
      HyperboloidTangent (cayleyToHyperboloid p) :=
    { toFun := fun v ↦
        ⟨⟨cayleyDeriv (p : WithLp 2 (E × ℝ)) (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) p v),
          hmem _⟩⟩
      map_add' := fun u v ↦ by ext1; apply Subtype.ext; simp only [map_add]; rfl
      map_smul' := fun c v ↦ by ext1; apply Subtype.ext; simp only [map_smul]; rfl
      norm_map' := fun v ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [HyperboloidTangent.norm_sq_eq, UpperHalfSpace.norm_def, div_pow]
        change lorentzForm (cayleyDeriv (p : WithLp 2 (E × ℝ)) _)
          (cayleyDeriv (p : WithLp 2 (E × ℝ)) _) = _
        rw [lorentzForm_cayleyDeriv hp, UpperHalfSpace.snd_coe p, real_inner_self_eq_norm_sq,
          inv_mul_eq_div] }
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) p) =
      Module.finrank ℝ (HyperboloidTangent (cayleyToHyperboloid p)) := by
    rw [HyperboloidTangent.finrank_eq]
    exact (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) p).finrank_eq
  exact LinearIsometryEquiv.ofSurjective f
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp f.injective)

private def bcgUpperAmbient
    (f : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1)
    (p : WithLp 2 (E × ℝ)) : WithLp 2 (E × ℝ) :=
  let y := bcgMapCoord f (cayleyAmbient p).2
  cayleyInvAmbient (Real.sqrt (1 + ‖y‖ ^ 2), y)

private theorem param_bcgMapCoord_cayley
    (f : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1)
    (q : UpperHalfSpace E) :
    (Real.sqrt (1 + ‖bcgMapCoord f (cayleyAmbient (q : WithLp 2 (E × ℝ))).2‖ ^ 2),
      bcgMapCoord f (cayleyAmbient (q : WithLp 2 (E × ℝ))).2) =
      (bcgMap f (cayleyToHyperboloid q) : ℝ × WithLp 2 (E × ℝ)) := by
  have h1 := parametrization_bcgMapCoord f (cayleyAmbient (q : WithLp 2 (E × ℝ))).2
  have h2 : Hyperboloid.parametrization (cayleyAmbient (q : WithLp 2 (E × ℝ))).2 =
      cayleyToHyperboloid q := by
    rw [← coe_cayleyToHyperboloid q, ← Hyperboloid.parametrization_symm_apply]
    exact Hyperboloid.parametrization.apply_symm_apply _
  rw [h2] at h1
  simpa only [Hyperboloid.coe_parametrization] using congrArg Subtype.val h1

private theorem coe_bcgMapUpperHalfSpace_eq_ambient
    (f : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1) :
    UpperHalfSpace.coe ∘ bcgMapUpperHalfSpace f = bcgUpperAmbient f ∘ UpperHalfSpace.coe :=
  funext fun q ↦ by
    simp only [Function.comp_apply, bcgUpperAmbient, bcgMapUpperHalfSpace_def,
      coe_hyperboloidToUpperHalfSpace]
    rw [param_bcgMapCoord_cayley f q]

private theorem contDiffAt_bcgUpperAmbient
    {f : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1}
    (hf : Measurable f)
    (hnoatom : ∀ p : hyperboloid (WithLp 2 (E × ℝ)), HasNoHeavyAtom ((visualMeasure p).map f))
    (p : UpperHalfSpace E) :
    ContDiffAt ℝ ∞ (bcgUpperAmbient f) (p : WithLp 2 (E × ℝ)) := by
  have _ : Nontrivial (WithLp 2 (E × ℝ)) :=
    ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (0, 1), by intro h; simpa using congrArg WithLp.ofLp h⟩⟩
  have hp : 0 < (p : WithLp 2 (E × ℝ)).snd :=
    UpperHalfSpace.snd_coe p ▸ UpperHalfSpace.height_pos p
  let paramCoe : WithLp 2 (E × ℝ) → ℝ × WithLp 2 (E × ℝ) :=
    fun x ↦ (Real.sqrt (1 + ‖x‖ ^ 2), x)
  have hparam_cd : ContDiff ℝ ∞ paramCoe := by
    have hnsq : (fun x : WithLp 2 (E × ℝ) ↦ 1 + ‖x‖ ^ 2) = fun x ↦ 1 + ⟪x, x⟫_ℝ :=
      funext fun x ↦ by rw [real_inner_self_eq_norm_sq]
    exact (ContDiff.sqrt (by rw [hnsq]; exact contDiff_const.add (contDiff_id.inner ℝ contDiff_id))
      fun x ↦ by positivity).prodMk contDiff_id
  have ha : ContDiffAt ℝ ∞ (Prod.snd ∘ cayleyAmbient) (p : WithLp 2 (E × ℝ)) :=
    contDiffAt_snd.comp _ (contDiffAt_cayleyAmbient hp)
  have hb : ContDiffAt ℝ ∞ (paramCoe ∘ bcgMapCoord f ∘ Prod.snd ∘ cayleyAmbient)
      (p : WithLp 2 (E × ℝ)) :=
    hparam_cd.contDiffAt.comp _ ((contDiff_bcgMapCoord hf hnoatom).contDiffAt.comp _ ha)
  have hne : (paramCoe (bcgMapCoord f (cayleyAmbient (p : WithLp 2 (E × ℝ))).2)).1 -
      (paramCoe (bcgMapCoord f (cayleyAmbient (p : WithLp 2 (E × ℝ))).2)).2.snd ≠ 0 := by
    have hval := param_bcgMapCoord_cayley f p
    change (Real.sqrt (1 + ‖bcgMapCoord f (cayleyAmbient (p : WithLp 2 (E × ℝ))).2‖ ^ 2),
        bcgMapCoord f (cayleyAmbient (p : WithLp 2 (E × ℝ))).2).1 -
      (Real.sqrt (1 + ‖bcgMapCoord f (cayleyAmbient (p : WithLp 2 (E × ℝ))).2‖ ^ 2),
        bcgMapCoord f (cayleyAmbient (p : WithLp 2 (E × ℝ))).2).2.snd ≠ 0
    rw [hval]; exact (hyperboloid_sub_last_pos (bcgMap f (cayleyToHyperboloid p))).ne'
  change ContDiffAt ℝ ∞ (cayleyInvAmbient ∘ (paramCoe ∘ bcgMapCoord f ∘ Prod.snd ∘ cayleyAmbient))
    (p : WithLp 2 (E × ℝ))
  exact (contDiffAt_cayleyInvAmbient hne).comp (p : WithLp 2 (E × ℝ)) hb

/-- **Infinite smoothness of the BCG natural map on `UpperHalfSpace E`**. -/
theorem contMDiff_bcgMapUpperHalfSpace
    {f : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1}
    (hf : Measurable f)
    (hnoatom : ∀ p : hyperboloid (WithLp 2 (E × ℝ)), HasNoHeavyAtom ((visualMeasure p).map f)) :
    ContMDiff 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) ∞ (bcgMapUpperHalfSpace f) := by
  rw [← UpperHalfSpace.contMDiff_coe_comp_iff, coe_bcgMapUpperHalfSpace_eq_ambient]
  intro p
  exact (contDiffAt_bcgUpperAmbient hf hnoatom p).contMDiffAt.comp p
    ((UpperHalfSpace.contMDiff_coe (E := E)).of_le le_top p)

private theorem cayley_conj_mfderiv_bcgMapUpperHalfSpace
    {f : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1}
    (hf : Measurable f)
    (hnoatom : ∀ p : hyperboloid (WithLp 2 (E × ℝ)), HasNoHeavyAtom ((visualMeasure p).map f))
    (p : UpperHalfSpace E) :
    let L₁ := cayleyTangentIsometry p
    let L₂ := (cayleyTangentIsometry (bcgMapUpperHalfSpace f p)).trans
      (HyperboloidTangent.cast (cayleyToHyperboloid_bcgMapUpperHalfSpace f p))
    L₂.toLinearMap ∘ₗ (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ))
      (bcgMapUpperHalfSpace f) p).toLinearMap ∘ₗ L₁.symm.toLinearMap =
      bcgTangentDeriv f (cayleyToHyperboloid p) := by
  have _ : Nontrivial (WithLp 2 (E × ℝ)) :=
    ⟨⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (0, 1), by intro h; simpa using congrArg WithLp.ofLp h⟩⟩
  have hp : 0 < (p : WithLp 2 (E × ℝ)).snd :=
    UpperHalfSpace.snd_coe p ▸ UpperHalfSpace.height_pos p
  have hfp : 0 < (bcgMapUpperHalfSpace f p : WithLp 2 (E × ℝ)).snd :=
    UpperHalfSpace.snd_coe (bcgMapUpperHalfSpace f p) ▸
      UpperHalfSpace.height_pos (bcgMapUpperHalfSpace f p)
  have hF_comp := coe_bcgMapUpperHalfSpace_eq_ambient f
  have hF_diff : DifferentiableAt ℝ (bcgUpperAmbient f) (p : WithLp 2 (E × ℝ)) :=
    (contDiffAt_bcgUpperAmbient hf hnoatom p).differentiableAt (by simp)
  have hcomp_eq : (Prod.snd ∘ cayleyAmbient ∘ bcgUpperAmbient f) =ᶠ[𝓝 (p : WithLp 2 (E × ℝ))]
      (bcgMapCoord f ∘ Prod.snd ∘ cayleyAmbient) := by
    have hq_open : IsOpen {q : WithLp 2 (E × ℝ) | 0 < q.snd} :=
      isOpen_lt continuous_const (WithLp.sndL 2 ℝ E ℝ).continuous
    filter_upwards [hq_open.mem_nhds hp] with q hq
    let qU : UpperHalfSpace E := UpperHalfSpace.mk q hq
    have hq_coe : (qU : WithLp 2 (E × ℝ)) = q := UpperHalfSpace.coe_mk q hq
    have hFq : bcgUpperAmbient f q = (bcgMapUpperHalfSpace f qU : WithLp 2 (E × ℝ)) := by
      simpa only [Function.comp_apply, hq_coe] using (congrFun hF_comp qU).symm
    simp only [Function.comp_apply, hFq]
    change (cayleyToHyperboloid (bcgMapUpperHalfSpace f qU) : ℝ × WithLp 2 (E × ℝ)).2 = _
    rw [cayleyToHyperboloid_bcgMapUpperHalfSpace, ← param_bcgMapCoord_cayley f qU, hq_coe]
  have hFp : bcgUpperAmbient f (p : WithLp 2 (E × ℝ)) =
      (bcgMapUpperHalfSpace f p : WithLp 2 (E × ℝ)) := (congrFun hF_comp p).symm
  have hca_fp : HasFDerivAt cayleyAmbient
      (cayleyDeriv (bcgMapUpperHalfSpace f p : WithLp 2 (E × ℝ)))
      (bcgUpperAmbient f (p : WithLp 2 (E × ℝ))) := by
    rw [hFp]; exact hasFDerivAt_cayleyAmbient hfp
  have hLHS_d : HasFDerivAt (Prod.snd ∘ cayleyAmbient ∘ bcgUpperAmbient f)
      ((ContinuousLinearMap.snd ℝ ℝ _).comp
        ((cayleyDeriv (bcgMapUpperHalfSpace f p : WithLp 2 (E × ℝ))).comp
          (fderiv ℝ (bcgUpperAmbient f) (p : WithLp 2 (E × ℝ))))) (p : WithLp 2 (E × ℝ)) :=
    (ContinuousLinearMap.snd ℝ ℝ (WithLp 2 (E × ℝ))).hasFDerivAt.comp (p : WithLp 2 (E × ℝ))
      (hca_fp.comp (p : WithLp 2 (E × ℝ)) hF_diff.hasFDerivAt)
  have hRHS_d : HasFDerivAt (bcgMapCoord f ∘ Prod.snd ∘ cayleyAmbient)
      ((fderiv ℝ (bcgMapCoord f) (cayleyAmbient (p : WithLp 2 (E × ℝ))).2).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (cayleyDeriv (p : WithLp 2 (E × ℝ)))))
      (p : WithLp 2 (E × ℝ)) :=
    ((contDiff_bcgMapCoord hf hnoatom).differentiable (by simp) _).hasFDerivAt.comp _
      ((ContinuousLinearMap.snd ℝ ℝ (WithLp 2 (E × ℝ))).hasFDerivAt.comp _
        (hasFDerivAt_cayleyAmbient hp))
  have hchain := (hLHS_d.congr_of_eventuallyEq hcomp_eq.symm).unique hRHS_d
  refine LinearMap.ext fun w ↦ ?_
  set v := (cayleyTangentIsometry p).symm w
  have hwv : cayleyTangentIsometry p v = w := (cayleyTangentIsometry p).apply_symm_apply w
  apply (HyperboloidTangent.toModelEquiv (bcgMap f (cayleyToHyperboloid p))).injective
  have hv := congrArg (fun L : WithLp 2 (E × ℝ) →L[ℝ] WithLp 2 (E × ℝ) ↦
    L (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) p v)) hchain
  have hcast := UpperHalfSpace.tangentSpaceCastModel_mfderiv_apply hF_diff.hasFDerivAt hF_comp v
  have h1 : HyperboloidTangent.toModelEquiv (cayleyToHyperboloid p) w =
      (cayleyDeriv (p : WithLp 2 (E × ℝ))
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) p v)).2 := by
    rw [← hwv, HyperboloidTangent.toModelEquiv_apply]; rfl
  have h2 : HyperboloidTangent.toModelEquiv (bcgMap f (cayleyToHyperboloid p))
      (((cayleyTangentIsometry (bcgMapUpperHalfSpace f p)).trans
        (HyperboloidTangent.cast (cayleyToHyperboloid_bcgMapUpperHalfSpace f p)))
        (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (bcgMapUpperHalfSpace f) p v)) =
      ((cayleyDeriv (bcgMapUpperHalfSpace f p : WithLp 2 (E × ℝ)))
        (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (E × ℝ)) (bcgMapUpperHalfSpace f p)
          (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ))
            (bcgMapUpperHalfSpace f) p v))).2 := by
    rw [HyperboloidTangent.toModelEquiv_apply]; rfl
  change HyperboloidTangent.toModelEquiv (bcgMap f (cayleyToHyperboloid p))
      (((cayleyTangentIsometry (bcgMapUpperHalfSpace f p)).trans
        (HyperboloidTangent.cast (cayleyToHyperboloid_bcgMapUpperHalfSpace f p)))
        (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (bcgMapUpperHalfSpace f) p v)) = _
  rw [h2, hcast]
  simpa [bcgTangentDeriv, h1, coe_cayleyToHyperboloid] using hv

/-- **Sharp Besson–Courtois–Gallot Jacobian inequality on `UpperHalfSpace E`** (`dim E ≥ 2`):
`|(det d_p F)| ≤ 1` at every `p ∈ UpperHalfSpace E`. -/
theorem mfderiv_bcgMapUpperHalfSpace_normDet_le_one (hE : 2 ≤ Module.finrank ℝ E)
    {f : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1}
    (hf : Measurable f)
    (hnoatom : ∀ p : hyperboloid (WithLp 2 (E × ℝ)), HasNoHeavyAtom ((visualMeasure p).map f))
    (p : UpperHalfSpace E) :
    (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ))
      (bcgMapUpperHalfSpace f) p).toLinearMap.normDet ≤ 1 := by
  have hn : 3 ≤ Module.finrank ℝ (WithLp 2 (E × ℝ)) := by
    have h1 : Module.finrank ℝ (WithLp 2 (E × ℝ)) = Module.finrank ℝ (E × ℝ) :=
      (WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq
    rw [h1, Module.finrank_prod, Module.finrank_self]; omega
  let L₁ := cayleyTangentIsometry p
  let L₂ := (cayleyTangentIsometry (bcgMapUpperHalfSpace f p)).trans
    (HyperboloidTangent.cast (cayleyToHyperboloid_bcgMapUpperHalfSpace f p))
  rw [← normDet_conj_linearIsometryEquiv L₁ L₂,
    cayley_conj_mfderiv_bcgMapUpperHalfSpace hf hnoatom p]
  exact bcgTangentDeriv_normDet_le_one hn hf hnoatom (cayleyToHyperboloid p)

/-- **Equality case of the BCG Jacobian inequality on `UpperHalfSpace E`** (`dim E ≥ 2`):
`|(det d_p F)| = 1` if and only if `d_p F` preserves the Riemannian inner product at `p`. -/
theorem mfderiv_bcgMapUpperHalfSpace_normDet_eq_one_iff (hE : 2 ≤ Module.finrank ℝ E)
    {f : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 → Metric.sphere (0 : WithLp 2 (E × ℝ)) 1}
    (hf : Measurable f)
    (hnoatom : ∀ p : hyperboloid (WithLp 2 (E × ℝ)), HasNoHeavyAtom ((visualMeasure p).map f))
    (p : UpperHalfSpace E) :
    (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ))
        (bcgMapUpperHalfSpace f) p).toLinearMap.normDet = 1 ↔
      ∀ u v : TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) p,
        ⟪mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (bcgMapUpperHalfSpace f) p u,
          mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (bcgMapUpperHalfSpace f) p v⟫_ℝ =
          ⟪u, v⟫_ℝ := by
  have hn : 3 ≤ Module.finrank ℝ (WithLp 2 (E × ℝ)) := by
    have h1 : Module.finrank ℝ (WithLp 2 (E × ℝ)) = Module.finrank ℝ (E × ℝ) :=
      (WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq
    rw [h1, Module.finrank_prod, Module.finrank_self]; omega
  let L₁ := cayleyTangentIsometry p
  let L₂ := (cayleyTangentIsometry (bcgMapUpperHalfSpace f p)).trans
    (HyperboloidTangent.cast (cayleyToHyperboloid_bcgMapUpperHalfSpace f p))
  have hconj := cayley_conj_mfderiv_bcgMapUpperHalfSpace hf hnoatom p
  rw [← normDet_conj_linearIsometryEquiv L₁ L₂, hconj,
    bcgTangentDeriv_normDet_eq_one_iff hn hf hnoatom (cayleyToHyperboloid p)]
  constructor
  · intro hiso u v
    have h := hiso (L₁ u) (L₁ v); rw [← hconj] at h
    change ⟪L₂ (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (bcgMapUpperHalfSpace f) p
        (L₁.symm (L₁ u))),
      L₂ (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (bcgMapUpperHalfSpace f) p
        (L₁.symm (L₁ v)))⟫_ℝ = ⟪L₁ u, L₁ v⟫_ℝ at h
    rwa [L₁.symm_apply_apply, L₁.symm_apply_apply, L₂.inner_map_map, L₁.inner_map_map] at h
  · intro hiso u v
    rw [← hconj]
    change ⟪L₂ (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (bcgMapUpperHalfSpace f) p
        (L₁.symm u)),
      L₂ (mfderiv 𝓘(ℝ, WithLp 2 (E × ℝ)) 𝓘(ℝ, WithLp 2 (E × ℝ)) (bcgMapUpperHalfSpace f) p
        (L₁.symm v))⟫_ℝ = ⟪u, v⟫_ℝ
    rw [L₂.inner_map_map, hiso (L₁.symm u) (L₁.symm v), L₁.symm.inner_map_map]

end UpperHalfSpaceJacobian

end TauCeti
end
