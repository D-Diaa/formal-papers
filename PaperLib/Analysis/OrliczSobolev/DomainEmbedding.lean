module

public import PaperLib.Analysis.OrliczSobolev.DomainSpace
public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.RellichKondrachov

/-!
# Domain Orlicz–Sobolev Zero-Extensions and Embeddings

This file develops zero-extension and restriction operators between `OrliczSpace F Φ (μ.restrict Ω)`
and `OrliczSpace F Φ μ`, the continuous linear zero-extension `OrliczW1Phi0.extendByZeroL` into the
homogeneous Orlicz–Sobolev space `D1Phi E Φ μ`, the critical Donaldson–Trudinger Sobolev embedding
`OrliczW1Phi0.sobolevEmbeddingL` on domain Orlicz–Sobolev spaces, and continuous linear bridges to
classical `W^{1,p}_0(Ω)` and `L^q(Ω)` spaces under lower power growth.

## Main declarations

* `MeasureTheory.OrliczSpace.extendByZeroₗᵢ`, `MeasureTheory.OrliczSpace.restrictL`,
  `MeasureTheory.OrliczW1Phi0.extendByZeroL`: isometric zero-extension and bounded restriction.
* `MeasureTheory.OrliczW1Phi0.sobolevEmbeddingL`: continuous linear critical
  Donaldson–Trudinger Sobolev embedding `W^{1,Φ}_0(Ω) →L[ℝ] L^{Φ_*}(Ω)`.
* `MeasureTheory.OrliczW1Phi0.toW1p0L`, `MeasureTheory.OrliczW1Phi0.memLp_sobolevConjugateExp`,
  `MeasureTheory.OrliczW1Phi0.eLpNorm_val_le_of_pow_le`, `MeasureTheory.OrliczW1Phi0.toLpL`:
  bridges to classical `W^{1,p}_0(Ω)` and `L^q(Ω)` spaces under lower power growth.
-/

public noncomputable section

open Bornology Filter MeasureTheory PaperLib.MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace MeasureTheory

section ExtendRestrict

variable {E F : Type*} [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]

omit [TopologicalSpace E] [OpensMeasurableSpace E] [NormedSpace ℝ F] in
private lemma coeFn_toOrliczSpace_add {G : Type*} [NormedAddCommGroup G] {ν : Measure E}
    {Ψ : ℝ → ℝ} [Fact (IsNFunction Ψ)] {f g : E → G}
    (hf : MemOrlicz (toYoungFunction Ψ) f ν) (hg : MemOrlicz (toYoungFunction Ψ) g ν) :
    ⇑(hf.toOrliczSpace f + hg.toOrliczSpace g) =ᵐ[ν] fun x ↦ f x + g x := by
  let xf := hf.toOrliczSpace f
  let xg := hg.toOrliczSpace g
  change ⇑(xf + xg) =ᵐ[ν] fun x ↦ f x + g x
  filter_upwards [OrliczSpace.coeFn_add xf xg,
    OrliczSpace.coeFn_toOrliczSpace hf, OrliczSpace.coeFn_toOrliczSpace hg] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]

omit [TopologicalSpace E] [OpensMeasurableSpace E] in
private lemma coeFn_toOrliczSpace_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ν : Measure E} {Ψ : ℝ → ℝ} [Fact (IsNFunction Ψ)] (r : ℝ) {f : E → G}
    (hf : MemOrlicz (toYoungFunction Ψ) f ν) :
    ⇑(r • hf.toOrliczSpace f) =ᵐ[ν] fun x ↦ r • f x := by
  let xf := hf.toOrliczSpace f
  change ⇑(r • xf) =ᵐ[ν] fun x ↦ r • f x
  filter_upwards [OrliczSpace.coeFn_smul r xf,
    OrliczSpace.coeFn_toOrliczSpace hf] with x h1 h2
  rw [h1, Pi.smul_apply, h2]

omit [NormedSpace ℝ F] in
private lemma extendByZero_eLuxemburgNorm (Ω : Opens E) (f : OrliczSpace F Φ (μ.restrict Ω)) :
    eLuxemburgNorm (toYoungFunction Φ) ((Ω : Set E).indicator f) μ =
      eLuxemburgNorm (toYoungFunction Φ) f (μ.restrict Ω) := by
  rw [eLuxemburgNorm_def, eLuxemburgNorm_def]; congr 1; ext c; congr 1; ext _
  have hpt : (fun x ↦ toYoungFunction Φ (‖(Ω : Set E).indicator f x‖₊ / c)) =
      (Ω : Set E).indicator (fun x ↦ toYoungFunction Φ (‖f x‖₊ / c)) := by
    ext x; by_cases hx : x ∈ (Ω : Set E) <;> simp [hx, toYoungFunction_apply, hΦ.out.map_zero]
  rw [hpt, lintegral_indicator Ω.isOpen.measurableSet]

omit [NormedSpace ℝ F] in
private lemma extendByZero_memOrlicz (Ω : Opens E) (f : OrliczSpace F Φ (μ.restrict Ω)) :
    MemOrlicz (toYoungFunction Φ) ((Ω : Set E).indicator f) μ :=
  memOrlicz_iff.2 ⟨(OrliczSpace.stronglyMeasurable f).indicator Ω.isOpen.measurableSet
    |>.aestronglyMeasurable,
    (extendByZero_eLuxemburgNorm Ω f).trans_lt (OrliczSpace.eLuxemburgNorm_lt_top f)⟩

/-- Zero-extension of `OrliczSpace F Φ (μ.restrict Ω)` to `OrliczSpace F Φ μ`. -/
def OrliczSpace.extendByZeroₗᵢ (Ω : Opens E) :
    OrliczSpace F Φ (μ.restrict Ω) →ₗᵢ[ℝ] OrliczSpace F Φ μ :=
  let hnorm := extendByZero_eLuxemburgNorm (F := F) (Φ := Φ) (μ := μ) Ω
  let hmem := extendByZero_memOrlicz (F := F) (Φ := Φ) (μ := μ) Ω
  { toFun := fun f ↦ (hmem f).toOrliczSpace ((Ω : Set E).indicator f)
    map_add' := fun f g ↦ OrliczSpace.ext (by
      filter_upwards [OrliczSpace.coeFn_toOrliczSpace (hmem (f + g)),
        coeFn_toOrliczSpace_add (hmem f) (hmem g),
        (ae_restrict_iff' Ω.isOpen.measurableSet).1 (OrliczSpace.coeFn_add f g)] with x h1 h2 h3
      rw [h1, h2]
      by_cases hx : x ∈ (Ω : Set E)
      · simp only [indicator_of_mem hx, h3 hx, Pi.add_apply]
      · simp only [indicator_of_notMem hx, add_zero])
    map_smul' := fun r f ↦ OrliczSpace.ext (by
      filter_upwards [OrliczSpace.coeFn_toOrliczSpace (hmem (r • f)),
        coeFn_toOrliczSpace_smul r (hmem f),
        (ae_restrict_iff' Ω.isOpen.measurableSet).1 (OrliczSpace.coeFn_smul r f)] with x h1 h2 h3
      rw [RingHom.id_apply, h1, h2]
      by_cases hx : x ∈ (Ω : Set E)
      · simp only [indicator_of_mem hx, h3 hx, Pi.smul_apply]
      · simp only [indicator_of_notMem hx, smul_zero])
    norm_map' := fun f ↦ by
      change ‖(hmem f).toOrliczSpace ((Ω : Set E).indicator f)‖ = ‖f‖
      rw [OrliczSpace.norm_toOrliczSpace (hmem f), OrliczSpace.norm_def, luxemburgNorm_def,
        luxemburgNorm_def, hnorm f] }

/-- Almost-everywhere evaluation of `OrliczSpace.extendByZeroₗᵢ` as `(Ω : Set E).indicator f`. -/
theorem OrliczSpace.coeFn_extendByZeroₗᵢ {Ω : Opens E} (f : OrliczSpace F Φ (μ.restrict Ω)) :
    ⇑(OrliczSpace.extendByZeroₗᵢ (F := F) (Φ := Φ) (μ := μ) Ω f) =ᵐ[μ]
      (Ω : Set E).indicator f :=
  OrliczSpace.coeFn_toOrliczSpace (extendByZero_memOrlicz Ω f)

omit [OpensMeasurableSpace E] [NormedSpace ℝ F] in
private lemma restrictL_eLuxemburgNorm_le (Ω : Opens E) (f : OrliczSpace F Φ μ) :
    eLuxemburgNorm (toYoungFunction Φ) f (μ.restrict Ω) ≤
      eLuxemburgNorm (toYoungFunction Φ) f μ := by
  rw [eLuxemburgNorm_def, eLuxemburgNorm_def]
  exact iInf₂_mono fun c _ ↦ iInf_mono' fun hc ↦
    ⟨(lintegral_mono' Measure.restrict_le_self le_rfl).trans hc, le_rfl⟩

omit [OpensMeasurableSpace E] [NormedSpace ℝ F] in
private lemma restrictL_memOrlicz (Ω : Opens E) (f : OrliczSpace F Φ μ) :
    MemOrlicz (toYoungFunction Φ) (f : E → F) (μ.restrict Ω) :=
  memOrlicz_iff.2 ⟨(OrliczSpace.aestronglyMeasurable f).mono_measure Measure.restrict_le_self,
    (restrictL_eLuxemburgNorm_le Ω f).trans_lt (OrliczSpace.eLuxemburgNorm_lt_top f)⟩

/-- Restriction of `OrliczSpace F Φ μ` to `OrliczSpace F Φ (μ.restrict Ω)`. -/
def OrliczSpace.restrictL (Ω : Opens E) :
    OrliczSpace F Φ μ →L[ℝ] OrliczSpace F Φ (μ.restrict Ω) :=
  let L : OrliczSpace F Φ μ →ₗ[ℝ] OrliczSpace F Φ (μ.restrict Ω) :=
    { toFun := fun f ↦ (restrictL_memOrlicz Ω f).toOrliczSpace (f : E → F)
      map_add' := fun f g ↦ OrliczSpace.ext (by
        filter_upwards [OrliczSpace.coeFn_toOrliczSpace (restrictL_memOrlicz Ω (f + g)),
          coeFn_toOrliczSpace_add (Ψ := Φ) (restrictL_memOrlicz Ω f) (restrictL_memOrlicz Ω g),
          ae_restrict_of_ae (OrliczSpace.coeFn_add f g)] with x h1 h2 h3
        rw [h1, h2, h3, Pi.add_apply])
      map_smul' := fun r f ↦ OrliczSpace.ext (by
        filter_upwards [OrliczSpace.coeFn_toOrliczSpace (restrictL_memOrlicz Ω (r • f)),
          coeFn_toOrliczSpace_smul (Ψ := Φ) r (restrictL_memOrlicz Ω f),
          ae_restrict_of_ae (OrliczSpace.coeFn_smul r f)] with x h1 h2 h3
        rw [RingHom.id_apply, h1, h2, h3, Pi.smul_apply]) }
  L.mkContinuous 1 fun f ↦ by
    change ‖(restrictL_memOrlicz Ω f).toOrliczSpace (f : E → F)‖ ≤ 1 * ‖f‖
    rw [one_mul, OrliczSpace.norm_toOrliczSpace, OrliczSpace.norm_def, luxemburgNorm_def,
      luxemburgNorm_def]
    exact ENNReal.toReal_mono (OrliczSpace.eLuxemburgNorm_lt_top f).ne
      (restrictL_eLuxemburgNorm_le Ω f)

omit [OpensMeasurableSpace E] in
/-- Almost-everywhere agreement on `Ω` between `OrliczSpace.restrictL Ω f` and `f`. -/
theorem OrliczSpace.coeFn_restrictL {Ω : Opens E} (f : OrliczSpace F Φ μ) :
    ⇑(OrliczSpace.restrictL (F := F) (Φ := Φ) (μ := μ) Ω f) =ᵐ[μ.restrict Ω] f :=
  OrliczSpace.coeFn_toOrliczSpace (restrictL_memOrlicz Ω f)

omit [OpensMeasurableSpace E] in
/-- Contractivity `‖restrictL Ω f‖ ≤ ‖f‖` of restriction on `OrliczSpace`. -/
theorem OrliczSpace.norm_restrictL_le {Ω : Opens E} (f : OrliczSpace F Φ μ) :
    ‖OrliczSpace.restrictL (F := F) (Φ := Φ) (μ := μ) Ω f‖ ≤ ‖f‖ := by
  have h : ‖OrliczSpace.restrictL (F := F) (Φ := Φ) (μ := μ) Ω‖ ≤ 1 := by
    dsimp [OrliczSpace.restrictL]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖OrliczSpace.restrictL (F := F) (Φ := Φ) (μ := μ) Ω f‖
      ≤ ‖OrliczSpace.restrictL (F := F) (Φ := Φ) (μ := μ) Ω‖ * ‖f‖ :=
        (OrliczSpace.restrictL (F := F) (Φ := Φ) (μ := μ) Ω).le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right h (norm_nonneg f)
    _ = ‖f‖ := one_mul ‖f‖

end ExtendRestrict

section OrliczW1Phi0Embeddings

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma integrable_comp_norm_of_scaling {F : Type*} [NormedAddCommGroup F] {ν : Measure E}
    {ℓ m : ℝ} (hℓm : ℓ ≤ m) (hsc : HasScalingBounds Φ ℓ m) (f : OrliczSpace F Φ ν) :
    Integrable (fun x ↦ Φ ‖f x‖) ν := by
  have hmod : orliczModular (toYoungFunction Φ) f ν < ∞ :=
    ((memOrlicz_iff_orliczModular_lt_top hΦ.out.isYoungFunction
      (hsc.satisfiesDelta2 hΦ.out hℓm)).1 (OrliczSpace.memOrlicz f)).2
  rw [orliczModular_def] at hmod
  refine (lintegral_ofReal_ne_top_iff_integrable
    (hΦ.out.continuous.comp_aestronglyMeasurable (OrliczSpace.aestronglyMeasurable f).norm)
    (Eventually.of_forall fun _ ↦ hΦ.out.nonneg _)).1 ?_
  simpa only [toYoungFunction_apply, coe_nnNorm] using hmod.ne

private lemma extendByZero_grad_ofTestFunction {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    OrliczSpace.extendByZeroₗᵢ (F := E) (Φ := Φ) (μ := μ) Ω
        (OrliczW1Phi.grad (OrliczW1Phi.ofTestFunctionₗ E Φ μ Ω φ)) =
      (D1Phi.ofTestFunctionₗ E Φ μ (TestFunction.monoCLM ℝ φ) : OrliczSpace E Φ μ) := by
  let φ_top : 𝓓((⊤ : Opens E), ℝ) := TestFunction.monoCLM ℝ φ
  have hφ_top : (φ_top : E → ℝ) = (φ : E → ℝ) := by ext x; rw [TestFunction.monoCLM_apply]; simp
  have hgrad_ae : ∀ᵐ x ∂μ, x ∈ (Ω : Set E) →
      (OrliczW1Phi.grad (OrliczW1Phi.ofTestFunctionₗ E Φ μ Ω φ) : E → E) x = ∇ (φ : E → ℝ) x :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).1 (OrliczW1Phi.grad_ofTestFunctionₗ_ae φ)
  apply OrliczSpace.ext
  filter_upwards [OrliczSpace.coeFn_extendByZeroₗᵢ (Ω := Ω)
      (OrliczW1Phi.grad (OrliczW1Phi.ofTestFunctionₗ E Φ μ Ω φ)),
    coeFn_gradientTestFunctionOrlicz (μ := μ) (Φ := Φ) φ_top, hgrad_ae] with x hx1 hx2 hx3
  rw [D1Phi.coe_ofTestFunctionₗ, hx2, hx1, hφ_top]
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [indicator_of_mem hxΩ, hx3 hxΩ]
  · rw [indicator_of_notMem hxΩ]
    have hfd : fderiv ℝ (φ : E → ℝ) x = 0 :=
      Function.notMem_support.1 fun h ↦ hxΩ (φ.tsupport_subset (support_fderiv_subset ℝ h))
    simp [_root_.gradient, hfd]

private lemma extendByZeroL_mem_d1PhiSubmodule {Ω : Opens E} (u : OrliczW1Phi0 E Φ μ Ω) :
    OrliczSpace.extendByZeroₗᵢ (F := E) (Φ := Φ) (μ := μ) Ω (OrliczW1Phi0.grad u) ∈
      d1PhiSubmodule E Φ μ := by
  have hclosed : IsClosed {w : OrliczW1Phi E Φ μ Ω |
      (OrliczSpace.extendByZeroₗᵢ (F := E) (Φ := Φ) (μ := μ) Ω (OrliczW1Phi.grad w)) ∈
        (d1PhiSubmodule E Φ μ : Set (OrliczSpace E Φ μ))} :=
    (d1PhiSubmodule E Φ μ).isClosed.preimage
      ((OrliczSpace.extendByZeroₗᵢ (F := E) Ω).continuous.comp OrliczW1Phi.gradL.continuous)
  refine orliczW1Phi0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_)
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2)
  rw [Set.mem_ofPred_eq, extendByZero_grad_ofTestFunction]
  exact (ClosedSubmodule.mem_toSubmodule_iff _ _).1
    (D1Phi.ofTestFunctionₗ E Φ μ (TestFunction.monoCLM ℝ φ)).2

/-- Zero-extension of `OrliczW1Phi0 E Φ μ Ω` into `D1Phi E Φ μ`. -/
def OrliczW1Phi0.extendByZeroL {Ω : Opens E} :
    OrliczW1Phi0 E Φ μ Ω →L[ℝ] D1Phi E Φ μ :=
  let T : OrliczW1Phi0 E Φ μ Ω →L[ℝ] OrliczSpace E Φ μ :=
    (OrliczSpace.extendByZeroₗᵢ (F := E) (Φ := Φ) (μ := μ) Ω).toContinuousLinearMap.comp
      OrliczW1Phi0.gradL
  { toLinearMap :=
      { toFun := fun u ↦ ⟨T u, extendByZeroL_mem_d1PhiSubmodule u⟩,
        map_add' := fun u v ↦ Subtype.ext (T.map_add u v),
        map_smul' := fun r u ↦ Subtype.ext (T.map_smul r u) }
    cont := T.continuous.subtype_mk _ }

@[simp]
theorem OrliczW1Phi0.coe_extendByZeroL {Ω : Opens E} (u : OrliczW1Phi0 E Φ μ Ω) :
    (OrliczW1Phi0.extendByZeroL u : OrliczSpace E Φ μ) =
      OrliczSpace.extendByZeroₗᵢ (F := E) (Φ := Φ) (μ := μ) Ω (OrliczW1Phi0.grad u) := by
  rfl

/-- Zero-extension into `D1Phi E Φ μ` preserves the gradient norm `‖grad u‖`. -/
theorem OrliczW1Phi0.norm_extendByZeroL {Ω : Opens E} (u : OrliczW1Phi0 E Φ μ Ω) :
    ‖OrliczW1Phi0.extendByZeroL u‖ = ‖OrliczW1Phi0.grad u‖ := by
  rw [← Submodule.norm_coe, OrliczW1Phi0.coe_extendByZeroL,
    (OrliczSpace.extendByZeroₗᵢ (F := E) (Φ := Φ) (μ := μ) Ω).norm_map]

/-- The whole-space Donaldson–Trudinger Sobolev value of `extendByZeroL u` agrees `μ`-almost
everywhere with `(Ω : Set E).indicator (val u)`. -/
theorem OrliczW1Phi0.sobolevEmbeddingL_extendByZeroL_ae {Ω : Opens E}
    {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    (u : OrliczW1Phi0 E Φ μ Ω) :
    have : Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ)) :=
      ⟨isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc⟩
    ⇑(D1Phi.sobolevEmbeddingL (OrliczW1Phi0.extendByZeroL u)) =ᵐ[μ]
      (Ω : Set E).indicator (OrliczW1Phi0.val u) := by
  have : Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ)) :=
    ⟨isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc⟩
  have hball : ∀ k : ℕ,
      (fun x ↦ D1Phi.sobolevEmbeddingL (OrliczW1Phi0.extendByZeroL u) x) =ᵐ[
        μ.restrict (Metric.ball (0 : E) (k + 1))]
      (fun x ↦ OrliczSpace.extendByZeroₗᵢ (F := ℝ) (Φ := Φ) (μ := μ) Ω
        (OrliczW1Phi0.val u) x) := fun k ↦ by
    let B : Set E := Metric.ball (0 : E) (k + 1)
    have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hB_fin : μ B ≠ ∞ := Metric.isBounded_ball.measure_lt_top.ne
    let L₁ : OrliczW1Phi0 E Φ μ Ω →L[ℝ] Lp ℝ 1 (μ.restrict B) :=
      (OrliczSpace.toL1RestrictCLM hB_meas hB_fin).comp
        (D1Phi.sobolevEmbeddingL.comp (OrliczW1Phi0.extendByZeroL))
    let L₂ : OrliczW1Phi0 E Φ μ Ω →L[ℝ] Lp ℝ 1 (μ.restrict B) :=
      (OrliczSpace.toL1RestrictCLM hB_meas hB_fin).comp
        ((OrliczSpace.extendByZeroₗᵢ (F := ℝ) (Φ := Φ) (μ := μ) Ω).toContinuousLinearMap.comp
          OrliczW1Phi0.valL)
    have heq : L₁ u = L₂ u := congrFun
      ((OrliczW1Phi0.denseRange_ofTestFunctionₗ (E := E) (Φ := Φ) (μ := μ)
        (Ω := Ω)).equalizer L₁.continuous L₂.continuous (funext fun φ ↦ by
        let φ_top : 𝓓((⊤ : Opens E), ℝ) := TestFunction.monoCLM ℝ φ
        have hφ_top : (φ_top : E → ℝ) = (φ : E → ℝ) := by
          ext x; rw [TestFunction.monoCLM_apply]; simp
        have h_ext : OrliczW1Phi0.extendByZeroL (OrliczW1Phi0.ofTestFunctionₗ E Φ μ Ω φ) =
            D1Phi.ofTestFunctionₗ E Φ μ φ_top := Subtype.ext (extendByZero_grad_ofTestFunction φ)
        have hval_ae : ∀ᵐ x ∂μ, x ∈ (Ω : Set E) →
            (OrliczW1Phi0.val (OrliczW1Phi0.ofTestFunctionₗ E Φ μ Ω φ) : E → ℝ) x = φ x :=
          (ae_restrict_iff' Ω.isOpen.measurableSet).1 (OrliczW1Phi.val_ofTestFunctionₗ_ae φ)
        apply Lp.ext
        filter_upwards [
          OrliczSpace.coeFn_toL1RestrictCLM hB_meas hB_fin
            (D1Phi.sobolevEmbeddingL (OrliczW1Phi0.extendByZeroL
              (OrliczW1Phi0.ofTestFunctionₗ E Φ μ Ω φ))),
          OrliczSpace.coeFn_toL1RestrictCLM hB_meas hB_fin
            (OrliczSpace.extendByZeroₗᵢ (F := ℝ) (Φ := Φ) (μ := μ) Ω
              (OrliczW1Phi0.val (OrliczW1Phi0.ofTestFunctionₗ E Φ μ Ω φ))),
          ae_restrict_of_ae (coeFn_testFunctionOrlicz (μ := μ)
            (Φ := sobolevConjugate (Module.finrank ℝ E) Φ) φ_top),
          ae_restrict_of_ae (OrliczSpace.coeFn_extendByZeroₗᵢ (Ω := Ω)
            (OrliczW1Phi0.val (OrliczW1Phi0.ofTestFunctionₗ E Φ μ Ω φ))),
          ae_restrict_of_ae hval_ae] with
            x hL1 hL2 htop hext hvalx
        have hL1' : (L₁ (OrliczW1Phi0.ofTestFunctionₗ E Φ μ Ω φ)) x = _ := hL1
        have hL2' : (L₂ (OrliczW1Phi0.ofTestFunctionₗ E Φ μ Ω φ)) x = _ := hL2
        change (L₁ (OrliczW1Phi0.ofTestFunctionₗ E Φ μ Ω φ)) x =
          (L₂ (OrliczW1Phi0.ofTestFunctionₗ E Φ μ Ω φ)) x
        rw [hL1', hL2', h_ext, D1Phi.sobolevEmbeddingL_ofTestFunctionₗ hN hℓ hℓm hmN hsc,
          htop, hφ_top, hext]
        by_cases hxΩ : x ∈ (Ω : Set E)
        · rw [indicator_of_mem hxΩ, hvalx hxΩ]
        · rw [indicator_of_notMem hxΩ]
          exact image_eq_zero_of_notMem_tsupport fun h ↦ hxΩ (φ.tsupport_subset h))) u
    filter_upwards [OrliczSpace.coeFn_toL1RestrictCLM hB_meas hB_fin
        (D1Phi.sobolevEmbeddingL (OrliczW1Phi0.extendByZeroL u)),
      OrliczSpace.coeFn_toL1RestrictCLM hB_meas hB_fin
        (OrliczSpace.extendByZeroₗᵢ (F := ℝ) (Φ := Φ) (μ := μ) Ω (OrliczW1Phi0.val u)),
      Lp.ext_iff.1 heq] with x hx1 hx2 hx3
    have hx1' : (L₁ u) x = _ := hx1
    have hx2' : (L₂ u) x = _ := hx2
    exact hx1'.symm.trans (hx3.trans hx2')
  have hs_meas : ∀ k : ℕ, MeasurableSet (Metric.ball (0 : E) (k + 1)) :=
    fun k ↦ Metric.isOpen_ball.measurableSet
  have hae_ext : ⇑(D1Phi.sobolevEmbeddingL (OrliczW1Phi0.extendByZeroL u)) =ᵐ[μ]
      ⇑(OrliczSpace.extendByZeroₗᵢ (F := ℝ) (Φ := Φ) (μ := μ) Ω (OrliczW1Phi0.val u)) := by
    have h := (ae_restrict_iUnion_iff (fun k : ℕ ↦ Metric.ball (0 : E) (k + 1)) _).2 hball
    rwa [Metric.iUnion_ball_nat_succ (0 : E), Measure.restrict_univ] at h
  exact hae_ext.trans (OrliczSpace.coeFn_extendByZeroₗᵢ (Ω := Ω) (OrliczW1Phi0.val u))

/-- **Critical Donaldson–Trudinger Sobolev embedding on `OrliczW1Phi0 E Φ μ Ω`**. -/
def OrliczW1Phi0.sobolevEmbeddingL {Ω : Opens E}
    {ℓ m : ℝ} (_ : 2 ≤ Module.finrank ℝ E) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m) :
    OrliczW1Phi0 E Φ μ Ω →L[ℝ]
      @OrliczSpace E ℝ _ _ (sobolevConjugate (Module.finrank ℝ E) Φ)
        ⟨isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc⟩ (μ.restrict Ω) :=
  have : Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ)) :=
    ⟨isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc⟩
  (OrliczSpace.restrictL (F := ℝ)
    (Φ := sobolevConjugate (Module.finrank ℝ E) Φ) (μ := μ) Ω).comp
    (D1Phi.sobolevEmbeddingL.comp (OrliczW1Phi0.extendByZeroL))

/-- Almost-everywhere agreement on `Ω` between `OrliczW1Phi0.sobolevEmbeddingL` and `val u`. -/
theorem OrliczW1Phi0.coeFn_sobolevEmbeddingL_ae {Ω : Opens E}
    {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    (u : OrliczW1Phi0 E Φ μ Ω) :
    have : Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ)) :=
      ⟨isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc⟩
    ⇑(OrliczW1Phi0.sobolevEmbeddingL hN hℓ hℓm hmN hsc u) =ᵐ[μ.restrict Ω]
      OrliczW1Phi0.val u := by
  have : Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ)) :=
    ⟨isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc⟩
  filter_upwards [OrliczSpace.coeFn_restrictL (Ω := Ω)
      (D1Phi.sobolevEmbeddingL (OrliczW1Phi0.extendByZeroL u)),
    ae_restrict_of_ae (OrliczW1Phi0.sobolevEmbeddingL_extendByZeroL_ae hN hℓ hℓm hmN hsc u),
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2 hxΩ
  rw [OrliczW1Phi0.sobolevEmbeddingL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hx1, hx2, indicator_of_mem hxΩ]

/-- Donaldson–Trudinger critical Orlicz–Sobolev norm bound on `OrliczW1Phi0 E Φ μ Ω`. -/
theorem OrliczW1Phi0.norm_sobolevEmbeddingL_le {Ω : Opens E}
    {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    (u : OrliczW1Phi0 E Φ μ Ω) :
    have : Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ)) :=
      ⟨isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc⟩
    ‖OrliczW1Phi0.sobolevEmbeddingL hN hℓ hℓm hmN hsc u‖ ≤
      donaldsonTrudingerConst E μ * ‖OrliczW1Phi0.grad u‖ := by
  have : Fact (IsNFunction (sobolevConjugate (Module.finrank ℝ E) Φ)) :=
    ⟨isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc⟩
  calc ‖OrliczW1Phi0.sobolevEmbeddingL hN hℓ hℓm hmN hsc u‖
      ≤ ‖D1Phi.sobolevEmbeddingL (OrliczW1Phi0.extendByZeroL u)‖ :=
        OrliczSpace.norm_restrictL_le _
    _ ≤ donaldsonTrudingerConst E μ * ‖OrliczW1Phi0.extendByZeroL u‖ :=
        D1Phi.norm_sobolevEmbeddingL_le hN hℓ hℓm hmN hsc _
    _ = donaldsonTrudingerConst E μ * ‖OrliczW1Phi0.grad u‖ := by
        rw [OrliczW1Phi0.norm_extendByZeroL]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma memLp_of_pow_le_orlicz {G : Type*} [NormedAddCommGroup G] {ν : Measure E}
    {C p : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p) (hpow : ∀ t, C * |t| ^ p ≤ Φ t)
    (f : OrliczSpace G Φ ν) :
    MemLp (f : E → G) (ENNReal.ofReal p) ν ∧
      eLpNorm (f : E → G) (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (C⁻¹ ^ (1 / p)) * ‖f‖ₑ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hqt : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqp : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have haesm : AEStronglyMeasurable (f : E → G) ν := OrliczSpace.aestronglyMeasurable f
  rcases eq_or_ne ‖f‖ₑ 0 with hf0 | hf0
  · have hae : (f : E → G) =ᵐ[ν] 0 := by
      rw [OrliczSpace.enorm_def] at hf0
      exact (eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦ.out.isYoungFunction haesm).1 hf0
    have hel : eLpNorm (f : E → G) (ENNReal.ofReal p) ν = 0 := by
      rw [eLpNorm_congr_ae hae, eLpNorm_zero]
    have hlt0 : eLpNorm (f : E → G) (ENNReal.ofReal p) ν < ∞ := by
      rw [hel]; exact ENNReal.zero_lt_top
    have hle0 : eLpNorm (f : E → G) (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (C⁻¹ ^ (1 / p)) * ‖f‖ₑ :=
      by rw [hel]; exact bot_le
    exact ⟨memLp_iff.2 hlt0, hle0⟩
  have hflt : ‖f‖ₑ < ∞ := by rw [OrliczSpace.enorm_def]; exact OrliczSpace.eLuxemburgNorm_lt_top f
  lift ‖f‖ₑ to ℝ≥0 using hflt.ne with r hr
  have hr_pos : 0 < r := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hf0)
  have hint : ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / r) ∂ν ≤ 1 := by
    refine (eLuxemburgNorm_le_coe_iff hΦ.out.isYoungFunction haesm hr_pos).1 ?_
    rw [← OrliczSpace.enorm_def, hr]
  have hpt : ∀ x, ‖f x‖ₑ ^ p ≤
      (r : ℝ≥0∞) ^ p * ENNReal.ofReal C⁻¹ * toYoungFunction Φ (‖f x‖₊ / r) := fun x ↦ by
    have hreal : ‖f x‖ ^ p ≤ (r : ℝ) ^ p * C⁻¹ * Φ (‖f x‖ / (r : ℝ)) := by
      have h1 : C * (‖f x‖ / (r : ℝ)) ^ p ≤ Φ (‖f x‖ / (r : ℝ)) := by
        simpa [abs_of_nonneg (div_nonneg (norm_nonneg _) (NNReal.coe_nonneg _))] using
          hpow (‖f x‖ / (r : ℝ))
      have h2 : (‖f x‖ / (r : ℝ)) ^ p ≤ C⁻¹ * Φ (‖f x‖ / (r : ℝ)) := (le_inv_mul_iff₀ hC).2 h1
      rw [Real.div_rpow (norm_nonneg _) (NNReal.coe_nonneg _),
        div_le_iff₀ (Real.rpow_pos_of_pos (NNReal.coe_pos.2 hr_pos) _)] at h2
      linarith
    have henn := ENNReal.ofReal_le_ofReal hreal
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm,
      ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
        (inv_nonneg.2 hC.le)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hp0.le,
      ENNReal.ofReal_coe_nnreal] at henn
    simpa [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm] using henn
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ p ∂ν ≤ (r : ℝ≥0∞) ^ p * ENNReal.ofReal C⁻¹ := by
    calc ∫⁻ x, ‖f x‖ₑ ^ p ∂ν
        ≤ ∫⁻ x, (r : ℝ≥0∞) ^ p * ENNReal.ofReal C⁻¹ * toYoungFunction Φ (‖f x‖₊ / r) ∂ν :=
          lintegral_mono hpt
      _ = (r : ℝ≥0∞) ^ p * ENNReal.ofReal C⁻¹ * ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / r) ∂ν :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top) ENNReal.ofReal_ne_top)
      _ ≤ (r : ℝ≥0∞) ^ p * ENNReal.ofReal C⁻¹ * 1 := mul_le_mul_of_nonneg_left hint zero_le
      _ = (r : ℝ≥0∞) ^ p * ENNReal.ofReal C⁻¹ := mul_one _
  have hel : eLpNorm (f : E → G) (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (C⁻¹ ^ (1 / p)) * ‖f‖ₑ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt haesm, hqp]
    calc (∫⁻ x, ‖f x‖ₑ ^ p ∂ν) ^ (1 / p)
        ≤ ((r : ℝ≥0∞) ^ p * ENNReal.ofReal C⁻¹) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = (r : ℝ≥0∞) ^ (p * (1 / p)) * (ENNReal.ofReal C⁻¹) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
      _ = ENNReal.ofReal (C⁻¹ ^ (1 / p)) * ‖f‖ₑ := by
          rw [mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
            ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hC.le) (by positivity), mul_comm, ← hr]
  have hflt' : ‖f‖ₑ < ∞ := by rw [← hr]; exact ENNReal.coe_lt_top
  have hlt : eLpNorm (f : E → G) (ENNReal.ofReal p) ν < ∞ :=
    hel.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hflt')
  exact ⟨memLp_iff.2 hlt, by rw [hr]; exact hel⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma orliczToLpOfPow_add {G : Type*} [NormedAddCommGroup G]
    {ν : Measure E} {C p : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p) (hpow : ∀ t, C * |t| ^ p ≤ Φ t)
    (f g : OrliczSpace G Φ ν) :
    MemLp.toLp (↑(f + g) : E → G) (memLp_of_pow_le_orlicz hC hp1 hpow (f + g)).1 =
      MemLp.toLp (f : E → G) (memLp_of_pow_le_orlicz hC hp1 hpow f).1 +
        MemLp.toLp (g : E → G) (memLp_of_pow_le_orlicz hC hp1 hpow g).1 := by
  let f' := MemLp.toLp (f : E → G) (memLp_of_pow_le_orlicz hC hp1 hpow f).1
  let g' := MemLp.toLp (g : E → G) (memLp_of_pow_le_orlicz hC hp1 hpow g).1
  change MemLp.toLp (↑(f + g) : E → G) (memLp_of_pow_le_orlicz hC hp1 hpow (f + g)).1 = f' + g'
  apply Lp.ext
  filter_upwards [(memLp_of_pow_le_orlicz hC hp1 hpow (f + g)).1.coeFn_toLp,
    Lp.coeFn_add f' g',
    (memLp_of_pow_le_orlicz hC hp1 hpow f).1.coeFn_toLp,
    (memLp_of_pow_le_orlicz hC hp1 hpow g).1.coeFn_toLp,
    OrliczSpace.coeFn_add f g] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma orliczToLpOfPow_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ν : Measure E} {C p : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p) (hpow : ∀ t, C * |t| ^ p ≤ Φ t)
    (r : ℝ) (f : OrliczSpace G Φ ν) :
    MemLp.toLp (↑(r • f) : E → G) (memLp_of_pow_le_orlicz hC hp1 hpow (r • f)).1 =
      r • MemLp.toLp (f : E → G) (memLp_of_pow_le_orlicz hC hp1 hpow f).1 := by
  let f' := MemLp.toLp (f : E → G) (memLp_of_pow_le_orlicz hC hp1 hpow f).1
  change MemLp.toLp (↑(r • f) : E → G) (memLp_of_pow_le_orlicz hC hp1 hpow (r • f)).1 = r • f'
  apply Lp.ext
  filter_upwards [(memLp_of_pow_le_orlicz hC hp1 hpow (r • f)).1.coeFn_toLp,
    Lp.coeFn_smul r f',
    (memLp_of_pow_le_orlicz hC hp1 hpow f).1.coeFn_toLp,
    OrliczSpace.coeFn_smul r f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma orliczToLpOfPow_norm {G : Type*} [NormedAddCommGroup G]
    {ν : Measure E} {C p : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p) (hpow : ∀ t, C * |t| ^ p ≤ Φ t)
    (f : OrliczSpace G Φ ν) :
    ‖MemLp.toLp (f : E → G) (memLp_of_pow_le_orlicz hC hp1 hpow f).1‖ ≤
      (C⁻¹ ^ (1 / p)) * ‖f‖ := by
  have hK : 0 ≤ C⁻¹ ^ (1 / p) := Real.rpow_nonneg (inv_nonneg.2 hC.le) _
  rw [Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK (norm_nonneg _)) ?_
  rw [ENNReal.ofReal_mul hK, ofReal_norm]
  exact (memLp_of_pow_le_orlicz hC hp1 hpow f).2

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private def orliczToLpOfPow {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {ν : Measure E}
    {C p : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p) (hpow : ∀ t, C * |t| ^ p ≤ Φ t)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    OrliczSpace G Φ ν →L[ℝ] Lp G (ENNReal.ofReal p) ν :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ MemLp.toLp (f : E → G) (memLp_of_pow_le_orlicz hC hp1 hpow f).1
      map_add' := orliczToLpOfPow_add hC hp1 hpow
      map_smul' := orliczToLpOfPow_smul hC hp1 hpow }
    (C⁻¹ ^ (1 / p)) (orliczToLpOfPow_norm hC hp1 hpow)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma coeFn_orliczToLpOfPow {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ν : Measure E} {C p : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p) (hpow : ∀ t, C * |t| ^ p ≤ Φ t)
    [Fact (1 ≤ ENNReal.ofReal p)] (f : OrliczSpace G Φ ν) :
    ⇑(orliczToLpOfPow hC hp1 hpow f) =ᵐ[ν] f := by
  change ⇑(MemLp.toLp (f : E → G) (memLp_of_pow_le_orlicz hC hp1 hpow f).1) =ᵐ[ν] f
  exact MemLp.coeFn_toLp _

private lemma toW1p0Amb_hasWeakFDerivOn {Ω : Opens E} {C p : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p)
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t) [Fact (1 ≤ ENNReal.ofReal p)]
    (w : OrliczW1Phi E Φ μ Ω) :
    TauCeti.HasWeakFDerivOn μ Ω (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.val w))
      (fun x ↦ innerSL ℝ ((orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.grad w)) x)) :=
  ((OrliczW1Phi.hasWeakFDerivOn w).congr_ae
    (coeFn_orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.val w)).symm).congr_ae_deriv
    ((coeFn_orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.grad w)).symm.mono fun x hx ↦ by
      change (innerSL ℝ) ((OrliczW1Phi.grad w : E → E) x) =
        (innerSL ℝ) (((orliczToLpOfPow hC hp1 hpow) (OrliczW1Phi.grad w) : E → E) x)
      rw [hx])

private lemma toW1p0Amb_norm {Ω : Opens E} {C p : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p)
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t) [Fact (1 ≤ ENNReal.ofReal p)]
    (w : OrliczW1Phi E Φ μ Ω) :
    ‖TauCeti.W1p.mk (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.val w))
      (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.grad w))
      (toW1p0Amb_hasWeakFDerivOn hC hp1 hpow w)‖ ≤ (C⁻¹ ^ (1 / p)) * ‖w‖ := by
  let L₁ := orliczToLpOfPow (G := ℝ) (ν := μ.restrict Ω) hC hp1 hpow
  let L₂ := orliczToLpOfPow (G := E) (ν := μ.restrict Ω) hC hp1 hpow
  let K : ℝ := C⁻¹ ^ (1 / p)
  have hK_nn : 0 ≤ K := Real.rpow_nonneg (inv_nonneg.2 hC.le) _
  have hv : ‖L₁ (OrliczW1Phi.val w)‖ ≤ K * ‖OrliczW1Phi.val w‖ :=
    (L₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ hK_nn _) (norm_nonneg _))
  have hg : ‖L₂ (OrliczW1Phi.grad w)‖ ≤ K * ‖OrliczW1Phi.grad w‖ :=
    (L₂.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ hK_nn _) (norm_nonneg _))
  let m := TauCeti.W1p.mk (L₁ (OrliczW1Phi.val w)) (L₂ (OrliczW1Phi.grad w))
    (toW1p0Amb_hasWeakFDerivOn hC hp1 hpow w)
  calc ‖m‖
      ≤ ‖TauCeti.W1p.value m‖ + ‖TauCeti.W1p.gradient m‖ :=
        TauCeti.W1p.norm_le_norm_value_add_norm_gradient m
    _ ≤ K * ‖OrliczW1Phi.val w‖ + K * ‖OrliczW1Phi.grad w‖ := by
        rw [TauCeti.W1p.value_mk, TauCeti.W1p.gradient_mk]; exact add_le_add hv hg
    _ = K * ‖w‖ := by rw [← mul_add, ← OrliczW1Phi.norm_eq_add]

private lemma toW1p0Amb_add {Ω : Opens E} {C p : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p)
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t) [Fact (1 ≤ ENNReal.ofReal p)]
    (w₁ w₂ : OrliczW1Phi E Φ μ Ω) :
    TauCeti.W1p.mk (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.val (w₁ + w₂)))
        (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.grad (w₁ + w₂)))
        (toW1p0Amb_hasWeakFDerivOn hC hp1 hpow (w₁ + w₂)) =
      TauCeti.W1p.mk (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.val w₁))
          (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.grad w₁))
          (toW1p0Amb_hasWeakFDerivOn hC hp1 hpow w₁) +
        TauCeti.W1p.mk (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.val w₂))
          (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.grad w₂))
          (toW1p0Amb_hasWeakFDerivOn hC hp1 hpow w₂) := by
  let m₁ := TauCeti.W1p.mk (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.val w₁))
    (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.grad w₁)) (toW1p0Amb_hasWeakFDerivOn hC hp1 hpow w₁)
  let m₂ := TauCeti.W1p.mk (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.val w₂))
    (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.grad w₂)) (toW1p0Amb_hasWeakFDerivOn hC hp1 hpow w₂)
  apply TauCeti.W1p.ext
  · rw [← TauCeti.W1p.valueL_apply (m₁ + m₂), map_add, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.value_mk, TauCeti.W1p.value_mk, TauCeti.W1p.value_mk,
      OrliczW1Phi.val_add, map_add]
  · rw [← TauCeti.W1p.gradientL_apply (m₁ + m₂), map_add, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradient_mk, TauCeti.W1p.gradient_mk,
      TauCeti.W1p.gradient_mk, OrliczW1Phi.grad_add, map_add]

private lemma toW1p0Amb_smul {Ω : Opens E} {C p : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p)
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t) [Fact (1 ≤ ENNReal.ofReal p)]
    (r : ℝ) (w : OrliczW1Phi E Φ μ Ω) :
    TauCeti.W1p.mk (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.val (r • w)))
        (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.grad (r • w)))
        (toW1p0Amb_hasWeakFDerivOn hC hp1 hpow (r • w)) =
      r • TauCeti.W1p.mk (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.val w))
          (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.grad w))
          (toW1p0Amb_hasWeakFDerivOn hC hp1 hpow w) := by
  let m := TauCeti.W1p.mk (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.val w))
    (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.grad w)) (toW1p0Amb_hasWeakFDerivOn hC hp1 hpow w)
  apply TauCeti.W1p.ext
  · rw [← TauCeti.W1p.valueL_apply (r • m), map_smul, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.value_mk, TauCeti.W1p.value_mk, OrliczW1Phi.val_smul, map_smul]
  · rw [← TauCeti.W1p.gradientL_apply (r • m), map_smul, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.gradient_mk, TauCeti.W1p.gradient_mk, OrliczW1Phi.grad_smul, map_smul]

private def toW1p0Amb {Ω : Opens E} {C p : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p)
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t) [Fact (1 ≤ ENNReal.ofReal p)] :
    OrliczW1Phi E Φ μ Ω →L[ℝ] TauCeti.W1p μ Ω (ENNReal.ofReal p) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦
        TauCeti.W1p.mk (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.val w))
          (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.grad w))
          (toW1p0Amb_hasWeakFDerivOn hC hp1 hpow w)
      map_add' := toW1p0Amb_add hC hp1 hpow
      map_smul' := toW1p0Amb_smul hC hp1 hpow }
    (C⁻¹ ^ (1 / p)) (toW1p0Amb_norm hC hp1 hpow)

private lemma toW1p0Amb_value {Ω : Opens E} {C p : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p)
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t) [Fact (1 ≤ ENNReal.ofReal p)] (w : OrliczW1Phi E Φ μ Ω) :
    TauCeti.W1p.value (toW1p0Amb hC hp1 hpow w) =
      MemLp.toLp (OrliczW1Phi.val w : E → ℝ) (memLp_of_pow_le_orlicz hC hp1 hpow _).1 := by
  change TauCeti.W1p.value (TauCeti.W1p.mk (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.val w))
    (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.grad w)) _) = _
  rw [TauCeti.W1p.value_mk]; rfl

private lemma toW1p0Amb_gradient {Ω : Opens E} {C p : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p)
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t) [Fact (1 ≤ ENNReal.ofReal p)] (w : OrliczW1Phi E Φ μ Ω) :
    TauCeti.W1p.gradient (toW1p0Amb hC hp1 hpow w) =
      MemLp.toLp (OrliczW1Phi.grad w : E → E) (memLp_of_pow_le_orlicz hC hp1 hpow _).1 := by
  change TauCeti.W1p.gradient (TauCeti.W1p.mk (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.val w))
    (orliczToLpOfPow hC hp1 hpow (OrliczW1Phi.grad w)) _) = _
  rw [TauCeti.W1p.gradient_mk]; rfl

private lemma toW1p0Amb_mem_w1p0Submodule {Ω : Opens E} {C p : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p)
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t) [Fact (1 ≤ ENNReal.ofReal p)] (u : OrliczW1Phi0 E Φ μ Ω) :
    toW1p0Amb hC hp1 hpow u.1 ∈ TauCeti.w1p0Submodule μ Ω (ENNReal.ofReal p) := by
  have hclosed : IsClosed {w : OrliczW1Phi E Φ μ Ω |
      toW1p0Amb hC hp1 hpow w ∈ (TauCeti.w1p0Submodule μ Ω (ENNReal.ofReal p) :
        Set (TauCeti.W1p μ Ω (ENNReal.ofReal p)))} :=
    (TauCeti.w1p0Submodule μ Ω (ENNReal.ofReal p)).isClosed.preimage
      (toW1p0Amb hC hp1 hpow).continuous
  refine orliczW1Phi0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_)
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2)
  have heq : toW1p0Amb hC hp1 hpow (OrliczW1Phi.ofTestFunctionₗ E Φ μ Ω φ) =
      TauCeti.W1p.ofTestFunctionₗ μ Ω (ENNReal.ofReal p) φ := by
    apply TauCeti.W1p.ext <;> apply Lp.ext
    · rw [toW1p0Amb_value]
      filter_upwards [MemLp.coeFn_toLp (memLp_of_pow_le_orlicz hC hp1 hpow
          (OrliczW1Phi.val (OrliczW1Phi.ofTestFunctionₗ E Φ μ Ω φ))).1,
        TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := μ) (Omega := Ω) (p := ENNReal.ofReal p) φ,
        OrliczW1Phi.val_ofTestFunctionₗ_ae (Φ := Φ) (μ := μ) φ] with x h1 h2 h3
      exact h1.trans (h3.trans h2.symm)
    · rw [toW1p0Amb_gradient, TauCeti.W1p.gradient_ofTestFunctionₗ]
      filter_upwards [MemLp.coeFn_toLp (memLp_of_pow_le_orlicz hC hp1 hpow
          (OrliczW1Phi.grad (OrliczW1Phi.ofTestFunctionₗ E Φ μ Ω φ))).1,
        TauCeti.gradientTestFunctionLp_apply_ae (mu := μ) (Omega := Ω) (ENNReal.ofReal p) φ,
        OrliczW1Phi.grad_ofTestFunctionₗ_ae (Φ := Φ) (μ := μ) φ] with x h1 h2 h3
      exact h1.trans (h3.trans h2.symm)
  rw [Set.mem_ofPred_eq, heq]
  exact (ClosedSubmodule.mem_toSubmodule_iff _ _).1
    (TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)

/-- **Bridge from `OrliczW1Phi0` to `TauCeti.W1p0`**. -/
def OrliczW1Phi0.toW1p0L {Ω : Opens E} {C p : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p)
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t) [Fact (1 ≤ ENNReal.ofReal p)] :
    OrliczW1Phi0 E Φ μ Ω →L[ℝ] TauCeti.W1p0 μ Ω (ENNReal.ofReal p) where
  toLinearMap :=
    { toFun := fun u ↦ ⟨toW1p0Amb hC hp1 hpow u.1, toW1p0Amb_mem_w1p0Submodule hC hp1 hpow u⟩,
      map_add' := fun u v ↦ Subtype.ext ((toW1p0Amb hC hp1 hpow).map_add u.1 v.1),
      map_smul' := fun r u ↦ Subtype.ext ((toW1p0Amb hC hp1 hpow).map_smul r u.1) }
  cont := ((toW1p0Amb hC hp1 hpow).continuous.comp continuous_subtype_val).subtype_mk _

/-- Almost-everywhere preservation of function values under `OrliczW1Phi0.toW1p0L`. -/
theorem OrliczW1Phi0.coeFn_value_toW1p0L {Ω : Opens E} {C p : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p)
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t) [Fact (1 ≤ ENNReal.ofReal p)] (u : OrliczW1Phi0 E Φ μ Ω) :
    ⇑(TauCeti.W1p.value (OrliczW1Phi0.toW1p0L hC hp1 hpow u).1) =ᵐ[μ.restrict Ω]
      OrliczW1Phi0.val u := by
  change ⇑(TauCeti.W1p.value (toW1p0Amb hC hp1 hpow u.1)) =ᵐ[μ.restrict Ω] _
  rw [toW1p0Amb_value]; exact MemLp.coeFn_toLp _

/-- Almost-everywhere preservation of weak gradients under `OrliczW1Phi0.toW1p0L`. -/
theorem OrliczW1Phi0.coeFn_gradient_toW1p0L {Ω : Opens E} {C p : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p)
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t) [Fact (1 ≤ ENNReal.ofReal p)] (u : OrliczW1Phi0 E Φ μ Ω) :
    ⇑(TauCeti.W1p.gradient (OrliczW1Phi0.toW1p0L hC hp1 hpow u).1) =ᵐ[μ.restrict Ω]
      OrliczW1Phi0.grad u := by
  change ⇑(TauCeti.W1p.gradient (toW1p0Amb hC hp1 hpow u.1)) =ᵐ[μ.restrict Ω] _
  rw [toW1p0Amb_gradient]; exact MemLp.coeFn_toLp _

private lemma inv_sobolevConjugateExp_ennreal {N : ℕ} {m : ℝ} (hm0 : 0 < m) (hmN : m < (N : ℝ)) :
    (ENNReal.ofReal (sobolevConjugateExp N m))⁻¹ + (N : ℝ≥0∞)⁻¹ = (ENNReal.ofReal m)⁻¹ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hm0 hmN.le
  have hmstar_pos : 0 < sobolevConjugateExp N m := sobolevConjugateExp_pos hm0 hmN
  have hreal : (sobolevConjugateExp N m)⁻¹ + (N : ℝ)⁻¹ = m⁻¹ := by
    rw [sobolevConjugateExp_def, inv_div]; field_simp [hN_pos.ne', hm0.ne']; ring
  rw [show (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) by simp,
    ← ENNReal.ofReal_inv_of_pos hmstar_pos, ← ENNReal.ofReal_inv_of_pos hN_pos,
    ← ENNReal.ofReal_inv_of_pos hm0,
    ← ENNReal.ofReal_add (inv_nonneg.2 hmstar_pos.le) (inv_nonneg.2 hN_pos.le), hreal]

/-- **Critical `L^{m*}` Sobolev membership on `OrliczW1Phi0 E Φ μ Ω`**. -/
theorem OrliczW1Phi0.memLp_sobolevConjugateExp {Ω : Opens E} {C m : ℝ}
    (hC : 0 < C) (hm1 : 1 ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ))
    (hpow : ∀ t, C * |t| ^ m ≤ Φ t) (u : OrliczW1Phi0 E Φ μ Ω) :
    MemLp (OrliczW1Phi0.val u : E → ℝ)
      (ENNReal.ofReal (sobolevConjugateExp (Module.finrank ℝ E) m)) (μ.restrict Ω) := by
  have : Fact (1 ≤ ENNReal.ofReal m) := ⟨ENNReal.one_le_ofReal.2 hm1⟩
  let v := OrliczW1Phi0.toW1p0L hC hm1 hpow u
  have hv_mem := TauCeti.W1p.memLp_value_of_mem_w1p0Submodule ENNReal.ofReal_ne_top
    (inv_sobolevConjugateExp_ennreal (zero_lt_one.trans_le hm1) hmN)
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 v.2)
  exact hv_mem.ae_eq (OrliczW1Phi0.coeFn_value_toW1p0L hC hm1 hpow u)

/-- **Critical `L^{m*}` Gagliardo–Nirenberg–Sobolev estimate on `OrliczW1Phi0 E Φ μ Ω`**. -/
theorem OrliczW1Phi0.eLpNorm_val_le_of_pow_le {Ω : Opens E} {C m : ℝ}
    (hC : 0 < C) (hm1 : 1 ≤ m) (hmN : m < (Module.finrank ℝ E : ℝ))
    (hpow : ∀ t, C * |t| ^ m ≤ Φ t) (u : OrliczW1Phi0 E Φ μ Ω) :
    eLpNorm (OrliczW1Phi0.val u : E → ℝ)
        (ENNReal.ofReal (sobolevConjugateExp (Module.finrank ℝ E) m)) (μ.restrict Ω) ≤
      (SNormLESNormFDerivOfEqConst ℝ μ m : ℝ≥0∞) *
        eLpNorm (OrliczW1Phi0.grad u : E → E) (ENNReal.ofReal m) (μ.restrict Ω) := by
  have hm0 : 0 < m := zero_lt_one.trans_le hm1
  have : Fact (1 ≤ ENNReal.ofReal m) := ⟨ENNReal.one_le_ofReal.2 hm1⟩
  let v := OrliczW1Phi0.toW1p0L hC hm1 hpow u
  have hgns := TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient ENNReal.ofReal_ne_top
    (inv_sobolevConjugateExp_ennreal hm0 hmN) ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 v.2)
  rw [ENNReal.toReal_ofReal hm0.le, Lp.eNorm_def] at hgns
  rwa [eLpNorm_congr_ae (OrliczW1Phi0.coeFn_value_toW1p0L hC hm1 hpow u).symm,
    eLpNorm_congr_ae (OrliczW1Phi0.coeFn_gradient_toW1p0L hC hm1 hpow u).symm]

private lemma memLp_toLpL_aux {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {C p q : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p) (hpN : p < (Module.finrank ℝ E : ℝ))
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t)
    (hq1 : 1 ≤ q) (hq_le : q ≤ sobolevConjugateExp (Module.finrank ℝ E) p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (u : OrliczW1Phi0 E Φ μ Ω) :
    MemLp (OrliczW1Phi0.val u : E → ℝ) (ENNReal.ofReal q) (μ.restrict Ω) ∧
      eLpNorm (OrliczW1Phi0.val u : E → ℝ) (ENNReal.ofReal q) (μ.restrict Ω) ≤
        ENNReal.ofReal ((eLpNormLESNormFDerivOfLeConst ℝ μ (Ω : Set E)
          (ENNReal.ofReal p).toNNReal ⟨q, (zero_lt_one.trans_le hq1).le⟩ : ℝ) *
          ‖(OrliczW1Phi0.toW1p0L hC hp1 hpow :
            OrliczW1Phi0 E Φ μ Ω →L[ℝ] TauCeti.W1p0 μ Ω (ENNReal.ofReal p))‖ * ‖u‖) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  let qnn : ℝ≥0 := ⟨q, hq0.le⟩
  have hqn_eq : (qnn : ℝ≥0∞) = ENNReal.ofReal q := (ENNReal.ofReal_eq_coe_nnreal hq0.le).symm
  have hpN_enn : ENNReal.ofReal p < (Module.finrank ℝ E : ℝ≥0∞) := by
    rw [show (Module.finrank ℝ E : ℝ≥0∞) = ENNReal.ofReal (Module.finrank ℝ E : ℝ) by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le hp0 hpN.le)).2 hpN
  have hpq_inv : (ENNReal.ofReal p).toReal⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹ ≤ (qnn : ℝ)⁻¹ := by
    rw [ENNReal.toReal_ofReal hp0.le, ← inv_sobolevConjugateExp_eq hp0 hpN]
    change (sobolevConjugateExp (Module.finrank ℝ E) p)⁻¹ ≤ q⁻¹
    simpa only [one_div] using one_div_le_one_div_of_le hq0 hq_le
  let T_w1p : OrliczW1Phi0 E Φ μ Ω →L[ℝ] TauCeti.W1p0 μ Ω (ENNReal.ofReal p) :=
    OrliczW1Phi0.toW1p0L hC hp1 hpow
  let v := T_w1p u
  have hel := TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded (q := qnn)
    hpN_enn hpq_inv hΩ ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 v.2)
  rw [hqn_eq] at hel
  have hel' : eLpNorm (OrliczW1Phi0.val u : E → ℝ) (ENNReal.ofReal q) (μ.restrict Ω) ≤
      ENNReal.ofReal ((eLpNormLESNormFDerivOfLeConst ℝ μ (Ω : Set E)
        (ENNReal.ofReal p).toNNReal qnn : ℝ) * ‖T_w1p‖ * ‖u‖) := by
    have hae_v : ⇑(TauCeti.W1p.value v.1) =ᵐ[μ.restrict Ω] OrliczW1Phi0.val u :=
      OrliczW1Phi0.coeFn_value_toW1p0L hC hp1 hpow u
    rw [← eLpNorm_congr_ae hae_v]
    refine hel.trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    have hgrad_le : ‖TauCeti.W1p.gradient v.1‖ ≤ ‖T_w1p‖ * ‖u‖ :=
      (TauCeti.W1p.norm_gradient_le v.1).trans (T_w1p.le_opNorm u)
    have hgrad_e : ‖TauCeti.W1p.gradient v.1‖ₑ ≤ ENNReal.ofReal ‖T_w1p‖ * ENNReal.ofReal ‖u‖ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg T_w1p)]
      exact ENNReal.ofReal_le_ofReal hgrad_le
    exact (mul_le_mul_of_nonneg_left hgrad_e zero_le).trans_eq (mul_assoc _ _ _).symm
  exact ⟨memLp_iff.2 (hel'.trans_lt ENNReal.ofReal_lt_top), hel'⟩

private lemma toLpL_add {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {C p q : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p) (hpN : p < (Module.finrank ℝ E : ℝ))
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t)
    (hq1 : 1 ≤ q) (hq_le : q ≤ sobolevConjugateExp (Module.finrank ℝ E) p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (u v : OrliczW1Phi0 E Φ μ Ω) :
    MemLp.toLp (OrliczW1Phi0.val (u + v) : E → ℝ)
        (memLp_toLpL_aux hΩ hC hp1 hpN hpow hq1 hq_le (u + v)).1 =
      MemLp.toLp (OrliczW1Phi0.val u : E → ℝ)
          (memLp_toLpL_aux hΩ hC hp1 hpN hpow hq1 hq_le u).1 +
        MemLp.toLp (OrliczW1Phi0.val v : E → ℝ)
          (memLp_toLpL_aux hΩ hC hp1 hpN hpow hq1 hq_le v).1 := by
  let hmem := memLp_toLpL_aux (E := E) (Φ := Φ) (μ := μ) hΩ hC hp1 hpN hpow hq1 hq_le
  apply Lp.ext
  filter_upwards [(hmem (u + v)).1.coeFn_toLp,
    Lp.coeFn_add (MemLp.toLp (OrliczW1Phi0.val u : E → ℝ) (hmem u).1)
      (MemLp.toLp (OrliczW1Phi0.val v : E → ℝ) (hmem v).1),
    (hmem u).1.coeFn_toLp, (hmem v).1.coeFn_toLp,
    OrliczSpace.coeFn_add (OrliczW1Phi0.val u) (OrliczW1Phi0.val v)] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, OrliczW1Phi0.val_add, h5, Pi.add_apply]

private lemma toLpL_smul {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {C p q : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p) (hpN : p < (Module.finrank ℝ E : ℝ))
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t)
    (hq1 : 1 ≤ q) (hq_le : q ≤ sobolevConjugateExp (Module.finrank ℝ E) p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (r : ℝ) (u : OrliczW1Phi0 E Φ μ Ω) :
    MemLp.toLp (OrliczW1Phi0.val (r • u) : E → ℝ)
        (memLp_toLpL_aux hΩ hC hp1 hpN hpow hq1 hq_le (r • u)).1 =
      r • MemLp.toLp (OrliczW1Phi0.val u : E → ℝ)
        (memLp_toLpL_aux hΩ hC hp1 hpN hpow hq1 hq_le u).1 := by
  let hmem := memLp_toLpL_aux (E := E) (Φ := Φ) (μ := μ) hΩ hC hp1 hpN hpow hq1 hq_le
  apply Lp.ext
  filter_upwards [(hmem (r • u)).1.coeFn_toLp,
    Lp.coeFn_smul r (MemLp.toLp (OrliczW1Phi0.val u : E → ℝ) (hmem u).1),
    (hmem u).1.coeFn_toLp,
    OrliczSpace.coeFn_smul r (OrliczW1Phi0.val u)] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, OrliczW1Phi0.val_smul, h4, Pi.smul_apply]

private lemma toLpL_norm {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {C p q : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p) (hpN : p < (Module.finrank ℝ E : ℝ))
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t)
    (hq1 : 1 ≤ q) (hq_le : q ≤ sobolevConjugateExp (Module.finrank ℝ E) p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (u : OrliczW1Phi0 E Φ μ Ω) :
    ‖MemLp.toLp (OrliczW1Phi0.val u : E → ℝ)
        (memLp_toLpL_aux hΩ hC hp1 hpN hpow hq1 hq_le u).1‖ ≤
      ((eLpNormLESNormFDerivOfLeConst ℝ μ (Ω : Set E)
        (ENNReal.ofReal p).toNNReal ⟨q, (zero_lt_one.trans_le hq1).le⟩ : ℝ) *
        ‖(OrliczW1Phi0.toW1p0L hC hp1 hpow :
          OrliczW1Phi0 E Φ μ Ω →L[ℝ] TauCeti.W1p0 μ Ω (ENNReal.ofReal p))‖) * ‖u‖ := by
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (memLp_toLpL_aux hΩ hC hp1 hpN hpow hq1 hq_le u).2

/-- Continuous linear embedding of `OrliczW1Phi0` into `L^q(Ω)`. -/
def OrliczW1Phi0.toLpL {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {C p q : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p) (hpN : p < (Module.finrank ℝ E : ℝ))
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t)
    (hq1 : 1 ≤ q) (hq_le : q ≤ sobolevConjugateExp (Module.finrank ℝ E) p)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    OrliczW1Phi0 E Φ μ Ω →L[ℝ] Lp ℝ (ENNReal.ofReal q) (μ.restrict Ω) :=
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
  LinearMap.mkContinuous
    { toFun := fun u ↦ MemLp.toLp (OrliczW1Phi0.val u : E → ℝ)
        (memLp_toLpL_aux hΩ hC hp1 hpN hpow hq1 hq_le u).1
      map_add' := toLpL_add hΩ hC hp1 hpN hpow hq1 hq_le
      map_smul' := toLpL_smul hΩ hC hp1 hpN hpow hq1 hq_le }
    ((eLpNormLESNormFDerivOfLeConst ℝ μ (Ω : Set E)
      (ENNReal.ofReal p).toNNReal ⟨q, (zero_lt_one.trans_le hq1).le⟩ : ℝ) *
      ‖(OrliczW1Phi0.toW1p0L hC hp1 hpow :
        OrliczW1Phi0 E Φ μ Ω →L[ℝ] TauCeti.W1p0 μ Ω (ENNReal.ofReal p))‖)
    (toLpL_norm hΩ hC hp1 hpN hpow hq1 hq_le)

/-- Almost-everywhere agreement on `Ω` between `OrliczW1Phi0.toLpL` and `val u`. -/
theorem OrliczW1Phi0.coeFn_toLpL {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {C p q : ℝ} (hC : 0 < C) (hp1 : 1 ≤ p) (hpN : p < (Module.finrank ℝ E : ℝ))
    (hpow : ∀ t, C * |t| ^ p ≤ Φ t)
    (hq1 : 1 ≤ q) (hq_le : q ≤ sobolevConjugateExp (Module.finrank ℝ E) p)
    [Fact (1 ≤ ENNReal.ofReal q)] (u : OrliczW1Phi0 E Φ μ Ω) :
    ⇑(OrliczW1Phi0.toLpL hΩ hC hp1 hpN hpow hq1 hq_le u) =ᵐ[μ.restrict Ω]
      OrliczW1Phi0.val u := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
  change ⇑(MemLp.toLp (OrliczW1Phi0.val u : E → ℝ)
    (memLp_toLpL_aux hΩ hC hp1 hpN hpow hq1 hq_le u).1) =ᵐ[μ.restrict Ω] OrliczW1Phi0.val u
  exact MemLp.coeFn_toLp _

/-- Extraction of a `μ.restrict Ω`-a.e. convergent subsequence with uniform `Φ_*`-modular bounds
from any unit-ball sequence in `OrliczW1Phi0 E Φ μ Ω`. -/
theorem OrliczW1Phi0.exists_subseq_ae_and_modular_bound {Ω : Opens E}
    {ℓ m : ℝ} (hN : 2 ≤ Module.finrank ℝ E) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hmN : m < (Module.finrank ℝ E : ℝ)) (hsc : HasScalingBounds Φ ℓ m)
    (u : ℕ → OrliczW1Phi0 E Φ μ Ω) (hu_le : ∀ n, ‖u n‖ ≤ 1) :
    ∃ z₀ : E → ℝ, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      AEStronglyMeasurable z₀ (μ.restrict Ω) ∧
      (∀ᵐ x ∂μ.restrict Ω,
        Tendsto (fun n ↦ OrliczW1Phi0.val (u (φ n)) x) atTop (𝓝 (z₀ x))) ∧
      (∀ n, Integrable (fun x ↦ sobolevConjugate (Module.finrank ℝ E) Φ
        ‖OrliczW1Phi0.val (u (φ n)) x‖) (μ.restrict Ω)) ∧
      Integrable (fun x ↦ sobolevConjugate (Module.finrank ℝ E) Φ ‖z₀ x‖) (μ.restrict Ω) ∧
      ∃ C_vp : ℝ, 0 ≤ C_vp ∧ ∀ n,
        ∫ x, sobolevConjugate (Module.finrank ℝ E) Φ
          ‖OrliczW1Phi0.val (u (φ n)) x‖ ∂(μ.restrict Ω) ≤ C_vp := by
  set N := Module.finrank ℝ E
  set Φs := sobolevConjugate N Φ
  have hΦs : IsNFunction Φs := isNFunction_sobolevConjugate hΦ.out hℓ hℓm hmN hsc
  have : Fact (IsNFunction Φs) := ⟨hΦs⟩
  have hℓs : 0 < sobolevConjugateExp N ℓ := sobolevConjugateExp_pos hℓ (hℓm.trans_lt hmN)
  have hℓms : sobolevConjugateExp N ℓ ≤ sobolevConjugateExp N m :=
    sobolevConjugateExp_mono hℓ hℓm hmN
  have hsc_s : HasScalingBounds Φs (sobolevConjugateExp N ℓ) (sobolevConjugateExp N m) :=
    hasScalingBounds_sobolevConjugate hΦ.out hℓ hℓm hmN hsc
  let w : ℕ → D1Phi E Φ μ := fun n ↦ OrliczW1Phi0.extendByZeroL (u n)
  obtain ⟨φ, w₀, hφ, _, _, _, hae_global, _⟩ :=
    D1Phi.exists_subseq_weakStar_and_loc_tendsto (u := w) hN hℓ hℓm hmN hsc ⟨1, fun n ↦ by
      rw [OrliczW1Phi0.norm_extendByZeroL]
      exact (OrliczW1Phi0.norm_grad_le (u n)).trans (hu_le n)⟩
  have hae_eq : ∀ n, ⇑(D1Phi.sobolevEmbeddingL (w (φ n))) =ᵐ[μ.restrict Ω]
      OrliczW1Phi0.val (u (φ n)) := fun n ↦ by
    filter_upwards [ae_restrict_of_ae (OrliczW1Phi0.sobolevEmbeddingL_extendByZeroL_ae
        hN hℓ hℓm hmN hsc (u (φ n))), ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [hx, indicator_of_mem hxΩ]
  have hae_u : ∀ᵐ x ∂μ.restrict Ω,
      Tendsto (fun n ↦ OrliczW1Phi0.val (u (φ n)) x) atTop (𝓝 (D1Phi.sobolevEmbeddingL w₀ x)) := by
    filter_upwards [ae_restrict_of_ae hae_global, ae_all_iff.2 hae_eq] with x htx hfx
    exact htx.congr fun n ↦ hfx n
  let C_vp : ℝ := simonenkoUpper (sobolevConjugateExp N ℓ) (sobolevConjugateExp N m)
    (donaldsonTrudingerConst E μ * 1)
  have hCvp_nn : 0 ≤ C_vp :=
    simonenkoUpper_nonneg _ _ (mul_nonneg (donaldsonTrudingerConst_pos E μ hN).le zero_le_one)
  refine ⟨(D1Phi.sobolevEmbeddingL w₀ : E → ℝ), φ, hφ,
    (OrliczSpace.aestronglyMeasurable _).restrict, hae_u,
    fun n ↦ (integrable_comp_norm_of_scaling hℓms hsc_s
      (D1Phi.sobolevEmbeddingL (w (φ n)))).integrableOn.congr
      ((hae_eq n).mono fun x hx ↦ by simp [hx]),
    (integrable_comp_norm_of_scaling hℓms hsc_s (D1Phi.sobolevEmbeddingL w₀)).integrableOn,
    C_vp, hCvp_nn, fun n ↦ ?_⟩
  have hint := integrable_comp_norm_of_scaling hℓms hsc_s (D1Phi.sobolevEmbeddingL (w (φ n)))
  calc ∫ x, Φs ‖OrliczW1Phi0.val (u (φ n)) x‖ ∂(μ.restrict Ω)
      = ∫ x in Ω, Φs ‖D1Phi.sobolevEmbeddingL (w (φ n)) x‖ ∂μ :=
        integral_congr_ae ((hae_eq n).symm.mono fun x hx ↦ by simp [hx])
    _ ≤ ∫ x, Φs ‖D1Phi.sobolevEmbeddingL (w (φ n)) x‖ ∂μ :=
        setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ hΦs.nonneg _)
    _ ≤ simonenkoUpper (sobolevConjugateExp N ℓ) (sobolevConjugateExp N m)
          (luxemburgNorm Φs (D1Phi.sobolevEmbeddingL (w (φ n))) μ) :=
        integral_le_simonenkoUpper_luxemburgNorm hΦs hℓs hℓms hsc_s
          (OrliczSpace.memOrlicz (D1Phi.sobolevEmbeddingL (w (φ n))))
    _ ≤ C_vp := by
        dsimp only [C_vp]
        rw [← OrliczSpace.norm_def, simonenkoUpper_def, simonenkoUpper_def]
        have hle : ‖D1Phi.sobolevEmbeddingL (w (φ n))‖ ≤ donaldsonTrudingerConst E μ * 1 := by
          refine (D1Phi.norm_sobolevEmbeddingL_le hN hℓ hℓm hmN hsc (w (φ n))).trans
            (mul_le_mul_of_nonneg_left ?_ (donaldsonTrudingerConst_pos E μ hN).le)
          rw [OrliczW1Phi0.norm_extendByZeroL]
          exact (OrliczW1Phi0.norm_grad_le (u (φ n))).trans (hu_le (φ n))
        exact max_le_max (Real.rpow_le_rpow (norm_nonneg _) hle hℓs.le)
          (Real.rpow_le_rpow (norm_nonneg _) hle (hℓs.le.trans hℓms))

end OrliczW1Phi0Embeddings

end MeasureTheory
