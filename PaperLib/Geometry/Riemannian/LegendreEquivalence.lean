module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Riemannian Legendre Diffeomorphism and S-Equivalence of Control Systems

The metric-induced Legendre diffeomorphism between tangent and cotangent bundles and state-space
diffeomorphism equivalence (`S`-equivalence) of affine control systems:

1. **Riemannian Legendre diffeomorphism**: `PaperLib.Riemannian.legendreDiffeomorph`
   constructs the global smooth diffeomorphism `TangentBundle I M ≃∞ TauCeti.CotangentBundle I M`
   given by the musical flat isomorphism `⟨q, v⟩ ↦ ⟨q, innerSL ℝ v⟩` with smooth Riesz-dual
   inverse.
2. **S-equivalence of control systems**: `PaperLib.Riemannian.IsSEquivalentControlSystem`
   defines equivalence of affine control systems `(G₁, Y₁)` and `(G₂, Y₂)` via a smooth state-space
   diffeomorphism intertwining the drift and input vector fields, proving reflexivity, symmetry,
   transitivity, and transport of controlled integral curves.

## Main definitions

* `PaperLib.Riemannian.legendreDiffeomorph`
* `PaperLib.Riemannian.IsSEquivalentControlSystem`

## Main results

* `PaperLib.Riemannian.legendreDiffeomorph_apply`,
  `PaperLib.Riemannian.legendreDiffeomorph_symm_apply`
* `PaperLib.Riemannian.IsSEquivalentControlSystem.refl`,
  `PaperLib.Riemannian.IsSEquivalentControlSystem.symm`,
  `PaperLib.Riemannian.IsSEquivalentControlSystem.trans`,
  `PaperLib.Riemannian.IsSEquivalentControlSystem.isMIntegralCurveOn_comp`

## References

* F. Bullo and A. D. Lewis, *Geometric Control of Mechanical Systems*, Springer, 2005.
* R. Abraham and J. E. Marsden, *Foundations of Mechanics*, 2nd ed., Addison-Wesley, 1978.
-/

public section
noncomputable section

open Bundle Filter Function Module Set TauCeti.Manifold Topology
open scoped ContDiff Manifold Topology

namespace PaperLib.Riemannian

/-! ### Legendre diffeomorphism and S-equivalence of control systems -/

section LegendreAndSEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- **The Riemannian Legendre diffeomorphism.** Maps `⟨q, v⟩ : TangentBundle I M` to the
metric-dual covector `⟨q, innerSL ℝ v⟩ : TauCeti.CotangentBundle I M`, with smooth inverse
`⟨q, p⟩ ↦ ⟨q, Riemannian.Tensor.rieszDual q p⟩`. -/
@[expose] def legendreDiffeomorph :
    Diffeomorph I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (TangentBundle I M) (TauCeti.CotangentBundle I M) ∞ where
  toFun z := ⟨z.proj, innerSL ℝ z.2⟩
  invFun p := ⟨p.proj, Riemannian.Tensor.rieszDual p.proj p.2⟩
  left_inv z := TotalSpace.ext rfl
    (heq_of_eq (Riemannian.Tensor.eq_rieszDual_iff_inner_eq.mpr fun _ ↦ rfl).symm)
  right_inv p :=
    TotalSpace.ext rfl (heq_of_eq (by ext v; exact Riemannian.Tensor.inner_rieszDual p.2 v))
  contMDiff_toFun z := by
    obtain ⟨g, hg, heq⟩ :=
      ‹IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)›.exists_contMDiff
    have hgb : ContMDiffAt I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun w : TangentBundle I M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          w.proj (g w.proj)) z := by
      simpa only [Function.comp_def] using
        (hg z.proj).comp z (Bundle.contMDiff_proj (TangentSpace I) z)
    have hd := hgb.clm_bundle_apply (F₂ := E →L[ℝ] ℝ) (E₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
      (contMDiffAt_id : ContMDiffAt I.tangent I.tangent ∞
        (fun w : TangentBundle I M ↦
          TotalSpace.mk' E (E := fun x : M ↦ TangentSpace I x) w.proj w.2) z)
    have hdual (x : M) (v : TangentSpace I x) : g x v = innerSL ℝ v := by
      ext w; exact (heq x v w).symm
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
    change (⟨w.proj, innerSL ℝ w.2⟩ : TauCeti.CotangentBundle I M) = ⟨w.proj, g w.proj w.2⟩
    rw [hdual]
  contMDiff_invFun p₀ := by
    have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
    let a := p₀.proj; let e := trivializationAt E (TangentSpace I) a
    have hbase : (chartAt H a).source ∈ 𝓝 a :=
      (chartAt H a).open_source.mem_nhds (mem_chart_source H a)
    have hproj : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I ∞
        (fun p : TauCeti.CotangentBundle I M ↦ p.proj) p₀ :=
      (Bundle.contMDiff_proj (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).contMDiffAt
    have hGinv (i j : Fin (Module.finrank ℝ E)) : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞
        (fun p : TauCeti.CotangentBundle I M ↦
          Riemannian.Tensor.chartInvGramMatrix (I := I) a p.proj i j) p₀ := by
      have hf := Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) a i j
      rw [TangentBundle.trivializationAt_baseSet] at hf; exact (hf.contMDiffAt hbase).comp p₀ hproj
    have hpair (j : Fin (Module.finrank ℝ E)) : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞
        (fun p : TauCeti.CotangentBundle I M ↦
          p.2 (Riemannian.Tensor.chartLocalFrame (I := I) a j p.proj)) p₀ := by
      refine ((((contMDiffAt_hom_bundle (IB := I) (n := ∞)
        (id : TauCeti.CotangentBundle I M → _)).1 (contMDiffAt_id (x := p₀))).2).clm_apply
        (contMDiffAt_const (c := Module.finBasis ℝ E j))).congr_of_eventuallyEq
        (Eventually.of_forall fun p ↦ ?_)
      simp only [a, ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_apply, Riemannian.Tensor.chartLocalFrame_eq_symmL, id_eq]
    let c : Fin (Module.finrank ℝ E) → TauCeti.CotangentBundle I M → ℝ := fun i p ↦
      ∑ j, Riemannian.Tensor.chartInvGramMatrix (I := I) a p.proj i j *
        p.2 (Riemannian.Tensor.chartLocalFrame (I := I) a j p.proj)
    have hc (i : Fin (Module.finrank ℝ E)) : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞
        (c i) p₀ := contMDiffAt_finsetSum (t := Finset.univ) fun j _ ↦ (hGinv i j).mul (hpair j)
    refine (e.contMDiffAt_iff (IM := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (n := ∞)
      (f := fun p : TauCeti.CotangentBundle I M ↦
        (⟨p.proj, Riemannian.Tensor.rieszDual p.proj p.2⟩ : TangentBundle I M))
      (e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt' a))).mpr ⟨hproj, ?_⟩
    refine (contMDiffAt_finsetSum (t := Finset.univ) fun i _ ↦ (hc i).smul (contMDiffAt_const
      (c := Module.finBasis ℝ E i))).congr_of_eventuallyEq ?_
    filter_upwards [hproj.continuousAt.preimage_mem_nhds hbase] with p hp
    change p.proj ∈ (chartAt H a).source at hp
    have hpe : p.proj ∈ e.baseSet := by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using hp
    have hriesz : Riemannian.Tensor.rieszDual p.proj p.2 =
        ∑ i, c i p • Riemannian.Tensor.chartLocalFrame (I := I) a i p.proj := by
      simpa only [c, Matrix.mulVec, dotProduct] using
        Riemannian.Tensor.rieszDual_eq_sum_chartLocalFrame (I := I) a hp p.2
    rw [hriesz]; have hlin := e.linear ℝ hpe
    simp_rw [fun i ↦ Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source (I := I) a hp i]
    change (e.linearEquivAt ℝ p.proj hpe)
      (∑ i, c i p • (e.linearEquivAt ℝ p.proj hpe).symm (Module.finBasis ℝ E i)) = _
    rw [map_sum]; simp only [map_smul, LinearEquiv.apply_symm_apply]; rfl

@[simp]
theorem legendreDiffeomorph_apply (z : TangentBundle I M) :
    legendreDiffeomorph I M z = ⟨z.proj, innerSL ℝ z.2⟩ := rfl

@[simp]
theorem legendreDiffeomorph_symm_apply (p : TauCeti.CotangentBundle I M) :
    (legendreDiffeomorph I M).symm p = ⟨p.proj, Riemannian.Tensor.rieszDual p.proj p.2⟩ := rfl

end LegendreAndSEquivalence

section SEquivalence

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] {m : ℕ}

/-- **S-equivalence (state-space diffeomorphism equivalence) of affine control systems.**
Two control systems `(G₁, Y₁)` on `M₁` and `(G₂, Y₂)` on `M₂` with `m` control inputs are
S-equivalent if there exists a smooth diffeomorphism `φ : Diffeomorph I₁ I₂ M₁ M₂ ∞` whose
differential intertwines the drift vector fields `G₁, G₂` and each control vector field
`Y₁ a, Y₂ a`. -/
@[expose] def IsSEquivalentControlSystem (G₁ : Π x : M₁, TangentSpace I₁ x)
    (Y₁ : Fin m → Π x : M₁, TangentSpace I₁ x) (G₂ : Π y : M₂, TangentSpace I₂ y)
    (Y₂ : Fin m → Π y : M₂, TangentSpace I₂ y) : Prop :=
  ∃ φ : Diffeomorph I₁ I₂ M₁ M₂ ∞,
    (∀ x, mfderiv I₁ I₂ φ x (G₁ x) = G₂ (φ x)) ∧ ∀ a x, mfderiv I₁ I₂ φ x (Y₁ a x) = Y₂ a (φ x)

variable {I₁ I₂}

/-- S-equivalence is reflexive. -/
theorem IsSEquivalentControlSystem.refl (G : Π x : M₁, TangentSpace I₁ x)
    (Y : Fin m → Π x : M₁, TangentSpace I₁ x) : IsSEquivalentControlSystem I₁ I₁ G Y G Y :=
  ⟨Diffeomorph.refl I₁ M₁ ∞, fun x ↦ by rw [Diffeomorph.coe_refl, mfderiv_id]; rfl,
    fun a x ↦ by rw [Diffeomorph.coe_refl, mfderiv_id]; rfl⟩

/-- S-equivalence is symmetric. -/
theorem IsSEquivalentControlSystem.symm
    {G₁ : Π x : M₁, TangentSpace I₁ x} {Y₁ : Fin m → Π x : M₁, TangentSpace I₁ x}
    {G₂ : Π y : M₂, TangentSpace I₂ y} {Y₂ : Fin m → Π y : M₂, TangentSpace I₂ y}
    (h : IsSEquivalentControlSystem I₁ I₂ G₁ Y₁ G₂ Y₂) :
    IsSEquivalentControlSystem I₂ I₁ G₂ Y₂ G₁ Y₁ := by
  obtain ⟨φ, hG, hY⟩ := h; refine ⟨φ.symm, fun y ↦ ?_, fun a y ↦ ?_⟩
  · have h1 := hG (φ.symm y); rw [φ.apply_symm_apply] at h1
    have h2 := φ.mfderiv_symm_apply_mfderiv_apply (by simp) (φ.symm y) (G₁ (φ.symm y))
    rwa [φ.apply_symm_apply, h1] at h2
  · have h1 := hY a (φ.symm y); rw [φ.apply_symm_apply] at h1
    have h2 := φ.mfderiv_symm_apply_mfderiv_apply (by simp) (φ.symm y) (Y₁ a (φ.symm y))
    rwa [φ.apply_symm_apply, h1] at h2

/-- S-equivalence is transitive. -/
theorem IsSEquivalentControlSystem.trans {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
    {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
    {G₁ : Π x : M₁, TangentSpace I₁ x} {Y₁ : Fin m → Π x : M₁, TangentSpace I₁ x}
    {G₂ : Π y : M₂, TangentSpace I₂ y} {Y₂ : Fin m → Π y : M₂, TangentSpace I₂ y}
    {G₃ : Π z : M₃, TangentSpace I₃ z} {Y₃ : Fin m → Π z : M₃, TangentSpace I₃ z}
    (h₁₂ : IsSEquivalentControlSystem I₁ I₂ G₁ Y₁ G₂ Y₂)
    (h₂₃ : IsSEquivalentControlSystem I₂ I₃ G₂ Y₂ G₃ Y₃) :
    IsSEquivalentControlSystem I₁ I₃ G₁ Y₁ G₃ Y₃ := by
  obtain ⟨φ₁, hG₁, hY₁⟩ := h₁₂; obtain ⟨φ₂, hG₂, hY₂⟩ := h₂₃
  refine ⟨φ₁.trans φ₂, fun x ↦ ?_, fun a x ↦ ?_⟩
  · rw [Diffeomorph.coe_trans]
    have hc := mfderiv_comp_apply x
      (φ₂.mdifferentiable (by simp) (φ₁ x)) (φ₁.mdifferentiable (by simp) x) (G₁ x)
    rwa [hG₁ x, hG₂ (φ₁ x)] at hc
  · rw [Diffeomorph.coe_trans]
    have hc := mfderiv_comp_apply x
      (φ₂.mdifferentiable (by simp) (φ₁ x)) (φ₁.mdifferentiable (by simp) x) (Y₁ a x)
    rwa [hY₁ a x, hY₂ a (φ₁ x)] at hc

/-- An S-equivalence diffeomorphism transports state-feedback controlled integral curves of
`(G₁, Y₁)` to state-feedback controlled integral curves of `(G₂, Y₂)`. -/
theorem IsSEquivalentControlSystem.isMIntegralCurveOn_comp
    {G₁ : Π x : M₁, TangentSpace I₁ x} {Y₁ : Fin m → Π x : M₁, TangentSpace I₁ x}
    {G₂ : Π y : M₂, TangentSpace I₂ y} {Y₂ : Fin m → Π y : M₂, TangentSpace I₂ y}
    (h : IsSEquivalentControlSystem I₁ I₂ G₁ Y₁ G₂ Y₂) (u : Fin m → M₁ → ℝ) {γ : ℝ → M₁} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (fun x ↦ G₁ x + ∑ a, u a x • Y₁ a x) s) :
    ∃ φ : Diffeomorph I₁ I₂ M₁ M₂ ∞,
      IsMIntegralCurveOn (φ ∘ γ) (fun y ↦ G₂ y + ∑ a, u a (φ.symm y) • Y₂ a y) s := by
  obtain ⟨φ, hG, hY⟩ := h
  refine ⟨φ, hγ.map_of_mfderiv_eq (fun t _ ↦ φ.mdifferentiable (by simp) (γ t)) fun t _ ↦ ?_⟩
  simp only [map_add, map_sum, map_smul, hG (γ t), hY _ (γ t), φ.symm_apply_apply]

end SEquivalence

end PaperLib.Riemannian

end
