module

public import PaperLib.Geometry.Manifold.DistributionalExtDeriv

/-!
# Magnetic Differential and Radial Truncation on Riemannian Manifolds

This module defines the rough magnetic differential `d_A = d + i A` for a real `1`-form
`A ∈ L²_loc(M; T*M)` on a smooth Riemannian manifold `(M, g)`, and proves locality, pointwise
contraction and Hermitian accretivity of `complexRadialTruncDeriv`, and the `L²` magnetic radial
truncation theorem `d_A(P u) = dP_u ∘ d_A u` with `‖d_A(P u)‖ ≤ ‖d_A u‖` and
`0 ≤ Re ⟪d_A(P u), d_A(u - P u)⟫` in `L2ComplexOneForm I M`.

## Main declarations

* `TauCeti.Manifold.complexOneFormNorm_comp_complexRadialTruncDeriv_le`,
  `TauCeti.Manifold.re_complexOneFormInner_complexRadialTruncDeriv_sub_nonneg`: pointwise
  contraction and Hermitian accretivity of `complexRadialTruncDeriv` on complex `1`-forms.
* `TauCeti.Manifold.IsLocallyL2RealOneForm`, `TauCeti.Manifold.magneticTwist`,
  `TauCeti.Manifold.HasMagneticExtDeriv`: rough magnetic differential `d_A = d + i A` for
  `A ∈ L²_loc(M; T*M)`.
* `TauCeti.Manifold.isLocallyIntegrableOneForm_magneticTwist`: `i u A` is locally integrable for
  `A ∈ L²_loc` and `u ∈ L²`.
* `TauCeti.Manifold.HasMagneticExtDeriv.ae_eq`,
  `TauCeti.Manifold.HasMagneticExtDeriv.ae_eq_zero_of_eq_zero`: a.e. uniqueness and locality of
  `d_A`.
* `TauCeti.Manifold.HasMagneticExtDeriv.radialTrunc`,
  `TauCeti.Manifold.HasMagneticExtDeriv.exists_L2_radialTrunc`: magnetic radial truncation identity
  `d_A(P u) = dP_u ∘ d_A u`, `L²` contraction, and Hermitian accretivity in
  `L2ComplexOneForm I M`.
* `TauCeti.Manifold.hasMagneticExtDeriv_of_contMDiff`: agreement with `mvfderiv I u + i u A` for
  `C¹` functions.
-/

@[expose] public section

noncomputable section

open Bundle FiberBundle Filter _root_.MeasureTheory Riemannian.Tensor Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace TauCeti.Manifold

/-- Componentwise a.e. strong measurability into `EuclideanSpace ℂ (Fin n)`. -/
private lemma aestronglyMeasurable_toLp_fin {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} {f : Fin n → α → ℂ} (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x ↦ WithLp.toLp 2 (fun i ↦ f i x)) μ :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℂ)).comp_aestronglyMeasurable
    (aestronglyMeasurable_iff_aemeasurable.mpr
      (AEMeasurable.of_eval fun i ↦ (hf i).aemeasurable))

/-! ### Pointwise contraction and accretivity of `complexRadialTruncDeriv` -/

section PointwiseRadialTrunc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Pointwise norm contraction of `complexRadialTruncDeriv` composed with a complex `1`-form:
`‖(dP_z) ∘ η‖_x ≤ ‖η‖_x`. -/
theorem complexOneFormNorm_comp_complexRadialTruncDeriv_le (x : M) (z : ℂ)
    (η : TangentSpace I x →L[ℝ] ℂ) :
    complexOneFormNorm x ((complexRadialTruncDeriv z).comp η) ≤ complexOneFormNorm x η := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [← sq_le_sq₀ (complexOneFormNorm_nonneg x _) (complexOneFormNorm_nonneg x _),
    complexOneFormNorm_sq, complexOneFormNorm_sq,
    complexOneFormInner_self_re_eq_sum b, complexOneFormInner_self_re_eq_sum b]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_complexRadialTruncDeriv_apply_le z (η (b j))) 2

/-- Pointwise Hermitian accretivity of `complexRadialTruncDeriv` on complex `1`-forms:
`0 ≤ Re ⟪(dP_z) ∘ η, η - (dP_z) ∘ η⟫_x`. -/
theorem re_complexOneFormInner_complexRadialTruncDeriv_sub_nonneg (x : M) (z : ℂ)
    (η : TangentSpace I x →L[ℝ] ℂ) :
    0 ≤ (complexOneFormInner x ((complexRadialTruncDeriv z).comp η)
        (η - (complexRadialTruncDeriv z).comp η)).re := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [complexOneFormInner_eq_sum b, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply]
  exact re_star_complexRadialTruncDeriv_mul_sub_nonneg z (η (b j))

end PointwiseRadialTrunc

/-! ### Magnetic differential `d_A = d + i A` and magnetic radial truncation -/

section MagneticTwist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Magnetic twist `i u A` as a rough complex `1`-form `(x : M) → TangentSpace I x →L[ℝ] ℂ`. -/
def magneticTwist (A : (x : M) → TangentSpace I x →L[ℝ] ℝ) (u : M → ℂ) (x : M) :
    TangentSpace I x →L[ℝ] ℂ :=
  (Complex.I * u x) • (Complex.ofRealCLM.comp (A x))

theorem magneticTwist_def (A : (x : M) → TangentSpace I x →L[ℝ] ℝ) (u : M → ℂ) (x : M) :
    magneticTwist A u x = (Complex.I * u x) • (Complex.ofRealCLM.comp (A x)) := rfl

@[simp, grind =]
theorem magneticTwist_apply (A : (x : M) → TangentSpace I x →L[ℝ] ℝ) (u : M → ℂ)
    (x : M) (v : TangentSpace I x) :
    magneticTwist A u x v = Complex.I * u x * (A x v : ℂ) := by
  simp [magneticTwist_def, smul_eq_mul]

@[simp]
theorem magneticTwist_zero_left (u : M → ℂ) (x : M) :
    magneticTwist (fun y : M ↦ (0 : TangentSpace I y →L[ℝ] ℝ)) u x = 0 := by
  ext v; simp

@[simp]
theorem magneticTwist_zero_right (A : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    magneticTwist A 0 x = 0 := by
  ext v; simp

end MagneticTwist

section MagneticDifferential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- A rough real `1`-form `A : (x : M) → TangentSpace I x →L[ℝ] ℝ` lies in `L²_loc(M; T*M)` if its
representation in `borelOrthonormalFrame I M` is `L²` on every compact subset `K ⊆ M`. -/
def IsLocallyL2RealOneForm (A : (x : M) → TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ K : Set M, IsCompact K →
    MemLp (fun x ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
      A x (borelOrthonormalFrame I M x i))) 2 ((riemannianVolume I M).restrict K)

theorem isLocallyL2RealOneForm_def (A : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    IsLocallyL2RealOneForm I A ↔
      ∀ K : Set M, IsCompact K →
        MemLp (fun x ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
          A x (borelOrthonormalFrame I M x i))) 2 ((riemannianVolume I M).restrict K) :=
  Iff.rfl

@[simp]
theorem isLocallyL2RealOneForm_zero :
    IsLocallyL2RealOneForm I (fun x : M ↦ (0 : TangentSpace I x →L[ℝ] ℝ)) := by
  intro K _
  have : (fun x : M ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
      (0 : TangentSpace I x →L[ℝ] ℝ) (borelOrthonormalFrame I M x i))) = 0 := by
    funext x; ext i; simp
  rw [this]
  exact MemLp.zero

/-- Multiplying a real `L²_loc` `1`-form `A` by an `L²` function `u` yields a locally integrable
complex `1`-form `i u A`. -/
theorem isLocallyIntegrableOneForm_magneticTwist [LocallyCompactSpace M]
    {A : (x : M) → TangentSpace I x →L[ℝ] ℝ} (hA : IsLocallyL2RealOneForm I A)
    {u : M → ℂ} (hu : MemLp u 2 (riemannianVolume I M)) :
    IsLocallyIntegrableOneForm I (magneticTwist A u) := by
  rw [isLocallyIntegrableOneForm_def, locallyIntegrable_iff]
  intro K hK
  have hAK := hA K hK
  have huK : MemLp u 2 ((riemannianVolume I M).restrict K) := hu.restrict K
  have hprod : Integrable (fun x ↦ ‖u x‖ * ‖WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
      A x (borelOrthonormalFrame I M x i))‖) ((riemannianVolume I M).restrict K) :=
    huK.norm.integrable_mul hAK.norm
  have hmeas : AEStronglyMeasurable (fun x ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
      magneticTwist A u x (borelOrthonormalFrame I M x i)))
      ((riemannianVolume I M).restrict K) := by
    refine aestronglyMeasurable_toLp_fin fun i ↦ ?_
    have h1 : AEStronglyMeasurable (fun x ↦ Complex.I * u x)
        ((riemannianVolume I M).restrict K) := huK.aestronglyMeasurable.const_mul Complex.I
    have h2 : AEStronglyMeasurable (fun x ↦ (A x (borelOrthonormalFrame I M x i) : ℂ))
        ((riemannianVolume I M).restrict K) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_aestronglyMeasurable hAK.aestronglyMeasurable)
    exact (h1.mul h2).congr (ae_of_all _ fun x ↦ by simp [magneticTwist_apply])
  refine hprod.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hnorm_i (i : Fin (Module.finrank ℝ E)) :
      ‖magneticTwist A u x (borelOrthonormalFrame I M x i)‖ ^ 2 =
        ‖u x‖ ^ 2 * ‖A x (borelOrthonormalFrame I M x i)‖ ^ 2 := by
    rw [magneticTwist_apply, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      mul_pow]
  simp_rw [hnorm_i, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact le_rfl

end MagneticDifferential

section MagneticExtDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **Distributional magnetic exterior derivative** `d_A u = du + i u A = η`: holds iff
`du = η - i u A` in the distributional sense (`HasDistributionalExtDeriv`). -/
def HasMagneticExtDeriv (A : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (u : M → ℂ) (η : (x : M) → TangentSpace I x →L[ℝ] ℂ) : Prop :=
  HasDistributionalExtDeriv I u (fun x ↦ η x - magneticTwist A u x)

theorem hasMagneticExtDeriv_def (A : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (u : M → ℂ) (η : (x : M) → TangentSpace I x →L[ℝ] ℂ) :
    HasMagneticExtDeriv I A u η ↔
      HasDistributionalExtDeriv I u (fun x ↦ η x - magneticTwist A u x) :=
  Iff.rfl

/-- Compatibility of `HasMagneticExtDeriv` with a.e. equality of `u` and `η`. -/
theorem HasMagneticExtDeriv.congr_ae {A : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {u u' : M → ℂ} {η η' : (x : M) → TangentSpace I x →L[ℝ] ℂ}
    (h : HasMagneticExtDeriv I A u η)
    (hu : u =ᵐ[riemannianVolume I M] u')
    (hη : ∀ᵐ x ∂riemannianVolume I M, η x = η' x) :
    HasMagneticExtDeriv I A u' η' := by
  refine HasDistributionalExtDeriv.congr_ae h hu ?_
  filter_upwards [hu, hη] with x hux hηx
  ext v; simp [hux, hηx]

/-- `0` has magnetic exterior derivative `0`. -/
@[simp]
theorem hasMagneticExtDeriv_zero (A : (x : M) → TangentSpace I x →L[ℝ] ℝ) :
    HasMagneticExtDeriv I A 0 (fun _ ↦ 0) := by
  rw [hasMagneticExtDeriv_def]
  have h0 : (fun x : M ↦ (0 : TangentSpace I x →L[ℝ] ℂ) - magneticTwist A 0 x) = fun _ ↦ 0 := by
    funext x; simp
  rw [h0, hasDistributionalExtDeriv_def]
  refine ⟨locallyIntegrable_zero, ?_, fun X _ _ ↦ by simp⟩
  rw [isLocallyIntegrableOneForm_def]
  have : (fun x : M ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
      (0 : TangentSpace I x →L[ℝ] ℂ) (borelOrthonormalFrame I M x i))) = 0 := by
    funext x; ext i; simp
  rw [this]
  exact locallyIntegrable_zero

end MagneticExtDeriv

section MagneticExtDerivProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M] [LocallyCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] in
/-- A.e. uniqueness of the magnetic exterior derivative `d_A u`. -/
theorem HasMagneticExtDeriv.ae_eq {A : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {u : M → ℂ} {η₁ η₂ : (x : M) → TangentSpace I x →L[ℝ] ℂ}
    (h₁ : HasMagneticExtDeriv I A u η₁) (h₂ : HasMagneticExtDeriv I A u η₂) :
    ∀ᵐ x ∂riemannianVolume I M, η₁ x = η₂ x := by
  filter_upwards [HasDistributionalExtDeriv.ae_eq h₁ h₂] with x hx
  exact sub_left_inj.mp hx

/-- **Locality of the magnetic differential `d_A = d + i A`**:
if `HasMagneticExtDeriv I A u η`, then `η x = 0` almost everywhere on `{x | u x = 0}`. -/
theorem HasMagneticExtDeriv.ae_eq_zero_of_eq_zero {A : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {u : M → ℂ} {η : (x : M) → TangentSpace I x →L[ℝ] ℂ}
    (h : HasMagneticExtDeriv I A u η) :
    ∀ᵐ x ∂riemannianVolume I M, u x = 0 → η x = 0 := by
  filter_upwards [HasDistributionalExtDeriv.ae_eq_zero_of_eq_zero h] with x hx hu0
  have htw : magneticTwist A u x = 0 := by
    ext v; simp [hu0]
  have hsub := hx hu0
  rwa [htw, sub_zero] at hsub

/-- **Magnetic radial truncation identity**: by `U(1)`-equivariance of `complexRadialTrunc`,
`d_A(P u) = (complexRadialTruncDeriv ∘ u) ∘ d_A u`. -/
theorem HasMagneticExtDeriv.radialTrunc {A : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {u : M → ℂ} {η : (x : M) → TangentSpace I x →L[ℝ] ℂ}
    (h : HasMagneticExtDeriv I A u η) :
    HasMagneticExtDeriv I A (fun x ↦ complexRadialTrunc (u x))
      (fun x ↦ (complexRadialTruncDeriv (u x)).comp (η x)) := by
  rw [hasMagneticExtDeriv_def]
  have hrad := HasDistributionalExtDeriv.radialTrunc h
  refine hrad.congr_ae EventuallyEq.rfl (ae_of_all _ fun x ↦ ?_)
  ext v
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
    map_sub, magneticTwist_apply]
  congr 1
  have h1 : Complex.I * u x * (A x v : ℂ) = (A x v : ℝ) • (Complex.I * u x) := by
    simp [Complex.real_smul, mul_comm]
  have h2 : Complex.I * complexRadialTrunc (u x) * (A x v : ℂ) =
      (A x v : ℝ) • (Complex.I * complexRadialTrunc (u x)) := by
    simp [Complex.real_smul, mul_comm]
  rw [h1, h2, map_smul, complexRadialTruncDeriv_mul_I]

/-- **Magnetic radial truncation in `L²`**: if `u ∈ L²(M)` has magnetic exterior derivative
`η ∈ L2ComplexOneForm I M`, then `P(u) = complexRadialTrunc ∘ u` has magnetic exterior derivative
`ηP ∈ L2ComplexOneForm I M` satisfying:
1. pointwise a.e. `toRoughOneForm ηP x = (complexRadialTruncDeriv (u x)).comp (toRoughOneForm η x)`,
2. norm contraction `‖ηP‖ ≤ ‖η‖`,
3. pointwise and integrated Hermitian accretivity `0 ≤ Re ⟪ηP, η - ηP⟫_ℂ`. -/
theorem HasMagneticExtDeriv.exists_L2_radialTrunc {A : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {u : M → ℂ} (hu : AEStronglyMeasurable u (riemannianVolume I M))
    {η : L2ComplexOneForm I M}
    (h : HasMagneticExtDeriv I A u (L2ComplexOneForm.toRoughOneForm η)) :
    ∃ ηP : L2ComplexOneForm I M,
      HasMagneticExtDeriv I A (fun x ↦ complexRadialTrunc (u x))
        (L2ComplexOneForm.toRoughOneForm ηP) ∧
      (∀ᵐ x ∂riemannianVolume I M,
        L2ComplexOneForm.toRoughOneForm ηP x =
          (complexRadialTruncDeriv (u x)).comp (L2ComplexOneForm.toRoughOneForm η x)) ∧
      ‖ηP‖ ≤ ‖η‖ ∧
      0 ≤ (⟪ηP, η - ηP⟫_ℂ).re := by
  let α : (x : M) → TangentSpace I x →L[ℝ] ℂ :=
    fun x ↦ (complexRadialTruncDeriv (u x)).comp (L2ComplexOneForm.toRoughOneForm η x)
  have hα_mem : MemLp (fun x ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
      α x (borelOrthonormalFrame I M x i))) 2 (riemannianVolume I M) := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ WithLp.toLp 2 (fun i : Fin (Module.finrank ℝ E) ↦
          α x (borelOrthonormalFrame I M x i))) (riemannianVolume I M) := by
      refine aestronglyMeasurable_toLp_fin fun i ↦ ?_
      have hηi : AEStronglyMeasurable
          (fun x ↦ L2ComplexOneForm.toRoughOneForm η x (borelOrthonormalFrame I M x i))
          (riemannianVolume I M) := by
        simpa only [L2ComplexOneForm.toRoughOneForm_apply_frame] using
          (PiLp.continuous_apply 2 (fun _ ↦ ℂ) i).comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable η)
      exact aestronglyMeasurable_iff_aemeasurable.mpr
        (measurable_complexRadialTruncDeriv_apply.comp_aemeasurable (hu.prodMk hηi).aemeasurable)
    refine (Lp.memLp η).of_le hmeas (ae_of_all _ fun x ↦ ?_)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    simp only [α, ContinuousLinearMap.comp_apply, L2ComplexOneForm.toRoughOneForm_apply_frame]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_complexRadialTruncDeriv_apply_le (u x) _) 2
  let ηP : L2ComplexOneForm I M := L2ComplexOneForm.ofRoughOneForm α hα_mem
  have hae : ∀ᵐ x ∂riemannianVolume I M, L2ComplexOneForm.toRoughOneForm ηP x = α x :=
    L2ComplexOneForm.toRoughOneForm_ofRoughOneForm_ae α hα_mem
  refine ⟨ηP, (h.radialTrunc).congr_ae EventuallyEq.rfl (hae.mono fun _ hx ↦ hx.symm), hae, ?_, ?_⟩
  · refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [L2ComplexOneForm.norm_ofRoughOneForm_ae α hα_mem] with x hx
    rw [hx, ← L2ComplexOneForm.complexOneFormNorm_toRoughOneForm η x]
    exact complexOneFormNorm_comp_complexRadialTruncDeriv_le x (u x)
      (L2ComplexOneForm.toRoughOneForm η x)
  · rw [L2ComplexOneForm.inner_eq_integral, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm]
    · refine integral_nonneg_of_ae ?_
      filter_upwards [hae, Lp.coeFn_sub η ηP] with x hx hsub
      have hsub_form : L2ComplexOneForm.toRoughOneForm (η - ηP) x =
          L2ComplexOneForm.toRoughOneForm η x - α x := by
        ext v
        rw [← (borelOrthonormalFrame I M x).sum_repr' v, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, map_smul]
        congr 1
        simp only [FunLike.coe_sub, Pi.sub_apply, L2ComplexOneForm.toRoughOneForm_apply_frame,
          hsub, PiLp.sub_apply, ← hx]
      rw [Complex.reCLM_apply, hx, hsub_form]
      exact re_complexOneFormInner_complexRadialTruncDeriv_sub_nonneg x (u x)
        (L2ComplexOneForm.toRoughOneForm η x)
    · refine (L2.integrable_inner (𝕜 := ℂ) ηP (η - ηP)).congr ?_
      exact ae_of_all _ fun x ↦
        (L2ComplexOneForm.complexOneFormInner_toRoughOneForm ηP (η - ηP) x).symm

/-- Consistency of `HasMagneticExtDeriv` with `C¹` functions: for any `C¹` function `u : M → ℂ`
and any real `1`-form `A`, `u` has magnetic exterior derivative `mvfderiv I u + i u A`. -/
theorem hasMagneticExtDeriv_of_contMDiff {A : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {u : M → ℂ} (hu : ContMDiff I 𝓘(ℝ, ℂ) 1 u) :
    HasMagneticExtDeriv I A u (fun x ↦ mvfderiv I u x + magneticTwist A u x) := by
  rw [hasMagneticExtDeriv_def]
  have heq : (fun x : M ↦ mvfderiv I u x + magneticTwist A u x - magneticTwist A u x) =
      fun x ↦ mvfderiv I u x := by
    funext x; exact add_sub_cancel_right _ _
  rw [heq]
  exact hasDistributionalExtDeriv_of_contMDiff hu

end MagneticExtDerivProps

end TauCeti.Manifold

end
