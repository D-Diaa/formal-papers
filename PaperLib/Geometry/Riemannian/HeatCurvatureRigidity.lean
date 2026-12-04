module

public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Heat-Invariant Curvature Rigidity in Dimensions Two and Three

Inverse-Gram formulas and smooth/continuous regularity for Hilbert–Schmidt curvature norms,
dimension-two and constant-curvature norm identities, integral Cauchy–Schwarz rigidity on compact
measure spaces with open-positive Borel measures, the Berger–Gauduchon–Mazet heat-invariant
densities and integrated invariants `a₀`, `a₁`, `a₂`, and spectral curvature rigidity for closed
Riemannian manifolds of constant sectional curvature (in particular hyperbolic manifolds) in
dimensions `2` and `3`, accompanied by explicit witnesses on round spheres and `TauCeti.Nil`.

## Main declarations
* `LinearMap.BilinForm.hilbertSchmidtInner_eq_sum_inv_gram`,
  `LinearMap.BilinForm.hilbertSchmidtNormSq_eq_sum_inv_gram`,
  `LinearMap.BilinForm.quadHilbertSchmidtInner_eq_sum_inv_gram`,
  `LinearMap.BilinForm.quadHilbertSchmidtNormSq_eq_sum_inv_gram`.
* `CovariantDerivative.contMDiff_ricciTensor_hilbertSchmidtNormSq`,
  `CovariantDerivative.contMDiff_tracelessRicciTensor_hilbertSchmidtNormSq`,
  `CovariantDerivative.contMDiff_riemannCurvatureTensor_hilbertSchmidtNormSq`,
  `CovariantDerivative.hilbertSchmidtNormSq_ricciTensor_of_finrank_eq_two`,
  `CovariantDerivative.quadHilbertSchmidtNormSq_riemannCurvatureTensor_of_finrank_eq_two`.
* `MeasureTheory.integral_sq_le_measureReal_mul_integral_sq`,
  `MeasureTheory.integral_eq_zero_iff_forall_eq_zero_of_continuous_nonneg`,
  `MeasureTheory.integral_sq_eq_measureReal_mul_integral_sq_iff`.
* `TauCeti.heatInvariantDensity₀`, `TauCeti.heatInvariantDensity₁`,
  `TauCeti.heatInvariantDensity₂`, `TauCeti.heatInvariant₀`, `TauCeti.heatInvariant₁`,
  `TauCeti.heatInvariant₂`,
  `TauCeti.heatInvariantDensity₂_eq_of_finrank_eq_two`,
  `TauCeti.heatInvariantDensity₂_eq_of_finrank_eq_three`.
* `TauCeti.isConstantCurvatureTensor_of_heatInvariants_eq_of_finrank_eq_two`,
  `TauCeti.isConstantCurvatureTensor_of_heatInvariants_eq_of_finrank_eq_three`,
  `TauCeti.isConstantCurvatureTensor_of_heatInvariants_eq_of_finrank_eq_two_or_three`,
  `TauCeti.isHyperbolic_and_volume_eq_of_heatInvariants_eq`.
* `TauCeti.heatInvariant₁_sphere`, `TauCeti.heatInvariant₂_sphere`,
  `TauCeti.not_isConstantCurvatureTensor_neg_one_sphere`,
  `TauCeti.Nil.heatInvariantDensity₁_eq`, `TauCeti.Nil.heatInvariantDensity₂_eq`.
-/

public section

open Bundle LinearMap.BilinForm Manifold MeasureTheory Metric Module Set
open LinearMap (BilinForm)
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace LinearMap.BilinForm

section InvGram

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private theorem sum_apply_mul_apply_eq_inv_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : W →ₗ[ℝ] ℝ) (b : Module.Basis ι ℝ W) :
    ∑ k, f (stdOrthonormalBasis ℝ W k) * g (stdOrthonormalBasis ℝ W k) =
      ∑ i, ∑ j, (Matrix.gram ℝ b)⁻¹ i j * f (b i) * g (b j) := by
  let v := stdOrthonormalBasis ℝ W
  let Ginv := (Matrix.gram ℝ b)⁻¹
  let d : ι → W := fun i ↦ ∑ j, Ginv i j • b j
  have hd (i : ι) (w : W) : ⟪d i, w⟫ = b.repr w i := by
    simpa only [Module.Basis.dualBasis_innerₗ_eq_sum] using b.inner_dualBasis_left i w
  calc ∑ k, f (v k) * g (v k)
      = ∑ k, f (∑ i, ⟪d i, v k⟫ • b i) * g (v k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [hd, b.sum_repr]
    _ = ∑ i, f (b i) * g (∑ k, ⟪v k, d i⟫ • v k) := by
          simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            rw [real_inner_comm (d i)]; ring
    _ = ∑ i, f (b i) * g (d i) := by
          simp only [v.sum_repr']
    _ = ∑ i, ∑ j, Ginv i j * f (b i) * g (b j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [d, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem sum_contract_inv_gram_step {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (b : Module.Basis ι ℝ W) (F G : κ → W →ₗ[ℝ] ℝ) :
    ∑ x, ∑ k, F x (stdOrthonormalBasis ℝ W k) * G x (stdOrthonormalBasis ℝ W k) =
      ∑ i, ∑ j, (Matrix.gram ℝ b)⁻¹ i j * ∑ x, F x (b i) * G x (b j) := by
  calc ∑ x, ∑ k, F x (stdOrthonormalBasis ℝ W k) * G x (stdOrthonormalBasis ℝ W k)
      = ∑ x, ∑ i, ∑ j, (Matrix.gram ℝ b)⁻¹ i j * F x (b i) * G x (b j) :=
          Finset.sum_congr rfl fun x _ ↦ sum_apply_mul_apply_eq_inv_gram (F x) (G x) b
    _ = ∑ i, ∑ j, (Matrix.gram ℝ b)⁻¹ i j * ∑ x, F x (b i) * G x (b j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans ?_
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Inverse-Gram formula for the Hilbert–Schmidt inner product of two bilinear forms in an
arbitrary basis `b` of `W`. -/
theorem hilbertSchmidtInner_eq_sum_inv_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h k : BilinForm ℝ W) (b : Module.Basis ι ℝ W) :
    hilbertSchmidtInner h k =
      ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂,
        (Matrix.gram ℝ b)⁻¹ i₁ j₁ * (Matrix.gram ℝ b)⁻¹ i₂ j₂ *
          h (b i₁) (b i₂) * k (b j₁) (b j₂) := by
  let e := stdOrthonormalBasis ℝ W
  let G := (Matrix.gram ℝ b)⁻¹
  have step1 : hilbertSchmidtInner h k =
      ∑ i₂, ∑ j₂, G i₂ j₂ * ∑ a, h (e a) (b i₂) * k (e a) (b j₂) := by
    rw [hilbertSchmidtInner_def]
    exact sum_contract_inv_gram_step b (F := fun a ↦ h (e a)) (G := fun a ↦ k (e a))
  have step2 (i₂ j₂ : ι) :
      ∑ a, h (e a) (b i₂) * k (e a) (b j₂) =
        ∑ i₁, ∑ j₁, G i₁ j₁ * h (b i₁) (b i₂) * k (b j₁) (b j₂) := by
    simpa only [BilinForm.flip_apply] using
      sum_apply_mul_apply_eq_inv_gram (h.flip (b i₂)) (k.flip (b j₂)) b
  rw [step1]
  simp_rw [step2, Finset.mul_sum]
  trans ∑ i₂, ∑ j₂, ∑ i₁, ∑ j₁, G i₁ j₁ * G i₂ j₂ * h (b i₁) (b i₂) * k (b j₁) (b j₂)
  · refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ by ring
  · let F : ι × ι × ι × ι → ℝ := fun p ↦
      G p.1 p.2.1 * G p.2.2.1 p.2.2.2 * h (b p.1) (b p.2.2.1) * k (b p.2.1) (b p.2.2.2)
    let eperm : (ι × ι × ι × ι) ≃ (ι × ι × ι × ι) :=
      { toFun := fun p ↦ (p.2.2.1, p.2.2.2, p.1, p.2.1)
        invFun := fun p ↦ (p.2.2.1, p.2.2.2, p.1, p.2.1)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa only [Fintype.sum_prod_type, eperm, F, Equiv.coe_fn_mk] using Equiv.sum_comp eperm F

/-- Inverse-Gram formula for the squared Hilbert–Schmidt norm of a bilinear form in an arbitrary
basis `b` of `W`. -/
theorem hilbertSchmidtNormSq_eq_sum_inv_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : BilinForm ℝ W) (b : Module.Basis ι ℝ W) :
    hilbertSchmidtNormSq h =
      ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂,
        (Matrix.gram ℝ b)⁻¹ i₁ j₁ * (Matrix.gram ℝ b)⁻¹ i₂ j₂ *
          h (b i₁) (b i₂) * h (b j₁) (b j₂) := by
  rw [hilbertSchmidtNormSq_def, hilbertSchmidtInner_eq_sum_inv_gram h h b]

/-- Inverse-Gram formula for the Hilbert–Schmidt inner product of two quadrilinear forms in an
arbitrary basis `b` of `W`. -/
theorem quadHilbertSchmidtInner_eq_sum_inv_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (b : Module.Basis ι ℝ W) :
    quadHilbertSchmidtInner S T =
      ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, ∑ i₃, ∑ j₃, ∑ i₄, ∑ j₄,
        (Matrix.gram ℝ b)⁻¹ i₁ j₁ * (Matrix.gram ℝ b)⁻¹ i₂ j₂ *
          (Matrix.gram ℝ b)⁻¹ i₃ j₃ * (Matrix.gram ℝ b)⁻¹ i₄ j₄ *
          S (b i₁) (b i₂) (b i₃) (b i₄) * T (b j₁) (b j₂) (b j₃) (b j₄) := by
  let e := stdOrthonormalBasis ℝ W
  let G := (Matrix.gram ℝ b)⁻¹
  have step1 : quadHilbertSchmidtInner S T =
      ∑ i₄, ∑ j₄, G i₄ j₄ *
        ∑ a, ∑ c, ∑ d, S (e a) (e c) (e d) (b i₄) * T (e a) (e c) (e d) (b j₄) := by
    rw [quadHilbertSchmidtInner_def]
    have hflat := sum_contract_inv_gram_step b
      (F := fun p : Fin (finrank ℝ W) × Fin (finrank ℝ W) × Fin (finrank ℝ W) ↦
        S (e p.1) (e p.2.1) (e p.2.2))
      (G := fun p : Fin (finrank ℝ W) × Fin (finrank ℝ W) × Fin (finrank ℝ W) ↦
        T (e p.1) (e p.2.1) (e p.2.2))
    simpa only [Fintype.sum_prod_type] using hflat
  have step2 (i₄ j₄ : ι) :
      ∑ a, ∑ c, ∑ d, S (e a) (e c) (e d) (b i₄) * T (e a) (e c) (e d) (b j₄) =
        ∑ i₃, ∑ j₃, G i₃ j₃ *
          ∑ a, ∑ c, S (e a) (e c) (b i₃) (b i₄) * T (e a) (e c) (b j₃) (b j₄) := by
    have hflat := sum_contract_inv_gram_step b
      (F := fun p : Fin (finrank ℝ W) × Fin (finrank ℝ W) ↦
        (S (e p.1) (e p.2)).flip (b i₄))
      (G := fun p : Fin (finrank ℝ W) × Fin (finrank ℝ W) ↦
        (T (e p.1) (e p.2)).flip (b j₄))
    simpa only [Fintype.sum_prod_type, LinearMap.flip_apply] using hflat
  have step3 (i₃ j₃ i₄ j₄ : ι) :
      ∑ a, ∑ c, S (e a) (e c) (b i₃) (b i₄) * T (e a) (e c) (b j₃) (b j₄) =
        ∑ i₂, ∑ j₂, G i₂ j₂ *
          ∑ a, S (e a) (b i₂) (b i₃) (b i₄) * T (e a) (b j₂) (b j₃) (b j₄) := by
    have hflat := sum_contract_inv_gram_step b
      (F := fun a : Fin (finrank ℝ W) ↦ ((S (e a)).flip (b i₃)).flip (b i₄))
      (G := fun a : Fin (finrank ℝ W) ↦ ((T (e a)).flip (b j₃)).flip (b j₄))
    simpa only [LinearMap.flip_apply] using hflat
  have step4 (i₂ j₂ i₃ j₃ i₄ j₄ : ι) :
      ∑ a, S (e a) (b i₂) (b i₃) (b i₄) * T (e a) (b j₂) (b j₃) (b j₄) =
        ∑ i₁, ∑ j₁, G i₁ j₁ * S (b i₁) (b i₂) (b i₃) (b i₄) * T (b j₁) (b j₂) (b j₃) (b j₄) := by
    simpa only [LinearMap.flip_apply] using sum_apply_mul_apply_eq_inv_gram
      (((S.flip (b i₂)).flip (b i₃)).flip (b i₄))
      (((T.flip (b j₂)).flip (b j₃)).flip (b j₄)) b
  rw [step1]
  simp_rw [step2, step3, step4, Finset.mul_sum]
  trans ∑ i₄, ∑ j₄, ∑ i₃, ∑ j₃, ∑ i₂, ∑ j₂, ∑ i₁, ∑ j₁,
      G i₁ j₁ * G i₂ j₂ * G i₃ j₃ * G i₄ j₄ *
        S (b i₁) (b i₂) (b i₃) (b i₄) * T (b j₁) (b j₂) (b j₃) (b j₄)
  · refine Finset.sum_congr rfl fun i₄ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦
      Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun j₃ _ ↦
      Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ by ring
  · let F : ι × ι × ι × ι × ι × ι × ι × ι → ℝ := fun p ↦
      G p.1 p.2.1 * G p.2.2.1 p.2.2.2.1 * G p.2.2.2.2.1 p.2.2.2.2.2.1 *
        G p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 *
        S (b p.1) (b p.2.2.1) (b p.2.2.2.2.1) (b p.2.2.2.2.2.2.1) *
        T (b p.2.1) (b p.2.2.2.1) (b p.2.2.2.2.2.1) (b p.2.2.2.2.2.2.2)
    let eperm : (ι × ι × ι × ι × ι × ι × ι × ι) ≃ (ι × ι × ι × ι × ι × ι × ι × ι) :=
      { toFun := fun p ↦ (p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.2.2.2.1, p.2.2.2.2.2.1,
          p.2.2.1, p.2.2.2.1, p.1, p.2.1)
        invFun := fun p ↦ (p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.2.2.2.2.1, p.2.2.2.2.2.1,
          p.2.2.1, p.2.2.2.1, p.1, p.2.1)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hperm := Equiv.sum_comp eperm F
    simpa only [Fintype.sum_prod_type, eperm, F, Equiv.coe_fn_mk] using hperm

/-- Inverse-Gram formula for the squared Hilbert–Schmidt norm of a quadrilinear form in an
arbitrary basis `b` of `W`. -/
theorem quadHilbertSchmidtNormSq_eq_sum_inv_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (b : Module.Basis ι ℝ W) :
    quadHilbertSchmidtNormSq T =
      ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, ∑ i₃, ∑ j₃, ∑ i₄, ∑ j₄,
        (Matrix.gram ℝ b)⁻¹ i₁ j₁ * (Matrix.gram ℝ b)⁻¹ i₂ j₂ *
          (Matrix.gram ℝ b)⁻¹ i₃ j₃ * (Matrix.gram ℝ b)⁻¹ i₄ j₄ *
          T (b i₁) (b i₂) (b i₃) (b i₄) * T (b j₁) (b j₂) (b j₃) (b j₄) := by
  rw [quadHilbertSchmidtNormSq_def, quadHilbertSchmidtInner_eq_sum_inv_gram T T b]

end InvGram

end LinearMap.BilinForm

namespace CovariantDerivative

section CurvatureRegularity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

open Riemannian.Tensor in
private theorem chartLocalFrame_basis_gram_inv (a : M) {x : M} (hx : x ∈ (chartAt H a).source) :
    let hx' : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hx
    let b := (trivializationAt E (TangentSpace I) a).basisAt (Module.finBasis ℝ E) hx'
    (⇑b = fun i ↦ chartLocalFrame (I := I) a i x) ∧
      (Matrix.gram ℝ b)⁻¹ = chartInvGramMatrix (I := I) a x := by
  intro hx' b
  have hb : ⇑b = fun i ↦ chartLocalFrame (I := I) a i x :=
    funext fun i ↦ (chartLocalFrame_apply_of_mem_chart_source (I := I) a hx i).symm
  have hgram : Matrix.gram ℝ b = chartGramMatrix (I := I) a x := by
    ext i j; rw [Matrix.gram_apply, chartGramMatrix_apply, hb]
  exact ⟨hb, Matrix.inv_eq_left_inv (hgram ▸ chartInvGramMatrix_mul_chartGramMatrix (I := I) a hx)⟩

variable [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

open Riemannian.Tensor in
/-- The lowered Riemann curvature coefficients `Rm(eᵢ, eⱼ, eₖ, eₗ)` in the chart-local frame at
`a` are smooth on the chart source. -/
theorem contMDiffOn_riemannCurvatureTensor_chartLocalFrame (a : M)
    (i j k l : Fin (finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x ↦ cov.riemannCurvatureTensor x (chartLocalFrame (I := I) a i x)
        (chartLocalFrame (I := I) a j x) (chartLocalFrame (I := I) a k x)
        (chartLocalFrame (I := I) a l x))
      (chartAt H a).source := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let e := trivializationAt E (TangentSpace I : M → Type _) a
  have hsource : (chartAt H a).source = e.baseSet :=
    (TangentBundle.trivializationAt_baseSet (I := I) a).symm
  intro x₀ hx₀
  rw [hsource] at hx₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hnhds : e.baseSet ∈ 𝓝 x₀ := e.open_baseSet.mem_nhds hx₀
  obtain ⟨ρ, hρ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hnhds).mem_iff.mp hnhds
  let b := Module.finBasis ℝ E
  let X (m : Fin (finrank ℝ E)) : Π y : M, TangentSpace I y :=
    (ρ : M → ℝ) • chartLocalFrame (I := I) a m
  have hX (m : Fin (finrank ℝ E)) : CMDiff ∞ (T% (X m)) :=
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hρ
      (contMDiffOn_chartLocalFrame (I := I) a m)
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ m, e.localFrameCoeff I b m y (cov.curvatureOperator (X i) (X j) (X k) y) *
        chartGramMatrix (I := I) a y m l) x₀ :=
    contMDiffAt_finsetSum fun m _ ↦
      (contMDiffAt_localFrameCoeff b hx₀
        (cov.contMDiff_curvatureOperator (hX i) (hX j) (hX k) x₀) m).mul
        ((contMDiffOn_chartGramMatrix_entry (I := I) (n := ∞) a m l).contMDiffAt hnhds)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [ρ.eventuallyEq_one,
    e.eventually_eq_localFrame_sum_coeff_smul (I := I) b
      (s := cov.curvatureOperator (X i) (X j) (X k)) hx₀] with y hρy hexp
  have hXy (m : Fin (finrank ℝ E)) : X m y = chartLocalFrame (I := I) a m y := by
    simp only [X, Pi.smul_apply', hρy, Pi.one_apply, one_smul]
  rw [riemannCurvatureTensor_apply, ← hXy i, ← hXy j, ← hXy k,
    curvatureTensor_apply cov y (hX i) (hX j) (hX k)]
  conv_lhs => rw [hexp]
  simp only [sum_inner, real_inner_smul_left, chartLocalFrame_def, chartGramMatrix_apply]
  rfl

open Riemannian.Tensor in
/-- The squared Hilbert–Schmidt norm `x ↦ ‖Ric_x‖_HS²` of a smooth connection on a smooth
Riemannian manifold is smooth. -/
theorem contMDiff_ricciTensor_hilbertSchmidtNormSq :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ hilbertSchmidtNormSq (cov.ricciTensor x)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro a
  have hGinv (i j : Fin (finrank ℝ E)) :
      ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ chartInvGramMatrix (I := I) a x i j)
        (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) a i j
  have hsum : ContMDiffOn I 𝓘(ℝ) ∞
      (fun x ↦ ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂,
        chartInvGramMatrix (I := I) a x i₁ j₁ * chartInvGramMatrix (I := I) a x i₂ j₂ *
          cov.ricciTensor x (chartLocalFrame (I := I) a i₁ x)
            (chartLocalFrame (I := I) a i₂ x) *
          cov.ricciTensor x (chartLocalFrame (I := I) a j₁ x)
            (chartLocalFrame (I := I) a j₂ x))
      (chartAt H a).source :=
    contMDiffOn_finsetSum fun i₁ _ ↦ contMDiffOn_finsetSum fun j₁ _ ↦
      contMDiffOn_finsetSum fun i₂ _ ↦ contMDiffOn_finsetSum fun j₂ _ ↦
        (((hGinv i₁ j₁).mul (hGinv i₂ j₂)).mul
          (cov.contMDiffOn_ricciTensor_chartLocalFrame a i₁ i₂)).mul
          (cov.contMDiffOn_ricciTensor_chartLocalFrame a j₁ j₂)
  refine (hsum.congr fun x hx ↦ ?_).contMDiffAt
    ((chartAt H a).open_source.mem_nhds (mem_chart_source H a))
  obtain ⟨hb, hinv⟩ := chartLocalFrame_basis_gram_inv (I := I) a hx
  rw [hilbertSchmidtNormSq_eq_sum_inv_gram _
    ((trivializationAt E (TangentSpace I) a).basisAt (Module.finBasis ℝ E)
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)), hinv, hb]

/-- The squared Hilbert–Schmidt norm `x ↦ ‖Ric_x‖_HS²` is continuous. -/
theorem continuous_ricciTensor_hilbertSchmidtNormSq :
    Continuous (fun x ↦ hilbertSchmidtNormSq (cov.ricciTensor x)) :=
  cov.contMDiff_ricciTensor_hilbertSchmidtNormSq.continuous

/-- The squared Hilbert–Schmidt norm `x ↦ ‖tracelessRicci_x‖_HS²` of a smooth connection on a
smooth Riemannian manifold is smooth. -/
theorem contMDiff_tracelessRicciTensor_hilbertSchmidtNormSq :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ hilbertSchmidtNormSq (cov.tracelessRicciTensor x)) := by
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | hpos
  · have hzero : (fun x ↦ hilbertSchmidtNormSq (cov.tracelessRicciTensor x)) = fun _ ↦ 0 := by
      funext x
      have hdim : finrank ℝ (TangentSpace I x) = 0 := by rw [TauCeti.finrank_tangentSpace, h0]
      have hcurv : cov.curvatureTensor x = 0 :=
        cov.curvatureTensor_eq_zero_of_finrank_le_one x (by omega)
      have htr : cov.tracelessRicciTensor x = 0 := by
        ext u v
        simp [tracelessRicciTensor_apply,
          cov.ricciTensor_eq_zero_of_curvatureTensor_eq_zero x hcurv,
          cov.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero x hcurv]
      rw [htr, hilbertSchmidtNormSq_zero]
    rw [hzero]
    exact contMDiff_const
  · have heq : (fun x ↦ hilbertSchmidtNormSq (cov.tracelessRicciTensor x)) =
        fun x ↦ hilbertSchmidtNormSq (cov.ricciTensor x) -
          (cov.scalarCurvature x) ^ 2 / (finrank ℝ E : ℝ) := by
      funext x
      have hric := cov.ricciTensor_hilbertSchmidtNormSq_eq x
        (by rw [TauCeti.finrank_tangentSpace]; exact hpos)
      rw [TauCeti.finrank_tangentSpace] at hric
      linarith
    rw [heq]
    exact cov.contMDiff_ricciTensor_hilbertSchmidtNormSq.sub
      ((cov.contMDiff_scalarCurvature.pow 2).div_const _)

/-- The squared Hilbert–Schmidt norm `x ↦ ‖tracelessRicci_x‖_HS²` is continuous. -/
theorem continuous_tracelessRicciTensor_hilbertSchmidtNormSq :
    Continuous (fun x ↦ hilbertSchmidtNormSq (cov.tracelessRicciTensor x)) :=
  cov.contMDiff_tracelessRicciTensor_hilbertSchmidtNormSq.continuous

open Riemannian.Tensor in
/-- The squared Hilbert–Schmidt norm `x ↦ ‖Rm_x‖_HS²` of a smooth connection on a smooth
Riemannian manifold is smooth. -/
theorem contMDiff_riemannCurvatureTensor_hilbertSchmidtNormSq :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ quadHilbertSchmidtNormSq (cov.riemannCurvatureTensor x)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro a
  have hGinv (i j : Fin (finrank ℝ E)) :
      ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ chartInvGramMatrix (I := I) a x i j)
        (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      contMDiffOn_chartInvGramMatrix_entry (I := I) (n := ∞) a i j
  have hsum : ContMDiffOn I 𝓘(ℝ) ∞
      (fun x ↦ ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, ∑ i₃, ∑ j₃, ∑ i₄, ∑ j₄,
        chartInvGramMatrix (I := I) a x i₁ j₁ * chartInvGramMatrix (I := I) a x i₂ j₂ *
          chartInvGramMatrix (I := I) a x i₃ j₃ * chartInvGramMatrix (I := I) a x i₄ j₄ *
          cov.riemannCurvatureTensor x (chartLocalFrame (I := I) a i₁ x)
            (chartLocalFrame (I := I) a i₂ x) (chartLocalFrame (I := I) a i₃ x)
            (chartLocalFrame (I := I) a i₄ x) *
          cov.riemannCurvatureTensor x (chartLocalFrame (I := I) a j₁ x)
            (chartLocalFrame (I := I) a j₂ x) (chartLocalFrame (I := I) a j₃ x)
            (chartLocalFrame (I := I) a j₄ x))
      (chartAt H a).source :=
    contMDiffOn_finsetSum fun i₁ _ ↦ contMDiffOn_finsetSum fun j₁ _ ↦
      contMDiffOn_finsetSum fun i₂ _ ↦ contMDiffOn_finsetSum fun j₂ _ ↦
        contMDiffOn_finsetSum fun i₃ _ ↦ contMDiffOn_finsetSum fun j₃ _ ↦
          contMDiffOn_finsetSum fun i₄ _ ↦ contMDiffOn_finsetSum fun j₄ _ ↦
            ((((((hGinv i₁ j₁).mul (hGinv i₂ j₂)).mul (hGinv i₃ j₃)).mul
              (hGinv i₄ j₄)).mul
              (cov.contMDiffOn_riemannCurvatureTensor_chartLocalFrame a i₁ i₂ i₃ i₄)).mul
              (cov.contMDiffOn_riemannCurvatureTensor_chartLocalFrame a j₁ j₂ j₃ j₄))
  refine (hsum.congr fun x hx ↦ ?_).contMDiffAt
    ((chartAt H a).open_source.mem_nhds (mem_chart_source H a))
  obtain ⟨hb, hinv⟩ := chartLocalFrame_basis_gram_inv (I := I) a hx
  rw [quadHilbertSchmidtNormSq_eq_sum_inv_gram _
    ((trivializationAt E (TangentSpace I) a).basisAt (Module.finBasis ℝ E)
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)), hinv, hb]

/-- The squared Hilbert–Schmidt norm `x ↦ ‖Rm_x‖_HS²` is continuous. -/
theorem continuous_riemannCurvatureTensor_hilbertSchmidtNormSq :
    Continuous (fun x ↦ quadHilbertSchmidtNormSq (cov.riemannCurvatureTensor x)) :=
  cov.contMDiff_riemannCurvatureTensor_hilbertSchmidtNormSq.continuous

end CurvatureRegularity

section PointwiseNormIdentities

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- For a constant-curvature tensor `R_x(w, u)v = κ (⟨u, v⟩ w - ⟨w, v⟩ u)`, the squared
Hilbert–Schmidt norm of the Ricci tensor is `n (n - 1)² κ²`. -/
theorem hilbertSchmidtNormSq_ricciTensor_of_curvatureTensor_eq_smul_inner_sub (x : M) (κ : ℝ)
    (h : ∀ w u v : TangentSpace I x,
      cov.curvatureTensor x w u v = κ • (⟪u, v⟫ • w - ⟪w, v⟫ • u)) :
    hilbertSchmidtNormSq (cov.ricciTensor x) =
      (finrank ℝ (TangentSpace I x) : ℝ) *
        ((finrank ℝ (TangentSpace I x) : ℝ) - 1) ^ 2 * κ ^ 2 := by
  rw [cov.ricciTensor_eq_of_curvatureTensor_eq_smul_inner_sub x κ h,
    hilbertSchmidtNormSq_smul, hilbertSchmidtNormSq_innerₗ]
  ring

/-- For a constant-curvature tensor `R_x(w, u)v = κ (⟨u, v⟩ w - ⟨w, v⟩ u)`, the squared
Hilbert–Schmidt norm of the lowered Riemann curvature tensor is `2 n (n - 1) κ²`. -/
theorem quadHilbertSchmidtNormSq_riemannCurvatureTensor_of_const_curv
    (x : M) (κ : ℝ)
    (h : ∀ w u v : TangentSpace I x,
      cov.curvatureTensor x w u v = κ • (⟪u, v⟫ • w - ⟪w, v⟫ • u)) :
    quadHilbertSchmidtNormSq (cov.riemannCurvatureTensor x) =
      2 * (finrank ℝ (TangentSpace I x) : ℝ) * ((finrank ℝ (TangentSpace I x) : ℝ) - 1) *
        κ ^ 2 := by
  have hRm : cov.riemannCurvatureTensor x =
      (κ / 2) • kulkarniNomizu (innerₗ (TangentSpace I x)) (innerₗ (TangentSpace I x)) := by
    ext w u v z
    simp only [riemannCurvatureTensor_apply, h w u v, inner_smul_left, inner_sub_left,
      RCLike.conj_to_real, LinearMap.smul_apply, kulkarniNomizu_apply, innerₗ_apply_apply,
      smul_eq_mul]
    ring
  rw [hRm, quadHilbertSchmidtNormSq_smul, quadHilbertSchmidtNormSq_kulkarniNomizu_innerₗ_self]
  ring

variable [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

/-- In dimension `2`, a metric-compatible connection satisfies `Ric_x = (Scal(x) / 2) g_x`. -/
theorem ricciTensor_eq_scalarCurvature_div_two_smul_of_finrank_eq_two
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    {x : M} (hx : finrank ℝ (TangentSpace I x) = 2) :
    cov.ricciTensor x = (cov.scalarCurvature x / 2) • innerₗ (TangentSpace I x) := by
  rw [cov.ricciTensor_eq_of_curvatureTensor_eq_smul_inner_sub x (cov.scalarCurvature x / 2)
    (cov.curvatureTensor_eq_scalarCurvature_div_two_smul hcov hx), hx]
  norm_num

/-- In dimension `2`, every metric-compatible connection is Einstein at `x`. -/
theorem isEinsteinAt_of_finrank_eq_two
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    {x : M} (hx : finrank ℝ (TangentSpace I x) = 2) :
    cov.IsEinsteinAt x := by
  rw [cov.isEinsteinAt_iff_ricciTensor_eq_scalarCurvature_div_smul x, hx]
  simpa using cov.ricciTensor_eq_scalarCurvature_div_two_smul_of_finrank_eq_two hcov hx

/-- In dimension `2`, a metric-compatible connection satisfies `‖Ric_x‖_HS² = Scal(x)² / 2`. -/
theorem hilbertSchmidtNormSq_ricciTensor_of_finrank_eq_two
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    {x : M} (hx : finrank ℝ (TangentSpace I x) = 2) :
    hilbertSchmidtNormSq (cov.ricciTensor x) = (cov.scalarCurvature x) ^ 2 / 2 := by
  rw [cov.hilbertSchmidtNormSq_ricciTensor_of_curvatureTensor_eq_smul_inner_sub x
    (cov.scalarCurvature x / 2) (cov.curvatureTensor_eq_scalarCurvature_div_two_smul hcov hx), hx]
  norm_num; ring

/-- In dimension `2`, a metric-compatible connection satisfies `‖Rm_x‖_HS² = Scal(x)²`. -/
theorem quadHilbertSchmidtNormSq_riemannCurvatureTensor_of_finrank_eq_two
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    {x : M} (hx : finrank ℝ (TangentSpace I x) = 2) :
    quadHilbertSchmidtNormSq (cov.riemannCurvatureTensor x) = (cov.scalarCurvature x) ^ 2 := by
  rw [cov.quadHilbertSchmidtNormSq_riemannCurvatureTensor_of_const_curv x
    (cov.scalarCurvature x / 2) (cov.curvatureTensor_eq_scalarCurvature_div_two_smul hcov hx), hx]
  norm_num; ring

end PointwiseNormIdentities

end CovariantDerivative

namespace MeasureTheory

section CompactIntegralRigidity

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

private theorem integrable_of_continuous {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Variance expansion for a continuous function on a compact space with a finite Borel measure:
`∫ (f - c)² dμ = ∫ f² dμ - 2 c ∫ f dμ + c² μ(X)`. -/
theorem integral_sub_const_sq {f : X → ℝ} (hf : Continuous f) (c : ℝ) :
    ∫ x, (f x - c) ^ 2 ∂μ =
      (∫ x, (f x) ^ 2 ∂μ) - 2 * c * (∫ x, f x ∂μ) + c ^ 2 * μ.real Set.univ := by
  have h1 : Integrable (fun x ↦ (f x) ^ 2) μ := integrable_of_continuous (hf.pow 2)
  have h2 : Integrable (fun x ↦ 2 * c * f x) μ :=
    integrable_of_continuous (continuous_const.mul hf)
  have h12 : Integrable (fun x ↦ (f x) ^ 2 - 2 * c * f x) μ := h1.sub h2
  have h3 : Integrable (fun _ : X ↦ c ^ 2) μ := integrable_const (c ^ 2)
  have hexp : (fun x ↦ (f x - c) ^ 2) = fun x ↦ (f x) ^ 2 - 2 * c * f x + c ^ 2 := by
    funext x; ring
  rw [hexp, integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_const,
    smul_eq_mul, mul_comm (μ.real Set.univ)]

/-- Integral Cauchy–Schwarz inequality for continuous functions on a compact space with a finite
Borel measure: `(∫ f dμ)² ≤ μ(X) ∫ f² dμ`. -/
theorem integral_sq_le_measureReal_mul_integral_sq {f : X → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, (f x) ^ 2 ∂μ := by
  by_cases hV : μ.real Set.univ = 0
  · rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hV
    have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp
      (hV.resolve_right (measure_ne_top μ Set.univ))
    simp [hμ0]
  · have hVpos : 0 < μ.real Set.univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hV)
    let c := (∫ x, f x ∂μ) / μ.real Set.univ
    have hnonneg : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [integral_sub_const_sq hf c] at hnonneg
    have hmul : 0 ≤ μ.real Set.univ *
        ((∫ x, (f x) ^ 2 ∂μ) - 2 * c * (∫ x, f x ∂μ) + c ^ 2 * μ.real Set.univ) :=
      mul_nonneg hVpos.le hnonneg
    have hsimp : μ.real Set.univ *
        ((∫ x, (f x) ^ 2 ∂μ) - 2 * c * (∫ x, f x ∂μ) + c ^ 2 * μ.real Set.univ) =
        μ.real Set.univ * (∫ x, (f x) ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 := by
      dsimp only [c]; field_simp; ring
    linarith

variable [μ.IsOpenPosMeasure]

/-- On a compact space with a finite open-positive Borel measure, a nonnegative continuous function
has zero integral if and only if it vanishes everywhere. -/
theorem integral_eq_zero_iff_forall_eq_zero_of_continuous_nonneg {f : X → ℝ} (hf : Continuous f)
    (hnonneg : ∀ x, 0 ≤ f x) :
    ∫ x, f x ∂μ = 0 ↔ ∀ x, f x = 0 := by
  refine ⟨fun hzero x ↦ ?_, fun hall ↦ by simp [hall]⟩
  by_contra hne
  have hpos : 0 < ∫ y, f y ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero hf (integrable_of_continuous hf) hnonneg hne
  linarith

/-- On a compact space with a finite open-positive Borel measure, a nonnegative continuous function
has nonpositive integral if and only if it vanishes everywhere. -/
theorem integral_le_zero_iff_forall_eq_zero_of_continuous_nonneg {f : X → ℝ} (hf : Continuous f)
    (hnonneg : ∀ x, 0 ≤ f x) :
    ∫ x, f x ∂μ ≤ 0 ↔ ∀ x, f x = 0 := by
  rw [← integral_eq_zero_iff_forall_eq_zero_of_continuous_nonneg (μ := μ) hf hnonneg]
  exact ⟨fun hle ↦ le_antisymm hle (integral_nonneg hnonneg), le_of_eq⟩

/-- **Integral Cauchy–Schwarz rigidity (mean-value form)**: on a nonempty compact space with a
finite open-positive Borel measure, `(∫ f dμ)² = μ(X) ∫ f² dμ` holds for continuous `f` iff `f`
is identically equal to its mean `(∫ f dμ) / μ(X)`. -/
theorem integral_sq_eq_measureReal_mul_integral_sq_iff [Nonempty X] {f : X → ℝ}
    (hf : Continuous f) :
    (∫ x, f x ∂μ) ^ 2 = μ.real Set.univ * ∫ x, (f x) ^ 2 ∂μ ↔
      ∀ x, f x = (∫ y, f y ∂μ) / μ.real Set.univ := by
  have hVpos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos μ Set.univ_nonempty).ne'
      (measure_ne_top μ Set.univ)
  let c := (∫ y, f y ∂μ) / μ.real Set.univ
  have hvar : μ.real Set.univ * ∫ x, (f x - c) ^ 2 ∂μ =
      μ.real Set.univ * (∫ x, (f x) ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 := by
    rw [integral_sub_const_sq hf c]; dsimp only [c]; field_simp; ring
  have hcont : Continuous (fun x ↦ (f x - c) ^ 2) := (hf.sub continuous_const).pow 2
  have hzero_iff : ∫ x, (f x - c) ^ 2 ∂μ = 0 ↔ ∀ x, f x = c := by
    rw [integral_eq_zero_iff_forall_eq_zero_of_continuous_nonneg (μ := μ) hcont
      fun _ ↦ sq_nonneg _]
    exact forall_congr' fun x ↦ by rw [sq_eq_zero_iff, sub_eq_zero]
  rw [← hzero_iff]
  constructor
  · intro heq
    have hmul : μ.real Set.univ * ∫ x, (f x - c) ^ 2 ∂μ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hVpos.ne'
  · intro h0
    have hmul : μ.real Set.univ * ∫ x, (f x - c) ^ 2 ∂μ = 0 := by rw [h0, mul_zero]
    linarith

/-- **Integral Cauchy–Schwarz rigidity (constancy form)**: on a nonempty compact space with a
finite open-positive Borel measure, `(∫ f dμ)² = μ(X) ∫ f² dμ` holds for continuous `f` iff `f`
is globally constant. -/
theorem integral_sq_eq_measureReal_mul_integral_sq_iff_exists_const [Nonempty X] {f : X → ℝ}
    (hf : Continuous f) :
    (∫ x, f x ∂μ) ^ 2 = μ.real Set.univ * ∫ x, (f x) ^ 2 ∂μ ↔ ∃ c : ℝ, ∀ x, f x = c := by
  rw [integral_sq_eq_measureReal_mul_integral_sq_iff hf]
  refine ⟨fun h ↦ ⟨_, h⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  have hVpos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos μ Set.univ_nonempty).ne'
      (measure_ne_top μ Set.univ)
  have hint : ∫ y, f y ∂μ = μ.real Set.univ * c := by simp [hc, smul_eq_mul]
  rw [hint, mul_div_cancel_left₀ _ hVpos.ne']
  exact hc

end CompactIntegralRigidity

end MeasureTheory

namespace TauCeti

section HeatInvariantDensities

/-- Zeroth Berger–Gauduchon–Mazet heat-invariant density `1` on `M`. -/
def heatInvariantDensity₀ (M : Type*) : M → ℝ := Function.const M 1

/-- Unfolding identity for `heatInvariantDensity₀`. -/
theorem heatInvariantDensity₀_def (M : Type*) :
    heatInvariantDensity₀ M = Function.const M 1 := (rfl)

/-- Pointwise evaluation of `heatInvariantDensity₀`. -/
@[simp, grind =] theorem heatInvariantDensity₀_apply (M : Type*) (x : M) :
    heatInvariantDensity₀ M x = 1 := (rfl)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- First Berger–Gauduchon–Mazet heat-invariant density `Scal(x) / 6` at `x : M`. -/
def heatInvariantDensity₁ (x : M) : ℝ :=
  (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x / 6

/-- Unfolding identity for `heatInvariantDensity₁`. -/
theorem heatInvariantDensity₁_def (x : M) :
    heatInvariantDensity₁ I M x =
      (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x / 6 := (rfl)

/-- Second Berger–Gauduchon–Mazet heat-invariant density
`(2 ‖Rm_x‖_HS² - 2 ‖Ric_x‖_HS² + 5 Scal(x)²) / 360` at `x : M`. -/
def heatInvariantDensity₂ (x : M) : ℝ :=
  (2 * quadHilbertSchmidtNormSq
        ((CovariantDerivative.leviCivitaConnection I M).riemannCurvatureTensor x) -
      2 * hilbertSchmidtNormSq ((CovariantDerivative.leviCivitaConnection I M).ricciTensor x) +
      5 * ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) ^ 2) / 360

/-- Unfolding identity for `heatInvariantDensity₂`. -/
theorem heatInvariantDensity₂_def (x : M) :
    heatInvariantDensity₂ I M x =
      (2 * quadHilbertSchmidtNormSq
            ((CovariantDerivative.leviCivitaConnection I M).riemannCurvatureTensor x) -
          2 * hilbertSchmidtNormSq
            ((CovariantDerivative.leviCivitaConnection I M).ricciTensor x) +
          5 * ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) ^ 2) / 360 :=
  (rfl)

/-- The first heat-invariant density `heatInvariantDensity₁ I M` is smooth. -/
theorem contMDiff_heatInvariantDensity₁ :
    ContMDiff I 𝓘(ℝ) ∞ (heatInvariantDensity₁ I M) :=
  (CovariantDerivative.leviCivitaConnection I M).contMDiff_scalarCurvature.div_const 6

/-- The first heat-invariant density `heatInvariantDensity₁ I M` is continuous. -/
theorem continuous_heatInvariantDensity₁ : Continuous (heatInvariantDensity₁ I M) :=
  (contMDiff_heatInvariantDensity₁ I M).continuous

/-- The second heat-invariant density `heatInvariantDensity₂ I M` is smooth. -/
theorem contMDiff_heatInvariantDensity₂ :
    ContMDiff I 𝓘(ℝ) ∞ (heatInvariantDensity₂ I M) := by
  let nabla := CovariantDerivative.leviCivitaConnection I M
  have h1 := (contMDiff_const (c := (2 : ℝ))).mul
    nabla.contMDiff_riemannCurvatureTensor_hilbertSchmidtNormSq
  have h2 := (contMDiff_const (c := (2 : ℝ))).mul nabla.contMDiff_ricciTensor_hilbertSchmidtNormSq
  have h3 := (contMDiff_const (c := (5 : ℝ))).mul (nabla.contMDiff_scalarCurvature.pow 2)
  exact ((h1.sub h2).add h3).div_const 360

/-- The second heat-invariant density `heatInvariantDensity₂ I M` is continuous. -/
theorem continuous_heatInvariantDensity₂ : Continuous (heatInvariantDensity₂ I M) :=
  (contMDiff_heatInvariantDensity₂ I M).continuous

/-- In dimension `2`, the second heat-invariant density simplifies to `Scal(x)² / 60`. -/
theorem heatInvariantDensity₂_eq_of_finrank_eq_two (hE : finrank ℝ E = 2) (x : M) :
    heatInvariantDensity₂ I M x =
      ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) ^ 2 / 60 := by
  let nabla := CovariantDerivative.leviCivitaConnection I M
  have hx : finrank ℝ (TangentSpace I x) = 2 := by rw [TauCeti.finrank_tangentSpace, hE]
  have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  rw [heatInvariantDensity₂_def,
    nabla.quadHilbertSchmidtNormSq_riemannCurvatureTensor_of_finrank_eq_two hmc hx,
    nabla.hilbertSchmidtNormSq_ricciTensor_of_finrank_eq_two hmc hx]
  ring

/-- In dimension `3`, the second heat-invariant density simplifies to
`(6 ‖tracelessRicci_x‖_HS² + 5 Scal(x)²) / 360`. -/
theorem heatInvariantDensity₂_eq_of_finrank_eq_three (hE : finrank ℝ E = 3) (x : M) :
    heatInvariantDensity₂ I M x =
      (6 * hilbertSchmidtNormSq
            ((CovariantDerivative.leviCivitaConnection I M).tracelessRicciTensor x) +
          5 * ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) ^ 2) / 360 := by
  let nabla := CovariantDerivative.leviCivitaConnection I M
  have hx : finrank ℝ (TangentSpace I x) = 3 := by rw [TauCeti.finrank_tangentSpace, hE]
  have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I
  have hW : nabla.weylTensor x = 0 :=
    CovariantDerivative.IsMetricCompatible.weylTensor_eq_zero_of_finrank_eq_three nabla hmc x hx
  have hRm :=
    nabla.riemannCurvatureTensor_hilbertSchmidtNormSq_eq_tracelessRicci hmc ht x (by omega)
  have hRic := nabla.ricciTensor_hilbertSchmidtNormSq_eq x (by omega)
  rw [heatInvariantDensity₂_def, hRm, hRic, hW, quadHilbertSchmidtNormSq_zero, hx]
  norm_num; ring

/-- On a Riemannian manifold of constant sectional curvature `κ`, the first heat-invariant density
is `n (n - 1) κ / 6`. -/
theorem heatInvariantDensity₁_of_isConstantCurvatureTensor {κ : ℝ}
    (hκ : (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).IsConstantCurvatureTensor
      (CovariantDerivative.leviCivitaConnection I M) inferInstance κ) (x : M) :
    heatInvariantDensity₁ I M x =
      (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) - 1) * κ / 6 := by
  let nabla := CovariantDerivative.leviCivitaConnection I M
  rw [heatInvariantDensity₁_def,
    nabla.scalarCurvature_eq_of_curvatureTensor_eq_smul_inner_sub x κ
      (hκ.curvatureTensor_eq _ _ _ _ x),
    TauCeti.finrank_tangentSpace]

/-- On a Riemannian manifold of constant sectional curvature `κ`, the second heat-invariant density
is `n (n - 1) (5 n² - 7 n + 6) κ² / 360`. -/
theorem heatInvariantDensity₂_of_isConstantCurvatureTensor {κ : ℝ}
    (hκ : (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).IsConstantCurvatureTensor
      (CovariantDerivative.leviCivitaConnection I M) inferInstance κ) (x : M) :
    heatInvariantDensity₂ I M x =
      (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) - 1) *
        (5 * (finrank ℝ E : ℝ) ^ 2 - 7 * (finrank ℝ E : ℝ) + 6) * κ ^ 2 / 360 := by
  let nabla := CovariantDerivative.leviCivitaConnection I M
  have hcurv := hκ.curvatureTensor_eq _ _ _ _ x
  rw [heatInvariantDensity₂_def,
    nabla.quadHilbertSchmidtNormSq_riemannCurvatureTensor_of_const_curv x κ hcurv,
    nabla.hilbertSchmidtNormSq_ricciTensor_of_curvatureTensor_eq_smul_inner_sub x κ hcurv,
    nabla.scalarCurvature_eq_of_curvatureTensor_eq_smul_inner_sub x κ hcurv,
    TauCeti.finrank_tangentSpace]
  ring

end HeatInvariantDensities

section GlobalHeatInvariants

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
  [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- Zeroth global heat-trace invariant `a₀(M) = ∫_M 1 dV_M`. -/
def heatInvariant₀ : ℝ :=
  ∫ x, heatInvariantDensity₀ M x ∂riemannianVolume I M

/-- Unfolding identity for `heatInvariant₀`. -/
theorem heatInvariant₀_def :
    heatInvariant₀ I M = ∫ x, heatInvariantDensity₀ M x ∂riemannianVolume I M := (rfl)

/-- The zeroth heat invariant equals the total Riemannian volume. -/
@[simp, grind =] theorem heatInvariant₀_eq_riemannianTotalVolume :
    heatInvariant₀ I M = riemannianTotalVolume I M := by
  rw [heatInvariant₀_def, riemannianTotalVolume_def]
  simp [heatInvariantDensity₀_apply]

/-- The zeroth heat invariant is nonnegative. -/
theorem heatInvariant₀_nonneg : 0 ≤ heatInvariant₀ I M := by
  rw [heatInvariant₀_eq_riemannianTotalVolume]
  exact riemannianTotalVolume_nonneg

/-- On a nonempty compact smooth Riemannian manifold, `a₀(M) > 0`. -/
theorem heatInvariant₀_pos [Nonempty M] : 0 < heatInvariant₀ I M := by
  rw [heatInvariant₀_eq_riemannianTotalVolume]
  exact riemannianTotalVolume_pos

variable [T2Space M]

/-- First global heat-trace invariant `a₁(M) = (1 / 6) ∫_M Scal dV_M`. -/
def heatInvariant₁ : ℝ :=
  ∫ x, heatInvariantDensity₁ I M x ∂riemannianVolume I M

/-- Unfolding identity for `heatInvariant₁`. -/
theorem heatInvariant₁_def :
    heatInvariant₁ I M = ∫ x, heatInvariantDensity₁ I M x ∂riemannianVolume I M := (rfl)

/-- Second global heat-trace invariant
`a₂(M) = (1 / 360) ∫_M (2 ‖Rm‖_HS² - 2 ‖Ric‖_HS² + 5 Scal²) dV_M`. -/
def heatInvariant₂ : ℝ :=
  ∫ x, heatInvariantDensity₂ I M x ∂riemannianVolume I M

/-- Unfolding identity for `heatInvariant₂`. -/
theorem heatInvariant₂_def :
    heatInvariant₂ I M = ∫ x, heatInvariantDensity₂ I M x ∂riemannianVolume I M := (rfl)

/-- Expressing `a₁(M)` as `(∫_M Scal dV_M) / 6`. -/
theorem heatInvariant₁_eq :
    heatInvariant₁ I M =
      (∫ x, (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x
        ∂riemannianVolume I M) / 6 := by
  rw [heatInvariant₁_def]
  simp only [heatInvariantDensity₁_def, integral_div]

/-- In dimension `2`, `a₂(M) = (∫_M Scal² dV_M) / 60`. -/
theorem heatInvariant₂_eq_of_finrank_eq_two (hE : finrank ℝ E = 2) :
    heatInvariant₂ I M =
      (∫ x, ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) ^ 2
        ∂riemannianVolume I M) / 60 := by
  rw [heatInvariant₂_def]
  simp_rw [heatInvariantDensity₂_eq_of_finrank_eq_two I M hE, integral_div]

/-- In dimension `3`, `a₂(M) = (∫_M (6 ‖tracelessRicci‖_HS² + 5 Scal²) dV_M) / 360`. -/
theorem heatInvariant₂_eq_of_finrank_eq_three (hE : finrank ℝ E = 3) :
    heatInvariant₂ I M =
      (∫ x, (6 * hilbertSchmidtNormSq
              ((CovariantDerivative.leviCivitaConnection I M).tracelessRicciTensor x) +
            5 * ((CovariantDerivative.leviCivitaConnection I M).scalarCurvature x) ^ 2)
        ∂riemannianVolume I M) / 360 := by
  rw [heatInvariant₂_def]
  simp_rw [heatInvariantDensity₂_eq_of_finrank_eq_three I M hE, integral_div]

/-- Evaluation of `a₁(M)` on a compact manifold of constant sectional curvature `κ`. -/
theorem heatInvariant₁_of_isConstantCurvatureTensor {κ : ℝ}
    (hκ : (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).IsConstantCurvatureTensor
      (CovariantDerivative.leviCivitaConnection I M) inferInstance κ) :
    heatInvariant₁ I M =
      ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) - 1) * κ / 6) * riemannianTotalVolume I M := by
  rw [heatInvariant₁_def]
  simp_rw [heatInvariantDensity₁_of_isConstantCurvatureTensor I M hκ]
  rw [integral_const, smul_eq_mul, mul_comm, riemannianTotalVolume_def]

/-- Evaluation of `a₂(M)` on a compact manifold of constant sectional curvature `κ`. -/
theorem heatInvariant₂_of_isConstantCurvatureTensor {κ : ℝ}
    (hκ : (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).IsConstantCurvatureTensor
      (CovariantDerivative.leviCivitaConnection I M) inferInstance κ) :
    heatInvariant₂ I M =
      ((finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) - 1) *
        (5 * (finrank ℝ E : ℝ) ^ 2 - 7 * (finrank ℝ E : ℝ) + 6) * κ ^ 2 / 360) *
        riemannianTotalVolume I M := by
  rw [heatInvariant₂_def]
  simp_rw [heatInvariantDensity₂_of_isConstantCurvatureTensor I M hκ]
  rw [integral_const, smul_eq_mul, mul_comm, riemannianTotalVolume_def]

end GlobalHeatInvariants

section SpectralCurvatureRigidity

variable {E F H K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M X : Type*}
  [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [TopologicalSpace X] [CompactSpace X] [ChartedSpace K X] [T2Space X] [IsManifold J ∞ X]
  [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun x : X ↦ TangentSpace J x)]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

local instance : IsContinuousRiemannianBundle F (fun x : X ↦ TangentSpace J x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := J) (n := ∞) (F := F) (V := fun x : X ↦ TangentSpace J x)

/-- **Heat-invariant constant-curvature rigidity in dimension `2`**: if compact smooth Riemannian
surfaces `M` and `X` share `a₀`, `a₁`, `a₂` and `X` has constant sectional curvature `κ`, then
`M` has the same total volume and constant sectional curvature `κ`. -/
theorem isConstantCurvatureTensor_of_heatInvariants_eq_of_finrank_eq_two {κ : ℝ}
    (hE : finrank ℝ E = 2) (hF : finrank ℝ F = 2)
    (hX : (RiemannianBundle.g (E := fun x : X ↦ TangentSpace J x)).IsConstantCurvatureTensor
      (CovariantDerivative.leviCivitaConnection J X) inferInstance κ)
    (ha₀ : heatInvariant₀ I M = heatInvariant₀ J X)
    (ha₁ : heatInvariant₁ I M = heatInvariant₁ J X)
    (ha₂ : heatInvariant₂ I M = heatInvariant₂ J X) :
    riemannianTotalVolume I M = riemannianTotalVolume J X ∧
      (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).IsConstantCurvatureTensor
        (CovariantDerivative.leviCivitaConnection I M) inferInstance κ := by
  have hvol : riemannianTotalVolume I M = riemannianTotalVolume J X := by
    simpa only [heatInvariant₀_eq_riemannianTotalVolume] using ha₀
  refine ⟨hvol, ?_⟩
  let nablaM := CovariantDerivative.leviCivitaConnection I M
  let μ := riemannianVolume I M
  have hV : μ.real Set.univ = riemannianTotalVolume I M := (riemannianTotalVolume_def).symm
  have hs1 : ∫ x, nablaM.scalarCurvature x ∂μ = 2 * κ * riemannianTotalVolume I M := by
    rw [heatInvariant₁_eq, heatInvariant₁_of_isConstantCurvatureTensor J X hX, hF, ← hvol] at ha₁
    norm_num at ha₁; linarith
  have hs2 : ∫ x, (nablaM.scalarCurvature x) ^ 2 ∂μ = 4 * κ ^ 2 * riemannianTotalVolume I M := by
    rw [heatInvariant₂_eq_of_finrank_eq_two I M hE,
      heatInvariant₂_of_isConstantCurvatureTensor J X hX, hF, ← hvol] at ha₂
    norm_num at ha₂; linarith
  have hvar : ∫ x, (nablaM.scalarCurvature x - 2 * κ) ^ 2 ∂μ = 0 := by
    rw [integral_sub_const_sq nablaM.continuous_scalarCurvature (2 * κ), hs1, hs2, hV]
    ring
  have hs_eq : ∀ x : M, nablaM.scalarCurvature x = 2 * κ := by
    have hcont : Continuous (fun x ↦ (nablaM.scalarCurvature x - 2 * κ) ^ 2) :=
      (nablaM.continuous_scalarCurvature.sub continuous_const).pow 2
    have hall := (integral_eq_zero_iff_forall_eq_zero_of_continuous_nonneg (μ := μ)
      hcont fun _ ↦ sq_nonneg _).mp hvar
    exact fun x ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hall x))
  rw [Bundle.RiemannianMetric.isConstantCurvatureTensor_iff]
  intro x w u v
  have hx : finrank ℝ (TangentSpace I x) = 2 := by rw [TauCeti.finrank_tangentSpace, hE]
  rw [nablaM.curvatureTensor_eq_scalarCurvature_div_two_smul
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I) hx, hs_eq x,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- **Heat-invariant constant-curvature rigidity in dimension `3`**: if compact smooth Riemannian
`3`-manifolds `M` and `X` share `a₀`, `a₁`, `a₂` and `X` has constant sectional curvature `κ`, then
`M` has the same total volume and constant sectional curvature `κ`. -/
theorem isConstantCurvatureTensor_of_heatInvariants_eq_of_finrank_eq_three {κ : ℝ}
    (hE : finrank ℝ E = 3) (hF : finrank ℝ F = 3)
    (hX : (RiemannianBundle.g (E := fun x : X ↦ TangentSpace J x)).IsConstantCurvatureTensor
      (CovariantDerivative.leviCivitaConnection J X) inferInstance κ)
    (ha₀ : heatInvariant₀ I M = heatInvariant₀ J X)
    (ha₁ : heatInvariant₁ I M = heatInvariant₁ J X)
    (ha₂ : heatInvariant₂ I M = heatInvariant₂ J X) :
    riemannianTotalVolume I M = riemannianTotalVolume J X ∧
      (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).IsConstantCurvatureTensor
        (CovariantDerivative.leviCivitaConnection I M) inferInstance κ := by
  have hvol : riemannianTotalVolume I M = riemannianTotalVolume J X := by
    simpa only [heatInvariant₀_eq_riemannianTotalVolume] using ha₀
  refine ⟨hvol, ?_⟩
  let nablaM := CovariantDerivative.leviCivitaConnection I M
  let μ := riemannianVolume I M
  have hV : μ.real Set.univ = riemannianTotalVolume I M := (riemannianTotalVolume_def).symm
  have hs1 : ∫ x, nablaM.scalarCurvature x ∂μ = 6 * κ * riemannianTotalVolume I M := by
    rw [heatInvariant₁_eq, heatInvariant₁_of_isConstantCurvatureTensor J X hX, hF, ← hvol] at ha₁
    norm_num at ha₁; linarith
  have hs2 : ∫ x, (6 * hilbertSchmidtNormSq (nablaM.tracelessRicciTensor x) +
      5 * (nablaM.scalarCurvature x) ^ 2) ∂μ = 180 * κ ^ 2 * riemannianTotalVolume I M := by
    rw [heatInvariant₂_eq_of_finrank_eq_three I M hE,
      heatInvariant₂_of_isConstantCurvatureTensor J X hX, hF, ← hvol] at ha₂
    norm_num at ha₂; linarith
  have hcontE : Continuous (fun x ↦ hilbertSchmidtNormSq (nablaM.tracelessRicciTensor x)) :=
    nablaM.continuous_tracelessRicciTensor_hilbertSchmidtNormSq
  have hcontS : Continuous nablaM.scalarCurvature := nablaM.continuous_scalarCurvature
  have hintE : Integrable (fun x ↦ 6 * hilbertSchmidtNormSq (nablaM.tracelessRicciTensor x)) μ :=
    (continuous_const.mul hcontE).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintS2 : Integrable (fun x ↦ 5 * (nablaM.scalarCurvature x) ^ 2) μ :=
    (continuous_const.mul (hcontS.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintVar : Integrable (fun x ↦ 5 * (nablaM.scalarCurvature x - 6 * κ) ^ 2) μ :=
    (continuous_const.mul ((hcontS.sub continuous_const).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : ∫ x, (6 * hilbertSchmidtNormSq (nablaM.tracelessRicciTensor x) +
      5 * (nablaM.scalarCurvature x) ^ 2) ∂μ =
      6 * (∫ x, hilbertSchmidtNormSq (nablaM.tracelessRicciTensor x) ∂μ) +
        5 * (∫ x, (nablaM.scalarCurvature x) ^ 2 ∂μ) := by
    rw [integral_add hintE hintS2, integral_const_mul, integral_const_mul]
  have hcomb : ∫ x, (6 * hilbertSchmidtNormSq (nablaM.tracelessRicciTensor x) +
      5 * (nablaM.scalarCurvature x - 6 * κ) ^ 2) ∂μ = 0 := by
    rw [integral_add hintE hintVar, integral_const_mul, integral_const_mul,
      integral_sub_const_sq hcontS (6 * κ), hs1, hV]
    linarith
  have hcontComb : Continuous (fun x ↦ 6 * hilbertSchmidtNormSq (nablaM.tracelessRicciTensor x) +
      5 * (nablaM.scalarCurvature x - 6 * κ) ^ 2) :=
    (continuous_const.mul hcontE).add (continuous_const.mul ((hcontS.sub continuous_const).pow 2))
  have hall := (integral_eq_zero_iff_forall_eq_zero_of_continuous_nonneg (μ := μ) hcontComb
    (fun x ↦ add_nonneg (mul_nonneg (by norm_num) (hilbertSchmidtNormSq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _)))).mp hcomb
  have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I
  rw [← nablaM.hasConstantSectionalCurvature_iff_isConstantCurvatureTensor hmc ht κ,
    CovariantDerivative.hasConstantSectionalCurvature_iff]
  intro x
  have hpt := hall x
  have hE0 : hilbertSchmidtNormSq (nablaM.tracelessRicciTensor x) = 0 := by
    have h1 := hilbertSchmidtNormSq_nonneg (nablaM.tracelessRicciTensor x)
    have h2 := sq_nonneg (nablaM.scalarCurvature x - 6 * κ)
    linarith
  have hS0 : nablaM.scalarCurvature x = 6 * κ := by
    have h1 := hilbertSchmidtNormSq_nonneg (nablaM.tracelessRicciTensor x)
    have hsq : (nablaM.scalarCurvature x - 6 * κ) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hx : finrank ℝ (TangentSpace I x) = 3 := by rw [TauCeti.finrank_tangentSpace, hE]
  have hW : nablaM.weylTensor x = 0 :=
    CovariantDerivative.IsMetricCompatible.weylTensor_eq_zero_of_finrank_eq_three nablaM hmc x hx
  have heinst : nablaM.IsEinsteinAt x :=
    (CovariantDerivative.isEinsteinAt_iff nablaM x).mpr (hilbertSchmidtNormSq_eq_zero_iff.mp hE0)
  have hsec := (nablaM.hasSectionalCurvatureAt_iff_weylTensor_eq_zero_and_isEinsteinAt
    hmc ht x (by omega)).mpr ⟨hW, heinst⟩
  have hκ_eq : nablaM.scalarCurvature x /
      ((finrank ℝ (TangentSpace I x) : ℝ) * ((finrank ℝ (TangentSpace I x) : ℝ) - 1)) = κ := by
    rw [hS0, hx]; norm_num
  rwa [hκ_eq] at hsec

/-- **Unified heat-invariant constant-curvature rigidity in dimensions `2` and `3`**: if compact
smooth Riemannian manifolds `M` and `X` of equal dimension `d ∈ {2, 3}` share `a₀`, `a₁`, `a₂` and
`X` has constant sectional curvature `κ`, then `M` has the same total volume and constant sectional
curvature `κ`. -/
theorem isConstantCurvatureTensor_of_heatInvariants_eq_of_finrank_eq_two_or_three {κ : ℝ}
    (hE : finrank ℝ E = 2 ∨ finrank ℝ E = 3) (hdim : finrank ℝ E = finrank ℝ F)
    (hX : (RiemannianBundle.g (E := fun x : X ↦ TangentSpace J x)).IsConstantCurvatureTensor
      (CovariantDerivative.leviCivitaConnection J X) inferInstance κ)
    (ha₀ : heatInvariant₀ I M = heatInvariant₀ J X)
    (ha₁ : heatInvariant₁ I M = heatInvariant₁ J X)
    (ha₂ : heatInvariant₂ I M = heatInvariant₂ J X) :
    riemannianTotalVolume I M = riemannianTotalVolume J X ∧
      (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).IsConstantCurvatureTensor
        (CovariantDerivative.leviCivitaConnection I M) inferInstance κ := by
  rcases hE with h2 | h3
  · exact isConstantCurvatureTensor_of_heatInvariants_eq_of_finrank_eq_two
      h2 (hdim.symm.trans h2) hX ha₀ ha₁ ha₂
  · exact isConstantCurvatureTensor_of_heatInvariants_eq_of_finrank_eq_three
      h3 (hdim.symm.trans h3) hX ha₀ ha₁ ha₂

/-- **Spectral characterization of closed hyperbolic `2`- and `3`-manifolds via heat invariants**:
if `M` and `X` are closed smooth Riemannian manifolds of equal dimension `d ∈ {2, 3}` sharing
`a₀`, `a₁`, `a₂`, with `M` connected and `T₃` and `X` of constant sectional curvature `-1`, then
`vol(M) = vol(X)`, `M` has constant sectional curvature `-1`, and `M` is hyperbolic. -/
theorem isHyperbolic_and_volume_eq_of_heatInvariants_eq
    [T3Space M] [PreconnectedSpace M]
    (hE : finrank ℝ E = 2 ∨ finrank ℝ E = 3) (hdim : finrank ℝ E = finrank ℝ F)
    (hX : (RiemannianBundle.g (E := fun x : X ↦ TangentSpace J x)).IsConstantCurvatureTensor
      (CovariantDerivative.leviCivitaConnection J X) inferInstance (-1))
    (ha₀ : heatInvariant₀ I M = heatInvariant₀ J X)
    (ha₁ : heatInvariant₁ I M = heatInvariant₁ J X)
    (ha₂ : heatInvariant₂ I M = heatInvariant₂ J X) :
    riemannianTotalVolume I M = riemannianTotalVolume J X ∧
      (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).IsConstantCurvatureTensor
        (CovariantDerivative.leviCivitaConnection I M) inferInstance (-1) ∧
      (CovariantDerivative.leviCivitaConnection I M).HasConstantSectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I) (-1) ∧
      IsHyperbolic (I := I) (M := M) := by
  obtain ⟨hvol, hcurv⟩ :=
    isConstantCurvatureTensor_of_heatInvariants_eq_of_finrank_eq_two_or_three
      hE hdim hX ha₀ ha₁ ha₂
  let nablaM := CovariantDerivative.leviCivitaConnection I M
  have hmc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I
  have hsec : nablaM.HasConstantSectionalCurvature hmc (-1) :=
    (nablaM.hasConstantSectionalCurvature_iff_isConstantCurvatureTensor hmc ht (-1)).mpr hcurv
  have hhyp : IsHyperbolic (I := I) (M := M) := by
    rw [isHyperbolic_iff_exists_isConstantCurvatureTensor]
    let gM := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    have hg_eq : RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x) =
        gM.toRiemannianMetric := by
      have hinner : (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).inner =
          gM.toRiemannianMetric.inner := by
        funext x; ext v w
        exact (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
          (IB := I) (n := ∞) (F := E) (V := fun y : M ↦ TangentSpace I y) x v w).symm
      cases h1 : RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)
      cases h2 : gM.toRiemannianMetric
      simp only [h1, h2] at hinner
      subst hinner
      rfl
    refine ⟨gM, ?_⟩
    rw [Bundle.ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff_of_riemannianBundle_eq hg_eq]
    exact fun x w u v ↦ hcurv.curvatureTensor_eq _ _ _ _ x w u v
  exact ⟨hvol, hcurv, hsec, hhyp⟩

end SpectralCurvatureRigidity

section SphereWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- On the round unit `n`-sphere, the first heat-invariant density is `n (n - 1) / 6`. -/
@[simp] theorem heatInvariantDensity₁_sphere (p : sphere (0 : E) 1) :
    heatInvariantDensity₁ (𝓡 n) (sphere (0 : E) 1) p = n * ((n : ℝ) - 1) / 6 := by
  rw [heatInvariantDensity₁_def, scalarCurvature_sphere]

/-- On the round unit `n`-sphere, the second heat-invariant density is
`n (n - 1) (5 n² - 7 n + 6) / 360`. -/
@[simp] theorem heatInvariantDensity₂_sphere (p : sphere (0 : E) 1) :
    heatInvariantDensity₂ (𝓡 n) (sphere (0 : E) 1) p =
      (n : ℝ) * ((n : ℝ) - 1) * (5 * (n : ℝ) ^ 2 - 7 * (n : ℝ) + 6) / 360 := by
  have hκ : (RiemannianBundle.g
      (E := fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x)).IsConstantCurvatureTensor
      (CovariantDerivative.leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)) inferInstance 1 := by
    rw [Bundle.RiemannianMetric.isConstantCurvatureTensor_iff]
    intro x w u v
    rw [curvatureTensor_sphere, one_smul]
  rw [heatInvariantDensity₂_of_isConstantCurvatureTensor (𝓡 n) (sphere (0 : E) 1) hκ p,
    finrank_euclideanSpace_fin]
  ring

section CompactSphere

variable [FiniteDimensional ℝ E]
  [MeasurableSpace (sphere (0 : E) 1)] [BorelSpace (sphere (0 : E) 1)]

local instance : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡 n) (n := ∞) (F := EuclideanSpace ℝ (Fin n))
    (V := fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x)

/-- Global first heat invariant of the round unit `n`-sphere:
`a₁(Sⁿ) = (n (n - 1) / 6) vol(Sⁿ)`. -/
theorem heatInvariant₁_sphere :
    heatInvariant₁ (𝓡 n) (sphere (0 : E) 1) =
      (n * ((n : ℝ) - 1) / 6) * riemannianTotalVolume (𝓡 n) (sphere (0 : E) 1) := by
  rw [heatInvariant₁_def]
  simp_rw [heatInvariantDensity₁_sphere]
  rw [integral_const, smul_eq_mul, mul_comm, riemannianTotalVolume_def]

/-- Global second heat invariant of the round unit `n`-sphere:
`a₂(Sⁿ) = (n (n - 1) (5 n² - 7 n + 6) / 360) vol(Sⁿ)`. -/
theorem heatInvariant₂_sphere :
    heatInvariant₂ (𝓡 n) (sphere (0 : E) 1) =
      ((n : ℝ) * ((n : ℝ) - 1) * (5 * (n : ℝ) ^ 2 - 7 * (n : ℝ) + 6) / 360) *
        riemannianTotalVolume (𝓡 n) (sphere (0 : E) 1) := by
  rw [heatInvariant₂_def]
  simp_rw [heatInvariantDensity₂_sphere]
  rw [integral_const, smul_eq_mul, mul_comm, riemannianTotalVolume_def]

/-- Non-hyperbolic witness: for `n ≥ 2`, the round unit `n`-sphere does not have constant
sectional curvature `-1`, and its first heat invariant is strictly positive. -/
theorem not_isConstantCurvatureTensor_neg_one_sphere (hn : 2 ≤ n) :
    ¬ (RiemannianBundle.g
        (E := fun x : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) x)).IsConstantCurvatureTensor
        (CovariantDerivative.leviCivitaConnection (𝓡 n) (sphere (0 : E) 1)) inferInstance (-1) ∧
      0 < heatInvariant₁ (𝓡 n) (sphere (0 : E) 1) := by
  have _ : Nontrivial (sphere (0 : E) 1) := nontrivial_sphere_of_one_le (n := n) (by omega)
  have hvol : 0 < riemannianTotalVolume (𝓡 n) (sphere (0 : E) 1) := riemannianTotalVolume_pos
  have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha1_pos : 0 < heatInvariant₁ (𝓡 n) (sphere (0 : E) 1) := by
    rw [heatInvariant₁_sphere]
    exact mul_pos (div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)) hvol
  refine ⟨fun hneg ↦ ?_, ha1_pos⟩
  have ha1_neg : heatInvariant₁ (𝓡 n) (sphere (0 : E) 1) < 0 := by
    rw [heatInvariant₁_of_isConstantCurvatureTensor (𝓡 n) (sphere (0 : E) 1) hneg,
      finrank_euclideanSpace_fin]
    have hcoeff : (n : ℝ) * ((n : ℝ) - 1) * (-1 : ℝ) / 6 < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos hcoeff hvol
  linarith

end CompactSphere

end SphereWitnesses

namespace Nil

local notation "P" => ℝ × ℝ × ℝ
local notation "J" => 𝓘(ℝ, P)

/-- On Thurston's Heisenberg manifold `Nil`, the first heat-invariant density is `-1 / 12`. -/
@[simp, grind =] theorem heatInvariantDensity₁_eq (p : Nil) :
    heatInvariantDensity₁ J Nil p = -1 / 12 := by
  rw [heatInvariantDensity₁_def, scalarCurvature_eq p]; norm_num

/-- On Thurston's Heisenberg manifold `Nil`, the second heat-invariant density is `7 / 480`,
strictly exceeding the constant-curvature/Einstein floor `5 Scal² / 360 = 1 / 288` by the
positive traceless-Ricci gap `6 ‖tracelessRicci‖_HS² / 360 = 1 / 90`. -/
@[simp, grind =] theorem heatInvariantDensity₂_eq (p : Nil) :
    heatInvariantDensity₂ J Nil p = 7 / 480 := by
  rw [heatInvariantDensity₂_def, riemannCurvatureTensor_hilbertSchmidtNormSq p,
    ricciTensor_hilbertSchmidtNormSq p, scalarCurvature_eq p]
  norm_num

end Nil

end TauCeti
