module

public import PaperLib.Geometry.Contact.SasakianSphere
public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
public import PaperLib.Geometry.Riemannian.SecondFundamentalForm
public import TauCeti.Geometry.Contact.Isotropic
public import TauCeti.Geometry.Contact.Sphere
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne

import TauCeti.Geometry.Contact.Pullback
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Legendrian Submanifolds of Odd-Dimensional Round Sasakian Spheres

We develop the reusable submanifold geometry of Legendrian isometric immersions into odd-dimensional
round Sasakian unit spheres `Metric.sphere (0 : E) 1` equipped with an orthogonal linear complex
structure `J₀ : E →ₗᵢ[ℝ] E` (`∀ v, J₀ (J₀ v) = -v`). Closedness `dμ_φ = 0`, global potentials under
`b₁(M; ℝ) = 0`, phase-rotated ambient variation fields, Gauss/Ricci/isotropic curvature formulas,
and the standard totally geodesic witness `Sⁿ ↪ S²ⁿ⁺¹` live in
`PaperLib.Geometry.Contact.LegendrianSphereCurvature`.

## Main declarations
- `TauCeti.Manifold.complexStructureSymplecticForm`: compatible linear symplectic form
  `ω_{J₀}(u, v) = ⟪J₀ u, v⟫` on `E` and its bridge to `sphereSasakianStructure`.
- `TauCeti.Manifold.isLegendrianImmersion_sphereContactForm_iff`,
  `TauCeti.Manifold.pairwise_orthogonal_legendrianSphere`,
  `TauCeti.Manifold.iSup_legendrianSphere_subspaces_eq_top`,
  `TauCeti.Manifold.inner_eq_legendrianSphere_parseval`: characterization of Legendrian immersions
  into `S²ⁿ⁺¹` and four-way orthogonal decomposition of `E`.
- `TauCeti.Manifold.manifoldSecondFundamentalForm_self_eq_immersionSecondFundamentalFormDiag`,
  `TauCeti.Manifold.secondFundamentalFormNormSq`,
  `TauCeti.Manifold.immersionMeanCurvature_eq_sum_secondFundamentalForm`: second fundamental form
  squared norm and basis-independent trace formula for mean curvature.
- `TauCeti.Manifold.mvfderiv_mvfderiv_coe_sphere_comp_eq`: flat-ambient Gauss–Weingarten formula for
  isometric immersions into a unit sphere `Sᵐ ⊂ E`.
- `TauCeti.Manifold.inner_secondFundamentalForm_reeb_eq_zero`,
  `TauCeti.Manifold.legendrianCubicForm`,
  `TauCeti.Manifold.legendrianCubicForm_domDomCongr`,
  `TauCeti.Manifold.legendrianMeanCurvatureForm`,
  `TauCeti.Manifold.legendrianCubicFormNormSq_eq_secondFundamentalFormNormSq`,
  `TauCeti.Manifold.legendrianMeanCurvatureFormNormSq_eq_norm_sq_immersionMeanCurvature`:
  Reeb orthogonality, fully `S₃`-symmetric cubic form `σ_φ`, smooth mean-curvature `1`-form `μ_φ`,
  and norm identities `|σ_φ|² = |B_φ|²`, `|μ_φ|² = ‖H_φ‖²`.
-/

public section

open Bundle CovariantDerivative Function Manifold Metric Module Set VectorField
open PaperLib.Geometry.MinimalSurface
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Symplectic–Sasakian Bridge and Ambient Orthogonal Decomposition -/

section SymplecticSasakianBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v)

include hJ in
/-- Skew-adjointness of an orthogonal complex structure: `⟪J₀ u, v⟫ = -⟪u, J₀ v⟫`. -/
theorem inner_complexStructure_left (u v : E) : inner ℝ (J₀ u) v = -inner ℝ u (J₀ v) := by
  have h := J₀.inner_map_map (J₀ u) v; rw [hJ u, inner_neg_left] at h; linarith

include hJ in
/-- Orthogonality of `J₀ v` to `v`: `⟪J₀ v, v⟫ = 0`. -/
theorem inner_complexStructure_self (v : E) : inner ℝ (J₀ v) v = 0 := by
  have h := inner_complexStructure_left J₀ hJ v v; rw [real_inner_comm] at h ⊢; linarith

/-- The compatible linear symplectic form `ω_{J₀}(u, v) = ⟪J₀ u, v⟫` on `E`. -/
def complexStructureSymplecticForm : TauCeti.SymplecticForm E where
  toBilinForm :=
    { toFun u :=
        { toFun v := inner ℝ (J₀ u) v
          map_add' := inner_add_right _
          map_smul' c v := by simp [inner_smul_right] }
      map_add' u₁ u₂ := by ext v; simp [map_add, inner_add_left]
      map_smul' c u := by ext v; simp [inner_smul_left] }
  isAlt v := inner_complexStructure_self J₀ hJ v
  nondegenerate :=
    ⟨fun u hu ↦ by
        have h0 : inner ℝ (J₀ u) (J₀ u) = 0 := hu (J₀ u)
        rwa [J₀.inner_map_map, inner_self_eq_zero] at h0,
      fun v hv ↦ by
        have h0 : inner ℝ (J₀ (-J₀ v)) v = 0 := hv (-J₀ v)
        rwa [map_neg, hJ, neg_neg, inner_self_eq_zero] at h0⟩

@[simp] theorem complexStructureSymplecticForm_apply (u v : E) :
    complexStructureSymplecticForm J₀ hJ u v = inner ℝ (J₀ u) v := by
  rw [complexStructureSymplecticForm]; rfl

section SphereBridge

variable [FiniteDimensional ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = (2 * n + 1) + 1)]

local notation "ι" => ((↑) : Metric.sphere (0 : E) 1 → E)
local notation "dι" => mvfderiv (𝓡 (2 * n + 1)) ((↑) : Metric.sphere (0 : E) 1 → E)

/-- On `S²ⁿ⁺¹ ⊂ E`, `(ω_{J₀}.sphereContactForm)_p(v) = -(1/2) (sphereSasakianStructure J₀ hJ).η`.
-/
theorem sphereContactForm_complexStructureSymplecticForm_apply
    (p : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 (2 * n + 1)) p) :
    ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).1 p ![v] =
      -(2⁻¹ : ℝ) * (sphereSasakianStructure J₀ hJ).η p v := by
  rw [TauCeti.SymplecticForm.sphereContactForm_apply, complexStructureSymplecticForm_apply,
    sphereSasakianStructure_η_apply, inner_complexStructure_left J₀ hJ (p : E) (dι p v),
    real_inner_comm (p : E)]; ring

/-- `ker α` of `(complexStructureSymplecticForm J₀ hJ).sphereContactForm` equals `ker η`. -/
theorem kerDistribution_sphereContactForm_eq_ker_sphereSasakianStructure_η
    (p : Metric.sphere (0 : E) 1) :
    ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution p =
      LinearMap.ker ((sphereSasakianStructure J₀ hJ).η p) := by
  ext v; simp only [TauCeti.SmoothForm.mem_kerDistribution, LinearMap.mem_ker]
  rw [sphereContactForm_complexStructureSymplecticForm_apply J₀ hJ p v, mul_eq_zero]; norm_num

/-- Characterization of Legendrian immersions `φ : M → S²ⁿ⁺¹` via smooth immersion, `dim M = n`,
and pointwise Reeb orthogonality `⟪J₀ (φ x), dι (dφ_x u)⟫ = 0`. -/
theorem isLegendrianImmersion_sphereContactForm_iff
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
    (φ : M → Metric.sphere (0 : E) 1) :
    TauCeti.IsLegendrianImmersion I_M
        ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ ↔
      IsImmersion I_M (𝓡 (2 * n + 1)) ∞ φ ∧ Module.finrank ℝ E_M = n ∧
        ∀ (x : M) (u : TangentSpace I_M x),
          inner ℝ (J₀ (φ x : E)) (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x u)) = 0 := by
  let α := (complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)
  have hD : TauCeti.IsContactDistribution (𝓡 (2 * n + 1)) 1 α.kerDistribution :=
    ((complexStructureSymplecticForm J₀ hJ).isContactForm_sphereContactForm
      (n := 2 * n + 1)).isContactDistribution_kerDistribution (n := 1)
  have hdim_iff : 2 * Module.finrank ℝ E_M + 1 =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))) ↔ Module.finrank ℝ E_M = n := by
    rw [finrank_euclideanSpace_fin]; omega
  have hhoriz_iff : TauCeti.IsHorizontalMap I_M α.kerDistribution φ ↔
      ∀ (x : M) (u : TangentSpace I_M x),
        inner ℝ (J₀ (φ x : E)) (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x u)) = 0 := by
    rw [TauCeti.isHorizontalMap_iff]
    refine forall_congr' fun x ↦ forall_congr' fun u ↦ ?_
    rw [TauCeti.SmoothForm.mem_kerDistribution, TauCeti.SymplecticForm.sphereContactForm_apply,
      complexStructureSymplecticForm_apply, mul_eq_zero]; norm_num
  exact ⟨fun ⟨_, himm, hhor, hdim⟩ ↦ ⟨himm, hdim_iff.mp hdim, hhoriz_iff.mp hhor⟩,
    fun ⟨himm, hdim, hhor⟩ ↦ ⟨hD, himm, hhoriz_iff.mpr hhor, hdim_iff.mpr hdim⟩⟩

section LegendrianSubspaces

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]

omit hJ in
/-- The four canonical ambient subspaces of `E` along `φ : M → S²ⁿ⁺¹` at `x`:
`d(ι ∘ φ)_x(T_x M)`, `J₀(d(ι ∘ φ)_x(T_x M))`, `ℝ ∙ (φ x)`, and `ℝ ∙ J₀ (φ x)`. -/
def legendrianSphereSubspaces (φ : M → Metric.sphere (0 : E) 1) (x : M) :
    Fin 4 → Submodule ℝ E
  | 0 => LinearMap.range ((dι (φ x)).comp (mfderiv I_M (𝓡 (2 * n + 1)) φ x)).toLinearMap
  | 1 => (LinearMap.range
      ((dι (φ x)).comp (mfderiv I_M (𝓡 (2 * n + 1)) φ x)).toLinearMap).map J₀.toLinearMap
  | 2 => ℝ ∙ (φ x : E)
  | 3 => ℝ ∙ J₀ (φ x : E)

omit [FiniteDimensional ℝ E] hJ in
@[simp] theorem legendrianSphereSubspaces_zero (φ : M → Metric.sphere (0 : E) 1) (x : M) :
    legendrianSphereSubspaces (n := n) J₀ I_M φ x 0 =
      LinearMap.range ((dι (φ x)).comp (mfderiv I_M (𝓡 (2 * n + 1)) φ x)).toLinearMap := by
  rw [legendrianSphereSubspaces]

omit [FiniteDimensional ℝ E] hJ in
@[simp] theorem legendrianSphereSubspaces_one (φ : M → Metric.sphere (0 : E) 1) (x : M) :
    legendrianSphereSubspaces (n := n) J₀ I_M φ x 1 =
      (legendrianSphereSubspaces (n := n) J₀ I_M φ x 0).map J₀.toLinearMap := by
  rw [legendrianSphereSubspaces, legendrianSphereSubspaces]

omit [FiniteDimensional ℝ E] hJ in
@[simp] theorem legendrianSphereSubspaces_two (φ : M → Metric.sphere (0 : E) 1) (x : M) :
    legendrianSphereSubspaces (n := n) J₀ I_M φ x 2 = ℝ ∙ (φ x : E) := by
  rw [legendrianSphereSubspaces]

omit [FiniteDimensional ℝ E] hJ in
@[simp] theorem legendrianSphereSubspaces_three (φ : M → Metric.sphere (0 : E) 1) (x : M) :
    legendrianSphereSubspaces (n := n) J₀ I_M φ x 3 = ℝ ∙ J₀ (φ x : E) := by
  rw [legendrianSphereSubspaces]

end LegendrianSubspaces

section LegendrianDecomposition

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M 2 M]
  {φ : M → Metric.sphere (0 : E) 1}

/-- Along a Legendrian immersion `φ : M → S²ⁿ⁺¹`, `⟪J₀ (d(ι ∘ φ)_x u), d(ι ∘ φ)_x v⟫ = 0`. -/
theorem inner_complexStructure_mfderiv_legendrian_eq_zero
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (x : M) (u v : TangentSpace I_M x) :
    inner ℝ (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x u)))
      (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x v)) = 0 := by
  let α := (complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)
  have heval : (TauCeti.SmoothForm.mpullback φ hL.isImmersion.contMDiff
      (TauCeti.mextDerivₗ (𝓡 (2 * n + 1)) 1 α)).1 x ![u, v] = 0 := by
    rw [TauCeti.SmoothForm.mpullback_mextDerivₗ_eq_zero_of_isHorizontalMap
      hL.isImmersion.contMDiff hL.isHorizontalMap]; rfl
  have hvec : (fun i : Fin 2 ↦ mfderiv I_M (𝓡 (2 * n + 1)) φ x (![u, v] i)) =
      ![mfderiv I_M (𝓡 (2 * n + 1)) φ x u, mfderiv I_M (𝓡 (2 * n + 1)) φ x v] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rwa [TauCeti.SmoothForm.mpullback_apply, TauCeti.mextDerivₗ_apply, hvec,
    TauCeti.SymplecticForm.mextDeriv_sphereContactForm_apply (n := 2 * n + 1),
    complexStructureSymplecticForm_apply] at heval

/-- **Pairwise orthogonality** of the four ambient subspaces along a Legendrian immersion. -/
theorem pairwise_orthogonal_legendrianSphere
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (x : M) : Pairwise ((· ⟂ ·) on legendrianSphereSubspaces (n := n) J₀ I_M φ x) := by
  let S := legendrianSphereSubspaces (n := n) J₀ I_M φ x
  have hhor := ((isLegendrianImmersion_sphereContactForm_iff J₀ hJ φ).mp hL).2.2 x
  have h01 : S 0 ⟂ S 1 := Submodule.isOrtho_iff_inner_eq.mpr fun _ ⟨u, hu⟩ _ ⟨_, ⟨v, hv⟩, hw⟩ ↦ by
    subst hu; subst hv; subst hw; rw [real_inner_comm]
    exact inner_complexStructure_mfderiv_legendrian_eq_zero J₀ hJ hL x v u
  have h02 : S 0 ⟂ S 2 := Submodule.isOrtho_iff_inner_eq.mpr fun _ ⟨u, hu⟩ _ hw ↦ by
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩; subst hu
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      inner_smul_right]
    rw [real_inner_comm, inner_coe_mvfderiv_subtypeVal_sphere (n := 2 * n + 1), mul_zero]
  have h03 : S 0 ⟂ S 3 := Submodule.isOrtho_iff_inner_eq.mpr fun _ ⟨u, hu⟩ _ hw ↦ by
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩; subst hu
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      inner_smul_right]; rw [real_inner_comm, hhor u, mul_zero]
  have h12 : S 1 ⟂ S 2 := Submodule.isOrtho_iff_inner_eq.mpr fun _ ⟨_, ⟨u, hu⟩, h1⟩ _ hw ↦ by
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩; subst hu; subst h1
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      LinearIsometry.coe_toLinearMap, inner_smul_right]
    rw [inner_complexStructure_left J₀ hJ, real_inner_comm, hhor u, neg_zero, mul_zero]
  have h13 : S 1 ⟂ S 3 := Submodule.isOrtho_iff_inner_eq.mpr fun _ ⟨_, ⟨u, hu⟩, h1⟩ _ hw ↦ by
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩; subst hu; subst h1
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      LinearIsometry.coe_toLinearMap, inner_smul_right, J₀.inner_map_map]
    rw [real_inner_comm, inner_coe_mvfderiv_subtypeVal_sphere (n := 2 * n + 1), mul_zero]
  have h23 : S 2 ⟂ S 3 := by
    rw [show S 2 = ℝ ∙ (φ x : E) from rfl, show S 3 = ℝ ∙ J₀ (φ x : E) from rfl,
      Submodule.isOrtho_span]
    rintro _ rfl _ rfl; rw [real_inner_comm, inner_complexStructure_self J₀ hJ]
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
    | exact h01.symm | exact h02.symm | exact h03.symm | exact h12.symm | exact h13.symm
    | exact h23.symm

/-- **Full four-way orthogonal decomposition of `E`** along a Legendrian immersion `φ : M → S²ⁿ⁺¹`.
-/
theorem iSup_legendrianSphere_subspaces_eq_top
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (x : M) : (⨆ i : Fin 4, legendrianSphereSubspaces (n := n) J₀ I_M φ x i) = ⊤ := by
  let S := legendrianSphereSubspaces (n := n) J₀ I_M φ x
  have hpair := pairwise_orthogonal_legendrianSphere J₀ hJ hL x
  obtain ⟨himm, hdimM, _⟩ := (isLegendrianImmersion_sphereContactForm_iff J₀ hJ φ).mp hL
  have hinj : Injective ((dι (φ x)).comp (mfderiv I_M (𝓡 (2 * n + 1)) φ x)).toLinearMap :=
    fun u v huv ↦ himm.mfderiv_injective (by simp) x
      (injective_mvfderiv_subtypeVal_sphere (n := 2 * n + 1) (φ x) huv)
  have hd0 : Module.finrank ℝ (S 0) = n := by
    rw [(LinearEquiv.ofEq _ _ (legendrianSphereSubspaces_zero J₀ I_M φ x)).finrank_eq,
      LinearMap.finrank_range_of_inj hinj, TauCeti.finrank_tangentSpace, hdimM]
  have hd1 : Module.finrank ℝ (S 1) = n := by
    have hS1 : S 1 = LinearMap.range
        (J₀.toLinearMap.comp ((dι (φ x)).comp (mfderiv I_M (𝓡 (2 * n + 1)) φ x)).toLinearMap) := by
      dsimp only [S]
      rw [legendrianSphereSubspaces_one, legendrianSphereSubspaces_zero, ← LinearMap.range_comp]
    rw [(LinearEquiv.ofEq _ _ hS1).finrank_eq,
      LinearMap.finrank_range_of_inj (fun u v huv ↦ hinj (J₀.injective huv)),
      TauCeti.finrank_tangentSpace, hdimM]
  have hp_ne : (φ x : E) ≠ 0 := fun h0 ↦ by simpa [h0] using norm_eq_of_mem_sphere (φ x)
  have hd2 : Module.finrank ℝ (S 2) = 1 :=
    (LinearEquiv.ofEq _ _ (legendrianSphereSubspaces_two J₀ I_M φ x)).finrank_eq.trans
      (finrank_span_singleton hp_ne)
  have hd3 : Module.finrank ℝ (S 3) = 1 :=
    (LinearEquiv.ofEq _ _ (legendrianSphereSubspaces_three J₀ I_M φ x)).finrank_eq.trans
      (finrank_span_singleton fun h0 ↦ hp_ne (J₀.injective (by simpa using h0)))
  have hsup {U V : Submodule ℝ E} (hUV : U ⟂ V) :
      Module.finrank ℝ (U ⊔ V : Submodule ℝ E) = Module.finrank ℝ U + Module.finrank ℝ V := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hUV.disjoint.eq_bot, finrank_bot] at h; omega
  have heq : (⨆ i : Fin 4, S i) = S 0 ⊔ S 1 ⊔ S 2 ⊔ S 3 :=
    le_antisymm (iSup_le fun i ↦ by fin_cases i <;> simp [le_sup_of_le_left])
      (sup_le (sup_le (sup_le (le_iSup S 0) (le_iSup S 1)) (le_iSup S 2)) (le_iSup S 3))
  apply Submodule.eq_top_of_finrank_eq
  rw [heq, hsup (Submodule.isOrtho_sup_left.mpr
      ⟨Submodule.isOrtho_sup_left.mpr ⟨hpair (by decide), hpair (by decide)⟩, hpair (by decide)⟩),
    hsup (Submodule.isOrtho_sup_left.mpr ⟨hpair (by decide), hpair (by decide)⟩),
    hsup (hpair (by decide)), hd0, hd1, hd2, hd3,
    Fact.out (p := Module.finrank ℝ E = (2 * n + 1) + 1)]; omega

/-- Parseval expansion of `⟪v, w⟫` in `E` along an orthonormal basis `b` of `T_x M`. -/
theorem inner_eq_legendrianSphere_parseval
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)
    {ι_B : Type*} [Fintype ι_B] (x : M) (b : OrthonormalBasis ι_B ℝ (TangentSpace I_M x))
    (v w : E) :
    inner ℝ v w =
      (∑ i, inner ℝ v (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b i))) *
          inner ℝ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b i))) w) +
      (∑ i, inner ℝ v (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b i)))) *
          inner ℝ (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b i)))) w) +
      inner ℝ v (φ x : E) * inner ℝ (φ x : E) w +
      inner ℝ v (J₀ (φ x : E)) * inner ℝ (J₀ (φ x : E)) w := by
  classical
  let f : ι_B ⊕ ι_B ⊕ Fin 2 → E
    | .inl i => dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b i))
    | .inr (.inl i) => J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b i)))
    | .inr (.inr 0) => (φ x : E)
    | .inr (.inr 1) => J₀ (φ x : E)
  have hpair := pairwise_orthogonal_legendrianSphere J₀ hJ hL x
  have hmem0 (i) : f (.inl i) ∈ legendrianSphereSubspaces (n := n) J₀ I_M φ x 0 := ⟨b i, rfl⟩
  have hmem1 (i) : f (.inr (.inl i)) ∈ legendrianSphereSubspaces (n := n) J₀ I_M φ x 1 :=
    ⟨f (.inl i), ⟨b i, rfl⟩, rfl⟩
  have hmem2 : f (.inr (.inr 0)) ∈ legendrianSphereSubspaces (n := n) J₀ I_M φ x 2 :=
    Submodule.mem_span_singleton_self _
  have hmem3 : f (.inr (.inr 1)) ∈ legendrianSphereSubspaces (n := n) J₀ I_M φ x 3 :=
    Submodule.mem_span_singleton_self _
  have horth : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun k₁ k₂ ↦ by
    have hortho {a b : Fin 4} (hab : a ≠ b) {u v : E}
        (hu : u ∈ legendrianSphereSubspaces (n := n) J₀ I_M φ x a)
        (hv : v ∈ legendrianSphereSubspaces (n := n) J₀ I_M φ x b) : inner ℝ u v = 0 :=
      Submodule.isOrtho_iff_inner_eq.mp (hpair hab) u hu v hv
    rcases k₁ with i | (i | i) <;> rcases k₂ with j | (j | j)
    · simp only [f, Sum.inl.injEq, ← inner_tangentSpace_sphere (n := 2 * n + 1), hiso.inner_mfderiv]
      exact orthonormal_iff_ite.mp b.orthonormal i j
    · simp [hortho (by decide) (hmem0 i) (hmem1 j)]
    · fin_cases j
      · simp [hortho (by decide) (hmem0 i) hmem2]
      · simp [hortho (by decide) (hmem0 i) hmem3]
    · simp [hortho (by decide) (hmem1 i) (hmem0 j)]
    · simp only [f, Sum.inr.injEq, Sum.inl.injEq, J₀.inner_map_map,
        ← inner_tangentSpace_sphere (n := 2 * n + 1), hiso.inner_mfderiv]
      exact orthonormal_iff_ite.mp b.orthonormal i j
    · fin_cases j
      · simp [hortho (by decide) (hmem1 i) hmem2]
      · simp [hortho (by decide) (hmem1 i) hmem3]
    · fin_cases i
      · simp [hortho (by decide) hmem2 (hmem0 j)]
      · simp [hortho (by decide) hmem3 (hmem0 j)]
    · fin_cases i
      · simp [hortho (by decide) hmem2 (hmem1 j)]
      · simp [hortho (by decide) hmem3 (hmem1 j)]
    · fin_cases i <;> fin_cases j <;>
        simp [f, norm_eq_of_mem_sphere, hortho (by decide) hmem2 hmem3,
          hortho (by decide) hmem3 hmem2]
  have hcard : Fintype.card (ι_B ⊕ ι_B ⊕ Fin 2) = Module.finrank ℝ E := by
    have hb_card : Fintype.card ι_B = n := by
      rw [← Module.finrank_eq_card_basis b.toBasis, TauCeti.finrank_tangentSpace,
        ((isLegendrianImmersion_sphereContactForm_iff J₀ hJ φ).mp hL).2.1]
    simp only [Fintype.card_sum, Fintype.card_fin, hb_card,
      Fact.out (p := Module.finrank ℝ E = (2 * n + 1) + 1)]; omega
  let B : OrthonormalBasis (ι_B ⊕ ι_B ⊕ Fin 2) ℝ E := OrthonormalBasis.mk horth <|
    le_of_eq (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card horth.linearIndependent).trans hcard)).symm
  have hparseval : inner ℝ v w = ∑ k, inner ℝ v (B k) * inner ℝ (B k) w := by
    conv_lhs => rw [← B.sum_repr' v]
    simp only [sum_inner, real_inner_smul_left, real_inner_comm (B _) v]
  rw [hparseval]; simp only [B, OrthonormalBasis.coe_mk, Fintype.sum_sum_type, Fin.sum_univ_two]
  dsimp only [f]; ring

end LegendrianDecomposition

end SphereBridge

end SymplecticSasakianBridge

/-! ### 2. Second Fundamental Form Norm, Cubic Form `σ_φ`, and Mean-Curvature One-Form `μ_φ` -/

section SecondFundamentalFormTrace

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y)]

/-- On the diagonal `u = v`, `manifoldSecondFundamentalForm` agrees with
`immersionSecondFundamentalFormDiag`. -/
theorem manifoldSecondFundamentalForm_self_eq_immersionSecondFundamentalFormDiag
    [I_M.Boundaryless] [T2Space M] {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    (u : TangentSpace I_M x) :
    manifoldSecondFundamentalForm I_M I_N φ x u u =
      immersionSecondFundamentalFormDiag I_M I_N φ x u :=
  (manifoldSecondFundamentalForm_self_eq_starProjection_acceleration hφ u).trans
    (immersionSecondFundamentalFormDiag_def I_M I_N φ x u).symm

/-- The **Hilbert–Schmidt squared norm** `|B_φ|²(x)` of `manifoldSecondFundamentalForm`. -/
def secondFundamentalFormNormSq (φ : M → N) (x : M) : ℝ :=
  let e := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  ∑ i, ∑ j, ‖manifoldSecondFundamentalForm I_M I_N φ x (e i) (e j)‖ ^ 2

theorem secondFundamentalFormNormSq_def (φ : M → N) (x : M) :
    secondFundamentalFormNormSq I_M I_N φ x =
      ∑ i, ∑ j, ‖manifoldSecondFundamentalForm I_M I_N φ x
        (stdOrthonormalBasis ℝ (TangentSpace I_M x) i)
        (stdOrthonormalBasis ℝ (TangentSpace I_M x) j)‖ ^ 2 := by
  rw [secondFundamentalFormNormSq]

private theorem sum_norm_sq_bilin_orthonormalBasis [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x) (u : TangentSpace I_M x)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ (TangentSpace I_M x))
    (b₂ : OrthonormalBasis ι₂ ℝ (TangentSpace I_M x)) :
    ∑ j, ‖manifoldSecondFundamentalForm I_M I_N φ x u (b₁ j)‖ ^ 2 =
      ∑ k, ‖manifoldSecondFundamentalForm I_M I_N φ x u (b₂ k)‖ ^ 2 := by
  let B := manifoldSecondFundamentalFormBilin I_M I_N hφ
  have : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
    VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  let F := stdOrthonormalBasis ℝ (TangentSpace I_N (φ x))
  have h1 : ∑ j, ‖manifoldSecondFundamentalForm I_M I_N φ x u (b₁ j)‖ ^ 2 =
      ∑ m, ∑ j, (inner ℝ (F m) (B u (b₁ j))) ^ 2 :=
    (Finset.sum_congr rfl fun j _ ↦ by
      rw [← manifoldSecondFundamentalFormBilin_apply hφ, ← F.sum_sq_inner_right (B u (b₁ j))]).trans
      Finset.sum_comm
  have h2 : ∑ k, ‖manifoldSecondFundamentalForm I_M I_N φ x u (b₂ k)‖ ^ 2 =
      ∑ m, ∑ k, (inner ℝ (F m) (B u (b₂ k))) ^ 2 :=
    (Finset.sum_congr rfl fun k _ ↦ by
      rw [← manifoldSecondFundamentalFormBilin_apply hφ, ← F.sum_sq_inner_right (B u (b₂ k))]).trans
      Finset.sum_comm
  rw [h1, h2]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let L : TangentSpace I_M x →ₗ[ℝ] ℝ := (innerSL ℝ (F m)).toLinearMap.comp (B u)
  have hL (v : TangentSpace I_M x) : inner ℝ (F m) (B u v) =
      inner ℝ (Riemannian.Tensor.rieszDual (I := I_M) x L.toContinuousLinearMap) v :=
    (Riemannian.Tensor.inner_rieszDual L.toContinuousLinearMap v).symm
  simp_rw [hL, b₁.sum_sq_inner_left, b₂.sum_sq_inner_left]

/-- Basis independence of `secondFundamentalFormNormSq` over any orthonormal basis `b` of `T_x M`.
-/
theorem secondFundamentalFormNormSq_eq_sum_orthonormalBasis [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    {ι_B : Type*} [Fintype ι_B] (b : OrthonormalBasis ι_B ℝ (TangentSpace I_M x)) :
    secondFundamentalFormNormSq I_M I_N φ x =
      ∑ i, ∑ j, ‖manifoldSecondFundamentalForm I_M I_N φ x (b i) (b j)‖ ^ 2 := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  rw [secondFundamentalFormNormSq_def]
  refine (Finset.sum_congr rfl fun i _ ↦ sum_norm_sq_bilin_orthonormalBasis I_M I_N hφ (e i) e b
    ).trans <| (Finset.sum_comm.trans <| Finset.sum_congr rfl fun k _ ↦ ?_)
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [manifoldSecondFundamentalForm_symm hφ]).trans
    (sum_norm_sq_bilin_orthonormalBasis I_M I_N hφ (b k) e b)

/-- Basis-independent trace formula: `immersionMeanCurvature` equals `∑ i, II_φ(b i, b i)`. -/
theorem immersionMeanCurvature_eq_sum_secondFundamentalForm [I_M.Boundaryless] [T2Space M]
    {φ : M → N} {x : M} (hφ : ContMDiffAt I_M I_N 2 φ x)
    {ι_B : Type*} [Fintype ι_B] (b : OrthonormalBasis ι_B ℝ (TangentSpace I_M x)) :
    immersionMeanCurvature I_M I_N φ x =
      ∑ i, manifoldSecondFundamentalForm I_M I_N φ x (b i) (b i) := by
  classical
  let B := manifoldSecondFundamentalFormBilin I_M I_N hφ
  let e := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  rw [immersionMeanCurvature_def, show ∑ i, immersionSecondFundamentalFormDiag I_M I_N φ x (e i) =
    ∑ i, B (e i) (e i) from Finset.sum_congr rfl fun i _ ↦
      (manifoldSecondFundamentalFormBilin_apply hφ _ _) ▸
        (manifoldSecondFundamentalForm_self_eq_immersionSecondFundamentalFormDiag
          I_M I_N hφ _).symm]
  refine ext_inner_left ℝ fun w ↦ ?_; rw [inner_sum, inner_sum]
  have hexp : ∑ i, inner ℝ w (B (e i) (e i)) =
      ∑ k, ∑ l, (∑ i, inner ℝ (b k) (e i) * inner ℝ (e i) (b l)) * inner ℝ w (B (b k) (b l)) := by
    calc ∑ i, inner ℝ w (B (e i) (e i))
      _ = ∑ i, ∑ k, ∑ l, inner ℝ (b k) (e i) * inner ℝ (b l) (e i) *
            inner ℝ w (B (b k) (b l)) := Finset.sum_congr rfl fun i _ ↦ by
          conv_lhs => rw [← b.sum_repr' (e i)]
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, inner_sum,
            inner_smul_right, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b l) (e i)]
  rw [hexp]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hparseval (l : ι_B) :
      ∑ i, inner ℝ (b k) (e i) * inner ℝ (e i) (b l) = if k = l then 1 else 0 := by
    rw [show ∑ i, inner ℝ (b k) (e i) * inner ℝ (e i) (b l) = inner ℝ (b k) (b l) by
      conv_rhs => rw [← e.sum_repr' (b k)]
      simp only [sum_inner, real_inner_smul_left, real_inner_comm (e _) (b k)],
      orthonormal_iff_ite.mp b.orthonormal k l]
  simp [hparseval, B, manifoldSecondFundamentalFormBilin_apply hφ]

end SecondFundamentalFormTrace

section SphereGaussWeingarten

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [I_M.Boundaryless] [T2Space M]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]

local notation "ι" => ((↑) : Metric.sphere (0 : E) 1 → E)

omit [FiniteDimensional ℝ E_M] [I_M.Boundaryless] [T2Space M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] in
/-- Chain rule for `ι ∘ φ : M → E` where `ι : Sᵐ → E` is the sphere inclusion. -/
theorem mvfderiv_coe_sphere_comp_apply {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    {φ : M → Metric.sphere (0 : E) 1} {y : M}
    (hφ : MDifferentiableAt I_M (𝓡 m) φ y) (w : TangentSpace I_M y) :
    mvfderiv I_M (ι ∘ φ) y w = mvfderiv (𝓡 m) ι (φ y) (mfderiv I_M (𝓡 m) φ y w) :=
  mvfderiv_comp_apply y ((contMDiff_coe_sphere (m := 1) (φ y)).mdifferentiableAt one_ne_zero) hφ w

/-- **Flat-ambient Gauss–Weingarten formula** for an isometric immersion `φ : M → Sᵐ ⊂ E`:
`D_u (d(ι ∘ φ) V) = dι (dφ (∇^M_u V)) + dι (II_φ(u, V x)) - ⟪u, V x⟫ φ x`. -/
theorem mvfderiv_mvfderiv_coe_sphere_comp_eq {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    {φ : M → Metric.sphere (0 : E) 1} (hiso : IsIsometricImmersion I_M (𝓡 m) ∞ φ)
    {V : Π y : M, TangentSpace I_M y} {x : M} (hV : MDiffAt (T% V) x)
    (u : TangentSpace I_M x) :
    mvfderiv I_M (fun y ↦ mvfderiv I_M (ι ∘ φ) y (V y)) x u =
      mvfderiv (𝓡 m) ι (φ x) (mfderiv I_M (𝓡 m) φ x (leviCivitaConnection I_M M V x u)) +
        mvfderiv (𝓡 m) ι (φ x) (manifoldSecondFundamentalForm I_M (𝓡 m) φ x u (V x)) -
        inner ℝ u (V x) • (φ x : E) := by
  have : IsManifold I_M (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let ψ : M → E := ι ∘ φ
  have hφ2 : IsIsometricImmersion I_M (𝓡 m) 2 φ := hiso.of_le (by simp)
  have hψ_cmd : ContMDiff I_M 𝓘(ℝ, E) ∞ ψ := contMDiff_coe_sphere.comp hiso.contMDiff
  have hψ_at : ContMDiffAt I_M 𝓘(ℝ, E) 2 ψ x := (hψ_cmd.of_le (by simp)).contMDiffAt
  have hψ_d (y : M) (w : TangentSpace I_M y) :=
    mvfderiv_coe_sphere_comp_apply (hiso.mdifferentiableAt (by simp) y) w
  set γ := maximalGeodesic I_M M x u
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic x u
  have hs_nhds : geodesicInterval I_M M x u ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I_M γ 0 :=
    (hgeo.hasMFDerivAt_zero hs_nhds).mdifferentiableAt
  have hγ0 : γ 0 = x := maximalGeodesic_zero x u
  have hu_heq : HEq (curveVelocity I_M γ 0) u := by
    rw [← curveVelocityWithin_of_mem_nhds hs_nhds]; exact hgeo.velocity_heq
  have hV0 : MDiffAt (T% V) (γ 0) := by convert hV using 1
  have hφ0 : ContMDiffAt I_M (𝓡 m) 2 φ (γ 0) := hφ2.contMDiff.contMDiffAt
  have hψ0 : ContMDiffAt I_M 𝓘(ℝ, E) 2 ψ (γ 0) := (hψ_cmd.of_le (by simp)).contMDiffAt
  have hinner_S0 (z : TangentSpace (𝓡 m) (φ (γ 0))) :
      inner ℝ (ambientCovDerivAlong I_M (𝓡 m) φ V (γ 0) (curveVelocity I_M γ 0)) z =
      inner ℝ (mvfderiv I_M (fun y ↦ mvfderiv I_M ψ y (V y)) (γ 0) (curveVelocity I_M γ 0))
        (mvfderiv (𝓡 m) ι (φ (γ 0)) z) := by
    rw [← alongCurve_mfderiv_comp_eq_ambientCovDerivAlong hφ0 hV0 hγ_diff]
    exact (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 m)).inner_alongCurve_eq_inner
      (contMDiff_coe_sphere (m := 2) (φ (γ 0))) inner_tangentSpace_sphere
      ((hiso.mdifferentiableAt (by simp) (γ 0)).comp 0 hγ_diff)
      (hφ0.differentiableAt_sectionCoord_mfderiv le_rfl hγ_diff
        (differentiableAt_sectionCoord γ _ (hV0.comp 0 hγ_diff)
          (FiberBundle.mem_baseSet_trivializationAt E_M (TangentSpace I_M) (γ 0))))
      ((hasDerivAt_comp_curve (TauCeti.mdifferentiableAt_mvfderiv_apply hψ0 (by simp) hV0)
        (hasMFDerivAt_curveVelocity hγ_diff)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ (hψ_d (γ r) (V (γ r))).symm)) z
  have hinner_S (z : TangentSpace (𝓡 m) (φ x)) :
      inner ℝ (ambientCovDerivAlong I_M (𝓡 m) φ V x u) z =
        inner ℝ (mvfderiv I_M (fun y ↦ mvfderiv I_M ψ y (V y)) x u)
          (mvfderiv (𝓡 m) ι (φ x) z) := by
    have hcast : ∀ (y : M) (_ : y = x) (v : TangentSpace I_M y) (_ : HEq v u)
        (_ : ∀ w : TangentSpace (𝓡 m) (φ y),
          inner ℝ (ambientCovDerivAlong I_M (𝓡 m) φ V y v) w =
            inner ℝ (mvfderiv I_M (fun q ↦ mvfderiv I_M ψ q (V q)) y v)
              (mvfderiv (𝓡 m) ι (φ y) w)),
        inner ℝ (ambientCovDerivAlong I_M (𝓡 m) φ V x u) z =
          inner ℝ (mvfderiv I_M (fun q ↦ mvfderiv I_M ψ q (V q)) x u)
            (mvfderiv (𝓡 m) ι (φ x) z) := by
      rintro y rfl v hv hz; rcases heq_iff_eq.mp hv with rfl; exact hz z
    exact hcast (γ 0) hγ0 (curveVelocity I_M γ 0) hu_heq hinner_S0
  have hinner_rad :
      inner ℝ (mvfderiv I_M (fun y ↦ mvfderiv I_M (ι ∘ φ) y (V y)) x u) (φ x : E) =
        -inner ℝ u (V x) := by
    have hzero_fn : (fun y ↦ inner ℝ (mvfderiv I_M ψ y (V y)) (ψ y)) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by rw [hψ_d, real_inner_comm]; exact inner_coe_mvfderiv_subtypeVal_sphere _ _
    have hd := TauCeti.mvfderiv_inner_apply (𝕜 := ℝ)
      (TauCeti.mdifferentiableAt_mvfderiv_apply hψ_at (by simp) hV)
      (hψ_at.mdifferentiableAt (by simp)) u
    rw [hzero_fn, mvfderiv_const, zero_apply] at hd; dsimp only [ψ, Function.comp_apply] at hd
    have hcomm : inner ℝ (mvfderiv I_M ψ x (V x)) (mvfderiv I_M ψ x u) = inner ℝ u (V x) := by
      rw [hψ_d, hψ_d, ← inner_tangentSpace_sphere, hiso.inner_mfderiv, real_inner_comm]
    linarith [hd, hcomm]
  refine ext_inner_right ℝ fun a ↦ ?_
  rw [show a = mvfderiv (𝓡 m) ι (φ x) (mgradient (𝓡 m) (fun q : Metric.sphere (0 : E) 1 ↦
      inner ℝ a (q : E)) (φ x)) + inner ℝ a (φ x : E) • (φ x : E) by
      rw [TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere, sub_add_cancel],
    inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  refine congrArg₂ (· + ·) ?_ (congrArg _ ?_)
  · rw [← hinner_S _, ambientCovDerivAlong_eq_mfderiv_add_secondFundamentalForm hφ2 hV u]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
      inner_coe_mvfderiv_subtypeVal_sphere, ← inner_tangentSpace_sphere]; ring
  · have hp1 : inner ℝ (φ x : E) (φ x : E) = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    have htan0 (w : TangentSpace (𝓡 m) (φ x)) :
        inner ℝ (mvfderiv (𝓡 m) ι (φ x) w) (φ x : E) = 0 := by
      rw [real_inner_comm]; exact inner_coe_mvfderiv_subtypeVal_sphere (φ x) w
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hp1, hinner_rad, htan0]; ring

end SphereGaussWeingarten

section LegendrianSecondFundamentalForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = (2 * n + 1) + 1)]
  (J₀ : E →ₗᵢ[ℝ] E) (hJ : ∀ v, J₀ (J₀ v) = -v)
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [I_M.Boundaryless] [T2Space M]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]

local notation "ι" => ((↑) : Metric.sphere (0 : E) 1 → E)
local notation "dι" => mvfderiv (𝓡 (2 * n + 1)) ((↑) : Metric.sphere (0 : E) 1 → E)
local notation "II" => manifoldSecondFundamentalForm I_M (𝓡 (2 * n + 1))

/-- **Reeb orthogonality**: for a Legendrian isometric immersion `φ : M → S²ⁿ⁺¹`,
`⟪dι (II_φ(u, v)), J₀ (φ x)⟫ = 0`. -/
theorem inner_secondFundamentalForm_reeb_eq_zero {φ : M → Metric.sphere (0 : E) 1}
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)
    (x : M) (u v : TangentSpace I_M x) :
    inner ℝ (dι (φ x) (II φ x u v)) (J₀ (φ x : E)) = 0 := by
  have : IsManifold I_M (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let ψ : M → E := ι ∘ φ
  have hψ_cmd : ContMDiff I_M 𝓘(ℝ, E) ∞ ψ := contMDiff_coe_sphere.comp hiso.contMDiff
  have hψ_at : ContMDiffAt I_M 𝓘(ℝ, E) 2 ψ x := (hψ_cmd.of_le (by simp)).contMDiffAt
  have hψ_d (y : M) (w : TangentSpace I_M y) :=
    mvfderiv_coe_sphere_comp_apply (hiso.mdifferentiableAt (by simp) y) w
  have hhor := ((isLegendrianImmersion_sphereContactForm_iff J₀ hJ φ).mp hL).2.2
  let V := FiberBundle.extend E_M v
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I_M E_M v
  have hVx : V x = v := FiberBundle.extend_apply_self E_M v
  have hzero_fn : (fun y ↦ inner ℝ (mvfderiv I_M ψ y (V y)) (J₀ (ψ y))) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ by rw [hψ_d, real_inner_comm]; exact hhor y (V y)
  have hJψ_md : MDiffAt (fun y ↦ J₀ (ψ y)) x :=
    (J₀.toContinuousLinearMap.contDiff.contMDiff.comp hψ_cmd x).mdifferentiableAt (by simp)
  have hd := TauCeti.mvfderiv_inner_apply (𝕜 := ℝ)
    (TauCeti.mdifferentiableAt_mvfderiv_apply hψ_at (by simp) hV) hJψ_md u
  have hJψ_d : mvfderiv I_M (fun y ↦ J₀ (ψ y)) x u = J₀ (mvfderiv I_M ψ x u) :=
    J₀.toContinuousLinearMap.mvfderiv_comp_apply ((hψ_cmd x).mdifferentiableAt (by simp)) u
  rw [hzero_fn, mvfderiv_const, zero_apply, hJψ_d,
    mvfderiv_mvfderiv_coe_sphere_comp_eq hiso hV u, hVx, hψ_d, hψ_d] at hd
  dsimp only [ψ, Function.comp_apply] at hd
  have h1 : inner ℝ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x
      (leviCivitaConnection I_M M V x u))) (J₀ (φ x : E)) = 0 := by
    rw [real_inner_comm]; exact hhor x _
  have h2 : inner ℝ (φ x : E) (J₀ (φ x : E)) = 0 := by
    rw [real_inner_comm]; exact inner_complexStructure_self J₀ hJ (φ x : E)
  have h3 : inner ℝ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x v))
      (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x u))) = 0 := by
    rw [real_inner_comm]; exact inner_complexStructure_mfderiv_legendrian_eq_zero J₀ hJ hL x u v
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, h1, h2, h3] at hd; linarith

omit [FiniteDimensional ℝ E_M] [I_M.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)] in
/-- Parseval expansion for a normal vector `ν₁ ⊥ dφ(T_x M)` that is also Reeb-orthogonal:
`⟪ν₁, ν₂⟫ = ∑ k, ⟪dι ν₁, J₀ d(ι ∘ φ)(b k)⟫ ⟪dι ν₂, J₀ d(ι ∘ φ)(b k)⟫`. -/
theorem inner_normal_reebOrtho_eq_sum {φ : M → Metric.sphere (0 : E) 1}
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)
    {ι_B : Type*} [Fintype ι_B] (x : M) (b : OrthonormalBasis ι_B ℝ (TangentSpace I_M x))
    {ν₁ ν₂ : TangentSpace (𝓡 (2 * n + 1)) (φ x)}
    (hν₁ : ν₁ ∈ (LinearMap.range (mfderiv I_M (𝓡 (2 * n + 1)) φ x).toLinearMap)ᗮ)
    (hν₁_reeb : inner ℝ (dι (φ x) ν₁) (J₀ (φ x : E)) = 0) :
    inner ℝ ν₁ ν₂ =
      ∑ k, inner ℝ (dι (φ x) ν₁) (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b k)))) *
        inner ℝ (dι (φ x) ν₂) (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b k)))) := by
  rw [inner_tangentSpace_sphere (n := 2 * n + 1),
    inner_eq_legendrianSphere_parseval J₀ hJ hL hiso x b (dι (φ x) ν₁) (dι (φ x) ν₂)]
  have htan (k : ι_B) : inner ℝ (dι (φ x) ν₁) (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (b k))) =
      0 := by
    rw [← inner_tangentSpace_sphere (n := 2 * n + 1), real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ (b k)) hν₁
  have hrad : inner ℝ (dι (φ x) ν₁) (φ x : E) = 0 := by
    rw [real_inner_comm]; exact inner_coe_mvfderiv_subtypeVal_sphere (n := 2 * n + 1) (φ x) ν₁
  simp only [htan, zero_mul, Finset.sum_const_zero, zero_add, hrad, hν₁_reeb, add_zero]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (J₀ _) (dι (φ x) ν₂)]

omit [FiniteDimensional ℝ E] hJ in
variable (I_M) in
/-- **The Legendrian symmetric cubic form** `σ_φ(X, Y, Z) = ⟪dι (II_φ(X, Y)), J₀ (d(ι ∘ φ) Z)⟫`
of a map `φ : M → S²ⁿ⁺¹` at `x : M`, totalized to `0` if `φ` is not `C²` at `x`. -/
def legendrianCubicForm (φ : M → Metric.sphere (0 : E) 1) (x : M) :
    (Fin 3 → TangentSpace I_M x) →ₘₗ[ℝ] ℝ :=
  @dite _ (ContMDiffAt I_M (𝓡 (2 * n + 1)) 2 φ x) (Classical.propDecidable _)
    (fun hφ ↦
      let B := manifoldSecondFundamentalFormBilin I_M (𝓡 (2 * n + 1)) hφ
      let D : TangentSpace (𝓡 (2 * n + 1)) (φ x) →ₗ[ℝ] E := (dι (φ x)).toLinearMap
      let L : TangentSpace I_M x →ₗ[ℝ] E :=
        J₀.toLinearMap.comp (D.comp (mfderiv I_M (𝓡 (2 * n + 1)) φ x).toLinearMap)
      { toFun v := inner ℝ (D (B (v 0) (v 1))) (L (v 2))
        map_update_add' := fun {dec} m i a b ↦ by
          obtain rfl : dec = instDecidableEqFin 3 := Subsingleton.elim _ _
          fin_cases i <;> simp [Function.update, map_add, inner_add_left, inner_add_right]
        map_update_smul' := fun {dec} m i c a ↦ by
          obtain rfl : dec = instDecidableEqFin 3 := Subsingleton.elim _ _
          fin_cases i <;> simp [Function.update, map_smul, real_inner_smul_left,
            real_inner_smul_right, RingHom.id_apply] })
    (fun _ ↦ 0)

omit [FiniteDimensional ℝ E] hJ in
@[simp] theorem legendrianCubicForm_apply {φ : M → Metric.sphere (0 : E) 1} {x : M}
    (hφ : ContMDiffAt I_M (𝓡 (2 * n + 1)) 2 φ x) (v : Fin 3 → TangentSpace I_M x) :
    legendrianCubicForm (n := n) J₀ I_M φ x v =
      inner ℝ (dι (φ x) (II φ x (v 0) (v 1)))
        (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (v 2)))) := by
  rw [legendrianCubicForm]
  simp only [hφ, ↓reduceDIte, MultilinearMap.coe_mk, manifoldSecondFundamentalFormBilin_apply hφ,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearIsometry.coe_toLinearMap]

/-- For a Legendrian isometric immersion `φ : M → S²ⁿ⁺¹` and `V` differentiable at `x`,
`σ_φ(u, V x, w) = ⟪D_u (d(ι ∘ φ) V), J₀ (d(ι ∘ φ) w)⟫`. -/
theorem legendrianCubicForm_eq_inner_mvfderiv {φ : M → Metric.sphere (0 : E) 1}
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)
    {V : Π y : M, TangentSpace I_M y} {x : M} (hV : MDiffAt (T% V) x)
    (u w : TangentSpace I_M x) :
    legendrianCubicForm (n := n) J₀ I_M φ x ![u, V x, w] =
      inner ℝ (mvfderiv I_M (fun y ↦ mvfderiv I_M (ι ∘ φ) y (V y)) x u)
        (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x w))) := by
  have hφ2 : ContMDiffAt I_M (𝓡 (2 * n + 1)) 2 φ x := (hiso.contMDiff.of_le (by simp)).contMDiffAt
  rw [legendrianCubicForm_apply J₀ hφ2, mvfderiv_mvfderiv_coe_sphere_comp_eq hiso hV u]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, inner_sub_left, inner_add_left, real_inner_smul_left]
  have h1 : inner ℝ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x (leviCivitaConnection I_M M V x u)))
      (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x w))) = 0 := by
    rw [real_inner_comm]; exact inner_complexStructure_mfderiv_legendrian_eq_zero J₀ hJ hL x w _
  have h2 : inner ℝ (φ x : E) (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x w))) = 0 := by
    rw [real_inner_comm, inner_complexStructure_left J₀ hJ, real_inner_comm,
      ((isLegendrianImmersion_sphereContactForm_iff J₀ hJ φ).mp hL).2.2 x w, neg_zero]
  rw [h1, h2, zero_add, mul_zero, sub_zero]

omit [FiniteDimensional ℝ E] hJ in
/-- Symmetry of `legendrianCubicForm` in its first two slots. -/
theorem legendrianCubicForm_swap_01 (φ : M → Metric.sphere (0 : E) 1) (x : M)
    (u v w : TangentSpace I_M x) :
    legendrianCubicForm (n := n) J₀ I_M φ x ![u, v, w] =
      legendrianCubicForm (n := n) J₀ I_M φ x ![v, u, w] := by
  by_cases hφ : ContMDiffAt I_M (𝓡 (2 * n + 1)) 2 φ x
  · simp [legendrianCubicForm_apply J₀ hφ, manifoldSecondFundamentalForm_symm hφ u v]
  · simp [legendrianCubicForm, hφ]

/-- Symmetry of `legendrianCubicForm` in its last two slots for a Legendrian isometric immersion. -/
theorem legendrianCubicForm_swap_12 {φ : M → Metric.sphere (0 : E) 1}
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)
    (x : M) (u v w : TangentSpace I_M x) :
    legendrianCubicForm (n := n) J₀ I_M φ x ![u, v, w] =
      legendrianCubicForm (n := n) J₀ I_M φ x ![u, w, v] := by
  have : IsManifold I_M (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let ψ : M → E := ι ∘ φ
  have hψ_at : ContMDiffAt I_M 𝓘(ℝ, E) 2 ψ x :=
    ((contMDiff_coe_sphere.comp hiso.contMDiff).of_le (by simp)).contMDiffAt
  have hψ_d (y : M) (z : TangentSpace I_M y) :=
    mvfderiv_coe_sphere_comp_apply (hiso.mdifferentiableAt (by simp) y) z
  let V := FiberBundle.extend E_M v; let W := FiberBundle.extend E_M w
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I_M E_M v
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I_M E_M w
  have hVx : V x = v := FiberBundle.extend_apply_self E_M v
  have hWx : W x = w := FiberBundle.extend_apply_self E_M w
  have hψV_md := TauCeti.mdifferentiableAt_mvfderiv_apply hψ_at (by simp) hV
  have hψW_md := TauCeti.mdifferentiableAt_mvfderiv_apply hψ_at (by simp) hW
  have hJψW_md : MDiffAt (fun y ↦ J₀ (mvfderiv I_M ψ y (W y))) x :=
    J₀.toContinuousLinearMap.mdifferentiableAt.comp x hψW_md
  have hzero_fn : (fun y ↦ inner ℝ (mvfderiv I_M ψ y (V y)) (J₀ (mvfderiv I_M ψ y (W y)))) =
      fun _ ↦ (0 : ℝ) := funext fun y ↦ by
    rw [hψ_d, hψ_d, real_inner_comm]
    exact inner_complexStructure_mfderiv_legendrian_eq_zero J₀ hJ hL y (W y) (V y)
  have hd := TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hψV_md hJψW_md u
  have hJψW_d : mvfderiv I_M (fun y ↦ J₀ (mvfderiv I_M ψ y (W y))) x u =
      J₀ (mvfderiv I_M (fun y ↦ mvfderiv I_M ψ y (W y)) x u) :=
    J₀.toContinuousLinearMap.mvfderiv_comp_apply hψW_md u
  rw [hzero_fn, mvfderiv_const, zero_apply, hJψW_d, hVx, hWx, hψ_d, hψ_d] at hd
  have h1 := legendrianCubicForm_eq_inner_mvfderiv J₀ hJ hL hiso hV u w
  have h2 := legendrianCubicForm_eq_inner_mvfderiv J₀ hJ hL hiso hW u v
  rw [hVx] at h1; rw [hWx] at h2
  have h2' : inner ℝ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x v))
      (J₀ (mvfderiv I_M (fun y ↦ mvfderiv I_M ψ y (W y)) x u)) =
      -inner ℝ (mvfderiv I_M (fun y ↦ mvfderiv I_M ψ y (W y)) x u)
        (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x v))) := by
    rw [real_inner_comm, inner_complexStructure_left J₀ hJ]
  linarith [hd, h1, h2, h2']

/-- **Full `S₃`-symmetry of `legendrianCubicForm`** under every `τ : Equiv.Perm (Fin 3)`. -/
theorem legendrianCubicForm_domDomCongr {φ : M → Metric.sphere (0 : E) 1}
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)
    (x : M) (τ : Equiv.Perm (Fin 3)) :
    (legendrianCubicForm (n := n) J₀ I_M φ x).domDomCongr τ =
      legendrianCubicForm (n := n) J₀ I_M φ x := by
  classical
  refine Equiv.Perm.swap_induction_on τ rfl fun σ i j hij ih ↦ ?_; ext v
  have hstep : ((legendrianCubicForm (n := n) J₀ I_M φ x).domDomCongr (Equiv.swap i j * σ)) v =
      (legendrianCubicForm (n := n) J₀ I_M φ x) (fun k ↦ v (Equiv.swap i j k)) := by
    have h1 := DFunLike.congr_fun ih (fun k ↦ v (Equiv.swap i j k))
    simpa only [MultilinearMap.domDomCongr_apply, Equiv.Perm.coe_mul, Function.comp_apply] using h1
  rw [hstep]
  have hv_eta (u : Fin 3 → TangentSpace I_M x) : u = ![u 0, u 1, u 2] :=
    funext fun k ↦ by fin_cases k <;> rfl
  rw [hv_eta (fun k ↦ v (Equiv.swap i j k)), hv_eta v]
  have h01 := legendrianCubicForm_swap_01 (n := n) (I_M := I_M) J₀ φ x
  have h12 := legendrianCubicForm_swap_12 J₀ hJ hL hiso x
  have h02 (a b c : TangentSpace I_M x) := (h01 a b c).trans ((h12 b a c).trans (h01 b c a))
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim | exact h01 _ _ _ | exact h12 _ _ _ | exact h02 _ _ _

/-- **Squared norm identity `|σ_φ|² = |B_φ|²`** in any orthonormal basis `b` of `T_x M`. -/
theorem legendrianCubicFormNormSq_eq_secondFundamentalFormNormSq {φ : M → Metric.sphere (0 : E) 1}
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)
    {ι_B : Type*} [Fintype ι_B] (x : M) (b : OrthonormalBasis ι_B ℝ (TangentSpace I_M x)) :
    (∑ i, ∑ j, ∑ k, (legendrianCubicForm (n := n) J₀ I_M φ x ![b i, b j, b k]) ^ 2) =
      secondFundamentalFormNormSq I_M (𝓡 (2 * n + 1)) φ x := by
  have hφ2 : ContMDiffAt I_M (𝓡 (2 * n + 1)) 2 φ x := (hiso.contMDiff.of_le (by simp)).contMDiffAt
  rw [secondFundamentalFormNormSq_eq_sum_orthonormalBasis I_M (𝓡 (2 * n + 1)) hφ2 b]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq,
    inner_normal_reebOrtho_eq_sum J₀ hJ hL hiso x b
      (manifoldSecondFundamentalForm_mem_orthogonal (I_M := I_M) (I_N := 𝓡 (2 * n + 1)) φ x _ _)
      (inner_secondFundamentalForm_reeb_eq_zero J₀ hJ hL hiso x (b i) (b j))]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [legendrianCubicForm_apply J₀ hφ2, sq]

variable (I_M) in
private def legendrianMeanCurvatureCovector (φ : M → Metric.sphere (0 : E) 1) (x : M) :
    TangentSpace I_M x →L[ℝ] ℝ :=
  @ite _ (TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ ∧
      IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ) (Classical.propDecidable _)
    ((innerSL ℝ (dι (φ x) (immersionMeanCurvature I_M (𝓡 (2 * n + 1)) φ x))).comp
      (J₀.toContinuousLinearMap.comp ((dι (φ x)).comp (mfderiv I_M (𝓡 (2 * n + 1)) φ x))))
    0

private theorem legendrianMeanCurvatureCovector_eq_sum_localFrame {φ : M → Metric.sphere (0 : E) 1}
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)
    {ι_F : Type*} [Fintype ι_F] {W_set : Set M}
    {e_fr : ι_F → Π y : M, TangentSpace I_M y}
    (hframe : IsLocalFrameOn I_M E_M ∞ e_fr W_set)
    (horth : ∀ y ∈ W_set, Orthonormal ℝ (fun i ↦ e_fr i y))
    (hW_open : IsOpen W_set) {y : M} (hy : y ∈ W_set) (u : TangentSpace I_M y) :
    legendrianMeanCurvatureCovector (n := n) J₀ hJ I_M φ y u =
      ∑ i, inner ℝ (mvfderiv I_M (fun z ↦ mvfderiv I_M (ι ∘ φ) z (e_fr i z)) y u)
        (J₀ (mvfderiv I_M (ι ∘ φ) y (e_fr i y))) := by
  have hcond := And.intro hL hiso
  have hφ2 : ContMDiffAt I_M (𝓡 (2 * n + 1)) 2 φ y := (hiso.contMDiff.of_le (by simp)).contMDiffAt
  let b_y : OrthonormalBasis ι_F ℝ (TangentSpace I_M y) :=
    OrthonormalBasis.mk (horth y hy) (hframe.generating hy)
  rw [legendrianMeanCurvatureCovector]
  simp only [hcond, and_self, ↓reduceIte, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  rw [immersionMeanCurvature_eq_sum_secondFundamentalForm I_M (𝓡 (2 * n + 1)) hφ2 b_y,
    map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he_md : MDiffAt (T% (e_fr i)) y :=
    ((hframe.contMDiffOn i).contMDiffAt (hW_open.mem_nhds hy)).mdifferentiableAt (by simp)
  have hsymm : legendrianCubicForm (n := n) J₀ I_M φ y ![b_y i, b_y i, u] =
      legendrianCubicForm (n := n) J₀ I_M φ y ![u, e_fr i y, e_fr i y] := by
    rw [show b_y i = e_fr i y by simp [b_y]]
    exact (legendrianCubicForm_swap_12 J₀ hJ hL hiso y _ _ u).trans
      (legendrianCubicForm_swap_01 J₀ φ y _ u _)
  rw [mvfderiv_coe_sphere_comp_apply (hiso.mdifferentiableAt (by simp) y),
    ← legendrianCubicForm_eq_inner_mvfderiv J₀ hJ hL hiso he_md u (e_fr i y), ← hsymm,
    legendrianCubicForm_apply J₀ hφ2]; rfl

private theorem contMDiff_legendrianMeanCurvatureCovector (φ : M → Metric.sphere (0 : E) 1) :
    ContMDiff I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E_M →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I_M x →L[ℝ] ℝ) x
        (legendrianMeanCurvatureCovector (n := n) J₀ hJ I_M φ x)) := by
  classical
  have : IsManifold I_M (∞ + 1) M := by simpa using (inferInstance : IsManifold I_M ∞ M)
  intro x₀; rw [contMDiffAt_hom_bundle]; refine ⟨contMDiffAt_id, ?_⟩
  by_cases hcond : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ ∧
      IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ
  · rcases hcond with ⟨hL, hiso⟩
    have hψ : ContMDiff I_M 𝓘(ℝ, E) ∞ (ι ∘ φ) := contMDiff_coe_sphere.comp hiso.contMDiff
    obtain ⟨U, hU_open, hx₀U, e_fr, hframe, horth⟩ :=
      TauCeti.exists_isLocalFrameOn_orthonormal (I := I_M) (F := E_M)
        (V := fun x : M ↦ TangentSpace I_M x) (n := ∞) x₀
    let β := Module.finBasis ℝ E_M; let Wk := Riemannian.Tensor.chartLocalFrame (I := I_M) x₀
    have hWk_on (j) : ContMDiffOn I_M I_M.tangent ∞
        (fun y ↦ (TotalSpace.mk' E_M y (Wk j y) : TangentBundle I_M M))
        (chartAt H_M x₀).source := by
      simpa only [TangentBundle.trivializationAt_baseSet] using
        Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I_M) (n := ∞) x₀ j
    let V_open := U ∩ (chartAt H_M x₀).source
    have hV_open : IsOpen V_open := hU_open.inter (chartAt H_M x₀).open_source
    have hx₀V : x₀ ∈ V_open := ⟨hx₀U, mem_chart_source H_M x₀⟩
    have hval (j) : ContMDiffAt I_M 𝓘(ℝ) ∞
        (fun y ↦ legendrianMeanCurvatureCovector (n := n) J₀ hJ I_M φ y (Wk j y)) x₀ := by
      have hfi_on (i) : ContMDiffOn I_M 𝓘(ℝ, E) ∞
          (fun z ↦ mvfderiv I_M (ι ∘ φ) z (e_fr i z)) V_open :=
        hψ.contMDiffOn.contMDiffOn_mvfderiv_apply hV_open
          ((hframe.contMDiffOn i).mono Set.inter_subset_left) (by simp)
      refine (contMDiffAt_finsetSum (t := Finset.univ) fun i _ ↦
        isBoundedBilinearMap_inner.contDiff.comp_contMDiffAt <|
          (((hfi_on i).contMDiffOn_mvfderiv_apply hV_open
            ((hWk_on j).mono Set.inter_subset_right) (by simp)).contMDiffAt
            (hV_open.mem_nhds hx₀V)).prodMk_space
          (J₀.toContinuousLinearMap.contDiff.comp_contMDiffAt
            ((hfi_on i).contMDiffAt (hV_open.mem_nhds hx₀V)))).congr_of_eventuallyEq ?_
      filter_upwards [hV_open.mem_nhds hx₀V] with y hy
      exact legendrianMeanCurvatureCovector_eq_sum_localFrame J₀ hJ hL hiso hframe horth hU_open
        hy.1 (Wk j y)
    refine (contMDiffAt_finsetSum (t := Finset.univ) fun j _ ↦
      (hval j).smul (contMDiffAt_const (c := (β.coord j).toContinuousLinearMap))
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    ext v
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_apply, sum_apply]
    conv_lhs => rw [← β.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Riemannian.Tensor.chartLocalFrame_eq_symmL x₀ y j, mul_comm]; rfl
  · refine (contMDiffAt_const (c := (0 : E_M →L[ℝ] ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have hy0 : legendrianMeanCurvatureCovector (n := n) J₀ hJ I_M φ y = 0 := by
      rw [legendrianMeanCurvatureCovector, ite_eq_right hcond]
    dsimp only; rw [hy0]; ext v; simp [ContinuousLinearMap.inCoordinates]

variable (I_M) in
/-- **The smooth Legendrian mean-curvature `1`-form** `μ_φ ∈ Ω¹(M)`:
`μ_φ(x)(Z) = ⟪dι (H_φ x), J₀ (d(ι ∘ φ) Z)⟫` (and `0` outside the Legendrian isometric locus). -/
def legendrianMeanCurvatureForm (φ : M → Metric.sphere (0 : E) 1) :
    TauCeti.SmoothForm I_M M ℝ 1 :=
  TauCeti.SmoothForm.degreeOneEquiv.symm
    ⟨legendrianMeanCurvatureCovector (n := n) J₀ hJ I_M φ,
      contMDiff_legendrianMeanCurvatureCovector J₀ hJ φ⟩

/-- Pointwise evaluation of `legendrianMeanCurvatureForm` along a Legendrian isometric immersion. -/
theorem legendrianMeanCurvatureForm_apply {φ : M → Metric.sphere (0 : E) 1}
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)
    (x : M) (u : TangentSpace I_M x) :
    (legendrianMeanCurvatureForm (n := n) J₀ hJ I_M φ).1 x ![u] =
      inner ℝ (dι (φ x) (immersionMeanCurvature I_M (𝓡 (2 * n + 1)) φ x))
        (J₀ (dι (φ x) (mfderiv I_M (𝓡 (2 * n + 1)) φ x u))) := by
  have hcond := And.intro hL hiso
  rw [legendrianMeanCurvatureForm, TauCeti.SmoothForm.degreeOneEquiv_symm_apply_apply,
    Matrix.cons_val_zero]
  change legendrianMeanCurvatureCovector (n := n) J₀ hJ I_M φ x u = _
  rw [legendrianMeanCurvatureCovector, ite_eq_left hcond]; rfl

/-- Outside the Legendrian isometric immersion locus, `legendrianMeanCurvatureForm` vanishes. -/
theorem legendrianMeanCurvatureForm_eq_zero_of_not {φ : M → Metric.sphere (0 : E) 1}
    (hnot : ¬(TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ ∧
      IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)) :
    (legendrianMeanCurvatureForm (n := n) J₀ hJ I_M φ).1 = 0 := by
  funext x; ext v
  rw [show v = ![v 0] from funext fun i ↦ by fin_cases i; rfl, legendrianMeanCurvatureForm,
    TauCeti.SmoothForm.degreeOneEquiv_symm_apply_apply, Matrix.cons_val_zero]
  change legendrianMeanCurvatureCovector (n := n) J₀ hJ I_M φ x (v 0) = 0
  rw [legendrianMeanCurvatureCovector, ite_eq_right hnot]; rfl

/-- Local orthonormal frame formula for `μ_φ`:
`μ_φ(y)(u) = ∑ i, ⟪D_u (d(ι ∘ φ) e_i), J₀ (d(ι ∘ φ) e_i)⟫`. -/
theorem legendrianMeanCurvatureForm_eq_sum_localFrame {φ : M → Metric.sphere (0 : E) 1}
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)
    {ι_F : Type*} [Fintype ι_F] {W_set : Set M}
    {e_fr : ι_F → Π y : M, TangentSpace I_M y}
    (hframe : IsLocalFrameOn I_M E_M ∞ e_fr W_set)
    (horth : ∀ y ∈ W_set, Orthonormal ℝ (fun i ↦ e_fr i y))
    (hW_open : IsOpen W_set) {y : M} (hy : y ∈ W_set) (u : TangentSpace I_M y) :
    (legendrianMeanCurvatureForm (n := n) J₀ hJ I_M φ).1 y ![u] =
      ∑ i, inner ℝ (mvfderiv I_M (fun z ↦ mvfderiv I_M (ι ∘ φ) z (e_fr i z)) y u)
        (J₀ (mvfderiv I_M (ι ∘ φ) y (e_fr i y))) := by
  rw [legendrianMeanCurvatureForm, TauCeti.SmoothForm.degreeOneEquiv_symm_apply_apply,
    Matrix.cons_val_zero]
  exact legendrianMeanCurvatureCovector_eq_sum_localFrame J₀ hJ hL hiso hframe horth hW_open hy u

/-- **Trace identity `μ_φ(Z) = ∑_j σ_φ(b j, b j, Z)`** over any orthonormal basis `b` of `T_x M`. -/
theorem legendrianMeanCurvatureForm_eq_sum_legendrianCubicForm {φ : M → Metric.sphere (0 : E) 1}
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)
    {ι_B : Type*} [Fintype ι_B] (x : M) (b : OrthonormalBasis ι_B ℝ (TangentSpace I_M x))
    (u : TangentSpace I_M x) :
    (legendrianMeanCurvatureForm (n := n) J₀ hJ I_M φ).1 x ![u] =
      ∑ j, legendrianCubicForm (n := n) J₀ I_M φ x ![b j, b j, u] := by
  have hφ2 : ContMDiffAt I_M (𝓡 (2 * n + 1)) 2 φ x := (hiso.contMDiff.of_le (by simp)).contMDiffAt
  rw [legendrianMeanCurvatureForm_apply J₀ hJ hL hiso x u,
    immersionMeanCurvature_eq_sum_secondFundamentalForm I_M (𝓡 (2 * n + 1)) hφ2 b, map_sum,
    sum_inner]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [legendrianCubicForm_apply J₀ hφ2]; rfl

/-- **Squared norm identity `|μ_φ|² = ‖H_φ‖²`** in any orthonormal basis `b` and in dual norm. -/
theorem legendrianMeanCurvatureFormNormSq_eq_norm_sq_immersionMeanCurvature
    {φ : M → Metric.sphere (0 : E) 1}
    (hL : TauCeti.IsLegendrianImmersion I_M
      ((complexStructureSymplecticForm J₀ hJ).sphereContactForm (2 * n + 1)).kerDistribution φ)
    (hiso : IsIsometricImmersion I_M (𝓡 (2 * n + 1)) ∞ φ)
    {ι_B : Type*} [Fintype ι_B] (x : M) (b : OrthonormalBasis ι_B ℝ (TangentSpace I_M x)) :
    (∑ k, ((legendrianMeanCurvatureForm (n := n) J₀ hJ I_M φ).1 x ![b k]) ^ 2) =
        ‖immersionMeanCurvature I_M (𝓡 (2 * n + 1)) φ x‖ ^ 2 ∧
      ‖TauCeti.SmoothForm.degreeOneEquiv
          (legendrianMeanCurvatureForm (n := n) J₀ hJ I_M φ) x‖ ^ 2 =
        ‖immersionMeanCurvature I_M (𝓡 (2 * n + 1)) φ x‖ ^ 2 := by
  have hφ2 : ContMDiffAt I_M (𝓡 (2 * n + 1)) 2 φ x := (hiso.contMDiff.of_le (by simp)).contMDiffAt
  have hH_reeb : inner ℝ (dι (φ x) (immersionMeanCurvature I_M (𝓡 (2 * n + 1)) φ x))
      (J₀ (φ x : E)) = 0 := by
    rw [immersionMeanCurvature_eq_sum_secondFundamentalForm I_M (𝓡 (2 * n + 1)) hφ2 b, map_sum,
      sum_inner]
    exact Finset.sum_eq_zero fun j _ ↦
      inner_secondFundamentalForm_reeb_eq_zero J₀ hJ hL hiso x (b j) (b j)
  have hsum : (∑ k, ((legendrianMeanCurvatureForm (n := n) J₀ hJ I_M φ).1 x ![b k]) ^ 2) =
      ‖immersionMeanCurvature I_M (𝓡 (2 * n + 1)) φ x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      inner_normal_reebOrtho_eq_sum J₀ hJ hL hiso x b
        (immersionMeanCurvature_mem_orthogonal I_M (𝓡 (2 * n + 1)) φ x) hH_reeb]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [legendrianMeanCurvatureForm_apply J₀ hJ hL hiso, sq]
  refine ⟨hsum, ?_⟩
  let L := TauCeti.SmoothForm.degreeOneEquiv (legendrianMeanCurvatureForm (n := n) J₀ hJ I_M φ) x
  have : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  rw [show ‖L‖ = ‖Riemannian.Tensor.rieszDual (I := I_M) x L‖ from
      ((Riemannian.Tensor.rieszDual (I := I_M) x).norm_map L).symm,
    ← b.sum_sq_inner_left (Riemannian.Tensor.rieszDual (I := I_M) x L), ← hsum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Riemannian.Tensor.inner_rieszDual L (b k),
      TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec]

end LegendrianSecondFundamentalForm

end TauCeti.Manifold
