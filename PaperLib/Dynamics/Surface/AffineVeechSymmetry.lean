module

public import PaperLib.Dynamics.Surface.FlatTranslationSurface
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.RiemannSurface.Differential.IdentityTheorem

/-!
# Affine Homeomorphisms, Veech Symmetries, Typology, and Parabolic Cylinder Twists

General symmetry and cylinder-twist theory for translation surfaces `(X, ω)`:

* **Similitude matrices and analytic characterization of affine homeomorphisms**:
  equivalence of `ℂ`-linearity on `ℂ ≃ ℝ²`, commutation with `J = [[0, -1], [1, 0]]`, and
  similitude form `[[a, -b], [b, a]]` (`Dynamics.isComplexLinear_matrix_iff_exists_similitude`),
  characterization of `SO(2, ℝ)` (`Dynamics.mem_specialOrthogonalGroup_fin_two_iff`), and proof via
  Riemann's removable singularity theorem that an affine homeomorphism on a connected surface
  `(X, ω)` is holomorphic iff its linear derivative is a similitude
  (`Dynamics.isAffineOneFormHomeomorph_holomorphic_iff`).
* **Affine automorphism group elements, Veech set, and `SL(2, ℝ)` typology**:
  `Dynamics.AffineAutElem`, `Dynamics.oneFormVeechSet`, exhaustive trace trichotomy into `±I`,
  `Matrix.IsElliptic`, `Matrix.IsParabolic`, and `Matrix.IsHyperbolic`
  (`Dynamics.sl2_matrix_typology_trichotomy`), and a rectangular-torus `2ℤ × ℤ` elliptic
  automorphism counterexample (`Dynamics.ellipticNonIsometryTorusCounterexample`) refuting any
  equivalence between elliptic derivative (`|tr| < 2`) and Euclidean isometry (`SO(2, ℝ)`).
* **Parabolic shears and commensurable cylinder Dehn-twist glueing**:
  horizontal and vertical parabolic one-parameter subgroups `Dynamics.parabolicHoriz` and
  `Dynamics.parabolicVert`, model flat cylinders `Dynamics.FlatCylinderParam` with modulus
  `μ = h / c` and boundary-fixing Dehn twists `Dynamics.FlatCylinderParam.closedDehnTwist`, and
  common parabolic shear glueing for commensurable-modulus cylinder families
  (`Dynamics.parabolicHoriz_of_commensurable_cylinders`).
-/

public section
noncomputable section

open Complex Filter Function IsManifold Metric Set Topology
open TauCeti.RiemannSurface
open scoped ContDiff Manifold MatrixGroups

namespace Dynamics

/-! ### 1. Similitude Matrices and Holomorphic Characterization of Affine Homeomorphisms -/

/-- `2 × 2` real similitude matrix `[[a, -b], [b, a]]` representing `z ↦ (a + b i) z`. -/
def similitudeMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![a, -b], ![b, a]]

@[simp] theorem similitudeMatrix_apply_00 (a b : ℝ) : similitudeMatrix a b 0 0 = a := by rfl
@[simp] theorem similitudeMatrix_apply_01 (a b : ℝ) : similitudeMatrix a b 0 1 = -b := by rfl
@[simp] theorem similitudeMatrix_apply_10 (a b : ℝ) : similitudeMatrix a b 1 0 = b := by rfl
@[simp] theorem similitudeMatrix_apply_11 (a b : ℝ) : similitudeMatrix a b 1 1 = a := by rfl

/-- Standard complex structure matrix `J = [[0, -1], [1, 0]]` on `ℝ²`. -/
def complexJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -1], ![1, 0]]

/-- Continuous `ℝ`-linear equivalence `ℂ ≃L[ℝ] (Fin 2 → ℝ)` sending `z ↦ ![z.re, z.im]`. -/
def complexToVec : ℂ ≃L[ℝ] (Fin 2 → ℝ) where
  toFun z := ![z.re, z.im]
  invFun v := ⟨v 0, v 1⟩
  left_inv z := Complex.ext rfl rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp
  continuous_toFun := continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  continuous_invFun := by
    have h : (fun v : Fin 2 → ℝ ↦ (⟨v 0, v 1⟩ : ℂ)) =
        fun v ↦ Complex.equivRealProdCLM.symm (v 0, v 1) := by ext v; rfl
    rw [h]; fun_prop

/-- Inverse continuous `ℝ`-linear equivalence `(Fin 2 → ℝ) ≃L[ℝ] ℂ`. -/
abbrev vecToComplex : (Fin 2 → ℝ) ≃L[ℝ] ℂ := complexToVec.symm

@[simp] theorem complexToVec_apply (z : ℂ) : complexToVec z = ![z.re, z.im] := by rfl
@[simp] theorem vecToComplex_apply (v : Fin 2 → ℝ) : vecToComplex v = ⟨v 0, v 1⟩ := by rfl

theorem vecToComplex_complexJ_mulVec (z : ℂ) :
    vecToComplex (complexJ.mulVec (complexToVec z)) = Complex.I * z := by
  apply Complex.ext <;> simp [complexJ]

theorem vecToComplex_similitudeMatrix_mulVec (a b : ℝ) (z : ℂ) :
    vecToComplex ((similitudeMatrix a b).mulVec (complexToVec z)) =
      ((a : ℂ) + (b : ℂ) * Complex.I) * z := by
  apply Complex.ext <;> simp [similitudeMatrix] <;> ring

@[simp]
theorem det_similitudeMatrix (a b : ℝ) : (similitudeMatrix a b).det = a ^ 2 + b ^ 2 := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Equivalence of `ℂ`-linearity, commutation with `J`, and similitude form `[[a, -b], [b, a]]`. -/
theorem isComplexLinear_matrix_iff_exists_similitude (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ z : ℂ, vecToComplex (A.mulVec (complexToVec (Complex.I * z))) =
        Complex.I * vecToComplex (A.mulVec (complexToVec z))) ↔
      A * complexJ = complexJ * A ∧
        (∃ a b : ℝ, A = similitudeMatrix a b) ∧
        (∃ w : ℂ, ∀ z : ℂ, vecToComplex (A.mulVec (complexToVec z)) = w * z) := by
  have hJ : (∀ z : ℂ, vecToComplex (A.mulVec (complexToVec (Complex.I * z))) =
      Complex.I * vecToComplex (A.mulVec (complexToVec z))) ↔ A * complexJ = complexJ * A := by
    constructor
    · intro h
      have h0 := fun i ↦ congrFun (congrArg complexToVec (h 1)) i
      have h1 := fun i ↦ congrFun (congrArg complexToVec (h Complex.I)) i
      simp only [vecToComplex_apply, complexToVec_apply, mul_one, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im] at h0 h1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [complexJ, Matrix.mul_apply, Fin.sum_univ_two] at h0 h1 ⊢ <;>
        linarith [h0.1, h0.2, h1.1, h1.2]
    · intro h z
      have hz : complexToVec (Complex.I * z) = complexJ.mulVec (complexToVec z) := by
        apply vecToComplex.injective; simp [complexJ]
      rw [hz, Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec]
      have hw : complexJ.mulVec (A.mulVec (complexToVec z)) =
          complexJ.mulVec (complexToVec (vecToComplex (A.mulVec (complexToVec z)))) := by
        rw [complexToVec.apply_symm_apply]
      rw [hw, vecToComplex_complexJ_mulVec]
  have hsim : A * complexJ = complexJ * A ↔ ∃ a b : ℝ, A = similitudeMatrix a b := by
    constructor
    · intro h
      refine ⟨A 0 0, A 1 0, ?_⟩
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      simp [complexJ, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
    · rintro ⟨a, b, rfl⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [complexJ, Matrix.mul_apply, Fin.sum_univ_two]
  have hmul : (∃ a b : ℝ, A = similitudeMatrix a b) ↔
      ∃ w : ℂ, ∀ z : ℂ, vecToComplex (A.mulVec (complexToVec z)) = w * z := by
    refine ⟨fun ⟨a, b, h⟩ ↦ ⟨a + b * Complex.I, fun z ↦ h ▸
      vecToComplex_similitudeMatrix_mulVec a b z⟩, fun ⟨w, hw⟩ ↦ ⟨w.re, w.im, ?_⟩⟩
    have h1 := hw 1; have hI := hw Complex.I
    have h1re := congrArg Complex.re h1; have h1im := congrArg Complex.im h1
    have hIre := congrArg Complex.re hI; have hIim := congrArg Complex.im hI
    simp only [vecToComplex_apply, complexToVec_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero, Complex.I_re, Complex.I_im,
      zero_add, Complex.mul_re, Complex.mul_im] at h1re h1im hIre hIim
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  refine ⟨fun h ↦ ?_, fun ⟨h1, _⟩ ↦ hJ.mpr h1⟩
  have h1 := hJ.mp h; have h2 := hsim.mp h1
  exact ⟨h1, h2, hmul.mp h2⟩

/-- An `ℝ`-affine map on `ℂ` is `ℂ`-differentiable at `z₀` iff its linear part is a similitude. -/
theorem differentiableAt_affine_iff_similitude (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (z₀ : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ ↦ vecToComplex (A.mulVec (complexToVec z) + v)) z₀ ↔
      ∃ a b : ℝ, A = similitudeMatrix a b := by
  let L : ℂ →L[ℝ] ℂ := vecToComplex.toContinuousLinearMap.comp
    ((Matrix.toLin' A).toContinuousLinearMap.comp complexToVec.toContinuousLinearMap)
  have hmap : (fun z : ℂ ↦ vecToComplex (A.mulVec (complexToVec z) + v)) =
      fun z ↦ L z + vecToComplex v := by
    ext z; apply Complex.ext <;> simp [L, Matrix.toLin'_apply]
  rw [hmap, differentiableAt_add_const_iff]
  constructor
  · intro h
    have hfderiv : (fderiv ℝ L z₀ : ℂ →L[ℝ] ℂ) = L := L.hasFDerivAt.fderiv
    have hcd := (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
    have hL : L = (ContinuousLinearMap.toSpanSingleton ℂ (deriv L z₀)).restrictScalars ℝ := by
      rw [← hfderiv, hcd]
      ext z; simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    refine ((isComplexLinear_matrix_iff_exists_similitude A).mp fun z ↦ ?_).2.1
    have hz : L (Complex.I * z) = deriv L z₀ * (Complex.I * z) := by
      have h1 := congrArg (fun φ : ℂ →L[ℝ] ℂ ↦ φ (Complex.I * z)) hL
      simpa [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using h1
    have hw : L z = deriv L z₀ * z := by
      have h1 := congrArg (fun φ : ℂ →L[ℝ] ℂ ↦ φ z) hL
      simpa [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using h1
    have hcomp : L (Complex.I * z) = Complex.I * L z := by rw [hz, hw]; ring
    simpa [L, Matrix.toLin'_apply] using hcomp
  · rintro ⟨a, b, rfl⟩
    have hlin : (fun z : ℂ ↦ L z) = fun z ↦ ((a : ℂ) + (b : ℂ) * Complex.I) * z := by
      ext z; simpa [L, Matrix.toLin'_apply] using vecToComplex_similitudeMatrix_mulVec a b z
    change DifferentiableAt ℂ (fun z ↦ L z) z₀
    rw [hlin]
    exact differentiableAt_id.const_mul _

/-- Membership in `SO(2, ℝ)` iff `A = similitudeMatrix a b` with `a² + b² = 1`. -/
theorem mem_specialOrthogonalGroup_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ↔
      ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ A = similitudeMatrix a b := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rintro ⟨hO, hdet⟩
    rw [Matrix.mem_orthogonalGroup_iff] at hO
    have h00 := congrFun (congrFun hO 0) 0
    have h11 := congrFun (congrFun hO 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte] at h00 h11
    rw [Matrix.det_fin_two] at hdet
    have ha : A 0 0 = A 1 1 := by
      nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1 + A 1 0)]
    have hb : A 0 1 = -A 1 0 := by
      nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1 + A 1 0)]
    refine ⟨A 0 0, A 1 0, by rw [hb] at h00; rw [sq, sq]; linarith, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb]
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨?_, by simp [hab]⟩
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- Affine homeomorphism `f : X ≃ₜ X` of `(X, ωf)` with constant linear derivative
`A : GL (Fin 2) ℝ` in flat coordinates away from `oneFormZeroSet ωf`. -/
def IsAffineOneFormHomeomorph {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ωf : OneForm X) (f : X ≃ₜ X) (A : GL (Fin 2) ℝ) : Prop :=
  (∀ x : X, f x ∈ oneFormZeroSet ωf ↔ x ∈ oneFormZeroSet ωf) ∧
  ∀ ⦃x : X⦄, x ∉ oneFormZeroSet ωf →
    ∀ (φ₁ φ₂ : OpenPartialHomeomorph X ℂ),
      isFlatChart ωf φ₁ → isFlatChart ωf φ₂ →
      x ∈ φ₁.source → f x ∈ φ₂.source →
      ∃ v : Fin 2 → ℝ, (φ₂ ∘ f ∘ φ₁.symm) =ᶠ[𝓝 (φ₁ x)]
        fun z ↦ vecToComplex (A.val.mulVec (complexToVec z) + v)

/-- On a connected Riemann surface `(X, ωf)` (`ωf ≠ 0` holomorphic), an affine homeomorphism `f`
with linear part `A` is holomorphic iff `A` is a similitude `[[a, -b], [b, a]]`. -/
theorem isAffineOneFormHomeomorph_holomorphic_iff {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [ConnectedSpace X]
    {ωf : OneForm X} (hω : ∀ x, ωf.HolomorphicAt x) (hω_ne : ωf ≠ 0)
    {f : X ≃ₜ X} {A : GL (Fin 2) ℝ} (hf : IsAffineOneFormHomeomorph ωf f A) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ↔ ∃ a b : ℝ, A.val = similitudeMatrix a b := by
  constructor
  · intro hmd
    have hex_reg : ∃ x₀ : X, x₀ ∉ oneFormZeroSet ωf := by
      by_contra! hzero
      exact hω_ne (funext fun x ↦ mem_oneFormZeroSet_iff.mp (hzero x))
    obtain ⟨x₀, hx₀⟩ := hex_reg
    have hfx₀ : f x₀ ∉ oneFormZeroSet ωf := (hf.1 x₀).not.mpr hx₀
    obtain ⟨φ₁, hφ₁, hx₁⟩ := exists_isFlatChart hω hx₀
    obtain ⟨φ₂, hφ₂, hx₂⟩ := exists_isFlatChart hω hfx₀
    obtain ⟨v, hv⟩ := hf.2 hx₀ φ₁ φ₂ hφ₁ hφ₂ hx₁ hx₂
    have hφ₁_1 : φ₁ ∈ maximalAtlas 𝓘(ℂ) 1 X :=
      IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω)
        ((isFlatChart_iff ωf φ₁).mp hφ₁).1
    have hφ₂_1 : φ₂ ∈ maximalAtlas 𝓘(ℂ) 1 X :=
      IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω)
        ((isFlatChart_iff ωf φ₂).mp hφ₂).1
    have hcomp_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (φ₂ ∘ f ∘ φ₁.symm) (φ₁ x₀) := by
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ₁.symm (φ₁ x₀) :=
        mdifferentiableAt_symm_of_mem_maximalAtlas hφ₁_1 (φ₁.map_source hx₁)
      have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (φ₁.symm (φ₁ x₀)) := by
        rw [φ₁.left_inv hx₁]; exact hmd x₀
      have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ₂ (f (φ₁.symm (φ₁ x₀))) := by
        rw [φ₁.left_inv hx₁]; exact mdifferentiableAt_of_mem_maximalAtlas hφ₂_1 hx₂
      exact MDifferentiableAt.comp (φ₁ x₀) h3 (MDifferentiableAt.comp (φ₁ x₀) h2 h1)
    exact (differentiableAt_affine_iff_similitude A.val v (φ₁ x₀)).mp
      ((mdifferentiableAt_iff_differentiableAt.mp hcomp_md).congr_of_eventuallyEq hv.symm)
  · rintro ⟨a, b, hsim⟩ x₀
    have hmd_reg : ∀ x : X, x ∉ oneFormZeroSet ωf → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := by
      intro x hx
      have hfx : f x ∉ oneFormZeroSet ωf := (hf.1 x).not.mpr hx
      obtain ⟨φ₁, hφ₁, hx₁⟩ := exists_isFlatChart hω hx
      obtain ⟨φ₂, hφ₂, hx₂⟩ := exists_isFlatChart hω hfx
      obtain ⟨v, hv⟩ := hf.2 hx φ₁ φ₂ hφ₁ hφ₂ hx₁ hx₂
      have hφ₁_1 : φ₁ ∈ maximalAtlas 𝓘(ℂ) 1 X :=
        IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω)
          ((isFlatChart_iff ωf φ₁).mp hφ₁).1
      have hφ₂_1 : φ₂ ∈ maximalAtlas 𝓘(ℂ) 1 X :=
        IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω)
          ((isFlatChart_iff ωf φ₂).mp hφ₂).1
      have hdiff_aff : DifferentiableAt ℂ
          (fun z : ℂ ↦ vecToComplex (A.val.mulVec (complexToVec z) + v)) (φ₁ x) :=
        (differentiableAt_affine_iff_similitude A.val v (φ₁ x)).mpr ⟨a, b, hsim⟩
      have hmd_comp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (φ₂.symm ∘ (φ₂ ∘ f ∘ φ₁.symm) ∘ φ₁) x := by
        have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ₁ x :=
          mdifferentiableAt_of_mem_maximalAtlas hφ₁_1 hx₁
        have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (φ₂ ∘ f ∘ φ₁.symm) (φ₁ x) :=
          (mdifferentiableAt_iff_differentiableAt.mpr hdiff_aff).congr_of_eventuallyEq hv
        have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ₂.symm ((φ₂ ∘ f ∘ φ₁.symm) (φ₁ x)) := by
          have hval : (φ₂ ∘ f ∘ φ₁.symm) (φ₁ x) = φ₂ (f x) := by simp [φ₁.left_inv hx₁]
          rw [hval]
          exact mdifferentiableAt_symm_of_mem_maximalAtlas hφ₂_1 (φ₂.map_source hx₂)
        exact MDifferentiableAt.comp x h3 (MDifferentiableAt.comp x h2 h1)
      refine hmd_comp.congr_of_eventuallyEq ?_
      filter_upwards [φ₁.open_source.mem_nhds hx₁,
        (f.continuous.continuousAt.preimage_mem_nhds (φ₂.open_source.mem_nhds hx₂))] with y hy₁ hy₂
      simp [Function.comp_apply, φ₁.left_inv hy₁, φ₂.left_inv hy₂]
    by_cases hx₀ : x₀ ∉ oneFormZeroSet ωf
    · exact hmd_reg x₀ hx₀
    · rw [not_not] at hx₀
      have hord : ωf.order x₀ ≠ ⊤ :=
        fun htop ↦ hω_ne ((OneForm.order_eq_top_iff_eq_zero hω x₀).mp htop)
      have hne_punct : ∀ᶠ y in 𝓝[≠] x₀, y ∉ oneFormZeroSet ωf :=
        ((hω x₀).meromorphicAt.eventually_apply_ne_zero hord).mono fun _ hy ↦
          mt mem_oneFormZeroSet_iff.mp hy
      let e₁ := chartAt ℂ x₀; let e₂ := chartAt ℂ (f x₀)
      have he₁_src : x₀ ∈ e₁.source := mem_chart_source ℂ x₀
      have he₂_src : f x₀ ∈ e₂.source := mem_chart_source ℂ (f x₀)
      let z₀ := e₁ x₀
      let g : ℂ → ℂ := e₂ ∘ f ∘ e₁.symm
      have hc1 : ContinuousAt e₁.symm z₀ := e₁.continuousAt_symm (e₁.map_source he₁_src)
      have hc2 : ContinuousAt f (e₁.symm z₀) := by
        rw [e₁.left_inv he₁_src]; exact f.continuous.continuousAt
      have hc21 : ContinuousAt (f ∘ e₁.symm) z₀ := ContinuousAt.comp hc2 hc1
      have hc3 : ContinuousAt e₂ ((f ∘ e₁.symm) z₀) := by
        change ContinuousAt e₂ (f (e₁.symm (e₁ x₀)))
        rw [e₁.left_inv he₁_src]; exact e₂.continuousAt he₂_src
      have hg_cont : ContinuousAt g z₀ := ContinuousAt.comp hc3 hc21
      have hg_ev_diff : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ g z := by
        have htend : Tendsto e₁.symm (𝓝[≠] z₀) (𝓝[≠] x₀) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · simpa [z₀, e₁.left_inv he₁_src] using hc1.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (e₁.open_target.mem_nhds (e₁.map_source he₁_src))] with z hzne hzt
            intro heq; apply hzne
            have h1 := congrArg e₁ heq; rw [e₁.right_inv hzt] at h1; exact h1
        have hev_nhds : ∀ᶠ z in 𝓝 z₀, z ∈ e₁.target ∧ f (e₁.symm z) ∈ e₂.source := by
          have hs₂ : ∀ᶠ z in 𝓝 z₀, f (e₁.symm z) ∈ e₂.source := by
            refine hc21.preimage_mem_nhds ?_
            change e₂.source ∈ 𝓝 (f (e₁.symm (e₁ x₀)))
            rw [e₁.left_inv he₁_src]
            exact e₂.open_source.mem_nhds he₂_src
          exact Filter.inter_mem (e₁.open_target.mem_nhds (e₁.map_source he₁_src)) hs₂
        filter_upwards [htend.eventually hne_punct, nhdsWithin_le_nhds hev_nhds]
          with z hz_reg ⟨hzt, hz₂⟩
        have hmdf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (e₁.symm z) := hmd_reg _ hz_reg
        have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e₁.symm z :=
          mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x₀) hzt
        have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e₂ (f (e₁.symm z)) :=
          mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ (f x₀)) hz₂
        exact mdifferentiableAt_iff_differentiableAt.mp
          (MDifferentiableAt.comp z h2 (MDifferentiableAt.comp z hmdf h1))
      obtain ⟨r, hr_pos, hr_diff⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp hg_ev_diff)
      have hg_diffOn_punct : DifferentiableOn ℂ g (ball z₀ r \ {z₀}) := fun z hz ↦
        (hr_diff hz.1 hz.2).differentiableWithinAt
      have hg_diffOn : DifferentiableOn ℂ g (ball z₀ r) :=
        (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
          (ball_mem_nhds z₀ hr_pos)).mp ⟨hg_diffOn_punct, hg_cont⟩
      have hg_at : DifferentiableAt ℂ g z₀ := hg_diffOn.differentiableAt (ball_mem_nhds z₀ hr_pos)
      have hmd_g : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e₂.symm ∘ g ∘ e₁) x₀ := by
        have h1 := mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ x₀) he₁_src
        have h2 := mdifferentiableAt_iff_differentiableAt.mpr hg_at
        have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e₂.symm (g (e₁ x₀)) := by
          have hgx : g (e₁ x₀) = e₂ (f x₀) := by simp [g, e₁.left_inv he₁_src]
          rw [hgx]
          exact mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ (f x₀))
            (e₂.map_source he₂_src)
        exact MDifferentiableAt.comp x₀ h3 (MDifferentiableAt.comp x₀ h2 h1)
      refine hmd_g.congr_of_eventuallyEq ?_
      filter_upwards [e₁.open_source.mem_nhds he₁_src,
        f.continuous.continuousAt.preimage_mem_nhds (e₂.open_source.mem_nhds he₂_src)]
        with y hy₁ hy₂
      simp [g, Function.comp_apply, e₁.left_inv hy₁, e₂.left_inv hy₂]

/-! ### 2. Veech Symmetries, `SL(2, ℝ)` Typology, Torus Counterexample, and Cylinder Twists -/

/-- Orientation-preserving affine homeomorphism of `(X, ωf)` with linear derivative in
`GL⁺(2, ℝ)`. -/
structure AffineAutElem {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (ωf : OneForm X) where
  /-- Underlying homeomorphism `X ≃ₜ X`. -/
  homeo : X ≃ₜ X
  /-- Constant linear derivative in `GL (Fin 2) ℝ`. -/
  derivGL : GL (Fin 2) ℝ
  /-- Positive orientation (`0 < det derivGL`). -/
  det_pos : 0 < derivGL.val.det
  /-- Local affine coordinate property away from `oneFormZeroSet ωf`. -/
  isAffine : IsAffineOneFormHomeomorph ωf homeo derivGL

/-- Set of linear derivatives in `SL(2, ℝ)` of orientation-preserving affine homeomorphisms of
`(X, ωf)`. -/
def oneFormVeechSet {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ωf : OneForm X) : Set SL(2, ℝ) :=
  {A : SL(2, ℝ) | ∃ f : X ≃ₜ X, IsAffineOneFormHomeomorph ωf f
    (Matrix.SpecialLinearGroup.mapGL ℝ A)}

/-- Exhaustive typology for `A : SL(2, ℝ)` in terms of `Matrix.IsElliptic`, `Matrix.IsParabolic`,
and `Matrix.IsHyperbolic`. -/
theorem sl2_matrix_typology_trichotomy (A : SL(2, ℝ)) :
    A = 1 ∨ A = -1 ∨ A.1.IsElliptic ∨ A.1.IsParabolic ∨ A.1.IsHyperbolic := by
  have hdet : A.1.det = 1 := A.2
  rcases lt_trichotomy |A.1.trace| 2 with hlt | heq | hgt
  · exact Or.inr (Or.inr (Or.inl ((Matrix.isElliptic_iff_abs_trace_lt_two hdet).mpr hlt)))
  · by_cases h1 : A = 1
    · exact Or.inl h1
    · by_cases hm1 : A = -1
      · exact Or.inr (Or.inl hm1)
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))
        · rintro ⟨c, hc⟩
          have hcsq : c ^ 2 = 1 := by
            simpa [hdet, Matrix.det_diagonal, sq] using congrArg Matrix.det hc
          rcases sq_eq_one_iff.mp hcsq with rfl | rfl
          · exact h1 (Subtype.ext (by simpa using hc.symm))
          · apply hm1
            ext i j
            have hij := congrFun (congrFun hc.symm i) j
            fin_cases i <;> fin_cases j <;> simpa [Matrix.scalar_apply] using hij
        · rw [Matrix.discr_fin_two, hdet, mul_one, sub_eq_zero, ← sq_abs, heq]
          norm_num
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ((Matrix.isHyperbolic_iff_two_lt_abs_trace hdet).mpr hgt))))

/-- Concrete elliptic matrix `[[0, -2], [1/2, 0]] ∈ SL(2, ℝ)` of trace `0` and order `4` that
stabilizes the rectangular lattice `2ℤ × ℤ` while failing to lie in `SO(2, ℝ)`. -/
def ellipticNonIsometrySL2 : SL(2, ℝ) :=
  ⟨Matrix.of ![![0, (-2 : ℝ)], ![(1 / 2 : ℝ), 0]], by
    rw [Matrix.det_fin_two]; norm_num⟩

/-- Counterexample refuting any equivalence between `Matrix.IsElliptic` (`|tr A| < 2`) and
membership in `SO(2, ℝ)`: `ellipticNonIsometrySL2` stabilizes `2ℤ × ℤ` and is elliptic yet not in
`SO(2, ℝ)`, while `-1 ∈ SL(2, ℝ)` lies in `SO(2, ℝ)` yet is not elliptic. -/
theorem ellipticNonIsometryTorusCounterexample :
    ellipticNonIsometrySL2.1.IsElliptic ∧
      (∀ m n : ℤ, ∃ m' n' : ℤ,
        ellipticNonIsometrySL2.1.mulVec ![(2 * m : ℝ), (n : ℝ)] = ![(2 * m' : ℝ), (n' : ℝ)]) ∧
      ellipticNonIsometrySL2.1 ∉ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
      ((-1 : SL(2, ℝ)).1 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
        ¬ (-1 : SL(2, ℝ)).1.IsElliptic) := by
  refine ⟨?_, fun m n ↦ ⟨-n, m, ?_⟩, ?_, ?_, ?_⟩
  · rw [Matrix.isElliptic_iff_abs_trace_lt_two ellipticNonIsometrySL2.2]
    simp [ellipticNonIsometrySL2, Matrix.trace, Fin.sum_univ_two]
  · ext i; fin_cases i <;> (simp [ellipticNonIsometrySL2]; ring)
  · rw [mem_specialOrthogonalGroup_fin_two_iff]
    rintro ⟨a, b, _, hsim⟩
    have h01 := congrFun (congrFun hsim 0) 1
    have h10 := congrFun (congrFun hsim 1) 0
    simp [ellipticNonIsometrySL2] at h01 h10
    linarith
  · rw [mem_specialOrthogonalGroup_fin_two_iff]
    refine ⟨-1, 0, by norm_num, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [Matrix.isElliptic_iff_abs_trace_lt_two (-1 : SL(2, ℝ)).2]
    simp [Matrix.trace]

/-- Horizontal parabolic shear `h_t = [[1, t], [0, 1]] ∈ SL(2, ℝ)`. -/
def parabolicHoriz (t : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, t], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩

/-- Vertical parabolic shear `v_t = [[1, 0], [t, 1]] ∈ SL(2, ℝ)`. -/
def parabolicVert (t : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, 0], ![t, 1]], by rw [Matrix.det_fin_two]; simp⟩

@[simp]
theorem parabolicHoriz_zero : parabolicHoriz 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [parabolicHoriz]

@[simp]
theorem parabolicHoriz_mul (s t : ℝ) :
    parabolicHoriz s * parabolicHoriz t = parabolicHoriz (s + t) := by
  apply Subtype.ext
  change Matrix.of ![![(1 : ℝ), s], ![0, 1]] * Matrix.of ![![(1 : ℝ), t], ![0, 1]] =
    Matrix.of ![![(1 : ℝ), s + t], ![0, 1]]
  ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

@[simp]
theorem parabolicVert_zero : parabolicVert 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [parabolicVert]

@[simp]
theorem parabolicVert_mul (s t : ℝ) :
    parabolicVert s * parabolicVert t = parabolicVert (s + t) := by
  apply Subtype.ext
  change Matrix.of ![![(1 : ℝ), 0], ![s, 1]] * Matrix.of ![![(1 : ℝ), 0], ![t, 1]] =
    Matrix.of ![![(1 : ℝ), 0], ![s + t, 1]]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every nonzero horizontal parabolic shear `parabolicHoriz t` (`t ≠ 0`) satisfies
`Matrix.IsParabolic`. -/
theorem isParabolic_parabolicHoriz {t : ℝ} (ht : t ≠ 0) :
    (parabolicHoriz t).1.IsParabolic := by
  rw [Matrix.isParabolic_iff_of_upperTriangular (by simp [parabolicHoriz])]
  exact ⟨by simp [parabolicHoriz], by simpa [parabolicHoriz] using ht⟩

/-- Model flat cylinder `(ℝ / cℤ) × (0, h)` of circumference `c > 0`, height `h > 0`, and modulus
`μ = h / c`. -/
structure FlatCylinderParam where
  /-- Circumference `c > 0`. -/
  circumference : ℝ
  /-- Height `h > 0`. -/
  height : ℝ
  circumference_pos : 0 < circumference
  height_pos : 0 < height

namespace FlatCylinderParam

/-- Modulus `μ(C) = h / c` of a flat cylinder. -/
def modulus (C : FlatCylinderParam) : ℝ := C.height / C.circumference

theorem modulus_pos (C : FlatCylinderParam) : 0 < C.modulus :=
  div_pos C.height_pos C.circumference_pos

/-- Model topological carrier `AddCircle C.circumference × Ioo 0 C.height`. -/
abbrev ModelSpace (C : FlatCylinderParam) : Type :=
  AddCircle C.circumference × Set.Ioo (0 : ℝ) C.height

/-- Integer-twist Dehn homeomorphism `(x, y) ↦ (x + (m * c / h) * y, y)` on the closed cylinder
`AddCircle c × Icc 0 h`. -/
def closedDehnTwist (C : FlatCylinderParam) (m : ℤ) :
    (AddCircle C.circumference × Set.Icc (0 : ℝ) C.height) ≃ₜ
      (AddCircle C.circumference × Set.Icc (0 : ℝ) C.height) where
  toFun p := (p.1 + QuotientAddGroup.mk ((m : ℝ) * (C.circumference / C.height) * p.2.1), p.2)
  invFun p := (p.1 - QuotientAddGroup.mk ((m : ℝ) * (C.circumference / C.height) * p.2.1), p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by
    refine Continuous.prodMk ?_ continuous_snd
    exact continuous_fst.add (continuous_quotient_mk'.comp (by fun_prop))
  continuous_invFun := by
    refine Continuous.prodMk ?_ continuous_snd
    exact continuous_fst.sub (continuous_quotient_mk'.comp (by fun_prop))

/-- `closedDehnTwist C m` fixes both boundary components `y = 0` and `y = C.height` pointwise, and
its linear shear equals `(m : ℝ) / C.modulus`. -/
theorem closedDehnTwist_fixes_boundaries (C : FlatCylinderParam) (m : ℤ)
    (x : AddCircle C.circumference) :
    let h0 : (0 : ℝ) ∈ Set.Icc 0 C.height := ⟨le_rfl, C.height_pos.le⟩
    let hh : C.height ∈ Set.Icc 0 C.height := ⟨C.height_pos.le, le_rfl⟩
    C.closedDehnTwist m (x, ⟨0, h0⟩) = (x, ⟨0, h0⟩) ∧
      C.closedDehnTwist m (x, ⟨C.height, hh⟩) = (x, ⟨C.height, hh⟩) ∧
      (m : ℝ) * (C.circumference / C.height) = (m : ℝ) / C.modulus := by
  intro h0 hh
  refine ⟨?_, ?_, ?_⟩
  · simp [closedDehnTwist]
  · change (x + QuotientAddGroup.mk ((m : ℝ) * (C.circumference / C.height) * C.height),
        (⟨C.height, hh⟩ : Set.Icc (0 : ℝ) C.height)) = (x, ⟨C.height, hh⟩)
    have hmul : (m : ℝ) * (C.circumference / C.height) * C.height = m • C.circumference := by
      rw [zsmul_eq_mul]
      field_simp [C.height_pos.ne']
    rw [hmul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  · rw [modulus, div_div_eq_mul_div, mul_div_assoc]

end FlatCylinderParam

/-- **Commensurable-moduli parabolic twist glueing**: if a family of horizontal cylinders `{C_i}`
has commensurable moduli `μ_i` witnessed by `t > 0` and `m_i ≥ 1` with `t * C_i.modulus = m_i`,
then on every cylinder `C_i` the `m_i`-fold Dehn twist has identical parabolic derivative
`parabolicHoriz t ∈ SL(2, ℝ)` while fixing both boundary components pointwise. -/
theorem parabolicHoriz_of_commensurable_cylinders {ι : Type*} (C : ι → FlatCylinderParam)
    {t : ℝ} (ht : 0 < t) {m : ι → ℕ} (hm : ∀ i, 1 ≤ m i ∧ t * (C i).modulus = (m i : ℝ)) :
    (parabolicHoriz t).1.IsParabolic ∧
      ∀ i : ι, parabolicHoriz ((m i : ℝ) * ((C i).circumference / (C i).height)) =
        parabolicHoriz t := by
  refine ⟨isParabolic_parabolicHoriz ht.ne', fun i ↦ ?_⟩
  have hmod := (hm i).2
  have hpos := (C i).modulus_pos
  have ht_eq : (m i : ℝ) * ((C i).circumference / (C i).height) = t := by
    have h1 : (m i : ℝ) / (C i).modulus = t := (div_eq_iff hpos.ne').mpr hmod.symm
    rw [FlatCylinderParam.modulus, div_div_eq_mul_div] at h1
    rw [← mul_div_assoc]
    exact h1
  rw [ht_eq]

end Dynamics
