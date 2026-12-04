module

public import PaperLib.Optimization.ConservativeJacobian.DefinableClarkePath

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Definable Matrix Clarke Jacobians, Path-Differentiability, and Matrix Calculus

Extends `DefinableClarkePath` to vector-valued definable locally Lipschitz maps and develops
product, bilinear matrix-vector product, and matrix-inversion rules for conservative Jacobians:

- **Euclidean Clarke conservative gradient**:
  `Optimization.isDefinableSetValuedMapEucl_clarkeGradSubdiff` and
  `Optimization.isConservativeGradient_clarke_of_definable`.
- **Row-wise and full Clarke matrix Jacobians**: `Optimization.rowClarkeMatrixJacobian`,
  `Optimization.isDefinableSetValuedMap_rowClarkeMatrixJacobian`,
  `Optimization.isMatrixConservativeJacobian_rowClarke_of_definable`,
  `Optimization.clarkeMatrixJacobian_subset_rowClarkeMatrixJacobian`,
  `Optimization.isMatrixConservativeJacobian_clarke_of_definable`, and
  `Optimization.isPathDifferentiable_of_locallyLipschitz_definable`.
- **Product and matrix rules**: `Optimization.IsConservativeGradient.mul`,
  `Optimization.IsConservativeJacobian.clm_apply`, `Optimization.IsConservativeJacobian.mulVec`,
  and `Optimization.IsConservativeJacobian.matrix_inv`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Optimization

/-! ### 0. Euclidean Clarke Conservative Gradient -/

section EuclideanClarke

private noncomputable def clmCompCLE {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E' ≃L[ℝ] E) : (E →L[ℝ] F) ≃L[ℝ] (E' →L[ℝ] F) where
  toFun L := L.comp e.toContinuousLinearMap
  invFun M := M.comp e.symm.toContinuousLinearMap
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv L := by ext x; simp
  right_inv M := by ext x; simp
  continuous_toFun :=
    ((ContinuousLinearMap.compL ℝ E' E F).flip e.toContinuousLinearMap).continuous
  continuous_invFun :=
    ((ContinuousLinearMap.compL ℝ E E' F).flip e.symm.toContinuousLinearMap).continuous

private lemma clarkeJacobian_comp_cle {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E' ≃L[ℝ] E) (f : E → ℝ) (x : E') :
    VariationalAnalysis.clarkeJacobian (f ∘ e) x =
      (clmCompCLE e) '' VariationalAnalysis.clarkeJacobian f (e x) := by
  have hbg : VariationalAnalysis.bouligandJacobian (f ∘ e) x =
      (clmCompCLE e) '' VariationalAnalysis.bouligandJacobian f (e x) := by
    ext M; constructor
    · rintro ⟨u, hux, hud, huf⟩
      refine ⟨(clmCompCLE e).symm M, ?_, (clmCompCLE e).apply_symm_apply M⟩
      refine ⟨e ∘ u, (e.continuous.tendsto x).comp hux, fun k ↦ ?_, ?_⟩
      · have hud' : DifferentiableAt ℝ (f ∘ e) (e.symm (e (u k))) := by
          simpa using hud k
        have hd := hud'.comp (e (u k)) e.symm.differentiableAt
        have hEq : (f ∘ e) ∘ e.symm = f := by ext y; simp
        rwa [hEq] at hd
      · have hfd_eq : (fun k ↦ fderiv ℝ f ((e ∘ u) k)) =
            fun k ↦ (clmCompCLE e).symm (fderiv ℝ (f ∘ e) (u k)) := funext fun k ↦ by
          have hud' : HasFDerivAt (f ∘ e) (fderiv ℝ (f ∘ e) (u k)) (e.symm (e (u k))) := by
            simpa using (hud k).hasFDerivAt
          have hc := hud'.comp (e (u k)) e.symm.hasFDerivAt
          have hEq : (f ∘ e) ∘ e.symm = f := by ext y; simp
          rw [hEq] at hc
          exact hc.fderiv
        rw [hfd_eq]
        exact ((clmCompCLE e).symm.continuous.tendsto M).comp huf
    · rintro ⟨L, ⟨w, hwx, hwd, hwf⟩, rfl⟩
      refine ⟨e.symm ∘ w, ?_, fun k ↦ ?_, ?_⟩
      · simpa [Function.comp_def] using (e.symm.continuous.tendsto (e x)).comp hwx
      · have hwd' : DifferentiableAt ℝ f (e (e.symm (w k))) := by simpa using hwd k
        exact hwd'.comp (e.symm (w k)) e.differentiableAt
      · have hfd_eq : (fun k ↦ fderiv ℝ (f ∘ e) ((e.symm ∘ w) k)) =
            fun k ↦ clmCompCLE e (fderiv ℝ f (w k)) := funext fun k ↦ by
          have hwd' : HasFDerivAt f (fderiv ℝ f (w k)) (e (e.symm (w k))) := by
            simpa using (hwd k).hasFDerivAt
          have hc := hwd'.comp (e.symm (w k)) e.hasFDerivAt
          change fderiv ℝ (f ∘ e) (e.symm (w k)) = (fderiv ℝ f (w k)).comp e.toContinuousLinearMap
          exact hc.fderiv
        rw [hfd_eq]
        exact ((clmCompCLE e).continuous.tendsto L).comp hwf
  rw [VariationalAnalysis.clarkeJacobian_def, hbg, VariationalAnalysis.clarkeJacobian_def]
  exact ((clmCompCLE e).toLinearMap.image_convexHull _).symm

private lemma clarkeGradSubdiff_eq_image_clarkeGrad {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_lip : LocallyLipschitz f)
    (x : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.clarkeGradSubdiff f x =
      WithLp.toLp 2 '' clarkeGrad (fun y : Fin n → ℝ ↦ f (WithLp.toLp 2 y)) x.ofLp := by
  let ee : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let f_pi : (Fin n → ℝ) → ℝ := fun y ↦ f (WithLp.toLp 2 y)
  have hf_eq : f = f_pi ∘ ee := rfl
  have hloc_at : VariationalAnalysis.IsLocallyLipschitzAt f x := by
    obtain ⟨K, U, hU, hlip⟩ := hf_lip x
    exact ⟨(K : ℝ), K.coe_nonneg, U, hU, fun y hy z hz ↦ by
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hlip.dist_le_mul y hy z hz⟩
  have hsub_eq : VariationalAnalysis.clarkeSubdiff f x = VariationalAnalysis.clarkeJacobian f x :=
    (VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hloc_at).symm
  have hcj : VariationalAnalysis.clarkeJacobian f x =
      (clmCompCLE ee) '' VariationalAnalysis.clarkeJacobian f_pi (ee x) := by
    rw [hf_eq]; exact clarkeJacobian_comp_cle ee f_pi x
  have hpi_inner : ∀ w : Fin n → ℝ,
      clmCompCLE ee (piToCLM w) = innerSL ℝ (WithLp.toLp 2 w) := fun w ↦ by
    ext u
    change piToCLM w (ee u) = inner ℝ (WithLp.toLp 2 w) u
    rw [piToCLM_apply, PiLp.inner_apply]
    simp [ee, dotProduct, mul_comm]
  have hdual : ∀ g : EuclideanSpace ℝ (Fin n),
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g = innerSL ℝ g := fun g ↦ by
    ext u; rfl
  ext v
  rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff, hsub_eq, hcj]
  simp only [mem_image, mem_clarkeGrad_iff]
  constructor
  · rintro ⟨L, hL, hLv⟩
    refine ⟨clmToPi L, by rwa [piToCLM_clmToPi], ?_⟩
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [hdual, hdual, ← hpi_inner (clmToPi L), piToCLM_clmToPi]; exact hLv
  · rintro ⟨w, hw, rfl⟩
    exact ⟨piToCLM w, hw, hpi_inner w⟩

/-- For any locally Lipschitz `D`-definable function `f : EuclideanSpace ℝ (Fin n) → ℝ`, its Clarke
subdifferential gradient `VariationalAnalysis.clarkeGradSubdiff f` is `D`-definable as a
set-valued map. -/
theorem isDefinableSetValuedMapEucl_clarkeGradSubdiff {D : Real.OMinimalStructure} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_lip : LocallyLipschitz f)
    (hf_def : D.IsDefinableFun Set.univ (fun x : Fin n → ℝ ↦ f (WithLp.toLp 2 x))) :
    IsDefinableSetValuedMapEucl D (VariationalAnalysis.clarkeGradSubdiff f) := by
  have heq : VariationalAnalysis.clarkeGradSubdiff f =
      fun x ↦ WithLp.toLp 2 '' clarkeGrad (fun y : Fin n → ℝ ↦ f (WithLp.toLp 2 y)) x.ofLp :=
    funext (clarkeGradSubdiff_eq_image_clarkeGrad hf_lip)
  rw [heq]
  exact isDefinableSetValuedMapEucl_toLp_image_iff.2 (isDefinableSetValuedMap_clarkeGrad hf_def)

/-- **Bolte–Pauwels Definable Clarke Theorem (Euclidean Conservative Gradient)**: every locally
Lipschitz `D`-definable function `f : EuclideanSpace ℝ (Fin n) → ℝ` admits its Clarke
subdifferential gradient `VariationalAnalysis.clarkeGradSubdiff f` as a conservative gradient. -/
theorem isConservativeGradient_clarke_of_definable {D : Real.OMinimalStructure} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_lip : LocallyLipschitz f)
    (hf_def : D.IsDefinableFun Set.univ (fun x : Fin n → ℝ ↦ f (WithLp.toLp 2 x))) :
    IsConservativeGradient f (VariationalAnalysis.clarkeGradSubdiff f) := by
  let ee : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let f_pi : (Fin n → ℝ) → ℝ := fun x ↦ f (WithLp.toLp 2 x)
  have hf_pi_lip : LocallyLipschitz f_pi :=
    hf_lip.comp ee.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz
  have hcons_pi : IsConservativeJacobian f_pi (VariationalAnalysis.clarkeJacobian f_pi) :=
    isConservativeJacobian_clarke_of_definable hf_pi_lip hf_def
  rw [isConservativeGradient_iff_isConservativeJacobian]
  have hsub_eq : ∀ x, VariationalAnalysis.clarkeSubdiff f x =
      VariationalAnalysis.clarkeJacobian f x := fun x ↦ by
    obtain ⟨K, U, hU, hlip⟩ := hf_lip x
    exact (VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff ⟨(K : ℝ), K.coe_nonneg, U, hU,
      fun y hy z hz ↦ by
        simpa only [dist_eq_norm, Real.norm_eq_abs] using hlip.dist_le_mul y hy z hz⟩).symm
  have hdual : ∀ g : EuclideanSpace ℝ (Fin n),
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g = innerSL ℝ g := fun g ↦ by
    ext u; rfl
  have himg : (fun x ↦ innerSL ℝ '' VariationalAnalysis.clarkeGradSubdiff f x) =
      VariationalAnalysis.clarkeJacobian f := by
    ext x L
    simp only [mem_image, VariationalAnalysis.mem_clarkeGradSubdiff_iff, hsub_eq]
    refine ⟨fun ⟨v, hv, hL⟩ ↦ hL ▸ hv, fun hL ↦ ⟨(InnerProductSpace.toDual ℝ _).symm L, ?_, ?_⟩⟩
    · rw [← hdual, LinearIsometryEquiv.apply_symm_apply]; exact hL
    · rw [← hdual, LinearIsometryEquiv.apply_symm_apply]
  rw [himg]
  have hf_eq : f = f_pi ∘ ee := rfl
  have hcj_eq : VariationalAnalysis.clarkeJacobian f =
      fun x ↦ (clmCompCLE ee) '' VariationalAnalysis.clarkeJacobian f_pi (ee x) :=
    funext fun x ↦ by rw [hf_eq]; exact clarkeJacobian_comp_cle ee f_pi x
  rw [hcj_eq]
  refine ⟨fun x ↦ (hcons_pi.1 (ee x)).image _, ?_, ?_, ?_⟩
  · intro x₀
    obtain ⟨U, hU, M, hM⟩ := hcons_pi.2.1 (ee x₀)
    refine ⟨ee ⁻¹' U, ee.continuous.continuousAt.preimage_mem_nhds hU,
      max M 0 * ‖ee.toContinuousLinearMap‖, fun x hx L hL ↦ ?_⟩
    obtain ⟨L₀, hL₀, rfl⟩ := hL
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((hM _ hx L₀ hL₀).trans (le_max_left M 0)) (norm_nonneg _))
  · have hpre : {p : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) |
          p.2 ∈ (clmCompCLE ee) '' VariationalAnalysis.clarkeJacobian f_pi (ee p.1)} =
        (fun p ↦ (ee p.1, (clmCompCLE ee).symm p.2)) ⁻¹'
          {q : (Fin n → ℝ) × ((Fin n → ℝ) →L[ℝ] ℝ) |
            q.2 ∈ VariationalAnalysis.clarkeJacobian f_pi q.1} := by
      ext ⟨x, M⟩; simp only [mem_ofPred_eq, mem_preimage, mem_image]
      exact ⟨fun ⟨L, hL, hLM⟩ ↦ by rwa [← hLM, (clmCompCLE ee).symm_apply_apply],
        fun hM ↦ ⟨(clmCompCLE ee).symm M, hM, (clmCompCLE ee).apply_symm_apply M⟩⟩
    rw [hpre]
    exact hcons_pi.2.2.1.preimage
      ((ee.continuous.comp continuous_fst).prodMk
        ((clmCompCLE ee).symm.continuous.comp continuous_snd))
  · intro ρ hρ
    have hρ_pi : IsACPath (ee ∘ ρ) :=
      hρ.comp_lipschitzOnWith ee.toContinuousLinearMap.lipschitzWith.lipschitzOnWith
        (mapsTo_univ _ _)
    filter_upwards [hcons_pi.2.2.2 (ee ∘ ρ) hρ_pi] with t ⟨hd, hc⟩
    refine ⟨hd, fun hρt M hM ↦ ?_⟩
    obtain ⟨L, hL, rfl⟩ := hM
    have hρ_pi_t : DifferentiableAt ℝ (ee ∘ ρ) t := ee.differentiableAt.comp t hρt
    have hd_pi : deriv (ee ∘ ρ) t = ee (deriv ρ t) :=
      (HasFDerivAt.comp_hasDerivAt t ee.toContinuousLinearMap.hasFDerivAt hρt.hasDerivAt).deriv
    change deriv (f_pi ∘ ee ∘ ρ) t = L (ee (deriv ρ t))
    rw [hc hρ_pi_t L hL, hd_pi]

end EuclideanClarke

/-! ### 1. Matrix Helpers and Row-Wise Clarke Jacobian -/

section MatrixHelpers

private noncomputable def matrixToCLM (n m : ℕ) :
    Matrix (Fin m) (Fin n) ℝ ≃L[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

private lemma matrixToCLM_apply {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    matrixToCLM n m A v = A *ᵥ v := rfl

private lemma matrixToCLM_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matrixToCLM n n (A * B) = matrixToCLM n n A * matrixToCLM n n B := by
  ext v i; simp [matrixToCLM_apply, Matrix.mulVec_mulVec]

private lemma matrixToCLM_one {n : ℕ} :
    matrixToCLM n n (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext v i; simp [matrixToCLM_apply]

private lemma matrixToCLM_eq_toLin' {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixToCLM n m A = (Matrix.toLin' A).toContinuousLinearMap := rfl

/-- Continuous linear equivalence flattening `Matrix (Fin m) (Fin n) ℝ` to
`Fin (m * n) → ℝ` via `finProdFinEquiv`. -/
noncomputable def flattenMatrixCLE (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ ≃L[ℝ] (Fin (m * n) → ℝ) where
  toFun A k := A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v := Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by ext i j; simp
  right_inv v := by
    ext k
    change v (finProdFinEquiv (finProdFinEquiv.symm k)) = v k
    rw [Equiv.apply_symm_apply]
  continuous_toFun := continuous_pi fun k ↦
    (continuous_apply (finProdFinEquiv.symm k).2).comp
      (continuous_apply (finProdFinEquiv.symm k).1)
  continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_apply (finProdFinEquiv (i, j))

/-- Row-wise Clarke generalized matrix Jacobian of `φ : (Fin n → ℝ) → (Fin m → ℝ)`: matrices
whose `i`-th row belongs to the scalar Clarke gradient `clarkeGrad (fun y ↦ φ y i) x`. -/
noncomputable def rowClarkeMatrixJacobian {n m : ℕ} (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A | ∀ i : Fin m, A i ∈ clarkeGrad (fun y ↦ φ y i) x}

/-- Definitional unfolding of `Optimization.rowClarkeMatrixJacobian`. -/
theorem rowClarkeMatrixJacobian_def {n m : ℕ} (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) :
    rowClarkeMatrixJacobian φ x = {A | ∀ i : Fin m, A i ∈ clarkeGrad (fun y ↦ φ y i) x} :=
  rfl

/-- Membership characterization of `Optimization.rowClarkeMatrixJacobian`. -/
@[simp, grind =]
theorem mem_rowClarkeMatrixJacobian_iff {n m : ℕ} {φ : (Fin n → ℝ) → (Fin m → ℝ)}
    {x : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ rowClarkeMatrixJacobian φ x ↔ ∀ i : Fin m, A i ∈ clarkeGrad (fun y ↦ φ y i) x :=
  Iff.rfl

/-- If every coordinate function `fun x ↦ φ x i` is `D`-definable, then
`rowClarkeMatrixJacobian φ` (flattened via `flattenMatrixCLE m n`) is a `D`-definable
set-valued map. -/
theorem isDefinableSetValuedMap_rowClarkeMatrixJacobian {D : Real.OMinimalStructure}
    {n m : ℕ} {φ : (Fin n → ℝ) → (Fin m → ℝ)}
    (hφ_def : ∀ i : Fin m, D.IsDefinableFun Set.univ (fun x ↦ φ x i)) :
    IsDefinableSetValuedMap D
      (fun x ↦ flattenMatrixCLE m n '' rowClarkeMatrixJacobian φ x) := by
  rw [isDefinableSetValuedMap_iff]
  have hrow : ∀ i : Fin m, D.IsDefinable {z : Fin (n + m * n) → ℝ |
      (fun j : Fin n ↦ Real.OMinimalStructure.splitRight z (finProdFinEquiv (i, j))) ∈
        clarkeGrad (fun y ↦ φ y i) (Real.OMinimalStructure.splitLeft z)} := fun i ↦ by
    let σ : Fin (n + n) → Fin (n + m * n) :=
      Fin.addCases (fun a ↦ Fin.castAdd (m * n) a)
        (fun b ↦ Fin.natAdd n (finProdFinEquiv (i, b)))
    refine ((isDefinableSetValuedMap_clarkeGrad (hφ_def i)).preimage_coord σ).of_eq
      (Set.ext fun z ↦ ?_)
    have hL : Real.OMinimalStructure.splitLeft (z ∘ σ) =
        Real.OMinimalStructure.splitLeft z := by
      ext a; change z (Fin.addCases _ _ (Fin.castAdd n a)) = z (Fin.castAdd (m * n) a)
      rw [Fin.addCases_left]
    have hR : Real.OMinimalStructure.splitRight (z ∘ σ) =
        fun j ↦ Real.OMinimalStructure.splitRight z (finProdFinEquiv (i, j)) := by
      ext b
      change z (Fin.addCases _ _ (Fin.natAdd n b)) =
        z (Fin.natAdd n (finProdFinEquiv (i, b)))
      rw [Fin.addCases_right]
    change Real.OMinimalStructure.splitRight (z ∘ σ) ∈
        clarkeGrad (fun y ↦ φ y i) (Real.OMinimalStructure.splitLeft (z ∘ σ)) ↔ _
    rw [hL, hR]; rfl
  refine (Real.OMinimalStructure.IsDefinable.iInter_fin hrow).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_iInter, mem_ofPred_eq, mem_image]
  constructor
  · intro hz
    refine ⟨(flattenMatrixCLE m n).symm (Real.OMinimalStructure.splitRight z), fun i ↦ ?_,
      (flattenMatrixCLE m n).apply_symm_apply _⟩
    exact hz i
  · rintro ⟨A, hA, hAz⟩ i
    have h1 : ∀ j : Fin n, Real.OMinimalStructure.splitRight z (finProdFinEquiv (i, j)) =
        A i j := fun j ↦ by
      have hk := congrFun hAz (finProdFinEquiv (i, j))
      have hk' : A (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
          (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 =
          Real.OMinimalStructure.splitRight z (finProdFinEquiv (i, j)) := hk
      rw [Equiv.symm_apply_apply] at hk'
      exact hk'.symm
    have hrow_eq : (fun j : Fin n ↦
        Real.OMinimalStructure.splitRight z (finProdFinEquiv (i, j))) = A i := funext h1
    rw [hrow_eq]; exact hA i

end MatrixHelpers

/-! ### 2. Definable Clarke Matrix Jacobian and Path-Differentiability -/

section VectorDefinableClarke

/-- Every locally Lipschitz `D`-definable map `φ : (Fin n → ℝ) → (Fin m → ℝ)` admits its
`D`-definable row-wise Clarke generalized Jacobian `rowClarkeMatrixJacobian φ` as a matrix
conservative Jacobian. -/
theorem isMatrixConservativeJacobian_rowClarke_of_definable {D : Real.OMinimalStructure}
    {n m : ℕ} {φ : (Fin n → ℝ) → (Fin m → ℝ)} (hφ_lip : LocallyLipschitz φ)
    (hφ_def : ∀ i : Fin m, D.IsDefinableFun Set.univ (fun x ↦ φ x i)) :
    IsMatrixConservativeJacobian φ (rowClarkeMatrixJacobian φ) := by
  have hrow_lip : ∀ i : Fin m, LocallyLipschitz (fun x ↦ φ x i) := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin m ↦ ℝ) i).lipschitzWith.locallyLipschitz.comp hφ_lip
  have hcons : ∀ i : Fin m,
      IsConservativeJacobian (fun x ↦ φ x i) (VariationalAnalysis.clarkeJacobian (fun x ↦ φ x i)) :=
    fun i ↦ isConservativeJacobian_clarke_of_definable (hrow_lip i) (hφ_def i)
  rw [isMatrixConservativeJacobian_iff_isConservativeJacobian]
  refine ⟨fun x ↦ ?_, ?_, ?_, ?_⟩
  · choose Ls hLs using fun i : Fin m ↦ (hcons i).1 x
    let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i ↦ clmToPi (Ls i)
    refine ⟨matrixToCLM n m A, A, fun i ↦ ?_, rfl⟩
    change clmToPi (Ls i) ∈ clarkeGrad (fun y ↦ φ y i) x
    rw [mem_clarkeGrad_iff, piToCLM_clmToPi]; exact hLs i
  · intro x₀
    choose Ui hUi Mi hMi using fun i : Fin m ↦ (hcons i).2.1 x₀
    refine ⟨⋂ i : Fin m, Ui i, Filter.iInter_mem.2 hUi, ∑ i : Fin m, max (Mi i) 0,
      fun x hx L hL ↦ ?_⟩
    obtain ⟨A, hA, rfl⟩ := hL
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
      fun v ↦ ?_
    refine (pi_norm_le_iff_of_nonneg
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (norm_nonneg v))).2 fun i ↦ ?_
    have hi_le : ‖piToCLM (A i)‖ ≤ max (Mi i) 0 :=
      (hMi i x (mem_iInter.1 hx i) (piToCLM (A i)) (hA i)).trans (le_max_left _ _)
    have hval : ((Matrix.toLin' A).toContinuousLinearMap v) i = piToCLM (A i) v := by
      rw [← matrixToCLM_eq_toLin', matrixToCLM_apply, piToCLM_apply]; rfl
    change ‖((Matrix.toLin' A).toContinuousLinearMap v) i‖ ≤ _
    rw [hval]
    calc
      ‖piToCLM (A i) v‖ ≤ ‖piToCLM (A i)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ max (Mi i) 0 * ‖v‖ := mul_le_mul_of_nonneg_right hi_le (norm_nonneg v)
      _ ≤ (∑ j : Fin m, max (Mi j) 0) * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ ↦ le_max_right (Mi j) 0) (Finset.mem_univ i))
            (norm_nonneg v)
  · refine isSeqClosed_iff_isClosed.1 fun p_seq ⟨x, L⟩ hp_mem hp_lim ↦ ?_
    let A := (matrixToCLM n m).symm L
    have hA_lim : Tendsto (fun k ↦ (matrixToCLM n m).symm (p_seq k).2) atTop (𝓝 A) :=
      ((matrixToCLM n m).symm.continuous.tendsto L).comp
        ((continuous_snd.tendsto (x, L)).comp hp_lim)
    refine ⟨A, fun i ↦ ?_, (matrixToCLM n m).apply_symm_apply L⟩
    choose A_seq hA_row hA_eq using hp_mem
    have hpi_lim : Tendsto (fun k ↦ piToCLM ((A_seq k) i)) atTop (𝓝 (piToCLM (A i))) := by
      have hAi : Tendsto (fun k ↦ (A_seq k) i) atTop (𝓝 (A i)) := by
        have heq : (fun k ↦ (A_seq k) i) =
            fun k ↦ ((matrixToCLM n m).symm (p_seq k).2) i :=
          funext fun k ↦ by
            have hk : matrixToCLM n m (A_seq k) = (p_seq k).2 := hA_eq k
            rw [← hk, (matrixToCLM n m).symm_apply_apply]
        rw [heq]; exact (continuous_apply i).continuousAt.tendsto.comp hA_lim
      exact ((clmToPiCLE n).symm.continuous.tendsto (A i)).comp hAi
    have hx_lim : Tendsto (fun k ↦ (p_seq k).1) atTop (𝓝 x) :=
      (continuous_fst.tendsto (x, L)).comp hp_lim
    exact (hcons i).2.2.1.mem_of_tendsto (hx_lim.prodMk_nhds hpi_lim)
      (.of_forall fun k ↦ hA_row k i)
  · intro ρ hρ
    have hφρ_ac : IsACPath (φ ∘ ρ) := hρ.comp_locallyLipschitz hφ_lip
    have hae_rows : ∀ᵐ t ∂(volume.restrict (Icc 0 1)),
        ∀ i : Fin m, DifferentiableAt ℝ (fun s ↦ φ (ρ s) i) t ∧
          (DifferentiableAt ℝ ρ t → ∀ L ∈ VariationalAnalysis.clarkeJacobian (fun y ↦ φ y i) (ρ t),
            deriv (fun s ↦ φ (ρ s) i) t = L (deriv ρ t)) :=
      ae_all_iff.2 fun i ↦ (hcons i).2.2.2 ρ hρ
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).2 hφρ_ac.ae_differentiableAt,
      hae_rows] with t hφρt hrows
    refine ⟨hφρt, fun hρt L hL ↦ ?_⟩
    obtain ⟨A, hA, rfl⟩ := hL
    have hderiv_pi : HasDerivAt (φ ∘ ρ) (A *ᵥ deriv ρ t) t := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      have hi := (hrows i).2 hρt (piToCLM (A i)) (hA i)
      have hval : (A *ᵥ deriv ρ t) i = piToCLM (A i) (deriv ρ t) := by
        rw [piToCLM_apply]; rfl
      rw [hval, ← hi]
      exact (hrows i).1.hasDerivAt
    exact hderiv_pi.deriv

/-- Every element of `clarkeMatrixJacobian φ x` belongs to `rowClarkeMatrixJacobian φ x`. -/
theorem clarkeMatrixJacobian_subset_rowClarkeMatrixJacobian {n m : ℕ}
    (φ : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    clarkeMatrixJacobian φ x ⊆ rowClarkeMatrixJacobian φ x := by
  intro A hA i
  let π_i : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let compProj : ((Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) :=
    { toFun := fun L ↦ π_i.comp L
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hcomp_bg : compProj '' VariationalAnalysis.bouligandJacobian φ x ⊆
      VariationalAnalysis.bouligandJacobian (fun y ↦ φ y i) x := by
    rintro _ ⟨L, ⟨u, hux, hud, huf⟩, rfl⟩
    refine ⟨u, hux, fun k ↦ π_i.differentiableAt.comp (u k) (hud k), ?_⟩
    have hfd : (fun k ↦ fderiv ℝ (fun y ↦ φ y i) (u k)) =
        fun k ↦ π_i.comp (fderiv ℝ φ (u k)) := funext fun k ↦
      (π_i.hasFDerivAt.comp (u k) (hud k).hasFDerivAt).fderiv
    rw [hfd]
    have hcont : Continuous compProj :=
      (ContinuousLinearMap.compL ℝ (Fin n → ℝ) (Fin m → ℝ) ℝ π_i).continuous
    exact (hcont.tendsto L).comp huf
  have hclarke_in : compProj (matrixToCLM n m A) ∈
      VariationalAnalysis.clarkeJacobian (fun y ↦ φ y i) x := by
    have h1 : matrixToCLM n m A ∈
        convexHull ℝ (VariationalAnalysis.bouligandJacobian φ x) := by
      rw [matrixToCLM_eq_toLin', ← VariationalAnalysis.clarkeJacobian_def]
      exact hA
    rw [VariationalAnalysis.clarkeJacobian_def]
    exact convexHull_mono hcomp_bg (compProj.image_convexHull _ ▸ mem_image_of_mem compProj h1)
  have hpi_eq : compProj (matrixToCLM n m A) = piToCLM (A i) := by
    ext v; simp [compProj, π_i, matrixToCLM_apply, piToCLM_apply, Matrix.mulVec]
  change piToCLM (A i) ∈ VariationalAnalysis.clarkeJacobian (fun y ↦ φ y i) x
  rwa [← hpi_eq]

/-- **Bolte–Pauwels Definable Clarke Theorem (Matrix Conservative Jacobian)**: every locally
Lipschitz `D`-definable map `φ : (Fin n → ℝ) → (Fin m → ℝ)` admits its Clarke matrix Jacobian
`clarkeMatrixJacobian φ` as a matrix conservative Jacobian. -/
theorem isMatrixConservativeJacobian_clarke_of_definable {D : Real.OMinimalStructure}
    {n m : ℕ} {φ : (Fin n → ℝ) → (Fin m → ℝ)} (hφ_lip : LocallyLipschitz φ)
    (hφ_def : ∀ i : Fin m, D.IsDefinableFun Set.univ (fun x ↦ φ x i)) :
    IsMatrixConservativeJacobian φ (clarkeMatrixJacobian φ) := by
  have hrow := isMatrixConservativeJacobian_rowClarke_of_definable hφ_lip hφ_def
  rw [isMatrixConservativeJacobian_iff_isConservativeJacobian] at hrow ⊢
  have himg : (fun x ↦ (fun A ↦ (Matrix.toLin' A).toContinuousLinearMap) ''
        clarkeMatrixJacobian φ x) =
      VariationalAnalysis.clarkeJacobian φ := by
    ext x L; simp only [mem_image, mem_clarkeMatrixJacobian_iff]
    refine ⟨fun ⟨A, hA, hAL⟩ ↦ hAL ▸ hA, fun hL ↦ ⟨(matrixToCLM n m).symm L, ?_,
      (matrixToCLM n m).apply_symm_apply L⟩⟩
    rw [← matrixToCLM_eq_toLin', (matrixToCLM n m).apply_symm_apply]
    exact hL
  rw [himg]
  refine ⟨fun x ↦ ?_, fun x₀ ↦ ?_, ?_, fun ρ hρ ↦ ?_⟩
  · obtain ⟨_, U, hU, hlip⟩ := hφ_lip x
    exact VariationalAnalysis.nonempty_clarkeJacobian hU hlip
  · obtain ⟨K, U, hU, hlip⟩ := hφ_lip x₀
    exact ⟨interior U, interior_mem_nhds.2 hU, (K : ℝ), fun y hy L hL ↦
      VariationalAnalysis.norm_le_of_mem_clarkeJacobian
        (Filter.mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset) hlip hL⟩
  · refine isSeqClosed_iff_isClosed.1 fun p_seq ⟨x, L⟩ hp_mem hp_lim ↦ ?_
    obtain ⟨_, U, hU, hlip⟩ := hφ_lip x
    exact VariationalAnalysis.mem_clarkeJacobian_of_tendsto hU hlip
      ((continuous_fst.tendsto (x, L)).comp hp_lim) hp_mem
      ((continuous_snd.tendsto (x, L)).comp hp_lim)
  · filter_upwards [hrow.2.2.2 ρ hρ] with t ⟨hd, hc⟩
    refine ⟨hd, fun hρt L hL ↦ ?_⟩
    have hA_cl : (matrixToCLM n m).symm L ∈ clarkeMatrixJacobian φ (ρ t) := by
      rw [mem_clarkeMatrixJacobian_iff, ← matrixToCLM_eq_toLin',
        (matrixToCLM n m).apply_symm_apply]
      exact hL
    have hA_row : (matrixToCLM n m).symm L ∈ rowClarkeMatrixJacobian φ (ρ t) :=
      clarkeMatrixJacobian_subset_rowClarkeMatrixJacobian φ (ρ t) hA_cl
    exact hc hρt L ⟨(matrixToCLM n m).symm L, hA_row, (matrixToCLM n m).apply_symm_apply L⟩

/-- Every locally Lipschitz `D`-definable map `φ : (Fin n → ℝ) → (Fin m → ℝ)` is
path-differentiable. -/
theorem isPathDifferentiable_of_locallyLipschitz_definable {D : Real.OMinimalStructure}
    {n m : ℕ} {φ : (Fin n → ℝ) → (Fin m → ℝ)} (hφ_lip : LocallyLipschitz φ)
    (hφ_def : ∀ i : Fin m, D.IsDefinableFun Set.univ (fun x ↦ φ x i)) :
    IsPathDifferentiable φ :=
  ⟨_, isMatrixConservativeJacobian_iff_isConservativeJacobian.1
    (isMatrixConservativeJacobian_clarke_of_definable hφ_lip hφ_def)⟩

end VectorDefinableClarke

/-! ### 3. Product, Matrix-Vector Product, and Matrix Inversion Conservative Jacobians -/

section ProductAndInvRules

/-- Product rule for conservative gradients on a finite-dimensional inner-product space. -/
theorem IsConservativeGradient.mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ₁ φ₂ : E → ℝ} {J₁ J₂ : E → Set E}
    (h₁_lip : LocallyLipschitz φ₁) (h₂_lip : LocallyLipschitz φ₂)
    (h₁ : IsConservativeGradient φ₁ J₁) (h₂ : IsConservativeGradient φ₂ J₂) :
    IsConservativeGradient (fun x ↦ φ₁ x * φ₂ x)
      (fun x ↦ {φ₂ x • v₁ + φ₁ x • v₂ | (v₁ ∈ J₁ x) (v₂ ∈ J₂ x)}) := by
  rw [isConservativeGradient_iff_isConservativeJacobian] at h₁ h₂ ⊢
  let mulR : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
  have hmul_cd : ContDiff ℝ 1 mulR := contDiff_fst.mul contDiff_snd
  have hmul_jac := isConservativeJacobian_of_contDiff hmul_cd
  have hprod_jac := h₁.prodMk h₂
  have hcomp := hprod_jac.comp (h₁_lip.prodMk h₂_lip) hmul_jac
  have himg : (fun x : E ↦ innerSL ℝ '' {φ₂ x • v₁ + φ₁ x • v₂ | (v₁ ∈ J₁ x) (v₂ ∈ J₂ x)}) =
      fun x : E ↦ {B.comp A | (B ∈ ({fderiv ℝ mulR (φ₁ x, φ₂ x)} : Set _))
        (A ∈ {L₁.prod L₂ | (L₁ ∈ innerSL ℝ '' J₁ x) (L₂ ∈ innerSL ℝ '' J₂ x)})} := by
    ext x L; simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
    have hfd_mul : ∀ (p q : ℝ × ℝ), fderiv ℝ mulR p q = p.2 * q.1 + p.1 * q.2 := fun p q ↦ by
      have hfd : HasFDerivAt mulR
          (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).mul
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
      rw [hfd.fderiv]; simp; ring
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, rfl⟩
      refine ⟨fderiv ℝ mulR (φ₁ x, φ₂ x), rfl, (innerSL ℝ v₁).prod (innerSL ℝ v₂),
        ⟨innerSL ℝ v₁, ⟨v₁, hv₁, rfl⟩, innerSL ℝ v₂, ⟨v₂, hv₂, rfl⟩, rfl⟩, ?_⟩
      ext h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        innerSL_apply_apply, hfd_mul]
      rw [inner_add_left, inner_smul_left, inner_smul_left]; simp
    · rintro ⟨_, rfl, _, ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, rfl⟩, rfl⟩
      refine ⟨φ₂ x • v₁ + φ₁ x • v₂, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, ?_⟩
      ext h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        innerSL_apply_apply, hfd_mul]
      rw [inner_add_left, inner_smul_left, inner_smul_left]; simp
  change IsConservativeJacobian (mulR ∘ fun x ↦ (φ₁ x, φ₂ x)) _
  rw [himg]; exact hcomp

/-- Bilinear application rule for conservative Jacobians on finite-dimensional spaces: if
`M : E → (F →L[ℝ] G)` and `v : E → F` are locally Lipschitz with conservative Jacobians `JM` and
`Jv`, then `x ↦ M x (v x)` admits `L_M(·)(v x) + M x (L_v(·))` as a conservative Jacobian. -/
theorem IsConservativeJacobian.clm_apply {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {M : E → (F →L[ℝ] G)} {v : E → F}
    {JM : E → Set (E →L[ℝ] (F →L[ℝ] G))} {Jv : E → Set (E →L[ℝ] F)}
    (hM_lip : LocallyLipschitz M) (hv_lip : LocallyLipschitz v)
    (hM : IsConservativeJacobian M JM) (hv : IsConservativeJacobian v Jv) :
    IsConservativeJacobian (fun x ↦ M x (v x))
      (fun x ↦ {(ContinuousLinearMap.apply ℝ G (v x)).comp LM + (M x).comp Lv |
        (LM ∈ JM x) (Lv ∈ Jv x)}) := by
  let ev : (F →L[ℝ] G) × F → G := fun p ↦ p.1 p.2
  have hev_bilin : IsBoundedBilinearMap ℝ ev := isBoundedBilinearMap_apply
  have hev_cd : ContDiff ℝ 1 ev := hev_bilin.contDiff
  have hev_jac := isConservativeJacobian_of_contDiff hev_cd
  have hcomp := (hM.prodMk hv).comp (hM_lip.prodMk hv_lip) hev_jac
  have himg : (fun x : E ↦
        {(ContinuousLinearMap.apply ℝ G (v x)).comp LM + (M x).comp Lv |
          (LM ∈ JM x) (Lv ∈ Jv x)}) =
      fun x : E ↦ {B.comp A | (B ∈ ({fderiv ℝ ev (M x, v x)} : Set _))
        (A ∈ {LM.prod Lv | (LM ∈ JM x) (Lv ∈ Jv x)})} := by
    ext x L; simp only [mem_ofPred_eq, mem_singleton_iff]
    have hfd_ev : ∀ p q : (F →L[ℝ] G) × F, fderiv ℝ ev p q = p.1 q.2 + q.1 p.2 := fun p q ↦ by
      rw [(hev_bilin.hasFDerivAt p).fderiv]; rfl
    refine ⟨?_, ?_⟩
    · rintro ⟨LM, hLM, Lv, hLv, rfl⟩
      refine ⟨fderiv ℝ ev (M x, v x), rfl, LM.prod Lv, ⟨LM, hLM, Lv, hLv, rfl⟩, ?_⟩
      ext h; simp [hfd_ev, add_comm]
    · rintro ⟨_, rfl, _, ⟨LM, hLM, Lv, hLv, rfl⟩, rfl⟩
      exact ⟨LM, hLM, Lv, hLv, by ext h; simp [hfd_ev, add_comm]⟩
  change IsConservativeJacobian (ev ∘ fun x ↦ (M x, v x)) _
  rw [himg]; exact hcomp

/-- Matrix-vector product rule for conservative Jacobians via
`Matrix.toLin'.toContinuousLinearMap` on `(Fin n → ℝ) →L[ℝ] (Fin m → ℝ)`. -/
theorem IsConservativeJacobian.mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m n : ℕ}
    {M : E → Matrix (Fin m) (Fin n) ℝ} {v : E → (Fin n → ℝ)}
    {JM : E → Set (E →L[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin m → ℝ)))}
    {Jv : E → Set (E →L[ℝ] (Fin n → ℝ))}
    (hM_lip : LocallyLipschitz (fun x ↦ (Matrix.toLin' (M x)).toContinuousLinearMap))
    (hv_lip : LocallyLipschitz v)
    (hM : IsConservativeJacobian (fun x ↦ (Matrix.toLin' (M x)).toContinuousLinearMap) JM)
    (hv : IsConservativeJacobian v Jv) :
    IsConservativeJacobian (fun x ↦ M x *ᵥ v x)
      (fun x ↦ {(ContinuousLinearMap.apply ℝ (Fin m → ℝ) (v x)).comp LM +
        (Matrix.toLin' (M x)).toContinuousLinearMap.comp Lv | (LM ∈ JM x) (Lv ∈ Jv x)}) :=
  hM.clm_apply hM_lip hv_lip hv

private lemma matrixToCLM_inv_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) :
    matrixToCLM n n A⁻¹ = Ring.inverse (matrixToCLM n n A) := by
  let u : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))ˣ :=
    ⟨matrixToCLM n n A, matrixToCLM n n A⁻¹,
      by rw [← matrixToCLM_mul, Matrix.mul_nonsing_inv A hA, matrixToCLM_one],
      by rw [← matrixToCLM_mul, Matrix.nonsing_inv_mul A hA, matrixToCLM_one]⟩
  have hu : (u : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = matrixToCLM n n A := rfl
  rw [← hu, Ring.inverse_unit u]
  rfl

/-- Matrix-inversion rule for conservative Jacobians on finite-dimensional spaces: if
`Q : E → Matrix (Fin n) (Fin n) ℝ` is pointwise invertible (`∀ x, IsUnit (Q x).det`) and
`Q_op x := (Matrix.toLin' (Q x)).toContinuousLinearMap` is locally Lipschitz with conservative
Jacobian `JQ`, then `x ↦ (Matrix.toLin' (Q x)⁻¹).toContinuousLinearMap` is locally Lipschitz and
admits `L ↦ -(Q_op x)⁻¹ ∘ L(·) ∘ (Q_op x)⁻¹` as a conservative Jacobian. -/
theorem IsConservativeJacobian.matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ}
    {Q : E → Matrix (Fin n) (Fin n) ℝ}
    {JQ : E → Set (E →L[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))}
    (hQ_lip : LocallyLipschitz (fun x ↦ (Matrix.toLin' (Q x)).toContinuousLinearMap))
    (hQ_unit : ∀ x : E, IsUnit (Q x).det)
    (hQ : IsConservativeJacobian (fun x ↦ (Matrix.toLin' (Q x)).toContinuousLinearMap) JQ) :
    LocallyLipschitz (fun x ↦ (Matrix.toLin' (Q x)⁻¹).toContinuousLinearMap) ∧
    IsConservativeJacobian (fun x ↦ (Matrix.toLin' (Q x)⁻¹).toContinuousLinearMap)
      (fun x ↦ {-(ContinuousLinearMap.mulLeftRight ℝ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
          (Matrix.toLin' (Q x)⁻¹).toContinuousLinearMap
          (Matrix.toLin' (Q x)⁻¹).toContinuousLinearMap |>.comp L) | L ∈ JQ x}) := by
  let A_op : Type := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)
  let Qop : E → A_op := fun x ↦ matrixToCLM n n (Q x)
  let Qinv : E → A_op := fun x ↦ matrixToCLM n n (Q x)⁻¹
  have hQ_cont : Continuous Qop := hQ_lip.continuous
  have hunit_op : ∀ x : E, IsUnit (Qop x) := fun x ↦ by
    refine ⟨⟨Qop x, Qinv x, ?_, ?_⟩, rfl⟩
    · change matrixToCLM n n (Q x) * matrixToCLM n n (Q x)⁻¹ = 1
      rw [← matrixToCLM_mul, Matrix.mul_nonsing_inv (Q x) (hQ_unit x), matrixToCLM_one]
    · change matrixToCLM n n (Q x)⁻¹ * matrixToCLM n n (Q x) = 1
      rw [← matrixToCLM_mul, Matrix.nonsing_inv_mul (Q x) (hQ_unit x), matrixToCLM_one]
  have hQinv_eq : ∀ x : E, Qinv x = Ring.inverse (Qop x) := fun x ↦
    matrixToCLM_inv_of_isUnit (hQ_unit x)
  have hQinv_lip : LocallyLipschitz Qinv := fun x₀ ↦ by
    obtain ⟨u, hu⟩ := hunit_op x₀
    have hcd : ContDiffAt ℝ 1 (Ring.inverse : A_op → A_op) (Qop x₀) :=
      hu ▸ contDiffAt_ringInverse ℝ u
    have hev : ∀ᶠ X in 𝓝 (Qop x₀),
        DifferentiableAt ℝ (Ring.inverse : A_op → A_op) X ∧
          ‖fderiv ℝ (Ring.inverse : A_op → A_op) X‖ <
            ‖fderiv ℝ (Ring.inverse : A_op → A_op) (Qop x₀)‖ + 1 :=
      ((hcd.eventually (by simp)).mono fun _ h ↦ h.differentiableAt one_ne_zero).and
        ((hcd.continuousAt_fderiv one_ne_zero).norm.eventually (Iio_mem_nhds (lt_add_one _)))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hev
    let C : ℝ≥0 := ⟨‖fderiv ℝ (Ring.inverse : A_op → A_op) (Qop x₀)‖ + 1, by positivity⟩
    have hinv_ball : LipschitzOnWith C (Ring.inverse : A_op → A_op) (Metric.ball (Qop x₀) r) :=
      (convex_ball (Qop x₀) r).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun X hX ↦ (hball hX).1) fun X hX ↦ by
          change ‖fderiv ℝ (Ring.inverse : A_op → A_op) X‖ ≤ C; exact (hball hX).2.le
    obtain ⟨K₀, U₀, hU₀, hQ_U₀⟩ := hQ_lip x₀
    refine ⟨C * K₀, U₀ ∩ Qop ⁻¹' Metric.ball (Qop x₀) r,
      Filter.inter_mem hU₀
        (hQ_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (Qop x₀) hr)), ?_⟩
    have hcomp_lip := hinv_ball.comp (hQ_U₀.mono Set.inter_subset_left)
      (fun _ hx ↦ hx.2 : Set.MapsTo Qop (U₀ ∩ Qop ⁻¹' Metric.ball (Qop x₀) r)
        (Metric.ball (Qop x₀) r))
    intro x hx y hy
    rw [hQinv_eq x, hQinv_eq y]
    exact hcomp_lip hx hy
  have hQinv_cont : Continuous Qinv := hQinv_lip.continuous
  refine ⟨hQinv_lip, fun x ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨L, hL⟩ := hQ.1 x
    exact ⟨_, L, hL, rfl⟩
  · intro x₀
    obtain ⟨U, hU, M, hM⟩ := hQ.2.1 x₀
    have hcont_lr : Continuous (fun x : E ↦
        ContinuousLinearMap.mulLeftRight ℝ A_op (Qinv x) (Qinv x)) :=
      ((ContinuousLinearMap.mulLeftRight ℝ A_op).continuous₂.comp₂ hQinv_cont hQinv_cont)
    have hnhds : {x : E | ‖ContinuousLinearMap.mulLeftRight ℝ A_op (Qinv x) (Qinv x)‖ <
        ‖ContinuousLinearMap.mulLeftRight ℝ A_op (Qinv x₀) (Qinv x₀)‖ + 1} ∈ 𝓝 x₀ :=
      hcont_lr.norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))
    refine ⟨U ∩ {x : E | ‖ContinuousLinearMap.mulLeftRight ℝ A_op (Qinv x) (Qinv x)‖ <
        ‖ContinuousLinearMap.mulLeftRight ℝ A_op (Qinv x₀) (Qinv x₀)‖ + 1},
      Filter.inter_mem hU hnhds,
      (‖ContinuousLinearMap.mulLeftRight ℝ A_op (Qinv x₀) (Qinv x₀)‖ + 1) * max M 0,
      fun x hx B hB ↦ ?_⟩
    obtain ⟨L, hL, rfl⟩ := hB
    rw [norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (le_of_lt hx.2) ((hM x hx.1 L hL).trans (le_max_left M 0)) (norm_nonneg _)
        (by positivity))
  · refine isSeqClosed_iff_isClosed.1 fun p_seq ⟨x, M⟩ hp_mem hp_lim ↦ ?_
    let L : E →L[ℝ] A_op :=
      -((ContinuousLinearMap.mulLeftRight ℝ A_op (Qop x) (Qop x)).comp M)
    have hx_lim : Tendsto (fun k ↦ (p_seq k).1) atTop (𝓝 x) :=
      (continuous_fst.tendsto (x, M)).comp hp_lim
    have hM_lim : Tendsto (fun k ↦ (p_seq k).2) atTop (𝓝 M) :=
      (continuous_snd.tendsto (x, M)).comp hp_lim
    have hLR_lim : Tendsto (fun k ↦
        ContinuousLinearMap.mulLeftRight ℝ A_op (Qop (p_seq k).1) (Qop (p_seq k).1))
        atTop (𝓝 (ContinuousLinearMap.mulLeftRight ℝ A_op (Qop x) (Qop x))) :=
      (((ContinuousLinearMap.mulLeftRight ℝ A_op).continuous₂.comp₂
        hQ_cont hQ_cont).tendsto x).comp hx_lim
    have hmul_lr : ∀ y : E, Qop y * Qinv y = 1 ∧ Qinv y * Qop y = 1 := fun y ↦
      ⟨by change matrixToCLM n n (Q y) * matrixToCLM n n (Q y)⁻¹ = 1
          rw [← matrixToCLM_mul, Matrix.mul_nonsing_inv (Q y) (hQ_unit y), matrixToCLM_one],
       by change matrixToCLM n n (Q y)⁻¹ * matrixToCLM n n (Q y) = 1
          rw [← matrixToCLM_mul, Matrix.nonsing_inv_mul (Q y) (hQ_unit y), matrixToCLM_one]⟩
    have hL_seq_eq : ∀ k, -((ContinuousLinearMap.mulLeftRight ℝ A_op (Qop (p_seq k).1)
        (Qop (p_seq k).1)).comp (p_seq k).2) ∈ JQ (p_seq k).1 := fun k ↦ by
      obtain ⟨Lk, hLk, hMk⟩ := hp_mem k
      have heq : -((ContinuousLinearMap.mulLeftRight ℝ A_op (Qop (p_seq k).1)
          (Qop (p_seq k).1)).comp (p_seq k).2) = Lk := by
        rw [← hMk]
        refine ContinuousLinearMap.ext fun h ↦ ?_
        have hm := hmul_lr (p_seq k).1
        change -(Qop (p_seq k).1 * -(Qinv (p_seq k).1 * Lk h * Qinv (p_seq k).1) *
          Qop (p_seq k).1) = Lk h
        rw [mul_neg, neg_mul, neg_neg, ← mul_assoc, ← mul_assoc, hm.1, one_mul,
          mul_assoc, hm.2, mul_one]
      rwa [heq]
    have hL_lim : Tendsto (fun k ↦ -((ContinuousLinearMap.mulLeftRight ℝ A_op (Qop (p_seq k).1)
        (Qop (p_seq k).1)).comp (p_seq k).2)) atTop (𝓝 L) :=
      (((ContinuousLinearMap.compL ℝ E A_op A_op).continuous₂.tendsto _).comp
        (hLR_lim.prodMk_nhds hM_lim)).neg
    have hL_mem : L ∈ JQ x := hQ.2.2.1.mem_of_tendsto (hx_lim.prodMk_nhds hL_lim)
      (.of_forall hL_seq_eq)
    refine ⟨L, hL_mem, ?_⟩
    refine ContinuousLinearMap.ext fun h ↦ ?_
    have hm := hmul_lr x
    change -(Qinv x * -(Qop x * M h * Qop x) * Qinv x) = M h
    rw [mul_neg, neg_mul, neg_neg, ← mul_assoc, ← mul_assoc, hm.2, one_mul,
      mul_assoc, hm.1, mul_one]
  · intro ρ hρ
    have hQinvρ_ac : IsACPath (Qinv ∘ ρ) := hρ.comp_locallyLipschitz hQinv_lip
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).2 hQinvρ_ac.ae_differentiableAt,
      hQ.2.2.2 ρ hρ] with t ht_inv ⟨hd_Q, hc_Q⟩
    refine ⟨ht_inv, fun hρt M hM ↦ ?_⟩
    obtain ⟨L, hL, rfl⟩ := hM
    have hQ_deriv : HasDerivAt (Qop ∘ ρ) (L (deriv ρ t)) t := by
      rw [← hc_Q hρt L hL]; exact hd_Q.hasDerivAt
    let u : A_opˣ := ⟨Qop (ρ t), Qinv (ρ t),
      by change matrixToCLM n n (Q (ρ t)) * matrixToCLM n n (Q (ρ t))⁻¹ = 1
         rw [← matrixToCLM_mul, Matrix.mul_nonsing_inv (Q (ρ t)) (hQ_unit (ρ t)),
           matrixToCLM_one],
      by change matrixToCLM n n (Q (ρ t))⁻¹ * matrixToCLM n n (Q (ρ t)) = 1
         rw [← matrixToCLM_mul, Matrix.nonsing_inv_mul (Q (ρ t)) (hQ_unit (ρ t)),
           matrixToCLM_one]⟩
    have hu : (u : A_op) = Qop (ρ t) := rfl
    have hring : HasFDerivAt (Ring.inverse : A_op → A_op)
        (-(ContinuousLinearMap.mulLeftRight ℝ A_op (Qinv (ρ t)) (Qinv (ρ t)))) (Qop (ρ t)) :=
      hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u
    have hcomp := hring.comp_hasDerivAt t hQ_deriv
    have hfun : (Ring.inverse : A_op → A_op) ∘ (Qop ∘ ρ) = Qinv ∘ ρ :=
      funext fun s ↦ (hQinv_eq (ρ s)).symm
    rw [hfun] at hcomp
    exact hcomp.deriv

end ProductAndInvRules

end Optimization
