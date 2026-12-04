module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarChartElliptic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Coordinate Representation of `∂`, `∂̄`, `localDelBarAdj`, and `localDolbeaultLaplacian`

Develops the real-coordinate calculus on an open subset `U_ℂ : Opens (Fin d → ℂ)` for the
Dolbeault operators `∂` and `∂̄`, the local weighted formal adjoint
`localDelBarAdj = -⋆_ℂ ∘ w⁻¹ · ∂ ∘ w · ⋆_ℂ`, and the local twisted Dolbeault Laplacian
`localDolbeaultLaplacian = ∂̄ ∂̄_w^* + ∂̄_w^* ∂̄`:

1. Constant directional operators `delDirAlt`, `delBarDirAlt`, `delDirOp`, `delBarDirOp`,
   `delBarTypeDirOp`, and exact coordinate formulas for `∂` and `∂̄` on `chartDom U_ℂ`.
2. Definitions and `C^∞` coefficient operators `localDelBarAdjDirOp`, `localDelBarAdjZeroOp`,
   `laplacianLeadOp`, `laplacianFirstOp`, `laplacianZeroOp`.
3. Exact first-order coordinate representation `typeFormProj_localDelBarAdj_eq` and raw
   second-order expansion `typeFormProj_localDolbeaultLaplacian_raw`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set TopologicalSpace Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate Matrix
open scoped RealInnerProductSpace

namespace AlgebraicGeometry.Kollar

local instance instFiniteDimensionalRealFinComplexCL (d : ℕ) :
    FiniteDimensional ℝ (Fin d → ℂ) :=
  FiniteDimensional.trans ℝ ℂ (Fin d → ℂ)

/-! ### 1. Coordinate calculus and `∂` / `∂̄` in real coordinates -/

section FirstOrderCoord

private lemma lineDeriv_const_clm_comp {n : ℕ} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {u : CoordinateSpace n → E} {x v : CoordinateSpace n} (hu : DifferentiableAt ℝ u x) :
    lineDeriv ℝ (fun y ↦ L (u y)) x v = L (lineDeriv ℝ u x v) := by
  change lineDeriv ℝ (L ∘ u) x v = _
  rw [((L.hasFDerivAt.comp x hu.hasFDerivAt).hasLineDerivAt v).lineDeriv,
    ContinuousLinearMap.comp_apply, hu.lineDeriv_eq_fderiv]

private lemma lineDeriv_clm_apply {n : ℕ} {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {T : CoordinateSpace n → (V →L[ℂ] W)} {u : CoordinateSpace n → V} {x v : CoordinateSpace n}
    (hT : DifferentiableAt ℝ T x) (hu : DifferentiableAt ℝ u x) :
    lineDeriv ℝ (fun y ↦ T y (u y)) x v =
      (lineDeriv ℝ T x v) (u x) + T x (lineDeriv ℝ u x v) := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ V W ℝ ℝ
  have hTR : DifferentiableAt ℝ (fun y ↦ R (T y)) x := R.differentiableAt.comp x hT
  change lineDeriv ℝ (fun y ↦ (R (T y)) (u y)) x v = _
  rw [((hTR.hasFDerivAt.clm_apply hu.hasFDerivAt).hasLineDerivAt v).lineDeriv]
  change (R (T x)) (fderiv ℝ u x v) + ((fderiv ℝ (fun y ↦ R (T y)) x) v) (u x) = _
  rw [hT.lineDeriv_eq_fderiv, hu.lineDeriv_eq_fderiv,
    show fderiv ℝ (fun y ↦ R (T y)) x = R.comp (fderiv ℝ T x) from
      (R.hasFDerivAt.comp x hT.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, add_comm]; rfl

private lemma lineDeriv_add_at {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : CoordinateSpace n → F} {x v : CoordinateSpace n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    lineDeriv ℝ (fun y ↦ f y + g y) x v = lineDeriv ℝ f x v + lineDeriv ℝ g x v := by
  change lineDeriv ℝ (f + g) x v = _
  rw [((hf.hasFDerivAt.add hg.hasFDerivAt).hasLineDerivAt v).lineDeriv]
  change fderiv ℝ f x v + fderiv ℝ g x v = _
  rw [hf.lineDeriv_eq_fderiv, hg.lineDeriv_eq_fderiv]

private lemma lineDeriv_sum_at {n : ℕ} {ι : Type*} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Finset ι} {f : ι → CoordinateSpace n → F} {x v : CoordinateSpace n}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    lineDeriv ℝ (fun y ↦ ∑ i ∈ s, f i y) x v = ∑ i ∈ s, lineDeriv ℝ (f i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [((hasFDerivAt_const (0 : F) x).hasLineDerivAt v).lineDeriv]; rfl
  | @insert a s has ih =>
    have hs : ∀ i ∈ s, DifferentiableAt ℝ (f i) x := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y from
        funext fun y ↦ Finset.sum_insert has,
      lineDeriv_add_at (hf a (Finset.mem_insert_self a s)) (DifferentiableAt.fun_sum hs),
      Finset.sum_insert has, ih hs]

private lemma contDiffOn_lineDeriv {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (CoordinateSpace n)} (hU : IsOpen U) {f : CoordinateSpace n → F}
    (hf : ContDiffOn ℝ ∞ f U) (v : CoordinateSpace n) :
    ContDiffOn ℝ ∞ (fun x ↦ lineDeriv ℝ f x v) U := fun x hx ↦ by
  have h1 : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ f y v) U :=
    (ContinuousLinearMap.apply ℝ F v).contDiff.comp_contDiffOn
      ((hf.fderivWithin hU.uniqueDiffOn (by simp)).congr fun y hy ↦
        (fderivWithin_of_isOpen hU hy).symm)
  refine (h1 x hx).congr_of_eventuallyEq ?_
    (((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).lineDeriv_eq_fderiv)
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hx)] with y hy
  exact ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).lineDeriv_eq_fderiv

private lemma contDiffOn_clm_comp {n : ℕ} {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {U : Set (CoordinateSpace n)} {S : CoordinateSpace n → (W →L[ℂ] Z)}
    {T : CoordinateSpace n → (V →L[ℂ] W)} (hS : ContDiffOn ℝ ∞ S U) (hT : ContDiffOn ℝ ∞ T U) :
    ContDiffOn ℝ ∞ (fun x ↦ (S x).comp (T x)) U := by
  have hbil : IsBoundedBilinearMap ℝ (fun p : (W →L[ℂ] Z) × (V →L[ℂ] W) ↦ p.1.comp p.2) :=
    { add_left := fun _ _ _ ↦ ContinuousLinearMap.add_comp _ _ _
      smul_left := fun r A B ↦ by ext v; simp
      add_right := fun _ _ _ ↦ ContinuousLinearMap.comp_add _ _ _
      smul_right := fun r A B ↦ by ext v; simp
      bound := ⟨1, zero_lt_one, fun A B ↦ by simpa using A.opNorm_comp_le B⟩ }
  exact hbil.contDiff.comp_contDiffOn (hS.prodMk hT)

/-- Symmetry of second directional derivatives for a `C^∞` map on an open set in
`CoordinateSpace n`. -/
theorem lineDeriv_comm_of_contDiffOn {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set (CoordinateSpace n)} (hU : IsOpen U) {f : CoordinateSpace n → F}
    (hf : ContDiffOn ℝ ∞ f U) {x : CoordinateSpace n} (hx : x ∈ U) (v w : CoordinateSpace n) :
    lineDeriv ℝ (fun y ↦ lineDeriv ℝ f y w) x v =
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ f y v) x w := by
  have hdiff : ∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
    (hf.fderivWithin hU.uniqueDiffOn (by simp)).congr fun y hy ↦ (fderivWithin_of_isOpen hU hy).symm
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hdf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hstep (u₁ u₂ : CoordinateSpace n) :
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ f y u₂) x u₁ = fderiv ℝ (fderiv ℝ f) x u₁ u₂ := by
    have hev : (fun y ↦ lineDeriv ℝ f y u₂) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y u₂ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).lineDeriv_eq_fderiv
    rw [hev.lineDeriv_eq]
    have hL := ((ContinuousLinearMap.apply ℝ F u₂).hasFDerivAt.comp x h2).hasLineDerivAt u₁
    change lineDeriv ℝ ((ContinuousLinearMap.apply ℝ F u₂) ∘ fderiv ℝ f) x u₁ = _
    rw [hL.lineDeriv]; rfl
  rw [hstep v w, hstep w v, second_derivative_symmetric_of_eventually hdiff h2 v w]

/-- Even standard real basis vector equals `stdRealVec`. -/
theorem stdRealBasisVec_even_eq {d : ℕ} (a : Fin d) :
    stdRealBasisVec d ⟨2 * a.1, by omega⟩ = stdRealVec d a := by
  rw [← coordToComplex_coordBasis, ← coordToComplex_symm_stdRealVec,
    (coordToComplex d).apply_symm_apply]

/-- Odd standard real basis vector equals `stdImagVec`. -/
theorem stdRealBasisVec_odd_eq {d : ℕ} (a : Fin d) :
    stdRealBasisVec d ⟨2 * a.1 + 1, by omega⟩ = stdImagVec d a := by
  rw [← coordToComplex_coordBasis, ← coordToComplex_symm_stdImagVec,
    (coordToComplex d).apply_symm_apply]

/-- Evaluation of `coordBasis r` at coordinate `a`. -/
theorem coordBasis_apply {n : ℕ} (r a : Fin n) :
    coordBasis r a = if a = r then 1 else 0 := by
  change (EuclideanSpace.single r (1 : ℝ)) a = _
  simp [PiLp.single_apply, eq_comm]

/-- Splitting a sum over `Fin (2 * d)` into even and odd indices. -/
theorem sum_fin_two_mul {d : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (2 * d) → M) :
    ∑ r : Fin (2 * d), f r =
      ∑ a : Fin d, (f ⟨2 * a.1, by omega⟩ + f ⟨2 * a.1 + 1, by omega⟩) := by
  let e : Fin d × Fin 2 ≃ Fin (2 * d) :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun r ↦ (⟨r.1 / 2, by omega⟩, ⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> (dsimp; omega)
      right_inv := fun r ↦ Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [Fin.sum_univ_two]; rfl

/-- Constant `ℂ`-linear directional operator for `∂` in real coordinate `r : Fin (2 * d)`. -/
def delDirAlt (d k : ℕ) (r : Fin (2 * d)) :
    ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →L[ℂ] ((Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :=
  let a : Fin d := ⟨r.1 / 2, by omega⟩
  (if r.1 % 2 = 0 then (1 / 2 : ℂ) • extDz a
    else (-Complex.I / 2 : ℂ) • extDz a).toContinuousLinearMap

/-- Constant `ℂ`-linear directional operator for `∂̄` in real coordinate `r : Fin (2 * d)`. -/
def delBarDirAlt (d k : ℕ) (r : Fin (2 * d)) :
    ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) →L[ℂ] ((Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) :=
  let a : Fin d := ⟨r.1 / 2, by omega⟩
  (if r.1 % 2 = 0 then (1 / 2 : ℂ) • extDzBar a
    else (Complex.I / 2 : ℂ) • extDzBar a).toContinuousLinearMap

/-- Evaluation of `delDirAlt` on an even coordinate `2 * a`. -/
@[simp] theorem delDirAlt_even (d k : ℕ) (a : Fin d) (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    delDirAlt d k ⟨2 * a.1, by omega⟩ α = (1 / 2 : ℂ) • extDz a α := by
  simp [delDirAlt]

/-- Evaluation of `delDirAlt` on an odd coordinate `2 * a + 1`. -/
@[simp] theorem delDirAlt_odd (d k : ℕ) (a : Fin d) (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    delDirAlt d k ⟨2 * a.1 + 1, by omega⟩ α = (-Complex.I / 2 : ℂ) • extDz a α := by
  have hdiv : (⟨(2 * a.1 + 1) / 2, by omega⟩ : Fin d) = a := Fin.ext (by dsimp; omega)
  simp [delDirAlt, hdiv]

/-- Evaluation of `delBarDirAlt` on an even coordinate `2 * a`. -/
@[simp] theorem delBarDirAlt_even (d k : ℕ) (a : Fin d) (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    delBarDirAlt d k ⟨2 * a.1, by omega⟩ α = (1 / 2 : ℂ) • extDzBar a α := by
  simp [delBarDirAlt]

/-- Evaluation of `delBarDirAlt` on an odd coordinate `2 * a + 1`. -/
@[simp] theorem delBarDirAlt_odd (d k : ℕ) (a : Fin d) (α : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ) :
    delBarDirAlt d k ⟨2 * a.1 + 1, by omega⟩ α = (Complex.I / 2 : ℂ) • extDzBar a α := by
  have hdiv : (⟨(2 * a.1 + 1) / 2, by omega⟩ : Fin d) = a := Fin.ext (by dsimp; omega)
  simp [delBarDirAlt, hdiv]

/-- Constant `ℂ`-linear directional operator for `∂` on `AltFormFiber`. -/
def delDirOp (d k : ℕ) (r : Fin (2 * d)) : AltFormFiber d k →L[ℂ] AltFormFiber d (k + 1) :=
  ((altFormEquiv d (k + 1)).toLinearMap.comp
    ((delDirAlt d k r).toLinearMap.comp (altFormEquiv d k).symm.toLinearMap)).toContinuousLinearMap

/-- Constant `ℂ`-linear directional operator for `∂̄` on `AltFormFiber`. -/
def delBarDirOp (d k : ℕ) (r : Fin (2 * d)) : AltFormFiber d k →L[ℂ] AltFormFiber d (k + 1) :=
  ((altFormEquiv d (k + 1)).toLinearMap.comp
    ((delBarDirAlt d k r).toLinearMap.comp
      (altFormEquiv d k).symm.toLinearMap)).toContinuousLinearMap

/-- Evaluation of `delDirOp` via `altFormToFiber` and `altFormOfFiber`. -/
@[simp] theorem delDirOp_apply (d k : ℕ) (r : Fin (2 * d)) (v : AltFormFiber d k) :
    delDirOp d k r v = altFormToFiber d (k + 1) (delDirAlt d k r (altFormOfFiber d k v)) := rfl

/-- Evaluation of `delBarDirOp` via `altFormToFiber` and `altFormOfFiber`. -/
@[simp] theorem delBarDirOp_apply (d k : ℕ) (r : Fin (2 * d)) (v : AltFormFiber d k) :
    delBarDirOp d k r v =
      altFormToFiber d (k + 1) (delBarDirAlt d k r (altFormOfFiber d k v)) := rfl

/-- Constant `ℂ`-linear directional operator for `∂̄` on `TypeFormFiber`. -/
def delBarTypeDirOp (d p q : ℕ) (r : Fin (2 * d)) :
    TypeFormFiber d p q →L[ℂ] TypeFormFiber d p (q + 1) :=
  (altToTypeCLM d p (q + 1)).comp ((delBarDirOp d (p + q) r).comp (typeToAltCLM d p q))

/-- Evaluation of `delBarTypeDirOp`. -/
@[simp] theorem delBarTypeDirOp_apply (d p q : ℕ) (r : Fin (2 * d)) (v : TypeFormFiber d p q) :
    delBarTypeDirOp d p q r v =
      typeFormProj d p (q + 1) (delBarDirAlt d (p + q) r (typeFormIncl d p q v)) := by
  simp only [delBarTypeDirOp, ContinuousLinearMap.comp_apply, altToTypeCLM_apply,
    typeToAltCLM_apply, delBarDirOp_apply]
  rw [altFormOfFiber_altFormToFiber]
  change typeFormProj d p (q + 1)
    (altFormOfFiber d (p + q + 1)
      (altFormToFiber d (p + q + 1) (delBarDirAlt d (p + q) r (typeFormIncl d p q v)))) = _
  rw [altFormOfFiber_altFormToFiber]

private lemma lineDeriv_formCoordFun_basis {d k : ℕ} {U_ℂ : Opens (Fin d → ℂ)}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ k) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) (r : Fin (2 * d)) :
    lineDeriv ℝ (formCoordFun φ) x (coordBasis r) =
      fderiv ℝ (openFormExt φ) (coordToComplex d x) (stdRealBasisVec d r) := by
  have hdiff : DifferentiableAt ℝ (openFormExt φ) (coordToComplex d x) :=
    ((contDiffOn_openFormExt φ).contDiffAt (U_ℂ.isOpen.mem_nhds hx)).differentiableAt (by simp)
  change lineDeriv ℝ (openFormExt φ ∘ coordToComplex d) x (coordBasis r) = _
  rw [((hdiff.hasFDerivAt.comp x (coordToComplex d).hasFDerivAt).hasLineDerivAt
      (coordBasis r)).lineDeriv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, coordToComplex_coordBasis]

private lemma mfderiv_opens_inclusion_apply' {d : ℕ} {V U : Opens (Fin d → ℂ)} (hVU : V ≤ U)
    (y : V) (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) y) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Opens.inclusion hVU) y v : Fin d → ℂ) = v := by
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ))
    (I'' := 𝓘(ℝ, Fin d → ℂ)) y
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) (U := U)).mdifferentiableAt (by simp))
    ((contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) hVU).mdifferentiableAt (by simp))
  have h1 := congrArg (fun L ↦ (L v : Fin d → ℂ)) hcomp
  have h2 : (Subtype.val ∘ Opens.inclusion hVU : V → Fin d → ℂ) = Subtype.val := rfl
  rw [h2, ContinuousLinearMap.comp_apply, Manifold.mfderiv_subtype_val,
    Manifold.mfderiv_subtype_val] at h1
  simp only [ContinuousLinearEquiv.coe_coe, Manifold.tangentSpaceOpenEquiv_apply] at h1
  exact h1.symm

/-- On an open set `U_ℂ ⊆ Fin d → ℂ`, `∂` and `∂̄` agree pointwise with `flatDel` and `flatDelBar`
of `openFormExt φ`. -/
theorem del_and_delBar_eq_flat {d k : ℕ} {U_ℂ : Opens (Fin d → ℂ)}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ k) (y : U_ℂ) :
    ((ofComplexManifold (Fin d → ℂ) U_ℂ).del φ).1 y = flatDel (openFormExt φ) y.1 ∧
      ((ofComplexManifold (Fin d → ℂ) U_ℂ).delBar φ).1 y = flatDelBar (openFormExt φ) y.1 := by
  obtain ⟨φg, V, hVU, hyV, hEq⟩ := exists_global_smoothForm_agree_nhds φ y
  have hJ_val : IsPseudoholomorphic (ofComplexManifold (Fin d → ℂ) V)
      (ofComplexManifold (Fin d → ℂ) (Fin d → ℂ)) (Subtype.val : V → Fin d → ℂ) :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr
      ((contMDiff_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) (U := V)).mdifferentiable (by simp))
  have hJ_inc : IsPseudoholomorphic (ofComplexManifold (Fin d → ℂ) V)
      (ofComplexManifold (Fin d → ℂ) U_ℂ) (Opens.inclusion hVU) :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr
      ((contMDiff_inclusion (I := 𝓘(ℂ, Fin d → ℂ)) (n := ∞) hVU).mdifferentiable (by simp))
  have hres : SmoothForm.mpullback (Opens.inclusion hVU) (contMDiff_inclusion hVU) φ =
      SmoothForm.mpullback (Subtype.val : V → Fin d → ℂ) contMDiff_subtype_val φg := by
    ext w v; simp only [SmoothForm.coe_mpullback, mpullback_apply, Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe, Manifold.tangentSpaceOpenEquiv_apply]
    have hinc : (fun i ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Opens.inclusion hVU) w (v i)) =
        fun i ↦ (v i : Fin d → ℂ) := funext fun i ↦ mfderiv_opens_inclusion_apply' hVU w (v i)
    rw [hinc]; exact (hEq w.1 w.2).symm ▸ rfl
  have hfderiv : fderiv ℝ (openFormExt φ) y.1 = fderiv ℝ φg.1 y.1 :=
    Filter.EventuallyEq.fderiv_eq <| by
      filter_upwards [V.isOpen.mem_nhds hyV] with z hz
      rw [openFormExt_of_mem φ (hVU hz), hEq z hz]
  have hflat := flatDel_and_flatDelBar_eq φg y.1
  have hpt_of {ψ₁ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (k + 1)}
      {ψ₂ : SmoothForm 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) ℂ (k + 1)}
      (h : SmoothForm.mpullback (Opens.inclusion hVU) (contMDiff_inclusion hVU) ψ₁ =
        SmoothForm.mpullback (Subtype.val : V → Fin d → ℂ) contMDiff_subtype_val ψ₂) :
      ψ₁.1 y = ψ₂.1 y.1 := by
    ext v
    let v' : Fin (k + 1) → TangentSpace 𝓘(ℝ, Fin d → ℂ) (⟨y.1, hyV⟩ : V) := fun i ↦ v i
    have h1 := congrArg (fun η : SmoothForm _ V ℂ (k + 1) ↦ η.1 ⟨y.1, hyV⟩ v') h
    simp only [SmoothForm.coe_mpullback, mpullback_apply, Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe, Manifold.tangentSpaceOpenEquiv_apply] at h1
    have hinc : (fun i ↦ mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Opens.inclusion hVU)
        ⟨y.1, hyV⟩ (v' i)) = fun i ↦ (v i : Fin d → ℂ) :=
      funext fun i ↦ mfderiv_opens_inclusion_apply' hVU ⟨y.1, hyV⟩ (v' i)
    rw [hinc] at h1; exact h1
  constructor
  · have hdel := congrArg (ofComplexManifold (Fin d → ℂ) V).del hres
    rw [← (ofComplexManifold (Fin d → ℂ) V).mpullback_del (contMDiff_inclusion hVU) hJ_inc,
      ← (ofComplexManifold (Fin d → ℂ) V).mpullback_del contMDiff_subtype_val hJ_val] at hdel
    rw [hpt_of hdel, hflat.1]
    change ∑ a : Fin d, extDz a ((1 / 2 : ℂ) • (fderiv ℝ φg.1 y.1 (stdRealVec d a) -
        Complex.I • fderiv ℝ φg.1 y.1 (stdImagVec d a))) =
      ∑ a : Fin d, extDz a ((1 / 2 : ℂ) • (fderiv ℝ (openFormExt φ) y.1 (stdRealVec d a) -
        Complex.I • fderiv ℝ (openFormExt φ) y.1 (stdImagVec d a)))
    rw [hfderiv]
  · have hdelB := congrArg (ofComplexManifold (Fin d → ℂ) V).delBar hres
    rw [← (ofComplexManifold (Fin d → ℂ) V).mpullback_delBar (contMDiff_inclusion hVU) hJ_inc,
      ← (ofComplexManifold (Fin d → ℂ) V).mpullback_delBar contMDiff_subtype_val hJ_val] at hdelB
    rw [hpt_of hdelB, hflat.2]
    change ∑ a : Fin d, extDzBar a ((1 / 2 : ℂ) • (fderiv ℝ φg.1 y.1 (stdRealVec d a) +
        Complex.I • fderiv ℝ φg.1 y.1 (stdImagVec d a))) =
      ∑ a : Fin d, extDzBar a ((1 / 2 : ℂ) • (fderiv ℝ (openFormExt φ) y.1 (stdRealVec d a) +
        Complex.I • fderiv ℝ (openFormExt φ) y.1 (stdImagVec d a)))
    rw [hfderiv]

/-- Exact real-coordinate formula for `∂φ` on `chartDom U_ℂ`. -/
theorem formCoordFun_del_eq {d k : ℕ} {U_ℂ : Opens (Fin d → ℂ)}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ k) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) :
    formCoordFun ((ofComplexManifold (Fin d → ℂ) U_ℂ).del φ) x =
      ∑ r : Fin (2 * d), delDirAlt d k r (lineDeriv ℝ (formCoordFun φ) x (coordBasis r)) := by
  rw [formCoordFun_of_mem _ hx, (del_and_delBar_eq_flat φ ⟨coordToComplex d x, hx⟩).1,
    sum_fin_two_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [delDirAlt_even, delDirAlt_odd, lineDeriv_formCoordFun_basis φ hx,
    lineDeriv_formCoordFun_basis φ hx, stdRealBasisVec_even_eq, stdRealBasisVec_odd_eq]
  change extDz a ((1 / 2 : ℂ) • (fderiv ℝ (openFormExt φ) (coordToComplex d x) (stdRealVec d a) -
      Complex.I • fderiv ℝ (openFormExt φ) (coordToComplex d x) (stdImagVec d a))) = _
  simp only [map_smul, map_sub]
  ext v; simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring

/-- Exact real-coordinate formula for `∂̄φ` on `chartDom U_ℂ`. -/
theorem formCoordFun_delBar_eq {d k : ℕ} {U_ℂ : Opens (Fin d → ℂ)}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ k) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) :
    formCoordFun ((ofComplexManifold (Fin d → ℂ) U_ℂ).delBar φ) x =
      ∑ r : Fin (2 * d), delBarDirAlt d k r (lineDeriv ℝ (formCoordFun φ) x (coordBasis r)) := by
  rw [formCoordFun_of_mem _ hx, (del_and_delBar_eq_flat φ ⟨coordToComplex d x, hx⟩).2,
    sum_fin_two_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [delBarDirAlt_even, delBarDirAlt_odd, lineDeriv_formCoordFun_basis φ hx,
    lineDeriv_formCoordFun_basis φ hx, stdRealBasisVec_even_eq, stdRealBasisVec_odd_eq]
  change extDzBar a ((1 / 2 : ℂ) • (fderiv ℝ (openFormExt φ) (coordToComplex d x) (stdRealVec d a) +
      Complex.I • fderiv ℝ (openFormExt φ) (coordToComplex d x) (stdImagVec d a))) = _
  simp only [map_smul, map_add]
  ext v; simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]; ring

/-- Coordinate formula for `∂` in `AltFormFiber`. -/
theorem altFormToFiber_del_eq {d k : ℕ} {U_ℂ : Opens (Fin d → ℂ)}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ k) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) :
    altFormToFiber d (k + 1) (formCoordFun ((ofComplexManifold (Fin d → ℂ) U_ℂ).del φ) x) =
      ∑ r : Fin (2 * d), delDirOp d k r
        (lineDeriv ℝ (fun y ↦ altFormToFiber d k (formCoordFun φ y)) x (coordBasis r)) := by
  have hdiff : DifferentiableAt ℝ (formCoordFun φ) x :=
    ((contDiffOn_formCoordFun φ).contDiffAt ((isOpen_chartDom U_ℂ).mem_nhds hx)).differentiableAt
      (by simp)
  rw [formCoordFun_del_eq φ hx, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [lineDeriv_const_clm_comp (altFormToFiber d k) hdiff, delDirOp_apply,
      altFormOfFiber_altFormToFiber]

/-- Coordinate formula for `∂̄` on `(p, q)`-forms in `TypeFormFiber`. -/
theorem typeFormProj_delBar_eq {d p q : ℕ} {U_ℂ : Opens (Fin d → ℂ)}
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + q))
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) U_ℂ) p q) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) :
    typeFormProj d p (q + 1) (formCoordFun ((ofComplexManifold (Fin d → ℂ) U_ℂ).delBar φ) x) =
      ∑ r : Fin (2 * d), delBarTypeDirOp d p q r
        (lineDeriv ℝ (fun y ↦ typeFormProj d p q (formCoordFun φ y)) x (coordBasis r)) := by
  have hdiff : DifferentiableAt ℝ (formCoordFun φ) x :=
    ((contDiffOn_formCoordFun φ).contDiffAt ((isOpen_chartDom U_ℂ).mem_nhds hx)).differentiableAt
      (by simp)
  have hev : (fun y ↦ typeFormIncl d p q (typeFormProj d p q (formCoordFun φ y))) =ᶠ[𝓝 x]
      formCoordFun φ := by
    filter_upwards [(isOpen_chartDom U_ℂ).mem_nhds hx] with y hy
    rw [formCoordFun_of_mem φ hy]
    have hty := hφ.apply ⟨coordToComplex d y, hy⟩
    rw [toEndomorphism_ofComplexManifold] at hty; exact typeFormIncl_typeFormProj hty
  rw [formCoordFun_delBar_eq φ hx, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [delBarTypeDirOp_apply]
  have h1 := lineDeriv_const_clm_comp (v := coordBasis r) (typeFormIncl d p q)
    ((typeFormProj d p q).differentiableAt.comp x hdiff)
  change lineDeriv ℝ (fun y ↦ typeFormIncl d p q (typeFormProj d p q (formCoordFun φ y))) x
      (coordBasis r) =
    typeFormIncl d p q (lineDeriv ℝ (fun y ↦ typeFormProj d p q (formCoordFun φ y)) x
      (coordBasis r)) at h1
  rw [hev.lineDeriv_eq] at h1
  rw [h1]

end FirstOrderCoord

/-! ### 2. Local weighted formal adjoint and Dolbeault Laplacian in coordinates -/

section LocalLaplacian

variable {d : ℕ} {U_ℂ : Opens (Fin d → ℂ)} {σ : SmoothTwoForm 𝓘(ℝ, Fin d → ℂ) U_ℂ}

private lemma smulSmoothForm_add' {k : ℕ} (g : U_ℂ → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
    (φ₁ φ₂ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ k) :
    smulSmoothForm g hg (φ₁ + φ₂) = smulSmoothForm g hg φ₁ + smulSmoothForm g hg φ₂ := by
  ext y v
  change (smulSmoothForm g hg (φ₁ + φ₂)).1 y v =
    (smulSmoothForm g hg φ₁).1 y v + (smulSmoothForm g hg φ₂).1 y v
  rw [smulSmoothForm_apply, smulSmoothForm_apply, smulSmoothForm_apply]
  change g y * (φ₁.1 y v + φ₂.1 y v) = _; ring

private lemma smulSmoothForm_smul' {k : ℕ} (g : U_ℂ → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g) (c : ℂ)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ k) :
    smulSmoothForm g hg (c • φ) = c • smulSmoothForm g hg φ := by
  ext y v
  change (smulSmoothForm g hg (c • φ)).1 y v = c * (smulSmoothForm g hg φ).1 y v
  rw [smulSmoothForm_apply, smulSmoothForm_apply]
  change g y * (c * φ.1 y v) = c * (g y * φ.1 y v); ring

private lemma smulSmoothForm_isOfType' {p q : ℕ} (g : U_ℂ → ℂ)
    (hg : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g)
    {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + q)}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) U_ℂ) p q) :
    (smulSmoothForm g hg φ).IsOfType (ofComplexManifold (Fin d → ℂ) U_ℂ) p q := by
  rw [SmoothForm.isOfType_iff_forall] at hφ ⊢
  refine ⟨hφ.1, fun y ↦ ?_⟩
  have heq : (smulSmoothForm g hg φ).1 y = g y • φ.1 y := by
    ext v; exact smulSmoothForm_apply g hg φ y v
  rw [heq]; exact (hφ.2 y).smul (g y)

/-- Smoothness of `y ↦ (w y : ℂ)` for a smooth real weight `w` on `U_ℂ`. -/
theorem contMDiff_ofReal_weight {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : U_ℂ ↦ (w y : ℂ)) := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.contMDiff.comp hw_sm

/-- Smoothness of `y ↦ ((w y)⁻¹ : ℂ)` for a smooth positive real weight `w` on `U_ℂ`. -/
theorem contMDiff_ofReal_invWeight {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : U_ℂ ↦ ((w y)⁻¹ : ℂ)) := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_inv] using
    Complex.ofRealCLM.contMDiff.comp (hw_sm.inv₀ fun y ↦ (hw_pos y).ne')

/-- Local weighted formal adjoint `∂̄_w^* = -⋆_ℂ (w⁻¹ · ∂ (w · ⋆_ℂ ·))` on `U_ℂ`. -/
def localDelBarAdj (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) (p q : ℕ) :
    SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + (q + 1)) →ₗ[ℂ]
      SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + q) :=
  if hbd : p ≤ d ∧ q + 1 ≤ d then
    { toFun := fun φ ↦
        -complexHodgeStar hσ (show (((d - (q + 1)) + (d - p)) + 1) + (p + q) = 2 * d by omega)
          (smulSmoothForm (fun y ↦ ((w y)⁻¹ : ℂ)) (contMDiff_ofReal_invWeight hw_sm hw_pos)
            ((ofComplexManifold (Fin d → ℂ) U_ℂ).del
              (smulSmoothForm (fun y ↦ (w y : ℂ)) (contMDiff_ofReal_weight hw_sm)
                (complexHodgeStar hσ
                  (show (p + (q + 1)) + ((d - (q + 1)) + (d - p)) = 2 * d by omega) φ))))
      map_add' := fun _ _ ↦ by
        rw [map_add, smulSmoothForm_add', map_add, smulSmoothForm_add', map_add, neg_add]
      map_smul' := fun _ _ ↦ by
        rw [map_smul, smulSmoothForm_smul', map_smul, smulSmoothForm_smul', map_smul, smul_neg,
          RingHom.id_apply] }
  else 0

/-- `localDelBarAdj` vanishes when `d < p ∨ d < q + 1`. -/
theorem localDelBarAdj_eq_zero_of_lt (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) {p q : ℕ}
    (hgt : d < p ∨ d < q + 1) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + (q + 1))) :
    localDelBarAdj hσ hw_sm hw_pos p q φ = 0 := by
  have hnot : ¬ (p ≤ d ∧ q + 1 ≤ d) := by omega
  simp only [localDelBarAdj, hnot, ↓reduceDIte, LinearMap.zero_apply]

/-- `localDelBarAdj` maps `(p, q + 1)`-forms to `(p, q)`-forms. -/
theorem localDelBarAdj_isOfType (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) {p q : ℕ}
    {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + (q + 1))}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) U_ℂ) p (q + 1)) :
    (localDelBarAdj hσ hw_sm hw_pos p q φ).IsOfType (ofComplexManifold (Fin d → ℂ) U_ℂ) p q := by
  by_cases hbd : p ≤ d ∧ q + 1 ≤ d
  · simp only [localDelBarAdj, hbd.1, hbd.2, and_self, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
    let ψ₁ := smulSmoothForm (fun y ↦ (w y : ℂ)) (contMDiff_ofReal_weight hw_sm)
      (complexHodgeStar hσ (show (p + (q + 1)) + ((d - (q + 1)) + (d - p)) = 2 * d by omega) φ)
    have hψ₁ : ψ₁.IsOfType (ofComplexManifold (Fin d → ℂ) U_ℂ) (d - (q + 1)) (d - p) :=
      smulSmoothForm_isOfType' _ (contMDiff_ofReal_weight hw_sm)
        (complexHodgeStar_isOfType hσ
          (show (p + (q + 1)) + ((d - (q + 1)) + (d - p)) = 2 * d by omega) hbd.1 hbd.2 hφ)
    have h1 : ((ofComplexManifold (Fin d → ℂ) U_ℂ).del ψ₁).IsOfType
        (ofComplexManifold (Fin d → ℂ) U_ℂ) (d - q) (d - p) := by
      have hd := hψ₁.del
      rwa [show d - (q + 1) + 1 = d - q by omega] at hd
    have h2 : (smulSmoothForm (fun y ↦ ((w y)⁻¹ : ℂ)) (contMDiff_ofReal_invWeight hw_sm hw_pos)
        ((ofComplexManifold (Fin d → ℂ) U_ℂ).del ψ₁)).IsOfType
        (ofComplexManifold (Fin d → ℂ) U_ℂ) (d - q) (d - p) := by
      rw [SmoothForm.isOfType_iff_forall] at h1 ⊢
      refine ⟨h1.1, fun y ↦ ?_⟩
      have heq : (smulSmoothForm (fun y ↦ ((w y)⁻¹ : ℂ)) (contMDiff_ofReal_invWeight hw_sm hw_pos)
          ((ofComplexManifold (Fin d → ℂ) U_ℂ).del ψ₁)).1 y =
          ((w y)⁻¹ : ℂ) • ((ofComplexManifold (Fin d → ℂ) U_ℂ).del ψ₁).1 y := by
        ext v; exact smulSmoothForm_apply _ _ _ y v
      rw [heq]; exact (h1.2 y).smul _
    have h3 := complexHodgeStar_isOfType hσ
      (show (((d - (q + 1)) + (d - p)) + 1) + (p + q) = 2 * d by omega)
      (Nat.sub_le d q) (Nat.sub_le d p) h2
    rw [Nat.sub_sub_self hbd.1, Nat.sub_sub_self (by omega : q ≤ d)] at h3
    exact ((ofComplexManifold (Fin d → ℂ) U_ℂ).mem_typeForms p q _).mp
      (Submodule.neg_mem _ (((ofComplexManifold (Fin d → ℂ) U_ℂ).mem_typeForms p q _).mpr h3))
  · simp only [localDelBarAdj, hbd, ↓reduceDIte, LinearMap.zero_apply]
    exact ((ofComplexManifold (Fin d → ℂ) U_ℂ).mem_typeForms p q 0).mp (Submodule.zero_mem _)

/-- Local twisted Dolbeault Laplacian `Δ_{∂̄, w} = ∂̄ ∂̄_w^* + ∂̄_w^* ∂̄` on `U_ℂ`. -/
def localDolbeaultLaplacian (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) (p : ℕ) :
    (q : ℕ) → SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + q) →ₗ[ℂ]
      SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + q)
  | 0 => (localDelBarAdj hσ hw_sm hw_pos p 0).comp
      ((ofComplexManifold (Fin d → ℂ) U_ℂ).delBar (k := p + 0))
  | q + 1 =>
      ((ofComplexManifold (Fin d → ℂ) U_ℂ).delBar (k := p + q)).comp
        (localDelBarAdj hσ hw_sm hw_pos p q) +
      (localDelBarAdj hσ hw_sm hw_pos p (q + 1)).comp
        ((ofComplexManifold (Fin d → ℂ) U_ℂ).delBar (k := p + (q + 1)))

/-- Evaluation of `localDolbeaultLaplacian` in antiholomorphic degree `0`. -/
@[simp] theorem localDolbeaultLaplacian_zero_apply (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) (p : ℕ)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + 0)) :
    localDolbeaultLaplacian hσ hw_sm hw_pos p 0 φ =
      localDelBarAdj hσ hw_sm hw_pos p 0 ((ofComplexManifold (Fin d → ℂ) U_ℂ).delBar φ) := rfl

/-- Evaluation of `localDolbeaultLaplacian` in antiholomorphic degree `q + 1`. -/
@[simp] theorem localDolbeaultLaplacian_succ_apply (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) (p q : ℕ)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + (q + 1))) :
    localDolbeaultLaplacian hσ hw_sm hw_pos p (q + 1) φ =
      (ofComplexManifold (Fin d → ℂ) U_ℂ).delBar (localDelBarAdj hσ hw_sm hw_pos p q φ) +
      localDelBarAdj hσ hw_sm hw_pos p (q + 1)
        ((ofComplexManifold (Fin d → ℂ) U_ℂ).delBar φ) := rfl

/-- `localDolbeaultLaplacian` preserves bidegree `(p, q)`. -/
theorem localDolbeaultLaplacian_isOfType (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) (p : ℕ) :
    ∀ {q : ℕ} {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + q)},
      φ.IsOfType (ofComplexManifold (Fin d → ℂ) U_ℂ) p q →
      (localDolbeaultLaplacian hσ hw_sm hw_pos p q φ).IsOfType
        (ofComplexManifold (Fin d → ℂ) U_ℂ) p q
  | 0, _, hφ => localDelBarAdj_isOfType hσ hw_sm hw_pos hφ.delBar
  | q + 1, _, hφ => ((ofComplexManifold (Fin d → ℂ) U_ℂ).mem_typeForms p (q + 1) _).mp
      (Submodule.add_mem _
        (((ofComplexManifold (Fin d → ℂ) U_ℂ).mem_typeForms p (q + 1) _).mpr
          (localDelBarAdj_isOfType hσ hw_sm hw_pos hφ).delBar)
        (((ofComplexManifold (Fin d → ℂ) U_ℂ).mem_typeForms p (q + 1) _).mpr
          (localDelBarAdj_isOfType hσ hw_sm hw_pos hφ.delBar)))

/-- Pointwise first-order directional operator of `localDelBarAdj` (independent of `w`). -/
def localDelBarAdjDirOp (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ)
    (x : CoordinateSpace (2 * d)) (r : Fin (2 * d)) :
    TypeFormFiber d p (q + 1) →L[ℂ] TypeFormFiber d p q :=
  if hbd : p ≤ d ∧ q + 1 ≤ d then
    -((altToTypeCLM d p q).comp
      ((hodgeStarOp hσ (show (((d - (q + 1)) + (d - p)) + 1) + (p + q) = 2 * d by omega) x).comp
        ((delDirOp d ((d - (q + 1)) + (d - p)) r).comp
          ((hodgeStarOp hσ (show (p + (q + 1)) + ((d - (q + 1)) + (d - p)) = 2 * d by omega)
            x).comp (typeToAltCLM d p (q + 1))))))
  else 0

/-- Pointwise zeroth-order operator of `localDelBarAdj` on `chartDom U_ℂ`. -/
def localDelBarAdjZeroOp (hσ : σ.IsKahler (Fin d → ℂ)) (w : U_ℂ → ℝ) (p q : ℕ)
    (x : CoordinateSpace (2 * d)) :
    TypeFormFiber d p (q + 1) →L[ℂ] TypeFormFiber d p q :=
  if hbd : p ≤ d ∧ q + 1 ≤ d then
    let l := (d - (q + 1)) + (d - p)
    let M : CoordinateSpace (2 * d) → (TypeFormFiber d p (q + 1) →L[ℂ] AltFormFiber d l) :=
      fun y ↦ ((realScalarCoord w y : ℝ) : ℂ) •
        ((hodgeStarOp hσ (by omega) y).comp (typeToAltCLM d p (q + 1)))
    (-(((realScalarCoord w x)⁻¹ : ℝ) : ℂ)) • ∑ r : Fin (2 * d),
      (altToTypeCLM d p q).comp ((hodgeStarOp hσ (by omega) x).comp
        ((delDirOp d l r).comp (lineDeriv ℝ M x (coordBasis r))))
  else 0

/-- `localDelBarAdjDirOp` is `C^∞` on `chartDom U_ℂ`. -/
theorem contDiffOn_localDelBarAdjDirOp (hσ : σ.IsKahler (Fin d → ℂ)) (p q : ℕ) (r : Fin (2 * d)) :
    ContDiffOn ℝ ∞ (fun x ↦ localDelBarAdjDirOp hσ p q x r) (chartDom U_ℂ) := by
  by_cases hbd : p ≤ d ∧ q + 1 ≤ d
  · simp only [localDelBarAdjDirOp, hbd.1, hbd.2, and_self, ↓reduceDIte]
    exact (contDiffOn_clm_comp contDiffOn_const
      (contDiffOn_clm_comp (contDiffOn_hodgeStarOp hσ _)
        (contDiffOn_clm_comp contDiffOn_const
          (contDiffOn_clm_comp (contDiffOn_hodgeStarOp hσ _) contDiffOn_const)))).neg
  · simp only [localDelBarAdjDirOp, hbd, ↓reduceDIte]; exact contDiffOn_const

/-- `localDelBarAdjZeroOp` is `C^∞` on `chartDom U_ℂ`. -/
theorem contDiffOn_localDelBarAdjZeroOp (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) (p q : ℕ) :
    ContDiffOn ℝ ∞ (localDelBarAdjZeroOp hσ w p q) (chartDom U_ℂ) := by
  by_cases hbd : p ≤ d ∧ q + 1 ≤ d
  · let l := (d - (q + 1)) + (d - p)
    let M : CoordinateSpace (2 * d) → (TypeFormFiber d p (q + 1) →L[ℂ] AltFormFiber d l) :=
      fun y ↦ ((realScalarCoord w y : ℝ) : ℂ) •
        ((hodgeStarOp hσ (by omega) y).comp (typeToAltCLM d p (q + 1)))
    have hM : ContDiffOn ℝ ∞ M (chartDom U_ℂ) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_realScalarCoord hw_sm)).smul
        (contDiffOn_clm_comp (contDiffOn_hodgeStarOp hσ _) contDiffOn_const)
    have hwinv : ContDiffOn ℝ ∞ (fun x ↦ -(((realScalarCoord w x)⁻¹ : ℝ) : ℂ)) (chartDom U_ℂ) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((contDiffOn_realScalarCoord hw_sm).inv fun x hx ↦ by
          rw [realScalarCoord_of_mem w hx]; exact (hw_pos _).ne')).neg
    have hsum : ContDiffOn ℝ ∞ (fun x ↦ ∑ r : Fin (2 * d), (altToTypeCLM d p q).comp
        ((hodgeStarOp hσ (by omega) x).comp
          ((delDirOp d l r).comp (lineDeriv ℝ M x (coordBasis r))))) (chartDom U_ℂ) :=
      ContDiffOn.sum fun r _ ↦ contDiffOn_clm_comp contDiffOn_const
        (contDiffOn_clm_comp (contDiffOn_hodgeStarOp hσ _)
          (contDiffOn_clm_comp contDiffOn_const (contDiffOn_lineDeriv (isOpen_chartDom U_ℂ) hM _)))
    have heq : (localDelBarAdjZeroOp hσ w p q) = fun x ↦
        (-(((realScalarCoord w x)⁻¹ : ℝ) : ℂ)) • ∑ r : Fin (2 * d), (altToTypeCLM d p q).comp
          ((hodgeStarOp hσ (by omega) x).comp
            ((delDirOp d l r).comp (lineDeriv ℝ M x (coordBasis r)))) :=
      funext fun x ↦ by simp only [localDelBarAdjZeroOp, hbd.1, hbd.2, and_self, ↓reduceDIte, M, l]
    rw [heq]; exact hwinv.smul hsum
  · have heq : localDelBarAdjZeroOp hσ w p q = fun _ ↦ 0 :=
      funext fun x ↦ by simp only [localDelBarAdjZeroOp, hbd, ↓reduceDIte]
    rw [heq]; exact contDiffOn_const

/-- Exact first-order coordinate representation of `localDelBarAdj` on `(p, q + 1)`-forms. -/
theorem typeFormProj_localDelBarAdj_eq (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) (p q : ℕ)
    (β : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + (q + 1)))
    (hβ : β.IsOfType (ofComplexManifold (Fin d → ℂ) U_ℂ) p (q + 1))
    {x : CoordinateSpace (2 * d)} (hx : x ∈ chartDom U_ℂ) :
    typeFormProj d p q (formCoordFun (localDelBarAdj hσ hw_sm hw_pos p q β) x) =
      ∑ r : Fin (2 * d), localDelBarAdjDirOp hσ p q x r
          (lineDeriv ℝ (fun y ↦ typeFormProj d p (q + 1) (formCoordFun β y)) x (coordBasis r)) +
        localDelBarAdjZeroOp hσ w p q x (typeFormProj d p (q + 1) (formCoordFun β x)) := by
  by_cases hbd : p ≤ d ∧ q + 1 ≤ d
  · let l := (d - (q + 1)) + (d - p)
    have hkl : (p + (q + 1)) + l = 2 * d := by omega
    have hlk : (l + 1) + (p + q) = 2 * d := by omega
    let u := fun y ↦ typeFormProj d p (q + 1) (formCoordFun β y)
    let M : CoordinateSpace (2 * d) → (TypeFormFiber d p (q + 1) →L[ℂ] AltFormFiber d l) :=
      fun y ↦ ((realScalarCoord w y : ℝ) : ℂ) •
        ((hodgeStarOp hσ hkl y).comp (typeToAltCLM d p (q + 1)))
    have hM_cd : ContDiffOn ℝ ∞ M (chartDom U_ℂ) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_realScalarCoord hw_sm)).smul
        (contDiffOn_clm_comp (contDiffOn_hodgeStarOp hσ hkl) contDiffOn_const)
    have hu_cd : ContDiffOn ℝ ∞ u (chartDom U_ℂ) :=
      (typeFormProj d p (q + 1)).contDiff.comp_contDiffOn (contDiffOn_formCoordFun β)
    let ψ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ l :=
      smulSmoothForm (fun y ↦ (w y : ℂ)) (contMDiff_ofReal_weight hw_sm)
        (complexHodgeStar hσ hkl β)
    have hψ_eq : (fun y ↦ altFormToFiber d l (formCoordFun ψ y)) =ᶠ[𝓝 x] fun y ↦ M y (u y) := by
      filter_upwards [(isOpen_chartDom U_ℂ).mem_nhds hx] with y hy
      rw [formCoordFun_of_mem ψ hy]
      let yU : U_ℂ := ⟨coordToComplex d y, hy⟩
      let a : (Fin d → ℂ) [⋀^Fin l]→L[ℝ] ℂ := (complexHodgeStar hσ hkl β).1 yU
      have hsm : (ψ.1 yU : (Fin d → ℂ) [⋀^Fin l]→L[ℝ] ℂ) = (w yU : ℂ) • a := by
        ext v; exact smulSmoothForm_apply _ _ _ yU v
      change altFormToFiber d l (ψ.1 yU : (Fin d → ℂ) [⋀^Fin l]→L[ℝ] ℂ) = _
      rw [hsm, altFormToFiber_smul, show altFormToFiber d l a =
          hodgeStarOp hσ hkl y (altFormToFiber d (p + (q + 1)) (β.1 yU)) from
        (hodgeStarOp_apply hσ hkl β hy).symm]
      simp only [M, u, smul_apply, ContinuousLinearMap.comp_apply, typeToAltCLM_apply,
        realScalarCoord_of_mem w hy, formCoordFun_of_mem β hy, yU]
      have hty := hβ.apply yU
      rw [toEndomorphism_ofComplexManifold] at hty; rw [typeFormIncl_typeFormProj hty]
    have hM_diff : DifferentiableAt ℝ M x :=
      (hM_cd.contDiffAt ((isOpen_chartDom U_ℂ).mem_nhds hx)).differentiableAt (by simp)
    have hu_diff : DifferentiableAt ℝ u x :=
      (hu_cd.contDiffAt ((isOpen_chartDom U_ℂ).mem_nhds hx)).differentiableAt (by simp)
    have hdelψ' : altFormToFiber d (l + 1)
          (formCoordFun ((ofComplexManifold (Fin d → ℂ) U_ℂ).del ψ) x) =
        ∑ r : Fin (2 * d), delDirOp d l r
          ((lineDeriv ℝ M x (coordBasis r)) (u x) + M x (lineDeriv ℝ u x (coordBasis r))) := by
      rw [altFormToFiber_del_eq ψ hx]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [hψ_eq.lineDeriv_eq, lineDeriv_clm_apply hM_diff hu_diff]
    have hstep1 : typeFormProj d p q (formCoordFun (localDelBarAdj hσ hw_sm hw_pos p q β) x) =
        -(altToTypeCLM d p q (hodgeStarOp hσ hlk x ((((realScalarCoord w x)⁻¹ : ℝ) : ℂ) •
          altFormToFiber d (l + 1)
            (formCoordFun ((ofComplexManifold (Fin d → ℂ) U_ℂ).del ψ) x)))) := by
      rw [formCoordFun_of_mem _ hx]
      simp only [localDelBarAdj, hbd.1, hbd.2, and_self, ↓reduceDIte, LinearMap.coe_mk,
        AddHom.coe_mk]
      let xU : U_ℂ := ⟨coordToComplex d x, hx⟩
      let η : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (l + 1) :=
        smulSmoothForm (fun y ↦ ((w y)⁻¹ : ℂ)) (contMDiff_ofReal_invWeight hw_sm hw_pos)
          ((ofComplexManifold (Fin d → ℂ) U_ℂ).del ψ)
      let b : (Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ := (complexHodgeStar hσ hlk η).1 xU
      change typeFormProj d p q (-b) = _
      rw [map_neg]; congr 1
      have hst := hodgeStarOp_apply hσ hlk η hx
      let c : (Fin d → ℂ) [⋀^Fin (l + 1)]→L[ℝ] ℂ :=
        ((ofComplexManifold (Fin d → ℂ) U_ℂ).del ψ).1 xU
      have hηx : (η.1 xU : (Fin d → ℂ) [⋀^Fin (l + 1)]→L[ℝ] ℂ) = (((w xU)⁻¹ : ℝ) : ℂ) • c := by
        ext v; change (η.1 xU) v = (((w xU)⁻¹ : ℝ) : ℂ) * c v
        rw [Complex.ofReal_inv]; exact smulSmoothForm_apply _ _ _ xU v
      change hodgeStarOp hσ hlk x (altFormToFiber d (l + 1)
          (η.1 xU : (Fin d → ℂ) [⋀^Fin (l + 1)]→L[ℝ] ℂ)) = altFormToFiber d (p + q) b at hst
      rw [hηx, altFormToFiber_smul, ← realScalarCoord_of_mem w hx] at hst
      rw [altToTypeCLM_apply, show formCoordFun ((ofComplexManifold (Fin d → ℂ) U_ℂ).del ψ) x = c
        from formCoordFun_of_mem _ hx, hst, altFormOfFiber_altFormToFiber]
    rw [hstep1, hdelψ', map_smul, map_smul, map_sum, map_sum]
    have hwx_ne : ((realScalarCoord w x : ℝ) : ℂ) ≠ 0 := by
      rw [realScalarCoord_of_mem w hx]; exact Complex.ofReal_ne_zero.mpr (hw_pos _).ne'
    simp only [map_add, Finset.sum_add_distrib, smul_add, neg_add, Finset.smul_sum,
      ← Finset.sum_neg_distrib]
    rw [add_comm]; congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [localDelBarAdjDirOp, hbd.1, hbd.2, and_self, ↓reduceDIte, M, _root_.neg_apply,
        ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_smul]
      rw [Complex.ofReal_inv, inv_mul_cancel₀ hwx_ne, one_smul]
    · simp only [localDelBarAdjZeroOp, hbd.1, hbd.2, and_self, ↓reduceDIte, M, l,
        FunLike.coe_sum, Finset.sum_apply, neg_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ rfl
  · simp only [localDelBarAdj, localDelBarAdjDirOp, localDelBarAdjZeroOp, hbd, ↓reduceDIte,
      LinearMap.zero_apply, _root_.zero_apply, Finset.sum_const_zero, add_zero]
    rw [formCoordFun_of_mem _ hx]; exact map_zero _

/-- Second-order leading operator coefficients `T_{jk}(x)` of `localDolbeaultLaplacian`. -/
def laplacianLeadOp (hσ : σ.IsKahler (Fin d → ℂ)) (p : ℕ) :
    (q : ℕ) → CoordinateSpace (2 * d) → Fin (2 * d) → Fin (2 * d) →
      (TypeFormFiber d p q →L[ℂ] TypeFormFiber d p q)
  | 0, x, j, k => (localDelBarAdjDirOp hσ p 0 x j).comp (delBarTypeDirOp d p 0 k)
  | q + 1, x, j, k =>
      (delBarTypeDirOp d p q j).comp (localDelBarAdjDirOp hσ p q x k) +
      (localDelBarAdjDirOp hσ p (q + 1) x j).comp (delBarTypeDirOp d p (q + 1) k)

/-- First-order operator coefficients `B_j(x)` of `localDolbeaultLaplacian`. -/
def laplacianFirstOp (hσ : σ.IsKahler (Fin d → ℂ)) (w : U_ℂ → ℝ) (p : ℕ) :
    (q : ℕ) → CoordinateSpace (2 * d) → Fin (2 * d) →
      (TypeFormFiber d p q →L[ℂ] TypeFormFiber d p q)
  | 0, x, j => (localDelBarAdjZeroOp hσ w p 0 x).comp (delBarTypeDirOp d p 0 j)
  | q + 1, x, j =>
      (∑ k : Fin (2 * d), (delBarTypeDirOp d p q k).comp
        (lineDeriv ℝ (fun y ↦ localDelBarAdjDirOp hσ p q y j) x (coordBasis k))) +
      (delBarTypeDirOp d p q j).comp (localDelBarAdjZeroOp hσ w p q x) +
      (localDelBarAdjZeroOp hσ w p (q + 1) x).comp (delBarTypeDirOp d p (q + 1) j)

/-- Zeroth-order operator coefficient `C(x)` of `localDolbeaultLaplacian`. -/
def laplacianZeroOp (hσ : σ.IsKahler (Fin d → ℂ)) (w : U_ℂ → ℝ) (p : ℕ) :
    (q : ℕ) → CoordinateSpace (2 * d) → (TypeFormFiber d p q →L[ℂ] TypeFormFiber d p q)
  | 0, _ => 0
  | q + 1, x => ∑ k : Fin (2 * d), (delBarTypeDirOp d p q k).comp
      (lineDeriv ℝ (localDelBarAdjZeroOp hσ w p q) x (coordBasis k))

/-- `laplacianFirstOp` is `C^∞` on `chartDom U_ℂ`. -/
theorem contDiffOn_laplacianFirstOp (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) (p : ℕ) :
    ∀ (q : ℕ) (j : Fin (2 * d)),
      ContDiffOn ℝ ∞ (fun x ↦ laplacianFirstOp hσ w p q x j) (chartDom U_ℂ)
  | 0, _ => contDiffOn_clm_comp (contDiffOn_localDelBarAdjZeroOp hσ hw_sm hw_pos p 0)
      contDiffOn_const
  | q + 1, j =>
      ((ContDiffOn.sum fun k _ ↦ contDiffOn_clm_comp contDiffOn_const
        (contDiffOn_lineDeriv (isOpen_chartDom U_ℂ)
          (contDiffOn_localDelBarAdjDirOp hσ p q j) (coordBasis k))).add
        (contDiffOn_clm_comp contDiffOn_const
          (contDiffOn_localDelBarAdjZeroOp hσ hw_sm hw_pos p q))).add
        (contDiffOn_clm_comp (contDiffOn_localDelBarAdjZeroOp hσ hw_sm hw_pos p (q + 1))
          contDiffOn_const)

/-- `laplacianZeroOp` is `C^∞` on `chartDom U_ℂ`. -/
theorem contDiffOn_laplacianZeroOp (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) (p : ℕ) :
    ∀ (q : ℕ), ContDiffOn ℝ ∞ (laplacianZeroOp hσ w p q) (chartDom U_ℂ)
  | 0 => contDiffOn_const
  | q + 1 => ContDiffOn.sum fun k _ ↦ contDiffOn_clm_comp contDiffOn_const
      (contDiffOn_lineDeriv (isOpen_chartDom U_ℂ)
        (contDiffOn_localDelBarAdjZeroOp hσ hw_sm hw_pos p q) (coordBasis k))

private lemma typeFormProj_adj_delBar_eq (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) (p q : ℕ)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + q))
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) U_ℂ) p q) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) :
    typeFormProj d p q (formCoordFun (localDelBarAdj hσ hw_sm hw_pos p q
        ((ofComplexManifold (Fin d → ℂ) U_ℂ).delBar φ)) x) =
      ∑ j : Fin (2 * d), ∑ k : Fin (2 * d),
        localDelBarAdjDirOp hσ p q x j (delBarTypeDirOp d p q k
          (lineDeriv ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ typeFormProj d p q (formCoordFun φ z)) y
            (coordBasis k)) x (coordBasis j))) +
      ∑ j : Fin (2 * d), localDelBarAdjZeroOp hσ w p q x (delBarTypeDirOp d p q j
        (lineDeriv ℝ (fun z ↦ typeFormProj d p q (formCoordFun φ z)) x (coordBasis j))) := by
  let u := fun y ↦ typeFormProj d p q (formCoordFun φ y)
  have hu_cd : ContDiffOn ℝ ∞ u (chartDom U_ℂ) :=
    (typeFormProj d p q).contDiff.comp_contDiffOn (contDiffOn_formCoordFun φ)
  have hdu_diff (k : Fin (2 * d)) : DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ u y (coordBasis k)) x :=
    ((contDiffOn_lineDeriv (isOpen_chartDom U_ℂ) hu_cd (coordBasis k)).contDiffAt
      ((isOpen_chartDom U_ℂ).mem_nhds hx)).differentiableAt (by simp)
  have hterm_diff (k : Fin (2 * d)) :
      DifferentiableAt ℝ (fun y ↦ delBarTypeDirOp d p q k (lineDeriv ℝ u y (coordBasis k))) x :=
    ((delBarTypeDirOp d p q k).restrictScalars ℝ).differentiableAt.comp x (hdu_diff k)
  have hev : (fun y ↦ typeFormProj d p (q + 1)
        (formCoordFun ((ofComplexManifold (Fin d → ℂ) U_ℂ).delBar φ) y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ k : Fin (2 * d), delBarTypeDirOp d p q k (lineDeriv ℝ u y (coordBasis k)) := by
    filter_upwards [(isOpen_chartDom U_ℂ).mem_nhds hx] with y hy
    exact typeFormProj_delBar_eq φ hφ hy
  rw [typeFormProj_localDelBarAdj_eq hσ hw_sm hw_pos p q _ hφ.delBar hx,
    typeFormProj_delBar_eq φ hφ hx, map_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hev.lineDeriv_eq, lineDeriv_sum_at (fun k _ ↦ hterm_diff k), map_sum]
  exact Finset.sum_congr rfl fun k _ ↦
    congrArg (localDelBarAdjDirOp hσ p q x j)
      (lineDeriv_const_clm_comp ((delBarTypeDirOp d p q k).restrictScalars ℝ) (hdu_diff k))

private lemma typeFormProj_delBar_adj_eq (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) (p q : ℕ)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + (q + 1)))
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) U_ℂ) p (q + 1)) {x : CoordinateSpace (2 * d)}
    (hx : x ∈ chartDom U_ℂ) :
    typeFormProj d p (q + 1) (formCoordFun ((ofComplexManifold (Fin d → ℂ) U_ℂ).delBar
        (localDelBarAdj hσ hw_sm hw_pos p q φ)) x) =
      ∑ j : Fin (2 * d), ∑ k : Fin (2 * d),
        delBarTypeDirOp d p q j (localDelBarAdjDirOp hσ p q x k
          (lineDeriv ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ typeFormProj d p (q + 1) (formCoordFun φ z)) y
            (coordBasis k)) x (coordBasis j))) +
      ∑ j : Fin (2 * d),
        ((∑ k : Fin (2 * d), (delBarTypeDirOp d p q k).comp
            (lineDeriv ℝ (fun y ↦ localDelBarAdjDirOp hσ p q y j) x (coordBasis k))) +
          (delBarTypeDirOp d p q j).comp (localDelBarAdjZeroOp hσ w p q x))
          (lineDeriv ℝ (fun z ↦ typeFormProj d p (q + 1) (formCoordFun φ z)) x (coordBasis j)) +
      (∑ k : Fin (2 * d), (delBarTypeDirOp d p q k).comp
          (lineDeriv ℝ (localDelBarAdjZeroOp hσ w p q) x (coordBasis k)))
        (typeFormProj d p (q + 1) (formCoordFun φ x)) := by
  let u := fun y ↦ typeFormProj d p (q + 1) (formCoordFun φ y)
  have hu_cd : ContDiffOn ℝ ∞ u (chartDom U_ℂ) :=
    (typeFormProj d p (q + 1)).contDiff.comp_contDiffOn (contDiffOn_formCoordFun φ)
  have hu_diff : DifferentiableAt ℝ u x :=
    (hu_cd.contDiffAt ((isOpen_chartDom U_ℂ).mem_nhds hx)).differentiableAt (by simp)
  have hQ_diff : DifferentiableAt ℝ (localDelBarAdjZeroOp hσ w p q) x :=
    ((contDiffOn_localDelBarAdjZeroOp hσ hw_sm hw_pos p q).contDiffAt
      ((isOpen_chartDom U_ℂ).mem_nhds hx)).differentiableAt (by simp)
  have hP_diff (k : Fin (2 * d)) : DifferentiableAt ℝ (fun y ↦ localDelBarAdjDirOp hσ p q y k) x :=
    ((contDiffOn_localDelBarAdjDirOp hσ p q k).contDiffAt
      ((isOpen_chartDom U_ℂ).mem_nhds hx)).differentiableAt (by simp)
  have hdu_diff (k : Fin (2 * d)) : DifferentiableAt ℝ (fun y ↦ lineDeriv ℝ u y (coordBasis k)) x :=
    ((contDiffOn_lineDeriv (isOpen_chartDom U_ℂ) hu_cd (coordBasis k)).contDiffAt
      ((isOpen_chartDom U_ℂ).mem_nhds hx)).differentiableAt (by simp)
  have hev : (fun y ↦ typeFormProj d p q
        (formCoordFun (localDelBarAdj hσ hw_sm hw_pos p q φ) y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ k : Fin (2 * d), localDelBarAdjDirOp hσ p q y k (lineDeriv ℝ u y (coordBasis k)) +
        localDelBarAdjZeroOp hσ w p q y (u y) := by
    filter_upwards [(isOpen_chartDom U_ℂ).mem_nhds hx] with y hy
    exact typeFormProj_localDelBarAdj_eq hσ hw_sm hw_pos p q φ hφ hy
  rw [typeFormProj_delBar_eq _ (localDelBarAdj_isOfType hσ hw_sm hw_pos hφ) hx]
  have hterm (j : Fin (2 * d)) :
      delBarTypeDirOp d p q j (lineDeriv ℝ (fun y ↦ typeFormProj d p q
          (formCoordFun (localDelBarAdj hσ hw_sm hw_pos p q φ) y)) x (coordBasis j)) =
        (∑ k : Fin (2 * d), delBarTypeDirOp d p q j (localDelBarAdjDirOp hσ p q x k
          (lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (coordBasis k)) x (coordBasis j)))) +
        (∑ k : Fin (2 * d), delBarTypeDirOp d p q j
          ((lineDeriv ℝ (fun y ↦ localDelBarAdjDirOp hσ p q y k) x (coordBasis j))
            (lineDeriv ℝ u x (coordBasis k)))) +
        delBarTypeDirOp d p q j (localDelBarAdjZeroOp hσ w p q x (lineDeriv ℝ u x (coordBasis j))) +
        delBarTypeDirOp d p q j ((lineDeriv ℝ (localDelBarAdjZeroOp hσ w p q) x (coordBasis j))
          (u x)) := by
    rw [hev.lineDeriv_eq]
    let R := ContinuousLinearMap.restrictScalarsL ℂ (TypeFormFiber d p (q + 1))
      (TypeFormFiber d p q) ℝ ℝ
    have hPdu (k : Fin (2 * d)) : DifferentiableAt ℝ (fun y ↦ localDelBarAdjDirOp hσ p q y k
        (lineDeriv ℝ u y (coordBasis k))) x :=
      (R.differentiableAt.comp x (hP_diff k)).clm_apply (hdu_diff k)
    have hQu : DifferentiableAt ℝ (fun y ↦ localDelBarAdjZeroOp hσ w p q y (u y)) x :=
      (R.differentiableAt.comp x hQ_diff).clm_apply hu_diff
    rw [lineDeriv_add_at (DifferentiableAt.fun_sum fun k _ ↦ hPdu k) hQu,
      lineDeriv_sum_at (fun k _ ↦ hPdu k), lineDeriv_clm_apply hQ_diff hu_diff, map_add, map_add,
      map_sum]
    have hsplit : ∑ k : Fin (2 * d), delBarTypeDirOp d p q j
          (lineDeriv ℝ (fun y ↦ localDelBarAdjDirOp hσ p q y k (lineDeriv ℝ u y (coordBasis k)))
            x (coordBasis j)) =
        (∑ k : Fin (2 * d), delBarTypeDirOp d p q j (localDelBarAdjDirOp hσ p q x k
          (lineDeriv ℝ (fun y ↦ lineDeriv ℝ u y (coordBasis k)) x (coordBasis j)))) +
        ∑ k : Fin (2 * d), delBarTypeDirOp d p q j
          ((lineDeriv ℝ (fun y ↦ localDelBarAdjDirOp hσ p q y k) x (coordBasis j))
            (lineDeriv ℝ u x (coordBasis k))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [lineDeriv_clm_apply (hP_diff k) (hdu_diff k), map_add]; exact add_comm _ _
    rw [hsplit]; abel
  simp_rw [hterm, Finset.sum_add_distrib]
  have hswap : ∑ j : Fin (2 * d), ∑ k : Fin (2 * d), delBarTypeDirOp d p q j
        ((lineDeriv ℝ (fun y ↦ localDelBarAdjDirOp hσ p q y k) x (coordBasis j))
          (lineDeriv ℝ u x (coordBasis k))) =
      ∑ k : Fin (2 * d), ∑ j : Fin (2 * d), delBarTypeDirOp d p q j
        ((lineDeriv ℝ (fun y ↦ localDelBarAdjDirOp hσ p q y k) x (coordBasis j))
          (lineDeriv ℝ u x (coordBasis k))) := Finset.sum_comm
  rw [hswap]
  have hrhs1 : ∑ j : Fin (2 * d),
        ((∑ k : Fin (2 * d), (delBarTypeDirOp d p q k).comp
            (lineDeriv ℝ (fun y ↦ localDelBarAdjDirOp hσ p q y j) x (coordBasis k))) +
          (delBarTypeDirOp d p q j).comp (localDelBarAdjZeroOp hσ w p q x))
          (lineDeriv ℝ u x (coordBasis j)) =
      (∑ k : Fin (2 * d), ∑ j : Fin (2 * d), delBarTypeDirOp d p q j
        ((lineDeriv ℝ (fun y ↦ localDelBarAdjDirOp hσ p q y k) x (coordBasis j))
          (lineDeriv ℝ u x (coordBasis k)))) +
      ∑ j : Fin (2 * d), delBarTypeDirOp d p q j
        (localDelBarAdjZeroOp hσ w p q x (lineDeriv ℝ u x (coordBasis j))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply]
  have hrhs2 : (∑ k : Fin (2 * d), (delBarTypeDirOp d p q k).comp
        (lineDeriv ℝ (localDelBarAdjZeroOp hσ w p q) x (coordBasis k))) (u x) =
      ∑ j : Fin (2 * d), delBarTypeDirOp d p q j
        ((lineDeriv ℝ (localDelBarAdjZeroOp hσ w p q) x (coordBasis j)) (u x)) := by
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
  change _ = _ + _ + (∑ k : Fin (2 * d), (delBarTypeDirOp d p q k).comp
      (lineDeriv ℝ (localDelBarAdjZeroOp hσ w p q) x (coordBasis k))) (u x)
  rw [hrhs1, hrhs2]; abel

/-- Raw second-order expansion of `localDolbeaultLaplacian` before symmetrizing the principal
symbol. -/
theorem typeFormProj_localDolbeaultLaplacian_raw (hσ : σ.IsKahler (Fin d → ℂ)) {w : U_ℂ → ℝ}
    (hw_sm : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ) ∞ w) (hw_pos : ∀ y, 0 < w y) (p : ℕ) :
    ∀ (q : ℕ) (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U_ℂ ℂ (p + q)),
      φ.IsOfType (ofComplexManifold (Fin d → ℂ) U_ℂ) p q →
      ∀ {x : CoordinateSpace (2 * d)}, x ∈ chartDom U_ℂ →
      typeFormProj d p q (formCoordFun (localDolbeaultLaplacian hσ hw_sm hw_pos p q φ) x) =
        ∑ j : Fin (2 * d), ∑ k : Fin (2 * d), laplacianLeadOp hσ p q x j k
            (lineDeriv ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ typeFormProj d p q (formCoordFun φ z)) y
              (coordBasis k)) x (coordBasis j)) +
          ∑ j : Fin (2 * d), laplacianFirstOp hσ w p q x j
            (lineDeriv ℝ (fun z ↦ typeFormProj d p q (formCoordFun φ z)) x (coordBasis j)) +
          laplacianZeroOp hσ w p q x (typeFormProj d p q (formCoordFun φ x))
  | 0, φ, hφ, x, hx => by
    rw [localDolbeaultLaplacian_zero_apply, typeFormProj_adj_delBar_eq hσ hw_sm hw_pos p 0 φ hφ hx]
    simp [laplacianLeadOp, laplacianFirstOp, laplacianZeroOp]
  | q + 1, φ, hφ, x, hx => by
    rw [localDolbeaultLaplacian_succ_apply, formCoordFun_of_mem _ hx]
    let a : (Fin d → ℂ) [⋀^Fin (p + (q + 1))]→L[ℝ] ℂ :=
      ((ofComplexManifold (Fin d → ℂ) U_ℂ).delBar (localDelBarAdj hσ hw_sm hw_pos p q φ)).1
        ⟨coordToComplex d x, hx⟩
    let b : (Fin d → ℂ) [⋀^Fin (p + (q + 1))]→L[ℝ] ℂ :=
      (localDelBarAdj hσ hw_sm hw_pos p (q + 1)
        ((ofComplexManifold (Fin d → ℂ) U_ℂ).delBar φ)).1 ⟨coordToComplex d x, hx⟩
    have hsplit : typeFormProj d p (q + 1) (a + b) =
        typeFormProj d p (q + 1) (formCoordFun
            ((ofComplexManifold (Fin d → ℂ) U_ℂ).delBar (localDelBarAdj hσ hw_sm hw_pos p q φ)) x) +
        typeFormProj d p (q + 1) (formCoordFun (localDelBarAdj hσ hw_sm hw_pos p (q + 1)
            ((ofComplexManifold (Fin d → ℂ) U_ℂ).delBar φ)) x) := by
      rw [map_add, formCoordFun_of_mem _ hx, formCoordFun_of_mem _ hx]
    change typeFormProj d p (q + 1) (a + b) = _
    rw [hsplit, typeFormProj_delBar_adj_eq hσ hw_sm hw_pos p q φ hφ hx,
      typeFormProj_adj_delBar_eq hσ hw_sm hw_pos p (q + 1) φ hφ hx]
    have hL : ∀ j k, (laplacianLeadOp hσ p (q + 1) x j k)
        (lineDeriv ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ typeFormProj d p (q + 1) (formCoordFun φ z)) y
          (coordBasis k)) x (coordBasis j)) =
        delBarTypeDirOp d p q j (localDelBarAdjDirOp hσ p q x k
          (lineDeriv ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ typeFormProj d p (q + 1) (formCoordFun φ z)) y
            (coordBasis k)) x (coordBasis j))) +
        localDelBarAdjDirOp hσ p (q + 1) x j (delBarTypeDirOp d p (q + 1) k
          (lineDeriv ℝ (fun y ↦ lineDeriv ℝ (fun z ↦ typeFormProj d p (q + 1) (formCoordFun φ z)) y
            (coordBasis k)) x (coordBasis j))) := fun _ _ ↦ rfl
    have hF : ∀ j, (laplacianFirstOp hσ w p (q + 1) x j)
        (lineDeriv ℝ (fun z ↦ typeFormProj d p (q + 1) (formCoordFun φ z)) x (coordBasis j)) =
        ((∑ k : Fin (2 * d), (delBarTypeDirOp d p q k).comp
            (lineDeriv ℝ (fun y ↦ localDelBarAdjDirOp hσ p q y j) x (coordBasis k))) +
          (delBarTypeDirOp d p q j).comp (localDelBarAdjZeroOp hσ w p q x))
          (lineDeriv ℝ (fun z ↦ typeFormProj d p (q + 1) (formCoordFun φ z)) x (coordBasis j)) +
        localDelBarAdjZeroOp hσ w p (q + 1) x (delBarTypeDirOp d p (q + 1) j
          (lineDeriv ℝ (fun z ↦ typeFormProj d p (q + 1) (formCoordFun φ z)) x (coordBasis j))) :=
      fun _ ↦ rfl
    simp_rw [hL, hF, Finset.sum_add_distrib]
    change _ = _ + _ + (∑ k : Fin (2 * d), (delBarTypeDirOp d p q k).comp
      (lineDeriv ℝ (localDelBarAdjZeroOp hσ w p q) x (coordBasis k)))
      (typeFormProj d p (q + 1) (formCoordFun φ x))
    abel

end LocalLaplacian

end AlgebraicGeometry.Kollar
