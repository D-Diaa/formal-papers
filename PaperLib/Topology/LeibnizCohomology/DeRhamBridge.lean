module

public import PaperLib.Topology.LeibnizCohomology.ChevalleyComparison.LowDegree
public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent
public import TauCeti.Geometry.Manifold.VectorField.AddCircle

import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Lodder's De Rham-to-Leibniz Cochain Realization on Smooth Manifolds

This module formalizes Palais and Lodder's realization of the de Rham complex of a smooth real
manifold inside the Chevalley–Eilenberg and Loday–Pirashvili Leibniz cochain complexes of the Lie
algebra of smooth vector fields with coefficients in smooth real-valued functions:

1. **Vector-field evaluation of smooth differential forms**:
   on any smooth real manifold `M` modelled on a finite-dimensional real normed space `E` (possibly
   with boundary or corners), evaluating a smooth real `k`-form `φ : SmoothForm I M ℝ k` on `k`
   smooth vector fields `X : Fin k → (LieAlgebroid.tangent I M).Sections` defines a smooth real
   function `SmoothForm.evalSections I φ X : C^∞⟮I, M; ℝ⟯`. Bundling across `X` and `φ` produces
   the Chevalley–Eilenberg evaluation homomorphism `SmoothForm.toChevalleyCochain I k` and the
   multilinear Leibniz evaluation homomorphism `SmoothForm.toLeibnizCochain I k`.
2. **Palais–Lodder exterior-to-Leibniz cochain theorem**:
   when `M` is Hausdorff (`[T2Space M]`), so smooth functions `C^∞⟮I, M; ℝ⟯` form a Lie module
   and symmetric Leibniz bimodule over `(LieAlgebroid.tangent I M).Sections` via directional
   differentiation, the evaluation maps intertwine the manifold exterior derivative `mextDerivₗ`
   with the Chevalley–Eilenberg and Loday–Pirashvili coboundaries in every degree `k ≥ 0`
   (`SmoothForm.toChevalleyCochain_mextDerivₗ`, `SmoothForm.toLeibnizCochain_mextDerivₗ`).
   Assembling all degrees yields `ModuleCat ℝ` cochain-complex morphisms
   `SmoothForm.deRhamToChevalleyChainMap` and `SmoothForm.deRhamToLeibnizChainMap`, together with
   the Lodder cohomology homomorphisms `DeRhamCohomology.toChevalleyCohomology` and
   `DeRhamCohomology.toLeibnizCohomology` satisfying
   `toLeibnizCohomology = κ^k ∘ toChevalleyCohomology`.
3. **Degree-zero de Rham-to-Leibniz isomorphism**:
   in degree `0`, `SmoothForm.toLeibnizCochainZeroEquiv` identifies smooth `0`-forms with
   degree-`0` multilinear Leibniz cochains, global smooth vector-bundle section extension shows
   that a `0`-form is closed if and only if its Leibniz cochain is a `0`-cocycle, and the induced
   degree-`0` Lodder map lifts to an explicit `ℝ`-linear isomorphism
   `DeRhamCohomology.toLeibnizCohomologyZeroEquiv` (and
   `DeRhamCohomology.toChevalleyCohomologyZeroEquiv`).
4. **Non-vanishing topological class of the circle time form**:
   on the compact circle `AddCircle p` (`0 < p`), evaluating the closed angular time `1`-form
   `AddCircle.timeForm p` on the unit smooth vector field `AddCircle.unitTangentSection p` gives
   the constant function `1`. By Rolle's theorem along the periodic universal cover
   `ℝ → AddCircle p`, `toLeibnizCochain 𝓘(ℝ) 1 (timeForm p)` is not a Leibniz `1`-coboundary;
   consequently, its Lodder image in `HL^1(Γ(T(AddCircle p)); C^∞(AddCircle p))` is nonzero, the
   degree-`1` Lodder homomorphism on `AddCircle p` is nonzero, and the first Leibniz cohomology
   space of vector fields on `AddCircle p` is nontrivial.

## Main declarations

- `SmoothForm.evalSections`, `SmoothForm.toChevalleyCochain`, `SmoothForm.toLeibnizCochain`:
  smooth evaluation of differential `k`-forms on smooth vector fields and bundled
  Chevalley–Eilenberg / Leibniz cochain homomorphisms.
- `SmoothForm.toChevalleyCochain_mextDerivₗ`, `SmoothForm.toLeibnizCochain_mextDerivₗ`:
  Palais–Lodder cochain compatibility in all degrees `k ≥ 0`.
- `SmoothForm.deRhamToChevalleyChainMap`, `SmoothForm.deRhamToLeibnizChainMap`,
  `SmoothForm.deRhamToLeibnizChainMap_eq_comp`: categorical cochain-complex morphisms and their
  comparison factorization.
- `DeRhamCohomology.toChevalleyCohomology`, `DeRhamCohomology.toLeibnizCohomology`,
  `DeRhamCohomology.toLeibnizCohomology_eq_comp`: Lodder cohomology homomorphisms from de Rham
  cohomology to Chevalley–Eilenberg and Leibniz cohomology.
- `SmoothForm.toFunctionsZeroEquiv`, `SmoothForm.toLeibnizCochainZeroEquiv`,
  `SmoothForm.mem_closedForms_zero_iff_toLeibnizCochain_mem_cocycles`,
  `DeRhamCohomology.toLeibnizCohomologyZeroEquiv`,
  `DeRhamCohomology.toChevalleyCohomologyZeroEquiv`: degree-`0` cochain and cohomology
  isomorphisms.
- `AddCircle.unitTangentSection`, `AddCircle.timeFormClosed`, `AddCircle.timeFormDeRhamClass`,
  `AddCircle.toLeibnizCochain_timeForm_notMem_coboundaries`,
  `AddCircle.toLeibnizCohomology_timeFormDeRhamClass_ne_zero`,
  `AddCircle.toLeibnizCohomology_one_ne_zero`,
  `AddCircle.nontrivial_tangentLeibnizCohomology_one`: non-vanishing of the circle time class in
  degree-`1` Leibniz cohomology.

## Source correspondence

- `def:lc_derham_evaluation`: `SmoothForm.contMDiff_apply_sections`, `SmoothForm.evalSections`,
  `SmoothForm.toChevalleyCochain`, `SmoothForm.toLeibnizCochain`,
  `SmoothForm.toMultilinearMap_toChevalleyCochain`.
- `thm:lc_palais_lodder_cochain_map`: `SmoothForm.toLeibnizCochain_mextDerivₗ`,
  `SmoothForm.toChevalleyCochain_mextDerivₗ`, `SmoothForm.deRhamToChevalleyChainMap`,
  `SmoothForm.deRhamToLeibnizChainMap`, `SmoothForm.deRhamToLeibnizChainMap_eq_comp`,
  `DeRhamCohomology.toChevalleyCohomology`, `DeRhamCohomology.toLeibnizCohomology`,
  `DeRhamCohomology.toLeibnizCohomology_eq_comp`.
- `prop:lc_degree_zero_derham_leibniz`: `SmoothForm.toFunctionsZeroEquiv`,
  `SmoothForm.toLeibnizCochainZeroEquiv`, `SmoothForm.toLeibnizCochainZeroEquiv_toLinearMap`,
  `SmoothForm.mem_closedForms_zero_iff_toLeibnizCochain_mem_cocycles`,
  `DeRhamCohomology.toLeibnizCohomologyZeroEquiv`,
  `DeRhamCohomology.toChevalleyCohomologyZeroEquiv`.
- `thm:lc_circle_timeform_nontrivial`: `AddCircle.unitTangentSection`,
  `AddCircle.evalSections_timeForm_unitTangentSection`,
  `AddCircle.toLeibnizCochain_timeForm_mem_cocycles`,
  `AddCircle.toLeibnizCochain_timeForm_notMem_coboundaries`,
  `AddCircle.timeFormClosed`, `AddCircle.timeFormDeRhamClass`,
  `AddCircle.toLeibnizCohomology_timeFormDeRhamClass_ne_zero`,
  `AddCircle.toChevalleyCohomology_timeFormDeRhamClass_ne_zero`,
  `AddCircle.toLeibnizCohomology_one_ne_zero`,
  `AddCircle.nontrivial_tangentLeibnizCohomology_one`.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory Manifold VectorField
open scoped ContDiff

/-! ### Section 1: Vector-Field Evaluation of Smooth Differential Forms -/

namespace SmoothForm

open TauCeti TauCeti.SmoothForm

section Evaluation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Evaluating a smooth real differential `k`-form `φ` on a `k`-tuple of smooth vector fields
`X : Fin k → (LieAlgebroid.tangent I M).Sections` produces a smooth real-valued function on `M`. -/
theorem contMDiff_apply_sections {k : ℕ} (φ : SmoothForm I M ℝ k)
    (X : Fin k → (LieAlgebroid.tangent I M).Sections) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x ↦ φ.1 x (fun i ↦ (LieAlgebroid.tangent I M).sectionsEquiv (X i) x)) := by
  have h := φ.contMDiff.continuousAlternatingMap_bundle_apply (b := id)
    (v := fun i x ↦ (LieAlgebroid.tangent I M).sectionsEquiv (X i) x)
    (fun i ↦ ((LieAlgebroid.tangent I M).sectionsEquiv (X i)).contMDiff)
  intro x₀
  have hx := (Bundle.contMDiffAt_totalSpace_iff (IM := I) (IB := I) (n := ∞)).mp (h x₀)
  simpa [Bundle.Trivial.eq_trivialization] using hx.2

/-- Bundled smooth function `x ↦ φ_x(X_0(x), …, X_{k-1}(x))` obtained by evaluating a smooth
differential `k`-form `φ` on `k` smooth vector fields `X`. -/
def evalSections {k : ℕ} (φ : SmoothForm I M ℝ k)
    (X : Fin k → (LieAlgebroid.tangent I M).Sections) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ φ.1 x (fun i ↦ (LieAlgebroid.tangent I M).sectionsEquiv (X i) x),
    contMDiff_apply_sections I φ X⟩

/-- Definitional characterization of `SmoothForm.evalSections` as a bundled `ContMDiffMap`. -/
theorem evalSections_def {k : ℕ} (φ : SmoothForm I M ℝ k)
    (X : Fin k → (LieAlgebroid.tangent I M).Sections) :
    evalSections I φ X =
      ⟨fun x ↦ φ.1 x (fun i ↦ (LieAlgebroid.tangent I M).sectionsEquiv (X i) x),
        contMDiff_apply_sections I φ X⟩ := rfl

@[simp, grind =]
theorem evalSections_apply {k : ℕ} (φ : SmoothForm I M ℝ k)
    (X : Fin k → (LieAlgebroid.tangent I M).Sections) (x : M) :
    evalSections I φ X x = φ.1 x (fun i ↦ (LieAlgebroid.tangent I M).sectionsEquiv (X i) x) := rfl

@[simp]
theorem evalSections_zero {k : ℕ} (X : Fin k → (LieAlgebroid.tangent I M).Sections) :
    evalSections I (0 : SmoothForm I M ℝ k) X = 0 := by
  ext x; rfl

@[simp]
theorem evalSections_add {k : ℕ} (φ ψ : SmoothForm I M ℝ k)
    (X : Fin k → (LieAlgebroid.tangent I M).Sections) :
    evalSections I (φ + ψ) X = evalSections I φ X + evalSections I ψ X := by
  ext x; rfl

@[simp]
theorem evalSections_neg {k : ℕ} (φ : SmoothForm I M ℝ k)
    (X : Fin k → (LieAlgebroid.tangent I M).Sections) :
    evalSections I (-φ) X = -evalSections I φ X := by
  ext x; rfl

@[simp]
theorem evalSections_sub {k : ℕ} (φ ψ : SmoothForm I M ℝ k)
    (X : Fin k → (LieAlgebroid.tangent I M).Sections) :
    evalSections I (φ - ψ) X = evalSections I φ X - evalSections I ψ X := by
  ext x; rfl

@[simp]
theorem evalSections_smul {k : ℕ} (c : ℝ) (φ : SmoothForm I M ℝ k)
    (X : Fin k → (LieAlgebroid.tangent I M).Sections) :
    evalSections I (c • φ) X = c • evalSections I φ X := by
  ext x; rfl

@[simp]
theorem evalSections_funSMulₗ {k : ℕ} (g : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ k)
    (X : Fin k → (LieAlgebroid.tangent I M).Sections) :
    evalSections I (funSMulₗ g φ) X = g * evalSections I φ X := by
  ext x
  simp [smul_eq_mul]

/-- Pointwise alternation of `SmoothForm.evalSections`: if two vector-field arguments coincide at
distinct indices, the evaluated smooth function vanishes identically. -/
theorem evalSections_eq_zero_of_eq {k : ℕ} (φ : SmoothForm I M ℝ k)
    (X : Fin k → (LieAlgebroid.tangent I M).Sections) {i j : Fin k} (hX : X i = X j)
    (hij : i ≠ j) : evalSections I φ X = 0 := by
  ext x
  rw [evalSections_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  exact (φ.1 x).map_eq_zero_of_eq _ (by rw [hX]) hij

/-- The degree-`k` Leibniz evaluation homomorphism
`ev^k_LP : Ω^k(M) →ₗ[ℝ] CL^k(Γ(TM); C^∞(M))` sending a smooth `k`-form `φ` to multilinear
evaluation on `k`-tuples of smooth vector fields. -/
def toLeibnizCochain (k : ℕ) :
    SmoothForm I M ℝ k →ₗ[ℝ]
      MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ (LieAlgebroid.tangent I M).Sections)
        C^∞⟮I, M; ℝ⟯ where
  toFun φ :=
    { toFun := evalSections I φ
      map_update_add' := fun X i Y Z ↦ by
        ext x
        simp only [evalSections_apply, ContMDiffMap.coe_add, Pi.add_apply]
        have hup (W : (LieAlgebroid.tangent I M).Sections) :
            (fun l ↦ (LieAlgebroid.tangent I M).sectionsEquiv (Function.update X i W l) x) =
              Function.update (fun l ↦ (LieAlgebroid.tangent I M).sectionsEquiv (X l) x) i
                ((LieAlgebroid.tangent I M).sectionsEquiv W x) := by
          ext l; rcases eq_or_ne l i with rfl | hne <;> simp [*]
        rw [hup (Y + Z), hup Y, hup Z, map_add, ContMDiffSection.coe_add, Pi.add_apply,
          (φ.1 x).map_update_add]
      map_update_smul' := fun X i c Y ↦ by
        ext x
        simp only [evalSections_apply, RingHom.id_apply, ContMDiffMap.coe_smul, Pi.smul_apply]
        have hup (W : (LieAlgebroid.tangent I M).Sections) :
            (fun l ↦ (LieAlgebroid.tangent I M).sectionsEquiv (Function.update X i W l) x) =
              Function.update (fun l ↦ (LieAlgebroid.tangent I M).sectionsEquiv (X l) x) i
                ((LieAlgebroid.tangent I M).sectionsEquiv W x) := by
          ext l; rcases eq_or_ne l i with rfl | hne <;> simp [*]
        have hsmul : (LieAlgebroid.tangent I M).sectionsEquiv (c • Y) x =
            c • (LieAlgebroid.tangent I M).sectionsEquiv Y x := by
          rw [LinearMapClass.map_smul_of_tower (LieAlgebroid.tangent I M).sectionsEquiv c Y,
            ContMDiffSection.coe_smul, Pi.smul_apply]
        rw [hup (c • Y), hup Y, hsmul, (φ.1 x).map_update_smul] }
  map_add' _ _ := by ext X x; rfl
  map_smul' _ _ := by ext X x; rfl

/-- Pointwise characterization of `SmoothForm.toLeibnizCochain` via `SmoothForm.evalSections`. -/
@[simp, grind =]
theorem toLeibnizCochain_apply (k : ℕ) (φ : SmoothForm I M ℝ k)
    (X : Fin k → (LieAlgebroid.tangent I M).Sections) :
    toLeibnizCochain I k φ X = evalSections I φ X := rfl

/-- The degree-`k` Chevalley–Eilenberg evaluation homomorphism
`ev^k_CE : Ω^k(M) →ₗ[ℝ] Alt_ℝ^k(Γ(TM), C^∞(M))` sending a smooth `k`-form `φ` to alternating
evaluation on `k`-tuples of smooth vector fields. -/
def toChevalleyCochain (k : ℕ) :
    SmoothForm I M ℝ k →ₗ[ℝ]
      AlternatingMap ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯ (Fin k) where
  toFun φ :=
    { toLeibnizCochain I k φ with
      map_eq_zero_of_eq' := fun X i j hX hij ↦ evalSections_eq_zero_of_eq I φ X hX hij }
  map_add' _ _ := by ext X x; rfl
  map_smul' _ _ := by ext X x; rfl

/-- Underlying multilinear characterization of `SmoothForm.toChevalleyCochain`. -/
@[simp]
theorem toMultilinearMap_toChevalleyCochain (k : ℕ) (φ : SmoothForm I M ℝ k) :
    (toChevalleyCochain I k φ).toMultilinearMap = toLeibnizCochain I k φ := rfl

@[simp, grind =]
theorem toChevalleyCochain_apply (k : ℕ) (φ : SmoothForm I M ℝ k)
    (X : Fin k → (LieAlgebroid.tangent I M).Sections) :
    toChevalleyCochain I k φ X = evalSections I φ X := rfl

/-- `C^∞(M)`-linearity of `SmoothForm.toLeibnizCochain` in any vector-field slot. -/
theorem toLeibnizCochain_update_smul_contMDiffMap {k : ℕ} (φ : SmoothForm I M ℝ k)
    (X : Fin k → (LieAlgebroid.tangent I M).Sections) (i : Fin k) (g : C^∞⟮I, M; ℝ⟯)
    (Y : (LieAlgebroid.tangent I M).Sections) :
    toLeibnizCochain I k φ (Function.update X i (g • Y)) =
      g * toLeibnizCochain I k φ (Function.update X i Y) := by
  ext x
  simp only [toLeibnizCochain_apply, evalSections_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  have hup (W : (LieAlgebroid.tangent I M).Sections) :
      (fun l ↦ (LieAlgebroid.tangent I M).sectionsEquiv (Function.update X i W l) x) =
        Function.update (fun l ↦ (LieAlgebroid.tangent I M).sectionsEquiv (X l) x) i
          ((LieAlgebroid.tangent I M).sectionsEquiv W x) := by
    ext l; rcases eq_or_ne l i with rfl | hne <;> simp [*]
  rw [hup (g • Y), hup Y, map_smul, ContMDiffSection.smul_apply, (φ.1 x).map_update_smul,
    smul_eq_mul]

end Evaluation

/-! ### Section 2: Palais–Lodder Exterior-to-Leibniz Cochain Theorem -/

section PalaisLodder

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Palais–Lodder exterior-to-Leibniz cochain identity**: on any smooth Hausdorff manifold `M`
modelled on a finite-dimensional real normed space `E` (possibly with boundary or corners),
evaluating smooth differential forms on smooth vector fields intertwines the manifold exterior
derivative `mextDerivₗ` with the Loday–Pirashvili coboundary of the symmetric Leibniz bimodule
`LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯` in every degree
`k ≥ 0`. -/
theorem toLeibnizCochain_mextDerivₗ (k : ℕ) (φ : SmoothForm I M ℝ k) :
    toLeibnizCochain I (k + 1) (mextDerivₗ I (F := ℝ) k φ) =
      (LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections
        C^∞⟮I, M; ℝ⟯).coboundary k (toLeibnizCochain I k φ) := by
  ext X x
  cases k with
  | zero =>
    change (mextDerivₗ I (F := ℝ) 0 φ).1 x
      (fun i ↦ (LieAlgebroid.tangent I M).sectionsEquiv (X i) x) = _
    rw [(LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections
      C^∞⟮I, M; ℝ⟯).coboundary_zero_apply]
    simp only [LeibnizBimodule.ofLieModule_ract_apply, neg_neg, LieAlgebroid.Sections.lie_apply,
      LieAlgebroid.tangent_anchor_apply]
    have hv : (fun i : Fin 1 ↦ (LieAlgebroid.tangent I M).sectionsEquiv (X i) x) =
        ![(LieAlgebroid.tangent I M).sectionsEquiv (X 0) x] := by
      ext i; fin_cases i; rfl
    have hf : (⇑(toLeibnizCochain I 0 φ 0) : M → ℝ) = fun y ↦ φ.1 y 0 := by
      ext y
      change φ.1 y _ = φ.1 y 0
      exact congrArg (φ.1 y) (Subsingleton.elim _ _)
    rw [hv, mextDerivₗ_zero_apply, hf]
  | succ n =>
    set B := LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯
    rw [B.coboundary_apply_of_isSymmetric (LeibnizBimodule.isSymmetric_ofLieModule _ _ _)]
    change (mextDerivₗ I (F := ℝ) (n + 1) φ).1 x
      (fun i ↦ (LieAlgebroid.tangent I M).sectionsEquiv (X i) x) = _
    rw [mextDerivₗ_apply]
    have hV : ∀ i : Fin (n + 2), MDifferentiableAt I I.tangent
        (fun y ↦ (((LieAlgebroid.tangent I M).sectionsEquiv (X i) y : TangentSpace I y) :
          TangentBundle I M)) x :=
      fun i ↦ (((LieAlgebroid.tangent I M).sectionsEquiv (X i)).contMDiff.mdifferentiable
        (by simp)).mdifferentiableAt
    rw [TauCeti.SmoothForm.mextDeriv_apply_vectorField
      (V := fun i y ↦ (LieAlgebroid.tangent I M).sectionsEquiv (X i) y) hV]
    let evx : C^∞⟮I, M; ℝ⟯ →+* ℝ := ContMDiffMap.evalRingHom x
    have hevx (f : C^∞⟮I, M; ℝ⟯) : f x = evx f := rfl
    simp only [hevx, map_add, map_sum, map_zsmul]
    simp only [← hevx]
    have hdir : (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        mvfderiv I (fun y ↦ φ.1 y (i.removeNth
          (fun l ↦ (LieAlgebroid.tangent I M).sectionsEquiv (X l) y))) x
          ((LieAlgebroid.tangent I M).sectionsEquiv (X i) x)) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
          (B.lact (X i) (toLeibnizCochain I (n + 1) φ (i.removeNth X))) x := by
      refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
      simp only [B, LeibnizBimodule.ofLieModule_lact_apply, LieAlgebroid.Sections.lie_apply,
        LieAlgebroid.tangent_anchor_apply]
      rfl
    have hbrack : -(∑ i : Fin (n + 1), ∑ j ∈ Finset.Ici i, (-1 : ℤ) ^ (i.val + j.val) •
        φ.1 x (Matrix.vecCons
          (mlieBracket I ((LieAlgebroid.tangent I M).sectionsEquiv (X i.castSucc))
            ((LieAlgebroid.tangent I M).sectionsEquiv (X j.succ)) x)
          (j.removeNth (i.castSucc.removeNth
            (fun l ↦ (LieAlgebroid.tangent I M).sectionsEquiv (X l) x))))) =
        ∑ i : Fin (n + 1), ∑ j ∈ Finset.Ici i, (-1 : ℤ) ^ (i.val + 1) •
          (toLeibnizCochain I (n + 1) φ
            (Function.update (i.castSucc.removeNth X) j ⁅X i.castSucc, X j.succ⁆)) x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg : (fun l : Fin (n + 1) ↦ (LieAlgebroid.tangent I M).sectionsEquiv
            (Function.update (i.castSucc.removeNth X) j ⁅X i.castSucc, X j.succ⁆ l) x) =
          Function.update
            (i.castSucc.removeNth (fun l ↦ (LieAlgebroid.tangent I M).sectionsEquiv (X l) x))
            j (mlieBracket I ((LieAlgebroid.tangent I M).sectionsEquiv (X i.castSucc))
              ((LieAlgebroid.tangent I M).sectionsEquiv (X j.succ)) x) := by
        ext l
        rcases eq_or_ne l j with rfl | hne
        · simp [LieAlgebroid.sectionsEquiv_lie, LieAlgebroid.tangent_bracket_apply]
        · simp [hne, Fin.removeNth_apply]
      change -((-1 : ℤ) ^ (i.val + j.val) • φ.1 x _) =
        (-1 : ℤ) ^ (i.val + 1) • φ.1 x (fun l ↦ (LieAlgebroid.tangent I M).sectionsEquiv
          (Function.update (i.castSucc.removeNth X) j ⁅X i.castSucc, X j.succ⁆ l) x)
      rw [harg, ← Fin.insertNth_removeNth]
      change -((-1 : ℤ) ^ (i.val + j.val) • _) =
        (-1 : ℤ) ^ (i.val + 1) • (φ.1 x).toAlternatingMap _
      rw [AlternatingMap.map_insertNth, smul_smul, ← neg_smul]
      congr 1
      have hpow : (-1 : ℤ) ^ (i.val + 1) * (-1 : ℤ) ^ j.val = -((-1 : ℤ) ^ (i.val + j.val)) := by
        rw [pow_add, pow_add, pow_one]
        ring
      exact hpow.symm
    rw [sub_eq_add_neg, hdir, hbrack]

/-- Operator form of `SmoothForm.toLeibnizCochain_mextDerivₗ`. -/
theorem toLeibnizCochain_comp_mextDerivₗ (k : ℕ) :
    (toLeibnizCochain I (M := M) (k + 1)).comp (mextDerivₗ I (F := ℝ) k) =
      ((LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections
        C^∞⟮I, M; ℝ⟯).coboundary k).comp (toLeibnizCochain I (M := M) k) :=
  LinearMap.ext (toLeibnizCochain_mextDerivₗ I k)

/-- **Palais–Lodder exterior-to-Chevalley–Eilenberg cochain identity**: evaluating smooth
differential forms on smooth vector fields intertwines `mextDerivₗ` with the Chevalley–Eilenberg
coboundary `LieModule.chevalleyCoboundary` in every degree `k ≥ 0`. -/
theorem toChevalleyCochain_mextDerivₗ (k : ℕ) (φ : SmoothForm I M ℝ k) :
    toChevalleyCochain I (k + 1) (mextDerivₗ I (F := ℝ) k φ) =
      LieModule.chevalleyCoboundary ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯ k
        (toChevalleyCochain I k φ) := by
  apply AlternatingMap.coe_multilinearMap_injective
  rw [toMultilinearMap_toChevalleyCochain, LieModule.toMultilinearMap_chevalleyCoboundary,
    toMultilinearMap_toChevalleyCochain, toLeibnizCochain_mextDerivₗ]

/-- Operator form of `SmoothForm.toChevalleyCochain_mextDerivₗ`. -/
theorem toChevalleyCochain_comp_mextDerivₗ (k : ℕ) :
    (toChevalleyCochain I (M := M) (k + 1)).comp (mextDerivₗ I (F := ℝ) k) =
      (LieModule.chevalleyCoboundary ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯ k).comp
        (toChevalleyCochain I (M := M) k) :=
  LinearMap.ext (toChevalleyCochain_mextDerivₗ I k)

/-- Closed smooth `k`-forms map into Chevalley–Eilenberg `k`-cocycles under
`SmoothForm.toChevalleyCochain`. -/
theorem toChevalleyCochain_mem_chevalleyCocycles {k : ℕ} {φ : SmoothForm I M ℝ k}
    (hφ : φ ∈ closedForms I M k) :
    toChevalleyCochain I k φ ∈
      LieModule.chevalleyCocycles ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯ k := by
  rw [LieModule.mem_chevalleyCocycles_iff, ← toChevalleyCochain_mextDerivₗ,
    (mem_closedForms_iff_mextDerivₗ_eq_zero I φ).mp hφ, map_zero]

/-- Closed smooth `k`-forms map into Leibniz `k`-cocycles under `SmoothForm.toLeibnizCochain`. -/
theorem toLeibnizCochain_mem_cocycles {k : ℕ} {φ : SmoothForm I M ℝ k}
    (hφ : φ ∈ closedForms I M k) :
    toLeibnizCochain I k φ ∈
      (LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections
        C^∞⟮I, M; ℝ⟯).cocycles k := by
  rw [LeibnizBimodule.mem_cocycles_iff, ← toLeibnizCochain_mextDerivₗ,
    (mem_closedForms_iff_mextDerivₗ_eq_zero I φ).mp hφ, map_zero]

/-- Exact smooth `k`-forms map into Chevalley–Eilenberg `k`-coboundaries under
`SmoothForm.toChevalleyCochain`. -/
theorem toChevalleyCochain_mem_chevalleyCoboundaries {k : ℕ} {φ : SmoothForm I M ℝ k}
    (hφ : φ ∈ exactForms I M k) :
    toChevalleyCochain I k φ ∈
      LieModule.chevalleyCoboundaries ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯ k := by
  cases k with
  | zero =>
    rw [exactForms_zero, Submodule.mem_bot] at hφ
    rw [LieModule.chevalleyCoboundaries_zero, Submodule.mem_bot, hφ, map_zero]
  | succ k =>
    rw [exactForms_succ, LinearMap.mem_range] at hφ
    rcases hφ with ⟨ψ, rfl⟩
    rw [LieModule.mem_chevalleyCoboundaries_succ_iff]
    exact ⟨toChevalleyCochain I k ψ, (toChevalleyCochain_mextDerivₗ I k ψ).symm⟩

/-- Exact smooth `k`-forms map into Leibniz `k`-coboundaries under
`SmoothForm.toLeibnizCochain`. -/
theorem toLeibnizCochain_mem_coboundaries {k : ℕ} {φ : SmoothForm I M ℝ k}
    (hφ : φ ∈ exactForms I M k) :
    toLeibnizCochain I k φ ∈
      (LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections
        C^∞⟮I, M; ℝ⟯).coboundaries k := by
  cases k with
  | zero =>
    rw [exactForms_zero, Submodule.mem_bot] at hφ
    rw [LeibnizBimodule.coboundaries_zero, Submodule.mem_bot, hφ, map_zero]
  | succ k =>
    rw [exactForms_succ, LinearMap.mem_range] at hφ
    rcases hφ with ⟨ψ, rfl⟩
    rw [LeibnizBimodule.mem_coboundaries_succ_iff]
    exact ⟨toLeibnizCochain I k ψ, (toLeibnizCochain_mextDerivₗ I k ψ).symm⟩

end PalaisLodder

/-! ### Categorical Cochain Maps and Lodder Cohomology Homomorphisms -/

section CochainComplexMorphisms

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The Palais cochain-complex morphism in `ModuleCat ℝ` from `deRhamComplex I M` to the
Chevalley–Eilenberg cochain complex of smooth vector fields with coefficients in smooth
functions. -/
def deRhamToChevalleyChainMap :
    deRhamComplex I M ⟶
      LieModule.chevalleyCochainComplex ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯ := by
  let B := LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯
  let hB := LeibnizBimodule.isSymmetric_ofLieModule ℝ (LieAlgebroid.tangent I M).Sections
    C^∞⟮I, M; ℝ⟯
  change deRhamComplex I M ⟶ B.chevalleyCochainComplex hB
  exact CochainComplex.ofHom
    (fun k ↦ (deRhamComplexXIso I (M := M) k).hom ≫
      ModuleCat.ofHom (toChevalleyCochain I (M := M) k) ≫
      (B.chevalleyCochainComplexXIso hB k).inv)
    (fun k ↦ by
      have hd1 := deRhamComplex_d I (M := M) k
      have hd2 : (B.chevalleyCochainComplexXIso hB k).inv ≫
          (B.chevalleyCochainComplex hB).d k (k + 1) =
          ModuleCat.ofHom (B.chevalleyCoboundary hB k) ≫
            (B.chevalleyCochainComplexXIso hB (k + 1)).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, ← B.chevalleyCochainComplex_d hB k, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      have hcomm : ModuleCat.ofHom (toChevalleyCochain I (M := M) k) ≫
          ModuleCat.ofHom (B.chevalleyCoboundary hB k) =
          ModuleCat.ofHom (mextDerivₗ I (F := ℝ) k) ≫
            ModuleCat.ofHom (toChevalleyCochain I (M := M) (k + 1)) :=
        ModuleCat.hom_ext (toChevalleyCochain_comp_mextDerivₗ I k).symm
      calc
        ((deRhamComplexXIso I (M := M) k).hom ≫
            ModuleCat.ofHom (toChevalleyCochain I (M := M) k) ≫
            (B.chevalleyCochainComplexXIso hB k).inv) ≫
            (B.chevalleyCochainComplex hB).d k (k + 1)
          = (deRhamComplexXIso I (M := M) k).hom ≫
              ModuleCat.ofHom (toChevalleyCochain I (M := M) k) ≫
              ((B.chevalleyCochainComplexXIso hB k).inv ≫
                (B.chevalleyCochainComplex hB).d k (k + 1)) := by
              simp only [Category.assoc]
        _ = (deRhamComplexXIso I (M := M) k).hom ≫
              (ModuleCat.ofHom (toChevalleyCochain I (M := M) k) ≫
                ModuleCat.ofHom (B.chevalleyCoboundary hB k)) ≫
              (B.chevalleyCochainComplexXIso hB (k + 1)).inv := by
              rw [hd2, Category.assoc]
        _ = ((deRhamComplexXIso I (M := M) k).hom ≫
              ModuleCat.ofHom (mextDerivₗ I (F := ℝ) k)) ≫
              ModuleCat.ofHom (toChevalleyCochain I (M := M) (k + 1)) ≫
              (B.chevalleyCochainComplexXIso hB (k + 1)).inv := by
              rw [hcomm]; simp only [Category.assoc]
        _ = (deRhamComplex I M).d k (k + 1) ≫
              ((deRhamComplexXIso I (M := M) (k + 1)).hom ≫
                ModuleCat.ofHom (toChevalleyCochain I (M := M) (k + 1)) ≫
                (B.chevalleyCochainComplexXIso hB (k + 1)).inv) := by
              rw [← hd1]; simp only [Category.assoc])

/-- Lodder's cochain-complex morphism in `ModuleCat ℝ` from `deRhamComplex I M` to the
Loday–Pirashvili Leibniz cochain complex of smooth vector fields with coefficients in smooth
functions. -/
def deRhamToLeibnizChainMap :
    deRhamComplex I M ⟶
      (LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections
        C^∞⟮I, M; ℝ⟯).cochainComplex := by
  let B := LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯
  exact CochainComplex.ofHom
    (fun k ↦ (deRhamComplexXIso I (M := M) k).hom ≫
      ModuleCat.ofHom (toLeibnizCochain I (M := M) k) ≫
      (B.cochainComplexXIso k).inv)
    (fun k ↦ by
      have hd1 := deRhamComplex_d I (M := M) k
      have hd2 : (B.cochainComplexXIso k).inv ≫ B.cochainComplex.d k (k + 1) =
          ModuleCat.ofHom (B.coboundary k) ≫ (B.cochainComplexXIso (k + 1)).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, ← B.cochainComplex_d k, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      have hcomm : ModuleCat.ofHom (toLeibnizCochain I (M := M) k) ≫
          ModuleCat.ofHom (B.coboundary k) =
          ModuleCat.ofHom (mextDerivₗ I (F := ℝ) k) ≫
            ModuleCat.ofHom (toLeibnizCochain I (M := M) (k + 1)) :=
        ModuleCat.hom_ext (toLeibnizCochain_comp_mextDerivₗ I k).symm
      calc
        ((deRhamComplexXIso I (M := M) k).hom ≫
            ModuleCat.ofHom (toLeibnizCochain I (M := M) k) ≫
            (B.cochainComplexXIso k).inv) ≫ B.cochainComplex.d k (k + 1)
          = (deRhamComplexXIso I (M := M) k).hom ≫
              ModuleCat.ofHom (toLeibnizCochain I (M := M) k) ≫
              ((B.cochainComplexXIso k).inv ≫ B.cochainComplex.d k (k + 1)) := by
              simp only [Category.assoc]
        _ = (deRhamComplexXIso I (M := M) k).hom ≫
              (ModuleCat.ofHom (toLeibnizCochain I (M := M) k) ≫
                ModuleCat.ofHom (B.coboundary k)) ≫
              (B.cochainComplexXIso (k + 1)).inv := by
              rw [hd2, Category.assoc]
        _ = ((deRhamComplexXIso I (M := M) k).hom ≫
              ModuleCat.ofHom (mextDerivₗ I (F := ℝ) k)) ≫
              ModuleCat.ofHom (toLeibnizCochain I (M := M) (k + 1)) ≫
              (B.cochainComplexXIso (k + 1)).inv := by
              rw [hcomm]; simp only [Category.assoc]
        _ = (deRhamComplex I M).d k (k + 1) ≫
              ((deRhamComplexXIso I (M := M) (k + 1)).hom ≫
                ModuleCat.ofHom (toLeibnizCochain I (M := M) (k + 1)) ≫
                (B.cochainComplexXIso (k + 1)).inv) := by
              rw [← hd1]; simp only [Category.assoc])

/-- Lodder's de Rham-to-Leibniz chain map factors as `SmoothForm.deRhamToChevalleyChainMap`
followed by the Chevalley–Eilenberg-to-Leibniz cochain inclusion
`LieModule.chevalleyToLeibnizChainMap`. -/
theorem deRhamToLeibnizChainMap_eq_comp :
    deRhamToLeibnizChainMap I M =
      deRhamToChevalleyChainMap I M ≫
        LieModule.chevalleyToLeibnizChainMap ℝ (LieAlgebroid.tangent I M).Sections
          C^∞⟮I, M; ℝ⟯ := by
  let B := LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯
  let hB := LeibnizBimodule.isSymmetric_ofLieModule ℝ (LieAlgebroid.tangent I M).Sections
    C^∞⟮I, M; ℝ⟯
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
  have hmid : ModuleCat.ofHom (toChevalleyCochain I (M := M) k) ≫
      ModuleCat.ofHom (AlternatingMap.toMultilinearMapLM (S := ℝ)) =
      ModuleCat.ofHom (toLeibnizCochain I (M := M) k) :=
    ModuleCat.hom_ext (LinearMap.ext fun φ ↦
      toMultilinearMap_toChevalleyCochain I k φ)
  change (deRhamComplexXIso I (M := M) k).hom ≫
      ModuleCat.ofHom (toLeibnizCochain I (M := M) k) ≫
      (B.cochainComplexXIso k).inv =
    ((deRhamComplexXIso I (M := M) k).hom ≫
      ModuleCat.ofHom (toChevalleyCochain I (M := M) k) ≫
      (B.chevalleyCochainComplexXIso hB k).inv) ≫
      ((B.chevalleyCochainComplexXIso hB k).hom ≫
        ModuleCat.ofHom (AlternatingMap.toMultilinearMapLM (S := ℝ)) ≫
        (B.cochainComplexXIso k).inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (ModuleCat.ofHom (toChevalleyCochain I (M := M) k)), hmid]

end CochainComplexMorphisms

end SmoothForm

namespace DeRhamCohomology

open TauCeti TauCeti.deRhamCohomology

section CohomologyMaps

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Restriction of `SmoothForm.toChevalleyCochain` from closed smooth `k`-forms to
Chevalley–Eilenberg `k`-cocycles. -/
def closedFormsToChevalleyCocycles (k : ℕ) :
    closedForms I M k →ₗ[ℝ]
      LieModule.chevalleyCocycles ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯ k :=
  (SmoothForm.toChevalleyCochain I (M := M) k).restrict fun _ hφ ↦
    SmoothForm.toChevalleyCochain_mem_chevalleyCocycles I hφ

@[simp]
theorem coe_closedFormsToChevalleyCocycles (k : ℕ) (φ : closedForms I M k) :
    (closedFormsToChevalleyCocycles I k φ).1 = SmoothForm.toChevalleyCochain I k φ.1 := rfl

/-- Restriction of `SmoothForm.toLeibnizCochain` from closed smooth `k`-forms to Leibniz
`k`-cocycles. -/
def closedFormsToLeibnizCocycles (k : ℕ) :
    closedForms I M k →ₗ[ℝ]
      (LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections
        C^∞⟮I, M; ℝ⟯).cocycles k :=
  (SmoothForm.toLeibnizCochain I (M := M) k).restrict fun _ hφ ↦
    SmoothForm.toLeibnizCochain_mem_cocycles I hφ

@[simp]
theorem coe_closedFormsToLeibnizCocycles (k : ℕ) (φ : closedForms I M k) :
    (closedFormsToLeibnizCocycles I k φ).1 = SmoothForm.toLeibnizCochain I k φ.1 := rfl

/-- The Palais–Chevalley–Eilenberg cohomology homomorphism
`ev^k_{CE, *} : H^k_dR(M) →ₗ[ℝ] H^k_CE(Γ(TM); C^∞(M))` induced by evaluating closed forms on
smooth vector fields. -/
def toChevalleyCohomology (k : ℕ) :
    deRhamCohomology I M k →ₗ[ℝ]
      LieModule.chevalleyCohomology ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯ k :=
  LinearMap.liftOfSurjective (R := ℝ) (M := closedForms I M k) (M₂ := deRhamCohomology I M k)
    (M₃ := LieModule.chevalleyCohomology ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯ k)
    (f := mk I (M := M) k) (mk_surjective I (M := M) k)
    ⟨(LieModule.mkChevalleyCohomology ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯ k).comp
      (closedFormsToChevalleyCocycles I k), fun φ hφ ↦ by
      rw [LinearMap.mem_ker, mk_eq_zero_iff] at hφ
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LieModule.mkChevalleyCohomology_eq_zero_iff,
        coe_closedFormsToChevalleyCocycles]
      exact SmoothForm.toChevalleyCochain_mem_chevalleyCoboundaries I hφ⟩

/-- Characterization of `DeRhamCohomology.toChevalleyCohomology` on de Rham classes `mk I k φ`. -/
@[simp, grind =]
theorem toChevalleyCohomology_mk (k : ℕ) (φ : closedForms I M k) :
    toChevalleyCohomology I k (mk I k φ) =
      LieModule.mkChevalleyCohomology ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯ k
        (closedFormsToChevalleyCocycles I k φ) :=
  LinearMap.equivOfSurjective_apply _ _

/-- **Lodder's de Rham-to-Leibniz cohomology homomorphism**
`ev^k_{LP, *} : H^k_dR(M) →ₗ[ℝ] HL^k(Γ(TM); C^∞(M))` induced by evaluating closed smooth
differential forms on smooth vector fields. -/
def toLeibnizCohomology (k : ℕ) :
    deRhamCohomology I M k →ₗ[ℝ]
      (LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections
        C^∞⟮I, M; ℝ⟯).cohomology k :=
  LinearMap.liftOfSurjective (R := ℝ) (M := closedForms I M k) (M₂ := deRhamCohomology I M k)
    (M₃ := (LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections
      C^∞⟮I, M; ℝ⟯).cohomology k)
    (f := mk I (M := M) k) (mk_surjective I (M := M) k)
    ⟨((LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections
      C^∞⟮I, M; ℝ⟯).mkCohomology k).comp (closedFormsToLeibnizCocycles I k),
      fun φ hφ ↦ by
        rw [LinearMap.mem_ker, mk_eq_zero_iff] at hφ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LeibnizBimodule.mkCohomology_eq_zero_iff,
          coe_closedFormsToLeibnizCocycles]
        exact SmoothForm.toLeibnizCochain_mem_coboundaries I hφ⟩

/-- Characterization of `DeRhamCohomology.toLeibnizCohomology` on de Rham classes `mk I k φ`. -/
@[simp, grind =]
theorem toLeibnizCohomology_mk (k : ℕ) (φ : closedForms I M k) :
    toLeibnizCohomology I k (mk I k φ) =
      (LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections
        C^∞⟮I, M; ℝ⟯).mkCohomology k (closedFormsToLeibnizCocycles I k φ) :=
  LinearMap.equivOfSurjective_apply _ _

/-- Lodder's cohomology map factors through Chevalley–Eilenberg cohomology via the canonical
Loday–Pirashvili comparison homomorphism `LieModule.chevalleyToLeibnizCohomology`. -/
theorem toLeibnizCohomology_eq_comp (k : ℕ) :
    toLeibnizCohomology I (M := M) k =
      (LieModule.chevalleyToLeibnizCohomology ℝ (LieAlgebroid.tangent I M).Sections
        C^∞⟮I, M; ℝ⟯ k).comp (toChevalleyCohomology I (M := M) k) := by
  ext c
  obtain ⟨φ, rfl⟩ := mk_surjective I k c
  rw [LinearMap.comp_apply, toChevalleyCohomology_mk, toLeibnizCohomology_mk,
    LieModule.chevalleyToLeibnizCohomology_mkChevalleyCohomology]
  rfl

@[simp]
theorem chevalleyToLeibnizCohomology_toChevalleyCohomology (k : ℕ) (c : deRhamCohomology I M k) :
    LieModule.chevalleyToLeibnizCohomology ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯ k
      (toChevalleyCohomology I k c) = toLeibnizCohomology I k c := by
  rw [toLeibnizCohomology_eq_comp, LinearMap.comp_apply]

end CohomologyMaps

end DeRhamCohomology

/-! ### Section 3: Degree-Zero De Rham-to-Leibniz Isomorphism -/

namespace SmoothForm

open TauCeti TauCeti.SmoothForm

section DegreeZeroCoChains

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Canonical `ℝ`-linear isomorphism `Ω^0(M) ≃ₗ[ℝ] C^∞(M)` evaluating a smooth `0`-form on the
empty tuple `0 : Fin 0 → TangentSpace I x`, with inverse `SmoothForm.ofFunction`. -/
def toFunctionsZeroEquiv : SmoothForm I M ℝ 0 ≃ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun φ := evalSections I φ 0
  map_add' _ _ := evalSections_add I _ _ 0
  map_smul' _ _ := evalSections_smul I _ _ 0
  invFun := ofFunction
  left_inv φ := by
    ext x v
    rw [coe_ofFunction, RoughForm.ofFunction_apply, evalSections_apply]
    exact congrArg (φ.1 x) (Subsingleton.elim _ v)
  right_inv f := by
    ext x
    rw [evalSections_apply, coe_ofFunction, RoughForm.ofFunction_apply]

@[simp]
theorem toFunctionsZeroEquiv_apply (φ : SmoothForm I M ℝ 0) :
    toFunctionsZeroEquiv I M φ = evalSections I φ 0 := rfl

@[simp]
theorem toFunctionsZeroEquiv_symm_apply (f : C^∞⟮I, M; ℝ⟯) :
    (toFunctionsZeroEquiv I M).symm f = ofFunction f := rfl

/-- Explicit `ℝ`-linear isomorphism `Ω^0(M) ≃ₗ[ℝ] CL^0(Γ(TM); C^∞(M))` between smooth `0`-forms
and degree-`0` multilinear Leibniz cochains. -/
def toLeibnizCochainZeroEquiv :
    SmoothForm I M ℝ 0 ≃ₗ[ℝ]
      MultilinearMap (RingHom.id ℝ) (fun _ : Fin 0 ↦ (LieAlgebroid.tangent I M).Sections)
        C^∞⟮I, M; ℝ⟯ :=
  (toFunctionsZeroEquiv I M).trans
    (LeibnizBimodule.cochainZeroEquiv ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯).symm

/-- The underlying linear map of `SmoothForm.toLeibnizCochainZeroEquiv` is
`SmoothForm.toLeibnizCochain I 0`. -/
theorem toLeibnizCochainZeroEquiv_toLinearMap :
    (toLeibnizCochainZeroEquiv I M).toLinearMap = toLeibnizCochain I (M := M) 0 := by
  ext φ X x
  change evalSections I φ 0 x = evalSections I φ X x
  rw [Subsingleton.elim X 0]

@[simp]
theorem toLeibnizCochainZeroEquiv_apply (φ : SmoothForm I M ℝ 0) :
    toLeibnizCochainZeroEquiv I M φ = toLeibnizCochain I 0 φ :=
  LinearMap.congr_fun (toLeibnizCochainZeroEquiv_toLinearMap I M) φ

@[simp]
theorem toLeibnizCochainZeroEquiv_symm_apply
    (f₀ : MultilinearMap (RingHom.id ℝ)
      (fun _ : Fin 0 ↦ (LieAlgebroid.tangent I M).Sections) C^∞⟮I, M; ℝ⟯) :
    (toLeibnizCochainZeroEquiv I M).symm f₀ = ofFunction (f₀ 0) := rfl

end DegreeZeroCoChains

section DegreeZeroClosedCocycles

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- On a finite-dimensional Hausdorff smooth manifold, every tangent vector `v : TangentSpace I x`
is realized as the value at `x` of a global smooth section in
`(LieAlgebroid.tangent I M).Sections`. -/
theorem exists_tangentSection_apply_eq (x : M) (v : TangentSpace I x) :
    ∃ X : (LieAlgebroid.tangent I M).Sections,
      (LieAlgebroid.tangent I M).sectionsEquiv X x = v := by
  obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  exact ⟨(LieAlgebroid.tangent I M).sectionsEquiv.symm ⟨s, hs⟩, by
    simpa using congrArg (fun t ↦ t x)
      ((LieAlgebroid.tangent I M).sectionsEquiv.apply_symm_apply ⟨s, hs⟩) |>.trans hsx⟩

/-- A smooth `0`-form `φ` on a finite-dimensional Hausdorff smooth manifold `M` is closed if and
only if its Leibniz evaluation cochain `toLeibnizCochain I 0 φ` is a Leibniz `0`-cocycle. -/
theorem mem_closedForms_zero_iff_toLeibnizCochain_mem_cocycles (φ : SmoothForm I M ℝ 0) :
    φ ∈ closedForms I M 0 ↔
      toLeibnizCochain I 0 φ ∈
        (LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections
          C^∞⟮I, M; ℝ⟯).cocycles 0 := by
  refine ⟨toLeibnizCochain_mem_cocycles I, fun hcoc ↦ ?_⟩
  rw [LeibnizBimodule.mem_cocycles_iff, ← toLeibnizCochain_mextDerivₗ] at hcoc
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero]
  ext x v
  obtain ⟨X, hXx⟩ := exists_tangentSection_apply_eq I x (v 0)
  have heval : toLeibnizCochain I 1 (mextDerivₗ I (F := ℝ) 0 φ) (fun _ ↦ X) x = 0 := by
    rw [hcoc]; rfl
  rw [toLeibnizCochain_apply, evalSections_apply, hXx] at heval
  have hv : (fun _ : Fin 1 ↦ v 0) = v := by
    ext i; fin_cases i; rfl
  rw [hv] at heval
  exact heval

/-- A smooth `0`-form `φ` is closed if and only if `toChevalleyCochain I 0 φ` is a
Chevalley–Eilenberg `0`-cocycle. -/
theorem mem_closedForms_zero_iff_toChevalleyCochain_mem_chevalleyCocycles
    (φ : SmoothForm I M ℝ 0) :
    φ ∈ closedForms I M 0 ↔
      toChevalleyCochain I 0 φ ∈
        LieModule.chevalleyCocycles ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯ 0 := by
  rw [mem_closedForms_zero_iff_toLeibnizCochain_mem_cocycles, LeibnizBimodule.mem_cocycles_iff,
    LieModule.mem_chevalleyCocycles_iff, ← AlternatingMap.coe_multilinearMap_injective.eq_iff,
    LieModule.toMultilinearMap_chevalleyCoboundary, toMultilinearMap_toChevalleyCochain,
    AlternatingMap.toMultilinearMap_zero]

end DegreeZeroClosedCocycles

end SmoothForm

namespace DeRhamCohomology

open TauCeti TauCeti.deRhamCohomology

section DegreeZeroIsomorphism

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Explicit `ℝ`-linear isomorphism `Z^0_dR(M) ≃ₗ[ℝ] ZL^0(Γ(TM); C^∞(M))` between closed `0`-forms
and degree-`0` Leibniz cocycles. -/
def closedFormsZeroEquivLeibnizCocycles :
    closedForms I M 0 ≃ₗ[ℝ]
      (LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections
        C^∞⟮I, M; ℝ⟯).cocycles 0 :=
  LinearEquiv.ofLinearMap
    (closedFormsToLeibnizCocycles I (M := M) 0)
    ((SmoothForm.toLeibnizCochainZeroEquiv I M).symm.toLinearMap.restrict fun f₀ hf₀ ↦ by
      rw [SmoothForm.mem_closedForms_zero_iff_toLeibnizCochain_mem_cocycles]
      change SmoothForm.toLeibnizCochain I 0
        ((SmoothForm.toLeibnizCochainZeroEquiv I M).symm f₀) ∈ _
      rw [← SmoothForm.toLeibnizCochainZeroEquiv_apply, LinearEquiv.apply_symm_apply]
      exact hf₀)
    (LinearMap.ext fun f₀ ↦ Subtype.ext <| by
      change SmoothForm.toLeibnizCochain I 0
        ((SmoothForm.toLeibnizCochainZeroEquiv I M).symm f₀.1) = f₀.1
      rw [← SmoothForm.toLeibnizCochainZeroEquiv_apply]
      exact (SmoothForm.toLeibnizCochainZeroEquiv I M).apply_symm_apply f₀.1)
    (LinearMap.ext fun φ ↦ Subtype.ext <| by
      change (SmoothForm.toLeibnizCochainZeroEquiv I M).symm
        (SmoothForm.toLeibnizCochain I 0 φ.1) = φ.1
      rw [← SmoothForm.toLeibnizCochainZeroEquiv_apply]
      exact (SmoothForm.toLeibnizCochainZeroEquiv I M).symm_apply_apply φ.1)

@[simp]
theorem closedFormsZeroEquivLeibnizCocycles_apply (φ : closedForms I M 0) :
    closedFormsZeroEquivLeibnizCocycles I M φ = closedFormsToLeibnizCocycles I 0 φ := rfl

/-- **Degree-zero de Rham-to-Leibniz isomorphism**: on any smooth Hausdorff manifold `M` modelled
on a finite-dimensional real normed space `E` (possibly with boundary or corners), the degree-`0`
Lodder homomorphism upgrades to an explicit `ℝ`-linear isomorphism
`H^0_dR(M) ≃ₗ[ℝ] HL^0(Γ(TM); C^∞(M))`. -/
def toLeibnizCohomologyZeroEquiv :
    deRhamCohomology I M 0 ≃ₗ[ℝ]
      (LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections
        C^∞⟮I, M; ℝ⟯).cohomology 0 := by
  let B := LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯
  have hinj : Function.Injective (mk I (M := M) 0) :=
    (injective_iff_map_eq_zero _).mpr fun φ hφ ↦ Subtype.ext <| by
      simpa using (mk_eq_zero_iff I 0 φ).mp hφ
  have hbot : (B.coboundaries 0).comap (B.cocycles 0).subtype = ⊥ := by simp
  exact (LinearEquiv.ofBijective (mk I (M := M) 0) ⟨hinj, mk_surjective I 0⟩).symm.trans
    ((closedFormsZeroEquivLeibnizCocycles I M).trans
      (Submodule.quotEquivOfEqBot _ hbot).symm)

/-- The forward linear map of `DeRhamCohomology.toLeibnizCohomologyZeroEquiv` is
`DeRhamCohomology.toLeibnizCohomology I 0`. -/
theorem toLeibnizCohomologyZeroEquiv_toLinearMap :
    (toLeibnizCohomologyZeroEquiv I M).toLinearMap = toLeibnizCohomology I (M := M) 0 := by
  ext c
  obtain ⟨φ, rfl⟩ := mk_surjective I 0 c
  rw [LinearEquiv.coe_toLinearMap, toLeibnizCohomology_mk]
  let B := LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯
  have hinj : Function.Injective (mk I (M := M) 0) :=
    (injective_iff_map_eq_zero _).mpr fun ψ hψ ↦ Subtype.ext <| by
      simpa using (mk_eq_zero_iff I 0 ψ).mp hψ
  have hbot : (B.coboundaries 0).comap (B.cocycles 0).subtype = ⊥ := by simp
  let eMk := LinearEquiv.ofBijective (mk I (M := M) 0) ⟨hinj, mk_surjective I 0⟩
  have heMk : eMk.symm (mk I 0 φ) = φ :=
    eMk.symm_apply_eq.mpr (LinearEquiv.ofBijective_apply _ _).symm
  dsimp [toLeibnizCohomologyZeroEquiv]
  rw [heMk]
  rfl

@[simp]
theorem toLeibnizCohomologyZeroEquiv_apply (c : deRhamCohomology I M 0) :
    toLeibnizCohomologyZeroEquiv I M c = toLeibnizCohomology I 0 c :=
  LinearMap.congr_fun (toLeibnizCohomologyZeroEquiv_toLinearMap I M) c

/-- Degree-zero de Rham-to-Chevalley–Eilenberg isomorphism
`H^0_dR(M) ≃ₗ[ℝ] H^0_CE(Γ(TM); C^∞(M))`. -/
def toChevalleyCohomologyZeroEquiv :
    deRhamCohomology I M 0 ≃ₗ[ℝ]
      LieModule.chevalleyCohomology ℝ (LieAlgebroid.tangent I M).Sections C^∞⟮I, M; ℝ⟯ 0 :=
  (toLeibnizCohomologyZeroEquiv I M).trans
    (LieModule.chevalleyToLeibnizCohomologyZeroEquiv ℝ (LieAlgebroid.tangent I M).Sections
      C^∞⟮I, M; ℝ⟯).symm

/-- The forward linear map of `DeRhamCohomology.toChevalleyCohomologyZeroEquiv` is
`DeRhamCohomology.toChevalleyCohomology I 0`. -/
theorem toChevalleyCohomologyZeroEquiv_toLinearMap :
    (toChevalleyCohomologyZeroEquiv I M).toLinearMap = toChevalleyCohomology I (M := M) 0 := by
  ext c
  apply (LieModule.chevalleyToLeibnizCohomologyZeroEquiv ℝ (LieAlgebroid.tangent I M).Sections
    C^∞⟮I, M; ℝ⟯).injective
  simp only [toChevalleyCohomologyZeroEquiv, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, toLeibnizCohomologyZeroEquiv_apply,
    LieModule.chevalleyToLeibnizCohomologyZeroEquiv_apply,
    chevalleyToLeibnizCohomology_toChevalleyCohomology]

@[simp]
theorem toChevalleyCohomologyZeroEquiv_apply (c : deRhamCohomology I M 0) :
    toChevalleyCohomologyZeroEquiv I M c = toChevalleyCohomology I 0 c :=
  LinearMap.congr_fun (toChevalleyCohomologyZeroEquiv_toLinearMap I M) c

end DegreeZeroIsomorphism

end DeRhamCohomology

/-! ### Section 4: Non-Vanishing Topological Class of the Circle Time Form -/

namespace AddCircle

open TauCeti

section TimeFormLeibnizClass

variable (p : ℝ) [Fact (0 < p)]

/-- The nowhere-vanishing constant unit smooth vector field `∂_t` on `AddCircle p`, bundled as a
section in `(LieAlgebroid.tangent 𝓘(ℝ) (AddCircle p)).Sections`. -/
def unitTangentSection : (LieAlgebroid.tangent 𝓘(ℝ) (AddCircle p)).Sections :=
  (LieAlgebroid.tangent 𝓘(ℝ) (AddCircle p)).sectionsEquiv.symm
    ⟨timeVectorField p, contMDiff_timeVectorField p⟩

/-- Definitional characterization of `AddCircle.unitTangentSection` via `timeVectorField`. -/
theorem unitTangentSection_def :
    unitTangentSection p =
      (LieAlgebroid.tangent 𝓘(ℝ) (AddCircle p)).sectionsEquiv.symm
        ⟨timeVectorField p, contMDiff_timeVectorField p⟩ := rfl

@[simp]
theorem sectionsEquiv_unitTangentSection_apply (x : AddCircle p) :
    (LieAlgebroid.tangent 𝓘(ℝ) (AddCircle p)).sectionsEquiv (unitTangentSection p) x =
      timeVectorField p x := by
  have h := (LieAlgebroid.tangent 𝓘(ℝ) (AddCircle p)).sectionsEquiv.apply_symm_apply
    ⟨timeVectorField p, contMDiff_timeVectorField p⟩
  exact congrArg (fun s ↦ s x) h

/-- Evaluating the angular time `1`-form `AddCircle.timeForm p` on `AddCircle.unitTangentSection p`
yields the constant smooth function `1 : C^∞⟮𝓘(ℝ), AddCircle p; ℝ⟯`. -/
@[simp]
theorem evalSections_timeForm_unitTangentSection :
    SmoothForm.evalSections 𝓘(ℝ) (timeForm p) (fun _ ↦ unitTangentSection p) = 1 := by
  ext x
  rw [SmoothForm.evalSections_apply, timeForm_apply, sectionsEquiv_unitTangentSection_apply,
    timeVectorField_apply, ContMDiffMap.coe_one, Pi.one_apply]

/-- Differentiating the real periodic lift `s ↦ f (s : AddCircle p)` of a smooth function
`f : C^∞⟮𝓘(ℝ), AddCircle p; ℝ⟯` recovers the Lie action of `unitTangentSection p` on `f`. -/
theorem deriv_comp_coe_eq_lie_unitTangentSection (f : C^∞⟮𝓘(ℝ), AddCircle p; ℝ⟯) (t : ℝ) :
    deriv (fun s : ℝ ↦ f (s : AddCircle p)) t =
      (⁅unitTangentSection p, f⁆ : C^∞⟮𝓘(ℝ), AddCircle p; ℝ⟯) (t : AddCircle p) := by
  have h1 : deriv (⇑f ∘ ((↑) : ℝ → AddCircle p)) t =
      mfderiv 𝓘(ℝ) 𝓘(ℝ) (⇑f ∘ ((↑) : ℝ → AddCircle p)) t (1 : TangentSpace 𝓘(ℝ) t) := by
    rw [mfderiv_eq_fderiv]
    rfl
  have h2 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (⇑f ∘ ((↑) : ℝ → AddCircle p)) t (1 : TangentSpace 𝓘(ℝ) t) =
      mfderiv 𝓘(ℝ) 𝓘(ℝ) ⇑f (t : AddCircle p) (timeVectorField p (t : AddCircle p)) := by
    have hcoe := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      (mfderiv_comp_coe (p := p) (I' := 𝓘(ℝ)) (g := ⇑f) (t := t))
    exact hcoe.trans (congrArg (mfderiv 𝓘(ℝ) 𝓘(ℝ) ⇑f (t : AddCircle p))
      (timeVectorField_apply p (t : AddCircle p)).symm)
  rw [LieAlgebroid.Sections.lie_apply, LieAlgebroid.tangent_anchor_apply,
    sectionsEquiv_unitTangentSection_apply, mvfderiv_apply_eq_mfderiv_apply]
  exact h1.trans h2

/-- The angular time `1`-form `AddCircle.timeForm p` lies in `closedForms 𝓘(ℝ) (AddCircle p) 1`. -/
theorem timeForm_mem_closedForms : timeForm p ∈ closedForms 𝓘(ℝ) (AddCircle p) 1 :=
  (mem_closedForms 𝓘(ℝ) (timeForm p)).mpr ((TauCeti.SmoothForm.isClosed_def (timeForm p)).mp
    (isClosed_timeForm p))

/-- Bundled closed `1`-form element representing `AddCircle.timeForm p`. -/
def timeFormClosed : closedForms 𝓘(ℝ) (AddCircle p) 1 :=
  ⟨timeForm p, timeForm_mem_closedForms p⟩

@[simp]
theorem coe_timeFormClosed : (timeFormClosed p).1 = timeForm p := rfl

/-- The de Rham cohomology class `[dt_p]_dR ∈ H^1_dR(AddCircle p)` of the angular time form. -/
def timeFormDeRhamClass : deRhamCohomology 𝓘(ℝ) (AddCircle p) 1 :=
  TauCeti.deRhamCohomology.mk 𝓘(ℝ) 1 (timeFormClosed p)

/-- Definitional characterization of `AddCircle.timeFormDeRhamClass`. -/
theorem timeFormDeRhamClass_def :
    timeFormDeRhamClass p = TauCeti.deRhamCohomology.mk 𝓘(ℝ) 1 (timeFormClosed p) := rfl

/-- The Leibniz evaluation `1`-cochain of `AddCircle.timeForm p` is a Leibniz `1`-cocycle. -/
theorem toLeibnizCochain_timeForm_mem_cocycles :
    SmoothForm.toLeibnizCochain 𝓘(ℝ) 1 (timeForm p) ∈
      (LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent 𝓘(ℝ) (AddCircle p)).Sections
        C^∞⟮𝓘(ℝ), AddCircle p; ℝ⟯).cocycles 1 :=
  SmoothForm.toLeibnizCochain_mem_cocycles 𝓘(ℝ) (timeForm_mem_closedForms p)

/-- **Non-coboundary theorem for the circle time form**: for any positive period `0 < p`, the
Leibniz evaluation `1`-cochain `SmoothForm.toLeibnizCochain 𝓘(ℝ) 1 (timeForm p)` does not lie in
the space of Leibniz `1`-coboundaries of vector fields on `AddCircle p`. -/
theorem toLeibnizCochain_timeForm_notMem_coboundaries :
    SmoothForm.toLeibnizCochain 𝓘(ℝ) 1 (timeForm p) ∉
      (LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent 𝓘(ℝ) (AddCircle p)).Sections
        C^∞⟮𝓘(ℝ), AddCircle p; ℝ⟯).coboundaries 1 := by
  intro hmem
  let B := LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent 𝓘(ℝ) (AddCircle p)).Sections
    C^∞⟮𝓘(ℝ), AddCircle p; ℝ⟯
  obtain ⟨f₀, hf₀⟩ := (B.mem_coboundaries_succ_iff 0
    (SmoothForm.toLeibnizCochain 𝓘(ℝ) 1 (timeForm p))).mp hmem
  set f : C^∞⟮𝓘(ℝ), AddCircle p; ℝ⟯ := f₀ 0
  let g : ℝ → ℝ := fun t ↦ f (t : AddCircle p)
  have hg_smooth : ContDiff ℝ ∞ g :=
    contMDiff_iff_contDiff.mp (f.contMDiff.comp (contMDiff_coe p ∞))
  have hper : g 0 = g p := by
    simp [g, coe_period]
  obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero (Fact.out : 0 < p) hg_smooth.continuous.continuousOn
    hper
  have hderiv : deriv g c = 1 := by
    rw [deriv_comp_coe_eq_lie_unitTangentSection p f c]
    have heval : B.coboundary 0 f₀ (fun _ ↦ unitTangentSection p) (c : AddCircle p) =
        SmoothForm.toLeibnizCochain 𝓘(ℝ) 1 (timeForm p) (fun _ ↦ unitTangentSection p)
          (c : AddCircle p) := by
      rw [hf₀]
    rw [B.coboundary_zero_apply, SmoothForm.toLeibnizCochain_apply,
      evalSections_timeForm_unitTangentSection] at heval
    change (-B.ract f (unitTangentSection p)) (c : AddCircle p) =
      (1 : C^∞⟮𝓘(ℝ), AddCircle p; ℝ⟯) (c : AddCircle p) at heval
    rw [LeibnizBimodule.ofLieModule_ract_apply, neg_neg, ContMDiffMap.coe_one,
      Pi.one_apply] at heval
    exact heval
  linarith

variable {p}

/-- The Lodder image of `[dt_p]_dR` in degree-`1` Leibniz cohomology
`HL^1(Γ(T(AddCircle p)); C^∞(AddCircle p))` is nonzero. -/
theorem toLeibnizCohomology_timeFormDeRhamClass_ne_zero :
    DeRhamCohomology.toLeibnizCohomology 𝓘(ℝ) 1 (timeFormDeRhamClass p) ≠ 0 := by
  rw [timeFormDeRhamClass_def, DeRhamCohomology.toLeibnizCohomology_mk, Ne,
    LeibnizBimodule.mkCohomology_eq_zero_iff, DeRhamCohomology.coe_closedFormsToLeibnizCocycles,
    coe_timeFormClosed]
  exact toLeibnizCochain_timeForm_notMem_coboundaries p

/-- The Palais image of `[dt_p]_dR` in degree-`1` Chevalley–Eilenberg cohomology
`H^1_CE(Γ(T(AddCircle p)); C^∞(AddCircle p))` is nonzero. -/
theorem toChevalleyCohomology_timeFormDeRhamClass_ne_zero :
    DeRhamCohomology.toChevalleyCohomology 𝓘(ℝ) 1 (timeFormDeRhamClass p) ≠ 0 := by
  intro h0
  apply toLeibnizCohomology_timeFormDeRhamClass_ne_zero (p := p)
  rw [← DeRhamCohomology.chevalleyToLeibnizCohomology_toChevalleyCohomology, h0, map_zero]

/-- On `AddCircle p`, the de Rham class `[dt_p]_dR` is itself nonzero in
`deRhamCohomology 𝓘(ℝ) (AddCircle p) 1`. -/
theorem timeFormDeRhamClass_ne_zero : timeFormDeRhamClass p ≠ 0 := by
  intro h0
  apply toLeibnizCohomology_timeFormDeRhamClass_ne_zero (p := p)
  rw [h0, map_zero]

/-- The degree-`1` Lodder homomorphism
`H^1_dR(AddCircle p) →ₗ[ℝ] HL^1(Γ(T(AddCircle p)); C^∞(AddCircle p))` is nonzero. -/
theorem toLeibnizCohomology_one_ne_zero :
    DeRhamCohomology.toLeibnizCohomology 𝓘(ℝ) (M := AddCircle p) 1 ≠ 0 := by
  intro h0
  exact toLeibnizCohomology_timeFormDeRhamClass_ne_zero
    (LinearMap.congr_fun h0 (timeFormDeRhamClass p))

/-- For any positive period `0 < p`, the first Leibniz cohomology module
`HL^1(Γ(T(AddCircle p)); C^∞(AddCircle p))` of the Lie algebra of smooth vector fields on
`AddCircle p` with coefficients in smooth functions is nontrivial. -/
theorem nontrivial_tangentLeibnizCohomology_one :
    Nontrivial
      ((LeibnizBimodule.ofLieModule ℝ (LieAlgebroid.tangent 𝓘(ℝ) (AddCircle p)).Sections
        C^∞⟮𝓘(ℝ), AddCircle p; ℝ⟯).cohomology 1) :=
  ⟨0, DeRhamCohomology.toLeibnizCohomology 𝓘(ℝ) 1 (timeFormDeRhamClass p),
    toLeibnizCohomology_timeFormDeRhamClass_ne_zero.symm⟩

end TimeFormLeibnizClass

end AddCircle

end
