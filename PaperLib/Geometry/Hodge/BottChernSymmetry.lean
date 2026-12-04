/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hodge.BottChern
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Wedge

/-!
# Conjugation Symmetries, Functoriality, and Wedge Products in Bott–Chern and Aeppli Cohomology

Continuing `PaperLib.Geometry.Hodge.BottChern`, this module establishes the involutive
$(p, q) \leftrightarrow (q, p)$ conjugation equivalences on scalar Bott–Chern and Aeppli
cohomologies together with their complex dimension symmetries, contravariant functoriality
along holomorphic maps, and paired $\mathbb{C}$-bilinear wedge products on Bott–Chern cohomology.

## Main declarations

- `TauCeti.SmoothAlmostComplexStructure.del_wedgeWithType`: graded Leibniz rule for $\partial$ on
  paired wedges of $(p, q)$-forms.
- `TauCeti.SmoothAlmostComplexStructure.conjTypeEquiv`,
  `TauCeti.bottChernCohomology.conjEquiv`, `TauCeti.aeppliCohomology.conjEquiv`,
  `TauCeti.bottChernCohomology.finrank_symm`, `TauCeti.aeppliCohomology.finrank_symm`:
  conjugate-linear $\mathbb{R}$-linear $(p, q) \leftrightarrow (q, p)$ equivalences and complex
  dimension symmetries.
- `TauCeti.bottChernCohomology.map`, `TauCeti.aeppliCohomology.map`: contravariant holomorphic
  pullback homomorphisms commuting with comparison maps.
- `TauCeti.BottChern.closedForms.wedgeWith`, `TauCeti.bottChernCohomology.wedgeWith`: paired
  $\mathbb{C}$-bilinear Bott–Chern wedge products.
-/

public section

noncomputable section

open scoped Manifold ContDiff Topology ComplexConjugate TauCeti.ComplexManifold

namespace TauCeti

section DelWedge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M)

/-- Graded Leibniz rule for `∂` on a paired wedge of type forms, with output degrees regrouped. -/
theorem del_wedgeWithType {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]
    (μ : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (p q r s : ℕ)
    (φ : J.typeForms (F := F₁) p q) (ψ : J.typeForms (F := F₂) r s) :
    J.del (J.wedgeWithType μ p q r s φ ψ).1 =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M F₃ n)
        (by omega : (p + q) + 1 + (r + s) = (p + r) + (q + s) + 1)
        (SmoothForm.wedgeWith (μ.bilinearRestrictScalars ℝ) (J.del φ.1) ψ.1) +
      (-1 : ℝ) ^ (p + q) •
        LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M F₃ n)
          (by omega : (p + q) + ((r + s) + 1) = (p + r) + (q + s) + 1)
          (SmoothForm.wedgeWith (μ.bilinearRestrictScalars ℝ) φ.1 (J.del ψ.1)) := by
  rw [coe_wedgeWithType, J.del_cast,
    J.del_wedgeWith (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)]
  simp only [map_add, map_smul, SmoothForm.cast_cast]

end SmoothAlmostComplexStructure

end DelWedge

section ComplexManifoldOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

open SmoothAlmostComplexStructure

/-! ### 5. Conjugation symmetries (`F = ℂ`) -/

section Conjugation

/-- Pointwise coefficient conjugation on complex-valued smooth `k`-forms as an `ℝ`-linear map. -/
private abbrev conjFormₗ (k : ℕ) :
    SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℂ k :=
  SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)

private theorem conjFormₗ_conjFormₗ (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    conjFormₗ k (conjFormₗ k φ) = φ := by
  ext x v
  simp [conjFormₗ]

private theorem SmoothForm.conjCLE_smul_eq (c : ℂ) (z : ℂ) :
    (Complex.conjCLE : ℂ →L[ℝ] ℂ) (c • z) = conj c • (Complex.conjCLE : ℂ →L[ℝ] ℂ) z := by
  change conj (c * z) = conj c * conj z
  exact map_mul (starRingEnd ℂ) c z

/-- Involutive `ℝ`-linear equivalence exchanging `(p, q)`-forms and `(q, p)`-forms by complex
conjugation of coefficients. -/
def SmoothAlmostComplexStructure.conjTypeEquiv (p q : ℕ) :
    (ofComplexManifold E M).typeForms (F := ℂ) p q ≃ₗ[ℝ]
      (ofComplexManifold E M).typeForms (F := ℂ) q p where
  toFun φ := ⟨LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (Nat.add_comm p q)
      (conjFormₗ (p + q) φ.1),
    ((ofComplexManifold E M).mem_typeForms q p _).mpr <|
      ((((ofComplexManifold E M).mem_typeForms p q _).mp φ.2).mapCoeff_of_map_smul_conj
        SmoothForm.conjCLE_smul_eq).cast (Nat.add_comm p q)⟩
  invFun ψ := ⟨LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (Nat.add_comm q p)
      (conjFormₗ (q + p) ψ.1),
    ((ofComplexManifold E M).mem_typeForms p q _).mpr <|
      ((((ofComplexManifold E M).mem_typeForms q p _).mp ψ.2).mapCoeff_of_map_smul_conj
        SmoothForm.conjCLE_smul_eq).cast (Nat.add_comm q p)⟩
  map_add' φ ψ := Subtype.ext <| by simp [map_add]
  map_smul' r φ := Subtype.ext <| by simp [map_smul]
  left_inv φ := Subtype.ext <| by
    change LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (Nat.add_comm q p)
      (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (Nat.add_comm p q)
          (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ.1))) = φ.1
    rw [← SmoothForm.mapCoeff_cast, SmoothForm.cast_cast]
    exact conjFormₗ_conjFormₗ _ φ.1
  right_inv ψ := Subtype.ext <| by
    change LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (Nat.add_comm p q)
      (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (Nat.add_comm q p)
          (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) ψ.1))) = ψ.1
    rw [← SmoothForm.mapCoeff_cast, SmoothForm.cast_cast]
    exact conjFormₗ_conjFormₗ _ ψ.1

@[simp]
theorem SmoothAlmostComplexStructure.coe_conjTypeEquiv (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    (conjTypeEquiv (E := E) (M := M) p q φ).1 =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) (Nat.add_comm p q)
        (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ.1) := by
  rfl

@[simp] theorem SmoothAlmostComplexStructure.conjTypeEquiv_symm (p q : ℕ) :
    (conjTypeEquiv (E := E) (M := M) p q).symm = conjTypeEquiv q p := by rfl

/-- Applying bidegree conjugation twice is the identity. -/
theorem SmoothAlmostComplexStructure.conjTypeEquiv_conjTypeEquiv (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    conjTypeEquiv q p (conjTypeEquiv p q φ) = φ :=
  (conjTypeEquiv p q).symm_apply_apply φ

/-- Bidegree conjugation on scalar `(p, q)`-forms is `ℂ`-antilinear. -/
theorem SmoothAlmostComplexStructure.conjTypeEquiv_smul (p q : ℕ) (c : ℂ)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    conjTypeEquiv p q (c • φ) = conj c • conjTypeEquiv p q φ := by
  have hcast : ∀ (k l : ℕ) (h : k = l) (w : ℂ) (η : SmoothForm 𝓘(ℝ, E) M ℂ k),
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) h (w • η) =
        w • LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) h η := by
    rintro k _ rfl w η
    rfl
  apply Subtype.ext
  rw [coe_conjTypeEquiv, Submodule.coe_smul, SmoothForm.mapCoeff_conj_smul, hcast,
    Submodule.coe_smul, coe_conjTypeEquiv]

/-- Conjugation turns `delType` into `delBarType`. -/
theorem SmoothAlmostComplexStructure.conjTypeEquiv_delType (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    conjTypeEquiv (p + 1) q ((ofComplexManifold E M).delType p q φ) =
      (ofComplexManifold E M).delBarType q p (conjTypeEquiv p q φ) := by
  apply Subtype.ext
  rw [coe_conjTypeEquiv, coe_delType, coe_delBarType, coe_conjTypeEquiv,
    SmoothForm.mapCoeff_cast, SmoothForm.cast_cast, delBar_cast,
    mapCoeff_del_of_map_smul_conj _ SmoothForm.conjCLE_smul_eq]

/-- Conjugation turns `delBarType` into `delType`. -/
theorem SmoothAlmostComplexStructure.conjTypeEquiv_delBarType (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    conjTypeEquiv p (q + 1) ((ofComplexManifold E M).delBarType p q φ) =
      (ofComplexManifold E M).delType q p (conjTypeEquiv p q φ) := by
  apply Subtype.ext
  rw [coe_conjTypeEquiv, coe_delBarType, coe_delType, coe_conjTypeEquiv, del_cast,
    SmoothForm.cast_cast, mapCoeff_delBar_of_map_smul_conj _ SmoothForm.conjCLE_smul_eq]

/-- Conjugation negates `delDelBarType`. -/
theorem SmoothAlmostComplexStructure.conjTypeEquiv_delDelBarType (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    conjTypeEquiv (p + 1) (q + 1) (delDelBarType E M ℂ p q φ) =
      -delDelBarType E M ℂ q p (conjTypeEquiv p q φ) := by
  apply Subtype.ext
  rw [coe_conjTypeEquiv, coe_delDelBarType, Submodule.coe_neg, coe_delDelBarType,
    coe_conjTypeEquiv, SmoothForm.mapCoeff_cast, SmoothForm.cast_cast, delBar_cast, del_cast,
    SmoothForm.cast_cast, mapCoeff_del_of_map_smul_conj _ SmoothForm.conjCLE_smul_eq,
    mapCoeff_delBar_of_map_smul_conj _ SmoothForm.conjCLE_smul_eq,
    delBar_del_ofComplexManifold, map_neg]

namespace BottChern

private theorem conjTypeEquiv_mem_closedForms {p q : ℕ}
    {φ : (ofComplexManifold E M).typeForms (F := ℂ) p q}
    (hφ : φ ∈ closedForms E M ℂ p q) :
    conjTypeEquiv p q φ ∈ closedForms E M ℂ q p := by
  rw [closedForms_def, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hφ ⊢
  refine ⟨(conjTypeEquiv (q + 1) p).injective ?_, (conjTypeEquiv q (p + 1)).injective ?_⟩
  · rw [conjTypeEquiv_delType, conjTypeEquiv_conjTypeEquiv, hφ.2]
    exact (conjTypeEquiv (q + 1) p).map_zero.symm
  · rw [conjTypeEquiv_delBarType, conjTypeEquiv_conjTypeEquiv, hφ.1]
    exact (conjTypeEquiv q (p + 1)).map_zero.symm

private theorem conjTypeEquiv_mem_exactForms {p q : ℕ}
    {φ : (ofComplexManifold E M).typeForms (F := ℂ) p q}
    (hφ : φ ∈ exactForms E M ℂ p q) :
    conjTypeEquiv p q φ ∈ exactForms E M ℂ q p := by
  cases p with
  | zero =>
    rw [exactForms_zero_left, Submodule.mem_bot] at hφ
    rw [hφ, (conjTypeEquiv 0 q).map_zero]; exact zero_mem _
  | succ p =>
    cases q with
    | zero =>
      rw [exactForms_zero_right, Submodule.mem_bot] at hφ
      rw [hφ, (conjTypeEquiv (p + 1) 0).map_zero]; exact zero_mem _
    | succ q =>
      rw [exactForms_succ_succ] at hφ ⊢
      obtain ⟨ψ, rfl⟩ := hφ
      refine ⟨-conjTypeEquiv p q ψ, ?_⟩
      rw [map_neg, ← neg_eq_iff_eq_neg.mpr (conjTypeEquiv_delDelBarType p q ψ), _root_.neg_neg]

/-- Conjugation `ℝ`-linear equivalence on Bott–Chern cocycles. -/
def closedFormsConjEquiv (p q : ℕ) :
    closedForms E M ℂ p q ≃ₗ[ℝ] closedForms E M ℂ q p where
  toFun φ := ⟨conjTypeEquiv p q φ.1, conjTypeEquiv_mem_closedForms φ.2⟩
  invFun ψ := ⟨conjTypeEquiv q p ψ.1, conjTypeEquiv_mem_closedForms ψ.2⟩
  map_add' φ ψ := Subtype.ext <| (conjTypeEquiv p q).map_add φ.1 ψ.1
  map_smul' r φ := Subtype.ext <| (conjTypeEquiv p q).map_smul r φ.1
  left_inv φ := Subtype.ext <| conjTypeEquiv_conjTypeEquiv p q φ.1
  right_inv ψ := Subtype.ext <| conjTypeEquiv_conjTypeEquiv q p ψ.1

@[simp] theorem coe_closedFormsConjEquiv (p q : ℕ) (φ : closedForms E M ℂ p q) :
    (closedFormsConjEquiv p q φ).1 = conjTypeEquiv p q φ.1 := by rfl

end BottChern

namespace bottChernCohomology

private def conjHom (p q : ℕ) :
    bottChernCohomology E M ℂ p q →ₗ[ℝ] bottChernCohomology E M ℂ q p :=
  LinearMap.liftOfSurjective
    (f := (mk (E := E) (M := M) (F := ℂ) p q).restrictScalars ℝ)
    (mk_surjective p q)
    ⟨(mk (E := E) (M := M) (F := ℂ) q p).restrictScalars ℝ ∘ₗ
        (BottChern.closedFormsConjEquiv (E := E) (M := M) p q).toLinearMap,
      fun φ hφ ↦ by
        rw [LinearMap.mem_ker, LinearMap.coe_restrictScalars, mk_eq_zero_iff] at hφ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.coe_restrictScalars, mk_eq_zero_iff]
        exact BottChern.conjTypeEquiv_mem_exactForms hφ⟩

private theorem conjHom_mk (p q : ℕ) (φ : BottChern.closedForms E M ℂ p q) :
    conjHom (E := E) (M := M) p q (mk p q φ) = mk q p (BottChern.closedFormsConjEquiv p q φ) :=
  LinearMap.equivOfSurjective_apply _ _

/-- Involutive `ℝ`-linear conjugation equivalence `H^{p, q}_BC(M; ℂ) ≃ₗ[ℝ] H^{q, p}_BC(M; ℂ)`. -/
def conjEquiv (p q : ℕ) :
    bottChernCohomology E M ℂ p q ≃ₗ[ℝ] bottChernCohomology E M ℂ q p where
  toFun := conjHom (E := E) (M := M) p q
  invFun := conjHom (E := E) (M := M) q p
  map_add' := (conjHom (E := E) (M := M) p q).map_add
  map_smul' := (conjHom (E := E) (M := M) p q).map_smul
  left_inv x := by
    obtain ⟨φ, rfl⟩ := mk_surjective p q x
    rw [conjHom_mk, conjHom_mk]
    exact congrArg (mk p q) (Subtype.ext (conjTypeEquiv_conjTypeEquiv p q φ.1))
  right_inv y := by
    obtain ⟨ψ, rfl⟩ := mk_surjective q p y
    rw [conjHom_mk, conjHom_mk]
    exact congrArg (mk q p) (Subtype.ext (conjTypeEquiv_conjTypeEquiv q p ψ.1))

@[simp, grind =]
theorem conjEquiv_mk (p q : ℕ) (φ : BottChern.closedForms E M ℂ p q) :
    conjEquiv (E := E) (M := M) p q (mk p q φ) =
      mk q p (BottChern.closedFormsConjEquiv p q φ) := by
  rw [conjEquiv]
  exact conjHom_mk p q φ

@[simp]
theorem conjEquiv_symm (p q : ℕ) :
    (conjEquiv (E := E) (M := M) p q).symm = conjEquiv (E := E) (M := M) q p :=
  LinearEquiv.ext fun x ↦ by
    obtain ⟨φ, rfl⟩ := mk_surjective q p x
    apply (conjEquiv (E := E) (M := M) p q).injective
    rw [LinearEquiv.apply_symm_apply, conjEquiv_mk, conjEquiv_mk]
    exact congrArg (mk q p) (Subtype.ext (conjTypeEquiv_conjTypeEquiv q p φ.1)).symm

@[simp]
theorem conjEquiv_conjEquiv (p q : ℕ) (x : bottChernCohomology E M ℂ p q) :
    conjEquiv (E := E) (M := M) q p (conjEquiv (E := E) (M := M) p q x) = x := by
  rw [← conjEquiv_symm, LinearEquiv.symm_apply_apply]

/-- Conjugate-linearity of `bottChernCohomology.conjEquiv` over `ℂ`. -/
theorem conjEquiv_smul (p q : ℕ) (c : ℂ) (x : bottChernCohomology E M ℂ p q) :
    conjEquiv (E := E) (M := M) p q (c • x) =
      conj c • conjEquiv (E := E) (M := M) p q x := by
  obtain ⟨φ, rfl⟩ := mk_surjective p q x
  rw [← map_smul, conjEquiv_mk, conjEquiv_mk, ← map_smul]
  refine congrArg (mk q p) (Subtype.ext ?_)
  exact conjTypeEquiv_smul p q c φ.1

/-- Real dimension symmetry of scalar Bott–Chern cohomology. -/
theorem finrank_real_symm (p q : ℕ) :
    Module.finrank ℝ (bottChernCohomology E M ℂ p q) =
      Module.finrank ℝ (bottChernCohomology E M ℂ q p) :=
  (conjEquiv (E := E) (M := M) p q).finrank_eq

/-- Complex dimension symmetry `dim_ℂ H^{p, q}_BC(M; ℂ) = dim_ℂ H^{q, p}_BC(M; ℂ)`. -/
theorem finrank_symm (p q : ℕ) :
    Module.finrank ℂ (bottChernCohomology E M ℂ p q) =
      Module.finrank ℂ (bottChernCohomology E M ℂ q p) := by
  have h := (conjEquiv (E := E) (M := M) p q).finrank_eq
  rw [finrank_real_of_complex, finrank_real_of_complex] at h
  omega

end bottChernCohomology

namespace Aeppli

private theorem conjTypeEquiv_mem_closedForms {p q : ℕ}
    {φ : (ofComplexManifold E M).typeForms (F := ℂ) p q}
    (hφ : φ ∈ closedForms E M ℂ p q) :
    conjTypeEquiv p q φ ∈ closedForms E M ℂ q p := by
  rw [closedForms_def, LinearMap.mem_ker] at hφ ⊢
  apply (conjTypeEquiv (q + 1) (p + 1)).injective
  rw [conjTypeEquiv_delDelBarType, conjTypeEquiv_conjTypeEquiv, hφ, neg_zero]
  exact (conjTypeEquiv (q + 1) (p + 1)).map_zero.symm

private theorem conjTypeEquiv_mem_delExactForms {p q : ℕ}
    {φ : (ofComplexManifold E M).typeForms (F := ℂ) p q}
    (hφ : φ ∈ delExactForms E M ℂ p q) :
    conjTypeEquiv p q φ ∈ delBarExactForms E M ℂ q p := by
  cases p with
  | zero =>
    rw [delExactForms_zero, Submodule.mem_bot] at hφ
    rw [hφ, (conjTypeEquiv 0 q).map_zero]; exact zero_mem _
  | succ p =>
    rw [delExactForms_succ] at hφ
    obtain ⟨ψ, rfl⟩ := hφ
    rw [mem_delBarExactForms_succ]
    exact ⟨conjTypeEquiv p q ψ, (conjTypeEquiv_delType p q ψ).symm⟩

private theorem conjTypeEquiv_mem_delBarExactForms {p q : ℕ}
    {φ : (ofComplexManifold E M).typeForms (F := ℂ) p q}
    (hφ : φ ∈ delBarExactForms E M ℂ p q) :
    conjTypeEquiv p q φ ∈ delExactForms E M ℂ q p := by
  cases q with
  | zero =>
    rw [delBarExactForms_zero, Submodule.mem_bot] at hφ
    rw [hφ, (conjTypeEquiv p 0).map_zero]; exact zero_mem _
  | succ q =>
    rw [mem_delBarExactForms_succ] at hφ
    obtain ⟨ψ, rfl⟩ := hφ
    rw [delExactForms_succ]
    exact ⟨conjTypeEquiv p q ψ, (conjTypeEquiv_delBarType p q ψ).symm⟩

private theorem conjTypeEquiv_mem_exactForms {p q : ℕ}
    {φ : (ofComplexManifold E M).typeForms (F := ℂ) p q}
    (hφ : φ ∈ exactForms E M ℂ p q) :
    conjTypeEquiv p q φ ∈ exactForms E M ℂ q p := by
  rw [exactForms_def, Submodule.mem_sup] at hφ
  obtain ⟨α, hα, β, hβ, rfl⟩ := hφ
  rw [(conjTypeEquiv p q).map_add α β, exactForms_def]
  exact add_mem (Submodule.mem_sup_right (conjTypeEquiv_mem_delExactForms hα))
    (Submodule.mem_sup_left (conjTypeEquiv_mem_delBarExactForms hβ))

/-- Conjugation `ℝ`-linear equivalence on Aeppli cocycles. -/
def closedFormsConjEquiv (p q : ℕ) :
    closedForms E M ℂ p q ≃ₗ[ℝ] closedForms E M ℂ q p where
  toFun φ := ⟨conjTypeEquiv p q φ.1, conjTypeEquiv_mem_closedForms φ.2⟩
  invFun ψ := ⟨conjTypeEquiv q p ψ.1, conjTypeEquiv_mem_closedForms ψ.2⟩
  map_add' φ ψ := Subtype.ext <| (conjTypeEquiv p q).map_add φ.1 ψ.1
  map_smul' r φ := Subtype.ext <| (conjTypeEquiv p q).map_smul r φ.1
  left_inv φ := Subtype.ext <| conjTypeEquiv_conjTypeEquiv p q φ.1
  right_inv ψ := Subtype.ext <| conjTypeEquiv_conjTypeEquiv q p ψ.1

@[simp] theorem coe_closedFormsConjEquiv (p q : ℕ) (φ : closedForms E M ℂ p q) :
    (closedFormsConjEquiv p q φ).1 = conjTypeEquiv p q φ.1 := by rfl

end Aeppli

namespace aeppliCohomology

private def conjHom (p q : ℕ) :
    aeppliCohomology E M ℂ p q →ₗ[ℝ] aeppliCohomology E M ℂ q p :=
  LinearMap.liftOfSurjective
    (f := (mk (E := E) (M := M) (F := ℂ) p q).restrictScalars ℝ)
    (mk_surjective p q)
    ⟨(mk (E := E) (M := M) (F := ℂ) q p).restrictScalars ℝ ∘ₗ
        (Aeppli.closedFormsConjEquiv (E := E) (M := M) p q).toLinearMap,
      fun φ hφ ↦ by
        rw [LinearMap.mem_ker, LinearMap.coe_restrictScalars, mk_eq_zero_iff] at hφ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.coe_restrictScalars, mk_eq_zero_iff]
        exact Aeppli.conjTypeEquiv_mem_exactForms hφ⟩

private theorem conjHom_mk (p q : ℕ) (φ : Aeppli.closedForms E M ℂ p q) :
    conjHom (E := E) (M := M) p q (mk p q φ) = mk q p (Aeppli.closedFormsConjEquiv p q φ) :=
  LinearMap.equivOfSurjective_apply _ _

/-- Involutive `ℝ`-linear conjugation equivalence `H^{p, q}_A(M; ℂ) ≃ₗ[ℝ] H^{q, p}_A(M; ℂ)`. -/
def conjEquiv (p q : ℕ) :
    aeppliCohomology E M ℂ p q ≃ₗ[ℝ] aeppliCohomology E M ℂ q p where
  toFun := conjHom (E := E) (M := M) p q
  invFun := conjHom (E := E) (M := M) q p
  map_add' := (conjHom (E := E) (M := M) p q).map_add
  map_smul' := (conjHom (E := E) (M := M) p q).map_smul
  left_inv x := by
    obtain ⟨φ, rfl⟩ := mk_surjective p q x
    rw [conjHom_mk, conjHom_mk]
    exact congrArg (mk p q) (Subtype.ext (conjTypeEquiv_conjTypeEquiv p q φ.1))
  right_inv y := by
    obtain ⟨ψ, rfl⟩ := mk_surjective q p y
    rw [conjHom_mk, conjHom_mk]
    exact congrArg (mk q p) (Subtype.ext (conjTypeEquiv_conjTypeEquiv q p ψ.1))

@[simp, grind =]
theorem conjEquiv_mk (p q : ℕ) (φ : Aeppli.closedForms E M ℂ p q) :
    conjEquiv (E := E) (M := M) p q (mk p q φ) =
      mk q p (Aeppli.closedFormsConjEquiv p q φ) := by
  rw [conjEquiv]
  exact conjHom_mk p q φ

@[simp]
theorem conjEquiv_symm (p q : ℕ) :
    (conjEquiv (E := E) (M := M) p q).symm = conjEquiv (E := E) (M := M) q p :=
  LinearEquiv.ext fun x ↦ by
    obtain ⟨φ, rfl⟩ := mk_surjective q p x
    apply (conjEquiv (E := E) (M := M) p q).injective
    rw [LinearEquiv.apply_symm_apply, conjEquiv_mk, conjEquiv_mk]
    exact congrArg (mk q p) (Subtype.ext (conjTypeEquiv_conjTypeEquiv q p φ.1)).symm

@[simp]
theorem conjEquiv_conjEquiv (p q : ℕ) (x : aeppliCohomology E M ℂ p q) :
    conjEquiv (E := E) (M := M) q p (conjEquiv (E := E) (M := M) p q x) = x := by
  rw [← conjEquiv_symm, LinearEquiv.symm_apply_apply]

/-- Conjugate-linearity of `aeppliCohomology.conjEquiv` over `ℂ`. -/
theorem conjEquiv_smul (p q : ℕ) (c : ℂ) (x : aeppliCohomology E M ℂ p q) :
    conjEquiv (E := E) (M := M) p q (c • x) =
      conj c • conjEquiv (E := E) (M := M) p q x := by
  obtain ⟨φ, rfl⟩ := mk_surjective p q x
  rw [← map_smul, conjEquiv_mk, conjEquiv_mk, ← map_smul]
  refine congrArg (mk q p) (Subtype.ext ?_)
  exact conjTypeEquiv_smul p q c φ.1

/-- Real dimension symmetry of scalar Aeppli cohomology. -/
theorem finrank_real_symm (p q : ℕ) :
    Module.finrank ℝ (aeppliCohomology E M ℂ p q) =
      Module.finrank ℝ (aeppliCohomology E M ℂ q p) :=
  (conjEquiv (E := E) (M := M) p q).finrank_eq

/-- Complex dimension symmetry `dim_ℂ H^{p, q}_A(M; ℂ) = dim_ℂ H^{q, p}_A(M; ℂ)`. -/
theorem finrank_symm (p q : ℕ) :
    Module.finrank ℂ (aeppliCohomology E M ℂ p q) =
      Module.finrank ℂ (aeppliCohomology E M ℂ q p) := by
  have h := (conjEquiv (E := E) (M := M) p q).finrank_eq
  rw [finrank_real_of_complex, finrank_real_of_complex] at h
  omega

end aeppliCohomology

end Conjugation

/-! ### 6. Contravariant holomorphic pullback and paired Bott–Chern wedge product -/

section Pullback

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace E'' M''] [IsManifold 𝓘(ℂ, E'') ∞ M'']

/-- Pullback of smooth `(p, q)`-forms along a holomorphic map. -/
private def typeFormsPullback {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ) :
    (ofComplexManifold E' M').typeForms (F := F) p q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := F) p q where
  toFun φ := ⟨SmoothForm.mpullback f hf φ.1,
    ((ofComplexManifold E M).mem_typeForms p q _).mpr
      ((((ofComplexManifold E' M').mem_typeForms p q _).mp φ.2).mpullback hf hJ)⟩
  map_add' φ ψ := Subtype.ext <| map_add _ φ.1 ψ.1
  map_smul' c φ := Subtype.ext <| SmoothForm.mpullback_smul f hf c φ.1

private theorem typeFormsPullback_delType {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (φ : (ofComplexManifold E' M').typeForms (F := F) p q) :
    typeFormsPullback hf hJ (p + 1) q ((ofComplexManifold E' M').delType p q φ) =
      (ofComplexManifold E M).delType p q (typeFormsPullback hf hJ p q φ) := by
  apply Subtype.ext
  change SmoothForm.mpullback f hf (((ofComplexManifold E' M').delType p q φ).1) = _
  rw [coe_delType, coe_delType, SmoothForm.mpullback_cast, mpullback_del _ hf hJ]
  rfl

private theorem typeFormsPullback_delBarType {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (φ : (ofComplexManifold E' M').typeForms (F := F) p q) :
    typeFormsPullback hf hJ p (q + 1) ((ofComplexManifold E' M').delBarType p q φ) =
      (ofComplexManifold E M).delBarType p q (typeFormsPullback hf hJ p q φ) := by
  apply Subtype.ext
  change SmoothForm.mpullback f hf (((ofComplexManifold E' M').delBarType p q φ).1) = _
  rw [coe_delBarType, coe_delBarType, mpullback_delBar _ hf hJ]
  rfl

private theorem typeFormsPullback_delDelBarType {f : M → M'}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (φ : (ofComplexManifold E' M').typeForms (F := F) p q) :
    typeFormsPullback hf hJ (p + 1) (q + 1) (delDelBarType E' M' F p q φ) =
      delDelBarType E M F p q (typeFormsPullback hf hJ p q φ) := by
  rw [delDelBarType_def, delDelBarType_def, LinearMap.comp_apply, LinearMap.comp_apply,
    typeFormsPullback_delType, typeFormsPullback_delBarType]

namespace BottChern.closedForms

/-- Pullback of Bott–Chern `(p, q)`-cocycles along a holomorphic map. -/
def mpullback {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ) :
    closedForms E' M' F p q →ₗ[ℂ] closedForms E M F p q :=
  (typeFormsPullback hf hJ p q).restrict fun φ hφ ↦ by
    rw [closedForms_def, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hφ ⊢
    rw [← typeFormsPullback_delType, ← typeFormsPullback_delBarType, hφ.1, hφ.2,
      map_zero, map_zero]
    exact ⟨rfl, rfl⟩

@[simp] theorem coe_mpullback {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (φ : closedForms E' M' F p q) :
    (mpullback hf hJ p q φ).1.1 = SmoothForm.mpullback f hf φ.1.1 := by rfl

@[simp]
theorem mpullback_id (p q : ℕ) :
    mpullback (F := F) (f := id) contMDiff_id (isPseudoholomorphic_id (ofComplexManifold E M))
      p q = LinearMap.id :=
  LinearMap.ext fun φ ↦ Subtype.ext <| Subtype.ext <|
    LinearMap.congr_fun SmoothForm.mpullback_id φ.1.1

/-- Pullback of Bott–Chern cocycles is contravariantly functorial under composition of
holomorphic maps. -/
theorem mpullback_comp {f : M → M'} {g : M' → M''} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)
    (hg : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ g)
    (hJ' : IsPseudoholomorphic (ofComplexManifold E' M') (ofComplexManifold E'' M'') g)
    (p q : ℕ) :
    mpullback (F := F) (hg.comp hf) (hJ'.comp hJ) p q =
      mpullback hf hJ p q ∘ₗ mpullback hg hJ' p q :=
  LinearMap.ext fun φ ↦ Subtype.ext <| Subtype.ext <|
    LinearMap.congr_fun (SmoothForm.mpullback_comp f g hf hg) φ.1.1

/-- Holomorphic pullback preserves Bott–Chern coboundaries. -/
theorem mpullback_mem_exactForms {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (φ : closedForms E' M' F p q) (hφ : φ.1 ∈ exactForms E' M' F p q) :
    (mpullback hf hJ p q φ).1 ∈ exactForms E M F p q := by
  cases p with
  | zero =>
    rw [exactForms_zero_left, Submodule.mem_bot] at hφ
    have h0 : φ = 0 := Subtype.ext hφ
    rw [h0, map_zero, Submodule.coe_zero]; exact zero_mem _
  | succ p =>
    cases q with
    | zero =>
      rw [exactForms_zero_right, Submodule.mem_bot] at hφ
      have h0 : φ = 0 := Subtype.ext hφ
      rw [h0, map_zero, Submodule.coe_zero]; exact zero_mem _
    | succ q =>
      rw [exactForms_succ_succ] at hφ ⊢
      obtain ⟨ψ, hψ⟩ := hφ
      exact ⟨typeFormsPullback hf hJ p q ψ, by
        rw [← typeFormsPullback_delDelBarType, hψ]
        rfl⟩

end BottChern.closedForms

namespace bottChernCohomology

/-- Contravariant `ℂ`-linear map on Bott–Chern cohomology induced by a holomorphic map. -/
def map {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ) :
    bottChernCohomology E' M' F p q →ₗ[ℂ] bottChernCohomology E M F p q :=
  LinearMap.liftOfSurjective (f := mk (E := E') (M := M') (F := F) p q) (mk_surjective p q)
    ⟨mk (E := E) (M := M) (F := F) p q ∘ₗ BottChern.closedForms.mpullback hf hJ p q,
      fun φ hφ ↦ by
        rw [LinearMap.mem_ker, mk_eq_zero_iff] at hφ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, mk_eq_zero_iff]
        exact BottChern.closedForms.mpullback_mem_exactForms hf hJ p q φ hφ⟩

@[simp, grind =]
theorem map_mk {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (φ : BottChern.closedForms E' M' F p q) :
    map hf hJ p q (mk p q φ) = mk p q (BottChern.closedForms.mpullback hf hJ p q φ) :=
  LinearMap.equivOfSurjective_apply _ _

@[simp]
theorem map_id (p q : ℕ) :
    map (F := F) (f := id) contMDiff_id (isPseudoholomorphic_id (ofComplexManifold E M)) p q =
      LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨φ, rfl⟩ := mk_surjective p q x
  rw [map_mk, BottChern.closedForms.mpullback_id, LinearMap.id_apply, LinearMap.id_apply]

/-- The induced map on Bott–Chern cohomology is contravariantly functorial under composition. -/
theorem map_comp {f : M → M'} {g : M' → M''} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)
    (hg : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ g)
    (hJ' : IsPseudoholomorphic (ofComplexManifold E' M') (ofComplexManifold E'' M'') g)
    (p q : ℕ) :
    map (F := F) (hg.comp hf) (hJ'.comp hJ) p q = map hf hJ p q ∘ₗ map hg hJ' p q := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨φ, rfl⟩ := mk_surjective p q x
  rw [map_mk, LinearMap.comp_apply, map_mk, map_mk,
    BottChern.closedForms.mpullback_comp hf hJ hg hJ' p q, LinearMap.comp_apply]

/-- Holomorphic pullback commutes with `toDolbeault`. -/
@[simp]
theorem toDolbeault_map {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (x : bottChernCohomology E' M' F p q) :
    toDolbeault p q (map hf hJ p q x) =
      dolbeaultCohomology.map hf hJ p q (toDolbeault p q x) := by
  obtain ⟨φ, rfl⟩ := mk_surjective p q x
  rw [map_mk, toDolbeault_mk, toDolbeault_mk, dolbeaultCohomology.map_mk]
  refine congrArg (dolbeaultCohomology.mk p q) (Subtype.ext (Subtype.ext ?_))
  change (BottChern.closedForms.mpullback hf hJ p q φ).1.1 = _
  rw [BottChern.closedForms.coe_mpullback, Dolbeault.closedForms.coe_mpullback]
  rfl

end bottChernCohomology

namespace Aeppli.closedForms

/-- Pullback of Aeppli `(p, q)`-cocycles along a holomorphic map. -/
def mpullback {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ) :
    closedForms E' M' F p q →ₗ[ℂ] closedForms E M F p q :=
  (typeFormsPullback hf hJ p q).restrict fun φ hφ ↦ by
    rw [closedForms_def, LinearMap.mem_ker] at hφ ⊢
    rw [← typeFormsPullback_delDelBarType, hφ, map_zero]

@[simp] theorem coe_mpullback {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (φ : closedForms E' M' F p q) :
    (mpullback hf hJ p q φ).1.1 = SmoothForm.mpullback f hf φ.1.1 := by rfl

@[simp]
theorem mpullback_id (p q : ℕ) :
    mpullback (F := F) (f := id) contMDiff_id (isPseudoholomorphic_id (ofComplexManifold E M))
      p q = LinearMap.id :=
  LinearMap.ext fun φ ↦ Subtype.ext <| Subtype.ext <|
    LinearMap.congr_fun SmoothForm.mpullback_id φ.1.1

/-- Pullback of Aeppli cocycles is contravariantly functorial under composition of holomorphic
maps. -/
theorem mpullback_comp {f : M → M'} {g : M' → M''} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)
    (hg : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ g)
    (hJ' : IsPseudoholomorphic (ofComplexManifold E' M') (ofComplexManifold E'' M'') g)
    (p q : ℕ) :
    mpullback (F := F) (hg.comp hf) (hJ'.comp hJ) p q =
      mpullback hf hJ p q ∘ₗ mpullback hg hJ' p q :=
  LinearMap.ext fun φ ↦ Subtype.ext <| Subtype.ext <|
    LinearMap.congr_fun (SmoothForm.mpullback_comp f g hf hg) φ.1.1

/-- Holomorphic pullback preserves Aeppli coboundaries. -/
theorem mpullback_mem_exactForms {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (φ : closedForms E' M' F p q) (hφ : φ.1 ∈ exactForms E' M' F p q) :
    (mpullback hf hJ p q φ).1 ∈ exactForms E M F p q := by
  rw [exactForms_def, Submodule.mem_sup] at hφ
  obtain ⟨α, hα, β, hβ, hsum⟩ := hφ
  change typeFormsPullback hf hJ p q φ.1 ∈ _
  rw [← hsum, map_add, exactForms_def]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · cases p with
    | zero =>
      rw [delExactForms_zero, Submodule.mem_bot] at hα; rw [hα, map_zero]; exact zero_mem _
    | succ p =>
      rw [delExactForms_succ] at hα ⊢
      obtain ⟨ψ, rfl⟩ := hα
      exact ⟨typeFormsPullback hf hJ p q ψ, (typeFormsPullback_delType hf hJ p q ψ).symm⟩
  · cases q with
    | zero =>
      rw [delBarExactForms_zero, Submodule.mem_bot] at hβ; rw [hβ, map_zero]; exact zero_mem _
    | succ q =>
      rw [mem_delBarExactForms_succ] at hβ ⊢
      obtain ⟨ψ, rfl⟩ := hβ
      exact ⟨typeFormsPullback hf hJ p q ψ, (typeFormsPullback_delBarType hf hJ p q ψ).symm⟩

end Aeppli.closedForms

namespace aeppliCohomology

/-- Contravariant `ℂ`-linear map on Aeppli cohomology induced by a holomorphic map. -/
def map {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ) :
    aeppliCohomology E' M' F p q →ₗ[ℂ] aeppliCohomology E M F p q :=
  LinearMap.liftOfSurjective (f := mk (E := E') (M := M') (F := F) p q) (mk_surjective p q)
    ⟨mk (E := E) (M := M) (F := F) p q ∘ₗ Aeppli.closedForms.mpullback hf hJ p q,
      fun φ hφ ↦ by
        rw [LinearMap.mem_ker, mk_eq_zero_iff] at hφ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, mk_eq_zero_iff]
        exact Aeppli.closedForms.mpullback_mem_exactForms hf hJ p q φ hφ⟩

@[simp, grind =]
theorem map_mk {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (φ : Aeppli.closedForms E' M' F p q) :
    map hf hJ p q (mk p q φ) = mk p q (Aeppli.closedForms.mpullback hf hJ p q φ) :=
  LinearMap.equivOfSurjective_apply _ _

@[simp]
theorem map_id (p q : ℕ) :
    map (F := F) (f := id) contMDiff_id (isPseudoholomorphic_id (ofComplexManifold E M)) p q =
      LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨φ, rfl⟩ := mk_surjective p q x
  rw [map_mk, Aeppli.closedForms.mpullback_id, LinearMap.id_apply, LinearMap.id_apply]

/-- The induced map on Aeppli cohomology is contravariantly functorial under composition. -/
theorem map_comp {f : M → M'} {g : M' → M''} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f)
    (hg : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E'') ∞ g)
    (hJ' : IsPseudoholomorphic (ofComplexManifold E' M') (ofComplexManifold E'' M'') g)
    (p q : ℕ) :
    map (F := F) (hg.comp hf) (hJ'.comp hJ) p q = map hf hJ p q ∘ₗ map hg hJ' p q := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨φ, rfl⟩ := mk_surjective p q x
  rw [map_mk, LinearMap.comp_apply, map_mk, map_mk,
    Aeppli.closedForms.mpullback_comp hf hJ hg hJ' p q, LinearMap.comp_apply]

end aeppliCohomology

/-- Holomorphic pullback commutes with `dolbeaultCohomology.toAeppli`. -/
@[simp]
theorem dolbeaultCohomology.toAeppli_map {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (x : dolbeaultCohomology E' M' F p q) :
    toAeppli p q (map hf hJ p q x) = aeppliCohomology.map hf hJ p q (toAeppli p q x) := by
  obtain ⟨φ, rfl⟩ := mk_surjective p q x
  rw [map_mk, toAeppli_mk, toAeppli_mk, aeppliCohomology.map_mk]
  refine congrArg (aeppliCohomology.mk p q) (Subtype.ext (Subtype.ext ?_))
  change (Dolbeault.closedForms.mpullback hf hJ p q φ).1.1 = _
  rw [Dolbeault.closedForms.coe_mpullback, Aeppli.closedForms.coe_mpullback]
  rfl

/-- Holomorphic pullback commutes with `bottChernCohomology.toAeppli`. -/
@[simp]
theorem bottChernCohomology.toAeppli_map {f : M → M'} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E' M') f) (p q : ℕ)
    (x : bottChernCohomology E' M' F p q) :
    toAeppli p q (map hf hJ p q x) = aeppliCohomology.map hf hJ p q (toAeppli p q x) := by
  obtain ⟨φ, rfl⟩ := mk_surjective p q x
  rw [map_mk, toAeppli_mk, toAeppli_mk, aeppliCohomology.map_mk]
  refine congrArg (aeppliCohomology.mk p q) (Subtype.ext (Subtype.ext ?_))
  change (BottChern.closedForms.mpullback hf hJ p q φ).1.1 = _
  rw [BottChern.closedForms.coe_mpullback, Aeppli.closedForms.coe_mpullback]
  rfl

end Pullback

section Wedge

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

namespace BottChern.closedForms

/-- Paired `ℂ`-bilinear wedge product on Bott–Chern cocycles. -/
def wedgeWith (μ : F →L[ℂ] G →L[ℂ] H) (p q r s : ℕ) :
    closedForms E M F p q →ₗ[ℂ] closedForms E M G r s →ₗ[ℂ]
      closedForms E M H (p + r) (q + s) :=
  LinearMap.mk₂ ℂ
    (fun φ ψ ↦ ⟨(ofComplexManifold E M).wedgeWithType μ p q r s φ.1 ψ.1, by
      obtain ⟨hdφ, hbarφ⟩ := (mem_closedForms p q φ.1).mp φ.2
      obtain ⟨hdψ, hbarψ⟩ := (mem_closedForms r s ψ.1).mp ψ.2
      rw [mem_closedForms, del_wedgeWithType, delBar_wedgeWithType, hdφ, hbarφ, hdψ, hbarψ]
      simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero, and_self]⟩)
    (fun _ _ _ ↦ Subtype.ext <| by simp only [Submodule.coe_add, map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ Subtype.ext <| by simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ Subtype.ext <| map_add _ _ _)
    (fun _ _ _ ↦ Subtype.ext <| map_smul _ _ _)

@[simp] theorem coe_wedgeWith (μ : F →L[ℂ] G →L[ℂ] H) (p q r s : ℕ)
    (φ : closedForms E M F p q) (ψ : closedForms E M G r s) :
    (wedgeWith μ p q r s φ ψ).1 = (ofComplexManifold E M).wedgeWithType μ p q r s φ.1 ψ.1 := by
  rfl


private theorem mem_exactForms_of_eq_delDelBar {p q m n : ℕ} (hp : p = m + 1) (hq : q = n + 1)
    (φ : (ofComplexManifold E M).typeForms (F := H) p q)
    (γ : (ofComplexManifold E M).typeForms (F := H) m n)
    (hφ : φ.1 = LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M H k)
      (by omega : m + 1 + (n + 1) = p + q) (delDelBarType E M H m n γ).1) :
    φ ∈ exactForms E M H p q := by
  subst hp hq; rw [exactForms_succ_succ]; exact ⟨γ, Subtype.ext hφ.symm⟩

private theorem wedgeWith_cast_left (μ : F →L[ℂ] G →L[ℂ] H) {k₁ k₂ l : ℕ} (hk : k₁ = k₂)
    (η₁ : SmoothForm 𝓘(ℝ, E) M F k₁) (η₂ : SmoothForm 𝓘(ℝ, E) M G l) :
    SmoothForm.wedgeWith (μ.bilinearRestrictScalars ℝ)
      (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M F n) hk η₁) η₂ =
    LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M H n) (by omega)
      (SmoothForm.wedgeWith (μ.bilinearRestrictScalars ℝ) η₁ η₂) := by
  subst hk; rfl

private theorem wedgeWith_cast_right (μ : F →L[ℂ] G →L[ℂ] H) {k l₁ l₂ : ℕ} (hl : l₁ = l₂)
    (η₁ : SmoothForm 𝓘(ℝ, E) M F k) (η₂ : SmoothForm 𝓘(ℝ, E) M G l₁) :
    SmoothForm.wedgeWith (μ.bilinearRestrictScalars ℝ) η₁
      (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M G n) hl η₂) =
    LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M H n) (by omega)
      (SmoothForm.wedgeWith (μ.bilinearRestrictScalars ℝ) η₁ η₂) := by
  subst hl; rfl

/-- Left exactness for the paired Bott–Chern wedge product: `(∂∂bar α) ∧_μ ψ = ∂∂bar(α ∧_μ ψ)`. -/
theorem wedgeWith_mem_exactForms_of_left_mem (μ : F →L[ℂ] G →L[ℂ] H) (p q r s : ℕ)
    (φ : closedForms E M F p q) (ψ : closedForms E M G r s)
    (hφ : φ.1 ∈ exactForms E M F p q) :
    (wedgeWith μ p q r s φ ψ).1 ∈ exactForms E M H (p + r) (q + s) := by
  cases p with
  | zero =>
    rw [exactForms_zero_left, Submodule.mem_bot] at hφ
    rw [coe_wedgeWith, hφ, LinearMap.map_zero₂]; exact zero_mem _
  | succ p =>
    cases q with
    | zero =>
      rw [exactForms_zero_right, Submodule.mem_bot] at hφ
      rw [coe_wedgeWith, hφ, LinearMap.map_zero₂]; exact zero_mem _
    | succ q =>
      rw [exactForms_succ_succ] at hφ
      obtain ⟨α, hα⟩ := hφ
      obtain ⟨hdψ, hbarψ⟩ := (mem_closedForms r s ψ.1).mp ψ.2
      refine mem_exactForms_of_eq_delDelBar (by omega) (by omega) _
        ((ofComplexManifold E M).wedgeWithType μ p q r s α ψ.1) ?_
      have hbar_coe : (ofComplexManifold E M).delBar
          ((ofComplexManifold E M).wedgeWithType μ p q r s α ψ.1).1 =
            LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M H n)
              (by omega : (p + r) + (q + 1 + s) = (p + r) + (q + s + 1))
              ((ofComplexManifold E M).wedgeWithType μ p (q + 1) r s
                ((ofComplexManifold E M).delBarType p q α) ψ.1).1 := by
        rw [delBar_wedgeWithType, hbarψ, coe_wedgeWithType, coe_delBarType]
        simp only [map_zero, smul_zero, add_zero, SmoothForm.cast_cast]
      have hdel_w : (ofComplexManifold E M).del
          ((ofComplexManifold E M).wedgeWithType μ p (q + 1) r s
            ((ofComplexManifold E M).delBarType p q α) ψ.1).1 =
            LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M H n)
              (by omega : (p + (q + 1)) + 1 + (r + s) = (p + r) + (q + 1 + s) + 1)
              (SmoothForm.wedgeWith (μ.bilinearRestrictScalars ℝ)
                ((ofComplexManifold E M).del ((ofComplexManifold E M).delBar α.1)) ψ.1.1) := by
        rw [(ofComplexManifold E M).del_wedgeWithType μ p (q + 1) r s
          ((ofComplexManifold E M).delBarType p q α) ψ.1, hdψ, coe_delBarType]
        simp only [map_zero, smul_zero, add_zero]
      rw [coe_wedgeWith, ← hα, coe_wedgeWithType, coe_delDelBarType, wedgeWith_cast_left,
        coe_delDelBarType, hbar_coe, del_cast, hdel_w]
      simp only [SmoothForm.cast_cast]

/-- Right exactness for the paired Bott–Chern wedge product: `φ ∧_μ (∂∂bar β) = ∂∂bar(φ ∧_μ β)`. -/
theorem wedgeWith_mem_exactForms_of_right_mem (μ : F →L[ℂ] G →L[ℂ] H) (p q r s : ℕ)
    (φ : closedForms E M F p q) (ψ : closedForms E M G r s)
    (hψ : ψ.1 ∈ exactForms E M G r s) :
    (wedgeWith μ p q r s φ ψ).1 ∈ exactForms E M H (p + r) (q + s) := by
  cases r with
  | zero =>
    rw [exactForms_zero_left, Submodule.mem_bot] at hψ
    rw [coe_wedgeWith, hψ, map_zero]; exact zero_mem _
  | succ r =>
    cases s with
    | zero =>
      rw [exactForms_zero_right, Submodule.mem_bot] at hψ
      rw [coe_wedgeWith, hψ, map_zero]; exact zero_mem _
    | succ s =>
      rw [exactForms_succ_succ] at hψ
      obtain ⟨β, hβ⟩ := hψ
      obtain ⟨hdφ, hbarφ⟩ := (mem_closedForms p q φ.1).mp φ.2
      refine mem_exactForms_of_eq_delDelBar rfl rfl _
        ((ofComplexManifold E M).wedgeWithType μ p q r s φ.1 β) ?_
      have hsign : ∀ {k : ℕ} (η : SmoothForm 𝓘(ℝ, E) M H k),
          ((-1 : ℝ) ^ (p + q)) • η = ((-1 : ℂ) ^ (p + q)) • η := fun η ↦ by
        rw [← IsScalarTower.algebraMap_smul ℂ ((-1 : ℝ) ^ (p + q)) η, map_pow, map_neg, map_one]
      have hsign_sq : ((-1 : ℂ) ^ (p + q)) * ((-1 : ℂ) ^ (p + q)) = 1 := by
        rw [← mul_pow, neg_one_mul, _root_.neg_neg, one_pow]
      have hbar_coe : (ofComplexManifold E M).delBar
          ((ofComplexManifold E M).wedgeWithType μ p q r s φ.1 β).1 =
            ((-1 : ℂ) ^ (p + q)) •
              ((ofComplexManifold E M).wedgeWithType μ p q r (s + 1)
                φ.1 ((ofComplexManifold E M).delBarType r s β)).1 := by
        rw [delBar_wedgeWithType, hbarφ, coe_wedgeWithType, coe_delBarType]
        simp only [LinearMap.zero_apply, map_zero, zero_add]
        exact hsign _
      have hdel_w : (ofComplexManifold E M).del
          ((ofComplexManifold E M).wedgeWithType μ p q r (s + 1)
            φ.1 ((ofComplexManifold E M).delBarType r s β)).1 =
            ((-1 : ℂ) ^ (p + q)) •
              LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M H n)
                (by omega : (p + q) + ((r + (s + 1)) + 1) = (p + r) + (q + (s + 1)) + 1)
                (SmoothForm.wedgeWith (μ.bilinearRestrictScalars ℝ) φ.1.1
                  ((ofComplexManifold E M).del ((ofComplexManifold E M).delBar β.1))) := by
        rw [(ofComplexManifold E M).del_wedgeWithType μ p q r (s + 1)
          φ.1 ((ofComplexManifold E M).delBarType r s β), hdφ, coe_delBarType]
        simp only [LinearMap.zero_apply, map_zero, zero_add]
        exact hsign _
      have hdel_smul : (ofComplexManifold E M).del
          (((-1 : ℂ) ^ (p + q)) •
            ((ofComplexManifold E M).wedgeWithType μ p q r (s + 1)
              φ.1 ((ofComplexManifold E M).delBarType r s β)).1) =
          ((-1 : ℂ) ^ (p + q)) •
            (ofComplexManifold E M).del
              ((ofComplexManifold E M).wedgeWithType μ p q r (s + 1)
                φ.1 ((ofComplexManifold E M).delBarType r s β)).1 :=
        ((ofComplexManifold E M).del).map_smul _ _
      have hcast_smul : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (c : ℂ) (η : SmoothForm 𝓘(ℝ, E) M H k₁),
          LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M H n) hk (c • η) =
            c • LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M H n) hk η := by
        rintro _ _ rfl _ _; rfl
      have hsmul_sq : ∀ {k : ℕ} (η : SmoothForm 𝓘(ℝ, E) M H k),
          ((-1 : ℂ) ^ (p + q)) • (((-1 : ℂ) ^ (p + q)) • η) = η := fun η ↦ by
        rw [← mul_smul, hsign_sq, one_smul]
      rw [coe_wedgeWith, ← hβ, coe_wedgeWithType, coe_delDelBarType, wedgeWith_cast_right,
        coe_delDelBarType, hbar_coe, hdel_smul, hdel_w, hsmul_sq]
      simp only [SmoothForm.cast_cast]

end BottChern.closedForms

namespace bottChernCohomology

/-- Paired `ℂ`-bilinear wedge product on Bott–Chern cohomology induced by
`μ : F →L[ℂ] G →L[ℂ] H`. -/
def wedgeWith (μ : F →L[ℂ] G →L[ℂ] H) (p q r s : ℕ) :
    bottChernCohomology E M F p q →ₗ[ℂ] bottChernCohomology E M G r s →ₗ[ℂ]
      bottChernCohomology E M H (p + r) (q + s) := by
  let B := (BottChern.closedForms.wedgeWith (E := E) (M := M) μ p q r s).compr₂ₛₗ
    (mk (E := E) (M := M) (F := H) (p + r) (q + s))
  have hleft :
      (BottChern.exactForms E M F p q).submoduleOf (BottChern.closedForms E M F p q) ≤ B.ker := by
    intro φ hφ
    apply LinearMap.ext
    intro ψ
    exact (mk_eq_zero_iff _ _ _).mpr
      (BottChern.closedForms.wedgeWith_mem_exactForms_of_left_mem μ p q r s φ ψ
        (Submodule.mem_comap.mp hφ))
  have hright :
      (BottChern.exactForms E M G r s).submoduleOf (BottChern.closedForms E M G r s) ≤
        B.flip.ker := by
    intro ψ hψ
    apply LinearMap.ext
    intro φ
    exact (mk_eq_zero_iff _ _ _).mpr
      (BottChern.closedForms.wedgeWith_mem_exactForms_of_right_mem μ p q r s φ ψ
        (Submodule.mem_comap.mp hψ))
  exact (B.liftQ₂ _ _ hleft hright).compl₁₂
    (quotientEquiv (E := E) (M := M) (F := F) p q).symm.toLinearMap
    (quotientEquiv (E := E) (M := M) (F := G) r s).symm.toLinearMap

@[simp, grind =]
theorem wedgeWith_mk (μ : F →L[ℂ] G →L[ℂ] H) (p q r s : ℕ)
    (φ : BottChern.closedForms E M F p q) (ψ : BottChern.closedForms E M G r s) :
    wedgeWith μ p q r s (mk p q φ) (mk r s ψ) =
      mk (p + r) (q + s) (BottChern.closedForms.wedgeWith μ p q r s φ ψ) := by
  rw [← quotientEquiv_mk p q φ, ← quotientEquiv_mk r s ψ]
  simp only [wedgeWith, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact LinearMap.liftQ₂_mk _ _ φ ψ

end bottChernCohomology

end Wedge

end ComplexManifoldOperators

end TauCeti
