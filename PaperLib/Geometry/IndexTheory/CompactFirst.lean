/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.BoxCover
public import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Vertically Compactly Supported De Rham Cohomology

For a product of smooth manifolds `M₁ × M₂`, a smooth `k`-form is *compactly supported in the
first factor* when its topological support lies in `K ×ˢ univ` for some compact subset `K ⊆ M₁`.
These forms constitute a subcomplex of the de Rham complex of `M₁ × M₂`, whose cohomology is
denoted `H^k_{c,1}(M₁ × M₂)`.

This module develops the complex `compactFirstDeRhamComplex`, its cohomology
`compactFirstDeRhamCohomology`, functoriality along product maps `f × g` (with `f` proper) and
graphs `x ↦ (x, g x)`, and the exterior wedge product
`H^p_c(M₁) × H^q_dR(M₂) → H^{p+q}_{c,1}(M₁ × M₂)`.

## Main declarations

* `TauCeti.compactFirstForms`, `TauCeti.compactFirstDeRhamComplex`,
  `TauCeti.compactFirstDeRhamCohomology`: smooth forms on `M₁ × M₂` with compact support in `M₁`
  and their cohomology.
* `TauCeti.compactFirstDeRhamCohomology.mapProd` and
  `TauCeti.compactFirstDeRhamCohomology.equivOfDiffeomorphLeft`: contravariant functoriality along
  product maps with proper first factor.
* `TauCeti.compactFirstDeRhamCohomology.pullbackGraph`: pullback along a graph `x ↦ (x, g x)`
  landing in `H^k_c(M₁)`.
* `TauCeti.compactFirstDeRhamCohomology.extWedge`: the exterior wedge product
  `H^p_c(M₁) →ₗ H^q_dR(M₂) →ₗ H^{p+q}_{c,1}(M₁ × M₂)`.
-/

public section

noncomputable section

open CategoryTheory Set Filter Topology
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Smooth forms compactly supported in the first factor -/

section CompactFirst

variable {E₁ H₁ E₂ H₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  (I₁ : ModelWithCorners ℝ E₁ H₁)
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₁ 1 M₁] [IsManifold I₂ 1 M₂]

variable (M₁ M₂) in
/-- Smooth real-valued `k`-forms on `M₁ × M₂` whose topological support is contained in
`K ×ˢ univ` for some compact subset `K ⊆ M₁`. -/
def compactFirstForms (k : ℕ) : Submodule ℝ (SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ k) where
  carrier := {φ | ∃ K : Set M₁, IsCompact K ∧
    _root_.tsupport (α := (E₁ × E₂) [⋀^Fin k]→L[ℝ] ℝ) φ.1 ⊆ K ×ˢ Set.univ}
  zero_mem' := ⟨∅, isCompact_empty, by
    change _root_.tsupport (0 : M₁ × M₂ → (E₁ × E₂) [⋀^Fin k]→L[ℝ] ℝ) ⊆ ∅ ×ˢ Set.univ
    simp⟩
  add_mem' := by
    rintro φ ψ ⟨K₁, hK₁, h₁⟩ ⟨K₂, hK₂, h₂⟩
    refine ⟨K₁ ∪ K₂, hK₁.union hK₂, ?_⟩
    have hadd : _root_.tsupport (α := (E₁ × E₂) [⋀^Fin k]→L[ℝ] ℝ) (φ + ψ).1 ⊆
        _root_.tsupport (α := (E₁ × E₂) [⋀^Fin k]→L[ℝ] ℝ) φ.1 ∪
          _root_.tsupport (α := (E₁ × E₂) [⋀^Fin k]→L[ℝ] ℝ) ψ.1 :=
      _root_.tsupport_add (α := (E₁ × E₂) [⋀^Fin k]→L[ℝ] ℝ)
        (f := (show M₁ × M₂ → (E₁ × E₂) [⋀^Fin k]→L[ℝ] ℝ from φ.1))
        (g := (show M₁ × M₂ → (E₁ × E₂) [⋀^Fin k]→L[ℝ] ℝ from ψ.1))
    refine hadd.trans (Set.union_subset (h₁.trans ?_) (h₂.trans ?_))
    · exact Set.prod_mono Set.subset_union_left subset_rfl
    · exact Set.prod_mono Set.subset_union_right subset_rfl
  smul_mem' := by
    rintro c φ ⟨K, hK, hφ⟩
    exact ⟨K, hK, (RoughForm.tsupport_smul_subset c φ.1).trans hφ⟩

/-- Membership characterization for `compactFirstForms`: topological support lies inside
`K ×ˢ Set.univ` for some compact subset `K ⊆ M₁`. -/
theorem mem_compactFirstForms {k : ℕ} {φ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ k} :
    φ ∈ compactFirstForms I₁ I₂ M₁ M₂ k ↔
      ∃ K : Set M₁, IsCompact K ∧
        _root_.tsupport (α := (E₁ × E₂) [⋀^Fin k]→L[ℝ] ℝ) φ.1 ⊆ K ×ˢ Set.univ :=
  Iff.rfl

/-- Degree cast preserves `compactFirstForms`. -/
theorem cast_mem_compactFirstForms_iff {a b : ℕ} (h : a = b)
    {φ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ a} :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ q) h φ ∈
        compactFirstForms I₁ I₂ M₁ M₂ b ↔
      φ ∈ compactFirstForms I₁ I₂ M₁ M₂ a := by
  subst h
  rfl

/-- When `M₁` is compact, every smooth form on `M₁ × M₂` lies in `compactFirstForms`. -/
@[simp]
theorem compactFirstForms_eq_top [CompactSpace M₁] (k : ℕ) :
    compactFirstForms I₁ I₂ M₁ M₂ k = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ ⟨Set.univ, isCompact_univ, by simp⟩

end CompactFirst

section CompactFirstComplex

variable {E₁ H₁ E₂ H₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  (I₁ : ModelWithCorners ℝ E₁ H₁)
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₁ 2 M₁] [IsManifold I₂ 2 M₂]

/-- The exterior derivative preserves `compactFirstForms`. -/
theorem mextDerivₗ_mem_compactFirstForms {k : ℕ}
    {φ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ k}
    (hφ : φ ∈ compactFirstForms I₁ I₂ M₁ M₂ k) :
    mextDerivₗ (I₁.prod I₂) k φ ∈ compactFirstForms I₁ I₂ M₁ M₂ (k + 1) := by
  obtain ⟨K, hK, hsub⟩ := hφ
  refine ⟨K, hK, ?_⟩
  rw [mextDerivₗ_apply]
  exact (RoughForm.tsupport_mextDeriv_subset φ.1).trans hsub

namespace compactFirstForms

variable (M₁ M₂) in
/-- The exterior derivative restricted to `compactFirstForms`. -/
def mextDerivₗ (k : ℕ) :
    compactFirstForms I₁ I₂ M₁ M₂ k →ₗ[ℝ] compactFirstForms I₁ I₂ M₁ M₂ (k + 1) :=
  (TauCeti.mextDerivₗ (I₁.prod I₂) (M := M₁ × M₂) (F := ℝ) k).restrict fun _ ↦
    mextDerivₗ_mem_compactFirstForms I₁ I₂

@[simp]
theorem coe_mextDerivₗ (k : ℕ) (φ : compactFirstForms I₁ I₂ M₁ M₂ k) :
    (mextDerivₗ I₁ I₂ M₁ M₂ k φ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ (k + 1)) =
      TauCeti.mextDerivₗ (I₁.prod I₂) k φ := by
  rfl

@[simp]
theorem mextDerivₗ_comp_mextDerivₗ (k : ℕ) :
    (mextDerivₗ I₁ I₂ M₁ M₂ (k + 1)).comp (mextDerivₗ I₁ I₂ M₁ M₂ k) = 0 := by
  ext φ : 1
  apply Subtype.ext
  simp only [LinearMap.comp_apply, coe_mextDerivₗ, LinearMap.zero_apply, Submodule.coe_zero]
  exact LinearMap.congr_fun
    (TauCeti.mextDerivₗ_comp_mextDerivₗ (I₁.prod I₂) (M := M₁ × M₂) (F := ℝ) k) φ.1

end compactFirstForms

variable (M₁ M₂) in
/-- The cochain complex of smooth forms on `M₁ × M₂` compactly supported in `M₁`. -/
def compactFirstDeRhamComplex : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of (fun k ↦ ModuleCat.of ℝ (compactFirstForms I₁ I₂ M₁ M₂ k))
    (fun k ↦ ModuleCat.ofHom (compactFirstForms.mextDerivₗ I₁ I₂ M₁ M₂ k))
    (fun k ↦ ModuleCat.hom_ext (compactFirstForms.mextDerivₗ_comp_mextDerivₗ I₁ I₂ k))

/-- Canonical identification of the degree-`k` object of `compactFirstDeRhamComplex`. -/
def compactFirstDeRhamComplexXIso (k : ℕ) :
    (compactFirstDeRhamComplex I₁ I₂ M₁ M₂).X k ≅
      ModuleCat.of ℝ (compactFirstForms I₁ I₂ M₁ M₂ k) :=
  Iso.refl _

/-- Under the canonical identifications of the objects, the differential of
`compactFirstDeRhamComplex` is the exterior derivative. -/
@[reassoc]
theorem compactFirstDeRhamComplex_d (k : ℕ) :
    (compactFirstDeRhamComplex I₁ I₂ M₁ M₂).d k (k + 1) ≫
        (compactFirstDeRhamComplexXIso I₁ I₂ (M₁ := M₁) (M₂ := M₂) (k + 1)).hom =
      (compactFirstDeRhamComplexXIso I₁ I₂ (M₁ := M₁) (M₂ := M₂) k).hom ≫
        ModuleCat.ofHom (compactFirstForms.mextDerivₗ I₁ I₂ M₁ M₂ k) := by
  dsimp +instances [compactFirstDeRhamComplexXIso, compactFirstDeRhamComplex]
  simp

/-- The differential of `compactFirstDeRhamComplex`, evaluated on an element. -/
theorem compactFirstDeRhamComplex_d_apply (k : ℕ)
    (x : (compactFirstDeRhamComplex I₁ I₂ M₁ M₂).X k) :
    (compactFirstDeRhamComplex I₁ I₂ M₁ M₂).d k (k + 1) x =
      (compactFirstDeRhamComplexXIso I₁ I₂ (k + 1)).inv
        (compactFirstForms.mextDerivₗ I₁ I₂ M₁ M₂ k
          ((compactFirstDeRhamComplexXIso I₁ I₂ k).hom x)) := by
  dsimp +instances [compactFirstDeRhamComplexXIso, compactFirstDeRhamComplex]
  simp
  rfl

/-- Closed forms in `compactFirstForms` are cocycles of `compactFirstDeRhamComplex`. -/
theorem compactFirstDeRhamComplex_d_eq_zero_of_mem_closedForms (k : ℕ)
    {φ : compactFirstForms I₁ I₂ M₁ M₂ k}
    (hφ : φ.1 ∈ closedForms (I₁.prod I₂) (M₁ × M₂) k) :
    (compactFirstDeRhamComplex I₁ I₂ M₁ M₂).d k (k + 1)
      ((compactFirstDeRhamComplexXIso I₁ I₂ k).inv φ) = 0 := by
  rw [compactFirstDeRhamComplex_d_apply, Iso.inv_hom_id_apply]
  have h0 : compactFirstForms.mextDerivₗ I₁ I₂ M₁ M₂ k φ = 0 := by
    apply Subtype.ext
    rw [compactFirstForms.coe_mextDerivₗ, Submodule.coe_zero]
    exact (mem_closedForms_iff_mextDerivₗ_eq_zero (I₁.prod I₂) φ.1).mp hφ
  rw [h0, map_zero]

variable (M₁ M₂) in
/-- The `k`-th vertically compactly supported de Rham cohomology `H^k_{c,1}(M₁ × M₂)`. -/
abbrev compactFirstDeRhamCohomology (k : ℕ) : Type _ :=
  (compactFirstDeRhamComplex I₁ I₂ M₁ M₂).homology k

variable (M₁ M₂) in
/-- Smooth closed forms on `M₁ × M₂` compactly supported in `M₁`. -/
def compactFirstClosedForms (k : ℕ) : Submodule ℝ (SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ k) :=
  compactFirstForms I₁ I₂ M₁ M₂ k ⊓ closedForms (I₁.prod I₂) (M₁ × M₂) k

/-- Membership characterization for `compactFirstClosedForms`: a form lies in
`compactFirstClosedForms` iff it is compactly supported in the first factor and closed. -/
theorem mem_compactFirstClosedForms {k : ℕ} {φ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ k} :
    φ ∈ compactFirstClosedForms I₁ I₂ M₁ M₂ k ↔
      φ ∈ compactFirstForms I₁ I₂ M₁ M₂ k ∧ φ ∈ closedForms (I₁.prod I₂) (M₁ × M₂) k :=
  Iff.rfl

/-- Every closed form compactly supported in the first factor lies in `compactFirstForms`. -/
theorem compactFirstClosedForms_le_compactFirstForms (k : ℕ) :
    compactFirstClosedForms I₁ I₂ M₁ M₂ k ≤ compactFirstForms I₁ I₂ M₁ M₂ k :=
  inf_le_left

/-- Every closed form compactly supported in the first factor is a closed form. -/
theorem compactFirstClosedForms_le_closedForms (k : ℕ) :
    compactFirstClosedForms I₁ I₂ M₁ M₂ k ≤ closedForms (I₁.prod I₂) (M₁ × M₂) k :=
  inf_le_right

variable (M₁ M₂) in
/-- Exterior derivatives of forms in `compactFirstForms`. -/
def exactCompactFirstForms : (k : ℕ) → Submodule ℝ (SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ k)
  | 0 => ⊥
  | k + 1 => (compactFirstForms I₁ I₂ M₁ M₂ k).map (mextDerivₗ (I₁.prod I₂) (F := ℝ) k)

@[simp]
theorem exactCompactFirstForms_zero : exactCompactFirstForms I₁ I₂ M₁ M₂ 0 = ⊥ := by
  rfl

@[simp]
theorem exactCompactFirstForms_succ (k : ℕ) :
    exactCompactFirstForms I₁ I₂ M₁ M₂ (k + 1) =
      (compactFirstForms I₁ I₂ M₁ M₂ k).map (mextDerivₗ (I₁.prod I₂) (F := ℝ) k) := by
  rfl

/-- Degree cast preserves `exactCompactFirstForms`. -/
theorem cast_mem_exactCompactFirstForms_iff {a b : ℕ} (h : a = b)
    {φ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ a} :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ q) h φ ∈
        exactCompactFirstForms I₁ I₂ M₁ M₂ b ↔
      φ ∈ exactCompactFirstForms I₁ I₂ M₁ M₂ a := by
  subst h
  rfl

namespace compactFirstDeRhamCohomology

/-- The cohomology class of a closed form compactly supported in the first factor. -/
def mk (k : ℕ) :
    compactFirstClosedForms I₁ I₂ M₁ M₂ k →ₗ[ℝ] compactFirstDeRhamCohomology I₁ I₂ M₁ M₂ k :=
  (compactFirstDeRhamComplex I₁ I₂ M₁ M₂).moduleCatHomologyClass
    (Z := compactFirstClosedForms I₁ I₂ M₁ M₂ k) (CochainComplex.next ℕ k)
    ((compactFirstDeRhamComplexXIso I₁ I₂ k).inv.hom ∘ₗ Submodule.inclusion
      (compactFirstClosedForms_le_compactFirstForms I₁ I₂ k))
    fun φ ↦ by
      rw [LinearMap.comp_apply]
      exact compactFirstDeRhamComplex_d_eq_zero_of_mem_closedForms I₁ I₂ k
        (compactFirstClosedForms_le_closedForms I₁ I₂ k φ.2)

/-- Express `compactFirstDeRhamCohomology.mk` as `moduleCatHomologyClass`. -/
theorem mk_eq_moduleCatHomologyClass (k : ℕ) :
    mk I₁ I₂ (M₁ := M₁) (M₂ := M₂) k =
      (compactFirstDeRhamComplex I₁ I₂ M₁ M₂).moduleCatHomologyClass
        (Z := compactFirstClosedForms I₁ I₂ M₁ M₂ k) (CochainComplex.next ℕ k)
        ((compactFirstDeRhamComplexXIso I₁ I₂ k).inv.hom ∘ₗ Submodule.inclusion
          (compactFirstClosedForms_le_compactFirstForms I₁ I₂ k))
        fun φ ↦ by
          rw [LinearMap.comp_apply]
          exact compactFirstDeRhamComplex_d_eq_zero_of_mem_closedForms I₁ I₂ k
            (compactFirstClosedForms_le_closedForms I₁ I₂ k φ.2) := by
  rfl

/-- Every class in `H^k_{c,1}(M₁ × M₂)` is represented by a closed form in `compactFirstForms`. -/
theorem mk_surjective (k : ℕ) :
    Function.Surjective (mk I₁ I₂ (M₁ := M₁) (M₂ := M₂) k) := by
  rw [mk]
  refine (compactFirstDeRhamComplex I₁ I₂ M₁ M₂).moduleCatHomologyClass_surjective _ _ _
    fun x hx ↦ ?_
  rw [compactFirstDeRhamComplex_d_apply] at hx
  have hφ := (LinearEquiv.map_eq_zero_iff
    (compactFirstDeRhamComplexXIso I₁ I₂ (M₁ := M₁) (M₂ := M₂) (k + 1)).toLinearEquiv.symm).mp hx
  refine ⟨⟨((compactFirstDeRhamComplexXIso I₁ I₂ k).hom x).1,
    ((compactFirstDeRhamComplexXIso I₁ I₂ k).hom x).2,
    (mem_closedForms_iff_mextDerivₗ_eq_zero (I₁.prod I₂) _).mpr (congrArg Subtype.val hφ)⟩, ?_⟩
  exact (compactFirstDeRhamComplexXIso I₁ I₂ k).hom_inv_id_apply x

@[simp]
theorem mk_eq_zero_iff (k : ℕ) (φ : compactFirstClosedForms I₁ I₂ M₁ M₂ k) :
    mk I₁ I₂ k φ = 0 ↔ φ.1 ∈ exactCompactFirstForms I₁ I₂ M₁ M₂ k := by
  cases k with
  | zero =>
    rw [mk, (compactFirstDeRhamComplex I₁ I₂ M₁ M₂).moduleCatHomologyClass_eq_zero_iff _ _ _
        CochainComplex.prev_nat_zero, exactCompactFirstForms_zero, Submodule.mem_bot,
      (compactFirstDeRhamComplex I₁ I₂ M₁ M₂).shape 0 0 (by simp)]
    exact ⟨fun ⟨_, h⟩ ↦ congrArg Subtype.val h.symm, fun h ↦ ⟨0, Subtype.ext h.symm⟩⟩
  | succ k =>
    rw [mk, (compactFirstDeRhamComplex I₁ I₂ M₁ M₂).moduleCatHomologyClass_eq_zero_iff _ _ _
        (CochainComplex.prev_nat_succ k), exactCompactFirstForms_succ, Submodule.mem_map]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨_, ((compactFirstDeRhamComplexXIso I₁ I₂ k).hom y).2, ?_⟩,
      fun ⟨ψ, hψ, hψφ⟩ ↦ ⟨(compactFirstDeRhamComplexXIso I₁ I₂ k).inv ⟨ψ, hψ⟩, ?_⟩⟩
    · rw [compactFirstDeRhamComplex_d_apply] at hy
      exact congrArg Subtype.val (LinearEquiv.injective
        (compactFirstDeRhamComplexXIso I₁ I₂ (M₁ := M₁) (M₂ := M₂)
          (k + 1)).toLinearEquiv.symm hy)
    · rw [compactFirstDeRhamComplex_d_apply]
      exact congrArg (compactFirstDeRhamComplexXIso I₁ I₂ (k + 1)).inv.hom (Subtype.ext hψφ)

/-- Two closed forms compactly supported in the first factor represent the same cohomology class
iff their difference is exact in `compactFirstForms`. -/
theorem mk_eq_mk_iff (k : ℕ) (φ ψ : compactFirstClosedForms I₁ I₂ M₁ M₂ k) :
    mk I₁ I₂ k φ = mk I₁ I₂ k ψ ↔ φ.1 - ψ.1 ∈ exactCompactFirstForms I₁ I₂ M₁ M₂ k := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, Submodule.coe_sub]

/-- When `M₁` is empty, `H^k_{c,1}(M₁ × M₂)` is trivial. -/
theorem subsingleton_of_isEmpty [IsEmpty M₁] (k : ℕ) :
    Subsingleton (compactFirstDeRhamCohomology I₁ I₂ M₁ M₂ k) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := mk_surjective I₁ I₂ k c
  have hφ : φ = 0 := Subtype.ext (Subtype.ext (funext fun p ↦ IsEmpty.elim ‹IsEmpty M₁› p.1))
  rw [hφ, map_zero]

/-- Reindex the cohomology degree along an equality `a = b`. -/
def castDegree {a b : ℕ} (h : a = b) :
    compactFirstDeRhamCohomology I₁ I₂ M₁ M₂ a ≃ₗ[ℝ]
      compactFirstDeRhamCohomology I₁ I₂ M₁ M₂ b :=
  LinearEquiv.cast (R := ℝ)
    (M := fun q : ℕ ↦ compactFirstDeRhamCohomology I₁ I₂ M₁ M₂ q) h

@[simp]
theorem castDegree_mk {a b : ℕ} (h : a = b) (φ : compactFirstClosedForms I₁ I₂ M₁ M₂ a) :
    castDegree I₁ I₂ h (mk I₁ I₂ a φ) =
      mk I₁ I₂ b ⟨LinearEquiv.cast (R := ℝ)
        (M := fun q : ℕ ↦ SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ q) h φ.1,
        by subst h; exact φ.2⟩ := by
  subst h
  rfl

end compactFirstDeRhamCohomology

end CompactFirstComplex

/-! ### Pullbacks, graphs, and exterior wedge products -/

section Functoriality

variable {E₁ H₁ E₂ H₂ E₁' H₁' E₂' H₂' : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂}
  [NormedAddCommGroup E₁'] [NormedSpace ℝ E₁'] [TopologicalSpace H₁']
  {I₁' : ModelWithCorners ℝ E₁' H₁'}
  [NormedAddCommGroup E₂'] [NormedSpace ℝ E₂'] [TopologicalSpace H₂']
  {I₂' : ModelWithCorners ℝ E₂' H₂'}
  {M₁ M₂ M₁' M₂' : Type*}
  [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [TopologicalSpace M₁'] [ChartedSpace H₁' M₁'] [IsManifold I₁' 2 M₁']
  [TopologicalSpace M₂'] [ChartedSpace H₂' M₂'] [IsManifold I₂' 2 M₂']

/-- Pullback of a closed form along a smooth map is closed. -/
theorem mpullback_mem_closedForms {E H M E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M']
    {f : M → M'} (hf : ContMDiff I I' ∞ f) {k : ℕ}
    {φ : SmoothForm I' M' ℝ k} (hφ : φ ∈ closedForms I' M' k) :
    SmoothForm.mpullback f hf φ ∈ closedForms I M k := by
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_mpullback,
    (mem_closedForms_iff_mextDerivₗ_eq_zero I' φ).mp hφ, map_zero]

/-- Pullback along `Prod.map f g` (with `f` proper) preserves `compactFirstForms`. -/
theorem mpullback_prodMap_mem_compactFirstForms {f : M₁ → M₁'} {g : M₂ → M₂'}
    (hf : ContMDiff I₁ I₁' ∞ f) (hg : ContMDiff I₂ I₂' ∞ g) (hfp : IsProperMap f) {k : ℕ}
    {φ : SmoothForm (I₁'.prod I₂') (M₁' × M₂') ℝ k}
    (hφ : φ ∈ compactFirstForms I₁' I₂' M₁' M₂' k) :
    SmoothForm.mpullback (Prod.map f g) (hf.prodMap hg) φ ∈
      compactFirstForms I₁ I₂ M₁ M₂ k := by
  obtain ⟨K, hK, hsub⟩ := hφ
  refine ⟨f ⁻¹' K, hfp.isCompact_preimage hK, ?_⟩
  rw [SmoothForm.coe_mpullback]
  refine (RoughForm.tsupport_mpullback_subset_preimage (hf.continuous.prodMap hg.continuous)
    φ.1).trans ?_
  intro ⟨x, y⟩ hxy
  exact ⟨(hsub hxy).1, trivial⟩

/-- Pullback along `Prod.map f g` on `compactFirstClosedForms`. -/
def compactFirstClosedForms.mpullbackProd {f : M₁ → M₁'} {g : M₂ → M₂'}
    (hf : ContMDiff I₁ I₁' ∞ f) (hg : ContMDiff I₂ I₂' ∞ g) (hfp : IsProperMap f) (k : ℕ) :
    compactFirstClosedForms I₁' I₂' M₁' M₂' k →ₗ[ℝ] compactFirstClosedForms I₁ I₂ M₁ M₂ k :=
  LinearMap.codRestrict _
    ((SmoothForm.mpullback (I := I₁.prod I₂) (I' := I₁'.prod I₂') (Prod.map f g)
      (hf.prodMap hg)).comp (compactFirstClosedForms I₁' I₂' M₁' M₂' k).subtype)
    fun φ ↦ ⟨mpullback_prodMap_mem_compactFirstForms hf hg hfp φ.2.1,
      mpullback_mem_closedForms (hf.prodMap hg) φ.2.2⟩

/-- Underlying smooth form of `compactFirstClosedForms.mpullbackProd`. -/
@[simp]
theorem compactFirstClosedForms.coe_mpullbackProd {f : M₁ → M₁'} {g : M₂ → M₂'}
    (hf : ContMDiff I₁ I₁' ∞ f) (hg : ContMDiff I₂ I₂' ∞ g) (hfp : IsProperMap f) (k : ℕ)
    (φ : compactFirstClosedForms I₁' I₂' M₁' M₂' k) :
    (mpullbackProd hf hg hfp k φ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ k) =
      SmoothForm.mpullback (Prod.map f g) (hf.prodMap hg) φ.1 := by
  rfl

/-- Pullback on `H^k_{c,1}` induced by `Prod.map f g` with `f` smooth proper and `g` smooth. -/
def compactFirstDeRhamCohomology.mapProd {f : M₁ → M₁'} {g : M₂ → M₂'}
    (hf : ContMDiff I₁ I₁' ∞ f) (hg : ContMDiff I₂ I₂' ∞ g) (hfp : IsProperMap f) (k : ℕ) :
    compactFirstDeRhamCohomology I₁' I₂' M₁' M₂' k →ₗ[ℝ]
      compactFirstDeRhamCohomology I₁ I₂ M₁ M₂ k :=
  LinearMap.liftOfSurjective (f := compactFirstDeRhamCohomology.mk I₁' I₂' k)
    (compactFirstDeRhamCohomology.mk_surjective I₁' I₂' k)
    ⟨(compactFirstDeRhamCohomology.mk I₁ I₂ k).comp
      (compactFirstClosedForms.mpullbackProd hf hg hfp k), by
      intro φ hφ
      rw [LinearMap.mem_ker] at hφ ⊢
      rw [LinearMap.comp_apply]
      rw [compactFirstDeRhamCohomology.mk_eq_zero_iff] at hφ ⊢
      cases k with
      | zero =>
        rw [exactCompactFirstForms_zero, Submodule.mem_bot] at hφ ⊢
        change SmoothForm.mpullback (Prod.map f g) (hf.prodMap hg) φ.1 = 0
        rw [hφ, map_zero]
      | succ k =>
        rw [exactCompactFirstForms_succ, Submodule.mem_map] at hφ ⊢
        obtain ⟨ψ, hψ, hψφ⟩ := hφ
        refine ⟨SmoothForm.mpullback (Prod.map f g) (hf.prodMap hg) ψ,
          mpullback_prodMap_mem_compactFirstForms hf hg hfp hψ, ?_⟩
        change mextDerivₗ (I₁.prod I₂) k
            (SmoothForm.mpullback (Prod.map f g) (hf.prodMap hg) ψ) =
          SmoothForm.mpullback (Prod.map f g) (hf.prodMap hg) φ.1
        rw [SmoothForm.mextDerivₗ_mpullback, hψφ]⟩

@[simp]
theorem compactFirstDeRhamCohomology.mapProd_mk {f : M₁ → M₁'} {g : M₂ → M₂'}
    (hf : ContMDiff I₁ I₁' ∞ f) (hg : ContMDiff I₂ I₂' ∞ g) (hfp : IsProperMap f) (k : ℕ)
    (φ : compactFirstClosedForms I₁' I₂' M₁' M₂' k) :
    compactFirstDeRhamCohomology.mapProd hf hg hfp k
        (compactFirstDeRhamCohomology.mk I₁' I₂' k φ) =
      compactFirstDeRhamCohomology.mk I₁ I₂ k
        (compactFirstClosedForms.mpullbackProd hf hg hfp k φ) := by
  rw [compactFirstDeRhamCohomology.mapProd, LinearMap.equivOfSurjective_apply]
  rfl

/-- Pullback along a diffeomorphism `Φ : M₁ ≃ₘ M₁'` in the first factor induces an equivalence
`H^k_{c,1}(M₁' × M₂) ≃ₗ H^k_{c,1}(M₁ × M₂)`. -/
def compactFirstDeRhamCohomology.equivOfDiffeomorphLeft (Φ : M₁ ≃ₘ⟮I₁, I₁'⟯ M₁') (k : ℕ) :
    compactFirstDeRhamCohomology I₁' I₂ M₁' M₂ k ≃ₗ[ℝ]
      compactFirstDeRhamCohomology I₁ I₂ M₁ M₂ k :=
  LinearEquiv.ofLinearMap
    (mapProd Φ.contMDiff contMDiff_id (show IsProperMap (Φ : M₁ → M₁') from
      Φ.toHomeomorph.isProperMap) k)
    (mapProd Φ.symm.contMDiff contMDiff_id (show IsProperMap (Φ.symm : M₁' → M₁) from
      Φ.symm.toHomeomorph.isProperMap) k)
    (by
      ext c
      obtain ⟨φ, rfl⟩ := mk_surjective I₁ I₂ k c
      rw [LinearMap.comp_apply, LinearMap.id_apply, mapProd_mk, mapProd_mk]
      congr 1
      apply Subtype.ext
      change SmoothForm.mpullback (Prod.map Φ id) _
        (SmoothForm.mpullback (Prod.map Φ.symm id) _ φ.1) = φ.1
      rw [SmoothForm.mpullback_mpullback]
      have hid : Prod.map Φ.symm (id : M₂ → M₂) ∘ Prod.map Φ id = id := by
        ext ⟨x, y⟩ <;> simp
      simp [hid])
    (by
      ext c
      obtain ⟨φ, rfl⟩ := mk_surjective I₁' I₂ k c
      rw [LinearMap.comp_apply, LinearMap.id_apply, mapProd_mk, mapProd_mk]
      congr 1
      apply Subtype.ext
      change SmoothForm.mpullback (Prod.map Φ.symm id) _
        (SmoothForm.mpullback (Prod.map Φ id) _ φ.1) = φ.1
      rw [SmoothForm.mpullback_mpullback]
      have hid : Prod.map Φ (id : M₂ → M₂) ∘ Prod.map Φ.symm id = id := by
        ext ⟨x, y⟩ <;> simp
      simp [hid])

@[simp]
theorem compactFirstDeRhamCohomology.equivOfDiffeomorphLeft_apply
    (Φ : M₁ ≃ₘ⟮I₁, I₁'⟯ M₁') (k : ℕ) (c : compactFirstDeRhamCohomology I₁' I₂ M₁' M₂ k) :
    equivOfDiffeomorphLeft Φ k c =
      mapProd Φ.contMDiff contMDiff_id (show IsProperMap (Φ : M₁ → M₁') from
        Φ.toHomeomorph.isProperMap) k c := by
  rfl

/-- Pullback along a graph `x ↦ (x, g x)` carries `compactFirstForms` into
`compactlySupportedForms`. -/
theorem mpullback_graph_mem_compactlySupportedForms {g : M₁ → M₂}
    (hg : ContMDiff I₁ I₂ ∞ g) {k : ℕ} {φ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ k}
    (hφ : φ ∈ compactFirstForms I₁ I₂ M₁ M₂ k) :
    SmoothForm.mpullback (fun x ↦ (x, g x)) (contMDiff_id.prodMk hg) φ ∈
      compactlySupportedForms I₁ M₁ k := by
  obtain ⟨K, hK, hsub⟩ := hφ
  rw [mem_compactlySupportedForms, SmoothForm.coe_mpullback]
  refine hK.of_isClosed_subset (_root_.isClosed_tsupport (α := E₁ [⋀^Fin k]→L[ℝ] ℝ) _) ?_
  refine (RoughForm.tsupport_mpullback_subset_preimage (continuous_id.prodMk hg.continuous)
    φ.1).trans ?_
  intro x hx
  exact (hsub hx).1

/-- Pullback along a graph `x ↦ (x, g x)` on cohomology:
`H^k_{c,1}(M₁ × M₂) →ₗ H^k_c(M₁)`. -/
def compactFirstDeRhamCohomology.pullbackGraph {g : M₁ → M₂}
    (hg : ContMDiff I₁ I₂ ∞ g) (k : ℕ) :
    compactFirstDeRhamCohomology I₁ I₂ M₁ M₂ k →ₗ[ℝ]
      compactlySupportedDeRhamCohomology I₁ M₁ k :=
  LinearMap.liftOfSurjective (f := compactFirstDeRhamCohomology.mk I₁ I₂ k)
    (compactFirstDeRhamCohomology.mk_surjective I₁ I₂ k)
    ⟨(compactlySupportedDeRhamCohomology.mk I₁ k).comp
      (LinearMap.codRestrict _
        ((SmoothForm.mpullback (I := I₁) (I' := I₁.prod I₂) (fun x ↦ (x, g x))
          (contMDiff_id.prodMk hg)).comp (compactFirstClosedForms I₁ I₂ M₁ M₂ k).subtype)
        fun φ ↦ (mem_compactlySupportedClosedForms I₁).mpr
          ⟨mpullback_graph_mem_compactlySupportedForms hg
              ((mem_compactFirstClosedForms I₁ I₂).mp φ.2).1,
            mpullback_mem_closedForms (contMDiff_id.prodMk hg)
              ((mem_compactFirstClosedForms I₁ I₂).mp φ.2).2⟩), by
      intro φ hφ
      rw [LinearMap.mem_ker] at hφ ⊢
      rw [LinearMap.comp_apply, compactlySupportedDeRhamCohomology.mk_eq_zero_iff]
      rw [compactFirstDeRhamCohomology.mk_eq_zero_iff] at hφ
      cases k with
      | zero =>
        rw [exactCompactFirstForms_zero, Submodule.mem_bot] at hφ
        rw [exactCompactlySupportedForms_zero, Submodule.mem_bot]
        change SmoothForm.mpullback (fun x ↦ (x, g x)) (contMDiff_id.prodMk hg) φ.1 = 0
        rw [hφ, map_zero]
      | succ k =>
        rw [exactCompactFirstForms_succ, Submodule.mem_map] at hφ
        rw [exactCompactlySupportedForms_succ, Submodule.mem_map]
        obtain ⟨ψ, hψ, hψφ⟩ := hφ
        refine ⟨SmoothForm.mpullback (fun x ↦ (x, g x)) (contMDiff_id.prodMk hg) ψ,
          mpullback_graph_mem_compactlySupportedForms hg hψ, ?_⟩
        change mextDerivₗ I₁ k
            (SmoothForm.mpullback (fun x ↦ (x, g x)) (contMDiff_id.prodMk hg) ψ) =
          SmoothForm.mpullback (fun x ↦ (x, g x)) (contMDiff_id.prodMk hg) φ.1
        rw [SmoothForm.mextDerivₗ_mpullback, hψφ]⟩

@[simp]
theorem compactFirstDeRhamCohomology.pullbackGraph_mk {g : M₁ → M₂}
    (hg : ContMDiff I₁ I₂ ∞ g) (k : ℕ) (φ : compactFirstClosedForms I₁ I₂ M₁ M₂ k) :
    compactFirstDeRhamCohomology.pullbackGraph hg k
        (compactFirstDeRhamCohomology.mk I₁ I₂ k φ) =
      compactlySupportedDeRhamCohomology.mk I₁ k
        ⟨SmoothForm.mpullback (fun x ↦ (x, g x)) (contMDiff_id.prodMk hg) φ.1,
          (mem_compactlySupportedClosedForms I₁).mpr
            ⟨mpullback_graph_mem_compactlySupportedForms hg
                ((mem_compactFirstClosedForms I₁ I₂).mp φ.2).1,
              mpullback_mem_closedForms (contMDiff_id.prodMk hg)
                ((mem_compactFirstClosedForms I₁ I₂).mp φ.2).2⟩⟩ := by
  rw [compactFirstDeRhamCohomology.pullbackGraph, LinearMap.equivOfSurjective_apply]
  rfl

/-- Exterior wedge of a smooth `p`-form on `M₁` and a smooth `q`-form on `M₂`:
`π₁^* α ∧ π₂^* β` on `M₁ × M₂`. -/
def SmoothForm.extWedge {p q : ℕ}
    (α : SmoothForm I₁ M₁ ℝ p) (β : SmoothForm I₂ M₂ ℝ q) :
    SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ (p + q) :=
  SmoothForm.wedge
    (SmoothForm.mpullback (I := I₁.prod I₂) (I' := I₁) Prod.fst contMDiff_fst α)
    (SmoothForm.mpullback (I := I₁.prod I₂) (I' := I₂) Prod.snd contMDiff_snd β)

/-- Definition lemma for `SmoothForm.extWedge`. -/
theorem SmoothForm.extWedge_def {p q : ℕ}
    (α : SmoothForm I₁ M₁ ℝ p) (β : SmoothForm I₂ M₂ ℝ q) :
    SmoothForm.extWedge α β =
      SmoothForm.wedge
        (SmoothForm.mpullback (I := I₁.prod I₂) (I' := I₁) Prod.fst contMDiff_fst α)
        (SmoothForm.mpullback (I := I₁.prod I₂) (I' := I₂) Prod.snd contMDiff_snd β) :=
  by rfl

/-- If `α` is compactly supported on `M₁`, then `α × β = π₁^* α ∧ π₂^* β` is compactly
supported in the first factor of `M₁ × M₂`. -/
theorem SmoothForm.extWedge_mem_compactFirstForms {p q : ℕ}
    {α : SmoothForm I₁ M₁ ℝ p} (hα : α ∈ compactlySupportedForms I₁ M₁ p)
    (β : SmoothForm I₂ M₂ ℝ q) :
    SmoothForm.extWedge α β ∈ compactFirstForms I₁ I₂ M₁ M₂ (p + q) := by
  refine ⟨_root_.tsupport (α := E₁ [⋀^Fin p]→L[ℝ] ℝ) α.1,
    (mem_compactlySupportedForms I₁).mp hα, ?_⟩
  rw [SmoothForm.extWedge, SmoothForm.coe_wedge, RoughForm.wedge_def]
  refine (RoughForm.tsupport_wedgeWith_subset_left _ _ _).trans ?_
  rw [SmoothForm.coe_mpullback]
  refine (RoughForm.tsupport_mpullback_subset_preimage continuous_fst α.1).trans ?_
  intro ⟨x, y⟩ hx
  exact ⟨hx, trivial⟩

/-- Exterior wedge of two closed smooth forms is closed. -/
theorem SmoothForm.extWedge_mem_closedForms {p q : ℕ}
    {α : SmoothForm I₁ M₁ ℝ p} (hα : α ∈ closedForms I₁ M₁ p)
    {β : SmoothForm I₂ M₂ ℝ q} (hβ : β ∈ closedForms I₂ M₂ q) :
    SmoothForm.extWedge α β ∈ closedForms (I₁.prod I₂) (M₁ × M₂) (p + q) :=
  SmoothForm.wedge_mem_closedForms
    (mpullback_mem_closedForms contMDiff_fst hα)
    (mpullback_mem_closedForms contMDiff_snd hβ)

private theorem SmoothForm.extWedge_mem_exactCompactFirstForms_of_left_mem {p q : ℕ}
    {α : SmoothForm I₁ M₁ ℝ p} (hα : α ∈ exactCompactlySupportedForms I₁ M₁ p)
    {β : SmoothForm I₂ M₂ ℝ q} (hβ : β ∈ closedForms I₂ M₂ q) :
    SmoothForm.extWedge α β ∈ exactCompactFirstForms I₁ I₂ M₁ M₂ (p + q) := by
  cases p with
  | zero =>
    rw [exactCompactlySupportedForms_zero, Submodule.mem_bot] at hα
    subst hα
    simp only [SmoothForm.extWedge, map_zero, LinearMap.zero_apply, zero_mem]
  | succ p =>
    rw [exactCompactlySupportedForms_succ, Submodule.mem_map] at hα
    obtain ⟨η, hη, rfl⟩ := hα
    have hη_cf : SmoothForm.extWedge η β ∈ compactFirstForms I₁ I₂ M₁ M₂ (p + q) :=
      SmoothForm.extWedge_mem_compactFirstForms hη β
    have hcast_eq : p + 1 + q = (p + q) + 1 := by omega
    have hd : mextDerivₗ (I₁.prod I₂) (p + q) (SmoothForm.extWedge η β) =
        LinearEquiv.cast (R := ℝ)
          (M := fun r ↦ SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ r) hcast_eq
          (SmoothForm.extWedge (mextDerivₗ I₁ p η) β) := by
      rw [SmoothForm.extWedge, SmoothForm.mextDerivₗ_wedge]
      have hdβ : mextDerivₗ (I₁.prod I₂) q
          (SmoothForm.mpullback (I := I₁.prod I₂) (I' := I₂) (Prod.snd : M₁ × M₂ → M₂)
            contMDiff_snd β) = 0 := by
        rw [SmoothForm.mextDerivₗ_mpullback,
          (mem_closedForms_iff_mextDerivₗ_eq_zero I₂ β).mp hβ, map_zero]
      rw [hdβ, map_zero, map_zero, smul_zero, add_zero, SmoothForm.mextDerivₗ_mpullback]
      rfl
    rw [← cast_mem_exactCompactFirstForms_iff I₁ I₂ hcast_eq, ← hd, exactCompactFirstForms_succ]
    exact Submodule.mem_map_of_mem hη_cf

private theorem SmoothForm.extWedge_mem_exactCompactFirstForms_of_right_mem {p q : ℕ}
    {α : SmoothForm I₁ M₁ ℝ p} (hα : α ∈ compactlySupportedClosedForms I₁ M₁ p)
    {β : SmoothForm I₂ M₂ ℝ q} (hβ : β ∈ exactForms I₂ M₂ q) :
    SmoothForm.extWedge α β ∈ exactCompactFirstForms I₁ I₂ M₁ M₂ (p + q) := by
  have hα' := (mem_compactlySupportedClosedForms I₁).mp hα
  cases q with
  | zero =>
    rw [exactForms_zero, Submodule.mem_bot] at hβ
    subst hβ
    simp only [SmoothForm.extWedge, map_zero, zero_mem]
  | succ q =>
    rw [exactForms_succ, LinearMap.mem_range] at hβ
    obtain ⟨η, rfl⟩ := hβ
    have hη_cf : (-1 : ℝ) ^ p • SmoothForm.extWedge α η ∈
        compactFirstForms I₁ I₂ M₁ M₂ (p + q) :=
      Submodule.smul_mem _ _ (SmoothForm.extWedge_mem_compactFirstForms hα'.1 η)
    have hd : mextDerivₗ (I₁.prod I₂) (p + q) ((-1 : ℝ) ^ p • SmoothForm.extWedge α η) =
        SmoothForm.extWedge α (mextDerivₗ I₂ q η) := by
      rw [map_smul, SmoothForm.extWedge, SmoothForm.mextDerivₗ_wedge]
      have hdα : mextDerivₗ (I₁.prod I₂) p
          (SmoothForm.mpullback (I := I₁.prod I₂) (I' := I₁) (Prod.fst : M₁ × M₂ → M₁)
            contMDiff_fst α) = 0 := by
        rw [SmoothForm.mextDerivₗ_mpullback,
          (mem_closedForms_iff_mextDerivₗ_eq_zero I₁ α).mp hα'.2, map_zero]
      rw [hdα, LinearMap.map_zero₂, map_zero, zero_add, smul_smul, ← mul_pow]
      norm_num
      rw [SmoothForm.mextDerivₗ_mpullback]
      rfl
    change SmoothForm.extWedge α (mextDerivₗ I₂ q η) ∈
      exactCompactFirstForms I₁ I₂ M₁ M₂ ((p + q) + 1)
    rw [exactCompactFirstForms_succ]
    exact ⟨(-1 : ℝ) ^ p • SmoothForm.extWedge α η, hη_cf, hd⟩

private def compactFirstDeRhamCohomology.extWedgeClass (p q : ℕ) :
    compactlySupportedClosedForms I₁ M₁ p →ₗ[ℝ]
      closedForms I₂ M₂ q →ₗ[ℝ]
        compactFirstDeRhamCohomology I₁ I₂ M₁ M₂ (p + q) :=
  LinearMap.mk₂ ℝ
    (fun α β ↦ compactFirstDeRhamCohomology.mk I₁ I₂ (p + q)
      ⟨SmoothForm.extWedge α.1 β.1,
        (mem_compactFirstClosedForms I₁ I₂).mpr
          ⟨SmoothForm.extWedge_mem_compactFirstForms
              ((mem_compactlySupportedClosedForms I₁).mp α.2).1 β.1,
            SmoothForm.wedge_mem_closedForms
              (mpullback_mem_closedForms contMDiff_fst
                ((mem_compactlySupportedClosedForms I₁).mp α.2).2)
              (mpullback_mem_closedForms contMDiff_snd β.2)⟩⟩)
    (fun α₁ α₂ β ↦ by
      rw [← map_add]
      congr 1
      apply Subtype.ext
      change SmoothForm.extWedge (α₁.1 + α₂.1) β.1 =
        SmoothForm.extWedge α₁.1 β.1 + SmoothForm.extWedge α₂.1 β.1
      rw [SmoothForm.extWedge, SmoothForm.extWedge, SmoothForm.extWedge, map_add, map_add,
        LinearMap.add_apply])
    (fun r α β ↦ by
      rw [← map_smul]
      congr 1
      apply Subtype.ext
      change SmoothForm.extWedge (r • α.1) β.1 = r • SmoothForm.extWedge α.1 β.1
      rw [SmoothForm.extWedge, SmoothForm.extWedge, map_smul, map_smul, LinearMap.smul_apply])
    (fun α β₁ β₂ ↦ by
      rw [← map_add]
      congr 1
      apply Subtype.ext
      change SmoothForm.extWedge α.1 (β₁.1 + β₂.1) =
        SmoothForm.extWedge α.1 β₁.1 + SmoothForm.extWedge α.1 β₂.1
      rw [SmoothForm.extWedge, SmoothForm.extWedge, SmoothForm.extWedge, map_add, map_add])
    (fun r α β ↦ by
      rw [← map_smul]
      congr 1
      apply Subtype.ext
      change SmoothForm.extWedge α.1 (r • β.1) = r • SmoothForm.extWedge α.1 β.1
      rw [SmoothForm.extWedge, SmoothForm.extWedge, map_smul, map_smul])

private theorem compactFirstDeRhamCohomology.extWedgeClass_apply {p q : ℕ}
    (α : compactlySupportedClosedForms I₁ M₁ p) (β : closedForms I₂ M₂ q) :
    compactFirstDeRhamCohomology.extWedgeClass (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) p q
        α β =
      compactFirstDeRhamCohomology.mk I₁ I₂ (p + q)
        ⟨SmoothForm.extWedge α.1 β.1,
          (mem_compactFirstClosedForms I₁ I₂).mpr
            ⟨SmoothForm.extWedge_mem_compactFirstForms
                ((mem_compactlySupportedClosedForms I₁).mp α.2).1 β.1,
              SmoothForm.wedge_mem_closedForms
                (mpullback_mem_closedForms contMDiff_fst
                  ((mem_compactlySupportedClosedForms I₁).mp α.2).2)
                (mpullback_mem_closedForms contMDiff_snd β.2)⟩⟩ :=
  LinearMap.mk₂_apply ℝ _ α β

private theorem compactFirstDeRhamCohomology.ker_mk_le_ker_extWedgeClass_flip (p q : ℕ) :
    LinearMap.ker (deRhamCohomology.mk I₂ (M := M₂) q) ≤
      LinearMap.ker (compactFirstDeRhamCohomology.extWedgeClass (I₁ := I₁) (I₂ := I₂)
        (M₁ := M₁) (M₂ := M₂) p q).flip := by
  intro β hβ
  rw [LinearMap.mem_ker, deRhamCohomology.mk_eq_zero_iff] at hβ
  rw [LinearMap.mem_ker]
  ext α
  rw [LinearMap.flip_apply, extWedgeClass_apply, LinearMap.zero_apply,
    compactFirstDeRhamCohomology.mk_eq_zero_iff]
  exact SmoothForm.extWedge_mem_exactCompactFirstForms_of_right_mem α.2 hβ

private def compactFirstDeRhamCohomology.extWedgeClassRight (p q : ℕ) :
    deRhamCohomology I₂ M₂ q →ₗ[ℝ]
      compactlySupportedClosedForms I₁ M₁ p →ₗ[ℝ]
        compactFirstDeRhamCohomology I₁ I₂ M₁ M₂ (p + q) :=
  LinearMap.liftOfSurjective (R := ℝ) (M := closedForms I₂ M₂ q)
    (M₂ := deRhamCohomology I₂ M₂ q)
    (M₃ := compactlySupportedClosedForms I₁ M₁ p →ₗ[ℝ]
      compactFirstDeRhamCohomology I₁ I₂ M₁ M₂ (p + q))
    (f := deRhamCohomology.mk I₂ (M := M₂) q)
    (deRhamCohomology.mk_surjective I₂ q)
    ⟨(extWedgeClass (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) p q).flip,
      ker_mk_le_ker_extWedgeClass_flip (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) p q⟩

private theorem compactFirstDeRhamCohomology.extWedgeClassRight_mk {p q : ℕ}
    (α : compactlySupportedClosedForms I₁ M₁ p) (β : closedForms I₂ M₂ q) :
    compactFirstDeRhamCohomology.extWedgeClassRight (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
        p q (deRhamCohomology.mk I₂ q β) α =
      compactFirstDeRhamCohomology.extWedgeClass (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂)
        p q α β := by
  rw [extWedgeClassRight, LinearMap.equivOfSurjective_apply, LinearMap.flip_apply]

private theorem compactFirstDeRhamCohomology.ker_mk_le_ker_extWedgeClassRight_flip (p q : ℕ) :
    LinearMap.ker (compactlySupportedDeRhamCohomology.mk I₁ (M := M₁) p) ≤
      LinearMap.ker
        (compactFirstDeRhamCohomology.extWedgeClassRight (I₁ := I₁) (I₂ := I₂)
          (M₁ := M₁) (M₂ := M₂) p q).flip := by
  intro α hα
  rw [LinearMap.mem_ker, compactlySupportedDeRhamCohomology.mk_eq_zero_iff] at hα
  rw [LinearMap.mem_ker]
  ext d
  obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective I₂ q d
  rw [LinearMap.flip_apply, extWedgeClassRight_mk, extWedgeClass_apply, LinearMap.zero_apply,
    compactFirstDeRhamCohomology.mk_eq_zero_iff]
  exact SmoothForm.extWedge_mem_exactCompactFirstForms_of_left_mem hα β.2

/-- Exterior wedge product on cohomology:
`H^p_c(M₁) →ₗ H^q_dR(M₂) →ₗ H^{p+q}_{c,1}(M₁ × M₂)`. -/
def compactFirstDeRhamCohomology.extWedge (p q : ℕ) :
    compactlySupportedDeRhamCohomology I₁ M₁ p →ₗ[ℝ]
      deRhamCohomology I₂ M₂ q →ₗ[ℝ]
        compactFirstDeRhamCohomology I₁ I₂ M₁ M₂ (p + q) :=
  LinearMap.liftOfSurjective (R := ℝ) (M := compactlySupportedClosedForms I₁ M₁ p)
    (M₂ := compactlySupportedDeRhamCohomology I₁ M₁ p)
    (M₃ := deRhamCohomology I₂ M₂ q →ₗ[ℝ] compactFirstDeRhamCohomology I₁ I₂ M₁ M₂ (p + q))
    (f := compactlySupportedDeRhamCohomology.mk I₁ (M := M₁) p)
    (compactlySupportedDeRhamCohomology.mk_surjective I₁ p)
    ⟨(extWedgeClassRight (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) p q).flip,
      ker_mk_le_ker_extWedgeClassRight_flip (I₁ := I₁) (I₂ := I₂) (M₁ := M₁) (M₂ := M₂) p q⟩

@[simp]
theorem compactFirstDeRhamCohomology.extWedge_mk {p q : ℕ}
    (α : compactlySupportedClosedForms I₁ M₁ p) (β : closedForms I₂ M₂ q) :
    compactFirstDeRhamCohomology.extWedge p q
        (compactlySupportedDeRhamCohomology.mk I₁ p α) (deRhamCohomology.mk I₂ q β) =
      compactFirstDeRhamCohomology.mk I₁ I₂ (p + q)
        ⟨SmoothForm.extWedge α.1 β.1,
          (mem_compactFirstClosedForms I₁ I₂).mpr
            ⟨SmoothForm.extWedge_mem_compactFirstForms
                ((mem_compactlySupportedClosedForms I₁).mp α.2).1 β.1,
              SmoothForm.extWedge_mem_closedForms
                ((mem_compactlySupportedClosedForms I₁).mp α.2).2 β.2⟩⟩ := by
  rw [compactFirstDeRhamCohomology.extWedge, LinearMap.equivOfSurjective_apply,
    LinearMap.flip_apply, extWedgeClassRight_mk, extWedgeClass_apply]

/-- Naturality of `extWedge` under `Prod.map f g`. -/
theorem compactFirstDeRhamCohomology.mapProd_extWedge {f : M₁ → M₁'} {g : M₂ → M₂'}
    (hf : ContMDiff I₁ I₁' ∞ f) (hg : ContMDiff I₂ I₂' ∞ g) (hfp : IsProperMap f)
    {p q : ℕ} (c : compactlySupportedDeRhamCohomology I₁' M₁' p)
    (d : deRhamCohomology I₂' M₂' q) :
    mapProd hf hg hfp (p + q) (extWedge p q c d) =
      extWedge p q (compactlySupportedDeRhamCohomology.map f hf hfp p c)
        (deRhamCohomology.map g hg q d) := by
  obtain ⟨α, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I₁' p c
  obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective I₂' q d
  rw [extWedge_mk, mapProd_mk, compactlySupportedDeRhamCohomology.map_mk,
    deRhamCohomology.map_mk, extWedge_mk]
  congr 1
  apply Subtype.ext
  dsimp only
  rw [compactlySupportedClosedForms.coe_mpullback, closedForms.coe_mpullback]
  change SmoothForm.mpullback (Prod.map f g) (hf.prodMap hg) (SmoothForm.extWedge α.1 β.1) =
    SmoothForm.extWedge (SmoothForm.mpullback f hf α.1) (SmoothForm.mpullback g hg β.1)
  rw [SmoothForm.extWedge, SmoothForm.extWedge, SmoothForm.mpullback_wedge,
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
  rfl

end Functoriality

end TauCeti
