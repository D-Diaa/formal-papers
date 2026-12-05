/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Cohomology

/-!
# Bott–Chern and Aeppli Cohomologies and Cohomological Comparison Maps

Let `M` be a smooth complex manifold modelled without boundary on a complex normed vector space `E`,
regarded as a real $C^\infty$ manifold modelled on `𝓘(ℝ, E)` with canonical integrable almost
complex structure `J = ofComplexManifold E M`, and let `F` be a complex normed coefficient space.
Restricting the Dolbeault differentials $\partial$ and $\bar{\partial}$ to smooth $(p, q)$-forms
defines the typed operators $\partial_{p, q} : \Omega^{p, q}(M; F) \to \Omega^{p+1, q}(M; F)$ and
$(\partial\bar{\partial})_{p, q} : \Omega^{p, q}(M; F) \to \Omega^{p+1, q+1}(M; F)$, from which
this module constructs:

1. **Bott–Chern and Aeppli cohomologies**: cocycle and coboundary submodules
   `TauCeti.BottChern.closedForms`, `TauCeti.BottChern.exactForms`,
   `TauCeti.Aeppli.closedForms`, and `TauCeti.Aeppli.exactForms`, quotient vector spaces
   `TauCeti.bottChernCohomology` and `TauCeti.aeppliCohomology`, and surjective class maps `mk`
   with exactness-kernel characterizations.
2. **Canonical comparison homomorphisms and bidegree `(0, 0)` behavior**:
   canonical $\mathbb{C}$-linear comparison maps among Bott–Chern, Dolbeault, Aeppli, and complex
   de Rham cohomologies, $(p, 0)$ injectivity, compact connected $(0, 0)$ constancy, and the
   explicit non-surjectivity witness $z \mapsto z$ on $\mathbb{C}$ in bidegree $(0, 0)$.

## Main declarations

- `TauCeti.SmoothAlmostComplexStructure.delType`, `TauCeti.delDelBarType`: typed $\partial$ and
  $\partial\bar{\partial}$ operators on $(p, q)$-forms.
- `TauCeti.BottChern.closedForms`, `TauCeti.BottChern.exactForms`, `TauCeti.bottChernCohomology`,
  `TauCeti.bottChernCohomology.mk`: Bott–Chern cocycles, coboundaries, cohomology, and class map.
- `TauCeti.Aeppli.closedForms`, `TauCeti.Aeppli.delExactForms`, `TauCeti.Aeppli.delBarExactForms`,
  `TauCeti.Aeppli.exactForms`, `TauCeti.aeppliCohomology`, `TauCeti.aeppliCohomology.mk`: Aeppli
  cocycles, coboundaries, cohomology, and class map.
- `TauCeti.bottChernCohomology.toDolbeault`, `TauCeti.dolbeaultCohomology.toAeppli`,
  `TauCeti.bottChernCohomology.toAeppli`, `TauCeti.bottChernCohomology.toComplexDeRham`:
  cohomological comparison homomorphisms.
- `TauCeti.complexCoordDolbeaultClass`,
  `TauCeti.not_surjective_toDolbeault_complex_zero_zero`,
  `TauCeti.bottChernCohomology.zeroZeroEquivDolbeaultOfCompactSpace`: noncompact non-surjectivity
  witness on $\mathbb{C}$ and compact connected isomorphism in bidegree $(0, 0)$.
-/

public section

noncomputable section

open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

/-! ### 1. Typed `∂` and `∂∂bar` operators -/

section AlmostComplexDelType

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M)

/-- Degree transport for `SmoothForm` as a `ℂ`-linear equivalence. -/
private abbrev castFormℂ {k l : ℕ} (h : k = l) :
    SmoothForm I M F k ≃ₗ[ℂ] SmoothForm I M F l :=
  LinearEquiv.cast (R := ℂ) (M := fun n ↦ SmoothForm I M F n) h

private theorem castFormℂ_eq_cast {k l : ℕ} (h : k = l) (φ : SmoothForm I M F k) :
    castFormℂ (I := I) (M := M) (F := F) h φ =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M F n) h φ := by
  subst l
  rfl

/-- The operator `∂` commutes with transport across an equality of total degrees. -/
theorem del_cast {k l : ℕ} (h : k = l) (φ : SmoothForm I M F k) :
    J.del (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M F n) h φ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M F n)
        (congrArg (· + 1) h) (J.del φ) := by
  subst l
  rfl

/-- The restriction of `∂` to smooth forms of type `(p, q)`, landing in forms of type
`(p + 1, q)` after regrouping `(p + q) + 1 = (p + 1) + q`. -/
def delType (p q : ℕ) :
    J.typeForms (F := F) p q →ₗ[ℂ] J.typeForms (F := F) (p + 1) q :=
  ((castFormℂ (by omega : p + q + 1 = p + 1 + q)).toLinearMap.comp
      (J.del.comp (J.typeForms (F := F) p q).subtype)).codRestrict _ fun φ ↦ by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, castFormℂ_eq_cast, J.mem_typeForms]
    exact (((J.mem_typeForms p q _).mp φ.2).del).cast (by omega)

/-- On underlying smooth forms, `delType` evaluates as `∂` up to the degree cast
`(p + q) + 1 = (p + 1) + q`. -/
@[simp, grind =]
theorem coe_delType (p q : ℕ) (φ : J.typeForms (F := F) p q) :
    (J.delType p q φ : SmoothForm I M F (p + 1 + q)) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M F n)
        (by omega : p + q + 1 = p + 1 + q) (J.del φ.1) := by
  rw [delType, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, castFormℂ_eq_cast]
  rfl

end SmoothAlmostComplexStructure

end AlmostComplexDelType

section ComplexManifoldOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

open SmoothAlmostComplexStructure

/-- On a complex manifold, the typed `∂` operator squares to zero. -/
@[simp]
theorem SmoothAlmostComplexStructure.delType_comp_delType (p q : ℕ) :
    (ofComplexManifold E M).delType (F := F) (p + 1) q ∘ₗ
      (ofComplexManifold E M).delType p q = 0 := by
  ext φ : 1
  apply Subtype.ext
  rw [LinearMap.comp_apply, coe_delType, coe_delType, del_cast,
    del_del_ofComplexManifold, map_zero, map_zero, LinearMap.zero_apply, Submodule.coe_zero]

/-- On a complex manifold, the typed `∂bar` operator squares to zero. -/
@[simp]
theorem SmoothAlmostComplexStructure.delBarType_comp_delBarType (p q : ℕ) :
    (ofComplexManifold E M).delBarType (F := F) p (q + 1) ∘ₗ
      (ofComplexManifold E M).delBarType p q = 0 := by
  ext φ : 1
  apply Subtype.ext
  simp

variable (E M F) in
/-- The bidegree-`(1, 1)` `ℂ`-linear operator `(∂∂bar)_{p, q} = ∂_{p, q + 1} ∘ ∂bar_{p, q}`
on smooth `(p, q)`-forms of a complex manifold. -/
def delDelBarType (p q : ℕ) :
    (ofComplexManifold E M).typeForms (F := F) p q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := F) (p + 1) (q + 1) :=
  (ofComplexManifold E M).delType p (q + 1) ∘ₗ (ofComplexManifold E M).delBarType p q

theorem delDelBarType_def (p q : ℕ) :
    delDelBarType E M F p q =
      (ofComplexManifold E M).delType p (q + 1) ∘ₗ (ofComplexManifold E M).delBarType p q := by
  rfl

/-- On underlying smooth forms, `delDelBarType` evaluates as `∂(∂bar φ)` up to the canonical
degree cast `p + (q + 1) + 1 = (p + 1) + (q + 1)`. -/
@[simp, grind =]
theorem coe_delDelBarType (p q : ℕ) (φ : (ofComplexManifold E M).typeForms (F := F) p q) :
    (delDelBarType E M F p q φ : SmoothForm 𝓘(ℝ, E) M F (p + 1 + (q + 1))) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M F n)
        (by omega : p + (q + 1) + 1 = p + 1 + (q + 1))
        ((ofComplexManifold E M).del ((ofComplexManifold E M).delBar φ.1)) := by
  rw [delDelBarType_def, LinearMap.comp_apply, coe_delType, coe_delBarType]

/-- Anticommutation `∂(∂bar φ) = -∂bar(∂ φ)` for `delDelBarType` on underlying smooth forms. -/
theorem coe_delDelBarType_eq_neg_delBar_del (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := F) p q) :
    (delDelBarType E M F p q φ : SmoothForm 𝓘(ℝ, E) M F (p + 1 + (q + 1))) =
      -LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M F n)
        (by omega : p + q + 1 + 1 = p + 1 + (q + 1))
        ((ofComplexManifold E M).delBar ((ofComplexManifold E M).del φ.1)) := by
  have hneg : (ofComplexManifold E M).del ((ofComplexManifold E M).delBar φ.1) =
      -(ofComplexManifold E M).delBar ((ofComplexManifold E M).del φ.1) := by
    rw [delBar_del_ofComplexManifold, _root_.neg_neg]
  rw [coe_delDelBarType, hneg, map_neg]

/-- Composing `∂` after `∂∂bar` vanishes. -/
@[simp]
theorem delType_comp_delDelBarType (p q : ℕ) :
    (ofComplexManifold E M).delType (F := F) (p + 1) (q + 1) ∘ₗ delDelBarType E M F p q = 0 := by
  rw [delDelBarType_def, ← LinearMap.comp_assoc, delType_comp_delType, LinearMap.zero_comp]

/-- Composing `∂bar` after `∂∂bar` vanishes. -/
@[simp]
theorem delBarType_comp_delDelBarType (p q : ℕ) :
    (ofComplexManifold E M).delBarType (F := F) (p + 1) (q + 1) ∘ₗ
      delDelBarType E M F p q = 0 := by
  ext φ : 1
  apply Subtype.ext
  rw [LinearMap.comp_apply, coe_delBarType, coe_delDelBarType, delBar_cast,
    delBar_del_ofComplexManifold, delBar_delBar_ofComplexManifold, map_zero, neg_zero, map_zero,
    LinearMap.zero_apply, Submodule.coe_zero]

/-- Composing `∂∂bar` after `∂` vanishes. -/
@[simp]
theorem delDelBarType_comp_delType (p q : ℕ) :
    delDelBarType E M F (p + 1) q ∘ₗ (ofComplexManifold E M).delType p q = 0 := by
  ext φ : 1
  apply Subtype.ext
  rw [LinearMap.comp_apply, coe_delDelBarType, coe_delType, delBar_cast, del_cast,
    SmoothForm.cast_cast, delBar_del_ofComplexManifold, map_neg, del_del_ofComplexManifold,
    neg_zero, map_zero, LinearMap.zero_apply, Submodule.coe_zero]

/-- Composing `∂∂bar` after `∂bar` vanishes. -/
@[simp]
theorem delDelBarType_comp_delBarType (p q : ℕ) :
    delDelBarType E M F p (q + 1) ∘ₗ (ofComplexManifold E M).delBarType p q = 0 := by
  rw [delDelBarType_def, LinearMap.comp_assoc, delBarType_comp_delBarType, LinearMap.comp_zero]

/-! ### 2. Bott–Chern cocycles, coboundaries, and cohomology -/

namespace BottChern

variable (E M F)

/-- Bott–Chern `(p, q)`-cocycles `ker(∂_{p, q}) ⊓ ker(∂bar_{p, q})`. -/
def closedForms (p q : ℕ) :
    Submodule ℂ ((ofComplexManifold E M).typeForms (F := F) p q) :=
  LinearMap.ker ((ofComplexManifold E M).delType p q) ⊓
    LinearMap.ker ((ofComplexManifold E M).delBarType p q)

/-- Bott–Chern `(p, q)`-coboundaries: `{0}` if `p = 0` or `q = 0`, and
`im((∂∂bar)_{p', q'})` when `p = p' + 1` and `q = q' + 1`. -/
def exactForms : (p q : ℕ) → Submodule ℂ ((ofComplexManifold E M).typeForms (F := F) p q)
  | 0, _ => ⊥
  | _ + 1, 0 => ⊥
  | p + 1, q + 1 => LinearMap.range (delDelBarType E M F p q)

variable {E M F}

theorem closedForms_def (p q : ℕ) :
    closedForms E M F p q =
      LinearMap.ker ((ofComplexManifold E M).delType p q) ⊓
        LinearMap.ker ((ofComplexManifold E M).delBarType p q) := by rfl

/-- A `(p, q)`-form is Bott–Chern closed iff both `∂` and `∂bar` vanish on it. -/
@[grind =]
theorem mem_closedForms (p q : ℕ) (φ : (ofComplexManifold E M).typeForms (F := F) p q) :
    φ ∈ closedForms E M F p q ↔
      (ofComplexManifold E M).del φ.1 = 0 ∧ (ofComplexManifold E M).delBar φ.1 = 0 := by
  simp only [closedForms_def, Submodule.mem_inf, LinearMap.mem_ker, Subtype.ext_iff,
    coe_delType, coe_delBarType, Submodule.coe_zero, LinearEquiv.map_eq_zero_iff]

/-- A `(p, q)`-form is Bott–Chern closed iff its exterior derivative `d φ` vanishes. -/
theorem mem_closedForms_iff_mextDerivₗ_eq_zero (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := F) p q) :
    φ ∈ closedForms E M F p q ↔ mextDerivₗ 𝓘(ℝ, E) (p + q) φ.1 = 0 := by
  rw [mem_closedForms, mextDerivₗ_eq_del_add_delBar_ofComplexManifold]
  have hφ := ((ofComplexManifold E M).mem_typeForms p q φ.1).mp φ.2
  refine ⟨fun ⟨h1, h2⟩ ↦ by rw [h1, h2, add_zero], fun h ↦ ?_⟩
  have h1 := congrArg ((ofComplexManifold E M).typeProjection (p + 1) q) h
  have h2 := congrArg ((ofComplexManifold E M).typeProjection p (q + 1)) h
  rw [map_add, map_zero, hφ.del.typeProjection_self,
    hφ.delBar.typeProjection_of_ne (by simp), add_zero] at h1
  rw [map_add, map_zero, hφ.del.typeProjection_of_ne (by simp),
    hφ.delBar.typeProjection_self, zero_add] at h2
  exact ⟨h1, h2⟩

@[simp] theorem exactForms_zero_left (q : ℕ) : exactForms E M F 0 q = ⊥ := by rfl

@[simp] theorem exactForms_zero_right (p : ℕ) : exactForms E M F p 0 = ⊥ := by cases p <;> rfl

/-- In bidegree `(p + 1, q + 1)`, Bott–Chern coboundaries are the range of `delDelBarType`. -/
theorem exactForms_succ_succ (p q : ℕ) :
    exactForms E M F (p + 1) (q + 1) = LinearMap.range (delDelBarType E M F p q) := by rfl

/-- In bidegree `(p + 1, q + 1)`, Bott–Chern coboundaries are the values of `delDelBarType`. -/
@[grind =]
theorem mem_exactForms_succ_succ (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := F) (p + 1) (q + 1)) :
    φ ∈ exactForms E M F (p + 1) (q + 1) ↔
      ∃ ψ : (ofComplexManifold E M).typeForms (F := F) p q, delDelBarType E M F p q ψ = φ := by
  rw [exactForms_succ_succ, LinearMap.mem_range]

/-- Every Bott–Chern coboundary is a Bott–Chern cocycle. -/
theorem exactForms_le_closedForms (p q : ℕ) :
    exactForms E M F p q ≤ closedForms E M F p q := by
  cases p with
  | zero => simp
  | succ p =>
    cases q with
    | zero => simp
    | succ q =>
      rw [exactForms_succ_succ, closedForms_def, le_inf_iff,
        LinearMap.range_le_ker_iff, LinearMap.range_le_ker_iff]
      exact ⟨delType_comp_delDelBarType p q, delBarType_comp_delDelBarType p q⟩

/-- Every Bott–Chern cocycle is `∂bar`-closed. -/
theorem closedForms_le_dolbeaultClosedForms (p q : ℕ) :
    closedForms E M F p q ≤ Dolbeault.closedForms E M F p q := by
  intro φ hφ
  exact (Dolbeault.mem_closedForms p q φ).mpr ((mem_closedForms p q φ).mp hφ).2

/-- Every Bott–Chern coboundary is `∂bar`-exact (`∂∂bar ψ = -∂bar(∂ ψ)`). -/
theorem exactForms_le_dolbeaultExactForms (p q : ℕ) :
    exactForms E M F p q ≤ Dolbeault.exactForms E M F p q := by
  cases p with
  | zero => simp
  | succ p =>
    cases q with
    | zero => simp
    | succ q =>
      rw [exactForms_succ_succ]
      rintro φ ⟨ψ, rfl⟩
      refine (Dolbeault.mem_exactForms_succ (p + 1) q _).mpr
        ⟨-(ofComplexManifold E M).delType p q ψ, ?_⟩
      rw [Submodule.coe_neg, map_neg, coe_delType, delBar_cast,
        coe_delDelBarType_eq_neg_delBar_del]

end BottChern

/-- Native additive group instance on `BottChern.closedForms`. -/
instance instAddCommGroupBottChernClosedForms (p q : ℕ) :
    AddCommGroup (BottChern.closedForms E M F p q) :=
  Submodule.addCommGroup _

/-- Native complex quotient instance on `BottChern.closedForms`. -/
instance instHasQuotientBottChernClosedForms (p q : ℕ) :
    HasQuotient ↥(BottChern.closedForms E M F p q)
      (Submodule ℂ ↥(BottChern.closedForms E M F p q)) :=
  Submodule.hasQuotient (R := ℂ) (M := ↥(BottChern.closedForms E M F p q))

variable (E M F) in
/-- Wrapper around the quotient of Bott–Chern cocycles by Bott–Chern coboundaries, keeping
typeclass instances concrete and preventing expensive unfolding of quotient setoids. -/
structure bottChernCohomology (p q : ℕ) where
  ofRaw ::
  /-- Underlying quotient class of a Bott–Chern cohomology element. -/
  raw :
    BottChern.closedForms E M F p q ⧸
      (BottChern.exactForms E M F p q).submoduleOf (BottChern.closedForms E M F p q)

namespace bottChernCohomology

@[ext]
theorem ext {p q : ℕ} {x y : bottChernCohomology E M F p q} (h : x.raw = y.raw) : x = y := by
  cases x; cases y; congr

/-- Native additive group instance on `bottChernCohomology`. -/
instance instAddCommGroup (p q : ℕ) : AddCommGroup (bottChernCohomology E M F p q) where
  zero := ⟨0⟩
  add x y := ⟨x.raw + y.raw⟩
  neg x := ⟨-x.raw⟩
  sub x y := ⟨x.raw - y.raw⟩
  nsmul n x := ⟨n • x.raw⟩
  zsmul n x := ⟨n • x.raw⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_smul _ _)
  nsmul_succ n x := ext (succ_nsmul x.raw n)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := ext (zero_smul _ _)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.raw)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.raw)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)

/-- Native complex module instance on `bottChernCohomology`. -/
instance instModuleComplex (p q : ℕ) : Module ℂ (bottChernCohomology E M F p q) where
  smul c x := ⟨c • x.raw⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

/-- Native real module instance on `bottChernCohomology`. -/
instance instModuleReal (p q : ℕ) : Module ℝ (bottChernCohomology E M F p q) :=
  Module.compHom _ (algebraMap ℝ ℂ)

/-- Real and complex scalar multiplications on `bottChernCohomology` form a scalar tower. -/
instance instIsScalarTowerRealComplex (p q : ℕ) :
    IsScalarTower ℝ ℂ (bottChernCohomology E M F p q) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Quotient equivalence exposing the quotient presentation of `bottChernCohomology`. -/
def quotientEquiv (p q : ℕ) :
    (BottChern.closedForms E M F p q ⧸
      (BottChern.exactForms E M F p q).submoduleOf (BottChern.closedForms E M F p q)) ≃ₗ[ℂ]
      bottChernCohomology E M F p q where
  toFun r := ⟨r⟩
  invFun x := x.raw
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `ℂ`-linear Bott–Chern cohomology class map on Bott–Chern cocycles. -/
def mk (p q : ℕ) :
    BottChern.closedForms E M F p q →ₗ[ℂ] bottChernCohomology E M F p q :=
  (quotientEquiv (E := E) (M := M) (F := F) p q).toLinearMap ∘ₗ
    ((BottChern.exactForms E M F p q).submoduleOf (BottChern.closedForms E M F p q)).mkQ

theorem mk_def (p q : ℕ) (φ : BottChern.closedForms E M F p q) :
    mk p q φ =
      quotientEquiv (E := E) (M := M) (F := F) p q (Submodule.Quotient.mk φ) := by
  rw [mk]
  rfl

@[simp]
theorem quotientEquiv_mk (p q : ℕ) (φ : BottChern.closedForms E M F p q) :
    quotientEquiv (E := E) (M := M) (F := F) p q (Submodule.Quotient.mk φ) = mk p q φ :=
  (mk_def p q φ).symm

/-- Every Bott–Chern cohomology class is represented by a Bott–Chern cocycle. -/
theorem mk_surjective (p q : ℕ) :
    Function.Surjective (mk (E := E) (M := M) (F := F) p q) :=
  fun x ↦ let ⟨φ, hφ⟩ := Submodule.mkQ_surjective _ x.raw; ⟨φ, ext hφ⟩

/-- A Bott–Chern cocycle represents `0` iff it is `∂∂bar`-exact. -/
@[simp, grind =]
theorem mk_eq_zero_iff (p q : ℕ) (φ : BottChern.closedForms E M F p q) :
    mk p q φ = 0 ↔ φ.1 ∈ BottChern.exactForms E M F p q := by
  rw [mk_def, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  rfl

/-- Two Bott–Chern cocycles represent the same class iff their difference is `∂∂bar`-exact. -/
theorem mk_eq_iff (p q : ℕ) (φ ψ : BottChern.closedForms E M F p q) :
    mk p q φ = mk p q ψ ↔ (φ - ψ).1 ∈ BottChern.exactForms E M F p q := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]

/-- The kernel of `bottChernCohomology.mk` is the submodule of Bott–Chern coboundaries inside
cocycles. -/
theorem ker_mk (p q : ℕ) :
    LinearMap.ker (mk (E := E) (M := M) (F := F) p q) =
      (BottChern.exactForms E M F p q).submoduleOf (BottChern.closedForms E M F p q) := by
  ext φ
  exact mk_eq_zero_iff p q φ

end bottChernCohomology

/-! ### 3. Aeppli cocycles, coboundaries, and cohomology -/

namespace Aeppli

variable (E M F)

/-- Aeppli `(p, q)`-cocycles `ker((∂∂bar)_{p, q})`. -/
def closedForms (p q : ℕ) :
    Submodule ℂ ((ofComplexManifold E M).typeForms (F := F) p q) :=
  LinearMap.ker (delDelBarType E M F p q)

/-- The `∂`-exact `(p, q)`-forms: `{0}` when `p = 0` and `im(∂_{p', q})` when `p = p' + 1`. -/
def delExactForms :
    (p q : ℕ) → Submodule ℂ ((ofComplexManifold E M).typeForms (F := F) p q)
  | 0, _ => ⊥
  | p + 1, q => LinearMap.range ((ofComplexManifold E M).delType p q)

/-- The `∂bar`-exact `(p, q)`-forms `Dolbeault.exactForms E M F p q`. -/
def delBarExactForms (p q : ℕ) :
    Submodule ℂ ((ofComplexManifold E M).typeForms (F := F) p q) :=
  Dolbeault.exactForms E M F p q

/-- Aeppli `(p, q)`-coboundaries `B^{p, q}_∂ + B^{p, q}_{∂bar}`. -/
def exactForms (p q : ℕ) :
    Submodule ℂ ((ofComplexManifold E M).typeForms (F := F) p q) :=
  delExactForms E M F p q ⊔ delBarExactForms E M F p q

variable {E M F}

theorem closedForms_def (p q : ℕ) :
    closedForms E M F p q = LinearMap.ker (delDelBarType E M F p q) := by rfl

/-- A `(p, q)`-form is Aeppli closed iff `∂(∂bar φ) = 0`. -/
@[simp, grind =]
theorem mem_closedForms (p q : ℕ) (φ : (ofComplexManifold E M).typeForms (F := F) p q) :
    φ ∈ closedForms E M F p q ↔
      (ofComplexManifold E M).del ((ofComplexManifold E M).delBar φ.1) = 0 := by
  simp only [closedForms_def, LinearMap.mem_ker, Subtype.ext_iff, coe_delDelBarType,
    Submodule.coe_zero, LinearEquiv.map_eq_zero_iff]

@[simp] theorem delExactForms_zero (q : ℕ) : delExactForms E M F 0 q = ⊥ := by rfl

/-- In holomorphic degree `p + 1`, `∂`-exact `(p + 1, q)`-forms are the range of `delType p q`. -/
theorem delExactForms_succ (p q : ℕ) :
    delExactForms E M F (p + 1) q = LinearMap.range ((ofComplexManifold E M).delType p q) := by rfl

/-- A `(p + 1, q)`-form lies in `delExactForms` iff it is in the image of `delType p q`. -/
@[grind =]
theorem mem_delExactForms_succ (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := F) (p + 1) q) :
    φ ∈ delExactForms E M F (p + 1) q ↔
      ∃ ψ : (ofComplexManifold E M).typeForms (F := F) p q,
        (ofComplexManifold E M).delType p q ψ = φ := by
  rw [delExactForms_succ, LinearMap.mem_range]

theorem delBarExactForms_def (p q : ℕ) :
    delBarExactForms E M F p q = Dolbeault.exactForms E M F p q := by rfl

@[simp] theorem delBarExactForms_zero (p : ℕ) : delBarExactForms E M F p 0 = ⊥ := by
  rw [delBarExactForms_def, Dolbeault.exactForms_zero]

/-- A `(p, q + 1)`-form lies in `delBarExactForms` iff it is in the image of `delBarType p q`. -/
@[grind =]
theorem mem_delBarExactForms_succ (p q : ℕ)
    (φ : (ofComplexManifold E M).typeForms (F := F) p (q + 1)) :
    φ ∈ delBarExactForms E M F p (q + 1) ↔
      ∃ ψ : (ofComplexManifold E M).typeForms (F := F) p q,
        (ofComplexManifold E M).delBarType p q ψ = φ := by
  rw [delBarExactForms_def, Dolbeault.mem_exactForms_succ]
  simp only [Subtype.ext_iff, coe_delBarType]

theorem exactForms_def (p q : ℕ) :
    exactForms E M F p q = delExactForms E M F p q ⊔ delBarExactForms E M F p q := by rfl

/-- Every `∂`-exact form is Aeppli closed. -/
theorem delExactForms_le_closedForms (p q : ℕ) :
    delExactForms E M F p q ≤ closedForms E M F p q := by
  cases p with
  | zero => simp
  | succ p =>
    rw [delExactForms_succ, closedForms_def]
    exact LinearMap.range_le_ker_iff.mpr (delDelBarType_comp_delType p q)

/-- Every `∂bar`-closed form is Aeppli closed. -/
theorem dolbeaultClosedForms_le_closedForms (p q : ℕ) :
    Dolbeault.closedForms E M F p q ≤ closedForms E M F p q := by
  intro φ hφ
  rw [mem_closedForms, (Dolbeault.mem_closedForms p q φ).mp hφ, map_zero]

/-- Every `∂bar`-exact form is Aeppli closed. -/
theorem delBarExactForms_le_closedForms (p q : ℕ) :
    delBarExactForms E M F p q ≤ closedForms E M F p q := by
  rw [delBarExactForms_def]
  exact (Dolbeault.exactForms_le_closedForms p q).trans (dolbeaultClosedForms_le_closedForms p q)

/-- Every Aeppli coboundary is an Aeppli cocycle. -/
theorem exactForms_le_closedForms (p q : ℕ) :
    exactForms E M F p q ≤ closedForms E M F p q := by
  rw [exactForms_def]
  exact sup_le (delExactForms_le_closedForms p q) (delBarExactForms_le_closedForms p q)

/-- Every Bott–Chern coboundary is an Aeppli coboundary. -/
theorem bottChernExactForms_le_exactForms (p q : ℕ) :
    BottChern.exactForms E M F p q ≤ exactForms E M F p q := by
  rw [exactForms_def, delBarExactForms_def]
  exact (BottChern.exactForms_le_dolbeaultExactForms p q).trans le_sup_right

/-- Every Bott–Chern cocycle is an Aeppli cocycle. -/
theorem bottChernClosedForms_le_closedForms (p q : ℕ) :
    BottChern.closedForms E M F p q ≤ closedForms E M F p q :=
  (BottChern.closedForms_le_dolbeaultClosedForms p q).trans
    (dolbeaultClosedForms_le_closedForms p q)

end Aeppli

/-- Native additive group instance on `Aeppli.closedForms`. -/
instance instAddCommGroupAeppliClosedForms (p q : ℕ) :
    AddCommGroup (Aeppli.closedForms E M F p q) :=
  Submodule.addCommGroup _

/-- Native complex quotient instance on `Aeppli.closedForms`. -/
instance instHasQuotientAeppliClosedForms (p q : ℕ) :
    HasQuotient ↥(Aeppli.closedForms E M F p q)
      (Submodule ℂ ↥(Aeppli.closedForms E M F p q)) :=
  Submodule.hasQuotient (R := ℂ) (M := ↥(Aeppli.closedForms E M F p q))

variable (E M F) in
/-- Wrapper around the quotient of Aeppli cocycles by Aeppli coboundaries, keeping typeclass
instances concrete and preventing expensive unfolding of quotient setoids. -/
structure aeppliCohomology (p q : ℕ) where
  ofRaw ::
  /-- Underlying quotient class of an Aeppli cohomology element. -/
  raw :
    Aeppli.closedForms E M F p q ⧸
      (Aeppli.exactForms E M F p q).submoduleOf (Aeppli.closedForms E M F p q)

namespace aeppliCohomology

@[ext]
theorem ext {p q : ℕ} {x y : aeppliCohomology E M F p q} (h : x.raw = y.raw) : x = y := by
  cases x; cases y; congr

/-- Native additive group instance on `aeppliCohomology`. -/
instance instAddCommGroup (p q : ℕ) : AddCommGroup (aeppliCohomology E M F p q) where
  zero := ⟨0⟩
  add x y := ⟨x.raw + y.raw⟩
  neg x := ⟨-x.raw⟩
  sub x y := ⟨x.raw - y.raw⟩
  nsmul n x := ⟨n • x.raw⟩
  zsmul n x := ⟨n • x.raw⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_smul _ _)
  nsmul_succ n x := ext (succ_nsmul x.raw n)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := ext (zero_smul _ _)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.raw)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.raw)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)

/-- Native complex module instance on `aeppliCohomology`. -/
instance instModuleComplex (p q : ℕ) : Module ℂ (aeppliCohomology E M F p q) where
  smul c x := ⟨c • x.raw⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

/-- Native real module instance on `aeppliCohomology`. -/
instance instModuleReal (p q : ℕ) : Module ℝ (aeppliCohomology E M F p q) :=
  Module.compHom _ (algebraMap ℝ ℂ)

/-- Real and complex scalar multiplications on `aeppliCohomology` form a scalar tower. -/
instance instIsScalarTowerRealComplex (p q : ℕ) :
    IsScalarTower ℝ ℂ (aeppliCohomology E M F p q) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Quotient equivalence exposing the quotient presentation of `aeppliCohomology`. -/
def quotientEquiv (p q : ℕ) :
    (Aeppli.closedForms E M F p q ⧸
      (Aeppli.exactForms E M F p q).submoduleOf (Aeppli.closedForms E M F p q)) ≃ₗ[ℂ]
      aeppliCohomology E M F p q where
  toFun r := ⟨r⟩
  invFun x := x.raw
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `ℂ`-linear Aeppli cohomology class map on Aeppli cocycles. -/
def mk (p q : ℕ) :
    Aeppli.closedForms E M F p q →ₗ[ℂ] aeppliCohomology E M F p q :=
  (quotientEquiv (E := E) (M := M) (F := F) p q).toLinearMap ∘ₗ
    ((Aeppli.exactForms E M F p q).submoduleOf (Aeppli.closedForms E M F p q)).mkQ

theorem mk_def (p q : ℕ) (φ : Aeppli.closedForms E M F p q) :
    mk p q φ =
      quotientEquiv (E := E) (M := M) (F := F) p q (Submodule.Quotient.mk φ) := by
  rw [mk]
  rfl

@[simp]
theorem quotientEquiv_mk (p q : ℕ) (φ : Aeppli.closedForms E M F p q) :
    quotientEquiv (E := E) (M := M) (F := F) p q (Submodule.Quotient.mk φ) = mk p q φ :=
  (mk_def p q φ).symm

/-- Every Aeppli cohomology class is represented by an Aeppli cocycle. -/
theorem mk_surjective (p q : ℕ) :
    Function.Surjective (mk (E := E) (M := M) (F := F) p q) :=
  fun x ↦ let ⟨φ, hφ⟩ := Submodule.mkQ_surjective _ x.raw; ⟨φ, ext hφ⟩

/-- An Aeppli cocycle represents `0` iff it lies in `B^{p, q}_∂ + B^{p, q}_{∂bar}`. -/
@[simp, grind =]
theorem mk_eq_zero_iff (p q : ℕ) (φ : Aeppli.closedForms E M F p q) :
    mk p q φ = 0 ↔ φ.1 ∈ Aeppli.exactForms E M F p q := by
  rw [mk_def, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  rfl

/-- Two Aeppli cocycles represent the same class iff their difference is Aeppli exact. -/
theorem mk_eq_iff (p q : ℕ) (φ ψ : Aeppli.closedForms E M F p q) :
    mk p q φ = mk p q ψ ↔ (φ - ψ).1 ∈ Aeppli.exactForms E M F p q := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]

/-- The kernel of `aeppliCohomology.mk` is the submodule of Aeppli coboundaries inside cocycles. -/
theorem ker_mk (p q : ℕ) :
    LinearMap.ker (mk (E := E) (M := M) (F := F) p q) =
      (Aeppli.exactForms E M F p q).submoduleOf (Aeppli.closedForms E M F p q) := by
  ext φ
  exact mk_eq_zero_iff p q φ

end aeppliCohomology

/-! ### 4. Canonical comparison homomorphisms and bidegree `(0, 0)` behavior -/

namespace bottChernCohomology

/-- Canonical `ℂ`-linear comparison homomorphism `H^{p, q}_BC(M; F) → H^{p, q}_{∂bar}(M; F)`. -/
def toDolbeault (p q : ℕ) :
    bottChernCohomology E M F p q →ₗ[ℂ] dolbeaultCohomology E M F p q :=
  LinearMap.liftOfSurjective (f := mk (E := E) (M := M) (F := F) p q) (mk_surjective p q)
    ⟨dolbeaultCohomology.mk p q ∘ₗ
        Submodule.inclusion (BottChern.closedForms_le_dolbeaultClosedForms p q),
      fun φ hφ ↦ by
        rw [LinearMap.mem_ker, mk_eq_zero_iff] at hφ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, dolbeaultCohomology.mk_eq_zero_iff]
        exact BottChern.exactForms_le_dolbeaultExactForms p q hφ⟩

@[simp, grind =]
theorem toDolbeault_mk (p q : ℕ) (φ : BottChern.closedForms E M F p q) :
    toDolbeault p q (mk p q φ) =
      dolbeaultCohomology.mk p q
        (Submodule.inclusion (BottChern.closedForms_le_dolbeaultClosedForms p q) φ) :=
  LinearMap.equivOfSurjective_apply _ _

/-- Canonical `ℂ`-linear comparison homomorphism `H^{p, q}_BC(M; F) → H^{p, q}_A(M; F)`. -/
def toAeppli (p q : ℕ) :
    bottChernCohomology E M F p q →ₗ[ℂ] aeppliCohomology E M F p q :=
  LinearMap.liftOfSurjective (f := mk (E := E) (M := M) (F := F) p q) (mk_surjective p q)
    ⟨aeppliCohomology.mk p q ∘ₗ
        Submodule.inclusion (Aeppli.bottChernClosedForms_le_closedForms p q),
      fun φ hφ ↦ by
        rw [LinearMap.mem_ker, mk_eq_zero_iff] at hφ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, aeppliCohomology.mk_eq_zero_iff]
        exact Aeppli.bottChernExactForms_le_exactForms p q hφ⟩

@[simp, grind =]
theorem toAeppli_mk (p q : ℕ) (φ : BottChern.closedForms E M F p q) :
    toAeppli p q (mk p q φ) =
      aeppliCohomology.mk p q
        (Submodule.inclusion (Aeppli.bottChernClosedForms_le_closedForms p q) φ) :=
  LinearMap.equivOfSurjective_apply _ _

end bottChernCohomology

/-- Native additive group instance on `Dolbeault.closedForms`. -/
instance instAddCommGroupDolbeaultClosedForms (p q : ℕ) :
    AddCommGroup (Dolbeault.closedForms E M F p q) :=
  Submodule.addCommGroup _

namespace dolbeaultCohomology

/-- Canonical `ℂ`-linear comparison homomorphism `H^{p, q}_{∂bar}(M; F) → H^{p, q}_A(M; F)`. -/
def toAeppli (p q : ℕ) :
    dolbeaultCohomology E M F p q →ₗ[ℂ] aeppliCohomology E M F p q :=
  LinearMap.liftOfSurjective (f := mk (E := E) (M := M) (F := F) p q) (mk_surjective p q)
    ⟨aeppliCohomology.mk p q ∘ₗ
        Submodule.inclusion (Aeppli.dolbeaultClosedForms_le_closedForms p q),
      fun φ hφ ↦ by
        rw [LinearMap.mem_ker, mk_eq_zero_iff] at hφ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, aeppliCohomology.mk_eq_zero_iff,
          Aeppli.exactForms_def, Aeppli.delBarExactForms_def]
        exact Submodule.mem_sup_right hφ⟩

@[simp, grind =]
theorem toAeppli_mk (p q : ℕ) (φ : Dolbeault.closedForms E M F p q) :
    toAeppli p q (mk p q φ) =
      aeppliCohomology.mk p q
        (Submodule.inclusion (Aeppli.dolbeaultClosedForms_le_closedForms p q) φ) :=
  LinearMap.equivOfSurjective_apply _ _

/-- The Bott–Chern-to-Aeppli comparison map factors through Dolbeault cohomology. -/
@[simp]
theorem toAeppli_comp_toDolbeault (p q : ℕ) :
    toAeppli (E := E) (M := M) (F := F) p q ∘ₗ bottChernCohomology.toDolbeault p q =
      bottChernCohomology.toAeppli p q := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨φ, rfl⟩ := bottChernCohomology.mk_surjective p q x
  rw [LinearMap.comp_apply, bottChernCohomology.toDolbeault_mk, toAeppli_mk,
    bottChernCohomology.toAeppli_mk]
  rfl

end dolbeaultCohomology

namespace BottChern

/-- Underlying smooth form of a scalar Bott–Chern `(p, q)`-cocycle is `d`-closed. -/
def toComplexClosedForms (p q : ℕ) :
    closedForms E M ℂ p q →ₗ[ℂ] complexClosedForms 𝓘(ℝ, E) M (p + q) where
  toFun φ := ⟨φ.1.1,
    (mem_complexClosedForms 𝓘(ℝ, E) _).mpr
      ((mem_closedForms_iff_mextDerivₗ_eq_zero p q φ.1).mp φ.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coe_toComplexClosedForms (p q : ℕ) (φ : closedForms E M ℂ p q) :
    (toComplexClosedForms p q φ).1 = φ.1.1 := by rfl

/-- Every scalar Bott–Chern `(p, q)`-coboundary is `d`-exact (`∂∂bar ψ = d(∂bar ψ)`). -/
theorem exactForms_toComplexExactForms (p q : ℕ)
    {φ : (ofComplexManifold E M).typeForms (F := ℂ) p q}
    (hφ : φ ∈ exactForms E M ℂ p q) :
    φ.1 ∈ complexExactForms 𝓘(ℝ, E) M (p + q) := by
  cases p with
  | zero =>
    rw [exactForms_zero_left, Submodule.mem_bot] at hφ
    simp [hφ]
  | succ p =>
    cases q with
    | zero =>
      rw [exactForms_zero_right, Submodule.mem_bot] at hφ
      simp [hφ]
    | succ q =>
      rw [exactForms_succ_succ] at hφ
      obtain ⟨ψ, rfl⟩ := hφ
      have hdeg : p + (q + 1) + 1 = p + 1 + (q + 1) := by omega
      have hcast : (delDelBarType E M ℂ p q ψ).1 =
          LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hdeg
            (complexMextDerivₗ 𝓘(ℝ, E) (p + (q + 1)) ((ofComplexManifold E M).delBar ψ.1)) := by
        rw [coe_delDelBarType, complexMextDerivₗ_apply,
          mextDerivₗ_eq_del_add_delBar_ofComplexManifold, delBar_delBar_ofComplexManifold, add_zero]
      have hsub : ∀ {a b : ℕ} (hab : a = b) (η : SmoothForm 𝓘(ℝ, E) M ℂ a),
          η ∈ complexExactForms 𝓘(ℝ, E) M a →
            LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hab η ∈
              complexExactForms 𝓘(ℝ, E) M b := by
        rintro a _ rfl η hη
        exact hη
      rw [hcast]
      refine hsub hdeg _ ?_
      rw [complexExactForms_succ, LinearMap.mem_range]
      exact ⟨(ofComplexManifold E M).delBar ψ.1, rfl⟩

end BottChern

namespace bottChernCohomology

/-- Canonical `ℂ`-linear comparison homomorphism `H^{p, q}_BC(M; ℂ) → H^{p+q}_dR(M; ℂ)`. -/
def toComplexDeRham (p q : ℕ) :
    bottChernCohomology E M ℂ p q →ₗ[ℂ] complexDeRhamCohomology 𝓘(ℝ, E) M (p + q) :=
  LinearMap.liftOfSurjective (f := mk (E := E) (M := M) (F := ℂ) p q) (mk_surjective p q)
    ⟨complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + q) ∘ₗ BottChern.toComplexClosedForms p q,
      fun φ hφ ↦ by
        rw [LinearMap.mem_ker, mk_eq_zero_iff] at hφ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, complexDeRhamCohomology.mk_eq_zero_iff]
        exact BottChern.exactForms_toComplexExactForms p q hφ⟩

@[simp, grind =]
theorem toComplexDeRham_mk (p q : ℕ) (φ : BottChern.closedForms E M ℂ p q) :
    toComplexDeRham p q (mk p q φ) =
      complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + q) (BottChern.toComplexClosedForms p q φ) :=
  LinearMap.equivOfSurjective_apply _ _

/-- In antiholomorphic degree `q = 0`, Bott–Chern cohomology is identified with Bott–Chern
`(p, 0)`-cocycles. -/
def mkZeroEquiv (p : ℕ) :
    BottChern.closedForms E M F p 0 ≃ₗ[ℂ] bottChernCohomology E M F p 0 :=
  LinearEquiv.ofBijective (mk p 0)
    ⟨LinearMap.ker_eq_bot.mp <| by
      rw [ker_mk, BottChern.exactForms_zero_right, Submodule.submoduleOf,
        Submodule.comap_bot, Submodule.ker_subtype],
     mk_surjective p 0⟩

@[simp] theorem mkZeroEquiv_apply (p : ℕ) (φ : BottChern.closedForms E M F p 0) :
    mkZeroEquiv p φ = mk p 0 φ := by rfl

/-- In antiholomorphic degree `q = 0`, `toDolbeault` is injective. -/
theorem toDolbeault_zero_injective (p : ℕ) :
    Function.Injective (toDolbeault (E := E) (M := M) (F := F) p 0) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨φ, rfl⟩ := mk_surjective p 0 x
  rw [LinearMap.mem_ker, toDolbeault_mk, dolbeaultCohomology.mk_eq_zero_iff,
    Dolbeault.exactForms_zero, Submodule.mem_bot] at hx
  have hφ : φ = 0 := Subtype.ext hx
  simp [hφ]

section CompactConnectedZeroZero

variable [CompactSpace M] [PreconnectedSpace M]

/-- On a compact preconnected complex manifold, every `∂bar`-closed `0`-form is constant and hence
`d`-closed, so `toDolbeault 0 0` is bijective. -/
theorem toDolbeault_zero_zero_bijective :
    Function.Bijective (toDolbeault (E := E) (M := M) (F := F) 0 0) := by
  refine ⟨toDolbeault_zero_injective 0, fun c ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := dolbeaultCohomology.mk_surjective 0 0 c
  have hbar : (ofComplexManifold E M).delBar φ.1.1 = 0 :=
    (Dolbeault.mem_closedForms 0 0 φ.1).mp φ.2
  obtain ⟨a, ha⟩ := (delBar_eq_zero_iff_exists_eq_const_of_compactSpace φ.1.1).mp hbar
  let ψ0 : RoughForm 𝓘(ℝ, E) M F 0 := φ.1.1.1
  have hconst : RoughForm.ofFunction 𝓘(ℝ, E) (fun _ : M ↦ a) = ψ0 := by
    rw [RoughForm.eq_ofFunction (I := 𝓘(ℝ, E)) ψ0]
    ext x v
    have hv : v = 0 := Subsingleton.elim _ _
    rw [RoughForm.ofFunction_apply, RoughForm.ofFunction_apply]
    simpa only [ψ0, hv] using (ha x).symm
  have hd : mextDerivₗ 𝓘(ℝ, E) 0 φ.1.1 = 0 := by
    apply Subtype.ext
    rw [mextDerivₗ_apply, Submodule.coe_zero]
    change mextDeriv ψ0 = 0
    rw [← hconst]
    exact (mextDeriv_ofFunction_eq_zero_iff (mdifferentiable_const (I := 𝓘(ℝ, E)))).mpr
      (IsLocallyConstant.const a : IsLocallyConstant fun _ : M ↦ a)
  refine ⟨mk 0 0 ⟨φ.1, (BottChern.mem_closedForms_iff_mextDerivₗ_eq_zero 0 0 φ.1).mpr hd⟩, ?_⟩
  rw [toDolbeault_mk]
  rfl

variable (E M F) in
/-- On a compact connected complex manifold, `H^{0, 0}_BC(M; F) ≃ₗ[ℂ] H^{0, 0}_{∂bar}(M; F)`. -/
def zeroZeroEquivDolbeaultOfCompactSpace :
    bottChernCohomology E M F 0 0 ≃ₗ[ℂ] dolbeaultCohomology E M F 0 0 :=
  LinearEquiv.ofBijective (toDolbeault 0 0) toDolbeault_zero_zero_bijective

@[simp] theorem zeroZeroEquivDolbeaultOfCompactSpace_apply (x : bottChernCohomology E M F 0 0) :
    zeroZeroEquivDolbeaultOfCompactSpace E M F x = toDolbeault 0 0 x := by rfl

variable (E M F) [FiniteDimensional ℂ E] [CompleteSpace F] [Nonempty M] in
/-- On a compact connected complex manifold with finite-dimensional model and complete coefficient
space `F`, `H^{0, 0}_BC(M; F) ≃ₗ[ℂ] F` (in particular `≃ₗ[ℂ] ℂ` for `F = ℂ`). -/
def zeroZeroEquivOfCompactSpace : bottChernCohomology E M F 0 0 ≃ₗ[ℂ] F :=
  zeroZeroEquivDolbeaultOfCompactSpace E M F ≪≫ₗ
    dolbeaultCohomology.zeroZeroEquivOfCompactSpace E M F

end CompactConnectedZeroZero

end bottChernCohomology

/-- The holomorphic coordinate function `z ↦ z` on `ℂ` as a Dolbeault `(0, 0)`-class, serving as
an explicit `[Nontrivial]` witness separating Bott–Chern and Dolbeault cohomology on noncompact
manifolds. -/
def complexCoordDolbeaultClass : dolbeaultCohomology ℂ ℂ ℂ 0 0 :=
  (dolbeaultCohomology.zeroZeroEquiv ℂ ℂ ℂ).symm (ContMDiffMap.id : C^∞⟮𝓘(ℂ, ℂ), ℂ; 𝓘(ℂ, ℂ), ℂ⟯)

theorem complexCoordDolbeaultClass_def :
    complexCoordDolbeaultClass =
      (dolbeaultCohomology.zeroZeroEquiv ℂ ℂ ℂ).symm
        (ContMDiffMap.id : C^∞⟮𝓘(ℂ, ℂ), ℂ; 𝓘(ℂ, ℂ), ℂ⟯) := by
  rfl

/-- The Dolbeault class of `z ↦ z` on `ℂ` is nonzero. -/
theorem complexCoordDolbeaultClass_ne_zero : complexCoordDolbeaultClass ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : C^∞⟮𝓘(ℂ, ℂ), ℂ; 𝓘(ℂ, ℂ), ℂ⟯ ↦ (f : ℂ → ℂ) 1)
    (congrArg (dolbeaultCohomology.zeroZeroEquiv ℂ ℂ ℂ) h)
  rw [complexCoordDolbeaultClass_def, LinearEquiv.apply_symm_apply, map_zero] at h1
  exact one_ne_zero h1

/-- On `M = ℂ` in bidegree `(0, 0)`, the class of `z ↦ z` does not lie in the image of
`bottChernCohomology.toDolbeault 0 0`. -/
theorem complexCoordDolbeaultClass_notMem_range_toDolbeault :
    complexCoordDolbeaultClass ∉
      LinearMap.range (bottChernCohomology.toDolbeault (E := ℂ) (M := ℂ) (F := ℂ) 0 0) := by
  rintro ⟨x, hx⟩
  obtain ⟨φ, rfl⟩ := bottChernCohomology.mk_surjective 0 0 x
  rw [bottChernCohomology.toDolbeault_mk] at hx
  let ψ0 : RoughForm 𝓘(ℝ, ℂ) ℂ ℂ 0 := φ.1.1.1
  have heval : ∀ z : ℂ, (ψ0 z 0 : ℂ) = z := fun z ↦ by
    have hz := congrArg (fun f : C^∞⟮𝓘(ℂ, ℂ), ℂ; 𝓘(ℂ, ℂ), ℂ⟯ ↦ (f : ℂ → ℂ) z)
      (congrArg (dolbeaultCohomology.zeroZeroEquiv ℂ ℂ ℂ) hx)
    rw [complexCoordDolbeaultClass_def, LinearEquiv.apply_symm_apply,
      dolbeaultCohomology.zeroZeroEquiv_mk] at hz
    exact hz
  have hd : mextDerivₗ 𝓘(ℝ, ℂ) 0 φ.1.1 = 0 :=
    (BottChern.mem_closedForms_iff_mextDerivₗ_eq_zero 0 0 φ.1).mp φ.2
  have hid_eq : RoughForm.ofFunction 𝓘(ℝ, ℂ) (id : ℂ → ℂ) = ψ0 := by
    rw [RoughForm.eq_ofFunction (I := 𝓘(ℝ, ℂ)) ψ0]
    ext z v
    rw [RoughForm.ofFunction_apply, RoughForm.ofFunction_apply]
    exact (heval z).symm
  have hd' : mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ℂ) (id : ℂ → ℂ)) = 0 := by
    rw [hid_eq]
    have hd_val : (mextDerivₗ 𝓘(ℝ, ℂ) 0 φ.1.1).1 = 0 := congrArg Subtype.val hd
    rwa [mextDerivₗ_apply] at hd_val
  have hloc : IsLocallyConstant (id : ℂ → ℂ) :=
    (mextDeriv_ofFunction_eq_zero_iff (mdifferentiable_id (I := 𝓘(ℝ, ℂ)))).mp hd'
  have h01 : (0 : ℂ) = 1 := hloc.apply_eq_of_preconnectedSpace 0 1
  exact zero_ne_one h01

/-- On `M = ℂ`, `bottChernCohomology.toDolbeault 0 0` is not surjective. -/
theorem not_surjective_toDolbeault_complex_zero_zero :
    ¬ Function.Surjective (bottChernCohomology.toDolbeault (E := ℂ) (M := ℂ) (F := ℂ) 0 0) :=
  fun hsurj ↦ complexCoordDolbeaultClass_notMem_range_toDolbeault (hsurj _)

end ComplexManifoldOperators

end TauCeti
