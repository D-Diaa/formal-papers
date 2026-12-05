module

public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.LinearAlgebra.BilinearForm.Prod

/-!
# Form Variations of Symmetric Bilinear Forms

Given a finite free `R`-module `P` over a commutative ring `R` and a symmetric bilinear form
`α : LinearMap.BilinForm R P`, a *form variation* of `(P, α)` is an `R`-linear map
`V : Module.Dual R P →ₗ[R] P` satisfying `V + V* = V ∘ₗ α ∘ₗ V*`, where
`V* = LinearMap.dualToModuleTranspose V` composes `Module.Dual.transpose V` with
`(Module.evalEquiv R P).symm`. Form variations model homology-variation groups of manifolds with
boundary whose group structure and map to `α.isometryGroup` depend only on `(P, α)`.

## Main declarations

* `LinearMap.dualToModuleTranspose`, `LinearMap.dualToModuleTransposeEquiv`,
  `LinearMap.dualSkewSymmSubmodule`: reflexive transpose `V* : P* →ₗ[R] P`, involutive linear
  equivalence, and dual-skew-symmetric submodule `{V | V + V* = 0}`.
* `LinearMap.BilinForm.IsFormVariation`, `LinearMap.BilinForm.FormVariation`: unbundled predicate
  and bundled type of form variations `V + V* = V ∘ₗ α ∘ₗ V*`.
* `LinearMap.BilinForm.FormVariation.toEnd`, `LinearMap.BilinForm.FormVariation.dualEnd`,
  `LinearMap.BilinForm.FormVariation.instGroup`,
  `LinearMap.BilinForm.FormVariation.toIsometryEquiv`,
  `LinearMap.BilinForm.FormVariation.toIsometryGroupHom`,
  `LinearMap.BilinForm.FormVariation.toIsometryGroupHom_injective_of_surjective`,
  `LinearMap.BilinForm.FormVariation.toIsometryGroupHom_injective`: mutually inverse automorphisms,
  group structure, self-isometries, homomorphism to `α.isometryGroup`, and unimodular injectivity.
* `LinearMap.BilinForm.FormVariation.congr`, `LinearMap.BilinForm.FormVariation.inlProd`,
  `LinearMap.BilinForm.FormVariation.zeroMulEquiv`, `LinearMap.BilinForm.FormVariation.ofNormTwo`,
  `LinearMap.BilinForm.hypPlaneIntProd`, `LinearMap.BilinForm.hypPlaneFormVariationIntProd`,
  `LinearMap.BilinForm.zeroFormVariationIntProd`,
  `LinearMap.BilinForm.not_injective_toIsometryGroupHom_zero_int_prod`: functoriality, orthogonal
  stabilization, zero-form `Multiplicative` isomorphism, reflections, and `ℤ × ℤ` witnesses.
-/

@[expose] public section

/-! ### Part 1: Reflexive Dual Transpose and Dual Skew-Symmetric Maps -/

namespace LinearMap

section CommSemiring
variable {R P P₁ P₂ : Type*} [CommSemiring R]
  [AddCommMonoid P] [Module R P] [Module.IsReflexive R P]

private theorem eq_of_forall_dual_apply_eq {x y : P} (h : ∀ φ : Module.Dual R P, φ x = φ y) :
    x = y := (Module.evalEquiv R P).injective (LinearMap.ext h)

private theorem linearMap_ext_dual {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : M →ₗ[R] P} (h : ∀ m (φ : Module.Dual R P), φ (f m) = φ (g m)) : f = g :=
  LinearMap.ext fun m ↦ eq_of_forall_dual_apply_eq (h m)

/-- For a reflexive `R`-module `P`, the reflexive dual transpose `V* : Module.Dual R P →ₗ[R] P` of
`V : Module.Dual R P →ₗ[R] P`, defined via `(Module.evalEquiv R P).symm` and `Dual.transpose`. -/
noncomputable def dualToModuleTranspose (V : Module.Dual R P →ₗ[R] P) : Module.Dual R P →ₗ[R] P :=
  (Module.evalEquiv R P).symm.toLinearMap.comp (Module.Dual.transpose V)

/-- Explicit definition of `LinearMap.dualToModuleTranspose`. -/
theorem dualToModuleTranspose_def (V : Module.Dual R P →ₗ[R] P) :
    dualToModuleTranspose V =
      (Module.evalEquiv R P).symm.toLinearMap.comp (Module.Dual.transpose V) := rfl

/-- Pairing `φ` against `dualToModuleTranspose V ψ` swaps the two dual functionals to `ψ (V φ)`. -/
@[simp, grind =] theorem apply_dualToModuleTranspose (V : Module.Dual R P →ₗ[R] P)
    (φ ψ : Module.Dual R P) : φ (dualToModuleTranspose V ψ) = ψ (V φ) := by
  simp [dualToModuleTranspose_def, Module.Dual.transpose_apply]

/-- `LinearMap.dualToModuleTranspose` is an involution. -/
@[simp, grind =] theorem dualToModuleTranspose_dualToModuleTranspose (V : Module.Dual R P →ₗ[R] P) :
    dualToModuleTranspose (dualToModuleTranspose V) = V := linearMap_ext_dual fun _ _ ↦ by simp

/-- `LinearMap.dualToModuleTranspose` is injective on `Module.Dual R P →ₗ[R] P`. -/
theorem dualToModuleTranspose_injective :
    Function.Injective (dualToModuleTranspose (R := R) (P := P)) :=
  Function.Involutive.injective dualToModuleTranspose_dualToModuleTranspose

@[simp, grind =] theorem dualToModuleTranspose_eq_iff {V W : Module.Dual R P →ₗ[R] P} :
    dualToModuleTranspose V = dualToModuleTranspose W ↔ V = W :=
  dualToModuleTranspose_injective.eq_iff

@[simp, grind =] theorem dualToModuleTranspose_zero :
    dualToModuleTranspose (0 : Module.Dual R P →ₗ[R] P) = 0 := linearMap_ext_dual fun _ _ ↦ by simp

@[simp, grind =] theorem dualToModuleTranspose_eq_zero {V : Module.Dual R P →ₗ[R] P} :
    dualToModuleTranspose V = 0 ↔ V = 0 :=
  ⟨fun h ↦ dualToModuleTranspose_injective (h.trans dualToModuleTranspose_zero.symm),
    fun h ↦ by simp [h]⟩

@[simp, grind =] theorem dualToModuleTranspose_add (V W : Module.Dual R P →ₗ[R] P) :
    dualToModuleTranspose (V + W) = dualToModuleTranspose V + dualToModuleTranspose W :=
  linearMap_ext_dual fun _ _ ↦ by simp

@[simp, grind =] theorem dualToModuleTranspose_smul (c : R) (V : Module.Dual R P →ₗ[R] P) :
    dualToModuleTranspose (c • V) = c • dualToModuleTranspose V :=
  linearMap_ext_dual fun _ _ ↦ by simp

variable (R P) in
/-- `LinearMap.dualToModuleTranspose` bundled as a self-inverse `R`-linear equivalence. -/
noncomputable def dualToModuleTransposeEquiv :
    (Module.Dual R P →ₗ[R] P) ≃ₗ[R] (Module.Dual R P →ₗ[R] P) where
  toFun := dualToModuleTranspose; invFun := dualToModuleTranspose
  map_add' := dualToModuleTranspose_add; map_smul' := dualToModuleTranspose_smul
  left_inv := dualToModuleTranspose_dualToModuleTranspose
  right_inv := dualToModuleTranspose_dualToModuleTranspose

/-- Explicit underlying function of `LinearMap.dualToModuleTransposeEquiv`. -/
theorem dualToModuleTransposeEquiv_def :
    ⇑(dualToModuleTransposeEquiv R P) = dualToModuleTranspose := rfl

@[simp, grind =] theorem dualToModuleTransposeEquiv_apply (V : Module.Dual R P →ₗ[R] P) :
    dualToModuleTransposeEquiv R P V = dualToModuleTranspose V := rfl

@[simp, grind =] theorem dualToModuleTransposeEquiv_symm :
    (dualToModuleTransposeEquiv R P).symm = dualToModuleTransposeEquiv R P := rfl

/-- Sandwiching `V : P₁* →ₗ[R] P₁` between `f` and `Module.Dual.transpose g` swaps `f` and `g`. -/
theorem dualToModuleTranspose_comp_transpose
    [AddCommMonoid P₁] [Module R P₁] [Module.IsReflexive R P₁]
    [AddCommMonoid P₂] [Module R P₂] [Module.IsReflexive R P₂]
    (f g : P₁ →ₗ[R] P₂) (V : Module.Dual R P₁ →ₗ[R] P₁) :
    dualToModuleTranspose (f ∘ₗ V ∘ₗ Module.Dual.transpose g) =
      g ∘ₗ dualToModuleTranspose V ∘ₗ Module.Dual.transpose f :=
  linearMap_ext_dual fun ψ φ ↦ by
    simp only [coe_comp, Function.comp_apply, apply_dualToModuleTranspose]
    exact (apply_dualToModuleTranspose V (Module.Dual.transpose g φ)
      (Module.Dual.transpose f ψ)).symm

/-- Post-composing `V` with `f` dualizes to pre-composing `V*` with `Module.Dual.transpose f`. -/
theorem dualToModuleTranspose_comp_left (f : P →ₗ[R] P) (V : Module.Dual R P →ₗ[R] P) :
    dualToModuleTranspose (f ∘ₗ V) = dualToModuleTranspose V ∘ₗ Module.Dual.transpose f := by
  simpa [show Module.Dual.transpose (LinearMap.id : P →ₗ[R] P) = LinearMap.id from rfl] using
    dualToModuleTranspose_comp_transpose f LinearMap.id V

/-- Pre-composing `V` with `Module.Dual.transpose g` dualizes to post-composing `V*` with `g`. -/
theorem dualToModuleTranspose_comp_transpose_right (V : Module.Dual R P →ₗ[R] P) (g : P →ₗ[R] P) :
    dualToModuleTranspose (V ∘ₗ Module.Dual.transpose g) = g ∘ₗ dualToModuleTranspose V := by
  simpa [show Module.Dual.transpose (LinearMap.id : P →ₗ[R] P) = LinearMap.id from rfl] using
    dualToModuleTranspose_comp_transpose LinearMap.id g V

/-- Evaluating `φ : P*` on `V (α x)` equals `α x (dualToModuleTranspose V φ)`. -/
theorem apply_apply_bilinForm_eq (α : LinearMap.BilinForm R P) (V : Module.Dual R P →ₗ[R] P)
    (φ : Module.Dual R P) (x : P) : φ (V (α x)) = α x (dualToModuleTranspose V φ) :=
  (apply_dualToModuleTranspose V (α x) φ).symm

/-- For symmetric `α`, evaluating `φ : P*` on `V (α x)` equals `α (dualToModuleTranspose V φ) x`. -/
theorem apply_apply_bilinForm_eq_of_isSymm {α : LinearMap.BilinForm R P} (hα : α.IsSymm)
    (V : Module.Dual R P →ₗ[R] P) (φ : Module.Dual R P) (x : P) :
    φ (V (α x)) = α (dualToModuleTranspose V φ) x :=
  (apply_apply_bilinForm_eq α V φ x).trans (hα.eq x (dualToModuleTranspose V φ))

/-- For symmetric `α`, `dualToModuleTranspose` reverses triple products `V ∘ₗ α ∘ₗ W`. -/
theorem dualToModuleTranspose_comp_bilinForm_comp {α : LinearMap.BilinForm R P} (hα : α.IsSymm)
    (V W : Module.Dual R P →ₗ[R] P) :
    dualToModuleTranspose (V ∘ₗ α ∘ₗ W) =
      dualToModuleTranspose W ∘ₗ α ∘ₗ dualToModuleTranspose V :=
  linearMap_ext_dual fun ψ φ ↦ by
    simp only [coe_comp, Function.comp_apply, apply_dualToModuleTranspose]
    exact (apply_apply_bilinForm_eq α V ψ (W φ)).trans (hα.eq _ _)

/-- For symmetric `α`, `dualToModuleTranspose (V ∘ₗ α ∘ₗ W*) = W ∘ₗ α ∘ₗ V*`. -/
theorem dualToModuleTranspose_comp_bilinForm_comp_dualToModuleTranspose
    {α : LinearMap.BilinForm R P} (hα : α.IsSymm) (V W : Module.Dual R P →ₗ[R] P) :
    dualToModuleTranspose (V ∘ₗ α ∘ₗ dualToModuleTranspose W) =
      W ∘ₗ α ∘ₗ dualToModuleTranspose V := by
  rw [dualToModuleTranspose_comp_bilinForm_comp hα, dualToModuleTranspose_dualToModuleTranspose]
end CommSemiring

section CommRing
variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Module.IsReflexive R P]

@[simp, grind =] theorem dualToModuleTranspose_neg (V : Module.Dual R P →ₗ[R] P) :
    dualToModuleTranspose (-V) = -dualToModuleTranspose V :=
  map_neg (dualToModuleTransposeEquiv R P) V

@[simp, grind =] theorem dualToModuleTranspose_sub (V W : Module.Dual R P →ₗ[R] P) :
    dualToModuleTranspose (V - W) = dualToModuleTranspose V - dualToModuleTranspose W :=
  map_sub (dualToModuleTransposeEquiv R P) V W

variable (R P) in
/-- The `R`-submodule `{V : P* →ₗ[R] P | V + V* = 0}` of dual-skew-symmetric linear maps. -/
noncomputable def dualSkewSymmSubmodule : Submodule R (Module.Dual R P →ₗ[R] P) :=
  LinearMap.ker (LinearMap.id + (dualToModuleTransposeEquiv R P).toLinearMap)

/-- Explicit definition of `LinearMap.dualSkewSymmSubmodule`. -/
theorem dualSkewSymmSubmodule_def :
    dualSkewSymmSubmodule R P =
      LinearMap.ker (LinearMap.id + (dualToModuleTransposeEquiv R P).toLinearMap) := rfl

@[simp, grind =] theorem mem_dualSkewSymmSubmodule_iff {V : Module.Dual R P →ₗ[R] P} :
    V ∈ dualSkewSymmSubmodule R P ↔ V + dualToModuleTranspose V = 0 := Iff.rfl

/-- Membership in `dualSkewSymmSubmodule R P` is equivalent to `dualToModuleTranspose V = -V`. -/
theorem mem_dualSkewSymmSubmodule_iff_eq_neg {V : Module.Dual R P →ₗ[R] P} :
    V ∈ dualSkewSymmSubmodule R P ↔ dualToModuleTranspose V = -V := by
  rw [mem_dualSkewSymmSubmodule_iff, add_comm, add_eq_zero_iff_eq_neg]
end CommRing

end LinearMap

/-! ### Part 2: Form Variations `IsFormVariation` and Bundled `FormVariation` -/

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

section Reflexive
variable {R P P₁ P₂ : Type*} [CommRing R]
  [AddCommGroup P] [Module R P] [Module.IsReflexive R P]

/-- A linear map `V : Module.Dual R P →ₗ[R] P` is a *form variation* of `α` if
`V + V* = V ∘ₗ α ∘ₗ V*`, where `V* = LinearMap.dualToModuleTranspose V`. -/
def IsFormVariation (α : BilinForm R P) (V : Module.Dual R P →ₗ[R] P) : Prop :=
  V + LinearMap.dualToModuleTranspose V = V ∘ₗ α ∘ₗ LinearMap.dualToModuleTranspose V

/-- Explicit definition of `LinearMap.BilinForm.IsFormVariation`. -/
theorem isFormVariation_def (α : BilinForm R P) (V : Module.Dual R P →ₗ[R] P) :
    α.IsFormVariation V =
      (V + LinearMap.dualToModuleTranspose V = V ∘ₗ α ∘ₗ LinearMap.dualToModuleTranspose V) := rfl

/-- Characterization of `IsFormVariation` by the quadratic transpose equation. -/
@[grind =] theorem isFormVariation_iff {α : BilinForm R P} {V : Module.Dual R P →ₗ[R] P} :
    α.IsFormVariation V ↔
      V + LinearMap.dualToModuleTranspose V = V ∘ₗ α ∘ₗ LinearMap.dualToModuleTranspose V := Iff.rfl

/-- The zero map `0 : Module.Dual R P →ₗ[R] P` is a form variation of every bilinear form `α`. -/
@[simp] theorem isFormVariation_zero (α : BilinForm R P) : α.IsFormVariation 0 := by
  simp [isFormVariation_iff]

/-- For the zero bilinear form, `IsFormVariation 0 V` holds iff `V + V* = 0`. -/
@[simp, grind =] theorem isFormVariation_zero_left_iff {V : Module.Dual R P →ₗ[R] P} :
    (0 : BilinForm R P).IsFormVariation V ↔ V + LinearMap.dualToModuleTranspose V = 0 := by
  simp [isFormVariation_iff]

/-- Along any vector `v : P` with `α v v = 2`, `φ ↦ φ v • v` is a form variation of `α`. -/
theorem isFormVariation_toSpanSingleton_comp_eval {α : BilinForm R P} {v : P} (hv : α v v = 2) :
    α.IsFormVariation ((LinearMap.toSpanSingleton R P v).comp (Module.Dual.eval R P v)) := by
  let V := (LinearMap.toSpanSingleton R P v).comp (Module.Dual.eval R P v)
  have hV_symm : LinearMap.dualToModuleTranspose V = V :=
    LinearMap.ext fun _ ↦ (Module.evalEquiv R P).injective (LinearMap.ext fun _ ↦ by
      simp [V, mul_comm])
  rw [isFormVariation_iff, hV_symm]; ext φ
  simp only [V, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    Module.Dual.eval_apply, LinearMap.toSpanSingleton_apply, map_smul, hv, smul_smul, mul_two]
  rw [add_smul]

private theorem isFormVariation_sandwich
    [AddCommGroup P₁] [Module R P₁] [Module.IsReflexive R P₁]
    [AddCommGroup P₂] [Module R P₂] [Module.IsReflexive R P₂]
    {α₁ : BilinForm R P₁} {α₂ : BilinForm R P₂} {f : P₁ →ₗ[R] P₂}
    (hf : Module.Dual.transpose f ∘ₗ α₂ ∘ₗ f = α₁)
    {V : Module.Dual R P₁ →ₗ[R] P₁} (hV : α₁.IsFormVariation V) :
    α₂.IsFormVariation (f ∘ₗ V ∘ₗ Module.Dual.transpose f) := by
  rw [isFormVariation_iff, LinearMap.dualToModuleTranspose_comp_transpose f f V]; symm
  calc
    (f ∘ₗ V ∘ₗ Module.Dual.transpose f) ∘ₗ α₂ ∘ₗ
        (f ∘ₗ LinearMap.dualToModuleTranspose V ∘ₗ Module.Dual.transpose f)
      = f ∘ₗ (V ∘ₗ (Module.Dual.transpose f ∘ₗ α₂ ∘ₗ f) ∘ₗ LinearMap.dualToModuleTranspose V) ∘ₗ
          Module.Dual.transpose f := by simp only [LinearMap.comp_assoc]
    _ = f ∘ₗ V ∘ₗ Module.Dual.transpose f +
          f ∘ₗ LinearMap.dualToModuleTranspose V ∘ₗ Module.Dual.transpose f := by
        rw [hf, ← hV]; simp [LinearMap.add_comp, LinearMap.comp_add]

/-- Isometric equivalences transport form variations by conjugation `V ↦ ψ ∘ₗ V ∘ₗ ψᵀ`. -/
theorem IsometryEquiv.isFormVariation_comp_transpose
    [AddCommGroup P₁] [Module R P₁] [Module.IsReflexive R P₁]
    [AddCommGroup P₂] [Module R P₂] [Module.IsReflexive R P₂]
    {α₁ : BilinForm R P₁} {α₂ : BilinForm R P₂} (ψ : α₁.IsometryEquiv α₂)
    {V : Module.Dual R P₁ →ₗ[R] P₁} (hV : α₁.IsFormVariation V) :
    α₂.IsFormVariation ((ψ : P₁ ≃ₗ[R] P₂).toLinearMap ∘ₗ V ∘ₗ
      Module.Dual.transpose (ψ : P₁ ≃ₗ[R] P₂).toLinearMap) :=
  isFormVariation_sandwich (LinearMap.ext₂ fun x y ↦ ψ.map_app y x) hV
end Reflexive

section FiniteFree
variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
  [Module.Free R P] [Module.Finite R P]

/-- The bundled type `FV(P, α)` of form variations `V : Module.Dual R P →ₗ[R] P` of `α`. -/
structure FormVariation (α : BilinForm R P) where
  /-- The underlying `R`-linear map `Module.Dual R P →ₗ[R] P` of a form variation. -/
  toLinearMap : Module.Dual R P →ₗ[R] P
  /-- Proof that `toLinearMap` satisfies the form variation identity `V + V* = V ∘ₗ α ∘ₗ V*`. -/
  isFormVariation' : α.IsFormVariation toLinearMap

namespace FormVariation
variable {α : BilinForm R P}

/-- Coercion of a bundled `FormVariation α` to a function `Module.Dual R P → P`. -/
instance instFunLike : FunLike (FormVariation α) (Module.Dual R P) P where
  coe V := V.toLinearMap
  coe_injective V₁ V₂ h := by cases V₁; cases V₂; congr; exact DFunLike.coe_injective h

/-- Every `V : FormVariation α` satisfies `α.IsFormVariation V.toLinearMap`. -/
theorem isFormVariation (V : FormVariation α) : α.IsFormVariation V.toLinearMap :=
  V.isFormVariation'

/-- `FormVariation.toLinearMap` is injective. -/
theorem toLinearMap_injective : Function.Injective (toLinearMap (α := α)) :=
  fun _ _ h ↦ DFunLike.coe_injective congr(⇑$h)

@[simp, grind =] theorem toLinearMap_inj {V₁ V₂ : FormVariation α} :
    V₁.toLinearMap = V₂.toLinearMap ↔ V₁ = V₂ := toLinearMap_injective.eq_iff

/-- Two form variations are equal if they agree on every dual functional `φ : Module.Dual R P`. -/
@[ext] theorem ext {V₁ V₂ : FormVariation α} (h : ∀ φ, V₁ φ = V₂ φ) : V₁ = V₂ :=
  DFunLike.ext V₁ V₂ h

@[simp] theorem coe_toLinearMap (V : FormVariation α) : ⇑V.toLinearMap = V := rfl

/-- Pointwise evaluation of `V.toLinearMap` agrees with `V`. -/
theorem toLinearMap_apply (V : FormVariation α) (φ : Module.Dual R P) : V.toLinearMap φ = V φ := rfl

@[simp] theorem mk_apply (V : Module.Dual R P →ₗ[R] P) (hV : α.IsFormVariation V)
    (φ : Module.Dual R P) : (⟨V, hV⟩ : FormVariation α) φ = V φ := rfl

@[simp] theorem toLinearMap_mk (V : Module.Dual R P →ₗ[R] P) (hV : α.IsFormVariation V) :
    (⟨V, hV⟩ : FormVariation α).toLinearMap = V := rfl

@[simp, grind =] theorem map_zero (V : FormVariation α) : V 0 = 0 := V.toLinearMap.map_zero

@[simp, grind =] theorem map_add (V : FormVariation α) (φ ψ : Module.Dual R P) :
    V (φ + ψ) = V φ + V ψ := V.toLinearMap.map_add φ ψ

@[simp, grind =] theorem map_neg (V : FormVariation α) (φ : Module.Dual R P) :
    V (-φ) = -V φ := V.toLinearMap.map_neg φ

@[simp, grind =] theorem map_sub (V : FormVariation α) (φ ψ : Module.Dual R P) :
    V (φ - ψ) = V φ - V ψ := V.toLinearMap.map_sub φ ψ

@[simp, grind =] theorem map_smul (V : FormVariation α) (c : R) (φ : Module.Dual R P) :
    V (c • φ) = c • V φ := V.toLinearMap.map_smul c φ

/-- Forward form-variation equation `V + V* = V ∘ₗ α ∘ₗ V*` for `V : FormVariation α`. -/
theorem add_dualToModuleTranspose_eq (V : FormVariation α) :
    V.toLinearMap + LinearMap.dualToModuleTranspose V.toLinearMap =
      V.toLinearMap ∘ₗ α ∘ₗ LinearMap.dualToModuleTranspose V.toLinearMap := V.isFormVariation

/-! ### Part 3: Induced Endomorphisms, Group Structure, and Isometry Homomorphism -/

/-- The endomorphism `Ξ(V) = id - V ∘ₗ α : P →ₗ[R] P` associated with a form variation `V`. -/
def toEnd (V : FormVariation α) : P →ₗ[R] P := LinearMap.id - V.toLinearMap ∘ₗ α

/-- Explicit definition of `FormVariation.toEnd`. -/
theorem toEnd_def (V : FormVariation α) : V.toEnd = LinearMap.id - V.toLinearMap ∘ₗ α := rfl

@[simp, grind =] theorem toEnd_apply (V : FormVariation α) (x : P) : V.toEnd x = x - V (α x) := rfl

/-- The companion endomorphism `id - V* ∘ₗ α : P →ₗ[R] P`, inverse to `V.toEnd`. -/
noncomputable def dualEnd (V : FormVariation α) : P →ₗ[R] P :=
  LinearMap.id - LinearMap.dualToModuleTranspose V.toLinearMap ∘ₗ α

/-- Explicit definition of `FormVariation.dualEnd`. -/
theorem dualEnd_def (V : FormVariation α) :
    V.dualEnd = LinearMap.id - LinearMap.dualToModuleTranspose V.toLinearMap ∘ₗ α := rfl

@[simp, grind =] theorem dualEnd_apply (V : FormVariation α) (x : P) :
    V.dualEnd x = x - LinearMap.dualToModuleTranspose V.toLinearMap (α x) := rfl

/-- `V.toEnd` is a left inverse to `V.dualEnd`, i.e., `V.toEnd ∘ₗ V.dualEnd = id`. -/
@[simp, grind =] theorem toEnd_comp_dualEnd (V : FormVariation α) :
    V.toEnd ∘ₗ V.dualEnd = LinearMap.id := by
  have hsub : V.toEnd ∘ₗ V.dualEnd = LinearMap.id -
      (V.toLinearMap + LinearMap.dualToModuleTranspose V.toLinearMap -
        V.toLinearMap ∘ₗ α ∘ₗ LinearMap.dualToModuleTranspose V.toLinearMap) ∘ₗ α := by
    ext x; simp [toEnd_def, dualEnd_def, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  rw [hsub, V.add_dualToModuleTranspose_eq, sub_self, LinearMap.zero_comp, sub_zero]

/-- On a finite free `R`-module, `V.dualEnd` is also a left inverse to `V.toEnd`. -/
@[simp, grind =] theorem dualEnd_comp_toEnd (V : FormVariation α) :
    V.dualEnd ∘ₗ V.toEnd = LinearMap.id :=
  (LinearMap.comp_eq_id_comm R P).mp V.toEnd_comp_dualEnd

/-- `V.toEnd` maps `V* φ` to `-V φ` for every form variation `V`. -/
theorem toEnd_comp_dualToModuleTranspose (V : FormVariation α) :
    V.toEnd ∘ₗ LinearMap.dualToModuleTranspose V.toLinearMap = -V.toLinearMap := by
  rw [toEnd_def, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_assoc,
    ← V.add_dualToModuleTranspose_eq]; abel

/-- Coordinate-free simplification `-V.dualEnd ∘ₗ V.toLinearMap = V*` for any form variation `V`. -/
theorem neg_dualEnd_comp_toLinearMap (V : FormVariation α) :
    -V.dualEnd ∘ₗ V.toLinearMap = LinearMap.dualToModuleTranspose V.toLinearMap := by
  rw [← LinearMap.comp_neg, ← V.toEnd_comp_dualToModuleTranspose, ← LinearMap.comp_assoc,
    V.dualEnd_comp_toEnd, LinearMap.id_comp]

/-- Reversed form-variation equation `V + V* = V* ∘ₗ α ∘ₗ V` for `V : FormVariation α`. -/
theorem add_dualToModuleTranspose_eq_comp (V : FormVariation α) :
    V.toLinearMap + LinearMap.dualToModuleTranspose V.toLinearMap =
      LinearMap.dualToModuleTranspose V.toLinearMap ∘ₗ α ∘ₗ V.toLinearMap := by
  rw [show V.toLinearMap + LinearMap.dualToModuleTranspose V.toLinearMap =
    V.toLinearMap + (-V.dualEnd ∘ₗ V.toLinearMap) by rw [V.neg_dualEnd_comp_toLinearMap]]
  ext φ; simp [dualEnd_def, sub_eq_add_neg]
end FormVariation

/-- On a finite free `R`-module, any form variation `V` of `α` also satisfies
`V + V* = V* ∘ₗ α ∘ₗ V`. -/
theorem IsFormVariation.add_dualToModuleTranspose_eq_comp {α : BilinForm R P}
    {V : Module.Dual R P →ₗ[R] P} (hV : α.IsFormVariation V) :
    V + LinearMap.dualToModuleTranspose V = LinearMap.dualToModuleTranspose V ∘ₗ α ∘ₗ V :=
  (⟨V, hV⟩ : FormVariation α).add_dualToModuleTranspose_eq_comp

/-- On a finite free `R`-module, `IsFormVariation` is preserved by `dualToModuleTranspose`. -/
theorem IsFormVariation.dualToModuleTranspose {α : BilinForm R P}
    {V : Module.Dual R P →ₗ[R] P} (hV : α.IsFormVariation V) :
    α.IsFormVariation (LinearMap.dualToModuleTranspose V) := by
  rw [isFormVariation_iff, LinearMap.dualToModuleTranspose_dualToModuleTranspose, add_comm]
  exact hV.add_dualToModuleTranspose_eq_comp

/-- On a finite free `R`-module, `V*` is a form variation of `α` if and only if `V` is. -/
@[simp, grind =] theorem isFormVariation_dualToModuleTranspose_iff {α : BilinForm R P}
    {V : Module.Dual R P →ₗ[R] P} :
    α.IsFormVariation (LinearMap.dualToModuleTranspose V) ↔ α.IsFormVariation V :=
  ⟨fun h ↦ by simpa using h.dualToModuleTranspose, IsFormVariation.dualToModuleTranspose⟩

namespace FormVariation
variable {α : BilinForm R P}

/-- `V.toEnd` and `V.dualEnd` bundled as an `R`-linear automorphism `P ≃ₗ[R] P`. -/
noncomputable def toLinearEquiv (V : FormVariation α) : P ≃ₗ[R] P :=
  LinearEquiv.ofLinearMap V.toEnd V.dualEnd V.toEnd_comp_dualEnd V.dualEnd_comp_toEnd

/-- Explicit definition of `FormVariation.toLinearEquiv`. -/
theorem toLinearEquiv_def (V : FormVariation α) : V.toLinearEquiv =
    LinearEquiv.ofLinearMap V.toEnd V.dualEnd V.toEnd_comp_dualEnd V.dualEnd_comp_toEnd := rfl

@[simp, grind =] theorem toLinearEquiv_apply (V : FormVariation α) (x : P) :
    V.toLinearEquiv x = V.toEnd x := rfl

@[simp, grind =] theorem toLinearEquiv_symm_apply (V : FormVariation α) (x : P) :
    V.toLinearEquiv.symm x = V.dualEnd x := rfl

@[simp, grind =] theorem toLinearEquiv_toLinearMap (V : FormVariation α) :
    V.toLinearEquiv.toLinearMap = V.toEnd := rfl

@[simp, grind =] theorem toLinearEquiv_symm_toLinearMap (V : FormVariation α) :
    V.toLinearEquiv.symm.toLinearMap = V.dualEnd := rfl

/-- When `α : P →ₗ[R] Module.Dual R P` is surjective, `FormVariation.toEnd` is injective. -/
theorem toEnd_injective_of_surjective (hα : Function.Surjective α) :
    Function.Injective (toEnd (α := α)) := by
  intro V₁ V₂ h; ext φ; obtain ⟨x, rfl⟩ := hα φ; exact sub_right_inj.mp (LinearMap.congr_fun h x)

/-- The identity form variation `1 : FormVariation α`, with underlying linear map `0`. -/
instance instOne : One (FormVariation α) where one := ⟨0, isFormVariation_zero α⟩

/-- `FormVariation α` is inhabited by `1`. -/
instance instInhabited : Inhabited (FormVariation α) := ⟨1⟩

@[simp, grind =] theorem toLinearMap_one : (1 : FormVariation α).toLinearMap = 0 := rfl

@[simp, grind =] theorem one_apply (φ : Module.Dual R P) : (1 : FormVariation α) φ = 0 := rfl

@[simp, grind =] theorem toEnd_one : (1 : FormVariation α).toEnd = LinearMap.id := by ext x; simp

@[simp, grind =] theorem dualEnd_one : (1 : FormVariation α).dualEnd = LinearMap.id := by
  ext x; simp

/-- Closure of `IsFormVariation` under the inverse formula `-V.dualEnd ∘ₗ V.toLinearMap`. -/
theorem isFormVariation_inv (V : FormVariation α) :
    α.IsFormVariation (-V.dualEnd ∘ₗ V.toLinearMap) :=
  V.neg_dualEnd_comp_toLinearMap.symm ▸ V.isFormVariation.dualToModuleTranspose

/-- Group inversion `V⁻¹ = -V.dualEnd ∘ₗ V` on `FormVariation α`. -/
noncomputable instance instInv : Inv (FormVariation α) where
  inv V := ⟨-V.dualEnd ∘ₗ V.toLinearMap, isFormVariation_inv V⟩

@[simp, grind =] theorem toLinearMap_inv (V : FormVariation α) :
    (V⁻¹).toLinearMap = -V.dualEnd ∘ₗ V.toLinearMap := rfl

/-- `(V⁻¹).toLinearMap` coincides with `LinearMap.dualToModuleTranspose V.toLinearMap`. -/
theorem toLinearMap_inv_eq_dualToModuleTranspose (V : FormVariation α) :
    (V⁻¹).toLinearMap = LinearMap.dualToModuleTranspose V.toLinearMap :=
  V.neg_dualEnd_comp_toLinearMap

@[simp, grind =] theorem inv_apply (V : FormVariation α) (φ : Module.Dual R P) :
    (V⁻¹) φ = -V.dualEnd (V φ) := rfl

@[simp, grind =] theorem toEnd_inv (V : FormVariation α) : (V⁻¹).toEnd = V.dualEnd := by
  rw [toEnd_def, toLinearMap_inv_eq_dualToModuleTranspose, dualEnd_def]

@[simp, grind =] theorem dualEnd_inv (V : FormVariation α) : (V⁻¹).dualEnd = V.toEnd := by
  rw [dualEnd_def, toLinearMap_inv_eq_dualToModuleTranspose,
    LinearMap.dualToModuleTranspose_dualToModuleTranspose, toEnd_def]
end FormVariation

/-- The zero bilinear form is automatically symmetric as a `Fact` instance. -/
instance instFactIsSymmZero : Fact (0 : BilinForm R P).IsSymm := ⟨⟨fun _ _ ↦ by simp⟩⟩

/-- An orthogonal product of symmetric bilinear forms is symmetric as a `Fact` instance. -/
instance instFactIsSymmProd {Q : Type*} [AddCommGroup Q] [Module R Q]
    {α : BilinForm R P} {β : BilinForm R Q} [Fact α.IsSymm] [Fact β.IsSymm] :
    Fact (α.prod β).IsSymm := ⟨isSymm_prod_iff.mpr ⟨Fact.out, Fact.out⟩⟩

namespace FormVariation
section SymmetricGroup
variable {α : BilinForm R P} [Fact α.IsSymm]

/-- Closure of `IsFormVariation` under `V₁ + (id - V₁ ∘ₗ α) ∘ₗ V₂`. -/
theorem isFormVariation_mul (V₁ V₂ : FormVariation α) :
    α.IsFormVariation
      (V₁.toLinearMap + (LinearMap.id - V₁.toLinearMap ∘ₗ α) ∘ₗ V₂.toLinearMap) := by
  have hα : α.IsSymm := Fact.out
  let v₁ := V₁.toLinearMap; let v₂ := V₂.toLinearMap
  let v₁' := LinearMap.dualToModuleTranspose v₁; let v₂' := LinearMap.dualToModuleTranspose v₂
  have hv₁ (ψ : Module.Dual R P) : v₁ (α (v₁' ψ)) = v₁ ψ + v₁' ψ :=
    LinearMap.congr_fun V₁.add_dualToModuleTranspose_eq.symm ψ
  have hv₂ (ψ : Module.Dual R P) : v₂ (α (v₂' ψ)) = v₂ ψ + v₂' ψ :=
    LinearMap.congr_fun V₂.add_dualToModuleTranspose_eq.symm ψ
  have hw_eq : v₁ + (LinearMap.id - v₁ ∘ₗ α) ∘ₗ v₂ = v₁ + v₂ - v₁ ∘ₗ α ∘ₗ v₂ := by
    ext φ; simp [sub_eq_add_neg, add_assoc]
  have htr : LinearMap.dualToModuleTranspose (v₁ + (LinearMap.id - v₁ ∘ₗ α) ∘ₗ v₂) =
      v₁' + v₂' - v₂' ∘ₗ α ∘ₗ v₁' := by
    rw [hw_eq, LinearMap.dualToModuleTranspose_sub, LinearMap.dualToModuleTranspose_add,
      _root_.LinearMap.dualToModuleTranspose_comp_bilinForm_comp hα v₁ v₂]
  rw [isFormVariation_iff, htr, hw_eq]; ext φ
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
    _root_.map_add, _root_.map_sub, hv₁, hv₂]
  abel

/-- Group multiplication `V₁ * V₂ = V₁ + (id - V₁ ∘ₗ α) ∘ₗ V₂` on `FormVariation α`. -/
instance instMul : Mul (FormVariation α) where
  mul V₁ V₂ := ⟨V₁.toLinearMap + (LinearMap.id - V₁.toLinearMap ∘ₗ α) ∘ₗ V₂.toLinearMap,
    isFormVariation_mul V₁ V₂⟩

@[simp, grind =] theorem toLinearMap_mul (V₁ V₂ : FormVariation α) :
    (V₁ * V₂).toLinearMap =
      V₁.toLinearMap + (LinearMap.id - V₁.toLinearMap ∘ₗ α) ∘ₗ V₂.toLinearMap := rfl

/-- Expanded formula `(V₁ * V₂).toLinearMap = V₁ + V₂ - V₁ ∘ₗ α ∘ₗ V₂`. -/
theorem toLinearMap_mul_eq_sub (V₁ V₂ : FormVariation α) :
    (V₁ * V₂).toLinearMap =
      V₁.toLinearMap + V₂.toLinearMap - V₁.toLinearMap ∘ₗ α ∘ₗ V₂.toLinearMap := by
  ext φ; simp [sub_eq_add_neg, add_assoc]

@[simp, grind =] theorem mul_apply (V₁ V₂ : FormVariation α) (φ : Module.Dual R P) :
    (V₁ * V₂) φ = V₁ φ + V₁.toEnd (V₂ φ) := rfl

@[simp, grind =] theorem toEnd_mul (V₁ V₂ : FormVariation α) :
    (V₁ * V₂).toEnd = V₁.toEnd ∘ₗ V₂.toEnd := by
  ext x
  rw [LinearMap.coe_comp, Function.comp_apply, toEnd_apply, mul_apply, toEnd_apply, toEnd_apply,
    toEnd_apply, _root_.map_sub α, V₁.map_sub]
  abel

/-- Under `[Fact α.IsSymm]`, `FormVariation α` is a group under `V₁ * V₂ = V₁ + V₁.toEnd ∘ₗ V₂`
with identity `0` and inverse `-V.dualEnd ∘ₗ V`. -/
noncomputable instance instGroup : Group (FormVariation α) where
  mul_assoc V₁ V₂ V₃ := ext fun φ ↦ by
    simp only [mul_apply, toEnd_mul, LinearMap.coe_comp, Function.comp_apply, _root_.map_add,
      add_assoc]
  one_mul V := by ext φ; simp
  mul_one V := by ext φ; simp
  inv_mul_cancel V := by ext φ; simp [toEnd_inv]

/-- Intertwining identity `α ∘ₗ V.dualEnd = (Module.Dual.transpose V.toEnd) ∘ₗ α` for symmetric
`α`. -/
theorem comp_dualEnd_eq_transpose_toEnd_comp (V : FormVariation α) :
    α ∘ₗ V.dualEnd = (Module.Dual.transpose V.toEnd) ∘ₗ α := by
  have hα : α.IsSymm := Fact.out
  refine LinearMap.ext₂ fun x y ↦ ?_
  change (α (x - LinearMap.dualToModuleTranspose V.toLinearMap (α x))) y =
    (α x) (y - V.toLinearMap (α y))
  rw [_root_.map_sub α, LinearMap.sub_apply, _root_.map_sub (α x),
    hα.eq (LinearMap.dualToModuleTranspose V.toLinearMap (α x)) y,
    ← _root_.LinearMap.apply_apply_bilinForm_eq α V.toLinearMap (α x) y]

/-- For any `V : FormVariation α` of a symmetric bilinear form `α`, `V.toEnd` preserves `α`. -/
@[grind =] theorem apply_toEnd_toEnd (V : FormVariation α) (x y : P) :
    α (V.toEnd x) (V.toEnd y) = α x y := by
  have h : (Module.Dual.transpose V.toEnd) ∘ₗ α ∘ₗ V.toEnd = α := by
    rw [← LinearMap.comp_assoc, ← V.comp_dualEnd_eq_transpose_toEnd_comp,
      LinearMap.comp_assoc, V.dualEnd_comp_toEnd, LinearMap.comp_id]
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

/-- `V.toEnd` satisfies `TauCeti.BilinForm.IsIsometry α` for every `V : FormVariation α`. -/
theorem isIsometry_toEnd (V : FormVariation α) : TauCeti.BilinForm.IsIsometry α V.toEnd :=
  TauCeti.BilinForm.isIsometry_iff.mpr V.apply_toEnd_toEnd

/-- Self-isometry equivalence `V.toIsometryEquiv : α.IsometryEquiv α` induced by `V`. -/
noncomputable def toIsometryEquiv (V : FormVariation α) : α.IsometryEquiv α :=
  ⟨V.toLinearEquiv, V.apply_toEnd_toEnd⟩

/-- Explicit underlying linear equivalence of `FormVariation.toIsometryEquiv`. -/
theorem toIsometryEquiv_def (V : FormVariation α) :
    V.toIsometryEquiv.toLinearEquiv = V.toLinearEquiv := rfl

@[simp, grind =] theorem toIsometryEquiv_apply (V : FormVariation α) (x : P) :
    V.toIsometryEquiv x = V.toEnd x := rfl

@[simp, grind =] theorem toIsometryEquiv_symm_apply (V : FormVariation α) (x : P) :
    V.toIsometryEquiv.symm x = V.dualEnd x := rfl

@[simp, grind =] theorem toIsometryEquiv_one :
    (1 : FormVariation α).toIsometryEquiv = IsometryEquiv.refl α :=
  DFunLike.ext _ _ fun x ↦ show x - (1 : FormVariation α) (α x) = x by simp

@[simp, grind =] theorem toIsometryEquiv_mul (V₁ V₂ : FormVariation α) :
    (V₁ * V₂).toIsometryEquiv = V₂.toIsometryEquiv.trans V₁.toIsometryEquiv :=
  DFunLike.ext _ _ fun x ↦ by simp

@[simp, grind =] theorem toIsometryEquiv_inv (V : FormVariation α) :
    (V⁻¹).toIsometryEquiv = V.toIsometryEquiv.symm := DFunLike.ext _ _ fun x ↦ by simp

/-- The group homomorphism `Ξ : FormVariation α →* α.isometryGroup` sending `V` to
`V.toLinearEquiv` (`x ↦ x - V (α x)`). -/
noncomputable def toIsometryGroupHom : FormVariation α →* α.isometryGroup where
  toFun V := ⟨V.toLinearEquiv, mem_isometryGroup.mpr V.isIsometry_toEnd⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun x ↦ by simp)
  map_mul' V₁ V₂ := Subtype.ext (LinearEquiv.ext fun x ↦ by simp)

/-- Explicit underlying linear equivalence of `toIsometryGroupHom V`. -/
theorem toIsometryGroupHom_def (V : FormVariation α) :
    (toIsometryGroupHom V : P ≃ₗ[R] P) = V.toLinearEquiv := rfl

@[simp, grind =] theorem coe_toIsometryGroupHom_apply (V : FormVariation α) (x : P) :
    (toIsometryGroupHom V : P ≃ₗ[R] P) x = V.toEnd x := rfl

@[simp, grind =] theorem coe_toIsometryGroupHom_symm_apply (V : FormVariation α) (x : P) :
    (toIsometryGroupHom V : P ≃ₗ[R] P).symm x = V.dualEnd x := rfl

/-- When `α : P →ₗ[R] Module.Dual R P` is surjective, `toIsometryGroupHom` is injective. -/
theorem toIsometryGroupHom_injective_of_surjective (hα : Function.Surjective α) :
    Function.Injective (toIsometryGroupHom (α := α)) := by
  intro V₁ V₂ h
  exact toEnd_injective_of_surjective hα (LinearMap.ext fun x ↦
    DFunLike.congr_fun congr(($h : P ≃ₗ[R] P)) x)

/-- When `α` is a perfect pairing (`[α.IsPerfPair]`), `toIsometryGroupHom` is injective. -/
theorem toIsometryGroupHom_injective [α.IsPerfPair] :
    Function.Injective (toIsometryGroupHom (α := α)) :=
  toIsometryGroupHom_injective_of_surjective (IsPerfPair.bijective_left α).surjective
end SymmetricGroup
end FormVariation
end FiniteFree

/-! ### Part 4: Isometry Functoriality, Orthogonal Stabilization, and Zero-Form Skew-Symmetry -/

namespace FormVariation

/-- Conjugating `(V₁ * V₂).toLinearMap` by `f : P₁ →ₗ[R] P₂` satisfying `fᵀ ∘ₗ α₂ ∘ₗ f = α₁`
intertwines form-variation multiplication. -/
theorem comp_toLinearMap_mul_comp_transpose {R P₁ P₂ : Type*} [CommRing R]
    [AddCommGroup P₁] [Module R P₁] [Module.Free R P₁] [Module.Finite R P₁]
    [AddCommGroup P₂] [Module R P₂] [Module.Free R P₂] [Module.Finite R P₂]
    {α₁ : BilinForm R P₁} {α₂ : BilinForm R P₂} [Fact α₁.IsSymm] [Fact α₂.IsSymm]
    {f : P₁ →ₗ[R] P₂} (hf : Module.Dual.transpose f ∘ₗ α₂ ∘ₗ f = α₁)
    (V₁ V₂ : FormVariation α₁)
    (h₁ : α₂.IsFormVariation (f ∘ₗ V₁.toLinearMap ∘ₗ Module.Dual.transpose f))
    (h₂ : α₂.IsFormVariation (f ∘ₗ V₂.toLinearMap ∘ₗ Module.Dual.transpose f)) :
    f ∘ₗ (V₁ * V₂).toLinearMap ∘ₗ Module.Dual.transpose f =
      ((⟨f ∘ₗ V₁.toLinearMap ∘ₗ Module.Dual.transpose f, h₁⟩ : FormVariation α₂) *
        ⟨f ∘ₗ V₂.toLinearMap ∘ₗ Module.Dual.transpose f, h₂⟩).toLinearMap := by
  symm
  calc
    ((⟨f ∘ₗ V₁.toLinearMap ∘ₗ Module.Dual.transpose f, h₁⟩ : FormVariation α₂) *
      ⟨f ∘ₗ V₂.toLinearMap ∘ₗ Module.Dual.transpose f, h₂⟩).toLinearMap
      = (f ∘ₗ V₁.toLinearMap ∘ₗ Module.Dual.transpose f) +
          (f ∘ₗ V₂.toLinearMap ∘ₗ Module.Dual.transpose f) -
          f ∘ₗ (V₁.toLinearMap ∘ₗ (Module.Dual.transpose f ∘ₗ α₂ ∘ₗ f) ∘ₗ V₂.toLinearMap) ∘ₗ
            Module.Dual.transpose f := by
        rw [toLinearMap_mul_eq_sub, toLinearMap_mk, toLinearMap_mk]; simp [LinearMap.comp_assoc]
    _ = f ∘ₗ (V₁ * V₂).toLinearMap ∘ₗ Module.Dual.transpose f := by
        rw [hf, toLinearMap_mul_eq_sub]; exact LinearMap.ext fun _ ↦ by simp [sub_eq_add_neg]

section Functoriality
variable {R P₁ P₂ P₃ : Type*} [CommRing R]
  [AddCommGroup P₁] [Module R P₁] [Module.Free R P₁] [Module.Finite R P₁]
  [AddCommGroup P₂] [Module R P₂] [Module.Free R P₂] [Module.Finite R P₂]
  [AddCommGroup P₃] [Module R P₃] [Module.Free R P₃] [Module.Finite R P₃]
  {α₁ : BilinForm R P₁} {α₂ : BilinForm R P₂} {α₃ : BilinForm R P₃}
  [Fact α₁.IsSymm] [Fact α₂.IsSymm]

/-- An isometric equivalence `ψ : α₁.IsometryEquiv α₂` induces a group isomorphism
`FormVariation.congr ψ : FormVariation α₁ ≃* FormVariation α₂` given by `V ↦ ψ ∘ₗ V ∘ₗ ψᵀ`. -/
noncomputable def congr (ψ : α₁.IsometryEquiv α₂) : FormVariation α₁ ≃* FormVariation α₂ where
  toFun V := ⟨(ψ : P₁ ≃ₗ[R] P₂).toLinearMap ∘ₗ V.toLinearMap ∘ₗ
      Module.Dual.transpose (ψ : P₁ ≃ₗ[R] P₂).toLinearMap,
    ψ.isFormVariation_comp_transpose V.isFormVariation⟩
  invFun W := ⟨(ψ.symm : P₂ ≃ₗ[R] P₁).toLinearMap ∘ₗ W.toLinearMap ∘ₗ
      Module.Dual.transpose (ψ.symm : P₂ ≃ₗ[R] P₁).toLinearMap,
    ψ.symm.isFormVariation_comp_transpose W.isFormVariation⟩
  left_inv V := ext fun φ ↦ by
    simp only [mk_apply, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      IsometryEquiv.coe_toLinearEquiv, IsometryEquiv.symm_apply_apply]
    exact congrArg V (LinearMap.ext fun x ↦ by simp [Module.Dual.transpose_apply])
  right_inv W := ext fun φ ↦ by
    simp only [mk_apply, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      IsometryEquiv.coe_toLinearEquiv, IsometryEquiv.apply_symm_apply]
    exact congrArg W (LinearMap.ext fun x ↦ by simp [Module.Dual.transpose_apply])
  map_mul' V₁ V₂ := toLinearMap_injective <|
    comp_toLinearMap_mul_comp_transpose (LinearMap.ext₂ fun x y ↦ ψ.map_app y x) V₁ V₂ _ _

/-- Explicit underlying linear map of `FormVariation.congr ψ V`. -/
theorem congr_def (ψ : α₁.IsometryEquiv α₂) (V : FormVariation α₁) :
    (FormVariation.congr ψ V).toLinearMap = (ψ : P₁ ≃ₗ[R] P₂).toLinearMap ∘ₗ V.toLinearMap ∘ₗ
      Module.Dual.transpose (ψ : P₁ ≃ₗ[R] P₂).toLinearMap := rfl

@[simp, grind =] theorem congr_apply (ψ : α₁.IsometryEquiv α₂) (V : FormVariation α₁)
    (φ : Module.Dual R P₂) :
    FormVariation.congr ψ V φ = ψ (V (φ.comp (ψ : P₁ ≃ₗ[R] P₂).toLinearMap)) := rfl

@[simp, grind =] theorem congr_refl :
    FormVariation.congr (IsometryEquiv.refl α₁) = MulEquiv.refl (FormVariation α₁) := by
  ext V φ; rfl

@[simp, grind =] theorem congr_symm (ψ : α₁.IsometryEquiv α₂) :
    (FormVariation.congr ψ).symm = FormVariation.congr ψ.symm := rfl

/-- Functoriality of `FormVariation.congr` under composition `ψ₁₂.trans ψ₂₃`. -/
theorem congr_trans [Fact α₃.IsSymm] (ψ₁₂ : α₁.IsometryEquiv α₂) (ψ₂₃ : α₂.IsometryEquiv α₃) :
    FormVariation.congr (ψ₁₂.trans ψ₂₃) =
      (FormVariation.congr ψ₁₂).trans (FormVariation.congr ψ₂₃) := by ext V φ; rfl

/-- Equivariance of `FormVariation.toEnd` along `ψ : α₁.IsometryEquiv α₂`:
`(congr ψ V).toEnd = ψ ∘ₗ V.toEnd ∘ₗ ψ⁻¹`. -/
@[simp, grind =] theorem toEnd_congr (ψ : α₁.IsometryEquiv α₂) (V : FormVariation α₁) :
    (FormVariation.congr ψ V).toEnd =
      (ψ : P₁ ≃ₗ[R] P₂).toLinearMap ∘ₗ V.toEnd ∘ₗ (ψ.symm : P₂ ≃ₗ[R] P₁).toLinearMap := by
  ext x
  have hα : (α₂ x).comp (ψ : P₁ ≃ₗ[R] P₂).toLinearMap = α₁ (ψ.symm x) :=
    LinearMap.ext fun y ↦ by simpa using ψ.map_app y (ψ.symm x)
  simp [toEnd_apply, hα]

/-- Pointwise equivariance `(congr ψ V).toEnd x = ψ (V.toEnd (ψ.symm x))`. -/
theorem toEnd_congr_apply (ψ : α₁.IsometryEquiv α₂) (V : FormVariation α₁) (x : P₂) :
    (FormVariation.congr ψ V).toEnd x = ψ (V.toEnd (ψ.symm x)) :=
  DFunLike.congr_fun (toEnd_congr ψ V) x
end Functoriality

section OrthogonalProd
variable {R P Q : Type*} [CommRing R]
  [AddCommGroup P] [Module R P] [Module.Free R P] [Module.Finite R P]
  [AddCommGroup Q] [Module R Q] [Module.Free R Q] [Module.Finite R Q]
  {α : BilinForm R P} {β : BilinForm R Q}

/-- Extending `V : FormVariation α` by `0` on `Q` gives a form variation of `α.prod β`. -/
theorem isFormVariation_inlProd (V : FormVariation α) :
    (α.prod β).IsFormVariation
      (LinearMap.inl R P Q ∘ₗ V.toLinearMap ∘ₗ Module.Dual.transpose (LinearMap.inl R P Q)) :=
  isFormVariation_sandwich
    (LinearMap.ext₂ fun _ _ ↦ by simp [Module.Dual.transpose_apply]) V.isFormVariation

variable [Fact α.IsSymm] [Fact β.IsSymm]

/-- Orthogonal direct-sum stabilization `FormVariation α →* FormVariation (α.prod β)` extending a
form variation `V` on `P` by `0` on `Q`. -/
noncomputable def inlProd : FormVariation α →* FormVariation (α.prod β) where
  toFun V := ⟨LinearMap.inl R P Q ∘ₗ V.toLinearMap ∘ₗ Module.Dual.transpose (LinearMap.inl R P Q),
    isFormVariation_inlProd V⟩
  map_one' := ext fun φ ↦ by simp
  map_mul' V₁ V₂ := toLinearMap_injective <|
    comp_toLinearMap_mul_comp_transpose
      (LinearMap.ext₂ fun _ _ ↦ by simp [Module.Dual.transpose_apply]) V₁ V₂ _ _

/-- Explicit underlying linear map of `FormVariation.inlProd V`. -/
theorem inlProd_def (V : FormVariation α) :
    (inlProd (β := β) V).toLinearMap =
      LinearMap.inl R P Q ∘ₗ V.toLinearMap ∘ₗ Module.Dual.transpose (LinearMap.inl R P Q) := rfl

@[simp, grind =] theorem inlProd_apply (V : FormVariation α) (Φ : Module.Dual R (P × Q)) :
    inlProd (β := β) V Φ = (V (Φ.comp (LinearMap.inl R P Q)), 0) := rfl

/-- Orthogonal direct-sum stabilization `FormVariation.inlProd` is injective. -/
theorem inlProd_injective : Function.Injective (inlProd (α := α) (β := β)) := by
  intro V₁ V₂ h; ext φ
  have hcomp : (φ.comp (LinearMap.fst R P Q)).comp (LinearMap.inl R P Q) = φ :=
    LinearMap.ext fun _ ↦ rfl
  simpa only [inlProd_apply, hcomp] using
    congr_arg Prod.fst (DFunLike.congr_fun h (φ.comp (LinearMap.fst R P Q)))

/-- On `P × Q`, `(inlProd V).toEnd` acts as `V.toEnd` on `P` and as the identity on `Q`. -/
@[simp, grind =] theorem toEnd_inlProd (V : FormVariation α) :
    (inlProd (β := β) V).toEnd = LinearMap.prodMap V.toEnd LinearMap.id :=
  LinearMap.ext fun ⟨x, y⟩ ↦ by
    have hαx : ((α.prod β) (x, y)).comp (LinearMap.inl R P Q) = α x :=
      LinearMap.ext fun _ ↦ by simp
    simp [toEnd_apply, hαx]
end OrthogonalProd

section ZeroForm
variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
  [Module.Free R P] [Module.Finite R P]

@[simp, grind =] theorem toEnd_zero_form (V : FormVariation (0 : BilinForm R P)) :
    V.toEnd = LinearMap.id := by ext x; simp

@[simp, grind =] theorem dualEnd_zero_form (V : FormVariation (0 : BilinForm R P)) :
    V.dualEnd = LinearMap.id := by ext x; simp

/-- Canonical group isomorphism identifying `FormVariation (0 : BilinForm R P)` with
`Multiplicative (LinearMap.dualSkewSymmSubmodule R P)` (`{V // V + V* = 0}`). -/
noncomputable def zeroMulEquiv :
    FormVariation (0 : BilinForm R P) ≃* Multiplicative (LinearMap.dualSkewSymmSubmodule R P) where
  toFun V := Multiplicative.ofAdd
    ⟨V.toLinearMap, isFormVariation_zero_left_iff.mp V.isFormVariation⟩
  invFun W := ⟨(Multiplicative.toAdd W).1,
    isFormVariation_zero_left_iff.mpr (Multiplicative.toAdd W).2⟩
  left_inv V := rfl
  right_inv W := rfl
  map_mul' V₁ V₂ := Multiplicative.toAdd.injective (Subtype.ext (LinearMap.ext fun φ ↦ by simp))

/-- Explicit forward formula for `FormVariation.zeroMulEquiv`. -/
theorem zeroMulEquiv_def (V : FormVariation (0 : BilinForm R P)) :
    (Multiplicative.toAdd (zeroMulEquiv V)).1 = V.toLinearMap := rfl

@[simp, grind =] theorem coe_toAdd_zeroMulEquiv (V : FormVariation (0 : BilinForm R P)) :
    ((Multiplicative.toAdd (zeroMulEquiv V) : LinearMap.dualSkewSymmSubmodule R P) :
      Module.Dual R P →ₗ[R] P) = V.toLinearMap := rfl

@[simp, grind =] theorem toLinearMap_zeroMulEquiv_symm_ofAdd
    (W : LinearMap.dualSkewSymmSubmodule R P) :
    (zeroMulEquiv.symm (Multiplicative.ofAdd W)).toLinearMap = W.1 := rfl

/-- For the zero bilinear form, `FormVariation 0` is an abelian group. -/
theorem mul_comm_zero_form (V₁ V₂ : FormVariation (0 : BilinForm R P)) :
    V₁ * V₂ = V₂ * V₁ := zeroMulEquiv.injective (by simp [mul_comm])
end ZeroForm

/-! ### Part 5: Norm-2 Root Reflections, `[Nontrivial]` Witnesses, and Degeneracy Sharpness -/

section NormTwoReflection
variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
  [Module.Free R P] [Module.Finite R P]

/-- The rank-one form variation `φ ↦ φ v • v` along `v : P` with `α v v = 2`, whose induced
isometry `toEnd` is the reflection `x ↦ x - α x v • v`. -/
def ofNormTwo (α : BilinForm R P) (v : P) (hv : α v v = 2) : FormVariation α :=
  ⟨(LinearMap.toSpanSingleton R P v).comp (Module.Dual.eval R P v),
    isFormVariation_toSpanSingleton_comp_eval hv⟩

/-- Explicit underlying linear map of `FormVariation.ofNormTwo`. -/
theorem ofNormTwo_def (α : BilinForm R P) (v : P) (hv : α v v = 2) :
    (ofNormTwo α v hv).toLinearMap =
      (LinearMap.toSpanSingleton R P v).comp (Module.Dual.eval R P v) := rfl

@[simp, grind =] theorem ofNormTwo_apply (α : BilinForm R P) (v : P) (hv : α v v = 2)
    (φ : Module.Dual R P) : ofNormTwo α v hv φ = φ v • v := rfl

@[simp, grind =] theorem toEnd_ofNormTwo_apply (α : BilinForm R P) (v : P) (hv : α v v = 2)
    (x : P) : (ofNormTwo α v hv).toEnd x = x - α x v • v := rfl
end NormTwoReflection

end FormVariation

section ConcreteWitnessesIntProd

private theorem dual_int_prod_apply (φ : Module.Dual ℤ (ℤ × ℤ)) (p : ℤ × ℤ) :
    φ p = p.1 * φ (1, 0) + p.2 * φ (0, 1) := by
  conv_lhs => rw [show p = p.1 • ((1 : ℤ), (0 : ℤ)) + p.2 • ((0 : ℤ), (1 : ℤ)) by ext <;> simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Standard rank-`2` symmetric hyperbolic bilinear form `(x, y) ↦ x.1 * y.2 + x.2 * y.1` on
`ℤ × ℤ`. -/
def hypPlaneIntProd : BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun x y : ℤ × ℤ ↦ x.1 * y.2 + x.2 * y.1)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)

@[simp, grind =] theorem hypPlaneIntProd_apply (x y : ℤ × ℤ) :
    hypPlaneIntProd x y = x.1 * y.2 + x.2 * y.1 := rfl

/-- `hypPlaneIntProd` is symmetric. -/
theorem isSymm_hypPlaneIntProd : hypPlaneIntProd.IsSymm := ⟨fun x y ↦ by simp [add_comm, mul_comm]⟩

/-- `Fact` instance recording symmetry of `hypPlaneIntProd`. -/
instance instFactIsSymmHypPlaneIntProd : Fact hypPlaneIntProd.IsSymm := ⟨isSymm_hypPlaneIntProd⟩

/-- `hypPlaneIntProd` is a unimodular perfect pairing over `ℤ`. -/
instance instIsPerfPairHypPlaneIntProd : hypPlaneIntProd.IsPerfPair := by
  have hbij : Function.Bijective hypPlaneIntProd :=
    ⟨fun x y hxy ↦ Prod.ext (by simpa using DFunLike.congr_fun hxy (0, 1))
        (by simpa using DFunLike.congr_fun hxy (1, 0)),
      fun φ ↦ ⟨(φ (0, 1), φ (1, 0)), LinearMap.ext fun p ↦ by
        rw [hypPlaneIntProd_apply, dual_int_prod_apply φ p]; ring⟩⟩
  exact ⟨hbij, by
    rwa [show LinearMap.flip hypPlaneIntProd = hypPlaneIntProd from
      LinearMap.ext₂ fun x y ↦ isSymm_hypPlaneIntProd.eq y x]⟩

/-- Explicit nontrivial form variation `φ ↦ φ (1, 1) • (1, 1)` of `hypPlaneIntProd` on `ℤ × ℤ`. -/
def hypPlaneFormVariationIntProd : FormVariation hypPlaneIntProd :=
  FormVariation.ofNormTwo hypPlaneIntProd (1, 1) rfl

@[simp, grind =] theorem hypPlaneFormVariationIntProd_apply (φ : Module.Dual ℤ (ℤ × ℤ)) :
    hypPlaneFormVariationIntProd φ = φ (1, 1) • ((1 : ℤ), (1 : ℤ)) := rfl

/-- `hypPlaneFormVariationIntProd` is non-identity in `FormVariation hypPlaneIntProd`. -/
theorem hypPlaneFormVariationIntProd_ne_one : hypPlaneFormVariationIntProd ≠ 1 := by
  intro h; have h1 := congr_arg Prod.fst (DFunLike.congr_fun h (LinearMap.fst ℤ ℤ ℤ)); simp at h1

/-- `FormVariation hypPlaneIntProd` is a nontrivial group. -/
instance instNontrivialFormVariationHypPlaneIntProd :
    Nontrivial (FormVariation hypPlaneIntProd) :=
  ⟨⟨hypPlaneFormVariationIntProd, 1, hypPlaneFormVariationIntProd_ne_one⟩⟩

/-- `hypPlaneFormVariationIntProd.toEnd` acts nontrivially (`≠ LinearMap.id`) on `ℤ × ℤ`. -/
theorem toEnd_hypPlaneFormVariationIntProd_ne_id :
    hypPlaneFormVariationIntProd.toEnd ≠ LinearMap.id := by
  intro h; have h1 : (hypPlaneFormVariationIntProd.toEnd (1, 0)).1 = 1 := by rw [h]; rfl
  simp [FormVariation.toEnd_apply] at h1

/-- Concrete witness on `ℤ × ℤ` of a nontrivial form variation with `toEnd ≠ LinearMap.id`. -/
theorem exists_ne_one_and_toEnd_ne_id_hypPlaneIntProd :
    ∃ V : FormVariation hypPlaneIntProd, V ≠ 1 ∧ V.toEnd ≠ LinearMap.id :=
  ⟨hypPlaneFormVariationIntProd, hypPlaneFormVariationIntProd_ne_one,
    toEnd_hypPlaneFormVariationIntProd_ne_id⟩

/-- Negative non-tautology witness for `hypPlaneIntProd.IsFormVariation` on `ℤ × ℤ`. -/
theorem exists_not_isFormVariation_hypPlaneIntProd :
    ∃ V : Module.Dual ℤ (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ, ¬ hypPlaneIntProd.IsFormVariation V := by
  let V := (LinearMap.toSpanSingleton ℤ (ℤ × ℤ) (1, 0)).comp (Module.Dual.eval ℤ (ℤ × ℤ) (1, 0))
  refine ⟨V, fun h ↦ ?_⟩
  have heval := congr_arg (LinearMap.fst ℤ ℤ ℤ) (LinearMap.congr_fun h (LinearMap.fst ℤ ℤ ℤ))
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, map_add,
    LinearMap.apply_dualToModuleTranspose] at heval
  have hRHS : (hypPlaneIntProd (LinearMap.dualToModuleTranspose V (LinearMap.fst ℤ ℤ ℤ))) (1, 0) =
      (LinearMap.fst ℤ ℤ ℤ) (V (LinearMap.snd ℤ ℤ ℤ)) := by
    rw [isSymm_hypPlaneIntProd.eq, ← _root_.LinearMap.apply_apply_bilinForm_eq,
      show hypPlaneIntProd (1, 0) = LinearMap.snd ℤ ℤ ℤ from LinearMap.ext fun _ ↦ by simp]
  simp [V, hRHS] at heval

/-- The explicit dual-skew-symmetric linear map `φ ↦ (φ (0, 1), -φ (1, 0))` on `ℤ × ℤ`. -/
def skewMapIntProd : Module.Dual ℤ (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ :=
  (Module.Dual.eval ℤ (ℤ × ℤ) (0, 1)).prod (-Module.Dual.eval ℤ (ℤ × ℤ) (1, 0))

@[simp, grind =] theorem skewMapIntProd_apply (φ : Module.Dual ℤ (ℤ × ℤ)) :
    skewMapIntProd φ = (φ (0, 1), -φ (1, 0)) := rfl

/-- `skewMapIntProd` belongs to `LinearMap.dualSkewSymmSubmodule ℤ (ℤ × ℤ)`. -/
theorem mem_dualSkewSymmSubmodule_skewMapIntProd :
    skewMapIntProd ∈ LinearMap.dualSkewSymmSubmodule ℤ (ℤ × ℤ) := by
  rw [LinearMap.mem_dualSkewSymmSubmodule_iff]
  apply LinearMap.ext fun ψ ↦ (Module.evalEquiv ℤ (ℤ × ℤ)).injective (LinearMap.ext fun φ ↦ ?_)
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.add_apply,
    LinearMap.zero_apply, map_add, map_zero, LinearMap.apply_dualToModuleTranspose,
    skewMapIntProd_apply]
  rw [dual_int_prod_apply φ (ψ (0, 1), -ψ (1, 0)),
    dual_int_prod_apply ψ (φ (0, 1), -φ (1, 0))]; ring

/-- Negative non-tautology witness for `LinearMap.dualSkewSymmSubmodule ℤ (ℤ × ℤ)`. -/
theorem exists_not_mem_dualSkewSymmSubmodule_int_prod :
    ∃ V : Module.Dual ℤ (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ,
      V ∉ LinearMap.dualSkewSymmSubmodule ℤ (ℤ × ℤ) := by
  refine ⟨hypPlaneFormVariationIntProd.toLinearMap, fun h ↦ ?_⟩
  rw [LinearMap.mem_dualSkewSymmSubmodule_iff] at h
  have h1 : (LinearMap.fst ℤ ℤ ℤ) ((hypPlaneFormVariationIntProd.toLinearMap +
      LinearMap.dualToModuleTranspose hypPlaneFormVariationIntProd.toLinearMap)
      (LinearMap.fst ℤ ℤ ℤ)) = 0 := by rw [h]; simp
  simp only [map_add, LinearMap.add_apply, LinearMap.apply_dualToModuleTranspose,
    FormVariation.coe_toLinearMap, hypPlaneFormVariationIntProd_apply] at h1
  norm_num at h1

/-- Explicit nontrivial form variation of `(0 : BilinForm ℤ (ℤ × ℤ))` given by `skewMapIntProd`. -/
def zeroFormVariationIntProd : FormVariation (0 : BilinForm ℤ (ℤ × ℤ)) :=
  ⟨skewMapIntProd, isFormVariation_zero_left_iff.mpr mem_dualSkewSymmSubmodule_skewMapIntProd⟩

@[simp, grind =] theorem zeroFormVariationIntProd_apply (φ : Module.Dual ℤ (ℤ × ℤ)) :
    zeroFormVariationIntProd φ = (φ (0, 1), -φ (1, 0)) := rfl

/-- `zeroFormVariationIntProd` is non-identity (`≠ 1`). -/
theorem zeroFormVariationIntProd_ne_one : zeroFormVariationIntProd ≠ 1 := by
  intro h; have h1 := congr_arg Prod.fst (DFunLike.congr_fun h (LinearMap.snd ℤ ℤ ℤ)); simp at h1

/-- `FormVariation (0 : BilinForm ℤ (ℤ × ℤ))` is nontrivial. -/
instance instNontrivialFormVariationZeroIntProd :
    Nontrivial (FormVariation (0 : BilinForm ℤ (ℤ × ℤ))) :=
  ⟨⟨zeroFormVariationIntProd, 1, zeroFormVariationIntProd_ne_one⟩⟩

/-- `zeroFormVariationIntProd` induces `LinearMap.id`. -/
theorem toEnd_zeroFormVariationIntProd : zeroFormVariationIntProd.toEnd = LinearMap.id :=
  FormVariation.toEnd_zero_form zeroFormVariationIntProd

/-- Degeneracy sharpness witness on `ℤ × ℤ`: `∃ V ≠ 1` with `V.toEnd = LinearMap.id`. -/
theorem exists_ne_one_and_toEnd_eq_id_zero_int_prod :
    ∃ V : FormVariation (0 : BilinForm ℤ (ℤ × ℤ)), V ≠ 1 ∧ V.toEnd = LinearMap.id :=
  ⟨zeroFormVariationIntProd, zeroFormVariationIntProd_ne_one, toEnd_zeroFormVariationIntProd⟩

/-- Sharpness of surjectivity in `toIsometryGroupHom_injective_of_surjective`: for the degenerate
form `(0 : BilinForm ℤ (ℤ × ℤ))`, `FormVariation.toIsometryGroupHom` is not injective. -/
theorem not_injective_toIsometryGroupHom_zero_int_prod :
    ¬ Function.Injective (FormVariation.toIsometryGroupHom (α := (0 : BilinForm ℤ (ℤ × ℤ)))) :=
  fun hinj ↦ zeroFormVariationIntProd_ne_one (hinj (Subtype.ext (LinearEquiv.ext fun x ↦ by simp)))

end ConcreteWitnessesIntProd

end LinearMap.BilinForm
