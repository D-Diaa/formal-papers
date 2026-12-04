module

public import PaperLib.GroupTheory.SemidirectProduct.AffineSemidirect
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Diffeomorphism.Group

/-!
# Diffeomorphism--Function Semidirect-Product Groups and Affine Group `1`-Cocycles

This module formalizes the semidirect-product group `Diff^∞(M) ⋉ C^∞(M, 𝕜)` of smooth
self-diffeomorphisms acting by pullback on smooth `𝕜`-valued functions over a nontrivially normed
field `𝕜`, together with multiplicative bridges to `AffineSemidirectGroup` and Mathlib's
`SemidirectProduct`, left and right-pullback group `1`-cocycles, and their induced affine actions
under standard Lean axioms:

1. **Diffeomorphism--function semidirect-product group** (`DiffFuncSemidirect`): pairs `(φ, v)` in
   `Diff^∞(M) × C^∞(M, 𝕜)` with group law `(φ₁, v₁) * (φ₂, v₂) = (φ₁ ∘ φ₂, v₁ ∘ φ₂ + v₂)`,
   canonical homomorphisms `fstHom`, `sectionHom`, `inrHom`, the left pullback action on
   `C^∞(M, 𝕜)`, and multiplicative equivalences `equivAffineSemidirect` and
   `equivSemidirectProduct`.
2. **Group `1`-cocycles and affine actions** (`IsLeftGroupCocycle`, `IsRightPullbackCocycle`,
   `leftAffineAction`, `rightAffineAction`): equivalence under group inversion, action laws, and
   the linear scalar cocycle `linearScalarCocycle` on `DiffFuncSemidirect`.

## Main declarations

* `EulerPoincare.DiffFuncSemidirect`, `EulerPoincare.DiffFuncSemidirect.instGroup`,
  `EulerPoincare.DiffFuncSemidirect.fstHom`, `EulerPoincare.DiffFuncSemidirect.sectionHom`,
  `EulerPoincare.DiffFuncSemidirect.inrHom`,
  `EulerPoincare.DiffFuncSemidirect.instDistribMulAction`,
  `EulerPoincare.instDistribMulActionDiffeomorphContMDiffMap`,
  `EulerPoincare.DiffFuncSemidirect.equivAffineSemidirect`,
  `EulerPoincare.DiffFuncSemidirect.equivSemidirectProduct`.
* `EulerPoincare.IsLeftGroupCocycle`, `EulerPoincare.IsRightPullbackCocycle`,
  `EulerPoincare.isRightPullbackCocycle_iff_isLeftGroupCocycle_inv`,
  `EulerPoincare.leftAffineAction`, `EulerPoincare.rightAffineAction`,
  `EulerPoincare.linearScalarCocycle`,
  `EulerPoincare.isRightPullbackCocycle_linearScalarCocycle`,
  `EulerPoincare.rightAffineAction_linearScalarCocycle_inv`.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped Manifold ContDiff

namespace EulerPoincare

/-! ### 1. Diffeomorphism--function semidirect-product group -/

section DiffFuncSemidirect

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The diffeomorphism--function semidirect-product group `Diff^∞(M) ⋉ C^∞(M, 𝕜)`, consisting
of pairs `(φ, v)` where `φ` is a smooth self-diffeomorphism of `M` and `v` is a smooth `𝕜`-valued
function on `M`. -/
@[ext]
structure DiffFuncSemidirect where
  /-- The smooth self-diffeomorphism component. -/
  diff : M ≃ₘ^∞⟮I, I⟯ M
  /-- The advected smooth function component. -/
  fn : C^∞⟮I, M; 𝕜⟯

namespace DiffFuncSemidirect

variable {I M}

/-- Group structure on `DiffFuncSemidirect I M` with semidirect multiplication
`(φ₁, v₁) * (φ₂, v₂) = (φ₁ ∘ φ₂, v₁ ∘ φ₂ + v₂)`. -/
instance instGroup : Group (DiffFuncSemidirect I M) where
  mul g₁ g₂ := ⟨g₁.diff * g₂.diff, g₁.fn.comp g₂.diff.toContMDiffMap + g₂.fn⟩
  one := ⟨1, 0⟩
  inv g := ⟨g.diff⁻¹, -(g.fn.comp g.diff.symm.toContMDiffMap)⟩
  mul_assoc g₁ g₂ g₃ := by
    ext : 1
    · exact mul_assoc g₁.diff g₂.diff g₃.diff
    · ext x
      exact add_assoc _ _ _
  one_mul g := by
    ext : 1
    · exact one_mul g.diff
    · ext x
      exact zero_add _
  mul_one g := by
    ext : 1
    · exact mul_one g.diff
    · ext x
      exact add_zero _
  inv_mul_cancel g := by
    ext : 1
    · exact inv_mul_cancel g.diff
    · ext x
      change -(g.fn (g.diff.symm (g.diff x))) + g.fn x = 0
      rw [g.diff.symm_apply_apply, neg_add_cancel]

/-- Definitional formula for the identity element of `DiffFuncSemidirect I M`. -/
theorem one_def : (1 : DiffFuncSemidirect I M) = ⟨1, 0⟩ := rfl

/-- Definitional formula for multiplication in `DiffFuncSemidirect I M`. -/
theorem mul_def (g₁ g₂ : DiffFuncSemidirect I M) :
    g₁ * g₂ = ⟨g₁.diff * g₂.diff, g₁.fn.comp g₂.diff.toContMDiffMap + g₂.fn⟩ := rfl

/-- Definitional formula for inversion in `DiffFuncSemidirect I M`. -/
theorem inv_def (g : DiffFuncSemidirect I M) :
    g⁻¹ = ⟨g.diff⁻¹, -(g.fn.comp g.diff.symm.toContMDiffMap)⟩ := rfl

/-- The diffeomorphism component of a product is the product of the diffeomorphisms. -/
@[simp, grind =]
theorem mul_diff (g₁ g₂ : DiffFuncSemidirect I M) : (g₁ * g₂).diff = g₁.diff * g₂.diff := rfl

/-- The function component of `(φ₁, v₁) * (φ₂, v₂)` is `v₁ ∘ φ₂ + v₂`. -/
@[simp, grind =]
theorem mul_fn (g₁ g₂ : DiffFuncSemidirect I M) :
    (g₁ * g₂).fn = g₁.fn.comp g₂.diff.toContMDiffMap + g₂.fn := rfl

/-- The diffeomorphism component of the identity element is `1`. -/
@[simp, grind =]
theorem one_diff : (1 : DiffFuncSemidirect I M).diff = 1 := rfl

/-- The function component of the identity element is `0`. -/
@[simp, grind =]
theorem one_fn : (1 : DiffFuncSemidirect I M).fn = 0 := rfl

/-- The diffeomorphism component of `g⁻¹` is `g.diff⁻¹`. -/
@[simp, grind =]
theorem inv_diff (g : DiffFuncSemidirect I M) : g⁻¹.diff = g.diff⁻¹ := rfl

/-- The function component of `(φ, v)⁻¹` is `-(v ∘ φ⁻¹)`. -/
@[simp, grind =]
theorem inv_fn (g : DiffFuncSemidirect I M) :
    g⁻¹.fn = -(g.fn.comp g.diff.symm.toContMDiffMap) := rfl

/-- The diffeomorphism component of `g ^ n` is `g.diff ^ n`. -/
@[simp, grind =]
theorem pow_diff (g : DiffFuncSemidirect I M) (n : ℕ) : (g ^ n).diff = g.diff ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, mul_diff, ih]

variable (I M) in
/-- The canonical projection homomorphism `Diff^∞(M) ⋉ C^∞(M, 𝕜) →* Diff^∞(M)`. -/
@[expose] def fstHom : DiffFuncSemidirect I M →* (M ≃ₘ^∞⟮I, I⟯ M) where
  toFun g := g.diff
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `fstHom` on `g` returns `g.diff`. -/
@[simp, grind =]
theorem fstHom_apply (g : DiffFuncSemidirect I M) : fstHom I M g = g.diff := rfl

variable (I M) in
/-- The canonical splitting section `Diff^∞(M) →* Diff^∞(M) ⋉ C^∞(M, 𝕜)` sending `φ` to
`(φ, 0)`. -/
@[expose] def sectionHom : (M ≃ₘ^∞⟮I, I⟯ M) →* DiffFuncSemidirect I M where
  toFun φ := ⟨φ, 0⟩
  map_one' := rfl
  map_mul' _ _ := by
    ext : 1
    · rfl
    · ext x; simp

/-- Evaluation of `sectionHom` on `φ` returns `⟨φ, 0⟩`. -/
@[simp, grind =]
theorem sectionHom_apply (φ : M ≃ₘ^∞⟮I, I⟯ M) : sectionHom I M φ = ⟨φ, 0⟩ := rfl

/-- `sectionHom` is a right inverse to `fstHom`. -/
@[simp, grind =]
theorem fstHom_sectionHom (φ : M ≃ₘ^∞⟮I, I⟯ M) : fstHom I M (sectionHom I M φ) = φ := rfl

/-- The canonical projection `fstHom` is surjective. -/
theorem fstHom_surjective : Function.Surjective (fstHom I M) :=
  fun φ ↦ ⟨sectionHom I M φ, fstHom_sectionHom φ⟩

/-- The splitting section `sectionHom` is injective. -/
theorem sectionHom_injective : Function.Injective (sectionHom I M) :=
  fun φ₁ φ₂ h ↦ by simpa using congrArg (fstHom I M) h

variable (I M) in
/-- The canonical normal-subgroup embedding `Multiplicative C^∞(M, 𝕜) →* Diff^∞(M) ⋉ C^∞(M, 𝕜)`
sending `v` to `(1, v)`. -/
@[expose] def inrHom : Multiplicative C^∞⟮I, M; 𝕜⟯ →* DiffFuncSemidirect I M where
  toFun v := ⟨1, Multiplicative.toAdd v⟩
  map_one' := rfl
  map_mul' v₁ v₂ := by
    ext : 1
    · simp
    · ext x; simp [toAdd_mul]

/-- Evaluation of `inrHom` on `v` returns `⟨1, Multiplicative.toAdd v⟩`. -/
@[simp, grind =]
theorem inrHom_apply (v : Multiplicative C^∞⟮I, M; 𝕜⟯) :
    inrHom I M v = ⟨1, Multiplicative.toAdd v⟩ := rfl

/-- Composing `inrHom` with `fstHom` yields the trivial homomorphism. -/
@[simp, grind =]
theorem fstHom_inrHom (v : Multiplicative C^∞⟮I, M; 𝕜⟯) : fstHom I M (inrHom I M v) = 1 := rfl

/-- The normal-subgroup inclusion `inrHom` is injective. -/
theorem inrHom_injective : Function.Injective (inrHom I M) := by
  intro v₁ v₂ h
  have hfn := congrArg DiffFuncSemidirect.fn h
  simpa using Multiplicative.toAdd.injective hfn

/-- Left pullback action `(φ, v) • f = f ∘ φ⁻¹` of `DiffFuncSemidirect I M` on `C^∞(M, 𝕜)`. -/
instance instDistribMulAction : DistribMulAction (DiffFuncSemidirect I M) C^∞⟮I, M; 𝕜⟯ where
  smul g f := f.comp g.diff.symm.toContMDiffMap
  one_smul f := by
    ext x
    change f ((1 : M ≃ₘ^∞⟮I, I⟯ M).symm x) = f x
    rw [Diffeomorph.one_def, Diffeomorph.symm_refl]
    rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- Definitional formula for the left action `(φ, v) • f = f ∘ φ⁻¹` on smooth functions. -/
theorem smul_def (g : DiffFuncSemidirect I M) (f : C^∞⟮I, M; 𝕜⟯) :
    g • f = f.comp g.diff.symm.toContMDiffMap := rfl

/-- Pointwise evaluation of the left action `(φ, v) • f` at `x` is `f (φ⁻¹ x)`. -/
@[simp, grind =]
theorem smul_apply (g : DiffFuncSemidirect I M) (f : C^∞⟮I, M; 𝕜⟯) (x : M) :
    (g • f) x = f (g.diff.symm x) := rfl

/-- Pointwise evaluation of the inverse action `(φ, v)⁻¹ • f` at `x` is `f (φ x)`. -/
theorem inv_smul_apply (g : DiffFuncSemidirect I M) (f : C^∞⟮I, M; 𝕜⟯) (x : M) :
    (g⁻¹ • f) x = f (g.diff x) := by
  rw [smul_apply, inv_diff, Diffeomorph.inv_def]
  rfl

/-- Bundled pullback identity `g⁻¹ • f = f ∘ g.diff`. -/
theorem inv_smul_eq_comp (g : DiffFuncSemidirect I M) (f : C^∞⟮I, M; 𝕜⟯) :
    g⁻¹ • f = f.comp g.diff.toContMDiffMap := by
  ext x
  exact inv_smul_apply g f x

end DiffFuncSemidirect

section SemidirectBridges

variable {I M}

/-- Left pullback action `φ • f = f ∘ φ⁻¹` of `M ≃ₘ^∞⟮I, I⟯ M` on `C^∞⟮I, M; 𝕜⟯`. -/
scoped instance instDistribMulActionDiffeomorphContMDiffMap :
    DistribMulAction (M ≃ₘ^∞⟮I, I⟯ M) C^∞⟮I, M; 𝕜⟯ where
  smul φ f := f.comp φ.symm.toContMDiffMap
  one_smul f := by
    ext x
    change f ((1 : M ≃ₘ^∞⟮I, I⟯ M).symm x) = f x
    rw [Diffeomorph.one_def, Diffeomorph.symm_refl]
    rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- Pointwise evaluation of the pullback action `φ • f = f ∘ φ⁻¹`. -/
@[simp, grind =]
theorem diffeomorph_smul_contMDiffMap_apply (φ : M ≃ₘ^∞⟮I, I⟯ M) (f : C^∞⟮I, M; 𝕜⟯) (x : M) :
    (φ • f) x = f (φ.symm x) := rfl

variable (I M)

/-- Canonical multiplicative equivalence between `DiffFuncSemidirect I M` and
`AffineSemidirectGroup (M ≃ₘ^∞⟮I, I⟯ M) C^∞⟮I, M; 𝕜⟯` sending `(φ, v)` to `(φ, φ • v)`. -/
@[expose] def DiffFuncSemidirect.equivAffineSemidirect :
    DiffFuncSemidirect I M ≃* AffineSemidirectGroup (M ≃ₘ^∞⟮I, I⟯ M) C^∞⟮I, M; 𝕜⟯ where
  toFun g := ⟨g.diff, g.diff • g.fn⟩
  invFun a := ⟨a.levi, a.levi⁻¹ • a.rad⟩
  left_inv g := by
    ext : 1
    · rfl
    · exact inv_smul_smul g.diff g.fn
  right_inv a := by
    ext : 1
    · rfl
    · exact smul_inv_smul a.levi a.rad
  map_mul' g₁ g₂ := by
    ext : 1
    · rfl
    · ext x
      simp only [DiffFuncSemidirect.mul_diff, DiffFuncSemidirect.mul_fn,
        AffineSemidirectGroup.mul_rad,
        ContMDiffMap.coe_add, Pi.add_apply, diffeomorph_smul_contMDiffMap_apply,
        ContMDiffMap.comp_apply, Diffeomorph.coe_coe]
      change g₁.fn (g₂.diff ((g₁.diff * g₂.diff).symm x)) +
          g₂.fn ((g₁.diff * g₂.diff).symm x) =
        g₁.fn (g₁.diff.symm x) + g₂.fn (g₂.diff.symm (g₁.diff.symm x))
      have hsymm : (g₁.diff * g₂.diff).symm x = g₂.diff.symm (g₁.diff.symm x) := rfl
      rw [hsymm, g₂.diff.apply_symm_apply]

/-- Definitional unfolding of `DiffFuncSemidirect.equivAffineSemidirect`. -/
theorem DiffFuncSemidirect.equivAffineSemidirect_def (g : DiffFuncSemidirect I M) :
    DiffFuncSemidirect.equivAffineSemidirect I M g = ⟨g.diff, g.diff • g.fn⟩ := rfl

/-- Forward evaluation of `DiffFuncSemidirect.equivAffineSemidirect`. -/
@[simp, grind =]
theorem DiffFuncSemidirect.equivAffineSemidirect_apply (g : DiffFuncSemidirect I M) :
    DiffFuncSemidirect.equivAffineSemidirect I M g = ⟨g.diff, g.diff • g.fn⟩ := rfl

/-- Inverse evaluation of `DiffFuncSemidirect.equivAffineSemidirect`. -/
@[simp, grind =]
theorem DiffFuncSemidirect.equivAffineSemidirect_symm_apply
    (a : AffineSemidirectGroup (M ≃ₘ^∞⟮I, I⟯ M) C^∞⟮I, M; 𝕜⟯) :
    (DiffFuncSemidirect.equivAffineSemidirect I M).symm a = ⟨a.levi, a.levi⁻¹ • a.rad⟩ := rfl

/-- Canonical multiplicative equivalence between `DiffFuncSemidirect I M` and Mathlib's
`SemidirectProduct`, `Multiplicative C^∞⟮I, M; 𝕜⟯ ⋊[...] (M ≃ₘ^∞⟮I, I⟯ M)`. -/
@[expose] def DiffFuncSemidirect.equivSemidirectProduct :
    DiffFuncSemidirect I M ≃*
      Multiplicative C^∞⟮I, M; 𝕜⟯ ⋊[AffineSemidirectGroup.mulAutMultiplicativeHom
        (M ≃ₘ^∞⟮I, I⟯ M) C^∞⟮I, M; 𝕜⟯] (M ≃ₘ^∞⟮I, I⟯ M) :=
  (DiffFuncSemidirect.equivAffineSemidirect I M).trans
    (AffineSemidirectGroup.equivSemidirectProduct (M ≃ₘ^∞⟮I, I⟯ M) C^∞⟮I, M; 𝕜⟯)

/-- Definitional unfolding of `DiffFuncSemidirect.equivSemidirectProduct`. -/
theorem DiffFuncSemidirect.equivSemidirectProduct_def (g : DiffFuncSemidirect I M) :
    DiffFuncSemidirect.equivSemidirectProduct I M g =
      ⟨Multiplicative.ofAdd (g.diff • g.fn), g.diff⟩ := rfl

/-- Forward evaluation of `DiffFuncSemidirect.equivSemidirectProduct`. -/
@[simp, grind =]
theorem DiffFuncSemidirect.equivSemidirectProduct_apply (g : DiffFuncSemidirect I M) :
    DiffFuncSemidirect.equivSemidirectProduct I M g =
      ⟨Multiplicative.ofAdd (g.diff • g.fn), g.diff⟩ := rfl

/-- Inverse evaluation of `DiffFuncSemidirect.equivSemidirectProduct`. -/
@[simp, grind =]
theorem DiffFuncSemidirect.equivSemidirectProduct_symm_apply
    (p : Multiplicative C^∞⟮I, M; 𝕜⟯ ⋊[AffineSemidirectGroup.mulAutMultiplicativeHom
      (M ≃ₘ^∞⟮I, I⟯ M) C^∞⟮I, M; 𝕜⟯] (M ≃ₘ^∞⟮I, I⟯ M)) :
    (DiffFuncSemidirect.equivSemidirectProduct I M).symm p =
      ⟨p.right, p.right⁻¹ • Multiplicative.toAdd p.left⟩ := rfl

end SemidirectBridges

end DiffFuncSemidirect

/-! ### 2. Group `1`-cocycles, affine actions, and linear scalar cocycle -/

section GroupCocycles

/-- A map `c : G → W` is a left group `1`-cocycle if `c (g₁ * g₂) = g₁ • c g₂ + c g₁` for all
`g₁, g₂ ∈ G`. -/
def IsLeftGroupCocycle (G W : Type*) [Group G] [AddCommGroup W] [DistribMulAction G W]
    (c : G → W) : Prop :=
  ∀ g₁ g₂ : G, c (g₁ * g₂) = g₁ • c g₂ + c g₁

/-- A map `c : G → W` is a right-pullback group `1`-cocycle if
`c (g₁ * g₂) = g₂⁻¹ • c g₁ + c g₂` for all `g₁, g₂ ∈ G`. -/
def IsRightPullbackCocycle (G W : Type*) [Group G] [AddCommGroup W] [DistribMulAction G W]
    (c : G → W) : Prop :=
  ∀ g₁ g₂ : G, c (g₁ * g₂) = g₂⁻¹ • c g₁ + c g₂

/-- Definitional unfolding of `IsLeftGroupCocycle`. -/
theorem isLeftGroupCocycle_def {G W : Type*} [Group G] [AddCommGroup W] [DistribMulAction G W]
    (c : G → W) :
    IsLeftGroupCocycle G W c ↔ ∀ g₁ g₂ : G, c (g₁ * g₂) = g₁ • c g₂ + c g₁ := Iff.rfl

/-- Equivalence characterization of `IsLeftGroupCocycle`. -/
@[simp, grind =]
theorem isLeftGroupCocycle_iff {G W : Type*} [Group G] [AddCommGroup W] [DistribMulAction G W]
    (c : G → W) :
    IsLeftGroupCocycle G W c ↔ ∀ g₁ g₂ : G, c (g₁ * g₂) = g₁ • c g₂ + c g₁ := Iff.rfl

/-- Definitional unfolding of `IsRightPullbackCocycle`. -/
theorem isRightPullbackCocycle_def {G W : Type*} [Group G] [AddCommGroup W] [DistribMulAction G W]
    (c : G → W) :
    IsRightPullbackCocycle G W c ↔ ∀ g₁ g₂ : G, c (g₁ * g₂) = g₂⁻¹ • c g₁ + c g₂ := Iff.rfl

/-- Equivalence characterization of `IsRightPullbackCocycle`. -/
@[simp, grind =]
theorem isRightPullbackCocycle_iff {G W : Type*} [Group G] [AddCommGroup W] [DistribMulAction G W]
    (c : G → W) :
    IsRightPullbackCocycle G W c ↔ ∀ g₁ g₂ : G, c (g₁ * g₂) = g₂⁻¹ • c g₁ + c g₂ := Iff.rfl

/-- A map `c` is a right-pullback `1`-cocycle if and only if `g ↦ c g⁻¹` is a left `1`-cocycle. -/
theorem isRightPullbackCocycle_iff_isLeftGroupCocycle_inv
    {G W : Type*} [Group G] [AddCommGroup W] [DistribMulAction G W] (c : G → W) :
    IsRightPullbackCocycle G W c ↔ IsLeftGroupCocycle G W (fun g ↦ c g⁻¹) := by
  constructor
  · intro hc g₁ g₂
    change c (g₁ * g₂)⁻¹ = g₁ • c g₂⁻¹ + c g₁⁻¹
    rw [mul_inv_rev, hc g₂⁻¹ g₁⁻¹, inv_inv]
  · intro hc g₁ g₂
    have h : c (g₂⁻¹ * g₁⁻¹)⁻¹ = g₂⁻¹ • c g₁⁻¹⁻¹ + c g₂⁻¹⁻¹ := hc g₂⁻¹ g₁⁻¹
    rwa [← mul_inv_rev, inv_inv, inv_inv, inv_inv] at h

/-- Every left group `1`-cocycle sends `1` to `0`. -/
theorem IsLeftGroupCocycle.map_one {G W : Type*} [Group G] [AddCommGroup W]
    [DistribMulAction G W] {c : G → W} (hc : IsLeftGroupCocycle G W c) : c 1 = 0 := by
  have h := hc 1 1
  rw [mul_one, one_smul] at h
  exact add_left_cancel (a := c 1) (by rw [← h, add_zero])

/-- Every left group `1`-cocycle satisfies `c g⁻¹ = -(g⁻¹ • c g)`. -/
theorem IsLeftGroupCocycle.map_inv {G W : Type*} [Group G] [AddCommGroup W]
    [DistribMulAction G W] {c : G → W} (hc : IsLeftGroupCocycle G W c) (g : G) :
    c g⁻¹ = -(g⁻¹ • c g) := by
  have h := hc g g⁻¹
  rw [mul_inv_cancel, hc.map_one] at h
  have h1 : g • c g⁻¹ = -c g := eq_neg_of_add_eq_zero_left h.symm
  calc
    c g⁻¹ = g⁻¹ • (g • c g⁻¹) := (inv_smul_smul g (c g⁻¹)).symm
    _ = -(g⁻¹ • c g) := by rw [h1, smul_neg]

/-- Every right-pullback `1`-cocycle sends `1` to `0`. -/
theorem IsRightPullbackCocycle.map_one {G W : Type*} [Group G] [AddCommGroup W]
    [DistribMulAction G W] {c : G → W} (hc : IsRightPullbackCocycle G W c) : c 1 = 0 := by
  have h := hc 1 1
  rw [mul_one, inv_one, one_smul] at h
  exact add_left_cancel (a := c 1) (by rw [← h, add_zero])

/-- Every right-pullback `1`-cocycle satisfies `c g⁻¹ = -(g • c g)`. -/
theorem IsRightPullbackCocycle.map_inv {G W : Type*} [Group G] [AddCommGroup W]
    [DistribMulAction G W] {c : G → W} (hc : IsRightPullbackCocycle G W c) (g : G) :
    c g⁻¹ = -(g • c g) := by
  have h := hc g g⁻¹
  rw [mul_inv_cancel, hc.map_one, inv_inv] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- The left affine action induced by a map `c : G → W`: `Φ^L_g(w) = g • w + c g`. -/
@[expose] def leftAffineAction {G W : Type*} [Add W] [SMul G W] (c : G → W) : G → W → W :=
  fun g w ↦ g • w + c g

/-- The right affine action induced by a map `c : G → W`: `Φ^R_g(w) = g⁻¹ • w + c g`. -/
@[expose] def rightAffineAction {G W : Type*} [Group G] [Add W] [SMul G W] (c : G → W) :
    G → W → W :=
  fun g w ↦ g⁻¹ • w + c g

/-- Definitional formula for `leftAffineAction`. -/
theorem leftAffineAction_def {G W : Type*} [Add W] [SMul G W] (c : G → W) :
    leftAffineAction c = fun g w ↦ g • w + c g := rfl

/-- Evaluation of `leftAffineAction`. -/
@[simp, grind =]
theorem leftAffineAction_apply {G W : Type*} [Add W] [SMul G W] (c : G → W) (g : G) (w : W) :
    leftAffineAction c g w = g • w + c g := rfl

/-- Definitional formula for `rightAffineAction`. -/
theorem rightAffineAction_def {G W : Type*} [Group G] [Add W] [SMul G W] (c : G → W) :
    rightAffineAction c = fun g w ↦ g⁻¹ • w + c g := rfl

/-- Evaluation of `rightAffineAction`. -/
@[simp, grind =]
theorem rightAffineAction_apply {G W : Type*} [Group G] [Add W] [SMul G W]
    (c : G → W) (g : G) (w : W) :
    rightAffineAction c g w = g⁻¹ • w + c g := rfl

/-- For a left `1`-cocycle `c`, the identity element acts trivially under `leftAffineAction`. -/
theorem leftAffineAction_one {G W : Type*} [Group G] [AddCommGroup W] [DistribMulAction G W]
    {c : G → W} (hc : IsLeftGroupCocycle G W c) (w : W) :
    leftAffineAction c 1 w = w := by
  rw [leftAffineAction_apply, one_smul, hc.map_one, add_zero]

/-- For a left `1`-cocycle `c`, `leftAffineAction` is a left group action. -/
theorem leftAffineAction_mul {G W : Type*} [Group G] [AddCommGroup W] [DistribMulAction G W]
    {c : G → W} (hc : IsLeftGroupCocycle G W c) (g₁ g₂ : G) (w : W) :
    leftAffineAction c (g₁ * g₂) w = leftAffineAction c g₁ (leftAffineAction c g₂ w) := by
  rw [leftAffineAction_apply, leftAffineAction_apply, leftAffineAction_apply, mul_smul, smul_add,
    hc g₁ g₂, add_assoc]

/-- For a right-pullback `1`-cocycle `c`, the identity element acts trivially under
`rightAffineAction`. -/
theorem rightAffineAction_one {G W : Type*} [Group G] [AddCommGroup W] [DistribMulAction G W]
    {c : G → W} (hc : IsRightPullbackCocycle G W c) (w : W) :
    rightAffineAction c 1 w = w := by
  rw [rightAffineAction_apply, inv_one, one_smul, hc.map_one, add_zero]

/-- For a right-pullback `1`-cocycle `c`, `rightAffineAction` is a right group action. -/
theorem rightAffineAction_mul {G W : Type*} [Group G] [AddCommGroup W] [DistribMulAction G W]
    {c : G → W} (hc : IsRightPullbackCocycle G W c) (g₁ g₂ : G) (w : W) :
    rightAffineAction c (g₁ * g₂) w = rightAffineAction c g₂ (rightAffineAction c g₁ w) := by
  rw [rightAffineAction_apply, rightAffineAction_apply, rightAffineAction_apply, mul_inv_rev,
    mul_smul, smul_add, hc g₁ g₂, add_assoc]

section LinearScalarCocycle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- The linear scalar `1`-cocycle `c_s(φ, v) = s • v` on `DiffFuncSemidirect I M`. -/
@[expose] def linearScalarCocycle (s : 𝕜) : DiffFuncSemidirect I M → C^∞⟮I, M; 𝕜⟯ :=
  fun g ↦ s • g.fn

/-- Definitional formula for `linearScalarCocycle`. -/
theorem linearScalarCocycle_def (s : 𝕜) :
    linearScalarCocycle I M s = fun g ↦ s • g.fn := rfl

/-- Evaluation of `linearScalarCocycle`. -/
@[simp, grind =]
theorem linearScalarCocycle_apply (s : 𝕜) (g : DiffFuncSemidirect I M) :
    linearScalarCocycle I M s g = s • g.fn := rfl

/-- For every scalar `s : 𝕜`, `linearScalarCocycle I M s` is a right-pullback `1`-cocycle on
`DiffFuncSemidirect I M`. -/
theorem isRightPullbackCocycle_linearScalarCocycle (s : 𝕜) :
    IsRightPullbackCocycle (DiffFuncSemidirect I M) C^∞⟮I, M; 𝕜⟯
      (linearScalarCocycle I M s) := by
  intro g₁ g₂
  ext x
  simp only [linearScalarCocycle_apply, DiffFuncSemidirect.mul_fn, ContMDiffMap.coe_add,
    ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    DiffFuncSemidirect.inv_smul_apply, ContMDiffMap.comp_apply, Diffeomorph.coe_coe, mul_add]

/-- Explicit formula for the inverse-evaluated right affine action of `linearScalarCocycle I M s`:
`Φ^R_{(φ, v)⁻¹}(θ₀) = θ₀ ∘ φ⁻¹ - s • (v ∘ φ⁻¹)`. -/
theorem rightAffineAction_linearScalarCocycle_inv (s : 𝕜) (g : DiffFuncSemidirect I M)
    (θ₀ : C^∞⟮I, M; 𝕜⟯) :
    rightAffineAction (linearScalarCocycle I M s) g⁻¹ θ₀ =
      θ₀.comp g.diff.symm.toContMDiffMap - s • g.fn.comp g.diff.symm.toContMDiffMap := by
  ext x
  simp only [rightAffineAction_apply, inv_inv, linearScalarCocycle_apply,
    DiffFuncSemidirect.inv_fn, ContMDiffMap.coe_add, ContMDiffMap.coe_smul,
    ContMDiffMap.coe_neg, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
    DiffFuncSemidirect.smul_apply, ContMDiffMap.comp_apply, Diffeomorph.coe_coe, mul_neg,
    sub_eq_add_neg]

end LinearScalarCocycle

end GroupCocycles

end EulerPoincare
