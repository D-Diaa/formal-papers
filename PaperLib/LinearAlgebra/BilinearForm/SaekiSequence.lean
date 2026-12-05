module

public import PaperLib.LinearAlgebra.BilinearForm.FormVariation
public import PaperLib.LinearAlgebra.BilinearForm.Reflexive
public import Mathlib.LinearAlgebra.FreeModule.PID

import PaperLib.LinearAlgebra.BilinearForm.WittExtension
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Isometries Rel Boundary, Boyer's Characteristic Permutation, and Saeki's Exact Sequence

For a symmetric bilinear form `α : LinearMap.BilinForm R P` on a finite free `R`-module `P`, we
characterize the kernel and image of `LinearMap.BilinForm.FormVariation.toIsometryGroupHom`:
`saekiSkewHom` identifies skew-symmetric forms on `Module.Dual R P ⧸ LinearMap.range α` with
`(toIsometryGroupHom (α := α)).ker`, `autBoundarySubgroup α` equals `{φ | ∃ V₀, id - φ = V₀ ∘ₗ α}`,
and over `ℤ` Boyer's permutation `boyerCharPerm` of `modTwoCharSet α` cuts out
`autBoundaryFixSubgroup α = (toIsometryGroupHom (α := α)).range` (equal to `autBoundarySubgroup α`
for even forms, strictly smaller on `oddBilinIntProd3`, and isomorphic to `FormVariation α` when
`Module.rank ℚ (ℚ ⊗[ℤ] (Module.Dual ℤ P ⧸ LinearMap.range α)) ≤ 1` or `rank ℤ (ker α) ≤ 1`).

## Main declarations

* `LinearMap.BilinForm.saekiLinearMap`, `LinearMap.BilinForm.saekiSkewHom`,
  `LinearMap.BilinForm.kerToIsometryGroupHomEquiv`,
  `LinearMap.BilinForm.kerToIsometryGroupHomAltEquiv`: Saeki's homomorphism and kernel isomorphisms.
* `LinearMap.BilinForm.IsRelBoundaryIsometry`, `LinearMap.BilinForm.autBoundarySubgroup`,
  `LinearMap.BilinForm.mem_autBoundarySubgroup_iff_exists_comp`: isometries rel boundary.
* `LinearMap.BilinForm.IsModTwoCharVec`, `LinearMap.BilinForm.modTwoCharSet`,
  `LinearMap.BilinForm.boyerCharPermHom`, `LinearMap.BilinForm.autBoundaryFixSubgroup`,
  `LinearMap.BilinForm.autBoundaryFixSubgroup_eq_autBoundarySubgroup_of_even`,
  `LinearMap.BilinForm.autBoundaryFixSubgroup_lt_autBoundarySubgroup_oddBilinIntProd3`.
* `LinearMap.BilinForm.FormVariation.range_toIsometryGroupHom_eq_autBoundaryFixSubgroup`,
  `LinearMap.BilinForm.rank_baseChange_rat_coker_eq_rank_ker`,
  `LinearMap.BilinForm.FormVariation.mulEquivAutBoundaryFixOfRankCokerLeOne`,
  `LinearMap.BilinForm.FormVariation.mulEquivAutBoundaryFixOfRankKerLeOne`.
-/

@[expose] public section
open scoped Pointwise TensorProduct
namespace LinearMap.BilinForm
open LinearMap (BilinForm)
/-! ### Part 1: Kernel of `toIsometryGroupHom` and Saeki's Skew-Symmetric Homomorphism -/
private theorem eq_of_forall_dual_apply_eq (R : Type*) [CommRing R] {P : Type*} [AddCommGroup P]
    [Module R P] [Module.Free R P] [Module.Finite R P] {x y : P}
    (h : ∀ φ : Module.Dual R P, φ x = φ y) : x = y :=
  (Module.evalEquiv R P).injective (LinearMap.ext h)
section KernelAndSaekiHom
variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
  [Module.Free R P] [Module.Finite R P]
private theorem linearMap_ext_dual {M : Type*} [AddCommMonoid M] [Module R M] {f g : M →ₗ[R] P}
    (h : ∀ m (φ : Module.Dual R P), φ (f m) = φ (g m)) : f = g :=
  LinearMap.ext fun m ↦ eq_of_forall_dual_apply_eq R (h m)

/-- Linear map `Module.Dual R P →ₗ[R] P` associated with `κ : BilinForm R (coker α)`. -/
noncomputable def saekiLinearMap (α : BilinForm R P)
    (κ : BilinForm R (Module.Dual R P ⧸ LinearMap.range α)) : Module.Dual R P →ₗ[R] P :=
  (Module.evalEquiv R P).symm.toLinearMap ∘ₗ
    κ.flip.compl₁₂ (Submodule.mkQ (LinearMap.range α)) (Submodule.mkQ (LinearMap.range α))

theorem saekiLinearMap_def (α : BilinForm R P)
    (κ : BilinForm R (Module.Dual R P ⧸ LinearMap.range α)) : saekiLinearMap α κ =
      (Module.evalEquiv R P).symm.toLinearMap ∘ₗ
        κ.flip.compl₁₂ (LinearMap.range α).mkQ (LinearMap.range α).mkQ := rfl

@[simp, grind =] theorem apply_saekiLinearMap (α : BilinForm R P)
    (κ : BilinForm R (Module.Dual R P ⧸ LinearMap.range α)) (φ ψ : Module.Dual R P) :
    φ (saekiLinearMap α κ ψ) = κ (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) := by
  change (Module.evalEquiv R P (saekiLinearMap α κ ψ)) φ = _; simp [saekiLinearMap_def]

@[simp, grind =] theorem saekiLinearMap_zero (α : BilinForm R P) : saekiLinearMap α 0 = 0 :=
  linearMap_ext_dual fun _ _ ↦ by simp

@[simp, grind =] theorem saekiLinearMap_add (α : BilinForm R P)
    (κ₁ κ₂ : BilinForm R (Module.Dual R P ⧸ LinearMap.range α)) :
    saekiLinearMap α (κ₁ + κ₂) = saekiLinearMap α κ₁ + saekiLinearMap α κ₂ :=
  linearMap_ext_dual fun _ _ ↦ by simp

@[simp, grind =] theorem saekiLinearMap_neg (α : BilinForm R P)
    (κ : BilinForm R (Module.Dual R P ⧸ LinearMap.range α)) :
    saekiLinearMap α (-κ) = -saekiLinearMap α κ := linearMap_ext_dual fun _ _ ↦ by simp

@[simp, grind =] theorem dualToModuleTranspose_saekiLinearMap (α : BilinForm R P)
    (κ : BilinForm R (Module.Dual R P ⧸ LinearMap.range α)) :
    LinearMap.dualToModuleTranspose (saekiLinearMap α κ) = saekiLinearMap α κ.flip :=
  linearMap_ext_dual fun _ _ ↦ by simp

@[simp, grind =] theorem saekiLinearMap_comp_self (α : BilinForm R P)
    (κ : BilinForm R (Module.Dual R P ⧸ LinearMap.range α)) : saekiLinearMap α κ ∘ₗ α = 0 :=
  linearMap_ext_dual fun x _ ↦ by
    simp [(Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self α x)]

/-- `saekiLinearMap α` is injective because `Submodule.mkQ (LinearMap.range α)` is surjective. -/
theorem saekiLinearMap_injective (α : BilinForm R P) : Function.Injective (saekiLinearMap α) := by
  intro κ₁ κ₂ h; refine LinearMap.ext₂ fun x y ↦ ?_
  induction x using Submodule.Quotient.induction_on with | H φ =>
  induction y using Submodule.Quotient.induction_on with | H ψ =>
  simpa using congr_arg φ (LinearMap.congr_fun h ψ)

/-- For skew-symmetric `κ`, `saekiLinearMap α κ` is a form variation of `α`. -/
theorem isFormVariation_saekiLinearMap {α : BilinForm R P}
    {κ : BilinForm R (Module.Dual R P ⧸ LinearMap.range α)} (hκ : κ.IsSkewSymm) :
    α.IsFormVariation (saekiLinearMap α κ) := by
  rw [isFormVariation_iff, ← LinearMap.comp_assoc, saekiLinearMap_comp_self, LinearMap.zero_comp]
  refine linearMap_ext_dual fun ψ φ ↦ ?_
  simp only [LinearMap.add_apply, map_add, apply_saekiLinearMap,
    LinearMap.apply_dualToModuleTranspose, LinearMap.zero_apply, map_zero]
  rw [hκ.eq (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ), neg_add_cancel]

/-- Saeki's homomorphism `Multiplicative (skewSymmSubmodule R (coker α) R) →* FormVariation α`. -/
noncomputable def saekiSkewHom (α : BilinForm R P) [Fact α.IsSymm] :
    Multiplicative (LinearMap.BilinMap.skewSymmSubmodule R
      (Module.Dual R P ⧸ LinearMap.range α) R) →* FormVariation α where
  toFun κ := ⟨saekiLinearMap α (Multiplicative.toAdd κ).1,
    isFormVariation_saekiLinearMap (Multiplicative.toAdd κ).2⟩
  map_one' := FormVariation.toLinearMap_injective (saekiLinearMap_zero α)
  map_mul' κ₁ κ₂ := FormVariation.toLinearMap_injective <| by
    change saekiLinearMap α ((Multiplicative.toAdd κ₁).1 + (Multiplicative.toAdd κ₂).1) = _
    rw [saekiLinearMap_add, FormVariation.toLinearMap_mul_eq_sub, FormVariation.toLinearMap_mk,
      FormVariation.toLinearMap_mk, ← LinearMap.comp_assoc, saekiLinearMap_comp_self,
      LinearMap.zero_comp, sub_zero]
section SymmetricKer
variable {α : BilinForm R P} [Fact α.IsSymm]
theorem toLinearMap_saekiSkewHom (κ : Multiplicative (LinearMap.BilinMap.skewSymmSubmodule R
    (Module.Dual R P ⧸ LinearMap.range α) R)) :
    (saekiSkewHom α κ).toLinearMap = saekiLinearMap α (Multiplicative.toAdd κ).1 := rfl

@[simp, grind =] theorem toEnd_saekiSkewHom (κ : Multiplicative
    (LinearMap.BilinMap.skewSymmSubmodule R (Module.Dual R P ⧸ LinearMap.range α) R)) :
    (saekiSkewHom α κ).toEnd = LinearMap.id := by
  rw [FormVariation.toEnd_def, toLinearMap_saekiSkewHom, saekiLinearMap_comp_self, sub_zero]

/-- Saeki's homomorphism `saekiSkewHom α` is injective. -/
theorem saekiSkewHom_injective : Function.Injective (saekiSkewHom α) := fun _ _ h ↦
  Multiplicative.toAdd.injective (Subtype.ext (saekiLinearMap_injective α
    (congr_arg FormVariation.toLinearMap h)))

/-- `V ∈ ker toIsometryGroupHom` iff `V.toEnd = LinearMap.id`. -/
theorem FormVariation.mem_ker_toIsometryGroupHom_iff_toEnd_eq_id {V : FormVariation α} :
    V ∈ (FormVariation.toIsometryGroupHom (α := α)).ker ↔ V.toEnd = LinearMap.id := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff, LinearEquiv.ext_iff, LinearMap.ext_iff]; rfl

/-- `V ∈ ker toIsometryGroupHom` iff `V.toLinearMap ∘ₗ α = 0`. -/
theorem FormVariation.mem_ker_toIsometryGroupHom_iff_comp_eq_zero {V : FormVariation α} :
    V ∈ (FormVariation.toIsometryGroupHom (α := α)).ker ↔ V.toLinearMap ∘ₗ α = 0 := by
  rw [FormVariation.mem_ker_toIsometryGroupHom_iff_toEnd_eq_id, FormVariation.toEnd_def,
    sub_eq_self]

/-- Any `V ∈ ker toIsometryGroupHom` is dual-skew-symmetric (`V + V* = 0`). -/
theorem FormVariation.mem_dualSkewSymmSubmodule_of_mem_ker {V : FormVariation α}
    (hV : V ∈ (FormVariation.toIsometryGroupHom (α := α)).ker) :
    V.toLinearMap ∈ LinearMap.dualSkewSymmSubmodule R P := by
  rw [LinearMap.mem_dualSkewSymmSubmodule_iff, V.add_dualToModuleTranspose_eq,
    ← LinearMap.comp_assoc, FormVariation.mem_ker_toIsometryGroupHom_iff_comp_eq_zero.mp hV,
    LinearMap.zero_comp]

/-- Any `V ∈ ker toIsometryGroupHom` takes values in `LinearMap.ker α` (`α ∘ₗ V = 0`). -/
theorem FormVariation.comp_toLinearMap_eq_zero_of_mem_ker {V : FormVariation α}
    (hV : V ∈ (FormVariation.toIsometryGroupHom (α := α)).ker) : α ∘ₗ V.toLinearMap = 0 := by
  have hα : α.IsSymm := Fact.out
  have hskew := LinearMap.mem_dualSkewSymmSubmodule_iff_eq_neg.mp
    (FormVariation.mem_dualSkewSymmSubmodule_of_mem_ker hV)
  have hcomp := FormVariation.mem_ker_toIsometryGroupHom_iff_comp_eq_zero.mp hV
  refine LinearMap.ext₂ fun φ x ↦ ?_
  have h1 : α x (LinearMap.dualToModuleTranspose V.toLinearMap φ) = 0 := by
    rw [← _root_.LinearMap.apply_apply_bilinForm_eq]
    simpa using congr_arg φ (LinearMap.congr_fun hcomp x)
  rw [hskew, LinearMap.neg_apply, LinearMap.map_neg (α x), neg_eq_zero] at h1
  exact (hα.eq _ _).trans h1

/-- Skew-symmetric bilinear form on `coker α` descended from `V ∈ ker toIsometryGroupHom`. -/
noncomputable def kerToSkewForm (V : (FormVariation.toIsometryGroupHom (α := α)).ker) :
    LinearMap.BilinMap.skewSymmSubmodule R (Module.Dual R P ⧸ LinearMap.range α) R := by
  let B : BilinForm R (Module.Dual R P) :=
    ((Module.evalEquiv R P).toLinearMap.comp V.1.toLinearMap).flip
  have hB_skew : B.IsSkewSymm := fun φ ψ ↦ eq_neg_of_add_eq_zero_left <| by
    have h0 := LinearMap.congr_fun (LinearMap.mem_dualSkewSymmSubmodule_iff.mp
      (FormVariation.mem_dualSkewSymmSubmodule_of_mem_ker V.2)) ψ
    simpa [B, LinearMap.apply_dualToModuleTranspose] using congr_arg φ h0
  have hle : LinearMap.range α ≤ LinearMap.ker B := by
    rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]; refine LinearMap.ext fun ψ ↦ ?_
    have hcomp := FormVariation.mem_ker_toIsometryGroupHom_iff_comp_eq_zero.mp V.2
    have hψ : B ψ (α x) = 0 := by change ψ ((V.1.toLinearMap ∘ₗ α) x) = 0; rw [hcomp]; simp
    rw [LinearMap.zero_apply, hB_skew (α x) ψ, hψ, neg_zero]
  refine ⟨LinearMap.IsRefl.liftQ₂ B (LinearMap.range α) hB_skew.isRefl hle, fun x y ↦ ?_⟩
  induction x using Submodule.Quotient.induction_on with | H φ =>
  induction y using Submodule.Quotient.induction_on with | H ψ => exact hB_skew φ ψ

@[simp, grind =] theorem kerToSkewForm_mk_mk
    (V : (FormVariation.toIsometryGroupHom (α := α)).ker) (φ ψ : Module.Dual R P) :
    (kerToSkewForm V).1 (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) = φ (V.1 ψ) := rfl

/-- Exactness at `FormVariation α`: `range (saekiSkewHom α) = ker toIsometryGroupHom`. -/
theorem range_saekiSkewHom_eq_ker_toIsometryGroupHom :
    (saekiSkewHom α).range = (FormVariation.toIsometryGroupHom (α := α)).ker := by
  ext V; refine ⟨fun ⟨κ, hκ⟩ ↦ hκ ▸ FormVariation.mem_ker_toIsometryGroupHom_iff_toEnd_eq_id.mpr
    (toEnd_saekiSkewHom κ), fun hV ↦ ⟨Multiplicative.ofAdd (kerToSkewForm ⟨V, hV⟩), ?_⟩⟩
  exact FormVariation.toLinearMap_injective <|
    linearMap_ext_dual fun _ _ ↦ by simp [toLinearMap_saekiSkewHom]
end SymmetricKer
/-- Canonical isomorphism `(toIsometryGroupHom).ker ≃* Multiplicative (skewSymmSubmodule ...)`. -/
noncomputable def kerToIsometryGroupHomEquiv (α : BilinForm R P) [Fact α.IsSymm] :
    (FormVariation.toIsometryGroupHom (α := α)).ker ≃*
      Multiplicative (LinearMap.BilinMap.skewSymmSubmodule R
        (Module.Dual R P ⧸ LinearMap.range α) R) where
  toFun V := Multiplicative.ofAdd (kerToSkewForm V)
  invFun κ := ⟨saekiSkewHom α κ,
    FormVariation.mem_ker_toIsometryGroupHom_iff_toEnd_eq_id.mpr (toEnd_saekiSkewHom κ)⟩
  left_inv V := by exact Subtype.ext <| FormVariation.toLinearMap_injective <|
    linearMap_ext_dual fun _ _ ↦ by simp [toLinearMap_saekiSkewHom]
  right_inv κ := Multiplicative.toAdd.injective <| Subtype.ext <| LinearMap.ext₂ fun x y ↦ by
    induction x using Submodule.Quotient.induction_on with | H φ =>
    induction y using Submodule.Quotient.induction_on with | H ψ =>
    change (kerToSkewForm ⟨saekiSkewHom α κ, _⟩).1 (Submodule.Quotient.mk φ)
      (Submodule.Quotient.mk ψ) = _
    rw [kerToSkewForm_mk_mk, ← FormVariation.toLinearMap_apply, toLinearMap_saekiSkewHom,
      apply_saekiLinearMap]
  map_mul' V₁ V₂ := Multiplicative.toAdd.injective <| Subtype.ext <| LinearMap.ext₂ fun x y ↦ by
    induction x using Submodule.Quotient.induction_on with | H φ =>
    induction y using Submodule.Quotient.induction_on with | H ψ =>
    have h₁ := FormVariation.mem_ker_toIsometryGroupHom_iff_toEnd_eq_id.mp V₁.2
    change φ ((V₁.1 * V₂.1) ψ) = φ (V₁.1 ψ) + φ (V₂.1 ψ)
    rw [FormVariation.mul_apply, h₁, LinearMap.id_apply, map_add]

@[simp, grind =] theorem kerToIsometryGroupHomEquiv_symm_apply {α : BilinForm R P} [Fact α.IsSymm]
    (κ : Multiplicative (LinearMap.BilinMap.skewSymmSubmodule R
      (Module.Dual R P ⧸ LinearMap.range α) R)) :
    ((kerToIsometryGroupHomEquiv α).symm κ : FormVariation α) = saekiSkewHom α κ := rfl

/-- Over `[NoZeroSMulDivisors ℕ R]`, `(toIsometryGroupHom).ker ≃* Multiplicative (altSubmodule)`. -/
noncomputable def kerToIsometryGroupHomAltEquiv [NoZeroSMulDivisors ℕ R]
    (α : BilinForm R P) [Fact α.IsSymm] :
    (FormVariation.toIsometryGroupHom (α := α)).ker ≃*
      Multiplicative (LinearMap.BilinMap.altSubmodule R
        (Module.Dual R P ⧸ LinearMap.range α) R) :=
  (kerToIsometryGroupHomEquiv α).trans <| AddEquiv.toMultiplicative (LinearEquiv.ofEq _ _
    (LinearMap.BilinMap.altSubmodule_eq_skewSymmSubmodule_of_noZeroSMulDivisors
      (R := R) (M := Module.Dual R P ⧸ LinearMap.range α) (N := R)).symm).toAddEquiv
end KernelAndSaekiHom

/-! ### Part 2: Isometries Rel Boundary `autBoundarySubgroup` -/
section RelBoundaryDefs
variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
private theorem forall_sub_transpose_mem_iff_symm (e : P ≃ₗ[R] P)
    (S : Submodule R (Module.Dual R P)) :
    (∀ η : Module.Dual R P, η - Module.Dual.transpose e.toLinearMap η ∈ S) ↔
      (∀ η : Module.Dual R P, η - Module.Dual.transpose e.symm.toLinearMap η ∈ S) := by
  have key (f : P ≃ₗ[R] P)
      (hf : ∀ η : Module.Dual R P, η - Module.Dual.transpose f.toLinearMap η ∈ S) (η) :
      η - Module.Dual.transpose f.symm.toLinearMap η ∈ S := by
    have hc : Module.Dual.transpose f.toLinearMap (Module.Dual.transpose f.symm.toLinearMap η) =
        η := LinearMap.ext fun _ ↦ by simp [Module.Dual.transpose_apply]
    have hmem := hf (Module.Dual.transpose f.symm.toLinearMap η)
    rw [hc] at hmem; simpa [neg_sub] using S.neg_mem hmem
  exact ⟨key e, key e.symm⟩

/-- `φ : α.isometryGroup` is *rel boundary* if it fixes `ker α` and acts trivially on `coker α`. -/
def IsRelBoundaryIsometry (α : BilinForm R P) (φ : α.isometryGroup) : Prop :=
  (∀ x ∈ LinearMap.ker α, (φ : P ≃ₗ[R] P) x = x) ∧
    (∀ η : Module.Dual R P, η - Module.Dual.transpose (φ : P ≃ₗ[R] P).toLinearMap η ∈
      LinearMap.range α)

theorem isRelBoundaryIsometry_def (α : BilinForm R P) (φ : α.isometryGroup) :
    α.IsRelBoundaryIsometry φ = ((∀ x ∈ LinearMap.ker α, (φ : P ≃ₗ[R] P) x = x) ∧
      (∀ η : Module.Dual R P, η - Module.Dual.transpose (φ : P ≃ₗ[R] P).toLinearMap η ∈
        LinearMap.range α)) := rfl

@[grind =] theorem isRelBoundaryIsometry_iff {α : BilinForm R P} {φ : α.isometryGroup} :
    α.IsRelBoundaryIsometry φ ↔ (∀ x ∈ LinearMap.ker α, (φ : P ≃ₗ[R] P) x = x) ∧
      (∀ η : Module.Dual R P, η - Module.Dual.transpose (φ : P ≃ₗ[R] P).toLinearMap η ∈
        LinearMap.range α) := Iff.rfl
end RelBoundaryDefs
section RelBoundaryFiniteFree
variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
  [Module.Free R P] [Module.Finite R P]
section SymmetricRelBoundary
variable (α : BilinForm R P) [Fact α.IsSymm]
/-- On a finite free `R`-module `P`, trivial action on `coker α` forces `φ` to fix `ker α`. -/
theorem eq_self_of_mem_ker_of_sub_transpose_mem_range {φ : α.isometryGroup}
    (h₂ : ∀ η : Module.Dual R P, η - Module.Dual.transpose (φ : P ≃ₗ[R] P).toLinearMap η ∈
      LinearMap.range α) {k : P} (hk : k ∈ LinearMap.ker α) : (φ : P ≃ₗ[R] P) k = k := by
  have hα : α.IsSymm := Fact.out; symm
  refine eq_of_forall_dual_apply_eq R fun η ↦ sub_eq_zero.mp ?_; obtain ⟨u, hu⟩ := h₂ η
  calc η k - η ((φ : P ≃ₗ[R] P) k)
    _ = (η - Module.Dual.transpose (φ : P ≃ₗ[R] P).toLinearMap η) k := rfl
    _ = (α k) u := by rw [← hu, hα.eq u k]
    _ = 0 := by rw [LinearMap.mem_ker.mp hk]; rfl

/-- Characterization of `IsRelBoundaryIsometry` solely by `η - φᵀ η ∈ LinearMap.range α`. -/
theorem isRelBoundaryIsometry_iff_sub_transpose_mem_range {φ : α.isometryGroup} :
    α.IsRelBoundaryIsometry φ ↔ ∀ η : Module.Dual R P,
      η - Module.Dual.transpose (φ : P ≃ₗ[R] P).toLinearMap η ∈ LinearMap.range α :=
  ⟨And.right, fun h ↦ ⟨fun _ hk ↦ eq_self_of_mem_ker_of_sub_transpose_mem_range α h hk, h⟩⟩

/-- Umkehr characterization of `IsRelBoundaryIsometry`: `η - (φ⁻¹)ᵀ η ∈ LinearMap.range α`. -/
theorem isRelBoundaryIsometry_iff_sub_transpose_symm_mem_range {φ : α.isometryGroup} :
    α.IsRelBoundaryIsometry φ ↔ ∀ η : Module.Dual R P,
      η - Module.Dual.transpose (φ : P ≃ₗ[R] P).symm.toLinearMap η ∈ LinearMap.range α :=
  (isRelBoundaryIsometry_iff_sub_transpose_mem_range α).trans
    (forall_sub_transpose_mem_iff_symm (φ : P ≃ₗ[R] P) (LinearMap.range α))

/-- The subgroup `Aut_∂(P, α) ≤ α.isometryGroup` of isometries rel boundary. -/
def autBoundarySubgroup : Subgroup α.isometryGroup where
  carrier := {φ | α.IsRelBoundaryIsometry φ}
  one_mem' := (isRelBoundaryIsometry_iff_sub_transpose_mem_range α).mpr fun _ ↦
    ⟨0, LinearMap.ext fun _ ↦ by simp [Module.Dual.transpose_apply]⟩
  mul_mem' {φ ψ} hφ hψ := (isRelBoundaryIsometry_iff_sub_transpose_mem_range α).mpr fun η ↦ by
    obtain ⟨u, hu⟩ := (isRelBoundaryIsometry_iff_sub_transpose_mem_range α).mp hφ η
    have hψ' := (isRelBoundaryIsometry_iff_sub_transpose_mem_range α).mp hψ η
    have hiso : Module.Dual.transpose (ψ : P ≃ₗ[R] P).toLinearMap (α u) =
        α ((ψ : P ≃ₗ[R] P).symm u) := LinearMap.ext fun y ↦ by
      have hψ_iso := TauCeti.BilinForm.isIsometry_iff.mp (mem_isometryGroup.mp ψ.2)
      simpa [Module.Dual.transpose_apply] using hψ_iso ((ψ : P ≃ₗ[R] P).symm u) y
    have hdecomp : η - Module.Dual.transpose ((φ * ψ : α.isometryGroup) : P ≃ₗ[R] P).toLinearMap η =
        (η - Module.Dual.transpose (ψ : P ≃ₗ[R] P).toLinearMap η) +
          Module.Dual.transpose (ψ : P ≃ₗ[R] P).toLinearMap
            (η - Module.Dual.transpose (φ : P ≃ₗ[R] P).toLinearMap η) :=
      LinearMap.ext fun _ ↦ by simp [Module.Dual.transpose_apply]
    rw [hdecomp, ← hu, hiso]; exact add_mem hψ' (LinearMap.mem_range_self α _)
  inv_mem' {φ} hφ := (isRelBoundaryIsometry_iff_sub_transpose_mem_range α).mpr
    ((isRelBoundaryIsometry_iff_sub_transpose_symm_mem_range α).mp hφ)

@[simp, grind =] theorem mem_autBoundarySubgroup_iff {φ : α.isometryGroup} :
    φ ∈ autBoundarySubgroup α ↔ α.IsRelBoundaryIsometry φ := Iff.rfl
end SymmetricRelBoundary
/-- Projective lifting characterization: `φ ∈ autBoundarySubgroup α` iff `id - φ = V₀ ∘ₗ α`. -/
theorem mem_autBoundarySubgroup_iff_exists_comp {α : BilinForm R P} [Fact α.IsSymm]
    {φ : α.isometryGroup} : φ ∈ autBoundarySubgroup α ↔
      ∃ V₀ : Module.Dual R P →ₗ[R] P, LinearMap.id - (φ : P ≃ₗ[R] P).toLinearMap = V₀ ∘ₗ α := by
  have hα : α.IsSymm := Fact.out
  rw [mem_autBoundarySubgroup_iff, isRelBoundaryIsometry_iff_sub_transpose_mem_range]
  refine ⟨fun h ↦ ?_,
    fun ⟨V₀, hV₀⟩ η ↦ ⟨LinearMap.dualToModuleTranspose V₀ η, LinearMap.ext fun x ↦ ?_⟩⟩
  · obtain ⟨W₀, hW₀⟩ := Module.projective_lifting_property α.rangeRestrict
      ((LinearMap.id - Module.Dual.transpose (φ : P ≃ₗ[R] P).toLinearMap).codRestrict _ h)
      α.surjective_rangeRestrict
    refine ⟨LinearMap.dualToModuleTranspose W₀, linearMap_ext_dual fun x η ↦ ?_⟩
    have hη : α (W₀ η) = η - Module.Dual.transpose (φ : P ≃ₗ[R] P).toLinearMap η :=
      congr_arg Subtype.val (LinearMap.congr_fun hW₀ η)
    calc η (((LinearMap.id : P →ₗ[R] P) - (φ : P ≃ₗ[R] P).toLinearMap) x)
      _ = (η - Module.Dual.transpose (φ : P ≃ₗ[R] P).toLinearMap η) x := by
          simp [Module.Dual.transpose_apply]
      _ = α x (W₀ η) := by rw [← hη, hα.eq]
      _ = η ((LinearMap.dualToModuleTranspose W₀ ∘ₗ α) x) := by
          simp [LinearMap.apply_dualToModuleTranspose]
  · calc α (LinearMap.dualToModuleTranspose V₀ η) x = η ((V₀ ∘ₗ α) x) := by
          rw [hα.eq, LinearMap.coe_comp, Function.comp_apply,
            _root_.LinearMap.apply_apply_bilinForm_eq]
      _ = (η - Module.Dual.transpose (φ : P ≃ₗ[R] P).toLinearMap η) x := by
          rw [← hV₀]; simp [Module.Dual.transpose_apply]

/-- Every form variation induces an isometry rel boundary. -/
theorem FormVariation.toIsometryGroupHom_mem_autBoundarySubgroup {α : BilinForm R P}
    [Fact α.IsSymm] (V : FormVariation α) :
    FormVariation.toIsometryGroupHom V ∈ autBoundarySubgroup α :=
  mem_autBoundarySubgroup_iff_exists_comp.mpr ⟨V.toLinearMap, LinearMap.ext fun x ↦ by simp⟩
end RelBoundaryFiniteFree
/-! ### Part 3: Mod-2 Characteristic Set, Boyer's Permutation, and Spin/Odd Dichotomy Over `ℤ` -/
section BoyerCharDefs
variable {P : Type*} [AddCommGroup P]
/-- A vector `v : P` is *mod-`2` characteristic* for `α` if `2 ∣ (α v y - α y y)` for all `y`. -/
def IsModTwoCharVec (α : BilinForm ℤ P) (v : P) : Prop := ∀ y : P, (2 : ℤ) ∣ (α v y - α y y)

theorem isModTwoCharVec_def (α : BilinForm ℤ P) (v : P) :
    α.IsModTwoCharVec v = ∀ y : P, (2 : ℤ) ∣ (α v y - α y y) := rfl

@[grind =] theorem isModTwoCharVec_iff {α : BilinForm ℤ P} {v : P} :
    α.IsModTwoCharVec v ↔ ∀ y : P, (2 : ℤ) ∣ (α v y - α y y) := Iff.rfl

/-- `0` is a mod-`2` characteristic vector of `α` iff `α` is even (`∀ y, 2 ∣ α y y`). -/
theorem isModTwoCharVec_zero_iff {α : BilinForm ℤ P} :
    α.IsModTwoCharVec 0 ↔ ∀ y : P, (2 : ℤ) ∣ α y y := by simp [isModTwoCharVec_iff, dvd_neg]

/-- The mod-`2` characteristic coset set `modTwoCharSet α ⊆ P ⧸ (2 : ℤ) • ⊤`. -/
def modTwoCharSet (α : BilinForm ℤ P) : Set (P ⧸ (2 : ℤ) • (⊤ : Submodule ℤ P)) :=
  Submodule.mkQ ((2 : ℤ) • (⊤ : Submodule ℤ P)) '' {v : P | α.IsModTwoCharVec v}

theorem modTwoCharSet_def (α : BilinForm ℤ P) : modTwoCharSet α =
    Submodule.mkQ ((2 : ℤ) • (⊤ : Submodule ℤ P)) '' {v : P | α.IsModTwoCharVec v} := rfl

@[simp, grind =] theorem mk_mem_modTwoCharSet_iff {α : BilinForm ℤ P} {v : P} :
    Submodule.Quotient.mk v ∈ modTwoCharSet α ↔ α.IsModTwoCharVec v := by
  refine ⟨?_, fun hv ↦ ⟨v, hv, rfl⟩⟩; rintro ⟨u, hu, heq⟩ y
  have huv : u - v ∈ (2 : ℤ) • (⊤ : Submodule ℤ P) := (Submodule.Quotient.eq _).mp heq
  rw [Submodule.mem_smul_pointwise_iff_exists] at huv; obtain ⟨z, _, hz⟩ := huv
  have hv_eq : v = u - (2 : ℤ) • z := by rw [hz]; abel
  rw [show α v y - α y y = (α u y - α y y) - 2 * α z y by rw [hv_eq, map_sub, map_smul]; simp; ring]
  exact dvd_sub (hu y) (dvd_mul_right 2 _)

/-- Mod-`2` linear automorphism of `P ⧸ (2 : ℤ) • ⊤` induced by `e : P ≃ₗ[ℤ] P`. -/
def modTwoEquiv (e : P ≃ₗ[ℤ] P) :
    (P ⧸ (2 : ℤ) • (⊤ : Submodule ℤ P)) ≃ₗ[ℤ] (P ⧸ (2 : ℤ) • (⊤ : Submodule ℤ P)) :=
  Submodule.Quotient.equiv _ _ e <| by
    ext x; simp only [Submodule.mem_map, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top,
      true_and]
    exact ⟨fun ⟨y, ⟨z, hz⟩, hy⟩ ↦ ⟨e z, by rw [← hy, ← hz]; exact (e.map_smul (2 : ℤ) z).symm⟩,
      fun ⟨z, hz⟩ ↦ ⟨e.symm x, ⟨e.symm z, by rw [← map_smul, hz]⟩, e.apply_symm_apply x⟩⟩

@[simp, grind =] theorem modTwoEquiv_mk (e : P ≃ₗ[ℤ] P) (x : P) :
    modTwoEquiv e (Submodule.Quotient.mk x) = Submodule.Quotient.mk (e x) := rfl

/-- Isometries of `α` preserve `IsModTwoCharVec α`. -/
theorem IsModTwoCharVec.map_isometry {α : BilinForm ℤ P} (φ : α.isometryGroup) {v : P}
    (hv : α.IsModTwoCharVec v) : α.IsModTwoCharVec ((φ : P ≃ₗ[ℤ] P) v) := fun y ↦ by
  have hiso := TauCeti.BilinForm.isIsometry_iff.mp (mem_isometryGroup.mp φ.2)
  have hy₁ : α ((φ : P ≃ₗ[ℤ] P) v) y = α v ((φ : P ≃ₗ[ℤ] P).symm y) := by
    conv_lhs => rw [← (φ : P ≃ₗ[ℤ] P).apply_symm_apply y]; exact hiso v _
  have hy₂ : α y y = α ((φ : P ≃ₗ[ℤ] P).symm y) ((φ : P ≃ₗ[ℤ] P).symm y) := by
    conv_lhs => rw [← (φ : P ≃ₗ[ℤ] P).apply_symm_apply y]; exact hiso _ _
  rw [hy₁, hy₂]; exact hv _

/-- Boyer's permutation `π_φ : Equiv.Perm (modTwoCharSet α)` induced by an isometry `φ`. -/
def boyerCharPerm {α : BilinForm ℤ P} (φ : α.isometryGroup) : Equiv.Perm (modTwoCharSet α) where
  toFun c := ⟨modTwoEquiv (φ : P ≃ₗ[ℤ] P) c.1, by
    rcases c with ⟨x, hx⟩; induction x using Submodule.Quotient.induction_on with | H v =>
    exact mk_mem_modTwoCharSet_iff.mpr ((mk_mem_modTwoCharSet_iff.mp hx).map_isometry φ)⟩
  invFun c := ⟨modTwoEquiv (φ : P ≃ₗ[ℤ] P).symm c.1, by
    rcases c with ⟨x, hx⟩; induction x using Submodule.Quotient.induction_on with | H v =>
    exact mk_mem_modTwoCharSet_iff.mpr ((mk_mem_modTwoCharSet_iff.mp hx).map_isometry φ⁻¹)⟩
  left_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| by
    induction x using Submodule.Quotient.induction_on with | H v => simp
  right_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| by
    induction x using Submodule.Quotient.induction_on with | H v => simp

@[simp, grind =] theorem coe_boyerCharPerm_apply {α : BilinForm ℤ P} (φ : α.isometryGroup)
    (c : modTwoCharSet α) : (boyerCharPerm φ c : P ⧸ (2 : ℤ) • (⊤ : Submodule ℤ P)) =
      modTwoEquiv (φ : P ≃ₗ[ℤ] P) c.1 := rfl

/-- Boyer's permutation bundled as `α.isometryGroup →* Equiv.Perm (modTwoCharSet α)`. -/
def boyerCharPermHom (α : BilinForm ℤ P) : α.isometryGroup →* Equiv.Perm (modTwoCharSet α) where
  toFun := boyerCharPerm
  map_one' := Equiv.ext fun ⟨x, _⟩ ↦ Subtype.ext <| by
    induction x using Submodule.Quotient.induction_on with | H v => rfl
  map_mul' _ _ := Equiv.ext fun ⟨x, _⟩ ↦ Subtype.ext <| by
    induction x using Submodule.Quotient.induction_on with | H v => rfl

@[simp, grind =] theorem boyerCharPermHom_apply {α : BilinForm ℤ P} (φ : α.isometryGroup) :
    boyerCharPermHom α φ = boyerCharPerm φ := rfl

/-- `boyerCharPerm φ = 1` iff `v - φ v ∈ (2 : ℤ) • ⊤` for every characteristic vector `v : P`. -/
theorem boyerCharPerm_eq_one_iff {α : BilinForm ℤ P} {φ : α.isometryGroup} :
    boyerCharPerm φ = 1 ↔ ∀ v : P, α.IsModTwoCharVec v →
      v - (φ : P ≃ₗ[ℤ] P) v ∈ (2 : ℤ) • (⊤ : Submodule ℤ P) := by
  rw [Equiv.ext_iff]; refine ⟨fun h v hv ↦ ?_, fun h ⟨x, hx⟩ ↦ Subtype.ext ?_⟩
  · have hv' := congr_arg Subtype.val (h ⟨Submodule.Quotient.mk v, mk_mem_modTwoCharSet_iff.mpr hv⟩)
    exact (Submodule.Quotient.eq _).mp hv'.symm
  · induction x using Submodule.Quotient.induction_on with | H v =>
    exact ((Submodule.Quotient.eq _).mpr (h v (mk_mem_modTwoCharSet_iff.mp hx))).symm
end BoyerCharDefs
section BoyerCharFiniteFree
variable {P : Type*} [AddCommGroup P] [Module.Free ℤ P] [Module.Finite ℤ P]
private theorem mem_two_smul_top_iff_forall_dual_dvd (x : P) :
    x ∈ (2 : ℤ) • (⊤ : Submodule ℤ P) ↔ ∀ ψ : Module.Dual ℤ P, (2 : ℤ) ∣ ψ x := by
  refine ⟨fun h ψ ↦ ?_, fun h ↦ ?_⟩
  · rw [Submodule.mem_smul_pointwise_iff_exists] at h
    obtain ⟨z, _, rfl⟩ := h; rw [map_smul, smul_eq_mul]; exact dvd_mul_right 2 _
  · let b := Module.Free.chooseBasis ℤ P; choose c hc using fun i ↦ h (b.coord i)
    rw [Submodule.mem_smul_pointwise_iff_exists]; refine ⟨∑ i, c i • b i, trivial, ?_⟩
    conv_rhs => rw [← b.sum_repr x]
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, ← hc i]; rfl
section ExplicitAlphaBoyer
variable (α : BilinForm ℤ P) [Fact α.IsSymm]
/-- Every symmetric bilinear form `α` on a finite free `ℤ`-module admits a characteristic vector. -/
theorem exists_isModTwoCharVec : ∃ v : P, α.IsModTwoCharVec v := by
  classical
  have hα : α.IsSymm := Fact.out; let b := Module.Free.chooseBasis ℤ P
  let α₂ : BilinForm (ZMod 2) (Module.Free.ChooseBasisIndex ℤ P → ZMod 2) := LinearMap.mk₂ (ZMod 2)
    (fun u w ↦ ∑ i, ∑ j, u i * w j * (α (b i) (b j) : ZMod 2))
    (fun _ _ _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hα₂ : α₂.IsSymm := ⟨fun u w ↦ by
    change (∑ i, ∑ j, u i * w j * (α (b i) (b j) : ZMod 2)) = _; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hα.eq (b i)]; ring⟩
  have hzmod_sq (c : ZMod 2) : c * c = c := by fin_cases c <;> rfl
  let L : (Module.Free.ChooseBasisIndex ℤ P → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun u := α₂ u u
      map_add' u w := by
        have hcross : α₂ u w + α₂ w u = 0 := by rw [hα₂.eq w u]; exact CharTwo.add_self_eq_zero _
        calc α₂ (u + w) (u + w) = (α₂ u u + α₂ w w) + (α₂ u w + α₂ w u) := by
              simp only [map_add, LinearMap.add_apply]; abel
          _ = α₂ u u + α₂ w w := by rw [hcross, add_zero]
      map_smul' c u := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_assoc,
          hzmod_sq] }
  have hker : LinearMap.ker α₂ ≤ LinearMap.ker L := fun u hu ↦ by
    change α₂ u u = 0; rw [LinearMap.mem_ker.mp hu]; rfl
  obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend
    ((Submodule.liftQ (LinearMap.ker α₂) L hker).comp α₂.quotKerEquivRange.symm.toLinearMap)
  let u₀ := (Module.evalEquiv (ZMod 2) (Module.Free.ChooseBasisIndex ℤ P → ZMod 2)).symm Φ
  let π (x : P) : Module.Free.ChooseBasisIndex ℤ P → ZMod 2 := fun i ↦ (b.repr x i : ZMod 2)
  let v : P := ∑ i, ((u₀ i).val : ℤ) • b i
  have hπv : π v = u₀ := funext fun j ↦ by simp [π, v, map_sum, b.repr_self, Finsupp.single_apply]
  have hcast_app (x y : P) : α₂ (π x) (π y) = (α x y : ZMod 2) := by
    conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    change (∑ i, ∑ j, (b.repr x i : ZMod 2) * (b.repr y j : ZMod 2) * (α (b i) (b j) : ZMod 2)) = _
    symm; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨v, fun y ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_⟩
  have hq : α₂.quotKerEquivRange.symm (α₂.rangeRestrict (π y)) = Submodule.Quotient.mk (π y) :=
    α₂.quotKerEquivRange.symm_apply_eq.mpr rfl
  have heval : α₂ u₀ (π y) = L (π y) := (hα₂.eq _ _).trans <|
    (DFunLike.congr_fun ((Module.evalEquiv (ZMod 2) _).apply_symm_apply Φ) (α₂ (π y))).trans <|
      (LinearMap.congr_fun hΦ (α₂.rangeRestrict (π y))).trans <| by
        change (Submodule.liftQ (LinearMap.ker α₂) L hker)
          (α₂.quotKerEquivRange.symm (α₂.rangeRestrict (π y))) = L (π y)
        rw [hq, Submodule.liftQ_apply]
  rw [← hπv] at heval; rw [Int.cast_sub, sub_eq_zero, ← hcast_app v y, ← hcast_app y y]; exact heval

/-- The mod-`2` characteristic set `modTwoCharSet α` is always nonempty. -/
theorem modTwoCharSet_nonempty : (modTwoCharSet α).Nonempty :=
  let ⟨v, hv⟩ := exists_isModTwoCharVec α
  ⟨Submodule.Quotient.mk v, mk_mem_modTwoCharSet_iff.mpr hv⟩

/-- Subgroup `Aut_∂^fix(P, α)` of rel-boundary isometries fixing `modTwoCharSet α`. -/
def autBoundaryFixSubgroup : Subgroup α.isometryGroup :=
  autBoundarySubgroup α ⊓ (boyerCharPermHom α).ker

theorem autBoundaryFixSubgroup_def :
    autBoundaryFixSubgroup α = autBoundarySubgroup α ⊓ (boyerCharPermHom α).ker := rfl

/-- `autBoundaryFixSubgroup α` is contained in `autBoundarySubgroup α`. -/
theorem autBoundaryFixSubgroup_le_autBoundarySubgroup :
    autBoundaryFixSubgroup α ≤ autBoundarySubgroup α := inf_le_left
end ExplicitAlphaBoyer
section SymmetricBoyer
variable {α : BilinForm ℤ P} [Fact α.IsSymm]
@[simp, grind =] theorem mem_autBoundaryFixSubgroup_iff {φ : α.isometryGroup} :
    φ ∈ autBoundaryFixSubgroup α ↔ φ ∈ autBoundarySubgroup α ∧ boyerCharPerm φ = 1 := Iff.rfl

/-- Every form variation over `ℤ` induces an element of `autBoundaryFixSubgroup α`. -/
theorem FormVariation.toIsometryGroupHom_mem_autBoundaryFixSubgroup (V : FormVariation α) :
    FormVariation.toIsometryGroupHom V ∈ autBoundaryFixSubgroup α := by
  refine ⟨V.toIsometryGroupHom_mem_autBoundarySubgroup, boyerCharPerm_eq_one_iff.mpr fun v hv ↦ ?_⟩
  rw [mem_two_smul_top_iff_forall_dual_dvd]; intro ψ
  let W := LinearMap.dualToModuleTranspose V.toLinearMap
  have hdiag : α (W ψ) (W ψ) = 2 * ψ (V ψ) :=
    calc α (W ψ) (W ψ) = ψ ((V.toLinearMap + W) ψ) := by
          rw [← _root_.LinearMap.apply_apply_bilinForm_eq, V.add_dualToModuleTranspose_eq]; rfl
      _ = 2 * ψ (V ψ) := by simp [W, LinearMap.apply_dualToModuleTranspose, two_mul]
  have hsub : v - (FormVariation.toIsometryGroupHom V : P ≃ₗ[ℤ] P) v = V (α v) := by simp
  rw [hsub, show ψ (V (α v)) = (α v (W ψ) - α (W ψ) (W ψ)) + 2 * ψ (V ψ) by
    rw [← FormVariation.toLinearMap_apply, _root_.LinearMap.apply_apply_bilinForm_eq, hdiag]; ring]
  exact dvd_add (hv (W ψ)) (dvd_mul_right 2 _)

/-- For `φ ∈ autBoundarySubgroup α`, `v - φ v mod 2` is independent of the characteristic `v`. -/
theorem sub_apply_sub_mem_two_smul_of_mem_autBoundarySubgroup {φ : α.isometryGroup}
    (hφ : φ ∈ autBoundarySubgroup α) {v v₀ : P}
    (hv : α.IsModTwoCharVec v) (hv₀ : α.IsModTwoCharVec v₀) :
    (v - (φ : P ≃ₗ[ℤ] P) v) - (v₀ - (φ : P ≃ₗ[ℤ] P) v₀) ∈ (2 : ℤ) • (⊤ : Submodule ℤ P) := by
  obtain ⟨V₀, hV₀⟩ := mem_autBoundarySubgroup_iff_exists_comp.mp hφ
  rw [mem_two_smul_top_iff_forall_dual_dvd]; intro ψ
  have heq : (v - (φ : P ≃ₗ[ℤ] P) v) - (v₀ - (φ : P ≃ₗ[ℤ] P) v₀) = V₀ (α (v - v₀)) := by
    simpa [map_sub] using LinearMap.congr_fun hV₀ (v - v₀)
  let w := LinearMap.dualToModuleTranspose V₀ ψ
  rw [heq, _root_.LinearMap.apply_apply_bilinForm_eq, map_sub, LinearMap.sub_apply,
    show α v w - α v₀ w = (α v w - α w w) - (α v₀ w - α w w) by ring]
  exact dvd_sub (hv w) (hv₀ w)

/-- When `α` is even (`∀ y, 2 ∣ α y y`), `autBoundaryFixSubgroup α = autBoundarySubgroup α`. -/
theorem autBoundaryFixSubgroup_eq_autBoundarySubgroup_of_even
    (heven : ∀ y : P, (2 : ℤ) ∣ α y y) : autBoundaryFixSubgroup α = autBoundarySubgroup α := by
  refine le_antisymm (autBoundaryFixSubgroup_le_autBoundarySubgroup α) fun φ hφ ↦ ?_
  rw [mem_autBoundaryFixSubgroup_iff]; refine ⟨hφ, boyerCharPerm_eq_one_iff.mpr fun v hv ↦ ?_⟩
  simpa using sub_apply_sub_mem_two_smul_of_mem_autBoundarySubgroup hφ hv
    (isModTwoCharVec_zero_iff.mpr heven)
end SymmetricBoyer
end BoyerCharFiniteFree
section OddSeparationWitness
/-- Rank-`3` odd degenerate symmetric form `((x₀, x₁, x₂), (y₀, y₁, y₂)) ↦ x₁ y₁ - x₂ y₂`. -/
def oddBilinIntProd3 : BilinForm ℤ (ℤ × ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun x y : ℤ × ℤ × ℤ ↦ x.2.1 * y.2.1 - x.2.2 * y.2.2)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)

@[simp, grind =] theorem oddBilinIntProd3_apply (x y : ℤ × ℤ × ℤ) :
    oddBilinIntProd3 x y = x.2.1 * y.2.1 - x.2.2 * y.2.2 := rfl

instance instFactIsSymmOddBilinIntProd3 : Fact oddBilinIntProd3.IsSymm :=
  ⟨⟨fun x y ↦ by simp [mul_comm]⟩⟩

/-- Radical shear isometry `(x₀, x₁, x₂) ↦ (x₀ + x₁, x₁, x₂)` of `oddBilinIntProd3`. -/
def shearIsometryIntProd3 : oddBilinIntProd3.isometryGroup :=
  ⟨{ toFun x := (x.1 + x.2.1, x.2.1, x.2.2), invFun x := (x.1 - x.2.1, x.2.1, x.2.2)
     map_add' _ _ := Prod.ext (by dsimp; ring) rfl, map_smul' _ _ := Prod.ext (by dsimp; ring) rfl
     left_inv _ := Prod.ext (by dsimp; ring) rfl, right_inv _ := Prod.ext (by dsimp; ring) rfl },
    mem_isometryGroup.mpr (TauCeti.BilinForm.isIsometry_iff.mpr fun _ _ ↦ rfl)⟩

@[simp, grind =] theorem coe_shearIsometryIntProd3_apply (x : ℤ × ℤ × ℤ) :
    (shearIsometryIntProd3 : (ℤ × ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ × ℤ)) x = (x.1 + x.2.1, x.2.1, x.2.2) := rfl

/-- `shearIsometryIntProd3` is an isometry rel boundary (`∈ autBoundarySubgroup`). -/
theorem shearIsometryIntProd3_mem_autBoundarySubgroup :
    shearIsometryIntProd3 ∈ autBoundarySubgroup oddBilinIntProd3 :=
  mem_autBoundarySubgroup_iff_exists_comp.mpr
    ⟨(Module.Dual.eval ℤ (ℤ × ℤ × ℤ) (0, -1, 0)).prod
      (0 : Module.Dual ℤ (ℤ × ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ), LinearMap.ext fun _ ↦ by ext <;> simp⟩

/-- `shearIsometryIntProd3` acts nontrivially on `modTwoCharSet oddBilinIntProd3`. -/
theorem shearIsometryIntProd3_not_mem_autBoundaryFixSubgroup :
    shearIsometryIntProd3 ∉ autBoundaryFixSubgroup oddBilinIntProd3 := fun hmem ↦ by
  have hchar : oddBilinIntProd3.IsModTwoCharVec (0, 1, 1) := fun y ↦ by
    have hev (a : ℤ) : (2 : ℤ) ∣ (a - a * a) := by
      rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k - 2 * k * k, by ring⟩
      · exact ⟨-2 * k * k - k, by ring⟩
    rw [show oddBilinIntProd3 (0, 1, 1) y - oddBilinIntProd3 y y =
      (y.2.1 - y.2.1 * y.2.1) - (y.2.2 - y.2.2 * y.2.2) by simp; ring]
    exact dvd_sub (hev y.2.1) (hev y.2.2)
  have hdvd := (mem_two_smul_top_iff_forall_dual_dvd _).mp
    ((boyerCharPerm_eq_one_iff.mp hmem.2) (0, 1, 1) hchar) (LinearMap.fst ℤ ℤ (ℤ × ℤ))
  norm_num at hdvd

/-- Strict inclusion `autBoundaryFixSubgroup < autBoundarySubgroup` on `oddBilinIntProd3`. -/
theorem autBoundaryFixSubgroup_lt_autBoundarySubgroup_oddBilinIntProd3 :
    autBoundaryFixSubgroup oddBilinIntProd3 < autBoundarySubgroup oddBilinIntProd3 :=
  lt_of_le_not_ge (autBoundaryFixSubgroup_le_autBoundarySubgroup _) fun hle ↦
    shearIsometryIntProd3_not_mem_autBoundaryFixSubgroup
      (hle shearIsometryIntProd3_mem_autBoundarySubgroup)

/-- Strict subgroup inclusion `autBoundarySubgroup oddBilinIntProd3 < ⊤`. -/
theorem autBoundarySubgroup_lt_top_oddBilinIntProd3 :
    autBoundarySubgroup oddBilinIntProd3 < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
  let negRad : oddBilinIntProd3.isometryGroup :=
    ⟨{ toFun x := (-x.1, x.2.1, x.2.2), invFun x := (-x.1, x.2.1, x.2.2)
       map_add' _ _ := Prod.ext (by dsimp; ring) rfl, map_smul' _ _ := Prod.ext (by dsimp; ring) rfl
       left_inv _ := Prod.ext (by dsimp; ring) rfl, right_inv _ := Prod.ext (by dsimp; ring) rfl },
      mem_isometryGroup.mpr (TauCeti.BilinForm.isIsometry_iff.mpr fun _ _ ↦ rfl)⟩
  have hmem : negRad ∈ autBoundarySubgroup oddBilinIntProd3 := htop.symm ▸ Subgroup.mem_top negRad
  have hk : ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∈ LinearMap.ker oddBilinIntProd3 :=
    LinearMap.mem_ker.mpr (LinearMap.ext fun _ ↦ by simp)
  have hfix := congr_arg Prod.fst (hmem.1 (1, 0, 0) hk); norm_num [negRad] at hfix
end OddSeparationWitness

/-! ### Part 4: standard Lean axioms Surjectivity in Saeki's Exact Sequence and Rank-`≤ 1`
Corollaries -/
section SaekiSurjectivity
private theorem exists_det_ne_zero_smul_mem_range_of_ker_eq_bot {R M : Type*} [CommRing R]
    [IsDomain R] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {α_M : BilinForm R M} (hker : LinearMap.ker α_M = ⊥) :
    ∃ d : R, d ≠ 0 ∧ ∀ η : Module.Dual R M, d • η ∈ LinearMap.range α_M := by
  let b := Module.Free.chooseBasis R M; let e := b.dualBasis.equiv b (Equiv.refl _)
  let f : M →ₗ[R] M := e.toLinearMap ∘ₗ α_M
  have hf : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot.mpr (e.injective.comp (LinearMap.ker_eq_bot.mp hker))
  have hdet : LinearMap.det f ≠ 0 := mt LinearMap.det_eq_zero_iff_ker_ne_bot.mp (not_not.mpr hf)
  let g := (LinearMap.toMatrixAlgEquiv b).symm (LinearMap.toMatrixAlgEquiv b f).adjugate
  have hfg : f ∘ₗ g = LinearMap.det f • LinearMap.id := (LinearMap.toMatrixAlgEquiv b).injective <|
    by change LinearMap.toMatrixAlgEquiv b (f * g) =
         LinearMap.toMatrixAlgEquiv b (LinearMap.det f • (1 : Module.End R M))
       rw [map_mul, AlgEquiv.apply_symm_apply, Matrix.mul_adjugate, map_smul, map_one,
         ← LinearMap.det_toMatrix b f]; rfl
  exact ⟨LinearMap.det f, hdet, fun η ↦ ⟨g (e η), e.injective <| by
    simpa [f] using LinearMap.congr_fun hfg (e η)⟩⟩

private theorem eq_zero_of_comp_bilinForm_comp_eq_zero_of_ker_eq_bot {R M : Type*} [CommRing R]
    [IsDomain R] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {α_M : BilinForm R M} (hker : LinearMap.ker α_M = ⊥) {L : Module.Dual R M →ₗ[R] M}
    (hL : α_M ∘ₗ L ∘ₗ α_M = 0) : L = 0 := by
  have hLα : L ∘ₗ α_M = 0 := LinearMap.ext fun m ↦ (LinearMap.ker_eq_bot.mp hker) <| by
    simpa [LinearMap.comp_assoc] using LinearMap.congr_fun hL m
  obtain ⟨d, hd, hmem⟩ := exists_det_ne_zero_smul_mem_range_of_ker_eq_bot hker
  refine LinearMap.ext fun η ↦ ?_; obtain ⟨m, hm⟩ := hmem η
  exact (smul_eq_zero.mp (by rw [← map_smul, ← hm]; exact LinearMap.congr_fun hLα m)).resolve_left
    hd

private theorem exists_add_dualToModuleTranspose_eq_of_even_diag {K : Type*} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {S : Module.Dual ℤ K →ₗ[ℤ] K}
    (hS_symm : LinearMap.dualToModuleTranspose S = S)
    (hS_even : ∀ η : Module.Dual ℤ K, (2 : ℤ) ∣ η (S η)) :
    ∃ C : Module.Dual ℤ K →ₗ[ℤ] K, C + LinearMap.dualToModuleTranspose C = S := by
  let b := (Module.Free.chooseBasis ℤ K).reindex
    (Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ K))
  let d := b.dualBasis; let a (i j) : ℤ := d i (S (d j))
  have ha_symm (i j) : a i j = a j i := by
    simpa [a, hS_symm] using LinearMap.apply_dualToModuleTranspose S (d i) (d j)
  let C := d.constr ℤ fun j ↦ (a j j / 2) • b j + ∑ i ∈ Finset.univ.filter (· < j), a i j • b i
  have hdC (i j) : d i (C (d j)) =
      (if j = i then a j j / 2 else 0) + (if i < j then a i j else 0) := by
    rw [d.constr_basis, map_add, map_smul, map_sum, b.dualBasis_apply_self, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    congr 1; simp_rw [d, map_smul, b.dualBasis_apply_self, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.univ.filter (· < j)) i (fun k ↦ a k j)]
    by_cases hij : i < j <;> simp [hij]
  refine ⟨C, d.ext fun j ↦ eq_of_forall_dual_apply_eq ℤ fun ψ ↦ ?_⟩
  rw [← d.sum_repr ψ]; simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congr_arg (d.repr ψ i • ·) ?_
  rw [LinearMap.add_apply, map_add, LinearMap.apply_dualToModuleTranspose, hdC i j, hdC j i]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [ne_of_lt hij, ne_of_gt hij, hij, not_lt.mpr (le_of_lt hij)]; rfl
  · simp only [↓reduceIte, lt_irrefl, add_zero]; obtain ⟨k, hk⟩ : (2 : ℤ) ∣ a i i := hS_even (d i)
    change a i i / 2 + a i i / 2 = a i i; omega
  · simp only [ne_of_gt hji, (ne_of_gt hji).symm, ↓reduceIte, hji, not_lt.mpr (le_of_lt hji),
      zero_add, add_zero]; exact (ha_symm i j).symm

private theorem exists_formVariation_split {K M : Type*}
    [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {α_M : BilinForm ℤ M} [Fact α_M.IsSymm] (hker : LinearMap.ker α_M = ⊥)
    {φ₀ : ((0 : BilinForm ℤ K).prod α_M).isometryGroup}
    (hφ₀ : φ₀ ∈ autBoundaryFixSubgroup ((0 : BilinForm ℤ K).prod α_M)) :
    ∃ V : FormVariation ((0 : BilinForm ℤ K).prod α_M),
      FormVariation.toIsometryGroupHom V = φ₀ := by
  have hα_M : α_M.IsSymm := Fact.out; let α₀ : BilinForm ℤ (K × M) := (0 : BilinForm ℤ K).prod α_M
  let iK := LinearMap.inl ℤ K M; let iM := LinearMap.inr ℤ K M
  let pK := LinearMap.fst ℤ K M; let pM := LinearMap.snd ℤ K M
  have hα₀_app (x : K × M) : α₀ x = Module.Dual.transpose pM (α_M x.2) :=
    LinearMap.ext fun _ ↦ by simp [α₀, pM, Module.Dual.transpose_apply]
  obtain ⟨V₀, hV₀⟩ := mem_autBoundarySubgroup_iff_exists_comp.mp hφ₀.1
  let B := pK ∘ₗ V₀ ∘ₗ Module.Dual.transpose pM; let Q := pM ∘ₗ V₀ ∘ₗ Module.Dual.transpose pM
  let Btr := (Module.evalEquiv ℤ M).symm.toLinearMap ∘ₗ Module.Dual.transpose B
  have hBtr (ηM : Module.Dual ℤ M) (ηK : Module.Dual ℤ K) : ηM (Btr ηK) = ηK (B ηM) := by
    change (Module.evalEquiv ℤ M (Btr ηK)) ηM = _; simp [Btr, Module.Dual.transpose_apply]
  have hQ_var : α_M.IsFormVariation Q := by
    have hiso₀ := TauCeti.BilinForm.isIsometry_iff.mp (mem_isometryGroup.mp φ₀.2)
    have hφM (m : M) : pM ((φ₀ : (K × M) ≃ₗ[ℤ] (K × M)) (0, m)) = m - Q (α_M m) := by
      have hm := congr_arg pM (LinearMap.congr_fun hV₀ (0, m))
      rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, LinearMap.coe_comp,
        Function.comp_apply, hα₀_app] at hm
      change m - pM ((φ₀ : (K × M) ≃ₗ[ℤ] (K × M)) (0, m)) = Q (α_M m) at hm; rw [← hm]; abel
    have hcomp_zero : α_M ∘ₗ (Q + LinearMap.dualToModuleTranspose Q -
        LinearMap.dualToModuleTranspose Q ∘ₗ α_M ∘ₗ Q) ∘ₗ α_M = 0 := LinearMap.ext₂ fun m₁ m₂ ↦ by
      have hisoM : α_M (m₁ - Q (α_M m₁)) (m₂ - Q (α_M m₂)) = α_M m₁ m₂ := by
        rw [← hφM m₁, ← hφM m₂]; simpa [α₀, pM] using hiso₀ (0, m₁) (0, m₂)
      have hQ₁ : α_M (LinearMap.dualToModuleTranspose Q (α_M m₁)) m₂ = α_M m₁ (Q (α_M m₂)) := by
        rw [hα_M.eq, ← _root_.LinearMap.apply_apply_bilinForm_eq]
      have hQ₂ : α_M (LinearMap.dualToModuleTranspose Q (α_M (Q (α_M m₁)))) m₂ =
          α_M (Q (α_M m₁)) (Q (α_M m₂)) := by
        rw [hα_M.eq, ← _root_.LinearMap.apply_apply_bilinForm_eq]
      change ((α_M ∘ₗ (Q + LinearMap.dualToModuleTranspose Q -
        LinearMap.dualToModuleTranspose Q ∘ₗ α_M ∘ₗ Q) ∘ₗ α_M) m₁) m₂ = 0
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
        map_sub, map_add, hQ₁, hQ₂]
      simp only [map_sub, LinearMap.sub_apply] at hisoM; linarith
    refine isFormVariation_dualToModuleTranspose_iff.mp ?_
    rw [isFormVariation_iff, LinearMap.dualToModuleTranspose_dualToModuleTranspose, add_comm]
    exact sub_eq_zero.mp (eq_zero_of_comp_bilinForm_comp_eq_zero_of_ker_eq_bot hker hcomp_zero)
  let S : Module.Dual ℤ K →ₗ[ℤ] K := B ∘ₗ α_M ∘ₗ Btr
  have hS_symm : LinearMap.dualToModuleTranspose S = S := linearMap_ext_dual fun η₂ η₁ ↦ by
    rw [LinearMap.apply_dualToModuleTranspose]
    simp only [S, LinearMap.coe_comp, Function.comp_apply, ← hBtr]; exact hα_M.eq (Btr η₁) (Btr η₂)
  have hS_even (η : Module.Dual ℤ K) : (2 : ℤ) ∣ η (S η) := by
    obtain ⟨vM, hvM⟩ := exists_isModTwoCharVec α_M
    have hv₀ : α₀.IsModTwoCharVec (0, vM) := fun ⟨_, m⟩ ↦ by simpa [α₀] using hvM m
    have hdvd := (mem_two_smul_top_iff_forall_dual_dvd _).mp
      ((boyerCharPerm_eq_one_iff.mp hφ₀.2) (0, vM) hv₀) (η.comp pK)
    have hm := congr_arg (η.comp pK) (LinearMap.congr_fun hV₀ (0, vM))
    change (η.comp pK) ((0, vM) - (φ₀ : (K × M) ≃ₗ[ℤ] (K × M)) (0, vM)) =
      η (pK (V₀ (α₀ (0, vM)))) at hm
    rw [hα₀_app] at hm; rw [hm.trans (hBtr (α_M vM) η).symm] at hdvd
    rw [show η (S η) = α_M vM (Btr η) - (α_M vM (Btr η) - α_M (Btr η) (Btr η)) by
      simp [S, ← hBtr]]
    exact dvd_sub hdvd (hvM (Btr η))
  obtain ⟨C, hC⟩ := exists_add_dualToModuleTranspose_eq_of_even_diag hS_symm hS_even
  let E : Module.Dual ℤ K →ₗ[ℤ] M := (Q ∘ₗ α_M - LinearMap.id) ∘ₗ Btr
  let V_lin : Module.Dual ℤ (K × M) →ₗ[ℤ] K × M :=
    iK ∘ₗ C ∘ₗ Module.Dual.transpose iK + iK ∘ₗ B ∘ₗ Module.Dual.transpose iM +
      iM ∘ₗ E ∘ₗ Module.Dual.transpose iK + iM ∘ₗ Q ∘ₗ Module.Dual.transpose iM
  have hΦ_split (Φ : Module.Dual ℤ (K × M)) (x : K × M) :
      Φ x = (Φ.comp iK) x.1 + (Φ.comp iM) x.2 := by
    conv_lhs => rw [show x = iK x.1 + iM x.2 from Prod.ext (add_zero x.1).symm (zero_add x.2).symm]
    rw [map_add]; rfl
  have hV_apply (Φ : Module.Dual ℤ (K × M)) :
      V_lin Φ = (C (Φ.comp iK) + B (Φ.comp iM), E (Φ.comp iK) + Q (Φ.comp iM)) := by
    ext <;> simp [V_lin, iK, iM, Module.Dual.transpose_apply, add_assoc]
  have hVtr_apply (Ψ : Module.Dual ℤ (K × M)) : LinearMap.dualToModuleTranspose V_lin Ψ =
      (LinearMap.dualToModuleTranspose C (Ψ.comp iK) +
          (B ∘ₗ α_M ∘ₗ LinearMap.dualToModuleTranspose Q - B) (Ψ.comp iM),
        Btr (Ψ.comp iK) + LinearMap.dualToModuleTranspose Q (Ψ.comp iM)) :=
    eq_of_forall_dual_apply_eq ℤ fun Φ ↦ by
      rw [LinearMap.apply_dualToModuleTranspose, hV_apply, hΦ_split Ψ, hΦ_split Φ]
      have hE_app : (Ψ.comp iM) (E (Φ.comp iK)) =
          (Φ.comp iK) (B (α_M (LinearMap.dualToModuleTranspose Q (Ψ.comp iM)))) -
            (Φ.comp iK) (B (Ψ.comp iM)) := by
        change (Ψ.comp iM) (Q (α_M (Btr (Φ.comp iK))) - Btr (Φ.comp iK)) = _
        rw [map_sub, _root_.LinearMap.apply_apply_bilinForm_eq, hα_M.eq, hBtr, hBtr]
      have hB_app : (Φ.comp iM) (Btr (Ψ.comp iK)) = (Ψ.comp iK) (B (Φ.comp iM)) := hBtr _ _
      simp only [map_add, map_sub, LinearMap.sub_apply, hE_app, hB_app, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.apply_dualToModuleTranspose]; ring
  have hcK (m : M) : (Module.Dual.transpose pM (α_M m)).comp iK = 0 :=
    LinearMap.ext fun _ ↦ by simp [pM, iK, Module.Dual.transpose_apply]
  have hcM (m : M) : (Module.Dual.transpose pM (α_M m)).comp iM = α_M m :=
    LinearMap.ext fun _ ↦ by simp [pM, iM, Module.Dual.transpose_apply]
  have hV_isVar : α₀.IsFormVariation V_lin := by
    rw [isFormVariation_iff]; refine LinearMap.ext fun Ψ ↦ ?_
    let wM := Btr (Ψ.comp iK) + LinearMap.dualToModuleTranspose Q (Ψ.comp iM)
    have hαVtr : α₀ (LinearMap.dualToModuleTranspose V_lin Ψ) = Module.Dual.transpose pM (α_M wM) :=
      by rw [hα₀_app, hVtr_apply]
    rw [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_comp,
      Function.comp_apply, hαVtr, hV_apply, hV_apply, hVtr_apply, hcK, hcM, map_zero, map_zero,
      zero_add, zero_add]
    have hC_app := LinearMap.congr_fun hC (Ψ.comp iK)
    have hQ_app := LinearMap.congr_fun hQ_var (Ψ.comp iM)
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, S, wM, Btr, map_add, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.coe_comp, Function.comp_apply] at hC_app ⊢; rw [← hC_app]; abel
    · simp only [Prod.snd_add, wM, E, map_add, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at hQ_app ⊢
      rw [← hQ_app]; abel
  refine ⟨⟨V_lin, hV_isVar⟩, Subtype.ext (LinearEquiv.ext fun x ↦ ?_)⟩
  have hsub : x - (x - V_lin (α₀ x)) = (B (α_M x.2), Q (α_M x.2)) := by
    rw [sub_sub_cancel, hα₀_app, hV_apply, hcK, hcM, map_zero, map_zero, zero_add, zero_add]
  have hx := LinearMap.congr_fun hV₀ x
  rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coe_comp, Function.comp_apply,
    hα₀_app] at hx
  exact sub_right_injective (hsub.trans (hx.trans (Prod.ext rfl rfl)).symm)

private theorem exists_kerProdQuotientKer_isometryEquiv {P : Type*} [AddCommGroup P]
    [Module.Finite ℤ P] (α : BilinForm ℤ P) [Fact α.IsSymm] :
    Nonempty (((0 : BilinForm ℤ (LinearMap.ker α)).prod
      (Fact.out : α.IsSymm).isRefl.quotientKer).IsometryEquiv α) := by
  have hα : α.IsSymm := Fact.out; let K := LinearMap.ker α
  have hfreeM : Module.Free ℤ (P ⧸ K) := Module.Free.of_equiv α.quotKerEquivRange.symm
  have hprojM : Module.Projective ℤ (P ⧸ K) := Module.Projective.of_free
  obtain ⟨s, hs⟩ := Module.projective_lifting_property K.mkQ LinearMap.id K.mkQ_surjective
  let projK : P →ₗ[ℤ] K := (LinearMap.id - s ∘ₗ K.mkQ).codRestrict K fun x ↦
    (Submodule.Quotient.mk_eq_zero K).mp <| sub_eq_zero.mpr (LinearMap.congr_fun hs (K.mkQ x)).symm
  have hCompl : IsCompl K (LinearMap.ker projK) := _root_.LinearMap.isCompl_of_proj fun ⟨k, hk⟩ ↦
    Subtype.ext <| by simp [projK, (Submodule.Quotient.mk_eq_zero K).mpr hk]
  exact ⟨(hα.isRefl.kerProdQuotientKerIsometryEquiv hCompl).symm⟩

private theorem ker_quotientKer_eq_bot {P : Type*} [AddCommGroup P] (α : BilinForm ℤ P)
    [Fact α.IsSymm] : LinearMap.ker (Fact.out : α.IsSymm).isRefl.quotientKer = ⊥ :=
  LinearMap.ker_eq_bot.mpr fun m₁ m₂ hm ↦ sub_eq_zero.mp <|
    (Fact.out : α.IsSymm).isRefl.nondegenerate_quotientKer.1 (m₁ - m₂) fun y ↦ by
      rw [LinearMap.map_sub, LinearMap.sub_apply, sub_eq_zero]; exact DFunLike.congr_fun hm y

private theorem eq_zero_of_isAlt_of_rank_le_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (hrank : Module.rank K V ≤ 1) {ω : BilinForm K V} (hω : ω.IsAlt) : ω = 0 := by
  obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.mp hrank; refine LinearMap.ext₂ fun u w ↦ ?_
  obtain ⟨r, rfl⟩ := hv₀ u; obtain ⟨s, rfl⟩ := hv₀ w; simp [hω v₀]
section ExportedSaekiInt
variable {P : Type*} [AddCommGroup P] [Module.Free ℤ P] [Module.Finite ℤ P]
/-- Under standard Lean axioms, surjectivity: `(toIsometryGroupHom (α := α)).range =
autBoundaryFixSubgroup α`. -/
theorem FormVariation.range_toIsometryGroupHom_eq_autBoundaryFixSubgroup
    (α : BilinForm ℤ P) [Fact α.IsSymm] :
    (FormVariation.toIsometryGroupHom (α := α)).range = autBoundaryFixSubgroup α := by
  refine le_antisymm (by rintro _ ⟨V, rfl⟩; exact V.toIsometryGroupHom_mem_autBoundaryFixSubgroup)
    fun φ hφ ↦ ?_
  have hα : α.IsSymm := Fact.out; let K := LinearMap.ker α; let M := P ⧸ K
  have hfreeM : Module.Free ℤ M := Module.Free.of_equiv α.quotKerEquivRange.symm
  let α_M : BilinForm ℤ M := hα.isRefl.quotientKer
  have hα_M_symm : Fact α_M.IsSymm := ⟨(hα.isRefl.isSymm_quotientKer_iff).mpr hα⟩
  obtain ⟨ψ⟩ := exists_kerProdQuotientKer_isometryEquiv α
  let α₀ := (0 : BilinForm ℤ K).prod α_M; let eψ : (K × M) ≃ₗ[ℤ] P := ψ.toLinearEquiv
  let φ₀_equiv : (K × M) ≃ₗ[ℤ] (K × M) := (eψ.trans (φ : P ≃ₗ[ℤ] P)).trans eψ.symm
  have hφ₀_iso : TauCeti.BilinForm.IsIsometry α₀ φ₀_equiv.toLinearMap :=
    TauCeti.BilinForm.isIsometry_iff.mpr fun x y ↦ by
      have hφ_iso := TauCeti.BilinForm.isIsometry_iff.mp (mem_isometryGroup.mp φ.2)
      change α₀ (ψ.symm ((φ : P ≃ₗ[ℤ] P) (ψ x))) (ψ.symm ((φ : P ≃ₗ[ℤ] P) (ψ y))) = α₀ x y
      rw [ψ.symm.map_app _ _, ← ψ.map_app y x]; exact hφ_iso (ψ x) (ψ y)
  let φ₀ : α₀.isometryGroup := ⟨φ₀_equiv, mem_isometryGroup.mpr hφ₀_iso⟩
  obtain ⟨V_P, hVP⟩ := mem_autBoundarySubgroup_iff_exists_comp.mp hφ.1
  have hφ₀_bdy : φ₀ ∈ autBoundarySubgroup α₀ := mem_autBoundarySubgroup_iff_exists_comp.mpr
    ⟨eψ.symm.toLinearMap ∘ₗ V_P ∘ₗ Module.Dual.transpose eψ.symm.toLinearMap,
      LinearMap.ext fun x ↦ by
        have hαψ : Module.Dual.transpose eψ.symm.toLinearMap (α₀ x) = α (eψ x) :=
          LinearMap.ext fun y ↦ by
            change α₀ x (ψ.symm y) = α (ψ x) y; rw [← ψ.map_app (ψ.symm y) x, ψ.apply_symm_apply]
        have hx := congr_arg eψ.symm (LinearMap.congr_fun hVP (eψ x))
        rw [LinearMap.sub_apply, LinearMap.id_apply, _root_.map_sub eψ.symm, eψ.symm_apply_apply,
          LinearMap.coe_comp, Function.comp_apply, ← hαψ] at hx; exact hx⟩
  have hφ₀_fix : boyerCharPerm φ₀ = 1 := boyerCharPerm_eq_one_iff.mpr fun v₀ hv₀ ↦ by
    have hv : α.IsModTwoCharVec (ψ v₀) := fun y ↦ by
      have h1 : α (ψ v₀) y = α₀ v₀ (ψ.symm y) := by
        conv_lhs => rw [← ψ.apply_symm_apply y]; exact ψ.map_app (ψ.symm y) v₀
      have h2 : α y y = α₀ (ψ.symm y) (ψ.symm y) := by
        conv_lhs => rw [← ψ.apply_symm_apply y]; exact ψ.map_app (ψ.symm y) (ψ.symm y)
      rw [h1, h2]; exact hv₀ (ψ.symm y)
    have hmem := (boyerCharPerm_eq_one_iff.mp hφ.2) (ψ v₀) hv
    rw [Submodule.mem_smul_pointwise_iff_exists] at hmem ⊢; obtain ⟨z, _, hz⟩ := hmem
    refine ⟨eψ.symm z, trivial, ?_⟩
    have hsub : v₀ - (φ₀ : (K × M) ≃ₗ[ℤ] (K × M)) v₀ =
        eψ.symm (eψ v₀ - (φ : P ≃ₗ[ℤ] P) (eψ v₀)) := by simp [φ₀, φ₀_equiv]
    rw [hsub, show eψ v₀ = ψ v₀ from rfl, ← hz]; exact (eψ.symm.map_smul (2 : ℤ) z).symm
  obtain ⟨V₀, hV₀⟩ := exists_formVariation_split (ker_quotientKer_eq_bot α) ⟨hφ₀_bdy, hφ₀_fix⟩
  refine ⟨FormVariation.congr ψ V₀, Subtype.ext (LinearEquiv.ext fun x ↦ ?_)⟩
  have hV₀_end : V₀.toEnd (ψ.symm x) = φ₀_equiv (ψ.symm x) := by
    change (FormVariation.toIsometryGroupHom V₀ : (K × M) ≃ₗ[ℤ] (K × M)) (ψ.symm x) = _; rw [hV₀]
  have hφ₀_app : φ₀_equiv (ψ.symm x) = ψ.symm ((φ : P ≃ₗ[ℤ] P) x) := by
    change ψ.symm ((φ : P ≃ₗ[ℤ] P) (ψ (ψ.symm x))) = _; rw [ψ.apply_symm_apply]
  change (FormVariation.congr ψ V₀).toEnd x = (φ : P ≃ₗ[ℤ] P) x
  rw [FormVariation.toEnd_congr_apply, hV₀_end, hφ₀_app, ψ.apply_symm_apply]

/-- Rational Poincare–Lefschetz rank identity `rank ℚ (ℚ ⊗[ℤ] coker α) = rank ℤ (ker α)`. -/
theorem rank_baseChange_rat_coker_eq_rank_ker (α : BilinForm ℤ P) [Fact α.IsSymm] :
    Module.rank ℚ (ℚ ⊗[ℤ] (Module.Dual ℤ P ⧸ LinearMap.range α)) =
      Module.rank ℤ (LinearMap.ker α) := by
  have hα : α.IsSymm := Fact.out; let K := LinearMap.ker α; let M := P ⧸ K
  have hfreeM : Module.Free ℤ M := Module.Free.of_equiv α.quotKerEquivRange.symm
  let α_M : BilinForm ℤ M := hα.isRefl.quotientKer
  obtain ⟨ψ⟩ := exists_kerProdQuotientKer_isometryEquiv α; let α₀ := (0 : BilinForm ℤ K).prod α_M
  let dEquiv : Module.Dual ℤ P ≃ₗ[ℤ] Module.Dual ℤ (K × M) :=
    { toFun η := η.comp (ψ : (K × M) ≃ₗ[ℤ] P).toLinearMap, map_add' _ _ := rfl, map_smul' _ _ := rfl
      invFun η := η.comp (ψ.symm : P ≃ₗ[ℤ] K × M).toLinearMap
      left_inv η := LinearMap.ext fun x ↦ by simp, right_inv η := LinearMap.ext fun x ↦ by simp }
  have hmap_range : (LinearMap.range α).map dEquiv.toLinearMap = LinearMap.range α₀ := by
    ext η; simp only [Submodule.mem_map, LinearMap.mem_range]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; refine ⟨ψ.symm x, LinearMap.ext fun y ↦ ?_⟩
      change α₀ (ψ.symm x) y = α x (ψ y); rw [← ψ.map_app y (ψ.symm x), ψ.apply_symm_apply]
    · rintro ⟨x, rfl⟩; exact ⟨α (ψ x), ⟨ψ x, rfl⟩, LinearMap.ext fun y ↦ ψ.map_app y x⟩
  let cokerEquiv₁ := Submodule.Quotient.equiv _ _ dEquiv hmap_range
  let iK := LinearMap.inl ℤ K M; let pK := LinearMap.fst ℤ K M; let iM := LinearMap.inr ℤ K M
  let pM := LinearMap.snd ℤ K M; let qM := Submodule.mkQ (LinearMap.range α_M)
  let splitMap := (Module.Dual.transpose iK).prod (qM ∘ₗ Module.Dual.transpose iM)
  have hker_split : LinearMap.ker splitMap = LinearMap.range α₀ := by
    ext Φ; rw [LinearMap.mem_ker, LinearMap.mem_range]; refine ⟨fun hΦ₀ ↦ ?_, ?_⟩
    · have hK : Φ.comp iK = 0 := congr_arg Prod.fst hΦ₀
      obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero _).mp (congr_arg Prod.snd hΦ₀)
      refine ⟨(0, m), LinearMap.ext fun p ↦ ?_⟩
      have hp : Φ p = (Φ.comp iK) p.1 + (Φ.comp iM) p.2 := by
        conv_lhs => rw [show p = iK p.1 + iM p.2 from
          Prod.ext (add_zero p.1).symm (zero_add p.2).symm]
        rw [map_add]; rfl
      have hMp : (Φ.comp iM) p.2 = α_M m p.2 := (LinearMap.congr_fun hm p.2).symm
      rw [hp, hK, hMp, LinearMap.zero_apply, zero_add]; simp [α₀]
    · rintro ⟨⟨k, m⟩, rfl⟩
      exact Prod.ext (LinearMap.ext fun _ ↦ by simp [splitMap, α₀, iK, Module.Dual.transpose_apply])
        ((Submodule.Quotient.mk_eq_zero _).mpr
          ⟨m, LinearMap.ext fun _ ↦ by simp [α₀, iM, Module.Dual.transpose_apply]⟩)
  have hsurj_split : Function.Surjective splitMap := fun ⟨ηK, y⟩ ↦ by
    induction y using Submodule.Quotient.induction_on with | H ηM =>
    refine ⟨ηK.comp pK + ηM.comp pM,
      Prod.ext (LinearMap.ext fun _ ↦ by simp [splitMap, iK, pK, pM, Module.Dual.transpose_apply])
        (congr_arg qM (LinearMap.ext fun _ ↦ by simp [iM, pK, pM, Module.Dual.transpose_apply]))⟩
  let cokerEquiv₂ := (Submodule.quotEquivOfEq _ _ hker_split.symm).trans
    (splitMap.quotKerEquivOfSurjective hsurj_split)
  obtain ⟨d, hd, hmem_d⟩ :=
    exists_det_ne_zero_smul_mem_range_of_ker_eq_bot (ker_quotientKer_eq_bot α)
  have hsub : Subsingleton (ℚ ⊗[ℤ] (Module.Dual ℤ M ⧸ LinearMap.range α_M)) :=
    (subsingleton_iff_forall_eq 0).mpr fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul q y =>
        induction y using Submodule.Quotient.induction_on with | H η =>
        have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
        have hdy : d • (Submodule.Quotient.mk η : Module.Dual ℤ M ⧸ LinearMap.range α_M) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (hmem_d η)
        calc q ⊗ₜ[ℤ] (Submodule.Quotient.mk η : Module.Dual ℤ M ⧸ LinearMap.range α_M)
          _ = (q / (d : ℚ)) ⊗ₜ[ℤ] (d • Submodule.Quotient.mk η) := by
              rw [← TensorProduct.smul_tmul, zsmul_eq_mul, mul_div_cancel₀ _ hdq]
          _ = 0 := by rw [hdy, TensorProduct.tmul_zero]
      | add _ _ hx hy => rw [hx, hy, add_zero]
  let projFst : ((ℚ ⊗[ℤ] Module.Dual ℤ K) × (ℚ ⊗[ℤ] (Module.Dual ℤ M ⧸ LinearMap.range α_M)))
      ≃ₗ[ℚ] (ℚ ⊗[ℤ] Module.Dual ℤ K) :=
    { toFun := Prod.fst, map_add' _ _ := rfl, map_smul' _ _ := rfl, invFun x := (x, 0)
      left_inv := fun ⟨_, y⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 y), right_inv _ := rfl }
  let ratEquiv := (LinearEquiv.baseChange ℤ ℚ _ _ (cokerEquiv₁.trans cokerEquiv₂)).trans <|
    (TensorProduct.prodRight ℤ ℚ ℚ (Module.Dual ℤ K)
      (Module.Dual ℤ M ⧸ LinearMap.range α_M)).trans projFst
  let bK := Module.Free.chooseBasis ℤ K; let bDualK := bK.dualBasis.baseChange ℚ
  rw [ratEquiv.rank_eq, ← bDualK.mk_eq_rank'', ← bK.mk_eq_rank'']

/-- When `Module.rank ℚ (ℚ ⊗[ℤ] coker α) ≤ 1`, `FormVariation.toIsometryGroupHom` is injective. -/
theorem FormVariation.toIsometryGroupHom_injective_of_rank_coker_le_one {α : BilinForm ℤ P}
    [Fact α.IsSymm] (hrank : Module.rank ℚ (ℚ ⊗[ℤ] (Module.Dual ℤ P ⧸ LinearMap.range α)) ≤ 1) :
    Function.Injective (FormVariation.toIsometryGroupHom (α := α)) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro V hV
  let κB : BilinForm ℤ (Module.Dual ℤ P ⧸ LinearMap.range α) := (kerToSkewForm ⟨V, hV⟩).1
  have hκ_skew : κB.IsSkewSymm := (kerToSkewForm ⟨V, hV⟩).2
  have hκ_alt_Q : (BilinForm.baseChange ℚ κB).IsAlt :=
    LinearMap.BilinMap.isAlt_iff_isSkewSymm_of_noZeroSMulDivisors.mpr fun z₁ z₂ ↦ by
      induction z₁ using TensorProduct.inductionOn with
      | tmul q₁ x =>
        induction z₂ using TensorProduct.inductionOn with
        | tmul q₂ y => simp [BilinForm.baseChange_tmul, hκ_skew.eq x y, mul_comm]
        | add _ _ hx hy => simp [hx, hy, add_comm]
      | add _ _ hx hy => simp [hx, hy, add_comm]
  have hκ0 : κB = 0 := (BilinForm.baseChange_eq_zero_iff (A := ℚ) κB).mp
    (eq_zero_of_isAlt_of_rank_le_one hrank hκ_alt_Q)
  exact congr_arg Subtype.val <| (kerToIsometryGroupHomEquiv α).map_eq_one_iff.mp <|
    Multiplicative.toAdd.injective <| Subtype.ext hκ0

/-- When `Module.rank ℚ (ℚ ⊗[ℤ] coker α) ≤ 1`, `FormVariation α ≃* autBoundaryFixSubgroup α`. -/
noncomputable def FormVariation.mulEquivAutBoundaryFixOfRankCokerLeOne (α : BilinForm ℤ P)
    [Fact α.IsSymm] (hrank : Module.rank ℚ (ℚ ⊗[ℤ] (Module.Dual ℤ P ⧸ LinearMap.range α)) ≤ 1) :
    FormVariation α ≃* autBoundaryFixSubgroup α :=
  (MulEquiv.ofBijective (FormVariation.toIsometryGroupHom (α := α)).rangeRestrict
    ⟨fun _ _ h ↦ FormVariation.toIsometryGroupHom_injective_of_rank_coker_le_one hrank
      (congr_arg Subtype.val h),
      (FormVariation.toIsometryGroupHom (α := α)).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr (FormVariation.range_toIsometryGroupHom_eq_autBoundaryFixSubgroup α))

/-- When `Module.rank ℤ (LinearMap.ker α) ≤ 1`, `FormVariation α ≃* autBoundaryFixSubgroup α`. -/
noncomputable def FormVariation.mulEquivAutBoundaryFixOfRankKerLeOne (α : BilinForm ℤ P)
    [Fact α.IsSymm] (hrank : Module.rank ℤ (LinearMap.ker α) ≤ 1) :
    FormVariation α ≃* autBoundaryFixSubgroup α :=
  FormVariation.mulEquivAutBoundaryFixOfRankCokerLeOne α
    ((rank_baseChange_rat_coker_eq_rank_ker α).le.trans hrank)
end ExportedSaekiInt
end SaekiSurjectivity
end LinearMap.BilinForm
