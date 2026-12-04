module

public import PaperLib.AlgebraicGeometry.Deformation.SchlessingerFunctor
public import PaperLib.NumberTheory.AbelianVariety.SerreTate.CanonicalLift
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Perfect
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Constant

import PaperLib.AlgebraicGeometry.Deformation.ArtinianThickening
import PaperLib.NumberTheory.GaloisDeformation.Schlessinger
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Scheme
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
import TauCeti.Algebra.Category.CommGrpCat.FiniteGeneration
import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.FiniteLocallyFree
import TauCeti.RingTheory.Deformation.ArtinLocalAlg

/-!
# Serre--Tate Coordinates and Bilinear Parameterization for Ordinary BT Extensions

Develops `PrincipalUnits A` (`1 + 𝔪_A`, reusing `PaperLib.SerreTate.FormalGm`), uniform `p^n`-power
annihilation, the Kummer isomorphism `Rˣ ⧸ (Rˣ)^{p^n} ≃* 1 + 𝔪_A`, bilinear `q`-parameters
`BilinQParam`, Schlessinger conditions `H0`--`H4` and tangent space for `bilinQParamFunctor`,
`OrdinaryBarsottiTateExtension` (bridging directly to `PaperLib.SerreTate.ConnectedEtaleExtension`
and `PaperLib.SerreTate.DeformationClass` alongside level-`n` finite locally free group scheme
truncations and Kummer invariants), Cartier duality, `serreTateBilinearQParamArtinEquiv`,
`ordinaryBTExtensionFunctorNatIso`, Schlessinger conditions `H0`--`H4` for
`ordinaryBTExtensionFunctor`, and a concrete `ZMod 3` witness.
All results are proved under standard Lean axioms.
-/

public section

open CategoryTheory Limits IsLocalRing AlgebraicGeometry PaperLib TauCeti TauCeti.Deformation
open scoped DualNumber TensorProduct

namespace PaperLib.AlgebraicGeometry.RMRosatiSerreTate

universe u v w₁ w₂

/-! ### 1. Principal Units, Exponentiation Kill, Exact Kummer Isomorphism, and Bilinear `q` -/

section PrincipalUnitsTheory
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- Subgroup `1 + 𝔪_A` of principal units inside `A.obj.leftˣ`, reusing
`PaperLib.SerreTate.FormalGm`. -/
abbrev PrincipalUnits (A : ArtinLocalAlg W k) : Subgroup A.obj.leftˣ := SerreTate.FormalGm A
theorem principalUnits_def (A : ArtinLocalAlg W k) :
    PrincipalUnits A = (Units.map A.augmentation.toRingHom.toMonoidHom).ker :=
  Subgroup.ext fun _ ↦ SerreTate.mem_formalGm_iff.trans <| by
    rw [MonoidHom.mem_ker, Units.ext_iff]; rfl
theorem mem_principalUnits_iff {A : ArtinLocalAlg W k} {u : A.obj.leftˣ} :
    u ∈ PrincipalUnits A ↔ A.augmentation (u : A.obj.left) = 1 := SerreTate.mem_formalGm_iff
theorem mem_principalUnits_iff_sub_one_mem {A : ArtinLocalAlg W k} {u : A.obj.leftˣ} :
    u ∈ PrincipalUnits A ↔ (u : A.obj.left) - 1 ∈ maximalIdeal A.obj.left := by
  rw [mem_principalUnits_iff, ← ArtinLocalAlg.augmentation_eq_zero_iff, map_sub, map_one,
    sub_eq_zero]
/-- Principal unit `1 + m ∈ PrincipalUnits A` built from `m ∈ maximalIdeal A.obj.left`. -/
noncomputable abbrev principalUnitOfMaximalIdeal {A : ArtinLocalAlg W k}
    (m : maximalIdeal A.obj.left) : PrincipalUnits A := SerreTate.oneAddEquivFormalGm A m
theorem coe_principalUnitOfMaximalIdeal {A : ArtinLocalAlg W k} (m : maximalIdeal A.obj.left) :
    ((principalUnitOfMaximalIdeal m : A.obj.leftˣ) : A.obj.left) = 1 + (m : A.obj.left) :=
  SerreTate.oneAddEquivFormalGm_apply_val A m
/-- Functoriality of `PrincipalUnits` along `f : A ⟶ B` in `ArtinLocalAlg W k`. -/
abbrev principalUnitsMap {A B : ArtinLocalAlg W k} (f : A ⟶ B) :
    PrincipalUnits A →* PrincipalUnits B := SerreTate.FormalGm.map f
theorem coe_principalUnitsMap_apply {A B : ArtinLocalAlg W k} (f : A ⟶ B) (u : PrincipalUnits A) :
    ((principalUnitsMap f u : B.obj.leftˣ) : B.obj.left) = f.hom.left.hom (u.1 : A.obj.left) :=
  SerreTate.FormalGm.map_val f u
theorem principalUnitsMap_id (A : ArtinLocalAlg W k) :
    principalUnitsMap (𝟙 A) = MonoidHom.id (PrincipalUnits A) := SerreTate.FormalGm.map_id A
theorem principalUnitsMap_comp {A B C : ArtinLocalAlg W k} (f : A ⟶ B) (g : B ⟶ C) :
    principalUnitsMap (f ≫ g) = (principalUnitsMap g).comp (principalUnitsMap f) :=
  SerreTate.FormalGm.map_comp f g
theorem surjective_principalUnitsMap_of_surjective {A B : ArtinLocalAlg W k} (f : A ⟶ B)
    (hf : Function.Surjective f.hom.left.hom) : Function.Surjective (principalUnitsMap f) := by
  intro v; obtain ⟨m, hm⟩ := hf ((v.1 : B.obj.left) - 1)
  have hm_max : m ∈ maximalIdeal A.obj.left := by
    rw [← ArtinLocalAlg.augmentation_eq_zero_iff, ← ArtinLocalAlg.augmentation_hom_apply f m, hm,
      ArtinLocalAlg.augmentation_eq_zero_iff]; exact mem_principalUnits_iff_sub_one_mem.mp v.2
  refine ⟨principalUnitOfMaximalIdeal ⟨m, hm_max⟩, Subtype.ext (Units.ext ?_)⟩
  simp only [coe_principalUnitsMap_apply, coe_principalUnitOfMaximalIdeal, map_add, map_one, hm]
  ring
variable (W k) in
/-- Formal multiplicative group `𝔾̂_m : ArtinLocalAlg W k ⥤ CommGrpCat` given by `A ↦ 1 + 𝔪_A`. -/
@[expose] def formalGmFunctor : ArtinLocalAlg W k ⥤ CommGrpCat.{v} where
  obj A := CommGrpCat.of (PrincipalUnits A); map f := CommGrpCat.ofHom (principalUnitsMap f)
  map_id _ := by ext u; simp
  map_comp _ _ := by ext u; simp
@[simp, grind =] theorem formalGmFunctor_map_apply {A B : ArtinLocalAlg W k} (f : A ⟶ B)
    (u : PrincipalUnits A) : (formalGmFunctor W k).map f u = principalUnitsMap f u := rfl
scoped instance instSubsingletonPrincipalUnitsResidue :
    Subsingleton (PrincipalUnits (ArtinLocalAlg.residue W k)) where
  allEq u v := Subtype.ext (Units.ext <| by
    have h1 := mem_principalUnits_iff.mp u.2; have h2 := mem_principalUnits_iff.mp v.2
    change (ArtinLocalAlg.residue W k).augmentation (u.1 : _) = 1 at h1
    change (ArtinLocalAlg.residue W k).augmentation (v.1 : _) = 1 at h2
    rw [ArtinLocalAlg.augmentation_residue] at h1 h2; exact h1.trans h2.symm)
/-- Over an Artin local `W`-algebra of residue characteristic `p`, `(1 + 𝔪_A)^{p^N} = 1` for
sufficiently large `N`. -/
theorem exists_pow_prime_pow_eq_one_principalUnits (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : ArtinLocalAlg W k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ u ∈ PrincipalUnits A, u ^ (p ^ n) = 1 := by
  obtain ⟨N, hN⟩ := SerreTate.exists_formalGm_pow_p_pow_eq_one p A
  refine ⟨N, fun n hn u hu ↦ ?_⟩
  have h1 : u ^ (p ^ N) = 1 := congrArg Subtype.val (hN ⟨u, hu⟩)
  rw [show p ^ n = p ^ N * p ^ (n - N) by rw [← pow_add, Nat.add_sub_of_le hn], pow_mul, h1,
    one_pow]
/-- Subgroup `(A.obj.leftˣ)^m` of `m`-th powers in `A.obj.leftˣ`. -/
def unitPowSubgroup (A : ArtinLocalAlg W k) (m : ℕ) : Subgroup A.obj.leftˣ :=
  (powMonoidHom m : A.obj.leftˣ →* A.obj.leftˣ).range
theorem unitPowSubgroup_def (A : ArtinLocalAlg W k) (m : ℕ) :
    unitPowSubgroup A m = (powMonoidHom m : A.obj.leftˣ →* A.obj.leftˣ).range := by
  rw [unitPowSubgroup]
@[grind =] theorem mem_unitPowSubgroup_iff {A : ArtinLocalAlg W k} {m : ℕ}
    {u : A.obj.leftˣ} : u ∈ unitPowSubgroup A m ↔ ∃ v : A.obj.leftˣ, v ^ m = u := by
  rw [unitPowSubgroup_def]; rfl
theorem disjoint_principalUnits_unitPowSubgroup (p : ℕ) [Fact p.Prime] [CharP k p]
    {A : ArtinLocalAlg W k} {n : ℕ} (hkill : ∀ u ∈ PrincipalUnits A, u ^ (p ^ n) = 1) :
    Disjoint (PrincipalUnits A) (unitPowSubgroup A (p ^ n)) := by
  rw [disjoint_iff, Subgroup.eq_bot_iff_forall]; rintro u ⟨huP, v, hv⟩
  change v ^ (p ^ n) = u at hv; have hu_aug := mem_principalUnits_iff.mp huP
  rw [← hv, Units.val_pow_eq_pow_val, map_pow] at hu_aug
  have hv1 : A.augmentation (v : A.obj.left) = 1 := by_contra fun hne ↦
    pow_ne_zero (p ^ n) (sub_ne_zero.mpr hne) (by rw [sub_pow_char_pow, one_pow, hu_aug, sub_self])
  rw [← hv]; exact hkill v (mem_principalUnits_iff.mpr hv1)
theorem sup_principalUnits_unitPowSubgroup (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (A : ArtinLocalAlg W k) (n : ℕ) : PrincipalUnits A ⊔ unitPowSubgroup A (p ^ n) = ⊤ := by
  rw [eq_top_iff]; intro x _
  let c : k := A.augmentation (x : A.obj.left); let d : k := (frobeniusEquiv k p).symm^[n] c
  have hdc : d ^ (p ^ n) = c := iterate_frobeniusEquiv_symm_pow_p_pow k p c n
  have hd_ne : d ≠ 0 := fun hd0 ↦ (ArtinLocalAlg.isUnit_iff_augmentation_ne_zero (A := A)).mp
    x.isUnit (hdc.symm.trans (by rw [hd0, zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)]))
  obtain ⟨y, hy⟩ := A.augmentation_surjective d
  let v : A.obj.leftˣ :=
    ((ArtinLocalAlg.isUnit_iff_augmentation_ne_zero (A := A)).mpr (hy.symm ▸ hd_ne)).unit
  have huP : x * (v ^ (p ^ n))⁻¹ ∈ PrincipalUnits A := by
    rw [mem_principalUnits_iff]; change A.augmentation ((x : A.obj.left) * ((v ^ (p ^ n))⁻¹ : _)) =
      1
    rw [map_mul, map_units_inv, Units.val_pow_eq_pow_val, map_pow, show A.augmentation v =
      d from hy,
      hdc]
    exact mul_inv_cancel₀ ((ArtinLocalAlg.isUnit_iff_augmentation_ne_zero (A := A)).mp x.isUnit)
  rw [show x = (x * (v ^ (p ^ n))⁻¹) * (v ^ (p ^ n)) by group]
  exact Subgroup.mul_mem_sup huP (mem_unitPowSubgroup_iff.mpr ⟨v, rfl⟩)
/-- Exact `p^n`-power Kummer isomorphism `A.obj.leftˣ ⧸ (A.obj.leftˣ)^{p^n} ≃* PrincipalUnits A`
whenever `(1 + 𝔪_A)^{p^n} = 1` (in particular for all `n ≥ N`). -/
noncomputable def unitQuotPowMulEquivPrincipalUnits (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (A : ArtinLocalAlg W k) (n : ℕ)
    (hkill : ∀ u ∈ PrincipalUnits A, u ^ (p ^ n) = 1) :
    (A.obj.leftˣ ⧸ unitPowSubgroup A (p ^ n)) ≃* PrincipalUnits A :=
  let φ := (QuotientGroup.mk' (unitPowSubgroup A (p ^ n))).comp (PrincipalUnits A).subtype
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun u hu ↦ by
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff] at hu
    have hdisj := disjoint_principalUnits_unitPowSubgroup p hkill
    rw [disjoint_iff, Subgroup.eq_bot_iff_forall] at hdisj; exact Subtype.ext (hdisj u.1 ⟨u.2, hu⟩)
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨u, hu, _, _, huw⟩ := Subgroup.mem_sup.mp
      ((sup_principalUnits_unitPowSubgroup p A n).symm ▸ Subgroup.mem_top x)
    refine ⟨⟨u, hu⟩, ?_⟩
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply, QuotientGroup.eq]
    change (u : A.obj.leftˣ)⁻¹ * x ∈ unitPowSubgroup A (p ^ n); rwa [← huw, inv_mul_cancel_left]
  (MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm
@[simp, grind =] theorem unitQuotPowMulEquivPrincipalUnits_symm_apply (p : ℕ) [Fact p.Prime]
    [CharP k p] [PerfectRing k p] (A : ArtinLocalAlg W k) (n : ℕ)
    (hkill : ∀ u ∈ PrincipalUnits A, u ^ (p ^ n) = 1) (u : PrincipalUnits A) :
    (unitQuotPowMulEquivPrincipalUnits p A n hkill).symm u =
      QuotientGroup.mk (u : A.obj.leftˣ) := by rw [unitQuotPowMulEquivPrincipalUnits]; rfl
@[simp, grind =] theorem unitQuotPowMulEquivPrincipalUnits_mk (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (A : ArtinLocalAlg W k) (n : ℕ)
    (hkill : ∀ u ∈ PrincipalUnits A, u ^ (p ^ n) = 1) (u : PrincipalUnits A) :
    unitQuotPowMulEquivPrincipalUnits p A n hkill (QuotientGroup.mk (u : A.obj.leftˣ)) = u :=
  (unitQuotPowMulEquivPrincipalUnits p A n hkill).apply_symm_apply u
end PrincipalUnitsTheory

section BilinearQParamSection
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]
/-- A bilinear Serre--Tate `q`-parameter `Y × X → 1 + 𝔪_A` over `A : ArtinLocalAlg W k`. -/
structure BilinQParam (A : ArtinLocalAlg W k) (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] where
  /-- Underlying bilinear map into `PrincipalUnits A`. -/
  toFun : Y → X → PrincipalUnits A
  /-- Additivity in the first argument (`Y`). -/
  map_add_left' : ∀ y₁ y₂ x, toFun (y₁ + y₂) x = toFun y₁ x * toFun y₂ x
  /-- Additivity in the second argument (`X`). -/
  map_add_right' : ∀ y x₁ x₂, toFun y (x₁ + x₂) = toFun y x₁ * toFun y x₂
namespace BilinQParam
section API
variable {A : ArtinLocalAlg W k} {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X]
instance : CoeFun (BilinQParam A Y X) (fun _ ↦ Y → X → PrincipalUnits A) := ⟨toFun⟩
@[ext] theorem ext {q₁ q₂ : BilinQParam A Y X} (h : ∀ y x, q₁ y x = q₂ y x) : q₁ = q₂ := by
  cases q₁; cases q₂; congr; funext y x; exact h y x
@[simp, grind =] theorem map_add_left (q : BilinQParam A Y X) (y₁ y₂ : Y) (x : X) :
    q (y₁ + y₂) x = q y₁ x * q y₂ x := q.map_add_left' y₁ y₂ x
@[simp, grind =] theorem map_add_right (q : BilinQParam A Y X) (y : Y) (x₁ x₂ : X) :
    q y (x₁ + x₂) = q y x₁ * q y x₂ := q.map_add_right' y x₁ x₂
@[simp, grind =] theorem map_zero_left (q : BilinQParam A Y X) (x : X) : q 0 x = 1 :=
  mul_left_cancel ((q.map_add_left 0 0 x).symm.trans (by simp [mul_one]))
@[simp, grind =] theorem map_zero_right (q : BilinQParam A Y X) (y : Y) : q y 0 = 1 :=
  mul_left_cancel ((q.map_add_right y 0 0).symm.trans (by simp [mul_one]))
@[simp, grind =] theorem map_neg_left (q : BilinQParam A Y X) (y : Y) (x : X) :
    q (-y) x = (q y x)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← q.map_add_left, neg_add_cancel, q.map_zero_left]
@[simp, grind =] theorem map_neg_right (q : BilinQParam A Y X) (y : Y) (x : X) :
    q y (-x) = (q y x)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← q.map_add_right, neg_add_cancel, q.map_zero_right]
/-- `BilinQParam A Y X` as a bilinear additive homomorphism `Y →+ X →+ Additive (1 + 𝔪_A)`. -/
def toAddHom (q : BilinQParam A Y X) : Y →+ X →+ Additive (PrincipalUnits A) :=
  ⟨⟨fun y ↦ ⟨⟨fun x ↦ Additive.ofMul (q y x), congrArg Additive.ofMul (q.map_zero_right y)⟩,
      fun x₁ x₂ ↦ congrArg Additive.ofMul (q.map_add_right y x₁ x₂)⟩,
    AddMonoidHom.ext fun x ↦ congrArg Additive.ofMul (q.map_zero_left x)⟩,
   fun y₁ y₂ ↦ AddMonoidHom.ext fun x ↦ congrArg Additive.ofMul (q.map_add_left y₁ y₂ x)⟩
theorem toAddHom_apply (q : BilinQParam A Y X) (y : Y) (x : X) :
    q.toAddHom y x = Additive.ofMul (q y x) := by rw [toAddHom]; rfl
@[simp, grind =] theorem map_zsmul_left (q : BilinQParam A Y X) (n : ℤ) (y : Y) (x : X) :
    q (n • y) x = (q y x) ^ n := by
  have h := congrArg (fun f : X →+ Additive (PrincipalUnits A) ↦ Additive.toMul (f x))
    (q.toAddHom.map_zsmul n y)
  rwa [AddMonoidHom.zsmul_apply, q.toAddHom_apply, q.toAddHom_apply, toMul_zsmul] at h
@[simp, grind =] theorem map_zsmul_right (q : BilinQParam A Y X) (y : Y) (n : ℤ) (x : X) :
    q y (n • x) = (q y x) ^ n := by
  have h := congrArg Additive.toMul ((q.toAddHom y).map_zsmul n x)
  rwa [q.toAddHom_apply, q.toAddHom_apply, toMul_zsmul] at h
@[simp, grind =] theorem map_nsmul_left (q : BilinQParam A Y X) (n : ℕ) (y : Y) (x : X) :
    q (n • y) x = (q y x) ^ n := by simpa using q.map_zsmul_left (n : ℤ) y x
@[simp, grind =] theorem map_nsmul_right (q : BilinQParam A Y X) (y : Y) (n : ℕ) (x : X) :
    q y (n • x) = (q y x) ^ n := by simpa using q.map_zsmul_right y (n : ℤ) x
end API
end BilinQParam
section BilinQParamOps
variable {A : ArtinLocalAlg W k} {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X]
instance instCommGroupBilinQParam : CommGroup (BilinQParam A Y X) :=
  { one := ⟨fun _ _ ↦ 1, fun _ _ _ ↦ (mul_one 1).symm, fun _ _ _ ↦ (mul_one 1).symm⟩,
    mul := fun q₁ q₂ ↦ ⟨fun y x ↦ q₁ y x * q₂ y x,
      fun _ _ _ ↦ by rw [q₁.map_add_left, q₂.map_add_left]; exact mul_mul_mul_comm _ _ _ _,
      fun _ _ _ ↦ by rw [q₁.map_add_right, q₂.map_add_right]; exact mul_mul_mul_comm _ _ _ _⟩,
    inv := fun q ↦ ⟨fun y x ↦ (q y x)⁻¹, fun _ _ _ ↦ by rw [q.map_add_left, mul_inv],
      fun _ _ _ ↦ by rw [q.map_add_right, mul_inv]⟩,
    mul_assoc := fun _ _ _ ↦ BilinQParam.ext fun _ _ ↦ mul_assoc _ _ _,
    one_mul := fun _ ↦ BilinQParam.ext fun _ _ ↦ one_mul _,
    mul_one := fun _ ↦ BilinQParam.ext fun _ _ ↦ mul_one _,
    inv_mul_cancel := fun _ ↦ BilinQParam.ext fun _ _ ↦ inv_mul_cancel _,
    mul_comm := fun _ _ ↦ BilinQParam.ext fun _ _ ↦ mul_comm _ _ }
namespace BilinQParam
@[simp, grind =] theorem one_apply (y : Y) (x : X) : (1 : BilinQParam A Y X) y x = 1 := rfl
@[simp, grind =] theorem mul_apply (q₁ q₂ : BilinQParam A Y X) (y : Y) (x : X) :
    (q₁ * q₂) y x = q₁ y x * q₂ y x := rfl
@[simp, grind =] theorem inv_apply (q : BilinQParam A Y X) (y : Y) (x : X) :
    q⁻¹ y x = (q y x)⁻¹ := rfl
@[simp, grind =] theorem pow_apply (q : BilinQParam A Y X) (n : ℕ) (y : Y) (x : X) :
    (q ^ n) y x = (q y x) ^ n := by
      induction n with | zero => simp | succ n ih => simp [pow_succ, ih]
/-- Pushforward of a bilinear `q`-parameter along `f : A ⟶ B` in `ArtinLocalAlg W k`. -/
def map {B : ArtinLocalAlg W k} (f : A ⟶ B) (q : BilinQParam A Y X) : BilinQParam B Y X where
  toFun y x := principalUnitsMap f (q y x)
  map_add_left' _ _ _ := by rw [q.map_add_left, map_mul]
  map_add_right' _ _ _ := by rw [q.map_add_right, map_mul]
@[simp, grind =] theorem map_apply {B : ArtinLocalAlg W k} (f : A ⟶ B) (q : BilinQParam A Y X)
    (y : Y) (x : X) : q.map f y x = principalUnitsMap f (q y x) := by rw [map]
/-- Transpose `qᵀ(x, y) = q(y, x)` of a bilinear `q`-parameter. -/
def transpose (q : BilinQParam A Y X) : BilinQParam A X Y where
  toFun x y := q y x; map_add_left' _ _ y := q.map_add_right y _ _
  map_add_right' x _ _ := q.map_add_left _ _ x
@[simp, grind =] theorem transpose_apply (q : BilinQParam A Y X) (x : X) (y : Y) :
    q.transpose x y = q y x := by rw [transpose]
@[simp, grind =] theorem transpose_transpose (q : BilinQParam A Y X) :
    q.transpose.transpose = q := ext fun _ _ ↦ by rw [transpose_apply, transpose_apply]
end BilinQParam
end BilinQParamOps
/-- Equivalence between `BilinQParam A Y X` and `Y →+ X →+ Additive (PrincipalUnits A)`. -/
def BilinQParam.equivAddHom (A : ArtinLocalAlg W k) (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] :
    BilinQParam A Y X ≃ (Y →+ X →+ Additive (PrincipalUnits A)) where
  toFun q := q.toAddHom
  invFun f := ⟨fun y x ↦ Additive.toMul (f y x),
    fun _ _ _ ↦ by rw [map_add, AddMonoidHom.add_apply, toMul_add],
    fun _ _ _ ↦ by rw [map_add, toMul_add]⟩
  left_inv q := BilinQParam.ext fun y x ↦ by
    change Additive.toMul (q.toAddHom y x) = q y x; rw [BilinQParam.toAddHom_apply]; rfl
  right_inv _ := AddMonoidHom.ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl
variable (W k) in
/-- The deformation functor `A ↦ BilinQParam A Y X` on `ArtinLocalAlg W k`. -/
@[expose] def bilinQParamFunctor (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X] :
    ArtinLocalAlg W k ⥤ Type (max v w₁ w₂) where
  obj A := BilinQParam A Y X; map f := TypeCat.ofHom fun q ↦ BilinQParam.map f q
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ BilinQParam.ext fun _ _ ↦ by simp
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ BilinQParam.ext fun _ _ ↦ by simp
@[simp, grind =] theorem bilinQParamFunctor_map_apply {Y : Type w₁} {X : Type w₂}
    [AddCommGroup Y] [AddCommGroup X] {A B : ArtinLocalAlg W k} (f : A ⟶ B)
    (q : BilinQParam A Y X) :
    (bilinQParamFunctor W k Y X).map f q = q.map f := rfl
private theorem addHom_ext_of_basis {J M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (b : Module.Basis J ℤ M) {f g : M →+ N} (h : ∀ i, f (b i) = g (b i)) : f = g :=
  AddMonoidHom.ext fun x ↦ congrArg (fun φ : M →ₗ[ℤ] N ↦ φ x)
    (b.ext (f₁ := f.toIntLinearMap) (f₂ := g.toIntLinearMap) h)
theorem surjective_bilinQParam_map_of_surjective {Y : Type w₁} {X : Type w₂}
    [AddCommGroup Y] [AddCommGroup X] [Module.Free ℤ Y] [Module.Free ℤ X]
    {A B : ArtinLocalAlg W k} (f : A ⟶ B) (hf : Function.Surjective f.hom.left.hom) :
    Function.Surjective ((bilinQParamFunctor W k Y X).map f) := by
  intro (qB : BilinQParam B Y X)
  let bY := Module.Free.chooseBasis ℤ Y; let bX := Module.Free.chooseBasis ℤ X
  choose u hu using fun j i ↦ surjective_principalUnitsMap_of_surjective f hf (qB (bY j) (bX i))
  let qLin : Y →ₗ[ℤ] (X →ₗ[ℤ] Additive (PrincipalUnits A)) :=
    bY.constr ℤ fun j ↦ bX.constr ℤ fun i ↦ Additive.ofMul (u j i)
  let qA : BilinQParam A Y X := (BilinQParam.equivAddHom A Y X).symm
    ⟨⟨fun y ↦ (qLin y).toAddMonoidHom, by ext x; simp⟩, fun _ _ ↦ by ext x; simp⟩
  refine ⟨qA, (BilinQParam.equivAddHom B Y X).injective <| addHom_ext_of_basis bY fun j ↦
    addHom_ext_of_basis bX fun i ↦ congrArg Additive.ofMul ?_⟩
  change principalUnitsMap f (Additive.toMul (qLin (bY j) (bX i))) = qB (bY j) (bX i)
  simp [qLin, hu j i]

section BilinQParamSchlessinger
instance instUniqueBilinQParamResidue (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] :
    Unique (BilinQParam (ArtinLocalAlg.residue W k) Y X) where
  default := 1
  uniq _ := BilinQParam.ext fun _ _ ↦
    @Subsingleton.elim _ instSubsingletonPrincipalUnitsResidue _ 1

/-- Pullback equivalence for `PrincipalUnits` along `ArtinLocalAlg.pullback f g hg`. -/
def principalUnitsPullbackEquiv {A' A'' A : ArtinLocalAlg W k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    PrincipalUnits (ArtinLocalAlg.pullback f g hg) ≃
      { p : PrincipalUnits A' × PrincipalUnits A'' //
        principalUnitsMap f p.1 = principalUnitsMap g p.2 } where
  toFun u := ⟨(principalUnitsMap (ArtinLocalAlg.pullbackFst f g hg) u,
      principalUnitsMap (ArtinLocalAlg.pullbackSnd f g hg) u), by
    ext; simp only [coe_principalUnitsMap_apply]
    simpa [ArtinLocalAlg.comp_hom_left_hom_apply] using congrArg
      (fun φ ↦ φ.hom.left.hom (u.1 : (ArtinLocalAlg.pullback f g hg).obj.left))
      (ArtinLocalAlg.pullback_condition f g hg)⟩
  invFun p :=
    let u₁ := p.1.1.1; let u₂ := p.1.2.1
    have hv : f.hom.left.hom (u₁ : A'.obj.left) = g.hom.left.hom (u₂ : A''.obj.left) := by
      have h := congrArg (fun z : PrincipalUnits A ↦ ((z : A.obj.leftˣ) : A.obj.left)) p.2
      rwa [coe_principalUnitsMap_apply, coe_principalUnitsMap_apply] at h
    have hi : f.hom.left.hom ((u₁⁻¹ : A'.obj.leftˣ) : A'.obj.left) =
        g.hom.left.hom ((u₂⁻¹ : A''.obj.leftˣ) : A''.obj.left) := by
      have h := congrArg (fun u : A.obj.leftˣ ↦ ((u⁻¹ : _) : A.obj.left))
        (Units.ext hv : Units.map f.hom.left.hom.toRingHom.toMonoidHom u₁ =
          Units.map g.hom.left.hom.toRingHom.toMonoidHom u₂)
      rw [← map_inv, ← map_inv, Units.coe_map, Units.coe_map] at h; exact h
    let x : (ArtinLocalAlg.pullback f g hg).obj.left := ⟨(u₁, u₂), hv⟩
    ⟨⟨x, ⟨(((u₁⁻¹ : A'.obj.leftˣ) : A'.obj.left), ((u₂⁻¹ : A''.obj.leftˣ) : A''.obj.left)), hi⟩,
      Subtype.ext (Prod.ext u₁.mul_inv u₂.mul_inv),
      Subtype.ext (Prod.ext u₁.inv_mul u₂.inv_mul)⟩,
      mem_principalUnits_iff.mpr <| (ArtinLocalAlg.augmentation_pullback_apply f g hg x).trans
        (mem_principalUnits_iff.mp p.1.1.2)⟩
  left_inv u := Subtype.ext <| Units.ext <| Subtype.ext <| Prod.ext
    (by dsimp only; rw [coe_principalUnitsMap_apply, ArtinLocalAlg.pullbackFst_hom_left_hom_apply])
    (by dsimp only; rw [coe_principalUnitsMap_apply, ArtinLocalAlg.pullbackSnd_hom_left_hom_apply])
  right_inv p := Subtype.ext <| Prod.ext
    (Subtype.ext <| Units.ext <| by
      dsimp only; rw [coe_principalUnitsMap_apply, ArtinLocalAlg.pullbackFst_hom_left_hom_apply])
    (Subtype.ext <| Units.ext <| by
      dsimp only; rw [coe_principalUnitsMap_apply, ArtinLocalAlg.pullbackSnd_hom_left_hom_apply])
@[simp, grind =] theorem principalUnitsPullbackEquiv_apply_fst {A' A'' A : ArtinLocalAlg W k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    (u : PrincipalUnits (ArtinLocalAlg.pullback f g hg)) : (principalUnitsPullbackEquiv f g hg
      u).1.1 = principalUnitsMap (ArtinLocalAlg.pullbackFst f g hg) u := by
  rw [principalUnitsPullbackEquiv]; rfl
@[simp, grind =] theorem principalUnitsPullbackEquiv_apply_snd {A' A'' A : ArtinLocalAlg W k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    (u : PrincipalUnits (ArtinLocalAlg.pullback f g hg)) : (principalUnitsPullbackEquiv f g hg
      u).1.2 = principalUnitsMap (ArtinLocalAlg.pullbackSnd f g hg) u := by
  rw [principalUnitsPullbackEquiv]; rfl
private theorem principalUnitsPullbackEquiv_symm_mul {A' A'' A : ArtinLocalAlg W k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom) (p₁ p₂ :
      { p : PrincipalUnits A' × PrincipalUnits A'' // principalUnitsMap f p.1 =
        principalUnitsMap g p.2 }) : (principalUnitsPullbackEquiv f g hg).symm
      ⟨(p₁.1.1 * p₂.1.1, p₁.1.2 * p₂.1.2), by rw [map_mul, map_mul, p₁.2, p₂.2]⟩ =
      (principalUnitsPullbackEquiv f g hg).symm p₁ *
        (principalUnitsPullbackEquiv f g hg).symm p₂ :=
  Subtype.ext (Units.ext (Subtype.ext (Prod.ext rfl rfl)))
/-- Pullback bilinear `q`-parameter on `ArtinLocalAlg.pullback f g hg` glued from compatible
parameters `q₁` and `q₂`. -/
noncomputable def bilinQParamPullbackPair {A' A'' A : ArtinLocalAlg W k} (f : A' ⟶ A)
    (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom) {Y : Type w₁} {X : Type w₂}
    [AddCommGroup Y] [AddCommGroup X] (q₁ : BilinQParam A' Y X) (q₂ : BilinQParam A'' Y X)
    (h : ∀ y x, principalUnitsMap f (q₁ y x) = principalUnitsMap g (q₂ y x)) :
    BilinQParam (ArtinLocalAlg.pullback f g hg) Y X where
  toFun y x := (principalUnitsPullbackEquiv f g hg).symm ⟨(q₁ y x, q₂ y x), h y x⟩
  map_add_left' y₁ y₂ x := by
    simpa [q₁.map_add_left, q₂.map_add_left] using principalUnitsPullbackEquiv_symm_mul f g hg
      ⟨(q₁ y₁ x, q₂ y₁ x), h y₁ x⟩ ⟨(q₁ y₂ x, q₂ y₂ x), h y₂ x⟩
  map_add_right' y x₁ x₂ := by
    simpa [q₁.map_add_right, q₂.map_add_right] using principalUnitsPullbackEquiv_symm_mul f g hg
      ⟨(q₁ y x₁, q₂ y x₁), h y x₁⟩ ⟨(q₁ y x₂, q₂ y x₂), h y x₂⟩
theorem bilinQParamPullbackPair_map_fst {A' A'' A : ArtinLocalAlg W k} (f : A' ⟶ A)
    (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom) {Y : Type w₁} {X : Type w₂}
    [AddCommGroup Y] [AddCommGroup X] (q₁ : BilinQParam A' Y X) (q₂ : BilinQParam A'' Y X)
    (h : ∀ y x, principalUnitsMap f (q₁ y x) = principalUnitsMap g (q₂ y x)) :
    (bilinQParamPullbackPair f g hg q₁ q₂ h).map (ArtinLocalAlg.pullbackFst f g hg) = q₁ :=
  BilinQParam.ext fun _ _ ↦ by
    rw [BilinQParam.map_apply, ← principalUnitsPullbackEquiv_apply_fst]
    exact congrArg (·.1.1) ((principalUnitsPullbackEquiv f g hg).apply_symm_apply _)
theorem bilinQParamPullbackPair_map_snd {A' A'' A : ArtinLocalAlg W k} (f : A' ⟶ A)
    (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom) {Y : Type w₁} {X : Type w₂}
    [AddCommGroup Y] [AddCommGroup X] (q₁ : BilinQParam A' Y X) (q₂ : BilinQParam A'' Y X)
    (h : ∀ y x, principalUnitsMap f (q₁ y x) = principalUnitsMap g (q₂ y x)) :
    (bilinQParamPullbackPair f g hg q₁ q₂ h).map (ArtinLocalAlg.pullbackSnd f g hg) = q₂ :=
  BilinQParam.ext fun _ _ ↦ by
    rw [BilinQParam.map_apply, ← principalUnitsPullbackEquiv_apply_snd]
    exact congrArg (·.1.2) ((principalUnitsPullbackEquiv f g hg).apply_symm_apply _)
theorem bijective_schlessingerPullbackMap_bilinQParam (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] {A' A'' A : ArtinLocalAlg W k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    Function.Bijective (schlessingerPullbackMap (bilinQParamFunctor W k Y X) f g hg) := by
  refine ⟨fun (q₁ q₂ : BilinQParam _ Y X) hq ↦ BilinQParam.ext fun y x ↦
      (principalUnitsPullbackEquiv f g hg).injective (Subtype.ext (Prod.ext ?_ ?_)),
    fun ⟨⟨(q' : BilinQParam A' Y X), (q'' : BilinQParam A'' Y X)⟩, hq⟩ ↦ ?_⟩
  · have h1 := congrArg (fun r : BilinQParam A' Y X ↦ r y x) ((schlessingerPullbackMap_apply_fst
      (bilinQParamFunctor W k Y X) f g hg q₁).symm.trans ((congrArg (·.1.1) hq).trans
      (schlessingerPullbackMap_apply_fst (bilinQParamFunctor W k Y X) f g hg q₂)))
    rwa [bilinQParamFunctor_map_apply, bilinQParamFunctor_map_apply, BilinQParam.map_apply,
      BilinQParam.map_apply, ← principalUnitsPullbackEquiv_apply_fst,
      ← principalUnitsPullbackEquiv_apply_fst] at h1
  · have h2 := congrArg (fun r : BilinQParam A'' Y X ↦ r y x) ((schlessingerPullbackMap_apply_snd
      (bilinQParamFunctor W k Y X) f g hg q₁).symm.trans ((congrArg (·.1.2) hq).trans
      (schlessingerPullbackMap_apply_snd (bilinQParamFunctor W k Y X) f g hg q₂)))
    rwa [bilinQParamFunctor_map_apply, bilinQParamFunctor_map_apply, BilinQParam.map_apply,
      BilinQParam.map_apply, ← principalUnitsPullbackEquiv_apply_snd,
      ← principalUnitsPullbackEquiv_apply_snd] at h2
  · let hc (y : Y) (x : X) := congrArg (fun r : BilinQParam A Y X ↦ r y x) hq
    exact ⟨bilinQParamPullbackPair f g hg q' q'' hc, Subtype.ext (Prod.ext
      (bilinQParamPullbackPair_map_fst f g hg q' q'' hc)
      (bilinQParamPullbackPair_map_snd f g hg q' q'' hc))⟩
instance instHasSchlessingerH0BilinQParam (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] :
    HasSchlessingerH0 (bilinQParamFunctor W k Y X) :=
  ⟨⟨inferInstanceAs (Unique (BilinQParam (ArtinLocalAlg.residue W k) Y X))⟩⟩
instance instHasSchlessingerH1BilinQParam (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] :
    HasSchlessingerH1 (bilinQParamFunctor W k Y X) :=
  ⟨fun f g hg ↦ (bijective_schlessingerPullbackMap_bilinQParam Y X f g hg.surjective).surjective⟩
instance instHasSchlessingerH2BilinQParam (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] :
    HasSchlessingerH2 (bilinQParamFunctor W k Y X) :=
  ⟨fun A' ↦ bijective_schlessingerPullbackMap_bilinQParam Y X (ArtinLocalAlg.toResidue A')
    (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers W k))
    (ArtinLocalAlg.toResidue_surjective _)⟩
instance instHasSchlessingerH4BilinQParam (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] :
    HasSchlessingerH4 (bilinQParamFunctor W k Y X) :=
  ⟨fun f hf ↦ bijective_schlessingerPullbackMap_bilinQParam Y X f f hf.surjective⟩

private theorem dualNumbers_principalUnit_fst (u : PrincipalUnits (ArtinLocalAlg.dualNumbers W k)) :
    ((u.1 : (ArtinLocalAlg.dualNumbers W k).obj.left) : k[ε]).fst = 1 := by
  have h := SerreTate.FormalGm.augmentation_val u
  change (ArtinLocalAlg.dualNumbers W k).augmentation (u.1 : _) = 1 at h
  rwa [ArtinLocalAlg.augmentation_dualNumbers] at h
private theorem coe_dualNumbers_oneAdd (c : k) : ((principalUnitOfMaximalIdeal
    ((ArtinLocalAlg.maximalIdealDualNumbersEquiv W k).symm c) :
      (ArtinLocalAlg.dualNumbers W k).obj.leftˣ) : (ArtinLocalAlg.dualNumbers W k).obj.left) =
      ((1 : k[ε]) + TrivSqZeroExt.inr c : k[ε]) :=
  (coe_principalUnitOfMaximalIdeal _).trans
    (by rw [ArtinLocalAlg.maximalIdealDualNumbersEquiv_symm_coe]; rfl)
/-- Additive isomorphism `Additive (PrincipalUnits (dualNumbers W k)) ≃+ k`, `1 + c ε ↔ c`. -/
noncomputable def principalUnitsDualNumbersAddEquiv :
    Additive (PrincipalUnits (ArtinLocalAlg.dualNumbers W k)) ≃+ k where
  toFun u := TrivSqZeroExt.snd (R := k) (M := k)
    ((Additive.toMul u).1 : (ArtinLocalAlg.dualNumbers W k).obj.left)
  map_add' u₁ u₂ := by
    let x₁ : k[ε] := ((Additive.toMul u₁).1 : (ArtinLocalAlg.dualNumbers W k).obj.left)
    let x₂ : k[ε] := ((Additive.toMul u₂).1 : (ArtinLocalAlg.dualNumbers W k).obj.left)
    change (x₁ * x₂).snd = x₁.snd + x₂.snd
    rw [TrivSqZeroExt.snd_mul, dualNumbers_principalUnit_fst (Additive.toMul u₁),
      dualNumbers_principalUnit_fst (Additive.toMul u₂)]; simp [add_comm]
  invFun c := Additive.ofMul <|
    principalUnitOfMaximalIdeal ((ArtinLocalAlg.maximalIdealDualNumbersEquiv W k).symm c)
  left_inv u := Additive.toMul.injective <| Subtype.ext <| Units.ext <|
    (coe_dualNumbers_oneAdd _).trans <| TrivSqZeroExt.ext
      (by simp [(dualNumbers_principalUnit_fst (Additive.toMul u)).symm]) (by simp)
  right_inv c := (congrArg (TrivSqZeroExt.snd (R := k) (M := k))
    (coe_dualNumbers_oneAdd (W := W) c)).trans (by simp)
@[simp, grind =] theorem principalUnitsDualNumbersAddEquiv_apply
    (u : Additive (PrincipalUnits (ArtinLocalAlg.dualNumbers W k))) :
    principalUnitsDualNumbersAddEquiv u = TrivSqZeroExt.snd (R := k) (M := k)
      ((Additive.toMul u).1 : (ArtinLocalAlg.dualNumbers W k).obj.left) := by
  rw [principalUnitsDualNumbersAddEquiv]; rfl
@[simp, grind =] theorem principalUnitsDualNumbersAddEquiv_symm_coe (c : k) :
    ((Additive.toMul (principalUnitsDualNumbersAddEquiv (W := W) (k := k).symm c)).1 :
      (ArtinLocalAlg.dualNumbers W k).obj.left) = ((1 : k[ε]) + TrivSqZeroExt.inr c : k[ε]) :=
  coe_dualNumbers_oneAdd c
private theorem dualNumbersPullbackBilin_add_snd {Y : Type w₁} {X : Type w₂}
    [AddCommGroup Y] [AddCommGroup X]
    (t₁ t₂ : TangentSpace (bilinQParamFunctor W k Y X)) (y : Y) (x : X) :
    let q₁ : BilinQParam (ArtinLocalAlg.dualNumbers W k) Y X := t₁.val
    let q₂ : BilinQParam (ArtinLocalAlg.dualNumbers W k) Y X := t₂.val
    let qSum : BilinQParam (ArtinLocalAlg.dualNumbers W k) Y X := (t₁ + t₂).val
    TrivSqZeroExt.snd (R := k) (M := k) (qSum y x).1.1 =
      TrivSqZeroExt.snd (R := k) (M := k) (q₁ y x).1.1 +
      TrivSqZeroExt.snd (R := k) (M := k) (q₂ y x).1.1 := by
  intro q₁ q₂ qSum
  let f := ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers W k)
  let hf := ArtinLocalAlg.toResidue_surjective (ArtinLocalAlg.dualNumbers W k)
  let hres : ∀ y x, principalUnitsMap f (q₁ y x) = principalUnitsMap f (q₂ y x) :=
    fun _ _ ↦ @Subsingleton.elim _ instSubsingletonPrincipalUnitsResidue _ _
  let zP := bilinQParamPullbackPair f f hf q₁ q₂ hres
  have hf1 := bilinQParamPullbackPair_map_fst f f hf q₁ q₂ hres
  have hf2 := bilinQParamPullbackPair_map_snd f f hf q₁ q₂ hres
  have hadd := congrArg (fun q₀ : BilinQParam (ArtinLocalAlg.dualNumbers W k) Y X ↦
    ((q₀ y x).1 : (ArtinLocalAlg.dualNumbers W k).obj.left))
    (TangentSpace.add_val_of_map (bilinQParamFunctor W k Y X) (z := zP) hf1 hf2)
  rw [bilinQParamFunctor_map_apply, BilinQParam.map_apply, coe_principalUnitsMap_apply] at hadd
  have h1 : (((zP y x).1 : (ArtinLocalAlg.dualNumbersPullback W k).obj.left).1 : k[ε] × k[ε]).1 =
      (q₁ y x).1.1 := by
    have hm := congrArg (fun r : BilinQParam (ArtinLocalAlg.dualNumbers W k) Y X ↦
      ((r y x).1 : (ArtinLocalAlg.dualNumbers W k).obj.left)) hf1
    rwa [BilinQParam.map_apply, coe_principalUnitsMap_apply,
      ArtinLocalAlg.pullbackFst_hom_left_hom_apply] at hm
  have h2 : (((zP y x).1 : (ArtinLocalAlg.dualNumbersPullback W k).obj.left).1 : k[ε] × k[ε]).2 =
      (q₂ y x).1.1 := by
    have hm := congrArg (fun r : BilinQParam (ArtinLocalAlg.dualNumbers W k) Y X ↦
      ((r y x).1 : (ArtinLocalAlg.dualNumbers W k).obj.left)) hf2
    rwa [BilinQParam.map_apply, coe_principalUnitsMap_apply,
      ArtinLocalAlg.pullbackSnd_hom_left_hom_apply] at hm
  change (qSum y x).1.1 = _ at hadd
  rw [hadd, ArtinLocalAlg.addDualNumbers_hom_left_hom_apply, h1, h2]; simp
/-- `k`-linear isomorphism identifying `TangentSpace (bilinQParamFunctor W k Y X)` with
`ℤ`-bilinear forms `Y →+ (X →+ k)`. -/
noncomputable def tangentSpaceBilinQParamLinearEquiv (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] :
    TangentSpace (bilinQParamFunctor W k Y X) ≃ₗ[k] (Y →+ (X →+ k)) where
  toFun t := let q : BilinQParam (ArtinLocalAlg.dualNumbers W k) Y X := t.val
    ⟨⟨fun y ↦ (principalUnitsDualNumbersAddEquiv (W := W) (k := k)).toAddMonoidHom.comp
      (q.toAddHom y), AddMonoidHom.ext fun _ ↦ by simp⟩, fun _ _ ↦ AddMonoidHom.ext fun x ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddEquiv.coe_toAddMonoidHom]
      rw [map_add, AddMonoidHom.add_apply, map_add]⟩
  map_add' t₁ t₂ := by
    ext y x; dsimp only; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.comp_apply,
      AddMonoidHom.add_apply, AddEquiv.coe_toAddMonoidHom, principalUnitsDualNumbersAddEquiv_apply]
    exact dualNumbersPullbackBilin_add_snd t₁ t₂ y x
  map_smul' c t := by
    ext y x; dsimp only
    let q : BilinQParam (ArtinLocalAlg.dualNumbers W k) Y X := t.val
    let q' : BilinQParam (ArtinLocalAlg.dualNumbers W k) Y X := (c • t).val
    have hsmul : q' = q.map (ArtinLocalAlg.scaleDualNumbers W c) := TangentSpace.smul_val c t
    change principalUnitsDualNumbersAddEquiv (q'.toAddHom y x) =
      c * principalUnitsDualNumbersAddEquiv (q.toAddHom y x)
    rw [BilinQParam.toAddHom_apply, BilinQParam.toAddHom_apply, hsmul, BilinQParam.map_apply,
      principalUnitsDualNumbersAddEquiv_apply, principalUnitsDualNumbersAddEquiv_apply, toMul_ofMul,
      toMul_ofMul]
    let x₀ : (ArtinLocalAlg.dualNumbers W k).obj.left := ((q y x).1 : _)
    rw [(coe_principalUnitsMap_apply _ _).trans
      (ArtinLocalAlg.scaleDualNumbers_apply_inl_add_inr c (x₀ : k[ε]))]
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]; rfl
  invFun B := ⟨⟨fun y x ↦ Additive.toMul
      ((principalUnitsDualNumbersAddEquiv (W := W) (k := k)).symm (B y x)),
    fun _ _ _ ↦ by rw [map_add, AddMonoidHom.add_apply, map_add]; rfl,
    fun _ _ _ ↦ by rw [map_add, map_add]; rfl⟩⟩
  left_inv t := TangentSpace.ext <| BilinQParam.ext fun y x ↦ by
    let q : BilinQParam (ArtinLocalAlg.dualNumbers W k) Y X := t.val
    exact (principalUnitsDualNumbersAddEquiv (W := W) (k := k)).symm_apply_apply
      (Additive.ofMul (q y x))
  right_inv B := by ext y x; simp [BilinQParam.toAddHom_apply]
instance instHasSchlessingerH3BilinQParam (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    HasSchlessingerH3 (bilinQParamFunctor W k Y X) where
  finite_tangentSpace := by
    let bY := Module.Free.chooseBasis ℤ Y; let bX := Module.Free.chooseBasis ℤ X
    let e₂ : (Y →+ (X →+ k)) ≃ₗ[k]
        (Module.Free.ChooseBasisIndex ℤ Y × Module.Free.ChooseBasisIndex ℤ X → k) :=
      { toFun := fun f p ↦ f (bY p.1) (bX p.2), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl,
        invFun := fun g ↦ let fLin := bY.constr ℤ fun j ↦ bX.constr ℤ fun i ↦ g (j, i)
          ⟨⟨fun y ↦ (fLin y).toAddMonoidHom, by ext x; simp⟩, fun _ _ ↦ by ext x; simp⟩,
        left_inv := fun f ↦ addHom_ext_of_basis bY fun j ↦ addHom_ext_of_basis bX fun i ↦ by
          change ((bY.constr ℤ fun _ ↦ bX.constr ℤ fun _ ↦ _) (bY j)) (bX i) = _
          rw [Module.Basis.constr_basis, Module.Basis.constr_basis],
        right_inv := fun g ↦ by
          ext ⟨j, i⟩; change ((bY.constr ℤ fun _ ↦ bX.constr ℤ fun _ ↦ _) (bY j)) (bX i) = _
          rw [Module.Basis.constr_basis, Module.Basis.constr_basis] }
    exact Module.Finite.equiv
      ((tangentSpaceBilinQParamLinearEquiv (W := W) (k := k) Y X).trans e₂).symm
end BilinQParamSchlessinger
end BilinearQParamSection

/-! ### 2. Ordinary Barsotti--Tate Extensions, Cartier Duality, and Serre--Tate Equivalence -/

section OrdinaryBarsottiTateSection
variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]

/-- The `ℤ`-submodule `p^n • M` inside an additive commutative group `M`. -/
def pPowSubmodule (p : ℕ) (M : Type w₁) [AddCommGroup M] (n : ℕ) : Submodule ℤ M :=
  LinearMap.range ((p ^ n : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))
theorem mem_pPowSubmodule_iff {p : ℕ} {M : Type w₁} [AddCommGroup M] {n : ℕ} {x : M} :
    x ∈ pPowSubmodule p M n ↔ ∃ m : M, (p ^ n : ℤ) • m = x := Iff.rfl
theorem pPowSubmodule_antitone (p : ℕ) (M : Type w₁) [AddCommGroup M] {m n : ℕ} (hmn : m ≤ n) :
    pPowSubmodule p M n ≤ pPowSubmodule p M m := by
  rintro x ⟨y, rfl⟩; exact ⟨(p ^ (n - m) : ℤ) • y, by
    change (p ^ m : ℤ) • ((p ^ (n - m) : ℤ) • y) = (p ^ n : ℤ) • y
    rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hmn]⟩
/-- Quotient projection `M ⧸ p^{n+1} M →+ M ⧸ p^n M`. -/
def pPowQuotProj (p : ℕ) (M : Type w₁) [AddCommGroup M] (n : ℕ) :
    (M ⧸ pPowSubmodule p M (n + 1)) →+ (M ⧸ pPowSubmodule p M n) :=
  (Submodule.factor (pPowSubmodule_antitone p M (Nat.le_succ n))).toAddMonoidHom
@[simp, grind =] theorem pPowQuotProj_mk (p : ℕ) (M : Type w₁) [AddCommGroup M] (n : ℕ)
    (m : M) :
    pPowQuotProj p M n (Submodule.Quotient.mk m) = Submodule.Quotient.mk m := by
  rw [pPowQuotProj]; rfl
/-- Finiteness of `M ⧸ p^n M` when `M` is finitely generated over `ℤ` and `p` is prime. -/
theorem finite_quotient_pPowSubmodule (p : ℕ) [hp : Fact p.Prime] (M : Type w₁)
    [AddCommGroup M] [Module.Finite ℤ M] (n : ℕ) : Finite (M ⧸ pPowSubmodule p M n) := by
  obtain ⟨s, hs⟩ := (Module.Finite.quotient ℤ (pPowSubmodule p M n)).fg_top
  have hpos : (0 : ℤ) < (p : ℤ) ^ n := pow_pos (Nat.cast_pos.mpr hp.out.pos) n
  refine Finite.of_surjective
    (fun c : s → Fin (p ^ n) ↦ ∑ i : s, (c i : ℤ) • (i : M ⧸ pPowSubmodule p M n)) fun q ↦ ?_
  obtain ⟨a, _, ha⟩ := Submodule.mem_span_finset.mp (hs ▸ trivial :
    q ∈ Submodule.span ℤ (s : Set (M ⧸ pPowSubmodule p M n)))
  have hkill (x : M ⧸ pPowSubmodule p M n) : (p ^ n : ℤ) • x = 0 := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact ⟨m, rfl⟩
  have hlt (z : ℤ) : (z % (p ^ n : ℤ)).toNat < p ^ n := by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg (Int.emod_nonneg z hpos.ne')]
    exact_mod_cast Int.emod_lt_of_pos z hpos
  refine ⟨fun i ↦ ⟨(a i.1 % (p ^ n : ℤ)).toNat, hlt (a i.1)⟩,
    (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      ((Finset.sum_coe_sort s (fun x ↦ a x • x)).trans ha)⟩
  conv_rhs => rw [← Int.emod_add_mul_ediv (a i.1) (p ^ n : ℤ)]
  rw [add_smul, mul_comm (p ^ n : ℤ), mul_smul, hkill, smul_zero, add_zero,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]

theorem small_pPowQuotient (p : ℕ) [Fact p.Prime] (M : Type w₁)
    [AddCommGroup M] [Module.Finite ℤ M] (n : ℕ) :
    Small.{v} (M ⧸ pPowSubmodule p M n) := by
  have := finite_quotient_pPowSubmodule p M n
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (M ⧸ pPowSubmodule p M n)
  exact Small.mk ⟨ULift.{v, 0} (Fin m), ⟨e.trans Equiv.ulift.symm⟩⟩

/-- Canonical `Type v`-sized model of the finite quotient `M ⧸ p^n M` for scheme constructions over
`A.obj.left : Type v`. -/
structure ModPrimePow (p : ℕ) [Fact p.Prime] (M : Type w₁) [AddCommGroup M]
    [Module.Finite ℤ M] (n : ℕ) : Type v where
  /-- Representative in the shrunk universe `Type v`. -/
  toShrink : @Shrink.{v} (M ⧸ pPowSubmodule p M n) (small_pPowQuotient p M n)

namespace ModPrimePow
section API
variable {p : ℕ} [Fact p.Prime] {M : Type w₁} [AddCommGroup M] [Module.Finite ℤ M] {n : ℕ}
/-- Equivalence identifying `ModPrimePow p M n` with `M ⧸ pPowSubmodule p M n`. -/
noncomputable def toQuotEquiv :
    ModPrimePow.{v, w₁} p M n ≃ (M ⧸ pPowSubmodule p M n) :=
  have := small_pPowQuotient.{v} p M n
  { toFun := fun x ↦ (equivShrink _).symm x.toShrink
    invFun := fun q ↦ ⟨equivShrink _ q⟩
    left_inv := fun ⟨x⟩ ↦ congrArg ModPrimePow.mk ((equivShrink _).apply_symm_apply x)
    right_inv := fun q ↦ (equivShrink _).symm_apply_apply q }
noncomputable instance instAddCommGroup : AddCommGroup (ModPrimePow.{v, w₁} p M n) :=
  Equiv.addCommGroup toQuotEquiv
/-- Canonical additive equivalence `(M ⧸ p^n M) ≃+ ModPrimePow.{v, w₁} p M n`. -/
noncomputable def equiv : (M ⧸ pPowSubmodule p M n) ≃+ ModPrimePow.{v, w₁} p M n where
  toEquiv := toQuotEquiv.symm
  map_add' x y := by
    change toQuotEquiv.symm (x + y) = toQuotEquiv.symm x + toQuotEquiv.symm y
    rw [Equiv.add_def toQuotEquiv, toQuotEquiv.apply_symm_apply, toQuotEquiv.apply_symm_apply]
end API
theorem finite (p : ℕ) [Fact p.Prime] (M : Type w₁) [AddCommGroup M] [Module.Finite ℤ M]
    (n : ℕ) : Finite (ModPrimePow.{v, w₁} p M n) :=
  have := finite_quotient_pPowSubmodule p M n
  Equiv.finite_iff (toQuotEquiv (p := p) (M := M) (n := n)).symm |>.mp inferInstance
/-- Quotient reduction map `ModPrimePow p M (n + 1) →+ ModPrimePow p M n`. -/
noncomputable def proj (p : ℕ) [Fact p.Prime] (M : Type w₁) [AddCommGroup M]
    [Module.Finite ℤ M] (n : ℕ) :
    ModPrimePow.{v, w₁} p M (n + 1) →+ ModPrimePow.{v, w₁} p M n :=
  (equiv.toAddMonoidHom.comp (pPowQuotProj p M n)).comp equiv.symm.toAddMonoidHom
end ModPrimePow

private theorem monoidFG_multPPow (p : ℕ) [Fact p.Prime] (M : Type w₁) [AddCommGroup M]
    [Module.Finite ℤ M] (n : ℕ) : Monoid.FG (Multiplicative (ModPrimePow.{v, w₁} p M n)) :=
  have := ModPrimePow.finite.{v} p M n
  have : Finite (Multiplicative (ModPrimePow.{v, w₁} p M n)) :=
    (Equiv.finite_iff Multiplicative.toAdd).mpr inferInstance
  Monoid.fg_of_finite (M := Multiplicative (ModPrimePow.{v, w₁} p M n))

/-- The finite commutative group `Multiplicative (ModPrimePow p M n)` bundled in `FGCommGrpCat`. -/
noncomputable def modPrimePowFG (p : ℕ) [Fact p.Prime] (M : Type w₁)
    [AddCommGroup M] [Module.Finite ℤ M] (n : ℕ) : FGCommGrpCat.{v} :=
  have := monoidFG_multPPow.{v} p M n
  FGCommGrpCat.of (Multiplicative (ModPrimePow.{v, w₁} p M n))

theorem finite_modPrimePowFG (p : ℕ) [Fact p.Prime] (M : Type w₁)
    [AddCommGroup M] [Module.Finite ℤ M] (n : ℕ) : Finite (modPrimePowFG.{v, w₁} p M n) := by
  change Finite (Multiplicative (ModPrimePow.{v, w₁} p M n))
  have := ModPrimePow.finite.{v} p M n
  exact (Equiv.finite_iff Multiplicative.toAdd).mpr inferInstance

/-- Quotient morphism `modPrimePowFG p M (n + 1) ⟶ modPrimePowFG p M n` in `FGCommGrpCat`. -/
noncomputable def modPrimePowProj (p : ℕ) [Fact p.Prime] (M : Type w₁)
    [AddCommGroup M] [Module.Finite ℤ M] (n : ℕ) :
    modPrimePowFG.{v, w₁} p M (n + 1) ⟶ modPrimePowFG.{v, w₁} p M n :=
  have := monoidFG_multPPow.{v} p M (n + 1)
  have := monoidFG_multPPow.{v} p M n
  FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative (ModPrimePow.proj p M n))

/-- The connected finite locally free diagonalizable group scheme `Diag(X / p^n X)` over `A`. -/
@[expose] noncomputable def diagGroupScheme (p : ℕ) [Fact p.Prime] (A : ArtinLocalAlg W k)
    (X : Type w₂) [AddCommGroup X] [Module.Finite ℤ X] (n : ℕ) :
    FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of A.obj.left) :=
  have := finite_modPrimePowFG.{v, w₂} p X n
  DiagonalizableGroup.finiteLocallyFreeGroupScheme A.obj.left (modPrimePowFG.{v, w₂} p X n)

/-- The étale finite locally free constant group scheme `Const(Y / p^n Y)` over `A`. -/
@[expose] noncomputable def constGroupScheme (p : ℕ) [Fact p.Prime] (A : ArtinLocalAlg W k)
    (Y : Type w₁) [AddCommGroup Y] [Module.Finite ℤ Y] (n : ℕ) :
    FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of A.obj.left) :=
  have := finite_modPrimePowFG.{v, w₁} p Y n
  ConstantGroup.finiteLocallyFreeGroupScheme A.obj.left (modPrimePowFG.{v, w₁} p Y n)

/-- Canonical Cartier duality isomorphism `Diag(X_n)^∨ ≅ Const(X_n)` over `A`. -/
noncomputable def diagGroupSchemeCartierDualIso (p : ℕ) [Fact p.Prime] (A : ArtinLocalAlg W k)
    (X : Type w₂) [AddCommGroup X] [Module.Finite ℤ X] (n : ℕ) :
    FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual A.obj.left
        (diagGroupScheme p A X n) ≅
      constGroupScheme p A X n :=
  have := finite_modPrimePowFG.{v, w₂} p X n
  DiagonalizableGroup.cartierDualIso A.obj.left (modPrimePowFG.{v, w₂} p X n)

/-- Canonical Cartier duality isomorphism `Const(Y_n)^∨ ≅ Diag(Y_n)` over `A`. -/
noncomputable def constGroupSchemeCartierDualIso (p : ℕ) [Fact p.Prime] (A : ArtinLocalAlg W k)
    (Y : Type w₁) [AddCommGroup Y] [Module.Finite ℤ Y] (n : ℕ) :
    FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDual A.obj.left
        (constGroupScheme p A Y n) ≅
      diagGroupScheme p A Y n :=
  have := finite_modPrimePowFG.{v, w₁} p Y n
  ConstantGroup.cartierDualIso A.obj.left (modPrimePowFG.{v, w₁} p Y n)

/-- Transition inclusion `Diag(X_n) ⟶ Diag(X_{n+1})` of the connected kernel tower. -/
noncomputable def diagGroupSchemeTransition (p : ℕ) [Fact p.Prime] (A : ArtinLocalAlg W k)
    (X : Type w₂) [AddCommGroup X] [Module.Finite ℤ X] (n : ℕ) :
    (diagGroupScheme p A X n).obj.obj ⟶ (diagGroupScheme p A X (n + 1)).obj.obj :=
  have := finite_modPrimePowFG.{v, w₂} p X n
  have := finite_modPrimePowFG.{v, w₂} p X (n + 1)
  eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj A.obj.left
      (modPrimePowFG.{v, w₂} p X n)) ≫
    DiagonalizableGroup.groupSchemeMap A.obj.left (modPrimePowProj p X n) ≫
    eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj A.obj.left
      (modPrimePowFG.{v, w₂} p X (n + 1))).symm

/-- Transition projection `Const(Y_{n+1}) ⟶ Const(Y_n)` of the étale quotient tower. -/
noncomputable def constGroupSchemeTransition (p : ℕ) [Fact p.Prime] (A : ArtinLocalAlg W k)
    (Y : Type w₁) [AddCommGroup Y] [Module.Finite ℤ Y] (n : ℕ) :
    (constGroupScheme p A Y (n + 1)).obj.obj ⟶ (constGroupScheme p A Y n).obj.obj :=
  have := finite_modPrimePowFG.{v, w₁} p Y (n + 1)
  have := finite_modPrimePowFG.{v, w₁} p Y n
  eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj A.obj.left
      (modPrimePowFG.{v, w₁} p Y (n + 1))) ≫
    ConstantGroup.groupSchemeMap A.obj.left (modPrimePowProj p Y n).hom.hom ≫
    eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj A.obj.left
      (modPrimePowFG.{v, w₁} p Y n)).symm

/-- Quotient projection `Rˣ ⧸ (Rˣ)^{p^n} →* Rˣ ⧸ (Rˣ)^{p^m}` for `m ≤ n`. -/
def unitQuotPowProjLE (p : ℕ) (A : ArtinLocalAlg W k) {m n : ℕ} (hmn : m ≤ n) :
    (A.obj.leftˣ ⧸ unitPowSubgroup A (p ^ n)) →* (A.obj.leftˣ ⧸ unitPowSubgroup A (p ^ m)) :=
  QuotientGroup.map (unitPowSubgroup A (p ^ n)) (unitPowSubgroup A (p ^ m)) (MonoidHom.id _)
    fun _ hx ↦ Subgroup.mem_comap.mpr <| by
      obtain ⟨v, rfl⟩ := mem_unitPowSubgroup_iff.mp hx
      exact mem_unitPowSubgroup_iff.mpr ⟨v ^ (p ^ (n - m)), by
        rw [MonoidHom.id_apply, ← pow_mul, ← pow_add, Nat.sub_add_cancel hmn]⟩
@[simp, grind =] theorem unitQuotPowProjLE_mk (p : ℕ) (A : ArtinLocalAlg W k) {m n : ℕ}
    (hmn : m ≤ n) (u : A.obj.leftˣ) : unitQuotPowProjLE p A hmn (QuotientGroup.mk u) =
      QuotientGroup.mk u := by rw [unitQuotPowProjLE]; rfl
/-- Step-one reduction `Rˣ ⧸ (Rˣ)^{p^{n+1}} →* Rˣ ⧸ (Rˣ)^{p^n}`. -/
def unitQuotPowProj (p : ℕ) (A : ArtinLocalAlg W k) (n : ℕ) :
    (A.obj.leftˣ ⧸ unitPowSubgroup A (p ^ (n + 1))) →* (A.obj.leftˣ ⧸ unitPowSubgroup A (p ^ n)) :=
  unitQuotPowProjLE p A (Nat.le_succ n)
@[simp, grind =] theorem unitQuotPowProj_mk (p : ℕ) (A : ArtinLocalAlg W k) (n : ℕ)
    (u : A.obj.leftˣ) : unitQuotPowProj p A n (QuotientGroup.mk u) = QuotientGroup.mk u := by
  rw [unitQuotPowProj, unitQuotPowProjLE_mk]
/-- Pushforward `Aˣ ⧸ (Aˣ)^{p^n} →* Bˣ ⧸ (Bˣ)^{p^n}` along `f : A ⟶ B`. -/
def unitQuotPowMap (p : ℕ) {A B : ArtinLocalAlg W k} (f : A ⟶ B) (n : ℕ) :
    (A.obj.leftˣ ⧸ unitPowSubgroup A (p ^ n)) →* (B.obj.leftˣ ⧸ unitPowSubgroup B (p ^ n)) :=
  QuotientGroup.map (unitPowSubgroup A (p ^ n)) (unitPowSubgroup B (p ^ n))
    (Units.map f.hom.left.hom.toMonoidHom) fun _ hx ↦ Subgroup.mem_comap.mpr <| by
      obtain ⟨v, rfl⟩ := mem_unitPowSubgroup_iff.mp hx
      exact mem_unitPowSubgroup_iff.mpr ⟨Units.map f.hom.left.hom.toMonoidHom v,
        (map_pow _ _ _).symm⟩
@[simp, grind =] theorem unitQuotPowMap_mk (p : ℕ) {A B : ArtinLocalAlg W k} (f : A ⟶ B) (n : ℕ)
    (u : A.obj.leftˣ) : unitQuotPowMap p f n (QuotientGroup.mk u) =
      QuotientGroup.mk (Units.map f.hom.left.hom.toMonoidHom u) := by rw [unitQuotPowMap]; rfl
@[simp, grind =] theorem unitQuotPowMap_id (p : ℕ) (A : ArtinLocalAlg W k) (n : ℕ) :
    unitQuotPowMap p (𝟙 A) n = MonoidHom.id _ := by ext u; simp
@[simp, grind =] theorem unitQuotPowMap_comp (p : ℕ) {A B C : ArtinLocalAlg W k}
    (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) : unitQuotPowMap p (f ≫ g) n =
      (unitQuotPowMap p g n).comp (unitQuotPowMap p f n) := by
  ext u; simp only [MonoidHom.comp_apply]; exact congrArg QuotientGroup.mk (Units.ext rfl)

theorem free_ulift_padicTensor (p : ℕ) [Fact p.Prime] (M : Type w₁)
    [AddCommGroup M] [Module.Free ℤ M] :
    Module.Free ℤ_[p] (ULift.{w₂} (ℤ_[p] ⊗[ℤ] M)) :=
  let b := (Module.Free.chooseBasis ℤ M).baseChange ℤ_[p]
  let _ := Module.Free.of_basis b
  Module.Free.of_equiv (ULift.moduleEquiv (R := ℤ_[p]) (M := ℤ_[p] ⊗[ℤ] M)).symm

theorem finite_ulift_padicTensor (p : ℕ) [Fact p.Prime] (M : Type w₁)
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    Module.Finite ℤ_[p] (ULift.{w₂} (ℤ_[p] ⊗[ℤ] M)) :=
  let b := (Module.Free.chooseBasis ℤ M).baseChange ℤ_[p]
  let _ := Module.Finite.of_basis b
  Module.Finite.equiv (ULift.moduleEquiv (R := ℤ_[p]) (M := ℤ_[p] ⊗[ℤ] M)).symm

/-- The canonical ordinary Barsotti--Tate group associated to finitely generated free `ℤ`-lattices
`Y` and `X`, with $T_p(G_0^{\mathrm{\acute{e}t}}) = \mathbb{Z}_p \otimes_{\mathbb{Z}} Y$ and
$T_p((G_0^\vee)^{\mathrm{\acute{e}t}}) = \mathbb{Z}_p \otimes_{\mathbb{Z}} X$. -/
@[expose] noncomputable def ordinaryBTGroup (p : ℕ) [Fact p.Prime] (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    SerreTate.OrdinaryBTGroup.{max w₁ w₂} p where
  EtaleTate := ULift.{w₂} (ℤ_[p] ⊗[ℤ] Y)
  DualEtaleTate := ULift.{w₁} (ℤ_[p] ⊗[ℤ] X)
  etaleFree := free_ulift_padicTensor p Y
  etaleFinite := finite_ulift_padicTensor p Y
  dualFree := free_ulift_padicTensor p X
  dualFinite := finite_ulift_padicTensor p X

private theorem ordinaryBTGroup_dual (p : ℕ) [Fact p.Prime] (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    (ordinaryBTGroup p Y X).dual = ordinaryBTGroup p X Y := rfl

/-- `ℤ_[p]`-linear extension of an additive homomorphism `f : M →+ P` to `ℤ_[p] ⊗[ℤ] M`. -/
noncomputable def liftPadicTensorMap (p : ℕ) [Fact p.Prime] (M : Type w₁) [AddCommGroup M]
    (P : Type*) [AddCommGroup P] [Module ℤ_[p] P] (f : M →+ P) :
    (ℤ_[p] ⊗[ℤ] M) →ₗ[ℤ_[p]] P :=
  let g : ℤ_[p] →ₗ[ℤ] (M →ₗ[ℤ] P) :=
    { toFun := fun a ↦
        { toFun := fun m ↦ a • f m, map_add' := fun _ _ ↦ by rw [map_add, smul_add]
          map_smul' := fun z m ↦ by rw [map_zsmul, RingHom.id_apply, smul_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun m ↦ add_smul _ _ (f m)
      map_smul' := fun _ _ ↦ LinearMap.ext fun m ↦ by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        exact smul_assoc _ _ _ }
  { toFun := TensorProduct.lift g, map_add' := map_add _
    map_smul' := fun c t ↦ by
      simp only [RingHom.id_apply]
      induction t using TensorProduct.inductionOn with
      | tmul a m => change (g (c * a)) m = c • (g a) m; exact mul_smul c a (f m)
      | add x y hx hy => simp only [smul_add, map_add, hx, hy] }

theorem liftPadicTensorMap_apply_tmul (p : ℕ) [Fact p.Prime] {M : Type w₁} [AddCommGroup M]
    {P : Type*} [AddCommGroup P] [Module ℤ_[p] P] (f : M →+ P) (a : ℤ_[p]) (m : M) :
    liftPadicTensorMap p M P f (a ⊗ₜ[ℤ] m) = a • f m :=
  TensorProduct.lift.tmul a m

/-- Additive equivalence `(M →+ P) ≃+ (ULift (ℤ_[p] ⊗[ℤ] M) →ₗ[ℤ_[p]] P)`. -/
noncomputable def liftULiftPadicTensorAddEquiv (p : ℕ) [Fact p.Prime] (M : Type w₁)
    [AddCommGroup M] (P : Type*) [AddCommGroup P] [Module ℤ_[p] P] :
    (M →+ P) ≃+ (ULift.{w₂} (ℤ_[p] ⊗[ℤ] M) →ₗ[ℤ_[p]] P) :=
  AddEquiv.symm
    { toFun := fun φ ↦
        { toFun := fun m ↦ φ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] m⟩
          map_zero' := by rw [TensorProduct.tmul_zero]; exact map_zero φ
          map_add' := fun _ _ ↦ by rw [TensorProduct.tmul_add]; exact map_add φ _ _ }
      invFun := fun f ↦ (liftPadicTensorMap p M P f).comp
        (ULift.moduleEquiv (R := ℤ_[p]) (M := ℤ_[p] ⊗[ℤ] M)).toLinearMap
      map_add' := fun _ _ ↦ rfl
      left_inv := fun φ ↦ LinearMap.ext fun ⟨z⟩ ↦ by
        let ψ : (ℤ_[p] ⊗[ℤ] M) →ₗ[ℤ_[p]] P :=
          φ.comp (ULift.moduleEquiv (R := ℤ_[p]) (M := ℤ_[p] ⊗[ℤ] M)).symm.toLinearMap
        change liftPadicTensorMap p M P _ z = ψ z; congr 1
        apply LinearMap.restrictScalars_injective ℤ; refine TensorProduct.ext' fun a m ↦ ?_
        change liftPadicTensorMap p M P _ (a ⊗ₜ[ℤ] m) = ψ (a ⊗ₜ[ℤ] m)
        rw [liftPadicTensorMap_apply_tmul]
        change a • ψ ((1 : ℤ_[p]) ⊗ₜ[ℤ] m) = ψ (a ⊗ₜ[ℤ] m)
        rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      right_inv := fun f ↦ AddMonoidHom.ext fun m ↦ by
        change liftPadicTensorMap p M P f ((1 : ℤ_[p]) ⊗ₜ[ℤ] m) = f m
        rw [liftPadicTensorMap_apply_tmul, one_smul] }

/-- Equivalence between `ℤ_[p]`-linear extension homomorphisms
`(ordinaryBTGroup p Y X).EtaleTate →ₗ[ℤ_[p]] MultGroup (ordinaryBTGroup p Y X) A` and
bilinear `q`-parameters `BilinQParam A Y X`. -/
noncomputable def extensionHomEquivBilinQParam (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : ArtinLocalAlg W k) (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    ((ordinaryBTGroup p Y X).EtaleTate →ₗ[ℤ_[p]]
      SerreTate.MultGroup (ordinaryBTGroup p Y X) A) ≃ BilinQParam A Y X :=
  let eX : (X →+ SerreTate.FormalGmAdd A) ≃+
      ((ordinaryBTGroup p Y X).DualEtaleTate →ₗ[ℤ_[p]] SerreTate.FormalGmAdd A) :=
    liftULiftPadicTensorAddEquiv p X (SerreTate.FormalGmAdd A)
  let eY : (Y →+ SerreTate.MultGroup (ordinaryBTGroup p Y X) A) ≃+
      ((ordinaryBTGroup p Y X).EtaleTate →ₗ[ℤ_[p]]
        SerreTate.MultGroup (ordinaryBTGroup p Y X) A) :=
    liftULiftPadicTensorAddEquiv p Y (SerreTate.MultGroup (ordinaryBTGroup p Y X) A)
  { toFun := fun φ ↦
      { toFun := fun y x ↦ (φ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩).toFormalGm
        map_add_left' := fun y₁ y₂ x ↦
          have h1 : (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] (y₁ + y₂)⟩ : (ordinaryBTGroup p Y X).EtaleTate) =
              (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y₁⟩ : (ordinaryBTGroup p Y X).EtaleTate) +
                ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y₂⟩ := ULift.ext (TensorProduct.tmul_add _ _ _)
          (congrArg (fun m : SerreTate.FormalGmAdd A ↦ m.toFormalGm)
            ((congrArg (fun t ↦ φ t ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩) h1).trans <|
              congrArg (fun g ↦ g ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩) (map_add φ _ _))).trans
            (SerreTate.FormalGmAdd.toFormalGm_add _ _)
        map_add_right' := fun y x₁ x₂ ↦
          have h1 : (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] (x₁ + x₂)⟩ : (ordinaryBTGroup p Y X).DualEtaleTate) =
              (⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x₁⟩ : (ordinaryBTGroup p Y X).DualEtaleTate) +
                ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x₂⟩ := ULift.ext (TensorProduct.tmul_add _ _ _)
          (congrArg (fun m : SerreTate.FormalGmAdd A ↦ m.toFormalGm)
            ((congrArg (φ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩) h1).trans (map_add _ _ _))).trans
            (SerreTate.FormalGmAdd.toFormalGm_add _ _) }
    invFun := fun q ↦
      let qF : Y →+ (X →+ SerreTate.FormalGmAdd A) :=
        { toFun := fun y ↦
            { toFun := fun x ↦ SerreTate.FormalGmAdd.ofFormalGm (q y x)
              map_zero' := SerreTate.FormalGmAdd.ext <| by
                rw [SerreTate.FormalGmAdd.toFormalGm_ofFormalGm,
                  SerreTate.FormalGmAdd.toFormalGm_zero, q.map_zero_right]
              map_add' := fun x₁ x₂ ↦ SerreTate.FormalGmAdd.ext <| by
                rw [SerreTate.FormalGmAdd.toFormalGm_add,
                  SerreTate.FormalGmAdd.toFormalGm_ofFormalGm,
                  SerreTate.FormalGmAdd.toFormalGm_ofFormalGm,
                  SerreTate.FormalGmAdd.toFormalGm_ofFormalGm, q.map_add_right] }
          map_zero' := AddMonoidHom.ext fun x ↦ SerreTate.FormalGmAdd.ext <| by
            change (SerreTate.FormalGmAdd.ofFormalGm (q 0 x)).toFormalGm =
              (0 : SerreTate.FormalGmAdd A).toFormalGm
            rw [SerreTate.FormalGmAdd.toFormalGm_ofFormalGm,
              SerreTate.FormalGmAdd.toFormalGm_zero, q.map_zero_left]
          map_add' := fun y₁ y₂ ↦ AddMonoidHom.ext fun x ↦ SerreTate.FormalGmAdd.ext <| by
            change (SerreTate.FormalGmAdd.ofFormalGm (q (y₁ + y₂) x)).toFormalGm =
              (SerreTate.FormalGmAdd.ofFormalGm (q y₁ x) +
                SerreTate.FormalGmAdd.ofFormalGm (q y₂ x)).toFormalGm
            rw [SerreTate.FormalGmAdd.toFormalGm_add, SerreTate.FormalGmAdd.toFormalGm_ofFormalGm,
              SerreTate.FormalGmAdd.toFormalGm_ofFormalGm,
              SerreTate.FormalGmAdd.toFormalGm_ofFormalGm, q.map_add_left] }
      eY (eX.toAddMonoidHom.comp qF)
    left_inv := fun φ ↦ by
      dsimp only
      conv_rhs => rw [← eY.apply_symm_apply φ]
      congr 1
      trans eX.toAddMonoidHom.comp (eX.symm.toAddMonoidHom.comp (eY.symm φ))
      · refine congrArg eX.toAddMonoidHom.comp
          (AddMonoidHom.ext fun y ↦ AddMonoidHom.ext fun x ↦ SerreTate.FormalGmAdd.ext ?_)
        change (SerreTate.FormalGmAdd.ofFormalGm
          ((φ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩).toFormalGm)).toFormalGm = _
        rw [SerreTate.FormalGmAdd.toFormalGm_ofFormalGm]
        rfl
      · refine AddMonoidHom.ext fun y ↦ LinearMap.ext fun ⟨z⟩ ↦ ?_
        change (eX (eX.symm (eY.symm φ y))) ⟨z⟩ = (eY.symm φ y) ⟨z⟩
        rw [eX.apply_symm_apply]
    right_inv := fun q ↦ BilinQParam.ext fun y x ↦ by
      change ((eY.symm (eY _) y) ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩).toFormalGm = q y x
      rw [eY.symm_apply_apply]; change (eX.symm (eX _) x).toFormalGm = q y x
      rw [eX.symm_apply_apply]; exact SerreTate.FormalGmAdd.toFormalGm_ofFormalGm (q y x) }
@[simp, grind =] theorem extensionHomEquivBilinQParam_apply (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : ArtinLocalAlg W k) (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    (φ : (ordinaryBTGroup p Y X).EtaleTate →ₗ[ℤ_[p]]
      SerreTate.MultGroup (ordinaryBTGroup p Y X) A) (y : Y) (x : X) :
    extensionHomEquivBilinQParam p A Y X φ y x =
      (φ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩).toFormalGm := by
  rw [extensionHomEquivBilinQParam]; rfl

/-- An ordinary Barsotti--Tate extension `0 → 𝔾̂_m(A) ⊗ X^∨ → E → Y ⊗ (ℚ_p / ℤ_p) → 0` over an
Artinian local `W`-algebra `A` with residue characteristic `p`, defined as an isomorphism class of
connected--étale exact sequences `SerreTate.ConnectedEtaleExtension (ordinaryBTGroup p Y X) A`. -/
@[ext]
structure OrdinaryBarsottiTateExtension (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : ArtinLocalAlg W k) (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] where
  /-- The underlying isomorphism class of connected--étale extensions
  `0 → MultGroup → E.carrier → EtaleGroup → 0`. -/
  toDeformationClass : SerreTate.DeformationClass (ordinaryBTGroup p Y X) A
namespace OrdinaryBarsottiTateExtension
/-- The canonical split extension (`q = 1`) over `A`. -/
noncomputable def canonicalLift (p : ℕ) [Fact p.Prime] [CharP k p] (A : ArtinLocalAlg W k)
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    OrdinaryBarsottiTateExtension p A Y X :=
  ⟨SerreTate.canonicalLift (ordinaryBTGroup p Y X) A⟩
section API
variable {p : ℕ} [Fact p.Prime] [CharP k p] {A : ArtinLocalAlg W k}
  {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X]
  [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X]
/-- Construct an `OrdinaryBarsottiTateExtension` from a genuine short exact sequence
`E : SerreTate.ConnectedEtaleExtension (ordinaryBTGroup p Y X) A`. -/
noncomputable def ofConnectedEtaleExtension
    (E : SerreTate.ConnectedEtaleExtension (ordinaryBTGroup p Y X) A) :
    OrdinaryBarsottiTateExtension p A Y X :=
  ⟨SerreTate.DeformationClass.mk E⟩
theorem ofConnectedEtaleExtension_surjective :
    Function.Surjective (ofConnectedEtaleExtension (p := p) (A := A) (Y := Y) (X := X)) := by
  rintro ⟨d⟩
  obtain ⟨E, rfl⟩ := SerreTate.DeformationClass.mk_surjective (ordinaryBTGroup p Y X) A d
  exact ⟨E, rfl⟩
theorem ofConnectedEtaleExtension_eq_iff
    {E₁ E₂ : SerreTate.ConnectedEtaleExtension (ordinaryBTGroup p Y X) A} :
    ofConnectedEtaleExtension E₁ = ofConnectedEtaleExtension E₂ ↔ E₁.AreEquivalent E₂ := by
  rw [ofConnectedEtaleExtension, ofConnectedEtaleExtension,
    OrdinaryBarsottiTateExtension.ext_iff, SerreTate.DeformationClass.mk_eq_mk_iff]

/-- The `ℤ_[p]`-linear extension invariant extracted via Katz--Drinfeld lifting. -/
noncomputable def extensionHom (ext : OrdinaryBarsottiTateExtension p A Y X) :
    (ordinaryBTGroup p Y X).EtaleTate →ₗ[ℤ_[p]]
      SerreTate.MultGroup (ordinaryBTGroup p Y X) A :=
  SerreTate.DeformationClass.toExtensionHom ext.toDeformationClass

/-- Katz's bilinear Serre--Tate pairing `Y × X → PrincipalUnits A` extracted from `ext`. -/
noncomputable def qPairing (ext : OrdinaryBarsottiTateExtension p A Y X) (y : Y) (x : X) :
    PrincipalUnits A :=
  SerreTate.qPairing ext.toDeformationClass ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩

@[simp, grind =] theorem qPairing_ofConnectedEtaleExtension
    (E : SerreTate.ConnectedEtaleExtension (ordinaryBTGroup p Y X) A) (y : Y) (x : X) :
    (ofConnectedEtaleExtension E).qPairing y x =
      (E.extensionHom ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩).toFormalGm :=
  SerreTate.qPairing_mk E _ _

@[simp, grind =] theorem qPairing_add_left (ext : OrdinaryBarsottiTateExtension p A Y X)
    (y₁ y₂ : Y) (x : X) :
    ext.qPairing (y₁ + y₂) x = ext.qPairing y₁ x * ext.qPairing y₂ x := by
  rw [qPairing, TensorProduct.tmul_add]
  exact SerreTate.qPairing_add_left ext.toDeformationClass
    ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y₁⟩ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y₂⟩ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩
@[simp, grind =] theorem qPairing_add_right (ext : OrdinaryBarsottiTateExtension p A Y X)
    (y : Y) (x₁ x₂ : X) :
    ext.qPairing y (x₁ + x₂) = ext.qPairing y x₁ * ext.qPairing y x₂ := by
  rw [qPairing, TensorProduct.tmul_add]
  exact SerreTate.qPairing_add_right ext.toDeformationClass
    ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x₁⟩ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x₂⟩
@[simp, grind =] theorem qPairing_zsmul_left (ext : OrdinaryBarsottiTateExtension p A Y X)
    (m : ℤ) (y : Y) (x : X) : ext.qPairing (m • y) x = (ext.qPairing y x) ^ m := by
  rw [qPairing, TensorProduct.tmul_smul]
  exact SerreTate.qPairing_zsmul_left ext.toDeformationClass
    m ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩
@[simp, grind =] theorem qPairing_zsmul_right (ext : OrdinaryBarsottiTateExtension p A Y X)
    (y : Y) (m : ℤ) (x : X) : ext.qPairing y (m • x) = (ext.qPairing y x) ^ m := by
  rw [qPairing, TensorProduct.tmul_smul]
  exact SerreTate.qPairing_zsmul_right ext.toDeformationClass
    m ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩

private theorem qPairing_quotient_wd (ext : OrdinaryBarsottiTateExtension p A Y X) (n : ℕ)
    {y₁ y₂ : Y} {x₁ x₂ : X} (hy : y₁ - y₂ ∈ pPowSubmodule p Y n)
    (hx : x₁ - x₂ ∈ pPowSubmodule p X n) :
    (QuotientGroup.mk (ext.qPairing y₁ x₁ : A.obj.leftˣ) :
        A.obj.leftˣ ⧸ unitPowSubgroup A (p ^ n)) =
      QuotientGroup.mk (ext.qPairing y₂ x₂ : A.obj.leftˣ) := by
  obtain ⟨y₀, hy₀⟩ := mem_pPowSubmodule_iff.mp hy; obtain ⟨x₀, hx₀⟩ := mem_pPowSubmodule_iff.mp hx
  have hq : ext.qPairing y₁ x₁ =
      ext.qPairing y₂ x₂ * (ext.qPairing y₂ x₀ * ext.qPairing y₀ x₁) ^ (p ^ n) := by
    rw [show y₁ = y₂ + (p ^ n : ℤ) • y₀ by rw [hy₀, add_sub_cancel], ext.qPairing_add_left,
      ext.qPairing_zsmul_left, show x₁ = x₂ + (p ^ n : ℤ) • x₀ by rw [hx₀, add_sub_cancel],
      ext.qPairing_add_right, ext.qPairing_zsmul_right, ← Int.natCast_pow, zpow_natCast,
      zpow_natCast, mul_pow, mul_assoc]
  rw [QuotientGroup.eq, mem_unitPowSubgroup_iff]
  refine ⟨((ext.qPairing y₂ x₀ * ext.qPairing y₀ x₁ : PrincipalUnits A) : A.obj.leftˣ)⁻¹, ?_⟩
  rw [inv_pow, congrArg (fun u : PrincipalUnits A ↦ (u : A.obj.leftˣ)) hq]
  simp only [Subgroup.coe_mul, Subgroup.coe_pow]; group

/-- The level-`n` Kummer class `(Y / p^n Y) × (X / p^n X) → Aˣ / (Aˣ)^{p^n}` extracted from
`ext`. -/
noncomputable def kummerClass (ext : OrdinaryBarsottiTateExtension p A Y X) (n : ℕ) :
    (Y ⧸ pPowSubmodule p Y n) → (X ⧸ pPowSubmodule p X n) →
      (A.obj.leftˣ ⧸ unitPowSubgroup A (p ^ n)) :=
  Quotient.lift₂
    (fun y x ↦ (QuotientGroup.mk (ext.qPairing y x : A.obj.leftˣ) :
      A.obj.leftˣ ⧸ unitPowSubgroup A (p ^ n)))
    (fun _ _ _ _ hy hx ↦ ext.qPairing_quotient_wd n
      ((Submodule.quotientRel_def (pPowSubmodule p Y n)).mp hy)
      ((Submodule.quotientRel_def (pPowSubmodule p X n)).mp hx))
@[simp, grind =] theorem kummerClass_mk (ext : OrdinaryBarsottiTateExtension p A Y X) (n : ℕ)
    (y : Y) (x : X) : ext.kummerClass n (Submodule.Quotient.mk y) (Submodule.Quotient.mk x) =
      QuotientGroup.mk (ext.qPairing y x : A.obj.leftˣ) := by rw [kummerClass]; rfl
theorem kummerClass_add_left (ext : OrdinaryBarsottiTateExtension p A Y X) (n : ℕ)
    (y₁ y₂ : Y ⧸ pPowSubmodule p Y n) (x : X ⧸ pPowSubmodule p X n) :
    ext.kummerClass n (y₁ + y₂) x = ext.kummerClass n y₁ x * ext.kummerClass n y₂ x := by
  rcases Submodule.Quotient.mk_surjective _ y₁, Submodule.Quotient.mk_surjective _ y₂,
    Submodule.Quotient.mk_surjective _ x with ⟨⟨a₁, rfl⟩, ⟨a₂, rfl⟩, ⟨b, rfl⟩⟩
  change QuotientGroup.mk (ext.qPairing (a₁ + a₂) b : A.obj.leftˣ) = _
  rw [ext.qPairing_add_left]; rfl
theorem kummerClass_add_right (ext : OrdinaryBarsottiTateExtension p A Y X) (n : ℕ)
    (y : Y ⧸ pPowSubmodule p Y n) (x₁ x₂ : X ⧸ pPowSubmodule p X n) :
    ext.kummerClass n y (x₁ + x₂) = ext.kummerClass n y x₁ * ext.kummerClass n y x₂ := by
  rcases Submodule.Quotient.mk_surjective _ y, Submodule.Quotient.mk_surjective _ x₁,
    Submodule.Quotient.mk_surjective _ x₂ with ⟨⟨a, rfl⟩, ⟨b₁, rfl⟩, ⟨b₂, rfl⟩⟩
  change QuotientGroup.mk (ext.qPairing a (b₁ + b₂) : A.obj.leftˣ) = _
  rw [ext.qPairing_add_right]; rfl
theorem kummerClass_compat (ext : OrdinaryBarsottiTateExtension p A Y X) (n : ℕ)
    (y : Y ⧸ pPowSubmodule p Y (n + 1)) (x : X ⧸ pPowSubmodule p X (n + 1)) :
    unitQuotPowProj p A n (ext.kummerClass (n + 1) y x) =
      ext.kummerClass n (pPowQuotProj p Y n y) (pPowQuotProj p X n x) := by
  rcases Submodule.Quotient.mk_surjective _ y, Submodule.Quotient.mk_surjective _ x with
    ⟨⟨y₀, rfl⟩, ⟨x₀, rfl⟩⟩
  rw [pPowQuotProj_mk, pPowQuotProj_mk, kummerClass_mk, kummerClass_mk, unitQuotPowProj_mk]

/-- Cartier dual of an ordinary Barsotti--Tate extension, induced by `SerreTate.dualDeformation`
exchanging `Y` and `X`. -/
noncomputable def cartierDual (ext : OrdinaryBarsottiTateExtension p A Y X) :
    OrdinaryBarsottiTateExtension p A X Y :=
  ⟨(ordinaryBTGroup_dual p Y X) ▸ SerreTate.dualDeformation ext.toDeformationClass⟩
@[simp, grind =] theorem cartierDual_qPairing (ext : OrdinaryBarsottiTateExtension p A Y X)
    (x : X) (y : Y) : ext.cartierDual.qPairing x y = ext.qPairing y x :=
  SerreTate.qPairing_dualDeformation ext.toDeformationClass
    ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩
@[simp, grind =] theorem cartierDual_kummerClass_apply
    (ext : OrdinaryBarsottiTateExtension p A Y X) (n : ℕ)
    (x : X ⧸ pPowSubmodule p X n) (y : Y ⧸ pPowSubmodule p Y n) :
    ext.cartierDual.kummerClass n x y = ext.kummerClass n y x := by
  rcases Submodule.Quotient.mk_surjective _ x, Submodule.Quotient.mk_surjective _ y with
    ⟨⟨x₀, rfl⟩, ⟨y₀, rfl⟩⟩
  rw [kummerClass_mk, kummerClass_mk, cartierDual_qPairing]
theorem cartierDual_cartierDual (ext : OrdinaryBarsottiTateExtension p A Y X) :
    ext.cartierDual.cartierDual = ext := by
  ext : 1; exact SerreTate.dualDeformation_dualDeformation ext.toDeformationClass

/-- Base change of an ordinary Barsotti--Tate extension along `f : A ⟶ B` in `ArtinLocalAlg W k`.
-/
noncomputable def map {B : ArtinLocalAlg W k} (f : A ⟶ B)
    (ext : OrdinaryBarsottiTateExtension p A Y X) : OrdinaryBarsottiTateExtension p B Y X :=
  ⟨SerreTate.DeformationClass.map f ext.toDeformationClass⟩
@[simp, grind =] theorem map_qPairing {B : ArtinLocalAlg W k} (f : A ⟶ B)
    (ext : OrdinaryBarsottiTateExtension p A Y X) (y : Y) (x : X) :
    (ext.map f).qPairing y x = principalUnitsMap f (ext.qPairing y x) :=
  SerreTate.qPairing_map f ext.toDeformationClass ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩
@[simp, grind =] theorem map_kummerClass_apply {B : ArtinLocalAlg W k} (f : A ⟶ B)
    (ext : OrdinaryBarsottiTateExtension p A Y X) (n : ℕ)
    (y : Y ⧸ pPowSubmodule p Y n) (x : X ⧸ pPowSubmodule p X n) :
    (ext.map f).kummerClass n y x = unitQuotPowMap p f n (ext.kummerClass n y x) := by
  rcases Submodule.Quotient.mk_surjective _ y, Submodule.Quotient.mk_surjective _ x with
    ⟨⟨y₀, rfl⟩, ⟨x₀, rfl⟩⟩
  rw [kummerClass_mk, kummerClass_mk, map_qPairing, unitQuotPowMap_mk]
  exact congrArg QuotientGroup.mk (Units.ext (coe_principalUnitsMap_apply f _))
@[simp, grind =] theorem map_id (ext : OrdinaryBarsottiTateExtension p A Y X) :
    ext.map (𝟙 A) = ext := by
  ext : 1; exact SerreTate.DeformationClass.map_id ext.toDeformationClass
@[simp, grind =] theorem map_comp {B C : ArtinLocalAlg W k} (f : A ⟶ B) (g : B ⟶ C)
    (ext : OrdinaryBarsottiTateExtension p A Y X) : (ext.map f).map g = ext.map (f ≫ g) := by
  ext : 1; exact (SerreTate.DeformationClass.map_comp f g ext.toDeformationClass).symm
end API
end OrdinaryBarsottiTateExtension

variable (W k) in
/-- The deformation functor `A ↦ OrdinaryBarsottiTateExtension p A Y X` on `ArtinLocalAlg W k`. -/
@[expose] noncomputable def ordinaryBTExtensionFunctor (p : ℕ) [Fact p.Prime] [CharP k p]
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    ArtinLocalAlg W k ⥤ Type (max v w₁ w₂) where
  obj A := OrdinaryBarsottiTateExtension p A Y X
  map f := TypeCat.ofHom fun ext ↦ ext.map f
  map_id _ := ConcreteCategory.hom_ext _ _ fun ext ↦ ext.map_id
  map_comp f g := ConcreteCategory.hom_ext _ _ fun ext ↦ (ext.map_comp f g).symm
@[simp, grind =] theorem ordinaryBTExtensionFunctor_map_apply {p : ℕ} [Fact p.Prime] [CharP k p]
    {Y : Type w₁} {X : Type w₂} [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    {A B : ArtinLocalAlg W k} (f : A ⟶ B) (ext : OrdinaryBarsottiTateExtension p A Y X) :
    (ordinaryBTExtensionFunctor W k p Y X).map f ext = ext.map f := rfl

/-- **Serre--Tate equivalence over Artinian local algebras**: ordinary Barsotti--Tate extensions
`0 → 𝔾̂_m(A) ⊗ X^∨ → E → Y ⊗ (ℚ_p / ℤ_p) → 0` over `A` are naturally equivalent via
Katz--Drinfeld lifting to bilinear `q`-parameters `Y × X → 1 + 𝔪_A`. -/
noncomputable def serreTateBilinearQParamArtinEquiv (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : ArtinLocalAlg W k) (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    OrdinaryBarsottiTateExtension p A Y X ≃ BilinQParam A Y X :=
  { toFun := fun ext ↦ ext.toDeformationClass
    invFun := fun d ↦ ⟨d⟩
    left_inv := fun ⟨_⟩ ↦ rfl
    right_inv := fun _ ↦ rfl :
      OrdinaryBarsottiTateExtension p A Y X ≃
        SerreTate.DeformationClass (ordinaryBTGroup p Y X) A }.trans <|
    (SerreTate.serreTateExtensionEquiv (ordinaryBTGroup p Y X) A).toEquiv.trans
      (extensionHomEquivBilinQParam p A Y X)
@[simp, grind =] theorem serreTateBilinearQParamArtinEquiv_apply (p : ℕ) [Fact p.Prime]
    [CharP k p] (A : ArtinLocalAlg W k) (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] (ext : OrdinaryBarsottiTateExtension p A Y X)
    (y : Y) (x : X) : serreTateBilinearQParamArtinEquiv p A Y X ext y x = ext.qPairing y x := by
  rw [serreTateBilinearQParamArtinEquiv]
  dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, LinearEquiv.coe_toEquiv]
  rw [extensionHomEquivBilinQParam_apply, SerreTate.serreTateExtensionEquiv_apply]
  exact (SerreTate.qPairing_ofExtensionHom ext.toDeformationClass.toExtensionHom
    ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] y⟩ ⟨(1 : ℤ_[p]) ⊗ₜ[ℤ] x⟩).symm.trans (by
    rw [SerreTate.DeformationClass.ofExtensionHom_toExtensionHom]; rfl)
theorem serreTateBilinearQParamArtinEquiv_apply_eq_of_ge (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (A : ArtinLocalAlg W k) (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] (ext : OrdinaryBarsottiTateExtension p A Y X) (n : ℕ)
    (hkill : ∀ u ∈ PrincipalUnits A, u ^ (p ^ n) = 1) (y : Y) (x : X) :
    serreTateBilinearQParamArtinEquiv p A Y X ext y x = unitQuotPowMulEquivPrincipalUnits p A n
      hkill (ext.kummerClass n (Submodule.Quotient.mk y) (Submodule.Quotient.mk x)) := by
  rw [serreTateBilinearQParamArtinEquiv_apply, OrdinaryBarsottiTateExtension.kummerClass_mk,
    unitQuotPowMulEquivPrincipalUnits_mk]
theorem serreTateBilinearQParamArtinEquiv_symm_kummerClass (p : ℕ)
    [Fact p.Prime] [CharP k p] (A : ArtinLocalAlg W k) (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] (q : BilinQParam A Y X) (n : ℕ) (y : Y) (x : X) :
    ((serreTateBilinearQParamArtinEquiv p A Y X).symm q).kummerClass n
        (Submodule.Quotient.mk y) (Submodule.Quotient.mk x) =
      (QuotientGroup.mk (q y x : A.obj.leftˣ) : A.obj.leftˣ ⧸ unitPowSubgroup A (p ^ n)) := by
  rw [OrdinaryBarsottiTateExtension.kummerClass_mk, ← serreTateBilinearQParamArtinEquiv_apply,
    (serreTateBilinearQParamArtinEquiv p A Y X).apply_symm_apply]
@[simp, grind =] theorem serreTateBilinearQParamArtinEquiv_canonicalLift (p : ℕ) [Fact p.Prime]
    [CharP k p] (A : ArtinLocalAlg W k) (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] :
    serreTateBilinearQParamArtinEquiv p A Y X
      (OrdinaryBarsottiTateExtension.canonicalLift p A Y X) = 1 :=
  BilinQParam.ext fun _ _ ↦ by
    rw [serreTateBilinearQParamArtinEquiv_apply, BilinQParam.one_apply]
    exact SerreTate.qPairing_canonicalLift _ _
/-- Naturality of `serreTateBilinearQParamArtinEquiv` along `f : A ⟶ B`. -/
theorem serreTateBilinearQParamArtinEquiv_naturality (p : ℕ) [Fact p.Prime] [CharP k p]
    {A B : ArtinLocalAlg W k} (f : A ⟶ B) (Y : Type w₁) (X : Type w₂)
    [AddCommGroup Y] [AddCommGroup X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] (ext : OrdinaryBarsottiTateExtension p A Y X) :
    serreTateBilinearQParamArtinEquiv p B Y X ((ordinaryBTExtensionFunctor W k p Y X).map f ext) =
      (bilinQParamFunctor W k Y X).map f (serreTateBilinearQParamArtinEquiv p A Y X ext) := by
  refine BilinQParam.ext fun y x ↦ ?_
  rw [bilinQParamFunctor_map_apply, BilinQParam.map_apply, ordinaryBTExtensionFunctor_map_apply,
    serreTateBilinearQParamArtinEquiv_apply, serreTateBilinearQParamArtinEquiv_apply,
    OrdinaryBarsottiTateExtension.map_qPairing]
/-- Under `serreTateBilinearQParamArtinEquiv`, Cartier duality corresponds to transpose. -/
theorem serreTateBilinearQParamArtinEquiv_cartierDual (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : ArtinLocalAlg W k) (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    (ext : OrdinaryBarsottiTateExtension p A Y X) :
    serreTateBilinearQParamArtinEquiv p A X Y ext.cartierDual =
      (serreTateBilinearQParamArtinEquiv p A Y X ext).transpose := by
  refine BilinQParam.ext fun x y ↦ ?_
  rw [serreTateBilinearQParamArtinEquiv_apply, BilinQParam.transpose_apply,
    serreTateBilinearQParamArtinEquiv_apply, OrdinaryBarsottiTateExtension.cartierDual_qPairing]
/-- Equality of `serreTateBilinearQParamArtinEquiv` values is equivalent to equality of all
level-`n` Kummer classes. -/
theorem serreTateBilinearQParamArtinEquiv_kummerClass_eq_iff (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (A : ArtinLocalAlg W k) {Y : Type w₁} {X : Type w₂}
    [AddCommGroup Y] [AddCommGroup X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    [Module.Free ℤ X] [Module.Finite ℤ X]
    (ext : OrdinaryBarsottiTateExtension p A Y X) (y₁ y₂ : Y) (x₁ x₂ : X) :
    serreTateBilinearQParamArtinEquiv p A Y X ext y₁ x₁ =
        serreTateBilinearQParamArtinEquiv p A Y X ext y₂ x₂ ↔
      ∀ n, ext.kummerClass n (Submodule.Quotient.mk y₁) (Submodule.Quotient.mk x₁) =
        ext.kummerClass n (Submodule.Quotient.mk y₂) (Submodule.Quotient.mk x₂) := by
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · rw [OrdinaryBarsottiTateExtension.kummerClass_mk, OrdinaryBarsottiTateExtension.kummerClass_mk]
    rw [serreTateBilinearQParamArtinEquiv_apply, serreTateBilinearQParamArtinEquiv_apply] at h
    rw [h]
  · obtain ⟨N, hN⟩ := exists_pow_prime_pow_eq_one_principalUnits p A
    rw [serreTateBilinearQParamArtinEquiv_apply_eq_of_ge p A Y X ext N (hN N le_rfl),
      serreTateBilinearQParamArtinEquiv_apply_eq_of_ge p A Y X ext N (hN N le_rfl), h N]
variable (W k) in
/-- Natural isomorphism `ordinaryBTExtensionFunctor ≅ bilinQParamFunctor`. -/
noncomputable def ordinaryBTExtensionFunctorNatIso (p : ℕ) [Fact p.Prime] [CharP k p]
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    ordinaryBTExtensionFunctor W k p Y X ≅ bilinQParamFunctor W k Y X :=
  NatIso.ofComponents
    (fun A ↦ Equiv.toIso (serreTateBilinearQParamArtinEquiv p A Y X))
    (fun f ↦ TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ext ↦
      serreTateBilinearQParamArtinEquiv_naturality p f Y X ext)))
instance instHasSchlessingerH0OrdinaryBTExtension (p : ℕ) [Fact p.Prime] [CharP k p]
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    HasSchlessingerH0 (ordinaryBTExtensionFunctor W k p Y X) where
  nonempty_unique_residue :=
    let u : Unique (BilinQParam (ArtinLocalAlg.residue W k) Y X) :=
      inferInstanceAs (Unique (BilinQParam (ArtinLocalAlg.residue W k) Y X))
    ⟨@Equiv.unique _ _ u
      (serreTateBilinearQParamArtinEquiv p (ArtinLocalAlg.residue W k) Y X)⟩
instance instHasSchlessingerH1OrdinaryBTExtension (p : ℕ) [Fact p.Prime] [CharP k p]
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    HasSchlessingerH1 (ordinaryBTExtensionFunctor W k p Y X) where
  surjective_pullback_of_isSmallExtension f g hg := (bijective_schlessingerPullbackMap_of_iso
    (ordinaryBTExtensionFunctorNatIso W k p Y X).symm f g hg.surjective
    (bijective_schlessingerPullbackMap_bilinQParam Y X f g hg.surjective)).surjective
instance instHasSchlessingerH2OrdinaryBTExtension (p : ℕ) [Fact p.Prime] [CharP k p]
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    HasSchlessingerH2 (ordinaryBTExtensionFunctor W k p Y X) where
  bijective_pullback_dualNumbers A' := bijective_schlessingerPullbackMap_of_iso
    (ordinaryBTExtensionFunctorNatIso W k p Y X).symm (ArtinLocalAlg.toResidue A')
    (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers W k)) (ArtinLocalAlg.toResidue_surjective _)
    (bijective_schlessingerPullbackMap_bilinQParam Y X (ArtinLocalAlg.toResidue A')
      (ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers W k))
      (ArtinLocalAlg.toResidue_surjective _))
instance instHasSchlessingerH3OrdinaryBTExtension (p : ℕ) [Fact p.Prime] [CharP k p]
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    HasSchlessingerH3 (ordinaryBTExtensionFunctor W k p Y X) where
  finite_tangentSpace := by
    let F := ordinaryBTExtensionFunctor W k p Y X; let G := bilinQParamFunctor W k Y X
    let e := serreTateBilinearQParamArtinEquiv p (ArtinLocalAlg.dualNumbers W k) Y X
    let f := ArtinLocalAlg.toResidue (ArtinLocalAlg.dualNumbers W k)
    let hf := ArtinLocalAlg.toResidue_surjective (ArtinLocalAlg.dualNumbers W k)
    let eT : TangentSpace F ≃ₗ[k] TangentSpace G :=
      { toFun := fun t ↦ ⟨e t.val⟩
        map_add' := fun t₁ t₂ ↦ TangentSpace.ext <| by
          have hres := (HasSchlessingerH0.nonempty_unique_residue (F := F)).some
          obtain ⟨zE, hzE⟩ := (HasSchlessingerH2.bijective_pullback_dualNumbers
            (F := F) (ArtinLocalAlg.dualNumbers W k)).2
            ⟨(t₁.val, t₂.val), (hres.uniq _).trans (hres.uniq _).symm⟩
          have hz1 : F.map (ArtinLocalAlg.pullbackFst f f hf) zE = t₁.val :=
            (schlessingerPullbackMap_apply_fst F f f hf zE).symm.trans (congrArg (·.1.1) hzE)
          have hz2 : F.map (ArtinLocalAlg.pullbackSnd f f hf) zE = t₂.val :=
            (schlessingerPullbackMap_apply_snd F f f hf zE).symm.trans (congrArg (·.1.2) hzE)
          have hg1 : G.map (ArtinLocalAlg.pullbackFst f f hf) (serreTateBilinearQParamArtinEquiv
              p _ Y X zE) = e t₁.val :=
            (serreTateBilinearQParamArtinEquiv_naturality p _ Y X zE).symm.trans (congrArg _ hz1)
          have hg2 : G.map (ArtinLocalAlg.pullbackSnd f f hf) (serreTateBilinearQParamArtinEquiv
              p _ Y X zE) = e t₂.val :=
            (serreTateBilinearQParamArtinEquiv_naturality p _ Y X zE).symm.trans (congrArg _ hz2)
          have hnat := serreTateBilinearQParamArtinEquiv_naturality p
            (ArtinLocalAlg.addDualNumbers W k) Y X zE
          change e (t₁ + t₂).val = _; rw [TangentSpace.add_val_of_map F hz1 hz2]
          exact hnat.trans (TangentSpace.add_val_of_map G hg1 hg2).symm
        map_smul' := fun c t ↦ TangentSpace.ext <| by
          let t₀ : OrdinaryBarsottiTateExtension p (ArtinLocalAlg.dualNumbers W k) Y X := t.val
          exact (congrArg e (TangentSpace.smul_val c t :
            (c • t).val = F.map (ArtinLocalAlg.scaleDualNumbers W c) t₀)).trans
            (serreTateBilinearQParamArtinEquiv_naturality p _ Y X t₀)
        invFun := fun s ↦ ⟨e.symm s.val⟩
        left_inv := fun t ↦ TangentSpace.ext (e.symm_apply_apply t.val)
        right_inv := fun s ↦ TangentSpace.ext (e.apply_symm_apply s.val) }
    have : Module.Finite k (TangentSpace G) := HasSchlessingerH3.finite_tangentSpace
    exact Module.Finite.equiv eT.symm
instance instHasSchlessingerH4OrdinaryBTExtension (p : ℕ) [Fact p.Prime] [CharP k p]
    (Y : Type w₁) (X : Type w₂) [AddCommGroup Y] [AddCommGroup X]
    [Module.Free ℤ Y] [Module.Finite ℤ Y] [Module.Free ℤ X] [Module.Finite ℤ X] :
    HasSchlessingerH4 (ordinaryBTExtensionFunctor W k p Y X) where
  bijective_pullback_self_of_isSmallExtension f hf := bijective_schlessingerPullbackMap_of_iso
    (ordinaryBTExtensionFunctorNatIso W k p Y X).symm f f hf.surjective
    (bijective_schlessingerPullbackMap_bilinQParam Y X f f hf.surjective)
end OrdinaryBarsottiTateSection

/-! ### 3. Concrete Witness over `dualNumbers (ZMod 3) (ZMod 3)` -/
section ConcreteWitnesses
/-- Witness of a nontrivial `q`-parameter (`q ≠ 1`, `q ^ 3 = 1`) and a non-split representative
connected--étale extension over `dualNumbers (ZMod 3) (ZMod 3)`. -/
theorem exists_nontrivial_ordinaryBTExtension_dualNumbersZMod3 :
    let A := ArtinLocalAlg.dualNumbers (ZMod 3) (ZMod 3)
    ∃ (q : BilinQParam A ℤ ℤ) (ext : OrdinaryBarsottiTateExtension 3 A ℤ ℤ),
      q ≠ 1 ∧ q ^ 3 = 1 ∧ serreTateBilinearQParamArtinEquiv 3 A ℤ ℤ ext = q ∧
      ∃ E : SerreTate.ConnectedEtaleExtension (ordinaryBTGroup 3 ℤ ℤ) A,
        ¬ E.IsSplit ∧ OrdinaryBarsottiTateExtension.ofConnectedEtaleExtension E = ext := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩; let A := ArtinLocalAlg.dualNumbers (ZMod 3) (ZMod 3)
  let u₀ : PrincipalUnits A := Additive.toMul (principalUnitsDualNumbersAddEquiv.symm (1 : ZMod 3))
  have hu₀_ne : u₀ ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun u ↦ principalUnitsDualNumbersAddEquiv (Additive.ofMul u)) h
    change principalUnitsDualNumbersAddEquiv (principalUnitsDualNumbersAddEquiv.symm (1 : ZMod 3))
      = principalUnitsDualNumbersAddEquiv (Additive.ofMul 1) at h1
    rw [AddEquiv.apply_symm_apply, ofMul_one, map_zero] at h1; exact one_ne_zero h1
  have hu₀_pow : u₀ ^ 3 = 1 := Additive.ofMul.injective <| by
    change (3 : ℕ) • principalUnitsDualNumbersAddEquiv.symm (1 : ZMod 3) = 0
    rw [← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero]
  let q : BilinQParam A ℤ ℤ :=
    ⟨fun y x ↦ u₀ ^ (y * x), fun _ _ _ ↦ by simp [add_mul, zpow_add],
      fun _ _ _ ↦ by simp [mul_add, zpow_add]⟩
  let ext := (serreTateBilinearQParamArtinEquiv 3 A ℤ ℤ).symm q
  obtain ⟨E, hE⟩ := OrdinaryBarsottiTateExtension.ofConnectedEtaleExtension_surjective ext
  have hE_ns : ¬ E.IsSplit := by
    rw [SerreTate.ConnectedEtaleExtension.isSplit_iff_extensionHom_eq_zero]
    intro h0
    have hq1 : ext.qPairing 1 1 = 1 := by
      rw [← hE, OrdinaryBarsottiTateExtension.qPairing_ofConnectedEtaleExtension, h0]; rfl
    have hq1' : q 1 1 = 1 := by
      rw [← (serreTateBilinearQParamArtinEquiv 3 A ℤ ℤ).apply_symm_apply q,
        serreTateBilinearQParamArtinEquiv_apply]; exact hq1
    change u₀ ^ ((1 : ℤ) * 1) = 1 at hq1'; exact hu₀_ne (by simpa using hq1')
  refine ⟨q, ext, fun hq ↦ hu₀_ne <| by
      have h11 := congrArg (fun r ↦ r 1 1) hq; change u₀ ^ ((1 : ℤ) * 1) = 1 at h11
      simpa using h11,
    BilinQParam.ext fun y x ↦ ?_, (serreTateBilinearQParamArtinEquiv 3 A ℤ ℤ).apply_symm_apply _,
    E, hE_ns, hE⟩
  rw [BilinQParam.pow_apply, BilinQParam.one_apply]; change (u₀ ^ (y * x)) ^ 3 = 1
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu₀_pow, one_zpow]
end ConcreteWitnesses
end PaperLib.AlgebraicGeometry.RMRosatiSerreTate
