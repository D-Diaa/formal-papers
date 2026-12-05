module

public import Mathlib.Basic.Complex.Basic
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.IwahoriSubgroup
public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.SphericalCorner
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.NumberTheory.HeckeRing.Normalizer
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Concrete Iwahori and Spherical Convolution Algebras, Spherical Corner, and Normalizer Shift

Building on `PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.IwahoriSubgroup` and
`PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.SphericalCorner`, this module equips
`PadicGroups.IwahoriConvHecke F n R` and `PadicGroups.SphericalConvHecke F n R` with `Algebra R`
instances, constructs the complex spherical corner isomorphism
`PadicGroups.iwahoriSphericalCornerAlgEquiv`, defines the concrete Iwahori double-coset operators
`PadicGroups.heckeConvT F ϖ R w`, and proves that `monomialGL ϖ (omegaShift n)` normalizes
`iwahoriSubgroup F n`.
-/

@[expose] public section

namespace PadicGroups

open ValuativeRel IsLocalRing DoubleCoset
open scoped Pointwise HeckeCosetModule

/-! ### 1. Concrete Iwahori and Spherical Convolution Algebras and Spherical Corner -/

section CompactOpenPadicSubgroups

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Combined integral-membership and subdiagonal-valuation criterion for `iwahoriSubgroup F n`. -/
theorem mem_iwahoriSubgroup_iff_integral_and_valuation {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) :
    g ∈ iwahoriSubgroup F n ↔
      g ∈ integralGLSubgroup F n ∧ ∀ i j : Fin n, j < i → valuation F (g.1 i j) < 1 := by
  rw [mem_iwahoriSubgroup_iff_valuation, mem_integralGLSubgroup_iff_valuation, and_assoc]

/-- Concrete double-coset Iwahori Hecke algebra `ℋ_R(GL_n(F), I_n(F))`, equipped with `Ring` and
`Algebra R` instances via `HeckeCosetModule.instAlgebraHeckeRing`. -/
abbrev IwahoriConvHecke (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  𝕋 (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F)) (iwahoriSubgroup F n) R

/-- Concrete double-coset spherical Hecke algebra `ℋ_R(GL_n(F), GL_n(𝒪_F))`, equipped with `Ring`
and `Algebra R` instances via `HeckeCosetModule.instAlgebraHeckeRing`. -/
abbrev SphericalConvHecke (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  𝕋 (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F)) (integralGLSubgroup F n) R

/-- The relative index `[GL_n(𝒪_F) : I_n(F)]` is nonzero for every `n : ℕ`. -/
theorem iwahoriSphericalRelIndex_ne_zero (n : ℕ) :
    Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) ≠ 0 :=
  openSubgroupCorner_relIndex_ne_zero (iwahoriOpenSubgroup F n) (integralGLOpenSubgroup F n)
    (isCompact_integralGLSubgroup F n)

/-- The relative index `[GL_n(𝒪_F) : I_n(F)]` as a unit in any characteristic-zero field `E`. -/
noncomputable def iwahoriSphericalRelIndexUnit (n : ℕ) (E : Type*) [Field E] [CharZero E] : Eˣ :=
  Units.mk0 (Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) : E)
    (Nat.cast_ne_zero.mpr (iwahoriSphericalRelIndex_ne_zero F n))

@[simp]
theorem iwahoriSphericalRelIndexUnit_coe (n : ℕ) (E : Type*) [Field E] [CharZero E] :
    ((iwahoriSphericalRelIndexUnit F n E : Eˣ) : E) =
      (Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) : E) :=
  Units.val_mk0 (Nat.cast_ne_zero.mpr (iwahoriSphericalRelIndex_ne_zero F n))

/-- Normalized `GL_n(𝒪_F)`-spherical idempotent `e_{K_n}` inside the complex Iwahori Hecke algebra
`IwahoriConvHecke F n ℂ`. -/
noncomputable abbrev iwahoriSphericalIdem (n : ℕ) : IwahoriConvHecke F n ℂ :=
  openSubgroupSphericalIdem (iwahoriOpenSubgroup F n) (integralGLOpenSubgroup F n)
    (isCompact_integralGLSubgroup F n) (iwahoriSphericalRelIndexUnit F n ℂ)

/-- `iwahoriSphericalIdem F n` is an idempotent element of `IwahoriConvHecke F n ℂ`. -/
theorem isIdempotentElem_iwahoriSphericalIdem (n : ℕ) :
    IsIdempotentElem (iwahoriSphericalIdem F n) :=
  isIdempotentElem_openSubgroupSphericalIdem (iwahoriOpenSubgroup F n)
    (integralGLOpenSubgroup F n) (iwahoriSubgroup_le_integralGLSubgroup F n)
    (isCompact_integralGLSubgroup F n) (iwahoriSphericalRelIndexUnit F n ℂ)
    (iwahoriSphericalRelIndexUnit_coe F n ℂ)

/-- Canonical `ℂ`-algebra isomorphism identifying the `GL_n(𝒪_F)`-spherical corner
`e_{K_n} IwahoriConvHecke F n ℂ e_{K_n}` with `SphericalConvHecke F n ℂ`. -/
noncomputable def iwahoriSphericalCornerAlgEquiv (n : ℕ) :
    (isIdempotentElem_iwahoriSphericalIdem F n).Corner ≃ₐ[ℂ] SphericalConvHecke F n ℂ :=
  openSubgroupCornerAlgEquiv (iwahoriOpenSubgroup F n) (integralGLOpenSubgroup F n)
    (iwahoriSubgroup_le_integralGLSubgroup F n) (isCompact_integralGLSubgroup F n)
    (iwahoriSphericalRelIndexUnit F n ℂ) (iwahoriSphericalRelIndexUnit_coe F n ℂ)

/-- Evaluation of `iwahoriSphericalCornerAlgEquiv` at any `GL_n(𝒪_F)`-double coset `E`. -/
theorem iwahoriSphericalCornerAlgEquiv_apply (n : ℕ)
    (b : (isIdempotentElem_iwahoriSphericalIdem F n).Corner)
    (E : HeckeCoset (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F))
      (integralGLSubgroup F n) (integralGLSubgroup F n)) :
    iwahoriSphericalCornerAlgEquiv F n b E =
      (Subgroup.relIndex (iwahoriSubgroup F n) (integralGLSubgroup F n) : ℂ) *
        b.1 (HeckeCoset.mk (iwahoriSubgroup F n) (iwahoriSubgroup F n) E.rep) := by
  unfold iwahoriSphericalCornerAlgEquiv
  rw [openSubgroupCornerAlgEquiv_apply (I := iwahoriOpenSubgroup F n)
    (K := integralGLOpenSubgroup F n) (iwahoriSubgroup_le_integralGLSubgroup F n)
    (isCompact_integralGLSubgroup F n) (iwahoriSphericalRelIndexUnit F n ℂ)
    (iwahoriSphericalRelIndexUnit_coe F n ℂ) b E, iwahoriSphericalRelIndexUnit_coe]

/-- Underlying `IwahoriConvHecke F n ℂ` value of `(iwahoriSphericalCornerAlgEquiv F n).symm 1`. -/
theorem iwahoriSphericalCornerAlgEquiv_symm_one_val (n : ℕ) :
    ((iwahoriSphericalCornerAlgEquiv F n).symm 1).1 = iwahoriSphericalIdem F n := by
  rw [map_one]
  rfl

end CompactOpenPadicSubgroups

section ConcretePadicCornerWitnesses

local instance instFactPrimeTwoCoset : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instFactPrimeThreeCoset : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Concrete `ℚ_[2]` specialization witnessing idempotence of `iwahoriSphericalIdem ℚ_[2] n`,
nontriviality of `iwahoriSphericalRelIndexUnit ℚ_[2] n ℂ`, and the unit image under
`iwahoriSphericalCornerAlgEquiv ℚ_[2] n`. -/
theorem iwahoriSphericalCorner_padicTwo (n : ℕ) :
    IsIdempotentElem (iwahoriSphericalIdem ℚ_[2] n) ∧
      ((iwahoriSphericalRelIndexUnit ℚ_[2] n ℂ : ℂˣ) : ℂ) ≠ 0 ∧
      iwahoriSphericalCornerAlgEquiv ℚ_[2] n 1 = 1 ∧
      (openSubgroupCornerCosetFiber (iwahoriOpenSubgroup ℚ_[2] n)
          (integralGLOpenSubgroup ℚ_[2] n) (isCompact_integralGLSubgroup ℚ_[2] n)
          (HeckeCoset.mk ⊥ (integralGLSubgroup ℚ_[2] n) 1)).card =
        Subgroup.relIndex (iwahoriSubgroup ℚ_[2] n) (integralGLSubgroup ℚ_[2] n) :=
  ⟨isIdempotentElem_iwahoriSphericalIdem ℚ_[2] n, Units.ne_zero _, map_one _,
    card_openSubgroupCornerCosetFiber _ _ _ _⟩

/-- Concrete `ℚ_[3]` specialization witnessing `iwahoriSphericalIdem ℚ_[3] n`,
`iwahoriSphericalCornerAlgEquiv ℚ_[3] n`, and `openSubgroupCornerInflateLinear` on `ℚ_[3]`. -/
theorem iwahoriSphericalCorner_padicThree (n : ℕ) :
    IsIdempotentElem (iwahoriSphericalIdem ℚ_[3] n) ∧
      ((iwahoriSphericalRelIndexUnit ℚ_[3] n ℚ : ℚˣ) : ℚ) ≠ 0 ∧
      ((iwahoriSphericalCornerAlgEquiv ℚ_[3] n).symm 1).1 = iwahoriSphericalIdem ℚ_[3] n ∧
      openSubgroupCornerInflateLinear (iwahoriOpenSubgroup ℚ_[3] n)
          (integralGLOpenSubgroup ℚ_[3] n) (isCompact_integralGLSubgroup ℚ_[3] n)
          (iwahoriSphericalRelIndexUnit ℚ_[3] n ℂ) 1 =
        iwahoriSphericalIdem ℚ_[3] n :=
  ⟨isIdempotentElem_iwahoriSphericalIdem ℚ_[3] n, Units.ne_zero _,
    iwahoriSphericalCornerAlgEquiv_symm_one_val ℚ_[3] n,
    openSubgroupCornerInflateLinear_one (iwahoriSubgroup_le_integralGLSubgroup ℚ_[3] n)
      (isCompact_integralGLSubgroup ℚ_[3] n) (iwahoriSphericalRelIndexUnit ℚ_[3] n ℂ)⟩

end ConcretePadicCornerWitnesses


/-! ### 1. Double-Coset Operators, Root Transvections, and Normalizer Shift -/

section HeckeConvOperators

variable (F : Type*) [Field F] [ValuativeRel F]

/-- The Iwahori double coset `I_n(F) ẇ_ϖ I_n(F)` attached to `w ∈ ExtendedAffineWeyl n`. -/
noncomputable def heckeConvCoset (ϖ : Fˣ) {n : ℕ} (w : ExtendedAffineWeyl n) :
    HeckeCoset (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F))
      (iwahoriSubgroup F n) (iwahoriSubgroup F n) :=
  HeckeCoset.mk (iwahoriSubgroup F n) (iwahoriSubgroup F n)
    ⟨monomialGL ϖ w, Submonoid.mem_top _⟩

/-- The concrete Iwahori Hecke double-coset operator `T_w = [I_n(F) ẇ_ϖ I_n(F)]` in
`IwahoriConvHecke F n R`. -/
noncomputable def heckeConvT (ϖ : Fˣ) (R : Type*) [CommRing R] {n : ℕ}
    (w : ExtendedAffineWeyl n) : IwahoriConvHecke F n R :=
  HeckeCosetModule.single R (heckeConvCoset F ϖ w) 1

/-- Definitional expansion of `heckeConvT` as `HeckeCosetModule.single`. -/
theorem heckeConvT_def (ϖ : Fˣ) (R : Type*) [CommRing R] {n : ℕ}
    (w : ExtendedAffineWeyl n) :
    heckeConvT F ϖ R w = HeckeCosetModule.single R (heckeConvCoset F ϖ w) 1 :=
  rfl

@[simp]
theorem heckeConvCoset_one (ϖ : Fˣ) (n : ℕ) :
    heckeConvCoset F ϖ (1 : ExtendedAffineWeyl n) = 1 := by
  unfold heckeConvCoset
  have h1 : (⟨monomialGL ϖ (1 : ExtendedAffineWeyl n), Submonoid.mem_top _⟩ :
      (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F))) = 1 := by
    apply Subtype.ext
    exact map_one (monomialGL ϖ)
  rw [h1]
  rfl

/-- At `w = 1`, the double-coset operator `heckeConvT F ϖ R 1` equals the unit `1` of
`IwahoriConvHecke F n R`. -/
@[simp]
theorem heckeConvT_one (ϖ : Fˣ) (R : Type*) [CommRing R] (n : ℕ) :
    heckeConvT F ϖ R (1 : ExtendedAffineWeyl n) = 1 := by
  rw [heckeConvT_def, heckeConvCoset_one, HeckeCosetModule.one_def]

/-- Integral root transvection `1 + c E_{i, j} ∈ GL_n(F)` for `i ≠ j` and `c ∈ 𝒪[F]`. -/
noncomputable def glTransv {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : 𝒪[F]) :
    Matrix.GeneralLinearGroup (Fin n) F :=
  TauCeti.transvectionUnit hij (c : F)

/-- Definitional expansion of `glTransv` via `TauCeti.transvectionUnit`. -/
theorem glTransv_def {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : 𝒪[F]) :
    glTransv F i j hij c = TauCeti.transvectionUnit hij (c : F) :=
  rfl

/-- Lowest-alcove affine root transvection `1 + c ϖ E_{n-1, 0} ∈ GL_n(F)` for `2 ≤ n` and
`c ∈ 𝒪[F]`. -/
noncomputable def glAffineRootTransv (ϖ : Fˣ) {n : ℕ} (hn : 2 ≤ n) (c : 𝒪[F]) :
    Matrix.GeneralLinearGroup (Fin n) F :=
  TauCeti.transvectionUnit
    (show (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega)
    ((c : F) * (ϖ : F))

@[simp]
theorem glTransv_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    glTransv F i j hij 0 = 1 := by
  unfold glTransv
  simp

theorem glTransv_add {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c₁ c₂ : 𝒪[F]) :
    glTransv F i j hij (c₁ + c₂) = glTransv F i j hij c₁ * glTransv F i j hij c₂ := by
  unfold glTransv
  rw [Subring.coe_add, TauCeti.transvectionUnit_add]

@[simp]
theorem glAffineRootTransv_zero (ϖ : Fˣ) {n : ℕ} (hn : 2 ≤ n) :
    glAffineRootTransv F ϖ hn 0 = 1 := by
  unfold glAffineRootTransv
  simp

theorem glAffineRootTransv_add (ϖ : Fˣ) {n : ℕ} (hn : 2 ≤ n) (c₁ c₂ : 𝒪[F]) :
    glAffineRootTransv F ϖ hn (c₁ + c₂) =
      glAffineRootTransv F ϖ hn c₁ * glAffineRootTransv F ϖ hn c₂ := by
  unfold glAffineRootTransv
  rw [Subring.coe_add, add_mul, TauCeti.transvectionUnit_add]

end HeckeConvOperators

section NormalizerAndConjugation

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem valuation_uniformizer_lt_one {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) :
    valuation F (ϖ : F) < 1 := by
  obtain ⟨ϖ₀, hϖ₀, hcoe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  rw [← hcoe]
  exact Valuation.integer.v_irreducible_lt_one hϖ₀

private theorem valuation_uniformizer_pos {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ) :
    0 < valuation F (ϖ : F) := by
  obtain ⟨ϖ₀, hϖ₀, hcoe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  rw [← hcoe]
  exact Valuation.integer.v_irreducible_pos hϖ₀

private theorem valuation_le_uniformizer_of_lt_one {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    {x : F} (hx : valuation F x < 1) :
    valuation F x ≤ valuation F (ϖ : F) := by
  obtain ⟨ϖ₀, hϖ₀, hcoe⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F ϖ).mp hϖ
  let x₀ : 𝒪[F] := ⟨x, (Valuation.mem_integer_iff (valuation F) x).mpr hx.le⟩
  have hmax : x₀ ∈ 𝓂[F] := (valuation F).mem_maximalIdeal_iff.mpr hx
  rw [hϖ₀.maximalIdeal_eq, Ideal.mem_span_singleton] at hmax
  obtain ⟨d, hd⟩ := hmax
  have hval : x = (ϖ : F) * (d : F) := by
    have hc := congrArg (Subtype.val : 𝒪[F] → F) hd
    simpa only [x₀, Subring.coe_mul, hcoe] using hc
  have hd_le : valuation F (d : F) ≤ 1 :=
    (Valuation.mem_integer_iff (valuation F) _).mp d.2
  rw [hval, map_mul]
  exact mul_le_of_le_one_right' hd_le

theorem heckeConv_monomialGL_apply_eq {K : Type*} [Field K] (ϖ : Kˣ) {n : ℕ}
    (w : ExtendedAffineWeyl n) :
    monomialGL ϖ w =
      TauCeti.diagGL (fun i ↦ ϖ ^ (w.coweight i)) * TauCeti.permutationGL w.perm :=
  rfl

private theorem omegaPerm_symm_val_eq {n : ℕ} [NeZero n] (k : Fin n) :
    ((omegaPerm n)⁻¹ k).val = if k.val + 1 = n then 0 else k.val + 1 := by
  change (omegaPermInv n k).val = _
  by_cases h : k.val + 1 = n
  · have hd : omegaPermInv n k = ⟨0, NeZero.pos n⟩ := by
      change (if h' : k.val + 1 = n then _ else _) = _
      simp only [h, ↓reduceDIte]
    rw [hd]
    simp [h]
  · have hd : omegaPermInv n k =
        ⟨k.val + 1, Nat.lt_of_le_of_ne (Nat.succ_le_of_lt k.isLt) h⟩ := by
      change (if h' : k.val + 1 = n then _ else _) = _
      simp only [h, ↓reduceDIte]
    rw [hd]
    simp [h]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem conj_omegaShift_entry (ϖ : Fˣ) {n : ℕ} [NeZero n]
    (u : Matrix.GeneralLinearGroup (Fin n) F) (i j : Fin n) :
    (monomialGL ϖ (omegaShift n) * u * (monomialGL ϖ (omegaShift n))⁻¹).1 i j =
      ((ϖ ^ ((omegaShift n).coweight i) : Fˣ) : F) *
        u.1 ((omegaPerm n)⁻¹ i) ((omegaPerm n)⁻¹ j) *
        (((ϖ ^ ((omegaShift n).coweight j))⁻¹ : Fˣ) : F) := by
  set d : Fin n → Fˣ := fun k ↦ ϖ ^ ((omegaShift n).coweight k)
  set γ : Equiv.Perm (Fin n) := omegaPerm n
  rw [heckeConv_monomialGL_apply_eq]
  change ((TauCeti.diagGL d * TauCeti.permutationGL γ) * u *
    (TauCeti.diagGL d * TauCeti.permutationGL γ)⁻¹).1 i j = _
  have hrew : (TauCeti.diagGL d * TauCeti.permutationGL γ) * u *
        (TauCeti.diagGL d * TauCeti.permutationGL γ)⁻¹ =
      TauCeti.diagGL d *
        ((TauCeti.permutationGL (k := F) γ⁻¹)⁻¹ * u * TauCeti.permutationGL γ⁻¹) *
        TauCeti.diagGL d⁻¹ := by
    rw [map_inv, map_inv]
    group
  rw [hrew, Units.val_mul, Units.val_mul (TauCeti.diagGL d)]
  simp only [TauCeti.diagGL_coe, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply]
  rfl

private theorem conj_omegaShift_entry_bounds {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    {n : ℕ} [NeZero n] {u : Matrix.GeneralLinearGroup (Fin n) F}
    (hu : u ∈ iwahoriSubgroup F n) (i j : Fin n) :
    valuation F ((monomialGL ϖ (omegaShift n) * u * (monomialGL ϖ (omegaShift n))⁻¹).1 i j) ≤ 1 ∧
      (j < i →
        valuation F
          ((monomialGL ϖ (omegaShift n) * u * (monomialGL ϖ (omegaShift n))⁻¹).1 i j) < 1) := by
  obtain ⟨huint, hulow⟩ := (mem_iwahoriSubgroup_iff_integral_and_valuation F u).mp hu
  have hu_le : ∀ a b : Fin n, valuation F (u.1 a b) ≤ 1 :=
    ((mem_integralGLSubgroup_iff_valuation F u).mp huint).1
  set γ : Equiv.Perm (Fin n) := omegaPerm n
  rw [conj_omegaShift_entry F ϖ u i j]
  have hd_val : ∀ k : Fin n,
      ((ϖ ^ ((omegaShift n).coweight k) : Fˣ) : F) = if k.val = n - 1 then (ϖ : F) else 1 := by
    intro k
    change ((ϖ ^ (if k.val = n - 1 then (1 : ℤ) else 0) : Fˣ) : F) = _
    split_ifs with hk
    · simp
    · simp
  have hdinv_val : ∀ k : Fin n,
      (((ϖ ^ ((omegaShift n).coweight k))⁻¹ : Fˣ) : F) =
        if k.val = n - 1 then ((ϖ⁻¹ : Fˣ) : F) else 1 := by
    intro k
    change (((ϖ ^ (if k.val = n - 1 then (1 : ℤ) else 0))⁻¹ : Fˣ) : F) = _
    split_ifs with hk
    · simp
    · simp
  rw [hd_val i, hdinv_val j]
  have hvπ_lt : valuation F (ϖ : F) < 1 := valuation_uniformizer_lt_one F hϖ
  have hvπ_ne : valuation F (ϖ : F) ≠ 0 := (valuation_uniformizer_pos F hϖ).ne'
  have hv_inv : valuation F ((ϖ⁻¹ : Fˣ) : F) = (valuation F (ϖ : F))⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
  have hi_lt : i.val < n := i.isLt
  have hj_lt : j.val < n := j.isLt
  by_cases hi : i.val = n - 1
  · by_cases hj : j.val = n - 1
    · simp only [hi, hj, ↓reduceIte, map_mul, hv_inv]
      have hcancel : valuation F (ϖ : F) * valuation F (u.1 (γ⁻¹ i) (γ⁻¹ j)) *
          (valuation F (ϖ : F))⁻¹ = valuation F (u.1 (γ⁻¹ i) (γ⁻¹ j)) := by
        rw [mul_comm (valuation F (ϖ : F)), mul_assoc, mul_inv_cancel₀ hvπ_ne, mul_one]
      rw [hcancel]
      refine ⟨hu_le _ _, fun hji ↦ ?_⟩
      have hjiv : j.val < i.val := hji
      omega
    · simp only [hi, hj, ↓reduceIte, mul_one, map_mul]
      have hprod_lt : valuation F (ϖ : F) * valuation F (u.1 (γ⁻¹ i) (γ⁻¹ j)) < 1 :=
        (mul_le_of_le_one_right' (hu_le _ _)).trans_lt hvπ_lt
      exact ⟨hprod_lt.le, fun _ ↦ hprod_lt⟩
  · by_cases hj : j.val = n - 1
    · simp only [hi, hj, ↓reduceIte, one_mul, map_mul, hv_inv]
      have hgi : (γ⁻¹ i).val = i.val + 1 := by
        rw [omegaPerm_symm_val_eq]
        have hne : i.val + 1 ≠ n := by omega
        simp [hne]
      have hgj : (γ⁻¹ j).val = 0 := by
        rw [omegaPerm_symm_val_eq]
        have heq : j.val + 1 = n := by omega
        simp [heq]
      have hlt_g : γ⁻¹ j < γ⁻¹ i := by
        rw [Fin.lt_def, hgi, hgj]
        omega
      have hul : valuation F (u.1 (γ⁻¹ i) (γ⁻¹ j)) ≤ valuation F (ϖ : F) :=
        valuation_le_uniformizer_of_lt_one F hϖ (hulow _ _ hlt_g)
      have hle1 : valuation F (u.1 (γ⁻¹ i) (γ⁻¹ j)) * (valuation F (ϖ : F))⁻¹ ≤ 1 := by
        calc
          valuation F (u.1 (γ⁻¹ i) (γ⁻¹ j)) * (valuation F (ϖ : F))⁻¹
            ≤ valuation F (ϖ : F) * (valuation F (ϖ : F))⁻¹ :=
              mul_le_mul_of_nonneg_right hul zero_le
          _ = 1 := mul_inv_cancel₀ hvπ_ne
      refine ⟨hle1, fun hji ↦ ?_⟩
      have hjiv : j.val < i.val := hji
      omega
    · simp only [hi, hj, ↓reduceIte, one_mul, mul_one]
      have hgi : (γ⁻¹ i).val = i.val + 1 := by
        rw [omegaPerm_symm_val_eq]
        have hne : i.val + 1 ≠ n := by omega
        simp [hne]
      have hgj : (γ⁻¹ j).val = j.val + 1 := by
        rw [omegaPerm_symm_val_eq]
        have hne : j.val + 1 ≠ n := by omega
        simp [hne]
      refine ⟨hu_le _ _, fun hji ↦ hulow _ _ ?_⟩
      rw [Fin.lt_def, hgi, hgj]
      have hjiv : j.val < i.val := hji
      omega

private theorem conj_inv_omegaShift_entry_bounds {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    {n : ℕ} [NeZero n] {u : Matrix.GeneralLinearGroup (Fin n) F}
    (hu : u ∈ iwahoriSubgroup F n) (i j : Fin n) :
    valuation F (((monomialGL ϖ (omegaShift n))⁻¹ * u * monomialGL ϖ (omegaShift n)).1 i j) ≤ 1 ∧
      (j < i →
        valuation F
          (((monomialGL ϖ (omegaShift n))⁻¹ * u * monomialGL ϖ (omegaShift n)).1 i j) < 1) := by
  obtain ⟨huint, hulow⟩ := (mem_iwahoriSubgroup_iff_integral_and_valuation F u).mp hu
  have hu_le : ∀ a b : Fin n, valuation F (u.1 a b) ≤ 1 :=
    ((mem_integralGLSubgroup_iff_valuation F u).mp huint).1
  set d : Fin n → Fˣ := fun k ↦ ϖ ^ ((omegaShift n).coweight k)
  set γ : Equiv.Perm (Fin n) := omegaPerm n
  have hentry :
      (((monomialGL ϖ (omegaShift n))⁻¹ * u * monomialGL ϖ (omegaShift n)).1 i j) =
        (((d (γ i))⁻¹ : Fˣ) : F) * u.1 (γ i) (γ j) * (d (γ j) : F) := by
    rw [heckeConv_monomialGL_apply_eq]
    change ((TauCeti.diagGL d * TauCeti.permutationGL γ)⁻¹ * u *
      (TauCeti.diagGL d * TauCeti.permutationGL γ)).1 i j = _
    have hrew : (TauCeti.diagGL d * TauCeti.permutationGL γ)⁻¹ * u *
          (TauCeti.diagGL d * TauCeti.permutationGL γ) =
        (TauCeti.permutationGL (k := F) γ)⁻¹ *
          (TauCeti.diagGL d⁻¹ * u * TauCeti.diagGL d) * TauCeti.permutationGL γ := by
      rw [map_inv]
      group
    rw [hrew, TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply]
    simp only [Units.val_mul, TauCeti.diagGL_coe, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rfl
  have hd_gamma : ∀ k : Fin n, (d (γ k) : F) = if k.val = 0 then (ϖ : F) else 1 := by
    intro k
    have hk_lt : k.val < n := k.isLt
    by_cases hk : k.val = 0
    · have hgk : (γ k).val = n - 1 := omegaPerm_apply_val_zero n hk
      change ((ϖ ^ (if (γ k).val = n - 1 then (1 : ℤ) else 0) : Fˣ) : F) = _
      simp [hk, hgk]
    · have hgk : (γ k).val = k.val - 1 := omegaPerm_apply_val_ne_zero n hk
      have hne : (γ k).val ≠ n - 1 := by omega
      change ((ϖ ^ (if (γ k).val = n - 1 then (1 : ℤ) else 0) : Fˣ) : F) = _
      simp [hk, hne]
  have hdinv_gamma : ∀ k : Fin n, (((d (γ k))⁻¹ : Fˣ) : F) =
      if k.val = 0 then ((ϖ⁻¹ : Fˣ) : F) else 1 := by
    intro k
    have h := congrArg Inv.inv (hd_gamma k)
    rw [← Units.val_inv_eq_inv_val] at h
    rw [h]
    split_ifs with hk
    · rw [Units.val_inv_eq_inv_val]
    · simp
  rw [hentry, hdinv_gamma i, hd_gamma j]
  have hvπ_lt : valuation F (ϖ : F) < 1 := valuation_uniformizer_lt_one F hϖ
  have hvπ_ne : valuation F (ϖ : F) ≠ 0 := (valuation_uniformizer_pos F hϖ).ne'
  have hv_inv : valuation F ((ϖ⁻¹ : Fˣ) : F) = (valuation F (ϖ : F))⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
  by_cases hi0 : i.val = 0
  · by_cases hj0 : j.val = 0
    · simp only [hi0, hj0, ↓reduceIte, map_mul, hv_inv]
      have hcancel : (valuation F (ϖ : F))⁻¹ * valuation F (u.1 (γ i) (γ j)) *
          valuation F (ϖ : F) = valuation F (u.1 (γ i) (γ j)) := by
        rw [mul_comm _ (valuation F (ϖ : F)), ← mul_assoc, mul_inv_cancel₀ hvπ_ne, one_mul]
      rw [hcancel]
      refine ⟨hu_le _ _, fun hji ↦ ?_⟩
      have hjiv : j.val < i.val := hji
      omega
    · simp only [hi0, hj0, ↓reduceIte, mul_one, map_mul, hv_inv]
      have hgi : (γ i).val = n - 1 := omegaPerm_apply_val_zero n hi0
      have hgj : (γ j).val = j.val - 1 := omegaPerm_apply_val_ne_zero n hj0
      have hj_lt : j.val < n := j.isLt
      have hlt_g : γ j < γ i := by
        rw [Fin.lt_def, hgi, hgj]
        omega
      have hul : valuation F (u.1 (γ i) (γ j)) ≤ valuation F (ϖ : F) :=
        valuation_le_uniformizer_of_lt_one F hϖ (hulow _ _ hlt_g)
      have hle1 : (valuation F (ϖ : F))⁻¹ * valuation F (u.1 (γ i) (γ j)) ≤ 1 := by
        calc
          (valuation F (ϖ : F))⁻¹ * valuation F (u.1 (γ i) (γ j))
            ≤ (valuation F (ϖ : F))⁻¹ * valuation F (ϖ : F) :=
              mul_le_mul_of_nonneg_left hul zero_le
          _ = 1 := inv_mul_cancel₀ hvπ_ne
      refine ⟨hle1, fun hji ↦ ?_⟩
      have hjiv : j.val < i.val := hji
      omega
  · by_cases hj0 : j.val = 0
    · simp only [hi0, hj0, ↓reduceIte, one_mul, map_mul]
      have hprod_lt : valuation F (u.1 (γ i) (γ j)) * valuation F (ϖ : F) < 1 :=
        (mul_le_of_le_one_left' (hu_le _ _)).trans_lt hvπ_lt
      exact ⟨hprod_lt.le, fun _ ↦ hprod_lt⟩
    · simp only [hi0, hj0, ↓reduceIte, one_mul, mul_one]
      have hgi : (γ i).val = i.val - 1 := omegaPerm_apply_val_ne_zero n hi0
      have hgj : (γ j).val = j.val - 1 := omegaPerm_apply_val_ne_zero n hj0
      refine ⟨hu_le _ _, fun hji ↦ hulow _ _ ?_⟩
      rw [Fin.lt_def, hgi, hgj]
      have hjiv : j.val < i.val := hji
      omega

/-- For any uniformizer `ϖ` of `F` and `n ≥ 1`, `monomialGL ϖ (omegaShift n)` normalizes the
Iwahori subgroup `iwahoriSubgroup F n`. -/
theorem heckeConv_monomialGL_omegaShift_mem_normalizer {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer F ϖ) (n : ℕ) [NeZero n] :
    monomialGL ϖ (omegaShift n) ∈
      Subgroup.normalizer (iwahoriSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) F)) := by
  set Ω := monomialGL ϖ (omegaShift n)
  have hfwd : ∀ u ∈ iwahoriSubgroup F n, Ω * u * Ω⁻¹ ∈ iwahoriSubgroup F n := by
    intro u hu
    rw [mem_iwahoriSubgroup_iff_integral_and_valuation, mem_integralGLSubgroup_iff_valuation]
    have huinv : u⁻¹ ∈ iwahoriSubgroup F n := (iwahoriSubgroup F n).inv_mem hu
    have hinv_eq : (Ω * u * Ω⁻¹)⁻¹ = Ω * u⁻¹ * Ω⁻¹ := by group
    refine ⟨⟨fun i j ↦ (conj_omegaShift_entry_bounds F hϖ hu i j).1, fun i j ↦ ?_⟩,
      fun i j hji ↦ (conj_omegaShift_entry_bounds F hϖ hu i j).2 hji⟩
    rw [hinv_eq]
    exact (conj_omegaShift_entry_bounds F hϖ huinv i j).1
  have hbwd : ∀ v ∈ iwahoriSubgroup F n, Ω⁻¹ * v * Ω ∈ iwahoriSubgroup F n := by
    intro v hv
    rw [mem_iwahoriSubgroup_iff_integral_and_valuation, mem_integralGLSubgroup_iff_valuation]
    have hvinv : v⁻¹ ∈ iwahoriSubgroup F n := (iwahoriSubgroup F n).inv_mem hv
    have hinv_eq : (Ω⁻¹ * v * Ω)⁻¹ = Ω⁻¹ * v⁻¹ * Ω := by group
    refine ⟨⟨fun i j ↦ (conj_inv_omegaShift_entry_bounds F hϖ hv i j).1, fun i j ↦ ?_⟩,
      fun i j hji ↦ (conj_inv_omegaShift_entry_bounds F hϖ hv i j).2 hji⟩
    rw [hinv_eq]
    exact (conj_inv_omegaShift_entry_bounds F hϖ hvinv i j).1
  rw [Subgroup.mem_normalizer_iff]
  intro u
  refine ⟨hfwd u, fun hconj ↦ ?_⟩
  have h := hbwd (Ω * u * Ω⁻¹) hconj
  have hcancel : Ω⁻¹ * (Ω * u * Ω⁻¹) * Ω = u := by group
  rwa [hcancel] at h

/-- Left convolution by any integer power of the length-zero element `omegaShift n`:
`T_{ω^r w} = T_{ω^r} * T_w`. -/
theorem heckeConvT_omegaShift_zpow_mul {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] {n : ℕ} [NeZero n] (r : ℤ) (w : ExtendedAffineWeyl n) :
    heckeConvT F ϖ R (omegaShift n ^ r * w) =
      heckeConvT F ϖ R (omegaShift n ^ r) * heckeConvT F ϖ R w := by
  set x : (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F)) :=
    ⟨monomialGL ϖ (omegaShift n ^ r), Submonoid.mem_top _⟩
  set y : (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F)) :=
    ⟨monomialGL ϖ w, Submonoid.mem_top _⟩
  have hnorm : (x : Matrix.GeneralLinearGroup (Fin n) F) ∈
      Subgroup.normalizer (iwahoriSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) F)) := by
    change monomialGL ϖ (omegaShift n ^ r) ∈ _
    rw [map_zpow]
    exact Subgroup.zpow_mem _ (heckeConv_monomialGL_omegaShift_mem_normalizer F hϖ n) r
  have hprod : x * y = ⟨monomialGL ϖ (omegaShift n ^ r * w), Submonoid.mem_top _⟩ :=
    Subtype.ext (map_mul (monomialGL ϖ) _ _).symm
  unfold heckeConvT heckeConvCoset
  rw [← hprod]
  exact (HeckeCosetModule.single_mul_single_of_mem_normalizer (x := x) (y := y) R hnorm).symm

/-- Right convolution by any integer power of `omegaShift n`: `T_{w ω^r} = T_w * T_{ω^r}`. -/
theorem heckeConvT_mul_omegaShift_zpow {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] {n : ℕ} [NeZero n] (w : ExtendedAffineWeyl n) (r : ℤ) :
    heckeConvT F ϖ R (w * omegaShift n ^ r) =
      heckeConvT F ϖ R w * heckeConvT F ϖ R (omegaShift n ^ r) := by
  set x : (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F)) :=
    ⟨monomialGL ϖ w, Submonoid.mem_top _⟩
  set y : (⊤ : Submonoid (Matrix.GeneralLinearGroup (Fin n) F)) :=
    ⟨monomialGL ϖ (omegaShift n ^ r), Submonoid.mem_top _⟩
  have hnorm : (y : Matrix.GeneralLinearGroup (Fin n) F) ∈
      Subgroup.normalizer (iwahoriSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) F)) := by
    change monomialGL ϖ (omegaShift n ^ r) ∈ _
    rw [map_zpow]
    exact Subgroup.zpow_mem _ (heckeConv_monomialGL_omegaShift_mem_normalizer F hϖ n) r
  have hprod : x * y = ⟨monomialGL ϖ (w * omegaShift n ^ r), Submonoid.mem_top _⟩ :=
    Subtype.ext (map_mul (monomialGL ϖ) _ _).symm
  unfold heckeConvT heckeConvCoset
  rw [← hprod]
  exact (HeckeCosetModule.single_mul_single_of_mem_normalizer_right (x := x) (y := y) R hnorm).symm

/-- Left convolution by natural powers of `omegaShift n`: `T_{ω^r w} = T_{ω^r} * T_w`. -/
theorem heckeConvT_omegaShift_mul {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] {n : ℕ} [NeZero n] (r : ℕ) (w : ExtendedAffineWeyl n) :
    heckeConvT F ϖ R (omegaShift n ^ r * w) =
      heckeConvT F ϖ R (omegaShift n ^ r) * heckeConvT F ϖ R w := by
  simpa only [zpow_natCast] using heckeConvT_omegaShift_zpow_mul F hϖ R (r : ℤ) w

/-- Right convolution by natural powers of `omegaShift n`: `T_{w ω^r} = T_w * T_{ω^r}`. -/
theorem heckeConvT_mul_omegaShift {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] {n : ℕ} [NeZero n] (w : ExtendedAffineWeyl n) (r : ℕ) :
    heckeConvT F ϖ R (w * omegaShift n ^ r) =
      heckeConvT F ϖ R w * heckeConvT F ϖ R (omegaShift n ^ r) := by
  simpa only [zpow_natCast] using heckeConvT_mul_omegaShift_zpow F hϖ R w (r : ℤ)

/-- Conjugation by `omegaShift n` in `ExtendedAffineWeyl n` carries `simpleFiniteRefl 0` to
`affineRefl n hn` for every `2 ≤ n`. -/
theorem heckeConv_affineRefl_eq_omegaShift_conj (n : ℕ) (hn : 2 ≤ n) :
    let _ : NeZero n := ⟨by omega⟩
    affineRefl n hn =
      omegaShift n *
        simpleFiniteRefl ⟨0, by omega⟩ (Nat.lt_of_lt_of_le Nat.one_lt_two hn) *
        (omegaShift n)⁻¹ := by
  let _ : NeZero n := ⟨by omega⟩
  set z0 : Fin n := ⟨0, by omega⟩
  set z1 : Fin n := ⟨1, by omega⟩
  set zn : Fin n := ⟨n - 1, by omega⟩
  apply ExtendedAffineWeyl.ext
  · funext k
    simp only [ExtendedAffineWeyl.mul_coweight, ExtendedAffineWeyl.inv_coweight,
      Pi.add_apply, Pi.neg_apply, coweightPermAct_apply, inv_inv]
    change (if k.val = 0 then (-1 : ℤ) else if k.val = n - 1 then 1 else 0) =
      (if k.val = n - 1 then (1 : ℤ) else 0) + 0 +
        -(if (omegaPerm n ((omegaPerm n * Equiv.swap z0 z1)⁻¹ k)).val = n - 1 then 1 else 0)
    have hperm_eval :
        omegaPerm n ((omegaPerm n * Equiv.swap z0 z1)⁻¹ k) =
          omegaPerm n (Equiv.swap z0 z1 ((omegaPerm n)⁻¹ k)) := by
      rw [mul_inv_rev, Equiv.swap_inv]
      rfl
    rw [hperm_eval]
    have hk_lt : k.val < n := k.isLt
    by_cases hk0 : k.val = 0
    · have hinv0 : (omegaPerm n)⁻¹ k = z1 := by
        apply Fin.ext
        rw [omegaPerm_symm_val_eq, hk0]
        change (if (0 : ℕ) + 1 = n then 0 else 0 + 1) = 1
        have hne : (0 : ℕ) + 1 ≠ n := by omega
        simp [hne]
      rw [hinv0, Equiv.swap_apply_right]
      have hgz0 : (omegaPerm n z0).val = n - 1 := omegaPerm_apply_val_zero n rfl
      have h0ne : (0 : ℕ) ≠ n - 1 := by omega
      simp [hk0, hgz0, h0ne]
    · by_cases hkn : k.val = n - 1
      · have hinvn : (omegaPerm n)⁻¹ k = z0 := by
          apply Fin.ext
          rw [omegaPerm_symm_val_eq, hkn]
          change (if (n - 1) + 1 = n then 0 else (n - 1) + 1) = 0
          have heq : (n - 1) + 1 = n := by omega
          simp [heq]
        rw [hinvn, Equiv.swap_apply_left]
        have hgz1 : (omegaPerm n z1).val = 0 :=
          omegaPerm_apply_val_ne_zero n Nat.one_ne_zero
        have h0ne : (0 : ℕ) ≠ n - 1 := by omega
        have hne0 : n - 1 ≠ 0 := by omega
        simp [hkn, hgz1, h0ne, hne0]
      · have hinvk_val : ((omegaPerm n)⁻¹ k).val = k.val + 1 := by
          rw [omegaPerm_symm_val_eq]
          have hne : k.val + 1 ≠ n := by omega
          simp [hne]
        have hnez0 : (omegaPerm n)⁻¹ k ≠ z0 := by
          intro h
          have hv := congrArg Fin.val h
          rw [hinvk_val] at hv
          dsimp [z0] at hv
          omega
        have hnez1 : (omegaPerm n)⁻¹ k ≠ z1 := by
          intro h
          have hv := congrArg Fin.val h
          rw [hinvk_val] at hv
          dsimp [z1] at hv
          omega
        have happ : omegaPerm n ((omegaPerm n)⁻¹ k) = k := (omegaPerm n).apply_symm_apply k
        rw [Equiv.swap_apply_of_ne_of_ne hnez0 hnez1, happ]
        simp [hk0, hkn]
  · ext k
    change (Equiv.swap z0 zn k).val =
      (omegaPerm n (Equiv.swap z0 z1 ((omegaPerm n)⁻¹ k))).val
    have hk_lt : k.val < n := k.isLt
    by_cases hk0 : k = z0
    · subst hk0
      rw [Equiv.swap_apply_left]
      have hinv0 : (omegaPerm n)⁻¹ z0 = z1 := by
        apply Fin.ext
        rw [omegaPerm_symm_val_eq]
        change (if (0 : ℕ) + 1 = n then 0 else 0 + 1) = 1
        have hne : (0 : ℕ) + 1 ≠ n := by omega
        simp [hne]
      rw [hinv0, Equiv.swap_apply_right]
      exact (omegaPerm_apply_val_zero n rfl).symm
    · by_cases hkn : k = zn
      · subst hkn
        rw [Equiv.swap_apply_right]
        have hinvn : (omegaPerm n)⁻¹ zn = z0 := by
          apply Fin.ext
          rw [omegaPerm_symm_val_eq]
          change (if (n - 1) + 1 = n then 0 else (n - 1) + 1) = 0
          have heq : (n - 1) + 1 = n := by omega
          simp [heq]
        rw [hinvn, Equiv.swap_apply_left]
        exact (omegaPerm_apply_val_ne_zero n (k := z1) Nat.one_ne_zero).symm
      · rw [Equiv.swap_apply_of_ne_of_ne hk0 hkn]
        have hk0v : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have hknv : k.val ≠ n - 1 := fun h ↦ hkn (Fin.ext h)
        have hinvk_val : ((omegaPerm n)⁻¹ k).val = k.val + 1 := by
          rw [omegaPerm_symm_val_eq]
          have hne : k.val + 1 ≠ n := by omega
          simp [hne]
        have hnez0 : (omegaPerm n)⁻¹ k ≠ z0 := by
          intro h
          have hv := congrArg Fin.val h
          rw [hinvk_val] at hv
          dsimp [z0] at hv
          omega
        have hnez1 : (omegaPerm n)⁻¹ k ≠ z1 := by
          intro h
          have hv := congrArg Fin.val h
          rw [hinvk_val] at hv
          dsimp [z1] at hv
          omega
        have happ : omegaPerm n ((omegaPerm n)⁻¹ k) = k := (omegaPerm n).apply_symm_apply k
        rw [Equiv.swap_apply_of_ne_of_ne hnez0 hnez1, happ]

/-- In `IwahoriConvHecke F n R`, `T_{s_{\mathrm{aff}}}` is conjugate to `T_{s_0}` by `T_{ω_n}`. -/
theorem heckeConvT_affineRefl_eq_conj {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer F ϖ)
    (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    let _ : NeZero n := ⟨by omega⟩
    heckeConvT F ϖ R (affineRefl n hn) =
      heckeConvT F ϖ R (omegaShift n) *
        heckeConvT F ϖ R (simpleFiniteRefl ⟨0, by omega⟩ (Nat.lt_of_lt_of_le Nat.one_lt_two hn)) *
        heckeConvT F ϖ R (omegaShift n)⁻¹ := by
  let _ : NeZero n := ⟨by omega⟩
  rw [heckeConv_affineRefl_eq_omegaShift_conj n hn]
  have h1 := heckeConvT_mul_omegaShift_zpow F hϖ R
    (omegaShift n * simpleFiniteRefl ⟨0, by omega⟩ (Nat.lt_of_lt_of_le Nat.one_lt_two hn)) (-1)
  have h2 := heckeConvT_omegaShift_zpow_mul F hϖ R 1
    (simpleFiniteRefl ⟨0, by omega⟩ (Nat.lt_of_lt_of_le Nat.one_lt_two hn))
  simp only [zpow_neg_one, zpow_one] at h1 h2
  rw [h1, h2]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem heckeConv_omegaShift_conj_glTransv_zero (ϖ : Fˣ) {n : ℕ} (hn : 2 ≤ n) (c : 𝒪[F]) :
    let _ : NeZero n := ⟨by omega⟩
    monomialGL ϖ (omegaShift n) *
        glTransv F ⟨0, by omega⟩ ⟨1, by omega⟩
          (Fin.ne_of_lt (show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ from Nat.zero_lt_one)) c *
        (monomialGL ϖ (omegaShift n))⁻¹ =
      glAffineRootTransv F ϖ hn c := by
  let _ : NeZero n := ⟨by omega⟩
  apply Units.ext
  ext a b
  rw [conj_omegaShift_entry F ϖ _ a b]
  unfold glTransv glAffineRootTransv
  rw [TauCeti.coe_transvectionUnit_eq_one_add_single,
    TauCeti.coe_transvectionUnit_eq_one_add_single]
  by_cases hab : a = b
  · subst hab
    have hneq_L : ¬ ((⟨0, by omega⟩ : Fin n) = (omegaPerm n)⁻¹ a ∧
        (⟨1, by omega⟩ : Fin n) = (omegaPerm n)⁻¹ a) := by
      rintro ⟨h1, h2⟩
      have hv := congrArg Fin.val (h1.trans h2.symm)
      dsimp at hv
      omega
    have hneq_R : ¬ ((⟨n - 1, by omega⟩ : Fin n) = a ∧ (⟨0, by omega⟩ : Fin n) = a) := by
      rintro ⟨h1, h2⟩
      have hv := congrArg Fin.val (h1.trans h2.symm)
      dsimp at hv
      omega
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply, hneq_L, hneq_R,
      ↓reduceIte, add_zero, mul_one]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  · have hgab : (omegaPerm n)⁻¹ a ≠ (omegaPerm n)⁻¹ b := (omegaPerm n)⁻¹.injective.ne hab
    simp only [Matrix.add_apply, Matrix.one_apply_ne hab, Matrix.one_apply_ne hgab, zero_add,
      Matrix.single_apply]
    have ha_iff : (⟨0, by omega⟩ : Fin n) = (omegaPerm n)⁻¹ a ↔
        (⟨n - 1, by omega⟩ : Fin n) = a := by
      constructor
      · intro h
        have h' := congrArg (omegaPerm n) h
        have happ : omegaPerm n ((omegaPerm n)⁻¹ a) = a := (omegaPerm n).apply_symm_apply a
        rw [happ] at h'
        have hv : (omegaPerm n ⟨0, by omega⟩).val = n - 1 := omegaPerm_apply_val_zero n rfl
        exact (Fin.ext hv).symm.trans h'
      · rintro rfl
        apply Fin.ext
        rw [omegaPerm_symm_val_eq]
        change 0 = if (n - 1) + 1 = n then 0 else (n - 1) + 1
        have heq : (n - 1) + 1 = n := by omega
        simp [heq]
    have hb_iff : (⟨1, by omega⟩ : Fin n) = (omegaPerm n)⁻¹ b ↔
        (⟨0, by omega⟩ : Fin n) = b := by
      constructor
      · intro h
        have h' := congrArg (omegaPerm n) h
        have happ : omegaPerm n ((omegaPerm n)⁻¹ b) = b := (omegaPerm n).apply_symm_apply b
        rw [happ] at h'
        have h1ne : (⟨1, by omega⟩ : Fin n).val ≠ 0 := Nat.one_ne_zero
        have hv : (omegaPerm n ⟨1, by omega⟩).val = 0 := omegaPerm_apply_val_ne_zero n h1ne
        exact (Fin.ext hv).symm.trans h'
      · rintro rfl
        apply Fin.ext
        rw [omegaPerm_symm_val_eq]
        change 1 = if (0 : ℕ) + 1 = n then 0 else 0 + 1
        have hne : (0 : ℕ) + 1 ≠ n := by omega
        simp [hne]
    split_ifs with hL hR hR
    · have ha_val : a.val = n - 1 := congrArg Fin.val hR.1.symm
      have hb_ne : b.val ≠ n - 1 := by
        have hb0 : b.val = 0 := congrArg Fin.val hR.2.symm
        omega
      have hd_a : ((ϖ ^ ((omegaShift n).coweight a) : Fˣ) : F) = (ϖ : F) := by
        change ((ϖ ^ (if a.val = n - 1 then (1 : ℤ) else 0) : Fˣ) : F) = _
        simp [ha_val]
      have hdinv_b : (((ϖ ^ ((omegaShift n).coweight b))⁻¹ : Fˣ) : F) = 1 := by
        change (((ϖ ^ (if b.val = n - 1 then (1 : ℤ) else 0))⁻¹ : Fˣ) : F) = _
        simp [hb_ne]
      rw [hd_a, hdinv_b]
      ring
    · exact absurd ⟨ha_iff.mp hL.1, hb_iff.mp hL.2⟩ hR
    · exact absurd ⟨ha_iff.mpr hR.1, hb_iff.mpr hR.2⟩ hL
    · ring

end NormalizerAndConjugation

end PadicGroups
