/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter
public import TauCeti.Analysis.SpecialFunctions.Complex.CpowCharacter
public import TauCeti.NumberTheory.NumberField.Global.Places.Connected
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.Algebra.Group.Units

/-!
# Modulated Locally Compact Abelian Groups and Quasi-Characters

This module develops the general framework of modulated locally compact abelian groups
$(G, \lvert \cdot \rvert_G)$ and their quasi-character spaces
$\Omega(G) = (G \to_{t*} \mathbb{C}^\times)$, specializing to $\mathbb{R}_{>0}$-modulated groups
and the unit groups of archimedean local fields $\mathbb{R}^\times$, $\mathbb{C}^\times$, and
$F_v^\times$ for an infinite place $v$ of a number field $F$.

## Main definitions

* `NumberField.IdelicZeta.QuasiCharacter`: continuous homomorphisms $G \to_{t*} \mathbb{C}^\times$.
* `NumberField.IdelicZeta.ModulatedGroup`: a Hausdorff, locally compact abelian group with a
  nontrivial continuous proper module homomorphism $G \to_{t*} \mathbb{R}_{>0}$.
* `NumberField.IdelicZeta.RealModulatedGroup`: an $\mathbb{R}_{>0}$-modulated group equipped with
  a continuous homomorphic section $\tau : \mathbb{R}_{>0} \to_{t*} G$ of its module.
* `NumberField.IdelicZeta.ModulatedGroup.normOneSubgroup`, `ModulatedGroup.normCpow`,
  `ModulatedGroup.dualQuasiChar`: the compact norm-one kernel $G^1$, complex norm-power
  characters $\lvert \cdot \rvert_G^s$, and dual quasi-character
  $\hat{c}(g) = \lvert g \rvert_G c(g)^{-1}$.
* `NumberField.IdelicZeta.RealModulatedGroup.kerProdEquiv`, `RealModulatedGroup.componentChar`,
  `RealModulatedGroup.componentExponent`, `RealModulatedGroup.IsPositiveHalfPlane`:
  the splitting $G \simeq_{t*} G^1 \times \mathbb{R}_{>0}$, connected-component parametrization
  $\Omega(G)(\omega) = \{ \omega \lvert \cdot \rvert_G^s : s \in \mathbb{C} \}$, and the
  positive half-plane $\Omega(G)_{>0}$.
* `NumberField.IdelicZeta.realModulatedGroupReal`, `realModulatedGroupComplex`,
  `realModulatedGroupInfinitePlace`: canonical $\mathbb{R}_{>0}$-modulated group structures on
  $\mathbb{R}^\times$, $\mathbb{C}^\times$, and $F_v^\times$.
* `NumberField.IdelicZeta.complexPlaceChar`, `realEvenPoleChar`, `realOddPoleChar`,
  `complexPoleChar`: archimedean component characters and pole quasi-characters.

## Main results

* `NumberField.IdelicZeta.ModulatedGroup.isCompact_normOneSubgroup`: the norm-one kernel $G^1$ is
  compact.
* `NumberField.IdelicZeta.RealModulatedGroup.existsUnique_componentChar`: every quasi-character
  $c \in \Omega(G)$ factors uniquely as $\omega \lvert \cdot \rvert_G^s$ with
  $\omega \in \widehat{G^1}$ and $s \in \mathbb{C}$.
* `NumberField.IdelicZeta.coe_realEvenPoleChar_apply`, `coe_realOddPoleChar_apply`,
  `coe_complexPoleChar_apply_of_nonneg`, `coe_complexPoleChar_apply_of_nonpos`: explicit formulas
  for the archimedean pole quasi-characters and their duals.
-/

public section
noncomputable section

open Complex Topology NumberField
open scoped NNReal

namespace NumberField.IdelicZeta

/-! ### Quasi-characters and Modulated LCA Groups -/

/-- A continuous quasi-character of a topological monoid `G`: a continuous homomorphism
`G →ₜ* ℂˣ`. -/
abbrev QuasiCharacter (G : Type*) [Monoid G] [TopologicalSpace G] := G →ₜ* ℂˣ

/-- A modulated locally compact abelian group: a Hausdorff, locally compact abelian group `G`
equipped with a nontrivial continuous proper homomorphism `norm : G →ₜ* ℝ≥0ˣ`. -/
structure ModulatedGroup (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] where
  /-- The module homomorphism `|·|_G : G →ₜ* ℝ>0`. -/
  norm : G →ₜ* ℝ≥0ˣ
  /-- The module homomorphism is proper (preimages of compact sets are compact). -/
  isProperMap_norm : IsProperMap norm
  /-- The module homomorphism is nontrivial. -/
  norm_ne_one : ∃ g : G, norm g ≠ 1

/-- An `ℝ>0`-modulated locally compact abelian group: a modulated group whose module admits a
continuous homomorphic section `sectionHom : ℝ≥0ˣ →ₜ* G`. -/
structure RealModulatedGroup (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] extends ModulatedGroup G where
  /-- Continuous homomorphic section `τ : ℝ>0 →ₜ* G` of the module. -/
  sectionHom : ℝ≥0ˣ →ₜ* G
  /-- The section is a right inverse to the module. -/
  norm_sectionHom : ∀ t : ℝ≥0ˣ, norm (sectionHom t) = t

namespace ModulatedGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] (M : ModulatedGroup G)

/-- The norm-one kernel `G¹ = ker(|·|_G)` of a modulated group. -/
def normOneSubgroup : Subgroup G := M.norm.toMonoidHom.ker

/-- Membership in `G¹` is equivalent to having module `1`. -/
@[simp]
theorem mem_normOneSubgroup_iff {g : G} : g ∈ M.normOneSubgroup ↔ M.norm g = 1 :=
  Iff.rfl

/-- The norm-one kernel `G¹` is compact, since the module is proper and `{1} ⊆ ℝ>0` is compact. -/
theorem isCompact_normOneSubgroup : IsCompact (M.normOneSubgroup : Set G) := by
  have hpre : (M.normOneSubgroup : Set G) = M.norm ⁻¹' {1} := rfl
  rw [hpre]
  exact M.isProperMap_norm.isCompact_preimage isCompact_singleton

/-- The norm-one subgroup `G¹` is a compact topological space. -/
instance : CompactSpace M.normOneSubgroup :=
  isCompact_iff_compactSpace.mp M.isCompact_normOneSubgroup

/-- The norm-power quasi-character `g ↦ |g|_G ^ s` for `s : ℂ`. -/
def normCpow (s : ℂ) : QuasiCharacter G :=
  M.norm.toMonoidHom.cpowCharacter M.norm.continuous s

/-- Evaluating `M.normCpow s` at `g` gives `(|g|_G : ℂ) ^ s`. -/
@[simp]
theorem coe_normCpow_apply (s : ℂ) (g : G) :
    (M.normCpow s g : ℂ) = (((M.norm g : ℝ≥0) : ℝ) : ℂ) ^ s :=
  MonoidHom.coe_cpowCharacter_apply M.norm.toMonoidHom M.norm.continuous s g

/-- The norm-power quasi-character at `s = 0` is trivial. -/
@[simp]
theorem normCpow_zero : M.normCpow 0 = 1 :=
  MonoidHom.cpowCharacter_zero _ _

/-- Adding exponents multiplies norm-power quasi-characters. -/
@[simp]
theorem normCpow_add (s t : ℂ) : M.normCpow (s + t) = M.normCpow s * M.normCpow t :=
  MonoidHom.cpowCharacter_add _ _ s t

/-- Negating the exponent inverts the norm-power quasi-character. -/
@[simp]
theorem normCpow_neg (s : ℂ) : M.normCpow (-s) = (M.normCpow s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← M.normCpow_add, neg_add_cancel, M.normCpow_zero]

/-- The norm-power quasi-character is trivial on `G¹`. -/
theorem normCpow_apply_of_mem_normOneSubgroup (s : ℂ) {g : G} (hg : g ∈ M.normOneSubgroup) :
    M.normCpow s g = 1 := by
  apply Units.ext
  rw [coe_normCpow_apply, M.mem_normOneSubgroup_iff.mp hg]
  simp

/-- The absolute value of `M.normCpow s g` is `|g|_G ^ re s`. -/
theorem norm_coe_normCpow_apply (s : ℂ) (g : G) :
    ‖(M.normCpow s g : ℂ)‖ = ((M.norm g : ℝ≥0) : ℝ) ^ s.re :=
  MonoidHom.norm_coe_cpowCharacter_apply _ _ s g

/-- The dual quasi-character `ĉ(g) = |g|_G · c(g)⁻¹` of `c ∈ Ω(G)`. -/
def dualQuasiChar (c : QuasiCharacter G) : QuasiCharacter G :=
  M.normCpow 1 * c⁻¹

/-- Evaluating the dual quasi-character `ĉ` at `g` gives `|g|_G · c(g)⁻¹`. -/
@[simp]
theorem coe_dualQuasiChar_apply (c : QuasiCharacter G) (g : G) :
    (M.dualQuasiChar c g : ℂ) = (((M.norm g : ℝ≥0) : ℝ) : ℂ) * (c g : ℂ)⁻¹ := by
  have hinv : c⁻¹ g = (c g)⁻¹ := rfl
  rw [dualQuasiChar, ContinuousMonoidHom.mul_apply, Units.val_mul, coe_normCpow_apply,
    Complex.cpow_one, hinv, Units.val_inv_eq_inv_val]

/-- Taking the dual quasi-character is an involution. -/
@[simp]
theorem dualQuasiChar_dualQuasiChar (c : QuasiCharacter G) :
    M.dualQuasiChar (M.dualQuasiChar c) = c := by
  ext g
  simp only [coe_dualQuasiChar_apply, mul_inv_rev, inv_inv]
  have hne : (((M.norm g : ℝ≥0) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (M.norm g).ne_zero
  field_simp [hne]

/-- The dual of `c * |·|_G^s` is `c⁻¹ * |·|_G^(1 - s)`. -/
theorem dualQuasiChar_mul_normCpow (c : QuasiCharacter G) (s : ℂ) :
    M.dualQuasiChar (c * M.normCpow s) = c⁻¹ * M.normCpow (1 - s) := by
  rw [dualQuasiChar, mul_inv, sub_eq_add_neg, M.normCpow_add, M.normCpow_neg]
  ac_rfl

end ModulatedGroup

/-! ### Unitary Values on Compact Groups -/

/-- Every continuous quasi-character of a compact topological group takes values on the unit circle.
Indeed, the image of a compact group under `‖ω(·)‖` is a compact multiplicative subgroup of `ℝ>0`,
hence `{1}`. -/
theorem norm_coe_apply_eq_one_of_compact {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] (ω : QuasiCharacter K) (k : K) : ‖(ω k : ℂ)‖ = 1 := by
  by_contra hne
  have hpos : 0 < ‖(ω k : ℂ)‖ := norm_pos_iff.mpr (ω k).ne_zero
  have hbdd : BddAbove (Set.range fun x : K ↦ ‖(ω x : ℂ)‖) :=
    (isCompact_range (continuous_norm.comp (Units.continuous_val.comp ω.continuous))).bddAbove
  obtain ⟨B, hB⟩ := hbdd
  have hpow : ∀ n : ℤ, ‖(ω k : ℂ)‖ ^ n ≤ B := fun n ↦ by
    have hmem : ‖(ω (k ^ n) : ℂ)‖ ∈ Set.range fun x : K ↦ ‖(ω x : ℂ)‖ := ⟨k ^ n, rfl⟩
    have hle := hB hmem
    rwa [map_zpow, Units.val_zpow_eq_zpow_val, norm_zpow] at hle
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hinv : 1 < ‖(ω k : ℂ)‖⁻¹ := one_lt_inv₀ hpos |>.mpr hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (max B 0 / (‖(ω k : ℂ)‖⁻¹ - 1))
    have h1 : B < (‖(ω k : ℂ)‖⁻¹) ^ n := by
      have hge : 1 + (n : ℝ) * (‖(ω k : ℂ)‖⁻¹ - 1) ≤ (‖(ω k : ℂ)‖⁻¹) ^ n := by
        have hle2 : (-2 : ℝ) ≤ ‖(ω k : ℂ)‖⁻¹ - 1 := by linarith
        simpa [add_sub_cancel] using one_add_mul_le_pow hle2 n
      have hmul : max B 0 < (n : ℝ) * (‖(ω k : ℂ)‖⁻¹ - 1) :=
        (div_lt_iff₀ (sub_pos.mpr hinv)).mp hn
      linarith [le_max_left B 0]
    have h2 : (‖(ω k : ℂ)‖⁻¹) ^ n ≤ B := by
      simpa [zpow_neg, zpow_natCast, inv_pow] using hpow (-(n : ℤ))
    linarith
  · obtain ⟨n, hn⟩ := exists_nat_gt (max B 0 / (‖(ω k : ℂ)‖ - 1))
    have h1 : B < ‖(ω k : ℂ)‖ ^ n := by
      have hge : 1 + (n : ℝ) * (‖(ω k : ℂ)‖ - 1) ≤ ‖(ω k : ℂ)‖ ^ n := by
        have hle2 : (-2 : ℝ) ≤ ‖(ω k : ℂ)‖ - 1 := by linarith
        simpa [add_sub_cancel] using one_add_mul_le_pow hle2 n
      have hmul : max B 0 < (n : ℝ) * (‖(ω k : ℂ)‖ - 1) :=
        (div_lt_iff₀ (sub_pos.mpr hgt)).mp hn
      linarith [le_max_left B 0]
    have h2 : ‖(ω k : ℂ)‖ ^ n ≤ B := by
      simpa [zpow_natCast] using hpow (n : ℤ)
    linarith

/-! ### `ℝ>0`-Modulated Groups and Connected Components of `Ω(G)` -/

namespace RealModulatedGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] (M : RealModulatedGroup G)

/-- The module of an `ℝ>0`-modulated group is surjective. -/
theorem norm_surjective : Function.Surjective M.norm :=
  Function.RightInverse.surjective M.norm_sectionHom

/-- Topological group splitting `G ≃ₜ* G¹ × ℝ>0` determined by the section `τ`. -/
def kerProdEquiv : G ≃ₜ* M.normOneSubgroup × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse M.norm M.sectionHom M.norm_sectionHom
    (fun _ ↦ M.mem_normOneSubgroup_iff)

/-- The `G¹`-coordinate of `g` under `kerProdEquiv` is `g · τ(|g|_G)⁻¹`. -/
@[simp]
theorem coe_kerProdEquiv_fst (g : G) :
    ((M.kerProdEquiv g).1 : G) = g * (M.sectionHom (M.norm g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst M.norm M.sectionHom M.norm_sectionHom
    (fun _ ↦ M.mem_normOneSubgroup_iff) g

/-- The `ℝ>0`-coordinate of `g` under `kerProdEquiv` is `|g|_G`. -/
@[simp]
theorem kerProdEquiv_snd (g : G) : (M.kerProdEquiv g).2 = M.norm g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd M.norm M.sectionHom M.norm_sectionHom
    (fun _ ↦ M.mem_normOneSubgroup_iff) g

/-- The inverse of `kerProdEquiv` multiplies the `G¹`-part by `τ(t)`. -/
@[simp]
theorem kerProdEquiv_symm_apply (p : M.normOneSubgroup × ℝ≥0ˣ) :
    M.kerProdEquiv.symm p = (p.1 : G) * M.sectionHom p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply M.norm M.sectionHom M.norm_sectionHom
    (fun _ ↦ M.mem_normOneSubgroup_iff) p

/-- The continuous projection `G →ₜ* G¹` sending `g` to `g · τ(|g|_G)⁻¹`. -/
def normOneProj : G →ₜ* M.normOneSubgroup where
  toMonoidHom := (MonoidHom.fst M.normOneSubgroup ℝ≥0ˣ).comp M.kerProdEquiv.toMulEquiv.toMonoidHom
  continuous_toFun := continuous_fst.comp M.kerProdEquiv.continuous

/-- Evaluating `normOneProj` at `g` gives `g · τ(|g|_G)⁻¹`. -/
@[simp]
theorem coe_normOneProj_apply (g : G) :
    (M.normOneProj g : G) = g * (M.sectionHom (M.norm g))⁻¹ :=
  M.coe_kerProdEquiv_fst g

/-- The projection `normOneProj` is the identity on `G¹`. -/
@[simp]
theorem normOneProj_coe (u : M.normOneSubgroup) : M.normOneProj (u : G) = u := by
  ext
  rw [M.coe_normOneProj_apply, M.mem_normOneSubgroup_iff.mp u.2, map_one, inv_one, mul_one]

/-- The projection `normOneProj` kills the image of the section `τ`. -/
@[simp]
theorem normOneProj_sectionHom (t : ℝ≥0ˣ) : M.normOneProj (M.sectionHom t) = 1 := by
  ext
  rw [M.coe_normOneProj_apply, M.norm_sectionHom t, mul_inv_cancel, Subgroup.coe_one]

/-- The quasi-character `ω |·|_G ^ s` in the connected component `Ω(G)(ω)` indexed by a character
`ω : G¹ →ₜ* ℂˣ` and complex parameter `s : ℂ`, using the splitting `G ≃ₜ* G¹ × ℝ>0`. -/
def componentChar (ω : QuasiCharacter M.normOneSubgroup) (s : ℂ) : QuasiCharacter G :=
  ω.comp M.normOneProj * M.normCpow s

/-- Evaluating `componentChar ω s` at `g` gives `ω (normOneProj g) * |g|_G ^ s`. -/
@[simp]
theorem coe_componentChar_apply (ω : QuasiCharacter M.normOneSubgroup) (s : ℂ) (g : G) :
    (M.componentChar ω s g : ℂ) =
      (ω (M.normOneProj g) : ℂ) * (((M.norm g : ℝ≥0) : ℝ) : ℂ) ^ s := by
  rw [componentChar, ContinuousMonoidHom.mul_apply, Units.val_mul,
    ContinuousMonoidHom.comp_toFun, ModulatedGroup.coe_normCpow_apply]

/-- Evaluating `componentChar ω s` on an element of `G¹` gives `ω u`. -/
@[simp]
theorem componentChar_apply_coe (ω : QuasiCharacter M.normOneSubgroup) (s : ℂ)
    (u : M.normOneSubgroup) : M.componentChar ω s (u : G) = ω u := by
  simp [componentChar, M.normCpow_apply_of_mem_normOneSubgroup s u.2]

/-- Evaluating `componentChar ω s` on `τ(t)` gives `t ^ s`. -/
theorem coe_componentChar_apply_sectionHom (ω : QuasiCharacter M.normOneSubgroup) (s : ℂ)
    (t : ℝ≥0ˣ) : (M.componentChar ω s (M.sectionHom t) : ℂ) = (((t : ℝ≥0) : ℝ) : ℂ) ^ s := by
  simp [M.norm_sectionHom]

/-- Adding parameters multiplies component quasi-characters. -/
@[simp]
theorem componentChar_mul (ω₁ ω₂ : QuasiCharacter M.normOneSubgroup) (s₁ s₂ : ℂ) :
    M.componentChar (ω₁ * ω₂) (s₁ + s₂) = M.componentChar ω₁ s₁ * M.componentChar ω₂ s₂ := by
  ext g
  simp only [coe_componentChar_apply, ContinuousMonoidHom.mul_apply, Units.val_mul]
  have hne : (((M.norm g : ℝ≥0) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (M.norm g).ne_zero
  rw [Complex.cpow_add _ _ hne]
  ring

/-- The dual of `ω |·|_G ^ s` is `ω⁻¹ |·|_G ^ (1 - s)`. -/
@[simp]
theorem dualQuasiChar_componentChar (ω : QuasiCharacter M.normOneSubgroup) (s : ℂ) :
    M.dualQuasiChar (M.componentChar ω s) = M.componentChar ω⁻¹ (1 - s) := by
  rw [componentChar, M.dualQuasiChar_mul_normCpow, componentChar]
  congr 1

/-- The absolute value of `componentChar ω s g` depends only on `re s` and equals `|g|_G ^ re s`. -/
theorem norm_coe_componentChar_apply (ω : QuasiCharacter M.normOneSubgroup) (s : ℂ) (g : G) :
    ‖(M.componentChar ω s g : ℂ)‖ = ((M.norm g : ℝ≥0) : ℝ) ^ s.re := by
  rw [componentChar, ContinuousMonoidHom.mul_apply, Units.val_mul, norm_mul,
    ContinuousMonoidHom.comp_toFun, norm_coe_apply_eq_one_of_compact ω (M.normOneProj g), one_mul,
    M.norm_coe_normCpow_apply]

/-- The continuous exponential homomorphism `Multiplicative ℝ →ₜ* ℝ≥0ˣ` sending `t` to `exp t`. -/
private def expNNRealUnits : Multiplicative ℝ →ₜ* ℝ≥0ˣ where
  toFun t := Units.mk0 ⟨Real.exp t.toAdd, Real.exp_nonneg _⟩ (by
    exact ne_of_gt (Real.exp_pos _))
  map_one' := Units.ext <| NNReal.eq <| by
    change Real.exp (0 : ℝ) = 1
    exact Real.exp_zero
  map_mul' a b := Units.ext <| NNReal.eq <| by
    change Real.exp (a.toAdd + b.toAdd) = Real.exp a.toAdd * Real.exp b.toAdd
    exact Real.exp_add _ _
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    (Real.continuous_exp.comp continuous_toAdd).subtype_mk _

@[simp]
private theorem coe_expNNRealUnits (t : ℝ) :
    ((expNNRealUnits (.ofAdd t) : ℝ≥0) : ℝ) = Real.exp t :=
  rfl

/-- **Unique connected-component decomposition of `Ω(G)`**: every continuous quasi-character
`c : G →ₜ* ℂˣ` factors uniquely as `c = ω |·|_G ^ s` with `ω : G¹ →ₜ* ℂˣ` and `s : ℂ`. -/
theorem existsUnique_componentChar (c : QuasiCharacter G) :
    ∃! p : QuasiCharacter M.normOneSubgroup × ℂ, c = M.componentChar p.1 p.2 := by
  let ω : QuasiCharacter M.normOneSubgroup :=
    c.comp ⟨M.normOneSubgroup.subtype, continuous_subtype_val⟩
  let φ : Multiplicative ℝ →ₜ* ℂˣ := (c.comp M.sectionHom).comp expNNRealUnits
  obtain ⟨s, hs, hs_uniq⟩ := TauCeti.existsUnique_eq_expUnitHom_complex φ
  refine ⟨(ω, s), ?_, ?_⟩
  · ext g
    have hg : g = (M.normOneProj g : G) * M.sectionHom (M.norm g) := by
      have h := M.kerProdEquiv.symm_apply_apply g
      rw [M.kerProdEquiv_symm_apply, M.kerProdEquiv_snd] at h
      exact h.symm
    have hsec : ∀ t : ℝ≥0ˣ, (c (M.sectionHom t) : ℂ) = (((t : ℝ≥0) : ℝ) : ℂ) ^ s := by
      intro t
      have ht_pos : (0 : ℝ) < (t : ℝ≥0) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)
      have ht_eq : t = expNNRealUnits (.ofAdd (Real.log (t : ℝ≥0))) :=
        Units.ext <| NNReal.eq <| by simp [Real.exp_log ht_pos]
      have hval := congrArg
        (fun f : Multiplicative ℝ →ₜ* ℂˣ ↦ (f (.ofAdd (Real.log (t : ℝ≥0))) : ℂ)) hs
      simp only [φ, ContinuousMonoidHom.comp_toFun, ← ht_eq, TauCeti.coe_expUnitHom_complex] at hval
      rw [hval, Complex.cpow_def_of_ne_zero (by exact_mod_cast ht_pos.ne'),
        ← Complex.ofReal_log ht_pos.le, mul_comm]
    conv_lhs => rw [hg]
    rw [map_mul, Units.val_mul, hsec (M.norm g), M.coe_componentChar_apply]
    rfl
  · rintro ⟨ω', s'⟩ hc
    have hω : ω' = ω := by
      ext u
      have hu := congrArg (fun f : QuasiCharacter G ↦ (f (u : G) : ℂ)) hc
      rw [M.componentChar_apply_coe] at hu
      exact hu.symm
    have hs' : φ = TauCeti.expUnitHom s' := by
      ext t
      obtain ⟨r, rfl⟩ := Multiplicative.ofAdd.surjective t
      have hr := congrArg
        (fun f : QuasiCharacter G ↦ (f (M.sectionHom (expNNRealUnits (.ofAdd r))) : ℂ)) hc
      simp only [φ, ContinuousMonoidHom.comp_toFun, coe_componentChar_apply_sectionHom,
        coe_expNNRealUnits, TauCeti.coe_expUnitHom_complex] at hr ⊢
      rw [hr, Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos r).ne'),
        ← Complex.ofReal_log (Real.exp_nonneg r), Real.log_exp, mul_comm]
    have hseq : s' = s := hs_uniq s' hs'
    exact Prod.ext hω hseq

/-- The unique complex exponent `s(c) ∈ ℂ` of a quasi-character `c ∈ Ω(G)`. -/
def componentExponent (c : QuasiCharacter G) : ℂ :=
  (M.existsUnique_componentChar c).choose.2

/-- The unique unitary character `ω(c) ∈ G¹^` of a quasi-character `c ∈ Ω(G)`. -/
def componentUnitary (c : QuasiCharacter G) : QuasiCharacter M.normOneSubgroup :=
  (M.existsUnique_componentChar c).choose.1

/-- Recovery of `c` from its unitary component and complex exponent. -/
theorem componentChar_componentUnitary_componentExponent (c : QuasiCharacter G) :
    M.componentChar (M.componentUnitary c) (M.componentExponent c) = c :=
  (M.existsUnique_componentChar c).choose_spec.1.symm

/-- The unitary component of `componentChar ω s` is `ω`. -/
@[simp]
theorem componentUnitary_componentChar (ω : QuasiCharacter M.normOneSubgroup) (s : ℂ) :
    M.componentUnitary (M.componentChar ω s) = ω := by
  have h := (M.existsUnique_componentChar (M.componentChar ω s)).choose_spec.2 (ω, s) rfl
  exact (congrArg Prod.fst h).symm

/-- The complex exponent of `componentChar ω s` is `s`. -/
@[simp]
theorem componentExponent_componentChar (ω : QuasiCharacter M.normOneSubgroup) (s : ℂ) :
    M.componentExponent (M.componentChar ω s) = s := by
  have h := (M.existsUnique_componentChar (M.componentChar ω s)).choose_spec.2 (ω, s) rfl
  exact (congrArg Prod.snd h).symm

/-- The positive half-plane `Ω(G)_{>0} = { c ∈ Ω(G) | Re(s(c)) > 0 }`. -/
def IsPositiveHalfPlane (c : QuasiCharacter G) : Prop :=
  0 < (M.componentExponent c).re

/-- A component quasi-character `ω |·|_G ^ s` lies in `Ω(G)_{>0}` iff `Re(s) > 0`. -/
@[simp]
theorem isPositiveHalfPlane_componentChar_iff (ω : QuasiCharacter M.normOneSubgroup) (s : ℂ) :
    M.IsPositiveHalfPlane (M.componentChar ω s) ↔ 0 < s.re := by
  simp [IsPositiveHalfPlane]

end RealModulatedGroup

/-! ### Canonical `ℝ>0`-Modulated Group Structures on `ℝˣ`, `ℂˣ`, and `F_vˣ` -/

/-- Helper lemma: the norm map on units of a proper nontrivially normed field is proper. -/
private theorem isProperMap_units_nnnorm_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [ProperSpace 𝕜] (m : ℕ) (hm : m ≠ 0) :
    IsProperMap (fun u : 𝕜ˣ ↦
      Units.map (powMonoidHom m |>.comp nnNormHom.toMonoidHom) u) := by
  have hcont : Continuous (fun u : 𝕜ˣ ↦
      Units.map (powMonoidHom m |>.comp nnNormHom.toMonoidHom) u) := by
    refine Units.isEmbedding_val₀.continuous_iff.mpr ?_
    change Continuous fun u : 𝕜ˣ ↦ ‖(u : 𝕜)‖₊ ^ m
    exact (continuous_nnNorm.comp Units.continuous_val).pow m
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hcont, fun K hK ↦ ?_⟩
  have hK_val : IsCompact (Units.val '' K : Set ℝ≥0) := hK.image Units.continuous_val
  have hK_inv : IsCompact (Units.val '' (Inv.inv '' K) : Set ℝ≥0) :=
    (hK.image continuous_inv).image Units.continuous_val
  obtain ⟨R₁, hR₁⟩ := (hK_val.image NNReal.continuous_coe).isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨R₂, hR₂⟩ := (hK_inv.image NNReal.continuous_coe).isBounded.subset_closedBall (0 : ℝ)
  set C₁ : ℝ := max R₁ 1
  set C₂ : ℝ := max R₂ 1
  have hclosed : IsClosed ((fun u : 𝕜ˣ ↦
      Units.map (powMonoidHom m |>.comp nnNormHom.toMonoidHom) u) ⁻¹' K) :=
    hK.isClosed.preimage hcont
  let emb : 𝕜ˣ → 𝕜 × 𝕜ᵐᵒᵖ := Units.embedProduct 𝕜
  have hemb : Topology.IsClosedEmbedding emb := by
    refine ⟨Units.isEmbedding_embedProduct, ?_⟩
    have hrange : Set.range emb = {p : 𝕜 × 𝕜ᵐᵒᵖ | p.1 * p.2.unop = 1} := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨u, hu⟩
        have h1 : (u : 𝕜) = a := congrArg Prod.fst hu
        have h2 : (↑u⁻¹ : 𝕜) = b.unop := congrArg (fun p : 𝕜 × 𝕜ᵐᵒᵖ ↦ p.2.unop) hu
        simp [← h1, ← h2]
      · intro h
        refine ⟨⟨a, b.unop, h, by rw [mul_comm]; exact h⟩, ?_⟩
        ext <;> rfl
    rw [hrange]
    exact isClosed_eq (continuous_fst.mul (MulOpposite.continuous_unop.comp continuous_snd))
      continuous_const
  refine hemb.isEmbedding.isCompact_iff.mpr ?_
  have hcomp_prod : IsCompact (Metric.closedBall (0 : 𝕜) C₁ ×ˢ
      (MulOpposite.op '' Metric.closedBall (0 : 𝕜) C₂)) :=
    (isCompact_closedBall (0 : 𝕜) C₁).prod
      ((isCompact_closedBall (0 : 𝕜) C₂).image MulOpposite.continuous_op)
  have hsub : emb '' ((fun u : 𝕜ˣ ↦
      Units.map (powMonoidHom m |>.comp nnNormHom.toMonoidHom) u) ⁻¹' K) ⊆
      Metric.closedBall (0 : 𝕜) C₁ ×ˢ (MulOpposite.op '' Metric.closedBall (0 : 𝕜) C₂) := by
    rintro _ ⟨u, hu, rfl⟩
    have hu1 : ((‖(u : 𝕜)‖₊ ^ m : ℝ≥0) : ℝ) ∈ Metric.closedBall (0 : ℝ) R₁ :=
      hR₁ ⟨_, ⟨_, hu, rfl⟩, rfl⟩
    have hu2 : ((‖(↑u⁻¹ : 𝕜)‖₊ ^ m : ℝ≥0) : ℝ) ∈ Metric.closedBall (0 : ℝ) R₂ := by
      have huinv : Units.map (powMonoidHom m |>.comp nnNormHom.toMonoidHom) u⁻¹ ∈ Inv.inv '' K :=
        ⟨_, hu, by rw [map_inv]⟩
      exact hR₂ ⟨_, ⟨_, huinv, rfl⟩, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      NNReal.coe_pow, coe_nnNorm] at hu1 hu2
    rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hu1 hu2
    refine ⟨?_, ⟨(↑u⁻¹ : 𝕜), ?_, rfl⟩⟩
    · simp only [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖(u : 𝕜)‖ ^ m ≤ C₁ ^ m := by
        calc ‖(u : 𝕜)‖ ^ m ≤ R₁ := hu1
          _ ≤ C₁ := le_max_left _ _
          _ ≤ C₁ ^ m := le_self_pow₀ (le_max_right _ _) hm
      exact le_of_pow_le_pow_left₀ hm (by positivity) h1
    · simp only [Metric.mem_closedBall, dist_zero_right]
      have h2 : ‖(↑u⁻¹ : 𝕜)‖ ^ m ≤ C₂ ^ m := by
        calc ‖(↑u⁻¹ : 𝕜)‖ ^ m ≤ R₂ := hu2
          _ ≤ C₂ := le_max_left _ _
          _ ≤ C₂ ^ m := le_self_pow₀ (le_max_right _ _) hm
      exact le_of_pow_le_pow_left₀ hm (by positivity) h2
  exact hcomp_prod.of_isClosed_subset (hemb.isClosedMap _ hclosed) hsub

/-- The canonical `ℝ>0`-modulated group structure on `ℝˣ`, with module `x ↦ |x|` and section
`t ↦ (t : ℝ)`. -/
def realModulatedGroupReal : RealModulatedGroup ℝˣ where
  norm :=
    { toMonoidHom := Units.map nnNormHom.toMonoidHom
      continuous_toFun :=
        Units.isEmbedding_val₀.continuous_iff.mpr (continuous_nnNorm.comp Units.continuous_val) }
  isProperMap_norm := by
    have h := isProperMap_units_nnnorm_pow (𝕜 := ℝ) 1 one_ne_zero
    convert h using 1
    ext u
    change ‖(u : ℝ)‖ = ‖(u : ℝ)‖ ^ 1
    simp
  norm_ne_one := ⟨Units.mk0 (2 : ℝ) two_ne_zero, by
    intro h
    have h' := congrArg (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) h
    change |(2 : ℝ)| = 1 at h'
    norm_num at h'⟩
  sectionHom :=
    { toMonoidHom := Units.map NNReal.toRealHom.toMonoidHom
      continuous_toFun :=
        Units.isEmbedding_val₀.continuous_iff.mpr
          (NNReal.continuous_coe.comp Units.continuous_val) }
  norm_sectionHom t := Units.ext <| NNReal.eq <| by
    change |((t : ℝ≥0) : ℝ)| = (t : ℝ≥0)
    exact abs_of_nonneg (t : ℝ≥0).coe_nonneg

/-- The module of `realModulatedGroupReal` is the ordinary absolute value. -/
@[simp]
theorem realModulatedGroupReal_norm_apply (x : ℝˣ) :
    ((realModulatedGroupReal.norm x : ℝ≥0) : ℝ) = |(x : ℝ)| := by
  rfl

/-- The section of `realModulatedGroupReal` sends `t : ℝ≥0ˣ` to `(t : ℝ)`. -/
@[simp]
theorem realModulatedGroupReal_sectionHom_apply (t : ℝ≥0ˣ) :
    (realModulatedGroupReal.sectionHom t : ℝ) = (t : ℝ≥0) := by
  rfl

/-- The canonical `ℝ>0`-modulated group structure on `ℂˣ`, with normalized archimedean module
`z ↦ |z|_ℂ = |z|²` and section `t ↦ √t`. -/
def realModulatedGroupComplex : RealModulatedGroup ℂˣ where
  norm :=
    { toMonoidHom := Units.map ((powMonoidHom 2).comp nnNormHom.toMonoidHom)
      continuous_toFun :=
        Units.isEmbedding_val₀.continuous_iff.mpr
          ((continuous_nnNorm.comp Units.continuous_val).pow 2) }
  isProperMap_norm := isProperMap_units_nnnorm_pow (𝕜 := ℂ) 2 two_ne_zero
  norm_ne_one := ⟨Units.mk0 (2 : ℂ) two_ne_zero, by
    intro h
    have h' := congrArg (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) h
    change ‖(2 : ℂ)‖ ^ 2 = 1 at h'
    norm_num at h'⟩
  sectionHom :=
    { toMonoidHom := Units.map
        ((Complex.ofRealHom.toMonoidHom.comp NNReal.toRealHom.toMonoidHom).comp
          (NNReal.rpowMonoidHom (2 : ℝ)⁻¹))
      continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
        Complex.continuous_ofReal.comp <| NNReal.continuous_coe.comp <|
          (NNReal.continuous_rpow_const (by positivity)).comp Units.continuous_val }
  norm_sectionHom t := Units.ext <| NNReal.eq <| by
    change ‖(((((t : ℝ≥0) ^ (2 : ℝ)⁻¹ : ℝ≥0) : ℝ) : ℂ))‖ ^ 2 = ((t : ℝ≥0) : ℝ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _),
      ← NNReal.coe_pow]
    exact congrArg (NNReal.toReal) (NNReal.rpow_inv_natCast_pow (t : ℝ≥0) two_ne_zero)

/-- The normalized module of `realModulatedGroupComplex` is `z ↦ ‖z‖²`. -/
@[simp]
theorem realModulatedGroupComplex_norm_apply (z : ℂˣ) :
    ((realModulatedGroupComplex.norm z : ℝ≥0) : ℝ) = ‖(z : ℂ)‖ ^ 2 := by
  rfl

/-- The section of `realModulatedGroupComplex` sends `t : ℝ≥0ˣ` to `(t ^ (1/2) : ℂ)`. -/
@[simp]
theorem realModulatedGroupComplex_sectionHom_apply (t : ℝ≥0ˣ) :
    (realModulatedGroupComplex.sectionHom t : ℂ) = (((t : ℝ≥0) ^ (2 : ℝ)⁻¹ : ℝ≥0) : ℝ) := by
  rfl

/-- `ProperSpace` instance on an archimedean completion `v.Completion` of a field `K`. -/
scoped instance instProperSpaceInfinitePlaceCompletion {K : Type*} [Field K]
    (v : InfinitePlace K) : ProperSpace v.Completion := by
  by_cases hv : v.IsReal
  · refine ⟨fun x r ↦ ?_⟩
    let e := InfinitePlace.Completion.isometryEquivRealOfIsReal hv
    have hpre : Metric.closedBall x r = e.symm '' Metric.closedBall (e x) r := by
      ext y
      simp only [Metric.mem_closedBall, Set.mem_image]
      constructor
      · intro hy
        refine ⟨e y, ?_, e.symm_apply_apply y⟩
        rwa [e.dist_eq]
      · rintro ⟨z, hz, rfl⟩
        rwa [← e.dist_eq, e.apply_symm_apply]
    rw [hpre]
    exact (isCompact_closedBall (e x) r).image e.symm.continuous
  · refine ⟨fun x r ↦ ?_⟩
    let e := InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (InfinitePlace.not_isReal_iff_isComplex.mp hv)
    have hpre : Metric.closedBall x r = e.symm '' Metric.closedBall (e x) r := by
      ext y
      simp only [Metric.mem_closedBall, Set.mem_image]
      constructor
      · intro hy
        refine ⟨e y, ?_, e.symm_apply_apply y⟩
        rwa [e.dist_eq]
      · rintro ⟨z, hz, rfl⟩
        rwa [← e.dist_eq, e.apply_symm_apply]
    rw [hpre]
    exact (isCompact_closedBall (e x) r).image e.symm.continuous

/-- `LocallyCompactSpace` instance on `v.Completionˣ`. -/
scoped instance instLocallyCompactSpaceInfinitePlaceCompletionUnits {K : Type*} [Field K]
    (v : InfinitePlace K) : LocallyCompactSpace v.Completionˣ := by
  by_cases hv : v.IsReal
  · let h := (Units.mapContinuousMulEquiv
      (InfinitePlace.Completion.continuousMulEquivRealOfIsReal hv)).toHomeomorph
    exact h.isOpenEmbedding.locallyCompactSpace
  · let h := (Units.mapContinuousMulEquiv
      (InfinitePlace.Completion.continuousMulEquivComplexOfIsComplex
        (InfinitePlace.not_isReal_iff_isComplex.mp hv))).toHomeomorph
    exact h.isOpenEmbedding.locallyCompactSpace

/-- The canonical `ℝ>0`-modulated group structure on the unit group `v.Completionˣ` of an
archimedean completion of a number field, with module `x ↦ ‖x‖ ^ v.mult` and section
`InfinitePlace.completionNormSection v`. -/
def realModulatedGroupInfinitePlace {K : Type*} [Field K] (v : InfinitePlace K) :
    RealModulatedGroup v.Completionˣ where
  norm :=
    { toMonoidHom := Units.map ((powMonoidHom v.mult).comp nnNormHom.toMonoidHom)
      continuous_toFun :=
        Units.isEmbedding_val₀.continuous_iff.mpr
          ((continuous_nnNorm.comp Units.continuous_val).pow v.mult) }
  isProperMap_norm := isProperMap_units_nnnorm_pow (𝕜 := v.Completion) v.mult v.mult_ne_zero
  norm_ne_one := by
    refine ⟨InfinitePlace.completionNormSection v (Units.mk0 (2 : ℝ≥0) two_ne_zero), ?_⟩
    intro h
    have h' := congrArg (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) h
    have hsec := InfinitePlace.completionNormalizedAbsValue_completionNormSection v
      (Units.mk0 (2 : ℝ≥0) two_ne_zero)
    rw [InfinitePlace.completionNormalizedAbsValue_apply] at hsec
    change ‖(InfinitePlace.completionNormSection v (Units.mk0 (2 : ℝ≥0) two_ne_zero) :
      v.Completion)‖ ^ v.mult = 1 at h'
    rw [hsec] at h'
    norm_num at h'
  sectionHom := InfinitePlace.completionNormSection v
  norm_sectionHom t := Units.ext <| NNReal.eq <| by
    have hsec := InfinitePlace.completionNormalizedAbsValue_completionNormSection v t
    rw [InfinitePlace.completionNormalizedAbsValue_apply] at hsec
    exact hsec

/-- The module of `realModulatedGroupInfinitePlace v` is the normalized absolute value
`x ↦ ‖x‖ ^ v.mult`. -/
@[simp]
theorem realModulatedGroupInfinitePlace_norm_apply {K : Type*} [Field K] (v : InfinitePlace K)
    (x : v.Completionˣ) :
    ((realModulatedGroupInfinitePlace v).norm x : ℝ≥0) = ‖(x : v.Completion)‖₊ ^ v.mult := by
  rfl

/-- The section of `realModulatedGroupInfinitePlace v` is
`InfinitePlace.completionNormSection v`. -/
@[simp]
theorem realModulatedGroupInfinitePlace_sectionHom {K : Type*} [Field K] (v : InfinitePlace K) :
    (realModulatedGroupInfinitePlace v).sectionHom = InfinitePlace.completionNormSection v := by
  rfl

/-! ### Archimedean Component Characters and Pole Quasi-Characters -/

/-- The complex-place quasi-character `z ↦ (z / |z|) ^ r · |z|_ℂ ^ s = (z / |z|) ^ r · |z| ^ (2 s)`
corresponding to `(χ_r, s)` in the `ℝ>0`-modulated parametrization of `Ω(ℂˣ)`. -/
def complexPlaceChar (r : ℤ) (s : ℂ) : QuasiCharacter ℂˣ :=
  TauCeti.complexUnitsCharacter (2 * s) r

/-- Evaluating `complexPlaceChar r s` at `z : ℂˣ` gives `|z|^(2s) · (z / |z|)^r`. -/
@[simp]
theorem coe_complexPlaceChar_apply (r : ℤ) (s : ℂ) (z : ℂˣ) :
    (complexPlaceChar r s z : ℂ) =
      (‖(z : ℂ)‖ : ℂ) ^ (2 * s) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ r :=
  TauCeti.coe_complexUnitsCharacter_apply (2 * s) r z

/-- The norm of `complexPlaceChar r s z` is `(|z|²) ^ re s`. -/
theorem norm_coe_complexPlaceChar_apply (r : ℤ) (s : ℂ) (z : ℂˣ) :
    ‖(complexPlaceChar r s z : ℂ)‖ = (‖(z : ℂ)‖ ^ 2) ^ s.re := by
  rw [complexPlaceChar, TauCeti.norm_coe_complexUnitsCharacter_apply,
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  simp [mul_comm]

/-- The dual of `realUnitsCharacter s ε` under `realModulatedGroupReal` is
`realUnitsCharacter (1 - s) ε`. -/
@[simp]
theorem dualQuasiChar_realUnitsCharacter (s : ℂ) (ε : ZMod 2) :
    realModulatedGroupReal.dualQuasiChar (TauCeti.realUnitsCharacter s ε) =
      TauCeti.realUnitsCharacter (1 - s) ε := by
  ext x
  rw [ModulatedGroup.coe_dualQuasiChar_apply, realModulatedGroupReal_norm_apply,
    TauCeti.coe_realUnitsCharacter_apply, TauCeti.coe_realUnitsCharacter_apply]
  have hx : ((|(x : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast abs_ne_zero.mpr x.ne_zero
  have hsgn : ((SignType.sign (x : ℝ) : ℂ) ^ ε.val)⁻¹ = (SignType.sign (x : ℝ) : ℂ) ^ ε.val := by
    rcases lt_or_gt_of_ne x.ne_zero with h | h
    · rw [sign_neg h, ← inv_pow]
      simp
    · rw [sign_pos h]
      simp
  rw [mul_inv, ← Complex.cpow_neg, hsgn, sub_eq_add_neg, Complex.cpow_add _ _ hx,
    Complex.cpow_one]
  ring

/-- The dual of `complexPlaceChar r s` under `realModulatedGroupComplex` is
`complexPlaceChar (-r) (1 - s)`. -/
@[simp]
theorem dualQuasiChar_complexPlaceChar (r : ℤ) (s : ℂ) :
    realModulatedGroupComplex.dualQuasiChar (complexPlaceChar r s) =
      complexPlaceChar (-r) (1 - s) := by
  ext z
  rw [ModulatedGroup.coe_dualQuasiChar_apply, realModulatedGroupComplex_norm_apply,
    coe_complexPlaceChar_apply, coe_complexPlaceChar_apply, ofReal_pow]
  have hz : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr z.ne_zero
  rw [mul_inv, ← Complex.cpow_neg, ← zpow_neg, show 2 * (1 - s) = (2 : ℂ) + -(2 * s) by ring,
    Complex.cpow_add _ _ hz, Complex.cpow_two]
  ring

/-- The even real pole quasi-character `c_{0, 2k}(x) = |x| ^ (-2k)` for `k : ℕ`. -/
def realEvenPoleChar (k : ℕ) : QuasiCharacter ℝˣ :=
  TauCeti.realUnitsCharacter (-((2 * k : ℕ) : ℂ)) 0

/-- Unfolding formula for `realEvenPoleChar`. -/
theorem realEvenPoleChar_def (k : ℕ) :
    realEvenPoleChar k = TauCeti.realUnitsCharacter (-((2 * k : ℕ) : ℂ)) 0 := by
  rfl

/-- Evaluating `realEvenPoleChar k` at `x : ℝˣ` gives `|x| ^ (-(2k : ℤ))`. -/
@[simp]
theorem coe_realEvenPoleChar_apply (k : ℕ) (x : ℝˣ) :
    (realEvenPoleChar k x : ℂ) = ((|(x : ℝ)| : ℝ) : ℂ) ^ (-(2 * (k : ℤ))) := by
  rw [realEvenPoleChar_def, TauCeti.coe_realUnitsCharacter_apply, ZMod.val_zero, pow_zero,
    mul_one, Complex.cpow_neg, Complex.cpow_natCast, zpow_neg]
  norm_cast

/-- The dual of `realEvenPoleChar k` evaluates to `|x| · x ^ (2k)`. -/
theorem coe_dualQuasiChar_realEvenPoleChar_apply (k : ℕ) (x : ℝˣ) :
    (realModulatedGroupReal.dualQuasiChar (realEvenPoleChar k) x : ℂ) =
      ((|(x : ℝ)| : ℝ) : ℂ) * (x : ℂ) ^ (2 * k) := by
  rw [realEvenPoleChar_def, dualQuasiChar_realUnitsCharacter, TauCeti.coe_realUnitsCharacter_apply]
  have hx : ((|(x : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr x.ne_zero
  have heven : ((|(x : ℝ)| : ℝ) : ℂ) ^ (2 * k) = (x : ℂ) ^ (2 * k) := by
    rw [pow_mul, pow_mul, ← ofReal_pow, sq_abs]
    simp
  rw [sub_neg_eq_add, Complex.cpow_add _ _ hx, Complex.cpow_one, Complex.cpow_natCast,
    ZMod.val_zero, pow_zero, mul_one, heven]

/-- The odd real pole quasi-character `c_{1, 2k}(x) = sgn(x) |x| ^ (-2k - 1) = x⁻¹ |x| ^ (-2k)`
for `k : ℕ`. -/
def realOddPoleChar (k : ℕ) : QuasiCharacter ℝˣ :=
  TauCeti.realUnitsCharacter (-((2 * k + 1 : ℕ) : ℂ)) 1

/-- Unfolding formula for `realOddPoleChar`. -/
theorem realOddPoleChar_def (k : ℕ) :
    realOddPoleChar k = TauCeti.realUnitsCharacter (-((2 * k + 1 : ℕ) : ℂ)) 1 := by
  rfl

/-- Evaluating `realOddPoleChar k` at `x : ℝˣ` gives `x⁻¹ * |x| ^ (-(2k : ℤ))`. -/
@[simp]
theorem coe_realOddPoleChar_apply (k : ℕ) (x : ℝˣ) :
    (realOddPoleChar k x : ℂ) = (x : ℂ)⁻¹ * ((|(x : ℝ)| : ℝ) : ℂ) ^ (-(2 * (k : ℤ))) := by
  rw [realOddPoleChar_def, TauCeti.coe_realUnitsCharacter_apply]
  have hx : ((|(x : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr x.ne_zero
  have hsign : (SignType.sign (x : ℝ) : ℂ) = (x : ℂ) / ((|(x : ℝ)| : ℝ) : ℂ) := by
    rcases lt_or_gt_of_ne x.ne_zero with h | h
    · rw [sign_neg h, abs_of_neg h]
      simp [show (x : ℂ) ≠ 0 by exact_mod_cast x.ne_zero]
    · rw [sign_pos h, abs_of_pos h]
      simp [show (x : ℂ) ≠ 0 by exact_mod_cast x.ne_zero]
  have hinv : ((|(x : ℝ)| : ℝ) : ℂ) ^ (-(1 : ℂ)) * ((x : ℂ) / ((|(x : ℝ)| : ℝ) : ℂ)) =
      (x : ℂ)⁻¹ := by
    rw [Complex.cpow_neg, Complex.cpow_one]
    have hx2 : ((|(x : ℝ)| : ℝ) : ℂ) * ((|(x : ℝ)| : ℝ) : ℂ) = (x : ℂ) * (x : ℂ) := by
      rw [← sq, ← ofReal_pow, sq_abs, ofReal_pow, sq]
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast x.ne_zero
    field_simp [hx, hx0]
    linear_combination -hx2
  have hexp : -((2 * k + 1 : ℕ) : ℂ) = -(1 : ℂ) + -((2 * k : ℕ) : ℂ) := by push_cast; ring
  rw [hexp, Complex.cpow_add _ _ hx, ZMod.val_one, pow_one, hsign, mul_right_comm, hinv,
    Complex.cpow_neg, Complex.cpow_natCast, zpow_neg]
  norm_cast

/-- The dual of `realOddPoleChar k` evaluates to `|x| · x ^ (2k + 1)`. -/
theorem coe_dualQuasiChar_realOddPoleChar_apply (k : ℕ) (x : ℝˣ) :
    (realModulatedGroupReal.dualQuasiChar (realOddPoleChar k) x : ℂ) =
      ((|(x : ℝ)| : ℝ) : ℂ) * (x : ℂ) ^ (2 * k + 1) := by
  rw [realOddPoleChar_def, dualQuasiChar_realUnitsCharacter, TauCeti.coe_realUnitsCharacter_apply]
  have hx : ((|(x : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr x.ne_zero
  have hodd : ((|(x : ℝ)| : ℝ) : ℂ) ^ (2 * k + 1) * (SignType.sign (x : ℝ) : ℂ) =
      (x : ℂ) ^ (2 * k + 1) := by
    have heven : ((|(x : ℝ)| : ℝ) : ℂ) ^ (2 * k) = (x : ℂ) ^ (2 * k) := by
      rw [pow_mul, pow_mul, ← ofReal_pow, sq_abs]
      simp
    have h1 : ((|(x : ℝ)| : ℝ) : ℂ) * (SignType.sign (x : ℝ) : ℂ) = (x : ℂ) := by
      rcases lt_or_gt_of_ne x.ne_zero with h | h <;> simp [h, abs_of_neg, abs_of_pos]
    rw [pow_succ, heven, mul_assoc, h1, pow_succ]
  rw [sub_neg_eq_add, Complex.cpow_add _ _ hx, Complex.cpow_one, Complex.cpow_natCast,
    ZMod.val_one, pow_one, mul_assoc, hodd]

/-- The complex pole quasi-character `c_{r, m} = χ_r |·|_ℂ ^ (-|r|/2 - m)` for `r : ℤ` and
`m : ℕ`. -/
def complexPoleChar (r : ℤ) (m : ℕ) : QuasiCharacter ℂˣ :=
  complexPlaceChar r (-(r.natAbs : ℂ) / 2 - (m : ℂ))

/-- Unfolding formula for `complexPoleChar`. -/
theorem complexPoleChar_def (r : ℤ) (m : ℕ) :
    complexPoleChar r m = complexPlaceChar r (-(r.natAbs : ℂ) / 2 - (m : ℂ)) := by
  rfl

/-- For `r ≥ 0`, `complexPoleChar r m` evaluates at `z : ℂˣ` to `conj(z) ^ (-r) * (‖z‖²) ^ (-m)`. -/
theorem coe_complexPoleChar_apply_of_nonneg {r : ℤ} (hr : 0 ≤ r) (m : ℕ) (z : ℂˣ) :
    (complexPoleChar r m z : ℂ) =
      (starRingEnd ℂ (z : ℂ)) ^ (-r) * ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (-(m : ℤ)) := by
  have hr_eq : ((r.natAbs : ℕ) : ℂ) = (r : ℂ) := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.natAbs_of_nonneg hr)
    simpa using h
  have h1 : 2 * (-(r.natAbs : ℂ) / 2 - (m : ℂ)) = (((-(m : ℤ) + (-r - (m : ℤ)) : ℤ) : ℂ)) := by
    rw [hr_eq]
    push_cast
    ring
  have h2 : r = -(m : ℤ) - (-r - (m : ℤ)) := by ring
  have hchar : (complexPoleChar r m z : ℂ) =
      (TauCeti.complexUnitsCharacter (((-(m : ℤ) + (-r - (m : ℤ)) : ℤ) : ℂ))
        (-(m : ℤ) - (-r - (m : ℤ))) z : ℂ) := by
    unfold complexPoleChar complexPlaceChar
    rw [h1, ← h2]
  rw [hchar, TauCeti.coe_complexUnitsCharacter_intCast]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hzc : starRingEnd ℂ (z : ℂ) ≠ 0 := (map_ne_zero _).mpr hz
  have hmul : (z : ℂ) * starRingEnd ℂ (z : ℂ) = ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  rw [sub_eq_add_neg, zpow_add₀ hzc, ← hmul, mul_zpow]
  ring

/-- For `r ≤ 0`, `complexPoleChar r m` evaluates at `z : ℂˣ` to `z ^ r * (‖z‖²) ^ (-m)`. -/
theorem coe_complexPoleChar_apply_of_nonpos {r : ℤ} (hr : r ≤ 0) (m : ℕ) (z : ℂˣ) :
    (complexPoleChar r m z : ℂ) =
      (z : ℂ) ^ r * ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (-(m : ℤ)) := by
  have hr_eq : ((r.natAbs : ℕ) : ℂ) = -(r : ℂ) := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.ofNat_natAbs_of_nonpos hr)
    simpa using h
  have h1 : 2 * (-(r.natAbs : ℂ) / 2 - (m : ℂ)) = (((r - (m : ℤ) + -(m : ℤ) : ℤ) : ℂ)) := by
    rw [hr_eq]
    push_cast
    ring
  have h2 : r = (r - (m : ℤ)) - -(m : ℤ) := by ring
  have hchar : (complexPoleChar r m z : ℂ) =
      (TauCeti.complexUnitsCharacter (((r - (m : ℤ) + -(m : ℤ) : ℤ) : ℂ))
        ((r - (m : ℤ)) - -(m : ℤ)) z : ℂ) := by
    unfold complexPoleChar complexPlaceChar
    rw [h1, ← h2]
  rw [hchar, TauCeti.coe_complexUnitsCharacter_intCast]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hmul : (z : ℂ) * starRingEnd ℂ (z : ℂ) = ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  rw [sub_eq_add_neg, zpow_add₀ hz, ← hmul, mul_zpow]
  ring

/-- For `r ≥ 0`, the dual of `complexPoleChar r m` evaluates to
`|z|_ℂ · z ^ m · conj(z) ^ (m + r.natAbs)`. -/
theorem coe_dualQuasiChar_complexPoleChar_apply_of_nonneg {r : ℤ} (hr : 0 ≤ r) (m : ℕ)
    (z : ℂˣ) :
    (realModulatedGroupComplex.dualQuasiChar (complexPoleChar r m) z : ℂ) =
      ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) * (z : ℂ) ^ m * (starRingEnd ℂ (z : ℂ)) ^ (m + r.natAbs) := by
  rw [ModulatedGroup.coe_dualQuasiChar_apply, realModulatedGroupComplex_norm_apply,
    coe_complexPoleChar_apply_of_nonneg hr m z]
  have hr_eq : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg hr
  have hmul : (z : ℂ) * starRingEnd ℂ (z : ℂ) = ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  rw [mul_inv, zpow_neg, inv_inv, zpow_neg, inv_inv, zpow_natCast,
    show (starRingEnd ℂ (z : ℂ)) ^ r = (starRingEnd ℂ (z : ℂ)) ^ r.natAbs by
      rw [← zpow_natCast, hr_eq],
    ← hmul, mul_pow, pow_add]
  ring

/-- For `r ≤ 0`, the dual of `complexPoleChar r m` evaluates to
`|z|_ℂ · z ^ (m + r.natAbs) · conj(z) ^ m`. -/
theorem coe_dualQuasiChar_complexPoleChar_apply_of_nonpos {r : ℤ} (hr : r ≤ 0) (m : ℕ)
    (z : ℂˣ) :
    (realModulatedGroupComplex.dualQuasiChar (complexPoleChar r m) z : ℂ) =
      ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) * (z : ℂ) ^ (m + r.natAbs) * (starRingEnd ℂ (z : ℂ)) ^ m := by
  rw [ModulatedGroup.coe_dualQuasiChar_apply, realModulatedGroupComplex_norm_apply,
    coe_complexPoleChar_apply_of_nonpos hr m z]
  have hr_eq : (r.natAbs : ℤ) = -r := Int.ofNat_natAbs_of_nonpos hr
  have hmul : (z : ℂ) * starRingEnd ℂ (z : ℂ) = ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  rw [mul_inv, zpow_neg, inv_inv, zpow_natCast,
    show ((z : ℂ) ^ r)⁻¹ = (z : ℂ) ^ r.natAbs by
      rw [← zpow_neg, ← hr_eq, zpow_natCast],
    ← hmul, mul_pow, pow_add]
  ring

end NumberField.IdelicZeta
