/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.GroupAction.CrossedModule.Peiffer
public import PaperLib.GroupTheory.SpecificGroups.MatrixHeisenberg.Basic
public import Mathlib.Algebra.Module.PUnit

/-!
# 2-Crossed Modules of Groups and Conduché's Induced Crossed Module

This module develops the foundational algebraic theory of **2-crossed modules** of groups,
introduced by Daniel Conduché (1984) as length-two algebraic models for pointed connected homotopy
$3$-types and Moore complexes of simplicial groups truncated in degree $2$:

- **Conduché's 2-crossed modules** (`PaperLib.IsTwoCrossedModule`): `Prop`-valued typeclass on a
  length-two group complex $L \xrightarrow{\beta} H \xrightarrow{\alpha} G$ with
  `MulDistribMulAction G L`, `MulDistribMulAction G H`, and Peiffer lifting
  `peifferLift : H → H → L` lifting `peifferComm α` and group commutators subject to Conduché's
  left and right multiplicative laws and the symmetry-action law (2CM4)
  `peifferLift (β l) h * peifferLift h (β l) = l * (α h • l)⁻¹`.
- **Conduché's induced crossed module** (`PaperLib.twoCrossedInducedSMul`, `PaperLib.TwoCrossedTop`,
  `PaperLib.twoCrossedTopBdy`, `PaperLib.TwoCrossedTop.instIsCrossedModuleBdy`): the twisted
  $H$-action $h \cdot' \ell = \ell\,\{\beta(\ell)^{-1}, h\}$ on $L$, proved directly from the
  2-crossed module axioms to satisfy all multiplicative action, boundary conjugation, and Peiffer
  laws, together with the right-hand lifting formulas `PaperLib.peifferLift_β_right` and
  `PaperLib.peifferLift_β_inv_right`.
- **Morphisms, equivalences, and homotopy invariants** (`PaperLib.TwoCrossedModuleHom`,
  `PaperLib.TwoCrossedModuleEquiv`, `PaperLib.IsTwoCrossedModule.ker_β_le_center`,
  `PaperLib.IsTwoCrossedModule.commGroupKer`, `PaperLib.IsTwoCrossedModule.α_smul_of_mem_ker_β`,
  `PaperLib.IsTwoCrossedModule.peifferSubgroup_le_range_β`, `PaperLib.IsTwoCrossedModule.PiTwo`,
  `PaperLib.IsTwoCrossedModule.instCommGroupPiTwo`,
  `PaperLib.isTwoCrossedModule_peifferLift_one_iff`): equivariant morphisms and equivalences,
  centrality, commutativity, and $\mathrm{im}(\alpha)$-triviality of $\pi_3 = \ker(\beta) \le Z(L)$,
  normality of $\mathrm{im}(\beta)$ and $\mathrm{im}(\alpha)$, commutativity of
  $\pi_2 = \ker(\alpha) / \mathrm{im}(\beta)$, and characterization of trivial Peiffer liftings.
- **Canonical families and separation witnesses**: trivial-top inclusion of crossed modules
  (`PaperLib.IsCrossedModule.instIsTwoCrossedModulePUnit`, `PaperLib.isTwoCrossedModule_punit_iff`),
  adjoint commutator 2-crossed modules (`PaperLib.Group.isTwoCrossedModule_id_one_commutator`)
  separated on $S_3$, and discrete matrix Heisenberg 2-crossed modules
  (`PaperLib.IsTwoCrossedModule.instIsTwoCrossedModuleHeisenberg`) over
  `Group.MatrixHeisenbergGroup 1 R` proving over $\mathbb{Z}$ that
  `PaperLib.IsTwoCrossedModule.heisenbergPeifferLift ≠ 1` even when `(H, G)` is already a crossed
  module.

## Main declarations

- `PaperLib.IsTwoCrossedModule`, `PaperLib.isTwoCrossedModule_iff`,
  `PaperLib.TwoCrossedModuleHom`, `PaperLib.TwoCrossedModuleEquiv`.
- `PaperLib.twoCrossedInducedSMul`, `PaperLib.peifferLift_β_right`,
  `PaperLib.peifferLift_β_inv_right`, `PaperLib.TwoCrossedTop`, `PaperLib.TwoCrossedTop.mulEquiv`,
  `PaperLib.twoCrossedTopBdy`, `PaperLib.TwoCrossedTop.instMulDistribMulAction`,
  `PaperLib.TwoCrossedTop.instIsCrossedModuleBdy`.
- `PaperLib.IsTwoCrossedModule.ker_β_le_center`, `PaperLib.IsTwoCrossedModule.commGroupKer`,
  `PaperLib.IsTwoCrossedModule.α_smul_of_mem_ker_β`,
  `PaperLib.IsTwoCrossedModule.range_α_smul_of_mem_ker_β`,
  `PaperLib.IsTwoCrossedModule.range_β_le_ker_α`, `PaperLib.IsTwoCrossedModule.range_α_normal`,
  `PaperLib.IsTwoCrossedModule.peifferSubgroup_le_range_β`,
  `PaperLib.IsTwoCrossedModule.isCrossedModule_of_β_eq_one`, `PaperLib.IsTwoCrossedModule.PiTwo`,
  `PaperLib.IsTwoCrossedModule.instCommGroupPiTwo`,
  `PaperLib.isTwoCrossedModule_peifferLift_one_iff`.
- `PaperLib.isTwoCrossedModule_punit_iff`, `PaperLib.IsCrossedModule.instIsTwoCrossedModulePUnit`,
  `PaperLib.Group.isTwoCrossedModule_id_one_commutator`,
  `PaperLib.exists_isTwoCrossedModule_not_isCrossedModule_perm_fin3`,
  `PaperLib.IsTwoCrossedModule.heisenbergProj`,
  `PaperLib.IsTwoCrossedModule.heisenbergPeifferLift`,
  `PaperLib.IsTwoCrossedModule.instIsTwoCrossedModuleHeisenberg`,
  `PaperLib.IsTwoCrossedModule.heisenbergPeifferLift_int_ne_one`,
  `PaperLib.exists_isCrossedModule_and_nontrivial_peifferLift_int`.

## References

- D. Conduché, *Modules croisés généralisés de longueur 2*, J. Pure Appl. Algebra 34 (1984),
  155–178, DOI: `10.1016/0022-4049(84)90034-3`.
- T. Porter, *Extensions, crossed modules and internal categories in categories of groups with
  operation*, Proc. Edinb. Math. Soc. 30 (1987), 373–381, DOI: `10.1017/s0013091500026766`.
- R. Brown, P. J. Higgins, and R. Sivera, *Nonabelian Algebraic Topology*, EMS Press (2011),
  DOI: `10.4171/083`.
-/

public section

open scoped commutatorElement

namespace PaperLib

/-! ### 1. Conduché's 2-Crossed Modules of Groups -/

section Defs
variable {L H G : Type*} [Group L] [Group H] [Group G]
  [MulDistribMulAction G L] [MulDistribMulAction G H]
/-- Conduché's *2-crossed module* structure on group homomorphisms `β : L →* H` and `α : H →* G`
equipped with `MulDistribMulAction G L`, `MulDistribMulAction G H`, and a Peiffer lifting
`peifferLift : H → H → L` (`{h₁, h₂}`), extending `IsPrecrossedModule α`. -/
class IsTwoCrossedModule (β : L →* H) (α : H →* G) (peifferLift : H → H → L) : Prop
    extends IsPrecrossedModule α where
  /-- Complex condition $\alpha(\beta(\ell)) = 1$ for all $\ell \in L$. -/
  comp_eq_one (l : L) : α (β l) = 1
  /-- Equivariance $\beta(g \cdot \ell) = g \cdot \beta(\ell)$ of $\beta$ under the $G$-action. -/
  β_smul (g : G) (l : L) : β (g • l) = g • β l
  /-- Equivariance $g \cdot \{h_1, h_2\} = \{g \cdot h_1, g \cdot h_2\}$ of the Peiffer lifting. -/
  smul_peifferLift (g : G) (h₁ h₂ : H) : g • peifferLift h₁ h₂ = peifferLift (g • h₁) (g • h₂)
  /-- Boundary law $\beta(\{h_1, h_2\}) = \langle h_1, h_2 \rangle_\alpha$ lifting `peifferComm`. -/
  β_peifferLift (h₁ h₂ : H) : β (peifferLift h₁ h₂) = peifferComm α h₁ h₂
  /-- Commutator law $\{\beta(\ell_1), \beta(\ell_2)\} = [\ell_1, \ell_2]$ on boundary images. -/
  peifferLift_β_β (l₁ l₂ : L) : peifferLift (β l₁) (β l₂) = ⁅l₁, l₂⁆
  /-- Left multiplicative expansion of the Peiffer lifting. -/
  peifferLift_mul_left (h₁ h₂ h₃ : H) :
    peifferLift (h₁ * h₂) h₃ = peifferLift h₁ (h₂ * h₃ * h₂⁻¹) * (α h₁ • peifferLift h₂ h₃)
  /-- Right multiplicative expansion of the Peiffer lifting. -/
  peifferLift_mul_right (h₁ h₂ h₃ : H) :
    peifferLift h₁ (h₂ * h₃) =
      peifferLift h₁ h₂ * peifferLift h₁ h₃ * peifferLift (β (peifferLift h₁ h₃))⁻¹ (α h₁ • h₂)
  /-- Symmetry-action law (2CM4):
  $\{\beta(\ell), h\}\{h, \beta(\ell)\} = \ell\,(\alpha(h)\cdot \ell)^{-1}$. -/
  peifferLift_β_mul (l : L) (h : H) :
    peifferLift (β l) h * peifferLift h (β l) = l * (α h • l)⁻¹

/-- Explicit conjunction characterization of `IsTwoCrossedModule β α peifferLift`. -/
theorem isTwoCrossedModule_iff {β : L →* H} {α : H →* G} {peifferLift : H → H → L} :
    IsTwoCrossedModule β α peifferLift ↔ IsPrecrossedModule α ∧ (∀ l : L, α (β l) = 1) ∧
      (∀ (g : G) (l : L), β (g • l) = g • β l) ∧
      (∀ (g : G) (h₁ h₂ : H), g • peifferLift h₁ h₂ = peifferLift (g • h₁) (g • h₂)) ∧
      (∀ h₁ h₂ : H, β (peifferLift h₁ h₂) = peifferComm α h₁ h₂) ∧
      (∀ l₁ l₂ : L, peifferLift (β l₁) (β l₂) = ⁅l₁, l₂⁆) ∧
      (∀ h₁ h₂ h₃ : H, peifferLift (h₁ * h₂) h₃ =
        peifferLift h₁ (h₂ * h₃ * h₂⁻¹) * (α h₁ • peifferLift h₂ h₃)) ∧
      (∀ h₁ h₂ h₃ : H, peifferLift h₁ (h₂ * h₃) = peifferLift h₁ h₂ * peifferLift h₁ h₃ *
        peifferLift (β (peifferLift h₁ h₃))⁻¹ (α h₁ • h₂)) ∧
      (∀ (l : L) (h : H), peifferLift (β l) h * peifferLift h (β l) = l * (α h • l)⁻¹) :=
  ⟨fun h ↦ ⟨h.toIsPrecrossedModule, h.comp_eq_one, h.β_smul, h.smul_peifferLift,
      h.β_peifferLift, h.peifferLift_β_β, h.peifferLift_mul_left, h.peifferLift_mul_right,
      h.peifferLift_β_mul⟩,
    fun ⟨hpre, hc, hbs, hsp, hbp, hbb, hml, hmr, hbm⟩ ↦
      { hpre with
        comp_eq_one := hc, β_smul := hbs, smul_peifferLift := hsp, β_peifferLift := hbp
        peifferLift_β_β := hbb, peifferLift_mul_left := hml, peifferLift_mul_right := hmr
        peifferLift_β_mul := hbm }⟩
end Defs

namespace IsTwoCrossedModule
section BasicIdentities
variable {L H G : Type*} [Group L] [Group H] [Group G]
  [MulDistribMulAction G L] [MulDistribMulAction G H]
/-- Vanishing $\alpha(\beta(\ell)) = 1$ of the composite boundary on elements. -/
theorem α_β (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (l : L) : α (β l) = 1 :=
  comp_eq_one (peifferLift := peifferLift) l

/-- Homomorphism-level vanishing $\alpha \circ \beta = 1$ of the composite boundary. -/
theorem α_comp_β (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] : α.comp β = 1 := by ext l; exact α_β β α peifferLift l

/-- Normalization $\{1, 1\} = 1$ of the Peiffer lifting at the identity pair. -/
theorem peifferLift_one_one (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] : peifferLift 1 1 = 1 := by
  have h := peifferLift_β_β (β := β) (α := α) (peifferLift := peifferLift) 1 1
  simpa only [map_one, commutatorElement_one_right] using h

/-- Left identity normalization $\{1, h\} = 1$ of the Peiffer lifting. -/
theorem peifferLift_one_left (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (h : H) : peifferLift 1 h = 1 := by
  have hm := peifferLift_mul_left (β := β) (α := α) (peifferLift := peifferLift) 1 1 h
  simp only [mul_one, one_mul, inv_one, map_one, one_smul] at hm
  exact mul_left_cancel (hm.symm.trans (mul_one _).symm)

/-- Right identity normalization $\{h, 1\} = 1$ of the Peiffer lifting. -/
theorem peifferLift_one_right (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (h : H) : peifferLift h 1 = 1 := by
  have hm := peifferLift_mul_right (β := β) (α := α) (peifferLift := peifferLift) h 1 1
  have hb : β (peifferLift h 1) = 1 := by rw [β_peifferLift (α := α), peifferComm_one_right]
  rw [mul_one, hb, inv_one, smul_one, peifferLift_one_one β α peifferLift, mul_one] at hm
  exact mul_left_cancel (hm.symm.trans (mul_one _).symm)

/-- When $k \in \ker(\alpha)$, $\beta(\{k, h\})$ equals the group commutator $[k, h]$ in $H$. -/
theorem β_peifferLift_of_mem_ker {β : L →* H} {α : H →* G} {peifferLift : H → H → L}
    [IsTwoCrossedModule β α peifferLift] {k : H} (hk : k ∈ α.ker) (h : H) :
    β (peifferLift k h) = ⁅k, h⁆ := by
  rw [β_peifferLift (α := α), peifferComm_def, MonoidHom.mem_ker.mp hk, one_smul,
    commutatorElement_def]

/-- Boundary formula $\beta(\{\beta(\ell)^{-1}, h\}) = \beta(\ell)^{-1} h \beta(\ell) h^{-1}$. -/
theorem β_peifferLift_β_inv_left (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (l : L) (h : H) :
    β (peifferLift (β l)⁻¹ h) = (β l)⁻¹ * h * β l * h⁻¹ := by
  have hk : (β l)⁻¹ ∈ α.ker := by rw [MonoidHom.mem_ker, map_inv, α_β β α peifferLift l, inv_one]
  rw [β_peifferLift_of_mem_ker hk h, commutatorElement_def, inv_inv]
end BasicIdentities
end IsTwoCrossedModule

/-! ### 2. Conduché's Induced Crossed Module $(L, H; \beta, \cdot')$ -/

section InducedSMulDef
variable {L H : Type*} [Group L] [Group H]
/-- Conduché's induced action $h \cdot' \ell := \ell\,\{\beta(\ell)^{-1}, h\}$ of `H` on `L`. -/
@[expose] def twoCrossedInducedSMul (β : L →* H) (peifferLift : H → H → L) (h : H) (l : L) : L :=
  l * peifferLift (β l)⁻¹ h

/-- Definitional formula for `twoCrossedInducedSMul`. -/
lemma twoCrossedInducedSMul_def (β : L →* H) (peifferLift : H → H → L) (h : H) (l : L) :
    twoCrossedInducedSMul β peifferLift h l = l * peifferLift (β l)⁻¹ h := rfl

/-- Expressing $\{\beta(\ell)^{-1}, h\} = \ell^{-1} (h \cdot' \ell)$ via `twoCrossedInducedSMul`. -/
theorem peifferLift_β_inv_left (β : L →* H) (peifferLift : H → H → L) (l : L) (h : H) :
    peifferLift (β l)⁻¹ h = l⁻¹ * twoCrossedInducedSMul β peifferLift h l := by
  rw [twoCrossedInducedSMul_def, inv_mul_cancel_left]
end InducedSMulDef

section InducedAction
variable {L H G : Type*} [Group L] [Group H] [Group G]
  [MulDistribMulAction G L] [MulDistribMulAction G H]
/-- Left identity action law $1 \cdot' \ell = \ell$ for `twoCrossedInducedSMul`. -/
theorem twoCrossedInducedSMul_one_left (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (l : L) :
    twoCrossedInducedSMul β peifferLift 1 l = l := by
  rw [twoCrossedInducedSMul_def, IsTwoCrossedModule.peifferLift_one_right β α peifferLift, mul_one]

/-- Right identity annihilation $h \cdot' 1 = 1$ for `twoCrossedInducedSMul`. -/
theorem twoCrossedInducedSMul_one_right (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (h : H) : twoCrossedInducedSMul β peifferLift h 1 = 1 := by
  rw [twoCrossedInducedSMul_def, one_mul, map_one, inv_one,
    IsTwoCrossedModule.peifferLift_one_left β α peifferLift]

/-- Precrossed boundary equivariance $\beta(h \cdot' \ell) = h\,\beta(\ell)\,h^{-1}$. -/
theorem β_twoCrossedInducedSMul (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (h : H) (l : L) :
    β (twoCrossedInducedSMul β peifferLift h l) = h * β l * h⁻¹ := by
  rw [twoCrossedInducedSMul_def, map_mul,
    IsTwoCrossedModule.β_peifferLift_β_inv_left β α peifferLift l h]; group

/-- Boundary equivariance $\beta(h^{-1} \cdot' \ell) = h^{-1}\,\beta(\ell)\,h$ for inverses. -/
theorem β_twoCrossedInducedSMul_inv (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (h : H) (l : L) :
    β (twoCrossedInducedSMul β peifferLift h⁻¹ l) = h⁻¹ * β l * h := by
  rw [β_twoCrossedInducedSMul β α peifferLift h⁻¹ l, inv_inv]

/-- Peiffer identity $\beta(\ell_1) \cdot' \ell_2 = \ell_1 \ell_2 \ell_1^{-1}$ on `L`. -/
theorem twoCrossedInducedSMul_β (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (l₁ l₂ : L) :
    twoCrossedInducedSMul β peifferLift (β l₁) l₂ = l₁ * l₂ * l₁⁻¹ := by
  rw [twoCrossedInducedSMul_def, ← map_inv,
    IsTwoCrossedModule.peifferLift_β_β (β := β) (α := α) (peifferLift := peifferLift) l₂⁻¹ l₁,
    commutatorElement_def]; group

/-- Inverse Peiffer identity $\beta(\ell_1)^{-1} \cdot' \ell_2 = \ell_1^{-1} \ell_2 \ell_1$. -/
theorem twoCrossedInducedSMul_β_inv (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (l₁ l₂ : L) :
    twoCrossedInducedSMul β peifferLift (β l₁)⁻¹ l₂ = l₁⁻¹ * l₂ * l₁ := by
  rw [← map_inv, twoCrossedInducedSMul_β β α peifferLift l₁⁻¹ l₂, inv_inv]

/-- Multiplicative distributivity $h \cdot' (\ell_1 \ell_2) = (h \cdot' \ell_1)(h \cdot' \ell_2)$
of `twoCrossedInducedSMul`. -/
theorem twoCrossedInducedSMul_mul_right (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (h : H) (l₁ l₂ : L) :
    twoCrossedInducedSMul β peifferLift h (l₁ * l₂) =
      twoCrossedInducedSMul β peifferLift h l₁ * twoCrossedInducedSMul β peifferLift h l₂ := by
  let m : L := peifferLift (β l₁)⁻¹ h
  let n : L := peifferLift (β l₂)⁻¹ h
  have hα₂ : α ((β l₂)⁻¹) = 1 := by rw [← map_inv, IsTwoCrossedModule.α_β β α peifferLift l₂⁻¹]
  have hbm : β m * h = (β l₁)⁻¹ * h * ((β l₁)⁻¹)⁻¹ := by
    rw [inv_inv]
    have hb := IsTwoCrossedModule.β_peifferLift_β_inv_left β α peifferLift l₁ h
    change β m = (β l₁)⁻¹ * h * β l₁ * h⁻¹ at hb; rw [hb, inv_mul_cancel_right]
  have hml := IsTwoCrossedModule.peifferLift_mul_left (β := β) (α := α)
    (peifferLift := peifferLift) (β l₂)⁻¹ (β l₁)⁻¹ h
  change peifferLift ((β l₂)⁻¹ * (β l₁)⁻¹) h =
    peifferLift (β l₂)⁻¹ ((β l₁)⁻¹ * h * ((β l₁)⁻¹)⁻¹) * (α ((β l₂)⁻¹) • m) at hml
  rw [← hbm, hα₂, one_smul] at hml
  have hmr := IsTwoCrossedModule.peifferLift_mul_right (β := β) (α := α)
    (peifferLift := peifferLift) (β l₂)⁻¹ (β m) h
  change peifferLift (β l₂)⁻¹ (β m * h) =
    peifferLift (β l₂)⁻¹ (β m) * n * peifferLift (β n)⁻¹ (α ((β l₂)⁻¹) • β m) at hmr
  rw [hα₂, one_smul, ← map_inv β l₂, ← map_inv β n,
    IsTwoCrossedModule.peifferLift_β_β (β := β) (α := α) (peifferLift := peifferLift) l₂⁻¹ m,
    IsTwoCrossedModule.peifferLift_β_β (β := β) (α := α) (peifferLift := peifferLift) n⁻¹ m,
    map_inv β l₂] at hmr
  rw [twoCrossedInducedSMul_def, twoCrossedInducedSMul_def, twoCrossedInducedSMul_def,
    map_mul, mul_inv_rev, hml, hmr, commutatorElement_def, commutatorElement_def]
  change (l₁ * l₂) * ((l₂⁻¹ * m * (l₂⁻¹)⁻¹ * m⁻¹ * n * (n⁻¹ * m * (n⁻¹)⁻¹ * m⁻¹)) * m) =
    (l₁ * m) * (l₂ * n); group

/-- Inversion law $h \cdot' \ell^{-1} = (h \cdot' \ell)^{-1}$ for `twoCrossedInducedSMul`. -/
theorem twoCrossedInducedSMul_inv_right (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (h : H) (l : L) :
    twoCrossedInducedSMul β peifferLift h l⁻¹ = (twoCrossedInducedSMul β peifferLift h l)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← twoCrossedInducedSMul_mul_right β α peifferLift h l l⁻¹, mul_inv_cancel,
    twoCrossedInducedSMul_one_right β α peifferLift h]

/-- Expressing $\{\beta(\ell), h\} = \ell (h \cdot' \ell)^{-1}$ via `twoCrossedInducedSMul`. -/
theorem peifferLift_β_left (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (l : L) (h : H) :
    peifferLift (β l) h = l * (twoCrossedInducedSMul β peifferLift h l)⁻¹ := by
  rw [← twoCrossedInducedSMul_inv_right β α peifferLift h l, twoCrossedInducedSMul_def,
    map_inv, inv_inv, mul_inv_cancel_left]

/-- Expressing $\{h, \beta(\ell)\} = (h \cdot' \ell) (\alpha(h) \cdot \ell)^{-1}$ via (2CM4). -/
theorem peifferLift_β_right (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (h : H) (l : L) :
    peifferLift h (β l) = twoCrossedInducedSMul β peifferLift h l * (α h • l)⁻¹ := by
  have hbm := IsTwoCrossedModule.peifferLift_β_mul (β := β) (α := α)
    (peifferLift := peifferLift) l h
  calc
    peifferLift h (β l)
        = (twoCrossedInducedSMul β peifferLift h l * l⁻¹) *
            (peifferLift (β l) h * peifferLift h (β l)) := by
          rw [peifferLift_β_left β α peifferLift l h]; group
    _ = (twoCrossedInducedSMul β peifferLift h l * l⁻¹) * (l * (α h • l)⁻¹) := by rw [hbm]
    _ = twoCrossedInducedSMul β peifferLift h l * (α h • l)⁻¹ := by group

/-- Expressing $\{h, \beta(\ell)^{-1}\} = (h \cdot' \ell)^{-1} (\alpha(h) \cdot \ell)$. -/
theorem peifferLift_β_inv_right (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (h : H) (l : L) :
    peifferLift h (β l)⁻¹ = (twoCrossedInducedSMul β peifferLift h l)⁻¹ * (α h • l) := by
  rw [← map_inv, peifferLift_β_right β α peifferLift h l⁻¹,
    twoCrossedInducedSMul_inv_right β α peifferLift h l, smul_inv', inv_inv]

/-- Left action associativity $(h_1 h_2) \cdot' \ell = h_1 \cdot' (h_2 \cdot' \ell)$. -/
theorem twoCrossedInducedSMul_mul_left (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (h₁ h₂ : H) (l : L) :
    twoCrossedInducedSMul β peifferLift (h₁ * h₂) l =
      twoCrossedInducedSMul β peifferLift h₁ (twoCrossedInducedSMul β peifferLift h₂ l) := by
  have hα : α ((β l)⁻¹) = 1 := by rw [← map_inv, IsTwoCrossedModule.α_β β α peifferLift l⁻¹]
  have hmr := IsTwoCrossedModule.peifferLift_mul_right (β := β) (α := α)
    (peifferLift := peifferLift) (β l)⁻¹ h₁ h₂
  rw [hα, one_smul] at hmr
  rw [twoCrossedInducedSMul_def β peifferLift h₂ l,
    twoCrossedInducedSMul_mul_right β α peifferLift h₁ l (peifferLift (β l)⁻¹ h₂),
    twoCrossedInducedSMul_def, twoCrossedInducedSMul_def, twoCrossedInducedSMul_def, hmr]; group

/-- Equivariance $g \cdot (h \cdot' \ell) = (g \cdot h) \cdot' (g \cdot \ell)$ under `G`. -/
theorem smul_twoCrossedInducedSMul (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (g : G) (h : H) (l : L) :
    g • twoCrossedInducedSMul β peifferLift h l =
      twoCrossedInducedSMul β peifferLift (g • h) (g • l) := by
  rw [twoCrossedInducedSMul_def, twoCrossedInducedSMul_def, smul_mul',
    IsTwoCrossedModule.smul_peifferLift (β := β) (α := α), smul_inv',
    IsTwoCrossedModule.β_smul (α := α) (peifferLift := peifferLift)]
end InducedAction

/-- Type copy of the top group `L` indexed by `(β, α, peifferLift)` so that Conduché's induced
`MulDistribMulAction H` and `IsCrossedModule` synthesize canonically without action diamonds. -/
@[expose, nolint unusedArguments]
def TwoCrossedTop {L H G : Type*} [Group L] [Group H] [Group G]
    (_β : L →* H) (_α : H →* G) (_peifferLift : H → H → L) : Type _ := L

/-- Definitional equality identifying `TwoCrossedTop β α peifferLift` with `L`. -/
lemma twoCrossedTop_def {L H G : Type*} [Group L] [Group H] [Group G]
    (β : L →* H) (α : H →* G) (peifferLift : H → H → L) : TwoCrossedTop β α peifferLift = L := rfl

namespace TwoCrossedTop
section Wrapper
variable {L H G : Type*} [Group L] [Group H] [Group G]
/-- Group structure on `TwoCrossedTop β α peifferLift` inherited from `L`. -/
instance instGroup (β : L →* H) (α : H →* G) (peifferLift : H → H → L) :
    Group (TwoCrossedTop β α peifferLift) := inferInstanceAs (Group L)

/-- Inhabited instance on `TwoCrossedTop β α peifferLift` via `1`. -/
instance instInhabited (β : L →* H) (α : H →* G) (peifferLift : H → H → L) :
    Inhabited (TwoCrossedTop β α peifferLift) := ⟨1⟩

/-- Canonical multiplicative isomorphism `TwoCrossedTop β α peifferLift ≃* L`. -/
@[expose] def mulEquiv (β : L →* H) (α : H →* G) (peifferLift : H → H → L) :
    TwoCrossedTop β α peifferLift ≃* L := MulEquiv.refl L

/-- Extensionality for `TwoCrossedTop β α peifferLift` via `mulEquiv`. -/
@[ext] theorem ext {β : L →* H} {α : H →* G} {peifferLift : H → H → L}
    {x y : TwoCrossedTop β α peifferLift}
    (h : mulEquiv β α peifferLift x = mulEquiv β α peifferLift y) : x = y := h

/-- Conduché's induced `MulDistribMulAction H` on `TwoCrossedTop β α peifferLift`. -/
instance instMulDistribMulAction [MulDistribMulAction G L] [MulDistribMulAction G H]
    (β : L →* H) (α : H →* G) (peifferLift : H → H → L) [IsTwoCrossedModule β α peifferLift] :
    MulDistribMulAction H (TwoCrossedTop β α peifferLift) where
  smul h x := (mulEquiv β α peifferLift).symm
    (twoCrossedInducedSMul β peifferLift h (mulEquiv β α peifferLift x))
  one_smul x := twoCrossedInducedSMul_one_left β α peifferLift x
  mul_smul h₁ h₂ x := twoCrossedInducedSMul_mul_left β α peifferLift h₁ h₂ x
  smul_one h := twoCrossedInducedSMul_one_right β α peifferLift h
  smul_mul h x y := twoCrossedInducedSMul_mul_right β α peifferLift h x y

@[simp, grind =] theorem mulEquiv_smul [MulDistribMulAction G L] [MulDistribMulAction G H]
    (β : L →* H) (α : H →* G) (peifferLift : H → H → L) [IsTwoCrossedModule β α peifferLift]
    (h : H) (x : TwoCrossedTop β α peifferLift) :
    mulEquiv β α peifferLift (h • x) =
      twoCrossedInducedSMul β peifferLift h (mulEquiv β α peifferLift x) := rfl

@[simp, grind =] theorem smul_mulEquiv_symm [MulDistribMulAction G L] [MulDistribMulAction G H]
    (β : L →* H) (α : H →* G) (peifferLift : H → H → L) [IsTwoCrossedModule β α peifferLift]
    (h : H) (l : L) :
    h • (mulEquiv β α peifferLift).symm l =
      (mulEquiv β α peifferLift).symm (twoCrossedInducedSMul β peifferLift h l) := rfl
end Wrapper
end TwoCrossedTop

section InducedCrossedModule
variable {L H G : Type*} [Group L] [Group H] [Group G]
/-- Top boundary homomorphism `TwoCrossedTop β α peifferLift →* H` equal to `β`. -/
@[expose] def twoCrossedTopBdy (β : L →* H) (α : H →* G) (peifferLift : H → H → L) :
    TwoCrossedTop β α peifferLift →* H :=
  β.comp (TwoCrossedTop.mulEquiv β α peifferLift).toMonoidHom

@[simp, grind =] theorem twoCrossedTopBdy_apply (β : L →* H) (α : H →* G)
    (peifferLift : H → H → L) (x : TwoCrossedTop β α peifferLift) :
    twoCrossedTopBdy β α peifferLift x = β (TwoCrossedTop.mulEquiv β α peifferLift x) := rfl

/-- Precrossed-module structure on `twoCrossedTopBdy β α peifferLift` under Conduché's induced
`H`-action. -/
instance TwoCrossedTop.instIsPrecrossedModuleBdy [MulDistribMulAction G L] [MulDistribMulAction G H]
    (β : L →* H) (α : H →* G) (peifferLift : H → H → L) [IsTwoCrossedModule β α peifferLift] :
    IsPrecrossedModule (twoCrossedTopBdy β α peifferLift) where
  bdy_smul h x := β_twoCrossedInducedSMul β α peifferLift h
    (TwoCrossedTop.mulEquiv β α peifferLift x)

/-- Conduché's theorem: `twoCrossedTopBdy β α peifferLift` is a crossed module under Conduché's
induced `H`-action. -/
instance TwoCrossedTop.instIsCrossedModuleBdy [MulDistribMulAction G L] [MulDistribMulAction G H]
    (β : L →* H) (α : H →* G) (peifferLift : H → H → L) [IsTwoCrossedModule β α peifferLift] :
    IsCrossedModule (twoCrossedTopBdy β α peifferLift) where
  peiffer x y := TwoCrossedTop.ext <| twoCrossedInducedSMul_β β α peifferLift
    (TwoCrossedTop.mulEquiv β α peifferLift x) (TwoCrossedTop.mulEquiv β α peifferLift y)
end InducedCrossedModule

/-! ### 3. Morphisms and Equivalences of 2-Crossed Modules -/

/-- A morphism between 2-crossed module data `(β₁, α₁, peifferLift₁)` and `(β₂, α₂, peifferLift₂)`
consists of homomorphisms `homTop`, `homMid`, `homBot` preserving boundaries, actions, and lifts. -/
@[ext]
structure TwoCrossedModuleHom {L₁ H₁ G₁ L₂ H₂ G₂ : Type*}
    [Group L₁] [Group H₁] [Group G₁] [MulDistribMulAction G₁ L₁] [MulDistribMulAction G₁ H₁]
    [Group L₂] [Group H₂] [Group G₂] [MulDistribMulAction G₂ L₂] [MulDistribMulAction G₂ H₂]
    (β₁ : L₁ →* H₁) (α₁ : H₁ →* G₁) (peifferLift₁ : H₁ → H₁ → L₁)
    (β₂ : L₂ →* H₂) (α₂ : H₂ →* G₂) (peifferLift₂ : H₂ → H₂ → L₂) where
  /-- The top group homomorphism `L₁ →* L₂`. -/
  homTop : L₁ →* L₂
  /-- The middle group homomorphism `H₁ →* H₂`. -/
  homMid : H₁ →* H₂
  /-- The base group homomorphism `G₁ →* G₂`. -/
  homBot : G₁ →* G₂
  /-- Compatibility with the top boundaries (`TwoCrossedModuleHom.comm_β`). -/
  comm_β' : ∀ l : L₁, β₂ (homTop l) = homMid (β₁ l)
  /-- Compatibility with the base boundaries (`TwoCrossedModuleHom.comm_α`). -/
  comm_α' : ∀ h : H₁, α₂ (homMid h) = homBot (α₁ h)
  /-- Equivariance on top groups (`TwoCrossedModuleHom.homTop_smul`). -/
  map_smul_top' : ∀ (g : G₁) (l : L₁), homTop (g • l) = homBot g • homTop l
  /-- Equivariance on middle groups (`TwoCrossedModuleHom.homMid_smul`). -/
  map_smul_mid' : ∀ (g : G₁) (h : H₁), homMid (g • h) = homBot g • homMid h
  /-- Compatibility with the Peiffer liftings (`TwoCrossedModuleHom.homTop_peifferLift`). -/
  map_peifferLift' : ∀ h₁ h₂ : H₁,
    homTop (peifferLift₁ h₁ h₂) = peifferLift₂ (homMid h₁) (homMid h₂)

namespace TwoCrossedModuleHom
section Basic
variable {L₁ H₁ G₁ L₂ H₂ G₂ L₃ H₃ G₃ : Type*}
  [Group L₁] [Group H₁] [Group G₁] [MulDistribMulAction G₁ L₁] [MulDistribMulAction G₁ H₁]
  [Group L₂] [Group H₂] [Group G₂] [MulDistribMulAction G₂ L₂] [MulDistribMulAction G₂ H₂]
  [Group L₃] [Group H₃] [Group G₃] [MulDistribMulAction G₃ L₃] [MulDistribMulAction G₃ H₃]
  {β₁ : L₁ →* H₁} {α₁ : H₁ →* G₁} {pl₁ : H₁ → H₁ → L₁}
  {β₂ : L₂ →* H₂} {α₂ : H₂ →* G₂} {pl₂ : H₂ → H₂ → L₂}
  {β₃ : L₃ →* H₃} {α₃ : H₃ →* G₃} {pl₃ : H₃ → H₃ → L₃}
@[simp, grind =] theorem comm_β (f : TwoCrossedModuleHom β₁ α₁ pl₁ β₂ α₂ pl₂) (l : L₁) :
    β₂ (f.homTop l) = f.homMid (β₁ l) := f.comm_β' l

@[simp, grind =] theorem comm_α (f : TwoCrossedModuleHom β₁ α₁ pl₁ β₂ α₂ pl₂) (h : H₁) :
    α₂ (f.homMid h) = f.homBot (α₁ h) := f.comm_α' h

@[simp, grind =] theorem homTop_smul (f : TwoCrossedModuleHom β₁ α₁ pl₁ β₂ α₂ pl₂) (g : G₁)
    (l : L₁) : f.homTop (g • l) = f.homBot g • f.homTop l := f.map_smul_top' g l

@[simp, grind =] theorem homMid_smul (f : TwoCrossedModuleHom β₁ α₁ pl₁ β₂ α₂ pl₂) (g : G₁)
    (h : H₁) : f.homMid (g • h) = f.homBot g • f.homMid h := f.map_smul_mid' g h

@[simp] theorem homTop_peifferLift (f : TwoCrossedModuleHom β₁ α₁ pl₁ β₂ α₂ pl₂) (h₁ h₂ : H₁) :
    f.homTop (pl₁ h₁ h₂) = pl₂ (f.homMid h₁) (f.homMid h₂) := f.map_peifferLift' h₁ h₂

/-- Identity morphism on `(β₁, α₁, pl₁)`. -/
@[expose] def id (β₁ : L₁ →* H₁) (α₁ : H₁ →* G₁) (pl₁ : H₁ → H₁ → L₁) :
    TwoCrossedModuleHom β₁ α₁ pl₁ β₁ α₁ pl₁ :=
  ⟨.id L₁, .id H₁, .id G₁, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp] theorem id_homTop : (id β₁ α₁ pl₁).homTop = MonoidHom.id L₁ := rfl

@[simp] theorem id_homMid : (id β₁ α₁ pl₁).homMid = MonoidHom.id H₁ := rfl

@[simp] theorem id_homBot : (id β₁ α₁ pl₁).homBot = MonoidHom.id G₁ := rfl

/-- Composition of morphisms of 2-crossed modules. -/
@[expose] def comp (g : TwoCrossedModuleHom β₂ α₂ pl₂ β₃ α₃ pl₃)
    (f : TwoCrossedModuleHom β₁ α₁ pl₁ β₂ α₂ pl₂) : TwoCrossedModuleHom β₁ α₁ pl₁ β₃ α₃ pl₃ :=
  ⟨g.homTop.comp f.homTop, g.homMid.comp f.homMid, g.homBot.comp f.homBot,
    fun l ↦ by simp only [MonoidHom.comp_apply, comm_β],
    fun h ↦ by simp only [MonoidHom.comp_apply, comm_α],
    fun x l ↦ by simp only [MonoidHom.comp_apply, homTop_smul],
    fun x h ↦ by simp only [MonoidHom.comp_apply, homMid_smul],
    fun h₁ h₂ ↦ by simp only [MonoidHom.comp_apply, homTop_peifferLift]⟩

@[simp] theorem comp_id (f : TwoCrossedModuleHom β₁ α₁ pl₁ β₂ α₂ pl₂) :
    f.comp (id β₁ α₁ pl₁) = f := by ext <;> rfl

@[simp] theorem id_comp (f : TwoCrossedModuleHom β₁ α₁ pl₁ β₂ α₂ pl₂) :
    (id β₂ α₂ pl₂).comp f = f := by ext <;> rfl

/-- Associativity of composition of `TwoCrossedModuleHom`s. -/
theorem comp_assoc {L₄ H₄ G₄ : Type*} [Group L₄] [Group H₄] [Group G₄]
    [MulDistribMulAction G₄ L₄] [MulDistribMulAction G₄ H₄]
    {β₄ : L₄ →* H₄} {α₄ : H₄ →* G₄} {pl₄ : H₄ → H₄ → L₄}
    (h : TwoCrossedModuleHom β₃ α₃ pl₃ β₄ α₄ pl₄) (g : TwoCrossedModuleHom β₂ α₂ pl₂ β₃ α₃ pl₃)
    (f : TwoCrossedModuleHom β₁ α₁ pl₁ β₂ α₂ pl₂) : (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Underlying morphism of base precrossed modules `α₁ → α₂`. -/
def toBaseCrossedModuleHom (f : TwoCrossedModuleHom β₁ α₁ pl₁ β₂ α₂ pl₂) : CrossedModuleHom α₁ α₂ :=
  ⟨f.homMid, f.homBot, f.comm_α, f.homMid_smul⟩

/-- Every `TwoCrossedModuleHom` intertwines Conduché's induced `H`-actions. -/
theorem homTop_twoCrossedInducedSMul (f : TwoCrossedModuleHom β₁ α₁ pl₁ β₂ α₂ pl₂) (h : H₁)
    (l : L₁) :
    f.homTop (twoCrossedInducedSMul β₁ pl₁ h l) =
      twoCrossedInducedSMul β₂ pl₂ (f.homMid h) (f.homTop l) := by
  rw [twoCrossedInducedSMul_def, twoCrossedInducedSMul_def, map_mul, f.homTop_peifferLift,
    map_inv, f.comm_β]

/-- Functorial morphism on Conduché's induced crossed modules `twoCrossedTopBdy`. -/
def toTopCrossedModuleHom [IsTwoCrossedModule β₁ α₁ pl₁] [IsTwoCrossedModule β₂ α₂ pl₂]
    (f : TwoCrossedModuleHom β₁ α₁ pl₁ β₂ α₂ pl₂) :
    CrossedModuleHom (twoCrossedTopBdy β₁ α₁ pl₁) (twoCrossedTopBdy β₂ α₂ pl₂) where
  homTop := (TwoCrossedTop.mulEquiv β₂ α₂ pl₂).symm.toMonoidHom.comp
    (f.homTop.comp (TwoCrossedTop.mulEquiv β₁ α₁ pl₁).toMonoidHom)
  homBot := f.homMid
  comm_bdy' x := f.comm_β (TwoCrossedTop.mulEquiv β₁ α₁ pl₁ x)
  map_smul' h x := TwoCrossedTop.ext <|
    f.homTop_twoCrossedInducedSMul h (TwoCrossedTop.mulEquiv β₁ α₁ pl₁ x)
end Basic
section EndMonoid
variable {L H G : Type*} [Group L] [Group H] [Group G]
  [MulDistribMulAction G L] [MulDistribMulAction G H]
  (β : L →* H) (α : H →* G) (pl : H → H → L)
/-- Endomorphism monoid structure on `TwoCrossedModuleHom β α pl β α pl`. -/
instance instMonoid : Monoid (TwoCrossedModuleHom β α pl β α pl) :=
  { one := id β α pl, mul := comp, one_mul := id_comp, mul_one := comp_id
    mul_assoc := fun _ _ _ ↦ rfl }

/-- Inhabited instance on endomorphisms via the identity morphism. -/
instance instInhabited : Inhabited (TwoCrossedModuleHom β α pl β α pl) := ⟨1⟩
end EndMonoid
end TwoCrossedModuleHom

/-- An equivalence (isomorphism) between 2-crossed module data `(β₁, α₁, peifferLift₁)` and
`(β₂, α₂, peifferLift₂)` consists of group isomorphisms `equivTop`, `equivMid`, `equivBot`
preserving boundaries, actions, and Peiffer liftings. -/
@[ext]
structure TwoCrossedModuleEquiv {L₁ H₁ G₁ L₂ H₂ G₂ : Type*}
    [Group L₁] [Group H₁] [Group G₁] [MulDistribMulAction G₁ L₁] [MulDistribMulAction G₁ H₁]
    [Group L₂] [Group H₂] [Group G₂] [MulDistribMulAction G₂ L₂] [MulDistribMulAction G₂ H₂]
    (β₁ : L₁ →* H₁) (α₁ : H₁ →* G₁) (peifferLift₁ : H₁ → H₁ → L₁)
    (β₂ : L₂ →* H₂) (α₂ : H₂ →* G₂) (peifferLift₂ : H₂ → H₂ → L₂) where
  /-- The top group isomorphism `L₁ ≃* L₂`. -/
  equivTop : L₁ ≃* L₂
  /-- The middle group isomorphism `H₁ ≃* H₂`. -/
  equivMid : H₁ ≃* H₂
  /-- The base group isomorphism `G₁ ≃* G₂`. -/
  equivBot : G₁ ≃* G₂
  /-- Compatibility with the top boundaries (`TwoCrossedModuleEquiv.comm_β`). -/
  comm_β' : ∀ l : L₁, β₂ (equivTop l) = equivMid (β₁ l)
  /-- Compatibility with the base boundaries (`TwoCrossedModuleEquiv.comm_α`). -/
  comm_α' : ∀ h : H₁, α₂ (equivMid h) = equivBot (α₁ h)
  /-- Equivariance on top groups (`TwoCrossedModuleEquiv.equivTop_smul`). -/
  map_smul_top' : ∀ (g : G₁) (l : L₁), equivTop (g • l) = equivBot g • equivTop l
  /-- Equivariance on middle groups (`TwoCrossedModuleEquiv.equivMid_smul`). -/
  map_smul_mid' : ∀ (g : G₁) (h : H₁), equivMid (g • h) = equivBot g • equivMid h
  /-- Compatibility with Peiffer liftings (`TwoCrossedModuleEquiv.equivTop_peifferLift`). -/
  map_peifferLift' : ∀ h₁ h₂ : H₁,
    equivTop (peifferLift₁ h₁ h₂) = peifferLift₂ (equivMid h₁) (equivMid h₂)

namespace TwoCrossedModuleEquiv
section Basic
variable {L₁ H₁ G₁ L₂ H₂ G₂ L₃ H₃ G₃ : Type*}
  [Group L₁] [Group H₁] [Group G₁] [MulDistribMulAction G₁ L₁] [MulDistribMulAction G₁ H₁]
  [Group L₂] [Group H₂] [Group G₂] [MulDistribMulAction G₂ L₂] [MulDistribMulAction G₂ H₂]
  [Group L₃] [Group H₃] [Group G₃] [MulDistribMulAction G₃ L₃] [MulDistribMulAction G₃ H₃]
  {β₁ : L₁ →* H₁} {α₁ : H₁ →* G₁} {pl₁ : H₁ → H₁ → L₁}
  {β₂ : L₂ →* H₂} {α₂ : H₂ →* G₂} {pl₂ : H₂ → H₂ → L₂}
  {β₃ : L₃ →* H₃} {α₃ : H₃ →* G₃} {pl₃ : H₃ → H₃ → L₃}
@[simp, grind =] theorem comm_β (e : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂) (l : L₁) :
    β₂ (e.equivTop l) = e.equivMid (β₁ l) := e.comm_β' l

@[simp, grind =] theorem comm_α (e : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂) (h : H₁) :
    α₂ (e.equivMid h) = e.equivBot (α₁ h) := e.comm_α' h

@[simp, grind =] theorem equivTop_smul (e : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂) (g : G₁)
    (l : L₁) : e.equivTop (g • l) = e.equivBot g • e.equivTop l := e.map_smul_top' g l

@[simp, grind =] theorem equivMid_smul (e : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂) (g : G₁)
    (h : H₁) : e.equivMid (g • h) = e.equivBot g • e.equivMid h := e.map_smul_mid' g h

@[simp] theorem equivTop_peifferLift (e : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂)
    (h₁ h₂ : H₁) : e.equivTop (pl₁ h₁ h₂) = pl₂ (e.equivMid h₁) (e.equivMid h₂) :=
  e.map_peifferLift' h₁ h₂

/-- Forgetful conversion of a `TwoCrossedModuleEquiv` into a `TwoCrossedModuleHom`. -/
def toTwoCrossedModuleHom (e : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂) :
    TwoCrossedModuleHom β₁ α₁ pl₁ β₂ α₂ pl₂ :=
  ⟨e.equivTop.toMonoidHom, e.equivMid.toMonoidHom, e.equivBot.toMonoidHom,
    e.comm_β, e.comm_α, e.equivTop_smul, e.equivMid_smul, e.equivTop_peifferLift⟩

/-- Upgrade a `TwoCrossedModuleHom` with bijective components to a `TwoCrossedModuleEquiv`. -/
noncomputable def ofBijective (f : TwoCrossedModuleHom β₁ α₁ pl₁ β₂ α₂ pl₂)
    (hTop : Function.Bijective f.homTop) (hMid : Function.Bijective f.homMid)
    (hBot : Function.Bijective f.homBot) : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂ :=
  ⟨.ofBijective f.homTop hTop, .ofBijective f.homMid hMid, .ofBijective f.homBot hBot,
    f.comm_β, f.comm_α, f.homTop_smul, f.homMid_smul, f.homTop_peifferLift⟩

/-- Identity equivalence of `(β₁, α₁, pl₁)`. -/
@[expose] def refl (β₁ : L₁ →* H₁) (α₁ : H₁ →* G₁) (pl₁ : H₁ → H₁ → L₁) :
    TwoCrossedModuleEquiv β₁ α₁ pl₁ β₁ α₁ pl₁ :=
  ⟨.refl L₁, .refl H₁, .refl G₁, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl⟩

/-- Inverse equivalence of a `TwoCrossedModuleEquiv`. -/
@[expose] def symm (e : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂) :
    TwoCrossedModuleEquiv β₂ α₂ pl₂ β₁ α₁ pl₁ where
  equivTop := e.equivTop.symm
  equivMid := e.equivMid.symm
  equivBot := e.equivBot.symm
  comm_β' l₂ := e.equivMid.injective <| by
    rw [← e.comm_β, e.equivTop.apply_symm_apply, e.equivMid.apply_symm_apply]
  comm_α' h₂ := e.equivBot.injective <| by
    rw [← e.comm_α, e.equivMid.apply_symm_apply, e.equivBot.apply_symm_apply]
  map_smul_top' g₂ l₂ := e.equivTop.injective <| by
    rw [e.equivTop_smul, e.equivTop.apply_symm_apply (g₂ • l₂),
      e.equivBot.apply_symm_apply g₂, e.equivTop.apply_symm_apply l₂]
  map_smul_mid' g₂ h₂ := e.equivMid.injective <| by
    rw [e.equivMid_smul, e.equivMid.apply_symm_apply (g₂ • h₂),
      e.equivBot.apply_symm_apply g₂, e.equivMid.apply_symm_apply h₂]
  map_peifferLift' h₁ h₂ := e.equivTop.injective <| by
    rw [e.equivTop_peifferLift, e.equivTop.apply_symm_apply, e.equivMid.apply_symm_apply,
      e.equivMid.apply_symm_apply]

/-- Diagrammatic composition of `TwoCrossedModuleEquiv`s. -/
@[expose] def trans (e₁ : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂)
    (e₂ : TwoCrossedModuleEquiv β₂ α₂ pl₂ β₃ α₃ pl₃) : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₃ α₃ pl₃ :=
  ⟨e₁.equivTop.trans e₂.equivTop, e₁.equivMid.trans e₂.equivMid, e₁.equivBot.trans e₂.equivBot,
    fun l ↦ by simp only [MulEquiv.trans_apply, comm_β],
    fun h ↦ by simp only [MulEquiv.trans_apply, comm_α],
    fun g l ↦ by simp only [MulEquiv.trans_apply, equivTop_smul],
    fun g h ↦ by simp only [MulEquiv.trans_apply, equivMid_smul],
    fun h₁ h₂ ↦ by simp only [MulEquiv.trans_apply, equivTop_peifferLift]⟩

@[simp] theorem symm_symm (e : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂) : e.symm.symm = e := rfl

@[simp] theorem refl_symm : (refl β₁ α₁ pl₁).symm = refl β₁ α₁ pl₁ := rfl

@[simp] theorem trans_refl (e : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂) :
    e.trans (refl β₂ α₂ pl₂) = e := by ext <;> rfl

@[simp] theorem refl_trans (e : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂) :
    (refl β₁ α₁ pl₁).trans e = e := by ext <;> rfl

@[simp] theorem self_trans_symm (e : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂) :
    e.trans e.symm = refl β₁ α₁ pl₁ := by
  ext
  · exact e.equivTop.symm_apply_apply _
  · exact e.equivMid.symm_apply_apply _
  · exact e.equivBot.symm_apply_apply _

@[simp] theorem symm_trans_self (e : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂) :
    e.symm.trans e = refl β₂ α₂ pl₂ := by
  ext
  · exact e.equivTop.apply_symm_apply _
  · exact e.equivMid.apply_symm_apply _
  · exact e.equivBot.apply_symm_apply _

/-- Underlying equivalence of base precrossed modules `α₁ ≃ α₂`. -/
def toBaseCrossedModuleEquiv (e : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂) :
    CrossedModuleEquiv α₁ α₂ := ⟨e.equivMid, e.equivBot, e.comm_α, e.equivMid_smul⟩

/-- Induced equivalence of Conduché's top crossed modules `twoCrossedTopBdy`. -/
def toTopCrossedModuleEquiv [IsTwoCrossedModule β₁ α₁ pl₁] [IsTwoCrossedModule β₂ α₂ pl₂]
    (e : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂) :
    CrossedModuleEquiv (twoCrossedTopBdy β₁ α₁ pl₁) (twoCrossedTopBdy β₂ α₂ pl₂) where
  equivTop := (TwoCrossedTop.mulEquiv β₁ α₁ pl₁).trans
    (e.equivTop.trans (TwoCrossedTop.mulEquiv β₂ α₂ pl₂).symm)
  equivBot := e.equivMid
  comm_bdy' x := e.comm_β (TwoCrossedTop.mulEquiv β₁ α₁ pl₁ x)
  map_smul' h x := TwoCrossedTop.ext <|
    e.toTwoCrossedModuleHom.homTop_twoCrossedInducedSMul h (TwoCrossedTop.mulEquiv β₁ α₁ pl₁ x)

/-- Push `IsTwoCrossedModule` forward along a `TwoCrossedModuleEquiv`. -/
theorem isTwoCrossedModule (e : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂)
    [IsTwoCrossedModule β₁ α₁ pl₁] : IsTwoCrossedModule β₂ α₂ pl₂ :=
  { e.toBaseCrossedModuleEquiv.isPrecrossedModule with
    comp_eq_one := fun l₂ ↦ by
      obtain ⟨l₁, rfl⟩ := e.equivTop.surjective l₂
      rw [e.comm_β, e.comm_α, IsTwoCrossedModule.α_β β₁ α₁ pl₁ l₁, map_one]
    β_smul := fun g₂ l₂ ↦ by
      obtain ⟨g₁, rfl⟩ := e.equivBot.surjective g₂; obtain ⟨l₁, rfl⟩ := e.equivTop.surjective l₂
      rw [← e.equivTop_smul, e.comm_β, IsTwoCrossedModule.β_smul (α := α₁) (peifferLift := pl₁),
        e.equivMid_smul, e.comm_β]
    smul_peifferLift := fun g₂ x₂ y₂ ↦ by
      obtain ⟨g₁, rfl⟩ := e.equivBot.surjective g₂
      obtain ⟨x₁, rfl⟩ := e.equivMid.surjective x₂; obtain ⟨y₁, rfl⟩ := e.equivMid.surjective y₂
      rw [← e.equivTop_peifferLift, ← e.equivTop_smul,
        IsTwoCrossedModule.smul_peifferLift (β := β₁) (α := α₁) (peifferLift := pl₁),
        e.equivTop_peifferLift, e.equivMid_smul, e.equivMid_smul]
    β_peifferLift := fun x₂ y₂ ↦ by
      obtain ⟨x₁, rfl⟩ := e.equivMid.surjective x₂; obtain ⟨y₁, rfl⟩ := e.equivMid.surjective y₂
      rw [← e.equivTop_peifferLift, e.comm_β,
        IsTwoCrossedModule.β_peifferLift (β := β₁) (α := α₁) (peifferLift := pl₁)]
      exact e.toBaseCrossedModuleEquiv.toCrossedModuleHom.homTop_peifferComm x₁ y₁
    peifferLift_β_β := fun u₂ v₂ ↦ by
      obtain ⟨u₁, rfl⟩ := e.equivTop.surjective u₂; obtain ⟨v₁, rfl⟩ := e.equivTop.surjective v₂
      rw [e.comm_β, e.comm_β, ← e.equivTop_peifferLift,
        IsTwoCrossedModule.peifferLift_β_β (β := β₁) (α := α₁) (peifferLift := pl₁),
        map_commutatorElement]
    peifferLift_mul_left := fun x₂ y₂ z₂ ↦ by
      obtain ⟨x₁, rfl⟩ := e.equivMid.surjective x₂; obtain ⟨y₁, rfl⟩ := e.equivMid.surjective y₂
      obtain ⟨z₁, rfl⟩ := e.equivMid.surjective z₂
      rw [← map_mul, ← e.equivTop_peifferLift,
        IsTwoCrossedModule.peifferLift_mul_left (β := β₁) (α := α₁) (peifferLift := pl₁),
        map_mul, e.equivTop_smul, ← e.comm_α, e.equivTop_peifferLift, e.equivTop_peifferLift,
        map_mul, map_mul, map_inv]
    peifferLift_mul_right := fun x₂ y₂ z₂ ↦ by
      obtain ⟨x₁, rfl⟩ := e.equivMid.surjective x₂; obtain ⟨y₁, rfl⟩ := e.equivMid.surjective y₂
      obtain ⟨z₁, rfl⟩ := e.equivMid.surjective z₂
      rw [← map_mul, ← e.equivTop_peifferLift,
        IsTwoCrossedModule.peifferLift_mul_right (β := β₁) (α := α₁) (peifferLift := pl₁),
        map_mul, map_mul, e.equivTop_peifferLift, e.equivTop_peifferLift, e.equivTop_peifferLift,
        map_inv, ← e.comm_β, e.equivTop_peifferLift, e.equivMid_smul, ← e.comm_α]
    peifferLift_β_mul := fun l₂ h₂ ↦ by
      obtain ⟨l₁, rfl⟩ := e.equivTop.surjective l₂; obtain ⟨h₁, rfl⟩ := e.equivMid.surjective h₂
      rw [e.comm_β, ← e.equivTop_peifferLift, ← e.equivTop_peifferLift, ← map_mul,
        IsTwoCrossedModule.peifferLift_β_mul (β := β₁) (α := α₁) (peifferLift := pl₁),
        map_mul, map_inv, e.equivTop_smul, ← e.comm_α] }

/-- `IsTwoCrossedModule` is invariant under `TwoCrossedModuleEquiv`. -/
theorem isTwoCrossedModule_iff (e : TwoCrossedModuleEquiv β₁ α₁ pl₁ β₂ α₂ pl₂) :
    IsTwoCrossedModule β₁ α₁ pl₁ ↔ IsTwoCrossedModule β₂ α₂ pl₂ :=
  ⟨fun _ ↦ e.isTwoCrossedModule, fun _ ↦ e.symm.isTwoCrossedModule⟩
end Basic
section AutGroup
variable {L H G : Type*} [Group L] [Group H] [Group G]
  [MulDistribMulAction G L] [MulDistribMulAction G H]
  (β : L →* H) (α : H →* G) (pl : H → H → L)
/-- Automorphism group structure on `TwoCrossedModuleEquiv β α pl β α pl` (`e₁ * e₂ = e₂.trans e₁`).
-/
instance instGroup : Group (TwoCrossedModuleEquiv β α pl β α pl) :=
  { one := refl β α pl, mul := fun e₁ e₂ ↦ e₂.trans e₁, inv := symm, mul_assoc := fun _ _ _ ↦ rfl
    one_mul := fun _ ↦ rfl, mul_one := fun _ ↦ rfl, inv_mul_cancel := self_trans_symm }

/-- Inhabited instance on automorphisms via the identity equivalence. -/
instance instInhabited : Inhabited (TwoCrossedModuleEquiv β α pl β α pl) := ⟨1⟩
end AutGroup
end TwoCrossedModuleEquiv

/-! ### 4. Homotopy Invariants, Subgroup Structure, and Trivial-Peiffer Characterization -/

namespace IsTwoCrossedModule
section HomotopyInvariants
variable {L H G : Type*} [Group L] [Group H] [Group G]
  [MulDistribMulAction G L] [MulDistribMulAction G H]
/-- In any 2-crossed module, $\pi_3 = \ker(\beta)$ lies in the center $Z(L)$ of $L$. -/
theorem ker_β_le_center (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] : β.ker ≤ Subgroup.center L := fun k hk ↦
  Subgroup.mem_center_iff.mpr fun l ↦ by
    have hc : ⁅l, k⁆ = 1 := by
      rw [← peifferLift_β_β (β := β) (α := α) (peifferLift := peifferLift) l k,
        MonoidHom.mem_ker.mp hk, peifferLift_one_right β α peifferLift]
    exact commutatorElement_eq_one_iff_mul_comm.mp hc

/-- Every element of $\ker(\beta)$ commutes with every element of $L$. -/
theorem commute_of_mem_ker_β {β : L →* H} (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] {k : L} (hk : k ∈ β.ker) (l : L) : Commute k l :=
  (Subgroup.mem_center_iff.mp (ker_β_le_center β α peifferLift hk) l).symm

/-- Explicit commutativity $k \ell = \ell k$ for $k \in \ker(\beta)$ and $\ell \in L$. -/
theorem mul_comm_of_mem_ker_β {β : L →* H} (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] {k : L} (hk : k ∈ β.ker) (l : L) : k * l = l * k :=
  commute_of_mem_ker_β α peifferLift hk l

/-- Canonical abelian group structure on $\pi_3 = \ker(\beta)$ for a 2-crossed module. -/
@[instance_reducible]
def commGroupKer (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] : CommGroup β.ker :=
  { (inferInstance : Group β.ker) with
    mul_comm := fun a b ↦ Subtype.ext (mul_comm_of_mem_ker_β α peifferLift a.2 (b : L)) }

/-- Triviality of the mixed commutator subgroup $[L, \ker(\beta)] = \bot$. -/
theorem commutator_ker_β_eq_bot (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] : ⁅(⊤ : Subgroup L), β.ker⁆ = ⊥ :=
  Subgroup.commutator_top_left_eq_bot_iff_le_center.mpr (ker_β_le_center β α peifferLift)

/-- The third homotopy group $\ker(\beta)$ is $G$-invariant. -/
theorem smul_mem_ker_β {β : L →* H} (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (g : G) {k : L} (hk : k ∈ β.ker) : g • k ∈ β.ker := by
  rw [MonoidHom.mem_ker] at hk ⊢; rw [β_smul (α := α) (peifferLift := peifferLift), hk, smul_one]

/-- By (2CM4), every `h : H` acts trivially through `α` on `k ∈ β.ker`: `α h • k = k`. -/
theorem α_smul_of_mem_ker_β {β : L →* H} (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (h : H) {k : L} (hk : k ∈ β.ker) : α h • k = k := by
  have hbm := peifferLift_β_mul (β := β) (α := α) (peifferLift := peifferLift) k h
  rw [MonoidHom.mem_ker.mp hk, peifferLift_one_left β α peifferLift,
    peifferLift_one_right β α peifferLift, mul_one] at hbm
  exact (mul_inv_eq_one.mp hbm.symm).symm

/-- Elements in `α.range` act trivially on `π₃ = ker(β)`. -/
theorem range_α_smul_of_mem_ker_β {β : L →* H} (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] {g : G} (hg : g ∈ α.range) {k : L} (hk : k ∈ β.ker) :
    g • k = k := by
  rcases hg with ⟨h, rfl⟩; exact α_smul_of_mem_ker_β α peifferLift h hk

/-- Complex containment $\mathrm{im}(\beta) \le \ker(\alpha)$ in any 2-crossed module. -/
theorem range_β_le_ker_α (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] : β.range ≤ α.ker := by
  rintro _ ⟨l, rfl⟩; exact MonoidHom.mem_ker.mpr (α_β β α peifferLift l)

/-- Normality of $\mathrm{im}(\alpha)$ in $G$ for any 2-crossed module. -/
theorem range_α_normal (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] : α.range.Normal :=
  IsPrecrossedModule.rangeNormal (bdy := α)

/-- Every Peiffer commutator of `α` lies in `β.range`, so `peifferSubgroup α ≤ β.range`. -/
theorem peifferSubgroup_le_range_β (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] : peifferSubgroup α ≤ β.range :=
  peifferSubgroup_le_iff.mpr fun h₁ h₂ ↦ ⟨peifferLift h₁ h₂, β_peifferLift (α := α) h₁ h₂⟩

/-- Whenever `β = 1` in a 2-crossed module, the base `α : H →* G` is a crossed module. -/
theorem isCrossedModule_of_β_eq_one {β : L →* H} (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (hβ : β = 1) : IsCrossedModule α := by
  rw [← peifferSubgroup_eq_bot_iff, eq_bot_iff]
  refine (peifferSubgroup_le_range_β β α peifferLift).trans ?_
  rw [hβ, MonoidHom.range_one]

/-- In any 2-crossed module, `β.range` is a normal subgroup of `H`. -/
theorem range_β_normal (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] : β.range.Normal :=
  ⟨fun x hx h ↦ by
    rcases hx with ⟨l, rfl⟩
    exact ⟨twoCrossedInducedSMul β peifferLift h l, β_twoCrossedInducedSMul β α peifferLift h l⟩⟩

/-- In any 2-crossed module, `β.range` is $G$-invariant. -/
theorem smul_mem_range_β (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] (g : G) {h : H} (hh : h ∈ β.range) :
    g • h ∈ β.range := by
  rcases hh with ⟨l, rfl⟩; exact ⟨g • l, β_smul (α := α) (peifferLift := peifferLift) g l⟩

/-- Commutators of elements of $\ker(\alpha)$ lie in $\mathrm{im}(\beta)$. -/
theorem commutatorElement_mem_range_β {β : L →* H} {α : H →* G} (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] {k₁ k₂ : H} (hk₁ : k₁ ∈ α.ker) :
    ⁅k₁, k₂⁆ ∈ β.range := ⟨peifferLift k₁ k₂, β_peifferLift_of_mem_ker hk₁ k₂⟩

/-- Subgroup commutator containment $[\ker(\alpha), \ker(\alpha)] \le \mathrm{im}(\beta)$. -/
theorem commutator_ker_α_le_range_β (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] : ⁅α.ker, α.ker⁆ ≤ β.range :=
  Subgroup.commutator_le.mpr fun _ hk₁ _ _ ↦ commutatorElement_mem_range_β peifferLift hk₁

/-- Normal subgroup `(β.range).subgroupOf α.ker` of `α.ker` in a 2-crossed module. -/
theorem normal_range_β_subgroupOf_ker_α (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] : (β.range.subgroupOf α.ker).Normal :=
  let _ : β.range.Normal := range_β_normal β α peifferLift
  Subgroup.normal_subgroupOf

/-- The second homotopy group $\pi_2(\beta, \alpha) := \ker(\alpha) / \mathrm{im}(\beta)$ of a
2-crossed module. -/
@[expose, nolint unusedArguments]
def PiTwo (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] : Type _ := α.ker ⧸ β.range.subgroupOf α.ker

/-- Canonical abelian group structure on $\pi_2(\beta, \alpha) = \ker(\alpha) / \mathrm{im}(\beta)$.
-/
instance instCommGroupPiTwo (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] : CommGroup (PiTwo β α peifferLift) :=
  let _ : (β.range.subgroupOf α.ker).Normal := normal_range_β_subgroupOf_ker_α β α peifferLift
  { QuotientGroup.Quotient.group (β.range.subgroupOf α.ker) with
    mul_comm := fun x y ↦ QuotientGroup.induction_on x fun k₁ ↦
      QuotientGroup.induction_on y fun k₂ ↦ by
        change QuotientGroup.mk (s := β.range.subgroupOf α.ker) (k₁ * k₂) =
          QuotientGroup.mk (s := β.range.subgroupOf α.ker) (k₂ * k₁)
        rw [QuotientGroup.eq]
        change (((k₁ * k₂)⁻¹ * (k₂ * k₁) : α.ker) : H) ∈ β.range
        have hcomm : (((k₁ * k₂)⁻¹ * (k₂ * k₁) : α.ker) : H) = ⁅((k₂ : H))⁻¹, ((k₁ : H))⁻¹⁆ := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, commutatorElement_def]; group
        rw [hcomm]; exact commutatorElement_mem_range_β peifferLift (inv_mem k₂.2) }

/-- Quotient homomorphism $\ker(\alpha) \to_* \pi_2(\beta, \alpha)$. -/
@[expose] def mkPiTwo (β : L →* H) (α : H →* G) (peifferLift : H → H → L)
    [IsTwoCrossedModule β α peifferLift] : α.ker →* PiTwo β α peifferLift :=
  let _ : (β.range.subgroupOf α.ker).Normal := normal_range_β_subgroupOf_ker_α β α peifferLift
  QuotientGroup.mk' (β.range.subgroupOf α.ker)
end HomotopyInvariants
end IsTwoCrossedModule

section TrivialPeifferLift
variable {L H G : Type*} [Group L] [Group H] [Group G]
  [MulDistribMulAction G L] [MulDistribMulAction G H]
/-- Characterization of 2-crossed modules with trivial Peiffer lifting `1 : H → H → L`:
`(β, α, 1)` is a 2-crossed module iff `α` is a crossed module, `α ∘ β = 1`, `β` is `G`-equivariant,
`L` is commutative, and `α.range` acts trivially on `L` (matching a length-2 crossed complex). -/
theorem isTwoCrossedModule_peifferLift_one_iff {β : L →* H} {α : H →* G} :
    IsTwoCrossedModule β α (1 : H → H → L) ↔ IsCrossedModule α ∧ (∀ l : L, α (β l) = 1) ∧
      (∀ (g : G) (l : L), β (g • l) = g • β l) ∧ (∀ l₁ l₂ : L, l₁ * l₂ = l₂ * l₁) ∧
      (∀ (l : L) (h : H), α h • l = l) := by
  rw [isTwoCrossedModule_iff, isCrossedModule_iff]
  refine ⟨fun ⟨hpre, hc, hbs, _, hbp, hbb, _, _, hbm⟩ ↦ ⟨⟨hpre.bdy_smul, fun h₁ h₂ ↦ ?_⟩, hc, hbs,
      fun l₁ l₂ ↦ ?_, fun l h ↦ ?_⟩,
    fun ⟨⟨hbdy, hpeiff⟩, hc, hbs, hcomm, htriv⟩ ↦ ⟨⟨hbdy⟩, hc, hbs, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact peifferComm_eq_one_iff.mp ((hbp h₁ h₂).symm.trans (map_one β))
  · exact commutatorElement_eq_one_iff_mul_comm.mp (hbb l₁ l₂).symm
  · have h1 := hbm l h
    simp only [Pi.one_apply, mul_one] at h1
    exact (mul_inv_eq_one.mp h1.symm).symm
  · intro g _ _; simp only [Pi.one_apply, smul_one]
  · intro h₁ h₂; simp only [Pi.one_apply, map_one]
    exact (peifferComm_eq_one_iff.mpr (hpeiff h₁ h₂)).symm
  · intro l₁ l₂; simp only [Pi.one_apply]
    exact (commutatorElement_eq_one_iff_mul_comm.mpr (hcomm l₁ l₂)).symm
  · intro _ _ _; simp only [Pi.one_apply, smul_one, mul_one]
  · intro _ _ _; simp only [Pi.one_apply, mul_one]
  · intro l h; simp only [Pi.one_apply, mul_one, htriv l h, mul_inv_cancel]
end TrivialPeifferLift

/-- When `M` is commutative, `α` is a crossed module, and `α.range` acts trivially on `M`, any
`G`-equivariant homomorphism `β` annihilated by `α` forms a 2-crossed module with trivial Peiffer
lifting `1`. -/
theorem IsCrossedModule.isTwoCrossedModule_one_peifferLift {M H G : Type*} [CommGroup M] [Group H]
    [Group G] [MulDistribMulAction G M] [MulDistribMulAction G H] {β : M →* H} {α : H →* G}
    [IsCrossedModule α] (hcomp : ∀ m : M, α (β m) = 1)
    (hsmul : ∀ (g : G) (m : M), β (g • m) = g • β m)
    (htriv : ∀ (m : M) (h : H), α h • m = m) :
    IsTwoCrossedModule β α (1 : H → H → M) :=
  isTwoCrossedModule_peifferLift_one_iff.mpr ⟨inferInstance, hcomp, hsmul, mul_comm, htriv⟩

/-! ### 5. Canonical Families and Separation Witnesses -/

section PUnitInclusion
universe u
variable {H G : Type*} [Group H] [Group G] [MulDistribMulAction G H]
/-- With `L = PUnit`, `(1 : PUnit →* H, α, 1)` is a 2-crossed module if and only if `α : H →* G`
is a crossed module. -/
theorem isTwoCrossedModule_punit_iff {α : H →* G} :
    IsTwoCrossedModule (1 : PUnit.{u + 1} →* H) α 1 ↔ IsCrossedModule α := by
  rw [isTwoCrossedModule_peifferLift_one_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ map_one α, fun g _ ↦ ?_, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl⟩⟩
  simp only [MonoidHom.one_apply, smul_one]

/-- Every crossed module `α : H →* G` canonically defines a 2-crossed module with `L = PUnit`,
`β = 1`, and `peifferLift = 1`. -/
instance IsCrossedModule.instIsTwoCrossedModulePUnit (α : H →* G) [IsCrossedModule α] :
    IsTwoCrossedModule (1 : PUnit.{u + 1} →* H) α 1 :=
  isTwoCrossedModule_punit_iff.mpr inferInstance
end PUnitInclusion

section ConjCommutatorTwoCrossedModule
attribute [local instance high] Group.conjMulDistribMulAction
/-- Every group `G` defines a 2-crossed module `(G, G, G; MonoidHom.id G, 1, MulAut.conj, ⁅·, ·⁆)`
lifting the commutator obstruction of `1 : G →* G`. -/
theorem Group.isTwoCrossedModule_id_one_commutator (G : Type*) [Group G] :
    IsTwoCrossedModule (MonoidHom.id G) (1 : G →* G) (fun g₁ g₂ : G ↦ ⁅g₁, g₂⁆) where
  comp_eq_one _ := rfl
  β_smul _ _ := rfl
  smul_peifferLift g h₁ h₂ := map_commutatorElement (MulAut.conj g) h₁ h₂
  β_peifferLift h₁ h₂ := (peifferComm_one h₁ h₂).symm
  peifferLift_β_β _ _ := rfl
  peifferLift_mul_left h₁ h₂ h₃ := by
    change ⁅h₁ * h₂, h₃⁆ = ⁅h₁, h₂ * h₃ * h₂⁻¹⁆ * (1 * ⁅h₂, h₃⁆ * 1⁻¹)
    simp only [commutatorElement_def]; group
  peifferLift_mul_right h₁ h₂ h₃ := by
    change ⁅h₁, h₂ * h₃⁆ = ⁅h₁, h₂⁆ * ⁅h₁, h₃⁆ * ⁅⁅h₁, h₃⁆⁻¹, 1 * h₂ * 1⁻¹⁆
    simp only [commutatorElement_def]; group
  peifferLift_β_mul l h := by
    change ⁅l, h⁆ * ⁅h, l⁆ = l * (1 * l * 1⁻¹)⁻¹
    simp only [commutatorElement_def]; group

/-- On `(G, G, G; MonoidHom.id G, 1, MulAut.conj, ⁅·, ·⁆)`, Conduché's induced action of `G` on
itself equals left conjugation `h * l * h⁻¹`. -/
@[simp] theorem Group.twoCrossedInducedSMul_id_commutator {G : Type*} [Group G] (h l : G) :
    twoCrossedInducedSMul (MonoidHom.id G) (fun g₁ g₂ : G ↦ ⁅g₁, g₂⁆) h l = h * l * h⁻¹ := by
  rw [twoCrossedInducedSMul_def, MonoidHom.id_apply, commutatorElement_def]; group

/-- On `Equiv.Perm (Fin 3)`, the commutator Peiffer lifting `fun g₁ g₂ ↦ ⁅g₁, g₂⁆` is nontrivial. -/
theorem commutator_peifferLift_perm_fin3_ne_one :
    (fun g₁ g₂ : Equiv.Perm (Fin 3) ↦ ⁅g₁, g₂⁆) ≠ 1 := fun h ↦
  NonabelianExteriorSquare.commutator_swap_fin3_ne_one
    (congrFun (congrFun h (Equiv.swap 0 1)) (Equiv.swap 1 2))

/-- Under `Group.conjMulDistribMulAction`, `1 : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)` is not a
crossed module. -/
theorem not_isCrossedModule_one_conj_perm_fin3 :
    ¬ IsCrossedModule (1 : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) := by
  rw [isCrossedModule_one_iff]
  exact fun h ↦ NonabelianExteriorSquare.commutator_swap_fin3_ne_one
    (commutatorElement_eq_one_iff_mul_comm.mpr (h (Equiv.swap 0 1) (Equiv.swap 1 2)))

/-- `Equiv.Perm (Fin 3)` forms a 2-crossed module via `(id, 1, MulAut.conj, ⁅·, ·⁆)`. -/
theorem isTwoCrossedModule_id_one_commutator_perm_fin3 :
    IsTwoCrossedModule (MonoidHom.id (Equiv.Perm (Fin 3)))
      (1 : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3))
      (fun g₁ g₂ : Equiv.Perm (Fin 3) ↦ ⁅g₁, g₂⁆) :=
  Group.isTwoCrossedModule_id_one_commutator (Equiv.Perm (Fin 3))

/-- Concrete separation witness on $S_3$: there exists a 2-crossed module with nontrivial Peiffer
lifting whose base precrossed module is not a crossed module. -/
theorem exists_isTwoCrossedModule_not_isCrossedModule_perm_fin3 :
    ∃ (β α : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3))
      (peifferLift : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3)),
      IsTwoCrossedModule β α peifferLift ∧ peifferLift ≠ 1 ∧ ¬ IsCrossedModule α :=
  ⟨MonoidHom.id _, 1, fun g₁ g₂ ↦ ⁅g₁, g₂⁆, isTwoCrossedModule_id_one_commutator_perm_fin3,
    commutator_peifferLift_perm_fin3_ne_one, not_isCrossedModule_one_conj_perm_fin3⟩
end ConjCommutatorTwoCrossedModule

namespace IsTwoCrossedModule
section RingHeisenberg
attribute [local instance] TauCeti.trivialMulDistribMulAction
universe v
private lemma punit_smul_eq {M : Type*} (g : PUnit.{v + 1}) (m : M) :
    (g • m : M) = m := rfl

/-- Horizontal abelianization projection `Group.MatrixHeisenbergGroup 1 R →* Multiplicative (R × R)`
sending `(a, b, c)` to `(a 0, b 0)`. -/
@[expose] def heisenbergProj (R : Type*) [Ring R] :
    Group.MatrixHeisenbergGroup 1 R →* Multiplicative (R × R) where
  toFun g := .ofAdd (g.a 0, g.b 0)
  map_one' := rfl
  map_mul' g h := by
    change Multiplicative.ofAdd ((g * h).a 0, (g * h).b 0) =
      Multiplicative.ofAdd (g.a 0, g.b 0) * Multiplicative.ofAdd (h.a 0, h.b 0)
    rw [← ofAdd_add]
    simp only [Group.MatrixHeisenbergGroup.mul_a, Group.MatrixHeisenbergGroup.mul_b,
      Pi.add_apply, Prod.mk_add_mk]
variable {R : Type*} [Ring R]
/-- Definitional formula for `IsTwoCrossedModule.heisenbergProj`. -/
lemma heisenbergProj_def (g : Group.MatrixHeisenbergGroup 1 R) :
    heisenbergProj R g = .ofAdd (g.a 0, g.b 0) := rfl

@[simp, grind =] theorem heisenbergProj_apply (g : Group.MatrixHeisenbergGroup 1 R) :
    heisenbergProj R g = .ofAdd (g.a 0, g.b 0) := rfl

/-- Alternating bilinear Peiffer lifting `Multiplicative (R × R) → Multiplicative (R × R) →
Group.MatrixHeisenbergGroup 1 R` sending `(x₁, y₁), (x₂, y₂)` to `(0, 0, x₁ * y₂ - x₂ * y₁)`. -/
@[expose] def heisenbergPeifferLift (u v : Multiplicative (R × R)) :
    Group.MatrixHeisenbergGroup 1 R :=
  ⟨0, 0, u.toAdd.1 * v.toAdd.2 - v.toAdd.1 * u.toAdd.2⟩

/-- Definitional formula for `IsTwoCrossedModule.heisenbergPeifferLift`. -/
lemma heisenbergPeifferLift_def (u v : Multiplicative (R × R)) :
    heisenbergPeifferLift u v = ⟨0, 0, u.toAdd.1 * v.toAdd.2 - v.toAdd.1 * u.toAdd.2⟩ := rfl

@[simp, grind =] theorem heisenbergPeifferLift_ofAdd (p q : R × R) :
    heisenbergPeifferLift (Multiplicative.ofAdd p) (Multiplicative.ofAdd q) =
      ⟨0, 0, p.1 * q.2 - q.1 * p.2⟩ := rfl

@[simp] theorem heisenbergPeifferLift_a (u v : Multiplicative (R × R)) :
    (heisenbergPeifferLift u v).a = 0 := rfl

@[simp] theorem heisenbergPeifferLift_b (u v : Multiplicative (R × R)) :
    (heisenbergPeifferLift u v).b = 0 := rfl

@[simp] theorem heisenbergPeifferLift_c (u v : Multiplicative (R × R)) :
    (heisenbergPeifferLift u v).c = u.toAdd.1 * v.toAdd.2 - v.toAdd.1 * u.toAdd.2 := rfl

/-- The Heisenberg Peiffer lifting lands in the kernel of `IsTwoCrossedModule.heisenbergProj`. -/
@[grind =] theorem heisenbergProj_heisenbergPeifferLift (u v : Multiplicative (R × R)) :
    heisenbergProj R (heisenbergPeifferLift u v) = 1 := by
  rw [heisenbergProj_apply, heisenbergPeifferLift_a, heisenbergPeifferLift_b]; rfl

/-- The base homomorphism `1 : Multiplicative (R × R) →* PUnit` of the Heisenberg 2-crossed module
is a crossed module under the trivial `PUnit`-action. -/
theorem isCrossedModule_one_punit_multiplicative :
    IsCrossedModule (1 : Multiplicative (R × R) →* PUnit.{v + 1}) := inferInstance

/-- Discrete Heisenberg 2-crossed module
`Group.MatrixHeisenbergGroup 1 R →* Multiplicative (R × R) →* PUnit` over any associative ring
`R` (in particular any commutative ring `R`). -/
instance instIsTwoCrossedModuleHeisenberg :
    IsTwoCrossedModule (heisenbergProj R)
      (1 : Multiplicative (R × R) →* PUnit.{v + 1}) (heisenbergPeifferLift (R := R)) where
  comp_eq_one _ := rfl
  β_smul g l := by rw [punit_smul_eq g l, punit_smul_eq g (heisenbergProj R l)]
  smul_peifferLift g u v := by
    rw [punit_smul_eq g (heisenbergPeifferLift u v), punit_smul_eq g u, punit_smul_eq g v]
  β_peifferLift u v := by rw [heisenbergProj_heisenbergPeifferLift, peifferComm_eq_one]
  peifferLift_β_β a b := by
    rw [heisenbergProj_apply, heisenbergProj_apply, heisenbergPeifferLift_ofAdd,
      Group.MatrixHeisenbergGroup.commutatorElement_eq, Fin.sum_univ_one]
  peifferLift_mul_left u v w := by
    rw [punit_smul_eq _ (heisenbergPeifferLift v w), mul_comm v w, mul_inv_cancel_right]
    ext i
    · simp only [heisenbergPeifferLift_a, Group.MatrixHeisenbergGroup.mul_a, zero_add]
    · simp only [heisenbergPeifferLift_b, Group.MatrixHeisenbergGroup.mul_b, zero_add]
    · simp only [heisenbergPeifferLift_c, heisenbergPeifferLift_a,
        Group.MatrixHeisenbergGroup.mul_c, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero, toAdd_mul, Prod.fst_add, Prod.snd_add, add_mul, mul_add]
      abel
  peifferLift_mul_right u v w := by
    rw [heisenbergProj_heisenbergPeifferLift, inv_one, punit_smul_eq _ v]
    ext i
    · simp only [heisenbergPeifferLift_a, Group.MatrixHeisenbergGroup.mul_a, zero_add]
    · simp only [heisenbergPeifferLift_b, Group.MatrixHeisenbergGroup.mul_b, zero_add]
    · simp only [heisenbergPeifferLift_c, heisenbergPeifferLift_a, heisenbergPeifferLift_b,
        Group.MatrixHeisenbergGroup.mul_a, Group.MatrixHeisenbergGroup.mul_c, Pi.zero_apply,
        zero_mul, mul_zero, Finset.sum_const_zero, add_zero, toAdd_mul, toAdd_one, Prod.fst_add,
        Prod.snd_add, Prod.fst_zero, Prod.snd_zero, mul_add, add_mul, sub_zero]
      abel
  peifferLift_β_mul l u := by
    rw [punit_smul_eq _ l]
    ext i
    · simp only [Group.MatrixHeisenbergGroup.mul_a, heisenbergPeifferLift_a, zero_add,
        mul_inv_cancel, Group.MatrixHeisenbergGroup.one_a]
    · simp only [Group.MatrixHeisenbergGroup.mul_b, heisenbergPeifferLift_b, zero_add,
        mul_inv_cancel, Group.MatrixHeisenbergGroup.one_b]
    · simp only [Group.MatrixHeisenbergGroup.mul_c, heisenbergPeifferLift_c,
        heisenbergPeifferLift_a, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        heisenbergProj_apply, toAdd_ofAdd, mul_inv_cancel, Group.MatrixHeisenbergGroup.one_c]
      abel

/-- Explicit formula for Conduché's induced action of `Multiplicative (R × R)` on
`Group.MatrixHeisenbergGroup 1 R`: `(u₁, u₂) •' (a, b, c) = (a, b, c + u₁ * b 0 - a 0 * u₂)`. -/
@[simp, grind =] theorem twoCrossedInducedSMul_heisenberg
    (u : Multiplicative (R × R)) (g : Group.MatrixHeisenbergGroup 1 R) :
    twoCrossedInducedSMul (heisenbergProj R)
      (heisenbergPeifferLift (R := R)) u g =
      ⟨g.a, g.b, g.c + u.toAdd.1 * g.b 0 - g.a 0 * u.toAdd.2⟩ := by
  rw [twoCrossedInducedSMul_def]
  ext i <;> simp only [Group.MatrixHeisenbergGroup.mul_a, Group.MatrixHeisenbergGroup.mul_b,
    Group.MatrixHeisenbergGroup.mul_c, heisenbergPeifferLift_a, heisenbergPeifferLift_b,
    heisenbergPeifferLift_c, heisenbergProj_apply, ← ofAdd_neg, toAdd_ofAdd, Prod.fst_neg,
    Prod.snd_neg, neg_mul, mul_neg, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  abel

/-- Over any nontrivial ring `R`, `IsTwoCrossedModule.heisenbergPeifferLift` is nontrivial
(`≠ 1`). -/
theorem heisenbergPeifferLift_ne_one [Nontrivial R] :
    (heisenbergPeifferLift (R := R)) ≠ 1 := fun h ↦ by
  have h1 := congrArg Group.MatrixHeisenbergGroup.c
    (congrFun (congrFun h (.ofAdd (1, 0))) (.ofAdd (0, 1)))
  simp only [heisenbergPeifferLift_ofAdd, mul_one, mul_zero, sub_zero, Pi.one_apply,
    Group.MatrixHeisenbergGroup.one_c] at h1
  exact one_ne_zero h1

/-- Over `ℤ`, `IsTwoCrossedModule.heisenbergPeifferLift` is nontrivial (`≠ 1`). -/
theorem heisenbergPeifferLift_int_ne_one : (heisenbergPeifferLift (R := ℤ)) ≠ 1 :=
  heisenbergPeifferLift_ne_one
end RingHeisenberg
end IsTwoCrossedModule

section HeisenbergSeparationWitness
attribute [local instance] TauCeti.trivialMulDistribMulAction
/-- Cohomological separation witness over `ℤ`: the discrete integer Heisenberg 2-crossed module has
base `(Multiplicative (ℤ × ℤ), PUnit)` that is already a crossed module (`IsCrossedModule α`), yet
its Peiffer lifting is nontrivial (`peifferLift ≠ 1`). -/
theorem exists_isCrossedModule_and_nontrivial_peifferLift_int :
    ∃ (peifferLift :
        Multiplicative (ℤ × ℤ) → Multiplicative (ℤ × ℤ) → Group.MatrixHeisenbergGroup 1 ℤ),
      IsTwoCrossedModule (IsTwoCrossedModule.heisenbergProj ℤ)
        (1 : Multiplicative (ℤ × ℤ) →* PUnit) peifferLift ∧
      IsCrossedModule (1 : Multiplicative (ℤ × ℤ) →* PUnit) ∧
      peifferLift ≠ 1 :=
  ⟨IsTwoCrossedModule.heisenbergPeifferLift, inferInstance, inferInstance,
    IsTwoCrossedModule.heisenbergPeifferLift_int_ne_one⟩
end HeisenbergSeparationWitness

end PaperLib
