module

public import PaperLib.LinearAlgebra.IntegralLattice.WeylQuadratic.ChernJet
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Type `A₃²` Character Lattices and Weyl-Invariant Quadratic Quotients

For `μ = {(λ₁, λ₂) ∈ (μ₄)² | λ₁² λ₂² = 1}` inside the center of `SL₄ × SL₄ ⊂ GL₄ × GL₄`, let
`G = (GL₄ × GL₄) / μ` and `H = (SL₄ × SL₄) / μ`. This module formalizes:

1. **Character lattices and explicit `ℤ`-bases**: `T_G^* ≤ ℤ⁴ × ℤ⁴` (`typeA3SqGLCharLattice`) with
   its `8`-element `ℤ`-basis (`typeA3SqGLCharBasis`), the restriction homomorphism `typeA3SqGLToSL`
   surjecting onto `T_H^* ≤ ℤ³ × ℤ³` (`typeA3SqCharLattice`, `map_typeA3SqGLCharLattice`), and the
   explicit `6`-element `ℤ`-basis
   `{x̄₁ - x̄₂, x̄₁ - x̄₃, ȳ₁ - ȳ₂, ȳ₁ - ȳ₃, 2 x̄₁ + 2 ȳ₁, 2 x̄₁ - 2 ȳ₁}`
   (`typeA3SqCharBasis`).
2. **Weyl invariance and exact `S²(T_H^*)^W` presentation**: the `S₄ × S₄` Weyl action
   `typeA3SqWeylAction` on `ℤ[x̄₁, x̄₂, x̄₃, ȳ₁, ȳ₂, ȳ₃]`, invariance of `q₁`, `q₂`, and
   `a q₁ + b q₂` (`typeA3SqWeylAction_quad1`, `typeA3SqWeylAction_quad2`,
   `typeA3SqWeylAction_quad`), explicit
   degree-`2` polynomial expansions in the `T_H^*`-basis (`typeA3SqTwoQ1AddSixQ2_basis_expansion`,
   `typeA3SqFourQ1AddFourQ2_basis_expansion`), and the congruence and closure presentations
   `S²(T_H^*)^W = {(a, b) | 8 ∣ a + b ∧ 4 ∣ a - b} = ⟨4 q₁ + 4 q₂, 2 q₁ + 6 q₂⟩`
   (`mem_typeA3SqWeylQuadSubgroup_iff`, `typeA3SqWeylQuadSubgroup_eq_closure`).
3. **Second Chern class image and canonical quotient**: `ChernJet` realizations of `SL₄`
   fundamental and exterior-square representations (`sl4FundamentalChernJet`, `sl4Wedge2ChernJet`)
   yielding `-8 q₁`, `-12 q₁ - 12 q₂`, and `-16 q₁ - 16 q₂`, the exact closure and congruence
   characterizations `Im(c₂) = ⟨8 q₁, 4 q₁ + 4 q₂⟩ = {(a, b) | 4 ∣ a ∧ 4 ∣ b ∧ 8 ∣ a + b}`
   (`typeA3SqChernImage_eq_closure`, `mem_typeA3SqChernImage_iff`), the parity homomorphism
   `typeA3SqParityHom` with kernel `Im(c₂)` (`ker_typeA3SqParityHom`), the canonical additive
   equivalence `S²(T_H^*)^W ⧸ Im(c₂) ≃+ ZMod 2` (`typeA3SqWeylQuadQuotientEquiv`), and concrete
   positive/negative witnesses for `2 q₁ + 6 q₂`.

## Main declarations

* `LinearAlgebra.WeylQuadratic.typeA3SqGLCharLattice`,
  `LinearAlgebra.WeylQuadratic.typeA3SqGLCharBasisVec`,
  `LinearAlgebra.WeylQuadratic.typeA3SqGLCharRepr`,
  `LinearAlgebra.WeylQuadratic.typeA3SqGLCharBasis`,
  `LinearAlgebra.WeylQuadratic.typeA3SqGLToSL`,
  `LinearAlgebra.WeylQuadratic.typeA3SqCharLattice`,
  `LinearAlgebra.WeylQuadratic.map_typeA3SqGLCharLattice`,
  `LinearAlgebra.WeylQuadratic.typeA3SqCharBasisVec`,
  `LinearAlgebra.WeylQuadratic.typeA3SqCharRepr`,
  `LinearAlgebra.WeylQuadratic.typeA3SqCharBasis`.
* `LinearAlgebra.WeylQuadratic.typeA3SqWeylAction`,
  `LinearAlgebra.WeylQuadratic.typeA3SqQuad1`, `LinearAlgebra.WeylQuadratic.typeA3SqQuad2`,
  `LinearAlgebra.WeylQuadratic.typeA3SqQuad`,
  `LinearAlgebra.WeylQuadratic.typeA3SqWeylAction_quad1`,
  `LinearAlgebra.WeylQuadratic.typeA3SqWeylAction_quad2`,
  `LinearAlgebra.WeylQuadratic.typeA3SqWeylAction_quad`,
  `LinearAlgebra.WeylQuadratic.typeA3SqBasisPolyMap`,
  `LinearAlgebra.WeylQuadratic.typeA3SqTwoQ1AddSixQ2Poly`,
  `LinearAlgebra.WeylQuadratic.typeA3SqFourQ1AddFourQ2Poly`,
  `LinearAlgebra.WeylQuadratic.typeA3SqTwoQ1AddSixQ2_basis_expansion`,
  `LinearAlgebra.WeylQuadratic.typeA3SqFourQ1AddFourQ2_basis_expansion`,
  `LinearAlgebra.WeylQuadratic.exists_typeA3SqBasisPolyMap_eq_quad_iff`,
  `LinearAlgebra.WeylQuadratic.typeA3SqWeylQuadSubgroup`,
  `LinearAlgebra.WeylQuadratic.typeA3SqWeylQuadSubgroup_eq_closure`.
* `LinearAlgebra.WeylQuadratic.sl4FundamentalChernJet`,
  `LinearAlgebra.WeylQuadratic.sl4Wedge2ChernJet`,
  `LinearAlgebra.WeylQuadratic.typeA3Sq_c2_adjoint1`,
  `LinearAlgebra.WeylQuadratic.typeA3Sq_c2_wedge2Tensor`,
  `LinearAlgebra.WeylQuadratic.typeA3Sq_c2_doubledTensor`,
  `LinearAlgebra.WeylQuadratic.typeA3SqChernImage`,
  `LinearAlgebra.WeylQuadratic.typeA3SqChernImage_eq_closure`,
  `LinearAlgebra.WeylQuadratic.mem_typeA3SqChernImage_iff`,
  `LinearAlgebra.WeylQuadratic.typeA3SqChernImage_le_weylQuadSubgroup`,
  `LinearAlgebra.WeylQuadratic.typeA3SqChernImageSub`,
  `LinearAlgebra.WeylQuadratic.typeA3SqParityHom`,
  `LinearAlgebra.WeylQuadratic.ker_typeA3SqParityHom`,
  `LinearAlgebra.WeylQuadratic.typeA3SqGenerator`,
  `LinearAlgebra.WeylQuadratic.typeA3SqWeylQuadQuotientEquiv`,
  `LinearAlgebra.WeylQuadratic.twoQ1AddSixQ2_mem_typeA3SqWeylQuadSubgroup`,
  `LinearAlgebra.WeylQuadratic.twoQ1AddSixQ2_not_mem_typeA3SqChernImage`.
-/

@[expose] public section

namespace LinearAlgebra.WeylQuadratic

open MvPolynomial

/-! ## Type `A₃²` character lattice and Weyl-invariant quadratic forms -/

section TypeA3Sq

/-- The character lattice `T_G^*` of `G = (GL₄ × GL₄) / μ` inside `ℤ⁴ × ℤ⁴` (where
`μ = {(λ₁, λ₂) ∈ (μ₄)² | λ₁² λ₂² = 1}`), consisting of pairs `(a, b)` with
`2 ∣ ∑ aᵢ` and `4 ∣ ∑ aᵢ - ∑ bᵢ`. -/
def typeA3SqGLCharLattice : Submodule ℤ ((Fin 4 → ℤ) × (Fin 4 → ℤ)) where
  carrier := {p | 2 ∣ (∑ i : Fin 4, p.1 i) ∧ 4 ∣ ((∑ i : Fin 4, p.1 i) - ∑ i : Fin 4, p.2 i)}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Pi.add_apply, Finset.sum_add_distrib]
      exact dvd_add hp.1 hq.1
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
      have h := dvd_add hp.2 hq.2; convert h using 1; ring
  smul_mem' c {p} hp := by
    refine ⟨?_, ?_⟩
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact dvd_mul_of_dvd_right hp.1 c
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        ← mul_sub]
      exact dvd_mul_of_dvd_right hp.2 c

@[simp]
theorem mem_typeA3SqGLCharLattice_iff (p : (Fin 4 → ℤ) × (Fin 4 → ℤ)) :
    p ∈ typeA3SqGLCharLattice ↔
      2 ∣ (∑ i : Fin 4, p.1 i) ∧ 4 ∣ ((∑ i : Fin 4, p.1 i) - ∑ i : Fin 4, p.2 i) := Iff.rfl

/-- The `8` basis vectors of `T_G^*` for `(GL₄ × GL₄) / μ`:
`x₁ - x₂`, `x₁ - x₃`, `x₁ - x₄`, `y₁ - y₂`, `y₁ - y₃`, `y₁ - y₄`, `2 x₁ + 2 y₁`, `2 x₁ - 2 y₁`. -/
def typeA3SqGLCharBasisVec (k : Fin 8) : typeA3SqGLCharLattice :=
  match k with
  | ⟨0, _⟩ => ⟨(![1, -1, 0, 0], ![0, 0, 0, 0]), by rw [mem_typeA3SqGLCharLattice_iff]; decide⟩
  | ⟨1, _⟩ => ⟨(![1, 0, -1, 0], ![0, 0, 0, 0]), by rw [mem_typeA3SqGLCharLattice_iff]; decide⟩
  | ⟨2, _⟩ => ⟨(![1, 0, 0, -1], ![0, 0, 0, 0]), by rw [mem_typeA3SqGLCharLattice_iff]; decide⟩
  | ⟨3, _⟩ => ⟨(![0, 0, 0, 0], ![1, -1, 0, 0]), by rw [mem_typeA3SqGLCharLattice_iff]; decide⟩
  | ⟨4, _⟩ => ⟨(![0, 0, 0, 0], ![1, 0, -1, 0]), by rw [mem_typeA3SqGLCharLattice_iff]; decide⟩
  | ⟨5, _⟩ => ⟨(![0, 0, 0, 0], ![1, 0, 0, -1]), by rw [mem_typeA3SqGLCharLattice_iff]; decide⟩
  | ⟨6, _⟩ => ⟨(![2, 0, 0, 0], ![2, 0, 0, 0]), by rw [mem_typeA3SqGLCharLattice_iff]; decide⟩
  | ⟨7, _⟩ => ⟨(![2, 0, 0, 0], ![-2, 0, 0, 0]), by rw [mem_typeA3SqGLCharLattice_iff]; decide⟩

/-- Explicit coordinate formula for `T_G^*` of `(GL₄ × GL₄) / μ` in the `8`-element `ℤ`-basis. -/
def typeA3SqGLCoord (p : (Fin 4 → ℤ) × (Fin 4 → ℤ)) (k : Fin 8) : ℤ :=
  let sa : ℤ := p.1 0 + p.1 1 + p.1 2 + p.1 3
  let sb : ℤ := p.2 0 + p.2 1 + p.2 2 + p.2 3
  match k with
  | ⟨0, _⟩ => -p.1 1 | ⟨1, _⟩ => -p.1 2 | ⟨2, _⟩ => -p.1 3
  | ⟨3, _⟩ => -p.2 1 | ⟨4, _⟩ => -p.2 2 | ⟨5, _⟩ => -p.2 3
  | ⟨6, _⟩ => (sa + sb) / 4 | ⟨7, _⟩ => (sa - sb) / 4

/-- The coordinate equivalence `T_G^* ≃ₗ[ℤ] (Fin 8 → ℤ)` for `(GL₄ × GL₄) / μ`. -/
def typeA3SqGLCharRepr : typeA3SqGLCharLattice ≃ₗ[ℤ] (Fin 8 → ℤ) where
  toFun p := typeA3SqGLCoord p.1
  invFun c :=
    ⟨(![c 0 + c 1 + c 2 + 2 * c 6 + 2 * c 7, -c 0, -c 1, -c 2],
      ![c 3 + c 4 + c 5 + 2 * c 6 - 2 * c 7, -c 3, -c 4, -c 5]), by
      simp only [mem_typeA3SqGLCharLattice_iff, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨⟨c 6 + c 7, by ring⟩, ⟨c 7, by ring⟩⟩⟩
  map_add' p q := by
    have hp := p.2; have hq := q.2
    simp only [mem_typeA3SqGLCharLattice_iff, Fin.sum_univ_four] at hp hq
    obtain ⟨u1, hu1⟩ := hp.1; obtain ⟨v1, hv1⟩ := hp.2
    obtain ⟨u2, hu2⟩ := hq.1; obtain ⟨v2, hv2⟩ := hq.2
    ext k; fin_cases k <;> simp [typeA3SqGLCoord] <;> omega
  map_smul' r p := by
    have hp := p.2; simp only [mem_typeA3SqGLCharLattice_iff, Fin.sum_univ_four] at hp
    obtain ⟨u, hu⟩ := hp.1; obtain ⟨v, hv⟩ := hp.2
    have h4a : (p.1.1 0 + p.1.1 1 + p.1.1 2 + p.1.1 3) +
        (p.1.2 0 + p.1.2 1 + p.1.2 2 + p.1.2 3) = 4 * (u - v) := by omega
    have h4b : (r * p.1.1 0 + r * p.1.1 1 + r * p.1.1 2 + r * p.1.1 3) +
        (r * p.1.2 0 + r * p.1.2 1 + r * p.1.2 2 + r * p.1.2 3) = 4 * (r * (u - v)) := by
      linarith [congrArg (r * ·) h4a]
    have h4c : (r * p.1.1 0 + r * p.1.1 1 + r * p.1.1 2 + r * p.1.1 3) -
        (r * p.1.2 0 + r * p.1.2 1 + r * p.1.2 2 + r * p.1.2 3) = 4 * (r * v) := by
      linarith [congrArg (r * ·) hv]
    ext k; fin_cases k
    · simp [typeA3SqGLCoord]
    · simp [typeA3SqGLCoord]
    · simp [typeA3SqGLCoord]
    · simp [typeA3SqGLCoord]
    · simp [typeA3SqGLCoord]
    · simp [typeA3SqGLCoord]
    · simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul, Prod.smul_fst,
        Prod.smul_snd, typeA3SqGLCoord]
      rw [h4a, h4b, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    · simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul, Prod.smul_fst,
        Prod.smul_snd, typeA3SqGLCoord]
      rw [hv, h4c, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
  left_inv p := by
    have hp := p.2; simp only [mem_typeA3SqGLCharLattice_iff, Fin.sum_univ_four] at hp
    obtain ⟨u, hu⟩ := hp.1; obtain ⟨v, hv⟩ := hp.2
    ext i <;> fin_cases i <;> simp [typeA3SqGLCoord] <;> omega
  right_inv c := by ext k; fin_cases k <;> simp [typeA3SqGLCoord] <;> omega

@[simp]
theorem typeA3SqGLCharRepr_apply (p : typeA3SqGLCharLattice) (k : Fin 8) :
    typeA3SqGLCharRepr p k = typeA3SqGLCoord p.1 k := rfl

@[simp]
theorem typeA3SqGLCharRepr_symm_apply (c : Fin 8 → ℤ) :
    (typeA3SqGLCharRepr.symm c : (Fin 4 → ℤ) × (Fin 4 → ℤ)) =
      (![c 0 + c 1 + c 2 + 2 * c 6 + 2 * c 7, -c 0, -c 1, -c 2],
       ![c 3 + c 4 + c 5 + 2 * c 6 - 2 * c 7, -c 3, -c 4, -c 5]) := rfl

/-- The explicit `ℤ`-basis of `T_G^*` for `(GL₄ × GL₄) / μ`. -/
noncomputable def typeA3SqGLCharBasis : Module.Basis (Fin 8) ℤ typeA3SqGLCharLattice :=
  Module.Basis.ofEquivFun typeA3SqGLCharRepr

@[simp]
theorem typeA3SqGLCharBasis_apply (k : Fin 8) :
    typeA3SqGLCharBasis k = typeA3SqGLCharBasisVec k := by
  fin_cases k <;>
    (rw [typeA3SqGLCharBasis, Module.Basis.coe_ofEquivFun]; ext i <;> fin_cases i <;> decide)

/-- The restriction homomorphism `ℤ⁴ × ℤ⁴ → ℤ³ × ℤ³` sending `xᵢ ↦ x̄ᵢ`, `yᵢ ↦ ȳᵢ` (`1 ≤ i ≤ 3`),
`x₄ ↦ -(x̄₁ + x̄₂ + x̄₃)`, `y₄ ↦ -(ȳ₁ + ȳ₂ + ȳ₃)`. -/
def typeA3SqGLToSL : ((Fin 4 → ℤ) × (Fin 4 → ℤ)) →ₗ[ℤ] ((Fin 3 → ℤ) × (Fin 3 → ℤ)) where
  toFun p := (fun i ↦ p.1 i.castSucc - p.1 3, fun i ↦ p.2 i.castSucc - p.2 3)
  map_add' p q := by ext i <;> simp <;> ring
  map_smul' c p := by ext i <;> simp [mul_sub]

@[simp] theorem typeA3SqGLToSL_fst (p : (Fin 4 → ℤ) × (Fin 4 → ℤ)) (i : Fin 3) :
    (typeA3SqGLToSL p).1 i = p.1 i.castSucc - p.1 3 := rfl

@[simp] theorem typeA3SqGLToSL_snd (p : (Fin 4 → ℤ) × (Fin 4 → ℤ)) (i : Fin 3) :
    (typeA3SqGLToSL p).2 i = p.2 i.castSucc - p.2 3 := rfl

/-- The character lattice `T_H^*` of `H = (SL₄ × SL₄) / μ` inside `T̄_H^* = ℤ³ × ℤ³`, consisting
of pairs `(u, v)` with `2 ∣ ∑ uᵢ` and `4 ∣ ∑ uᵢ - ∑ vᵢ`. -/
def typeA3SqCharLattice : Submodule ℤ ((Fin 3 → ℤ) × (Fin 3 → ℤ)) where
  carrier := {p | 2 ∣ (∑ i : Fin 3, p.1 i) ∧ 4 ∣ ((∑ i : Fin 3, p.1 i) - ∑ i : Fin 3, p.2 i)}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Pi.add_apply, Finset.sum_add_distrib]
      exact dvd_add hp.1 hq.1
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
      have h := dvd_add hp.2 hq.2; convert h using 1; ring
  smul_mem' c {p} hp := by
    refine ⟨?_, ?_⟩
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact dvd_mul_of_dvd_right hp.1 c
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
        ← mul_sub]
      exact dvd_mul_of_dvd_right hp.2 c

@[simp]
theorem mem_typeA3SqCharLattice_iff (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    p ∈ typeA3SqCharLattice ↔
      2 ∣ (∑ i : Fin 3, p.1 i) ∧ 4 ∣ ((∑ i : Fin 3, p.1 i) - ∑ i : Fin 3, p.2 i) := Iff.rfl

/-- The image of `T_G^*` under `typeA3SqGLToSL` equals `T_H^*`. -/
theorem map_typeA3SqGLCharLattice :
    typeA3SqGLCharLattice.map typeA3SqGLToSL = typeA3SqCharLattice := by
  ext p
  simp only [Submodule.mem_map, mem_typeA3SqGLCharLattice_iff, mem_typeA3SqCharLattice_iff,
    Fin.sum_univ_four, Fin.sum_univ_three]
  constructor
  · rintro ⟨q, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩, rfl⟩
    simp only [typeA3SqGLToSL_fst, typeA3SqGLToSL_snd]
    have h0 : (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 := rfl
    have h1 : (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 := rfl
    have h2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
    rw [h0, h1, h2]
    exact ⟨⟨u - 2 * q.1 3, by omega⟩, ⟨v - q.1 3 + q.2 3, by omega⟩⟩
  · rintro ⟨h2, h4⟩
    exact ⟨(![p.1 0, p.1 1, p.1 2, 0], ![p.2 0, p.2 1, p.2 2, 0]),
      by simpa using And.intro h2 h4, by ext i <;> fin_cases i <;> simp⟩

/-- The `6` basis vectors of `T_H^*` for `(SL₄ × SL₄) / μ`:
`x̄₁ - x̄₂`, `x̄₁ - x̄₃`, `ȳ₁ - ȳ₂`, `ȳ₁ - ȳ₃`, `2 x̄₁ + 2 ȳ₁`, `2 x̄₁ - 2 ȳ₁`. -/
def typeA3SqCharBasisVec (k : Fin 6) : typeA3SqCharLattice :=
  match k with
  | ⟨0, _⟩ => ⟨(![1, -1, 0], ![0, 0, 0]), by rw [mem_typeA3SqCharLattice_iff]; decide⟩
  | ⟨1, _⟩ => ⟨(![1, 0, -1], ![0, 0, 0]), by rw [mem_typeA3SqCharLattice_iff]; decide⟩
  | ⟨2, _⟩ => ⟨(![0, 0, 0], ![1, -1, 0]), by rw [mem_typeA3SqCharLattice_iff]; decide⟩
  | ⟨3, _⟩ => ⟨(![0, 0, 0], ![1, 0, -1]), by rw [mem_typeA3SqCharLattice_iff]; decide⟩
  | ⟨4, _⟩ => ⟨(![2, 0, 0], ![2, 0, 0]), by rw [mem_typeA3SqCharLattice_iff]; decide⟩
  | ⟨5, _⟩ => ⟨(![2, 0, 0], ![-2, 0, 0]), by rw [mem_typeA3SqCharLattice_iff]; decide⟩

/-- Explicit coordinate formula for `T_H^*` of `(SL₄ × SL₄) / μ` in the `6`-element `ℤ`-basis. -/
def typeA3SqCoord (p : (Fin 3 → ℤ) × (Fin 3 → ℤ)) (k : Fin 6) : ℤ :=
  let su : ℤ := p.1 0 + p.1 1 + p.1 2
  let sv : ℤ := p.2 0 + p.2 1 + p.2 2
  match k with
  | ⟨0, _⟩ => -p.1 1 | ⟨1, _⟩ => -p.1 2 | ⟨2, _⟩ => -p.2 1 | ⟨3, _⟩ => -p.2 2
  | ⟨4, _⟩ => (su + sv) / 4 | ⟨5, _⟩ => (su - sv) / 4

/-- The coordinate equivalence `T_H^* ≃ₗ[ℤ] (Fin 6 → ℤ)` for `(SL₄ × SL₄) / μ`. -/
def typeA3SqCharRepr : typeA3SqCharLattice ≃ₗ[ℤ] (Fin 6 → ℤ) where
  toFun p := typeA3SqCoord p.1
  invFun c :=
    ⟨(![c 0 + c 1 + 2 * c 4 + 2 * c 5, -c 0, -c 1],
      ![c 2 + c 3 + 2 * c 4 - 2 * c 5, -c 2, -c 3]), by
      simp only [mem_typeA3SqCharLattice_iff, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨⟨c 4 + c 5, by ring⟩, ⟨c 5, by ring⟩⟩⟩
  map_add' p q := by
    have hp := p.2; have hq := q.2
    simp only [mem_typeA3SqCharLattice_iff, Fin.sum_univ_three] at hp hq
    obtain ⟨u1, hu1⟩ := hp.1; obtain ⟨v1, hv1⟩ := hp.2
    obtain ⟨u2, hu2⟩ := hq.1; obtain ⟨v2, hv2⟩ := hq.2
    ext k; fin_cases k <;> simp [typeA3SqCoord] <;> omega
  map_smul' r p := by
    have hp := p.2; simp only [mem_typeA3SqCharLattice_iff, Fin.sum_univ_three] at hp
    obtain ⟨u, hu⟩ := hp.1; obtain ⟨v, hv⟩ := hp.2
    have h4a : (p.1.1 0 + p.1.1 1 + p.1.1 2) + (p.1.2 0 + p.1.2 1 + p.1.2 2) =
        4 * (u - v) := by omega
    have h4b : (r * p.1.1 0 + r * p.1.1 1 + r * p.1.1 2) +
        (r * p.1.2 0 + r * p.1.2 1 + r * p.1.2 2) = 4 * (r * (u - v)) := by
      linarith [congrArg (r * ·) h4a]
    have h4c : (r * p.1.1 0 + r * p.1.1 1 + r * p.1.1 2) -
        (r * p.1.2 0 + r * p.1.2 1 + r * p.1.2 2) = 4 * (r * v) := by
      linarith [congrArg (r * ·) hv]
    ext k; fin_cases k
    · simp [typeA3SqCoord]
    · simp [typeA3SqCoord]
    · simp [typeA3SqCoord]
    · simp [typeA3SqCoord]
    · simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul, Prod.smul_fst,
        Prod.smul_snd, typeA3SqCoord]
      rw [h4a, h4b, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    · simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul, Prod.smul_fst,
        Prod.smul_snd, typeA3SqCoord]
      rw [hv, h4c, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
  left_inv p := by
    have hp := p.2; simp only [mem_typeA3SqCharLattice_iff, Fin.sum_univ_three] at hp
    obtain ⟨u, hu⟩ := hp.1; obtain ⟨v, hv⟩ := hp.2
    ext i <;> fin_cases i <;> simp [typeA3SqCoord] <;> omega
  right_inv c := by ext k; fin_cases k <;> simp [typeA3SqCoord] <;> omega

@[simp]
theorem typeA3SqCharRepr_apply (p : typeA3SqCharLattice) (k : Fin 6) :
    typeA3SqCharRepr p k = typeA3SqCoord p.1 k := rfl

@[simp]
theorem typeA3SqCharRepr_symm_apply (c : Fin 6 → ℤ) :
    (typeA3SqCharRepr.symm c : (Fin 3 → ℤ) × (Fin 3 → ℤ)) =
      (![c 0 + c 1 + 2 * c 4 + 2 * c 5, -c 0, -c 1],
       ![c 2 + c 3 + 2 * c 4 - 2 * c 5, -c 2, -c 3]) := rfl

/-- The explicit `ℤ`-basis
`{x̄₁ - x̄₂, x̄₁ - x̄₃, ȳ₁ - ȳ₂, ȳ₁ - ȳ₃, 2 x̄₁ + 2 ȳ₁, 2 x̄₁ - 2 ȳ₁}` of `T_H^*` for
`(SL₄ × SL₄) / μ`. -/
noncomputable def typeA3SqCharBasis : Module.Basis (Fin 6) ℤ typeA3SqCharLattice :=
  Module.Basis.ofEquivFun typeA3SqCharRepr

@[simp]
theorem typeA3SqCharBasis_apply (k : Fin 6) :
    typeA3SqCharBasis k = typeA3SqCharBasisVec k := by
  fin_cases k <;>
    (rw [typeA3SqCharBasis, Module.Basis.coe_ofEquivFun]; ext i <;> fin_cases i <;> decide)

/-- The `S₄ × S₄`-Weyl action on `ℤ[x̄₁, x̄₂, x̄₃, ȳ₁, ȳ₂, ȳ₃]` (indexed by `Fin 6`), permuting
`{x̄₁, x̄₂, x̄₃, -(x̄₁+x̄₂+x̄₃)}` and `{ȳ₁, ȳ₂, ȳ₃, -(ȳ₁+ȳ₂+ȳ₃)}`. -/
noncomputable def typeA3SqWeylAction (σ₁ σ₂ : Equiv.Perm (Fin 4)) :
    MvPolynomial (Fin 6) ℤ →ₐ[ℤ] MvPolynomial (Fin 6) ℤ :=
  let liftX : Fin 4 → MvPolynomial (Fin 6) ℤ
    | ⟨0, _⟩ => X 0 | ⟨1, _⟩ => X 1 | ⟨2, _⟩ => X 2 | ⟨3, _⟩ => -(X 0 + X 1 + X 2)
  let liftY : Fin 4 → MvPolynomial (Fin 6) ℤ
    | ⟨0, _⟩ => X 3 | ⟨1, _⟩ => X 4 | ⟨2, _⟩ => X 5 | ⟨3, _⟩ => -(X 3 + X 4 + X 5)
  aeval fun k : Fin 6 ↦ match k with
    | ⟨0, _⟩ => liftX (σ₁ 0) | ⟨1, _⟩ => liftX (σ₁ 1) | ⟨2, _⟩ => liftX (σ₁ 2)
    | ⟨3, _⟩ => liftY (σ₂ 0) | ⟨4, _⟩ => liftY (σ₂ 1) | ⟨5, _⟩ => liftY (σ₂ 2)

/-- The first `S₄`-invariant quadratic generator
`q₁ = x̄₁² + x̄₂² + x̄₃² + x̄₁ x̄₂ + x̄₁ x̄₃ + x̄₂ x̄₃`. -/
noncomputable def typeA3SqQuad1 : MvPolynomial (Fin 6) ℤ :=
  X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 0 * X 1 + X 0 * X 2 + X 1 * X 2

/-- The second `S₄`-invariant quadratic generator
`q₂ = ȳ₁² + ȳ₂² + ȳ₃² + ȳ₁ ȳ₂ + ȳ₁ ȳ₃ + ȳ₂ ȳ₃`. -/
noncomputable def typeA3SqQuad2 : MvPolynomial (Fin 6) ℤ :=
  X 3 ^ 2 + X 4 ^ 2 + X 5 ^ 2 + X 3 * X 4 + X 3 * X 5 + X 4 * X 5

/-- The Weyl-invariant quadratic polynomial `a · q₁ + b · q₂` in `S²(T̄_H^*)^W`. -/
noncomputable def typeA3SqQuad (a b : ℤ) : MvPolynomial (Fin 6) ℤ :=
  C a * typeA3SqQuad1 + C b * typeA3SqQuad2

private theorem sl4_quad_perm_invariant {R : Type*} [CommRing R] [NoZeroDivisors R] [CharZero R]
    (f : Fin 4 → R) (hsum : ∑ i : Fin 4, f i = 0) (σ : Equiv.Perm (Fin 4)) :
    f (σ 0) ^ 2 + f (σ 1) ^ 2 + f (σ 2) ^ 2 +
      f (σ 0) * f (σ 1) + f (σ 0) * f (σ 2) + f (σ 1) * f (σ 2) =
    f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 + f 0 * f 1 + f 0 * f 2 + f 1 * f 2 := by
  have hlast (τ : Equiv.Perm (Fin 4)) : f (τ 3) = -(f (τ 0) + f (τ 1) + f (τ 2)) := by
    have hperm : ∑ i : Fin 4, f (τ i) = 0 := by rw [Equiv.sum_comp τ f, hsum]
    simp only [Fin.sum_univ_four] at hperm
    exact eq_neg_of_add_eq_zero_right hperm
  have h2 (τ : Equiv.Perm (Fin 4)) :
      2 * (f (τ 0) ^ 2 + f (τ 1) ^ 2 + f (τ 2) ^ 2 +
        f (τ 0) * f (τ 1) + f (τ 0) * f (τ 2) + f (τ 1) * f (τ 2)) = ∑ i : Fin 4, f i ^ 2 := by
    rw [← Equiv.sum_comp τ (fun i ↦ f i ^ 2), Fin.sum_univ_four, hlast τ]; ring
  exact mul_left_cancel₀ (by norm_num : (2 : R) ≠ 0) ((h2 σ).trans (h2 1).symm)

/-- `q₁` is invariant under the entire Weyl group `S₄ × S₄`. -/
theorem typeA3SqWeylAction_quad1 (σ₁ σ₂ : Equiv.Perm (Fin 4)) :
    typeA3SqWeylAction σ₁ σ₂ typeA3SqQuad1 = typeA3SqQuad1 := by
  let f : Fin 4 → MvPolynomial (Fin 6) ℤ
    | ⟨0, _⟩ => X 0 | ⟨1, _⟩ => X 1 | ⟨2, _⟩ => X 2 | ⟨3, _⟩ => -(X 0 + X 1 + X 2)
  have h := sl4_quad_perm_invariant f (by simp only [Fin.sum_univ_four, f]; ring) σ₁
  simpa only [typeA3SqQuad1, typeA3SqWeylAction, map_add, map_mul, map_pow, aeval_X, f] using h

/-- `q₂` is invariant under the entire Weyl group `S₄ × S₄`. -/
theorem typeA3SqWeylAction_quad2 (σ₁ σ₂ : Equiv.Perm (Fin 4)) :
    typeA3SqWeylAction σ₁ σ₂ typeA3SqQuad2 = typeA3SqQuad2 := by
  let g : Fin 4 → MvPolynomial (Fin 6) ℤ
    | ⟨0, _⟩ => X 3 | ⟨1, _⟩ => X 4 | ⟨2, _⟩ => X 5 | ⟨3, _⟩ => -(X 3 + X 4 + X 5)
  have h := sl4_quad_perm_invariant g (by simp only [Fin.sum_univ_four, g]; ring) σ₂
  simpa only [typeA3SqQuad2, typeA3SqWeylAction, map_add, map_mul, map_pow, aeval_X, g] using h

/-- Every `a q₁ + b q₂` is invariant under `S₄ × S₄`. -/
theorem typeA3SqWeylAction_quad (σ₁ σ₂ : Equiv.Perm (Fin 4)) (a b : ℤ) :
    typeA3SqWeylAction σ₁ σ₂ (typeA3SqQuad a b) = typeA3SqQuad a b := by
  simp only [typeA3SqQuad, map_add, map_mul, typeA3SqWeylAction_quad1, typeA3SqWeylAction_quad2]
  simp [typeA3SqWeylAction]

/-- The algebra inclusion `ℤ[z₀, …, z₅] →ₐ[ℤ] ℤ[x̄₁, x̄₂, x̄₃, ȳ₁, ȳ₂, ȳ₃]` induced by the
`T_H^*`-basis `{x̄₁ - x̄₂, x̄₁ - x̄₃, ȳ₁ - ȳ₂, ȳ₁ - ȳ₃, 2 x̄₁ + 2 ȳ₁, 2 x̄₁ - 2 ȳ₁}`. -/
noncomputable def typeA3SqBasisPolyMap : MvPolynomial (Fin 6) ℤ →ₐ[ℤ] MvPolynomial (Fin 6) ℤ :=
  aeval fun k : Fin 6 ↦ match k with
    | ⟨0, _⟩ => X 0 - X 1 | ⟨1, _⟩ => X 0 - X 2
    | ⟨2, _⟩ => X 3 - X 4 | ⟨3, _⟩ => X 3 - X 5
    | ⟨4, _⟩ => 2 * X 0 + 2 * X 3 | ⟨5, _⟩ => 2 * X 0 - 2 * X 3

@[simp] theorem typeA3SqBasisPolyMap_X0 :
    typeA3SqBasisPolyMap (X 0) = X 0 - X 1 := by simp [typeA3SqBasisPolyMap]

@[simp] theorem typeA3SqBasisPolyMap_X1 :
    typeA3SqBasisPolyMap (X 1) = X 0 - X 2 := by simp [typeA3SqBasisPolyMap]

@[simp] theorem typeA3SqBasisPolyMap_X2 :
    typeA3SqBasisPolyMap (X 2) = X 3 - X 4 := by simp [typeA3SqBasisPolyMap]

@[simp] theorem typeA3SqBasisPolyMap_X3 :
    typeA3SqBasisPolyMap (X 3) = X 3 - X 5 := by simp [typeA3SqBasisPolyMap]

@[simp] theorem typeA3SqBasisPolyMap_X4 :
    typeA3SqBasisPolyMap (X 4) = 2 * X 0 + 2 * X 3 := by simp [typeA3SqBasisPolyMap]

@[simp] theorem typeA3SqBasisPolyMap_X5 :
    typeA3SqBasisPolyMap (X 5) = 2 * X 0 - 2 * X 3 := by simp [typeA3SqBasisPolyMap]

/-- Explicit expansion of `2 q₁ + 6 q₂` in the `T_H^*`-basis `{z₀, …, z₅}`:
`2 z₀ (z₀ + z₁ - z₄ - z₅) + 3 z₄ (z₄ - z₅) + 6 z₂ (z₂ + z₃ - z₄ + z₅) + 3 z₅ (2 z₃ + z₅)`
`+ 2 z₁ (z₁ - z₄ - z₅) + 6 z₃ (z₃ - z₄)`. -/
noncomputable def typeA3SqTwoQ1AddSixQ2Poly : MvPolynomial (Fin 6) ℤ :=
  2 * X 0 * (X 0 + X 1 - X 4 - X 5) + 3 * X 4 * (X 4 - X 5) +
  6 * X 2 * (X 2 + X 3 - X 4 + X 5) + 3 * X 5 * (2 * X 3 + X 5) +
  2 * X 1 * (X 1 - X 4 - X 5) + 6 * X 3 * (X 3 - X 4)

/-- Definitional expansion of `typeA3SqTwoQ1AddSixQ2Poly`. -/
theorem typeA3SqTwoQ1AddSixQ2Poly_def :
    typeA3SqTwoQ1AddSixQ2Poly =
      2 * X 0 * (X 0 + X 1 - X 4 - X 5) + 3 * X 4 * (X 4 - X 5) +
      6 * X 2 * (X 2 + X 3 - X 4 + X 5) + 3 * X 5 * (2 * X 3 + X 5) +
      2 * X 1 * (X 1 - X 4 - X 5) + 6 * X 3 * (X 3 - X 4) := rfl

/-- Explicit expansion of `4 q₁ + 4 q₂` in the `T_H^*`-basis `{z₀, …, z₅}`. -/
noncomputable def typeA3SqFourQ1AddFourQ2Poly : MvPolynomial (Fin 6) ℤ :=
  4 * (X 0 * (X 0 + X 1 - X 4 - X 5) + X 1 * (X 1 - X 4 - X 5)) +
  4 * (X 2 * (X 2 + X 3 - X 4 + X 5) + X 3 * (X 3 - X 4 + X 5)) +
  3 * X 4 ^ 2 + 3 * X 5 ^ 2

/-- Definitional expansion of `typeA3SqFourQ1AddFourQ2Poly`. -/
theorem typeA3SqFourQ1AddFourQ2Poly_def :
    typeA3SqFourQ1AddFourQ2Poly =
      4 * (X 0 * (X 0 + X 1 - X 4 - X 5) + X 1 * (X 1 - X 4 - X 5)) +
      4 * (X 2 * (X 2 + X 3 - X 4 + X 5) + X 3 * (X 3 - X 4 + X 5)) +
      3 * X 4 ^ 2 + 3 * X 5 ^ 2 := rfl

/-- `typeA3SqTwoQ1AddSixQ2Poly` is homogeneous of degree `2`. -/
theorem isHomogeneous_typeA3SqTwoQ1AddSixQ2Poly :
    typeA3SqTwoQ1AddSixQ2Poly.IsHomogeneous 2 := by
  have hx (i : Fin 6) : (X i : MvPolynomial (Fin 6) ℤ).IsHomogeneous 1 := isHomogeneous_X ℤ i
  have hlin (c : ℤ) (i : Fin 6) {p : MvPolynomial (Fin 6) ℤ} (hp : p.IsHomogeneous 1) :
      ((c : MvPolynomial (Fin 6) ℤ) * X i * p).IsHomogeneous 2 := by
    have h1 : ((c : MvPolynomial (Fin 6) ℤ) * X i).IsHomogeneous 1 := by
      simpa using (isHomogeneous_C (Fin 6) c).mul (hx i)
    simpa using h1.mul hp
  have h2x (i : Fin 6) : ((2 : MvPolynomial (Fin 6) ℤ) * X i).IsHomogeneous 1 := by
    simpa using (isHomogeneous_C (Fin 6) (2 : ℤ)).mul (hx i)
  unfold typeA3SqTwoQ1AddSixQ2Poly
  refine IsHomogeneous.add (IsHomogeneous.add (IsHomogeneous.add (IsHomogeneous.add
    (IsHomogeneous.add ?_ ?_) ?_) ?_) ?_) ?_
  · simpa using hlin 2 0 ((((hx 0).add (hx 1)).sub (hx 4)).sub (hx 5))
  · simpa using hlin 3 4 ((hx 4).sub (hx 5))
  · simpa using hlin 6 2 ((((hx 2).add (hx 3)).sub (hx 4)).add (hx 5))
  · simpa using hlin 3 5 ((h2x 3).add (hx 5))
  · simpa using hlin 2 1 (((hx 1).sub (hx 4)).sub (hx 5))
  · simpa using hlin 6 3 ((hx 3).sub (hx 4))

/-- `typeA3SqFourQ1AddFourQ2Poly` is homogeneous of degree `2`. -/
theorem isHomogeneous_typeA3SqFourQ1AddFourQ2Poly :
    typeA3SqFourQ1AddFourQ2Poly.IsHomogeneous 2 := by
  have hx (i : Fin 6) : (X i : MvPolynomial (Fin 6) ℤ).IsHomogeneous 1 := isHomogeneous_X ℤ i
  have hsq (i : Fin 6) : ((X i : MvPolynomial (Fin 6) ℤ) ^ 2).IsHomogeneous 2 := by
    simpa using (hx i).pow 2
  have hC (c : ℤ) {p : MvPolynomial (Fin 6) ℤ} (hp : p.IsHomogeneous 2) :
      ((c : MvPolynomial (Fin 6) ℤ) * p).IsHomogeneous 2 := by
    simpa using (isHomogeneous_C (Fin 6) c).mul hp
  have hmul (i : Fin 6) {p : MvPolynomial (Fin 6) ℤ} (hp : p.IsHomogeneous 1) :
      ((X i : MvPolynomial (Fin 6) ℤ) * p).IsHomogeneous 2 := by simpa using (hx i).mul hp
  unfold typeA3SqFourQ1AddFourQ2Poly
  refine IsHomogeneous.add (IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_) ?_
  · simpa using hC 4 ((hmul 0 ((((hx 0).add (hx 1)).sub (hx 4)).sub (hx 5))).add
      (hmul 1 (((hx 1).sub (hx 4)).sub (hx 5))))
  · simpa using hC 4 ((hmul 2 ((((hx 2).add (hx 3)).sub (hx 4)).add (hx 5))).add
      (hmul 3 (((hx 3).sub (hx 4)).add (hx 5))))
  · simpa using hC 3 (hsq 4)
  · simpa using hC 3 (hsq 5)

/-- Explicit polynomial identity: under the `T_H^*`-basis map, `typeA3SqTwoQ1AddSixQ2Poly`
evaluates to `2 q₁ + 6 q₂`. -/
theorem typeA3SqTwoQ1AddSixQ2_basis_expansion :
    typeA3SqBasisPolyMap typeA3SqTwoQ1AddSixQ2Poly = typeA3SqQuad 2 6 := by
  simp only [typeA3SqTwoQ1AddSixQ2Poly, typeA3SqQuad, typeA3SqQuad1, typeA3SqQuad2,
    map_add, map_sub, map_mul, map_ofNat, typeA3SqBasisPolyMap_X0, typeA3SqBasisPolyMap_X1,
    typeA3SqBasisPolyMap_X2, typeA3SqBasisPolyMap_X3, typeA3SqBasisPolyMap_X4,
    typeA3SqBasisPolyMap_X5]; ring

/-- Under the `T_H^*`-basis map, `typeA3SqFourQ1AddFourQ2Poly` evaluates to `4 q₁ + 4 q₂`. -/
theorem typeA3SqFourQ1AddFourQ2_basis_expansion :
    typeA3SqBasisPolyMap typeA3SqFourQ1AddFourQ2Poly = typeA3SqQuad 4 4 := by
  simp only [typeA3SqFourQ1AddFourQ2Poly, typeA3SqQuad, typeA3SqQuad1, typeA3SqQuad2,
    map_add, map_sub, map_mul, map_pow, map_ofNat, typeA3SqBasisPolyMap_X0, typeA3SqBasisPolyMap_X1,
    typeA3SqBasisPolyMap_X2, typeA3SqBasisPolyMap_X3, typeA3SqBasisPolyMap_X4,
    typeA3SqBasisPolyMap_X5]; ring

/-- Exact congruence criterion: `a q₁ + b q₂` lies in `S²(T_H^*)` if and only if
`8 ∣ a + b` and `4 ∣ a - b`. -/
theorem exists_typeA3SqBasisPolyMap_eq_quad_iff (a b : ℤ) :
    (∃ q : MvPolynomial (Fin 6) ℤ, q.IsHomogeneous 2 ∧
        typeA3SqBasisPolyMap q = typeA3SqQuad a b) ↔
      8 ∣ a + b ∧ 4 ∣ a - b := by
  constructor
  · rintro ⟨q, hq_hom, hq_eq⟩
    have hscale (c : ℤ) (u v : Fin 6 → ℤ)
        (huv : (fun k : Fin 6 ↦ c * u k) =
          ![v 0 - v 1, v 0 - v 2, v 3 - v 4, v 3 - v 5, 2 * v 0 + 2 * v 3, 2 * v 0 - 2 * v 3]) :
        c ^ 2 * eval u q =
          a * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 0 * v 1 + v 0 * v 2 + v 1 * v 2) +
          b * (v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 3 * v 4 + v 3 * v 5 + v 4 * v 5) := by
      have h := congrArg (eval v) hq_eq
      rw [typeA3SqBasisPolyMap, eval_aeval_apply] at h
      have harg : (fun k : Fin 6 ↦ eval v (match k with
            | ⟨0, _⟩ => X 0 - X 1 | ⟨1, _⟩ => X 0 - X 2
            | ⟨2, _⟩ => X 3 - X 4 | ⟨3, _⟩ => X 3 - X 5
            | ⟨4, _⟩ => 2 * X 0 + 2 * X 3 | ⟨5, _⟩ => 2 * X 0 - 2 * X 3)) =
          fun k ↦ c * u k := by
        rw [huv]; ext k; fin_cases k <;> simp
      rw [harg, isHomogeneous_eval_smul hq_hom c u] at h
      simpa [typeA3SqQuad, typeA3SqQuad1, typeA3SqQuad2] using h
    have h1 : 16 * eval ![0, 0, 0, 0, 1, 0] q = 6 * (a + b) := by
      have h := hscale 4 ![0, 0, 0, 0, 1, 0] ![1, 1, 1, 1, 1, 1] (by ext i; fin_cases i <;> decide)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
    have h2 : 4 * eval ![0, 0, 0, 0, 1, 1] q = 6 * a := by
      have h := hscale 2 ![0, 0, 0, 0, 1, 1] ![1, 1, 1, 0, 0, 0] (by ext i; fin_cases i <;> decide)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
    have h3 : 4 * eval ![0, 0, 0, 0, 1, -1] q = 6 * b := by
      have h := hscale 2 ![0, 0, 0, 0, 1, -1] ![0, 0, 0, 1, 1, 1] (by ext i; fin_cases i <;> decide)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
    obtain ⟨t, ht⟩ := eval_sub_eval_even_of_mod_two_eq ![0, 0, 0, 0, 1, 1] ![0, 0, 0, 0, 1, -1]
      (fun i ↦ by fin_cases i <;> decide) q
    refine ⟨?_, ?_⟩
    · exact (Int.isCoprime_iff_gcd_eq_one.mpr (by decide) :
        IsCoprime (8 : ℤ) 3).dvd_of_dvd_mul_left ⟨eval ![0, 0, 0, 0, 1, 0] q, by omega⟩
    · exact (Int.isCoprime_iff_gcd_eq_one.mpr (by decide) :
        IsCoprime (4 : ℤ) 3).dvd_of_dvd_mul_left ⟨t, by omega⟩
  · rintro ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
    have ha : a = 4 * (m + k) + 2 * (-k) := by omega
    have hb : b = 4 * (m + k) + 6 * (-k) := by omega
    refine ⟨C (m + k) * typeA3SqFourQ1AddFourQ2Poly + C (-k) * typeA3SqTwoQ1AddSixQ2Poly, ?_, ?_⟩
    · refine IsHomogeneous.add ?_ ?_
      · simpa using (isHomogeneous_C (Fin 6) (m + k)).mul isHomogeneous_typeA3SqFourQ1AddFourQ2Poly
      · simpa using (isHomogeneous_C (Fin 6) (-k)).mul isHomogeneous_typeA3SqTwoQ1AddSixQ2Poly
    · rw [map_add, map_mul, map_mul, typeA3SqFourQ1AddFourQ2_basis_expansion,
        typeA3SqTwoQ1AddSixQ2_basis_expansion]
      simp only [typeA3SqBasisPolyMap, aeval_C, algebraMap_eq, typeA3SqQuad, ha, hb,
        map_add, map_mul, map_neg, map_ofNat]; ring

/-- The subgroup `S²(T_H^*)^W` of Weyl-invariant integral quadratic forms on `T_H^*` for
`H = (SL₄ × SL₄) / μ`, realized in `ℤ × ℤ` via `(a, b) ↦ a q₁ + b q₂`. -/
def typeA3SqWeylQuadSubgroup : AddSubgroup (ℤ × ℤ) where
  carrier := {p | ∃ q : MvPolynomial (Fin 6) ℤ, q.IsHomogeneous 2 ∧
    typeA3SqBasisPolyMap q = typeA3SqQuad p.1 p.2}
  zero_mem' := ⟨0, isHomogeneous_zero _ _ _, by simp [typeA3SqQuad]⟩
  add_mem' {p₁ p₂} h₁ h₂ := by
    obtain ⟨q₁, hq₁, heq₁⟩ := h₁; obtain ⟨q₂, hq₂, heq₂⟩ := h₂
    refine ⟨q₁ + q₂, hq₁.add hq₂, ?_⟩
    rw [map_add, heq₁, heq₂]; simp only [typeA3SqQuad, Prod.fst_add, Prod.snd_add, map_add]; ring
  neg_mem' {p} hp := by
    obtain ⟨q, hq, heq⟩ := hp
    exact ⟨-q, hq.neg, by
      rw [map_neg, heq]; simp only [typeA3SqQuad, Prod.fst_neg, Prod.snd_neg, map_neg]; ring⟩

@[simp]
theorem mem_typeA3SqWeylQuadSubgroup_iff (p : ℤ × ℤ) :
    p ∈ typeA3SqWeylQuadSubgroup ↔ 8 ∣ p.1 + p.2 ∧ 4 ∣ p.1 - p.2 :=
  exists_typeA3SqBasisPolyMap_eq_quad_iff p.1 p.2

/-- `S²(T_H^*)^W` for `H = (SL₄ × SL₄) / μ` equals the `AddSubgroup.closure` of
`{4 q₁ + 4 q₂, 2 q₁ + 6 q₂}`. -/
theorem typeA3SqWeylQuadSubgroup_eq_closure :
    typeA3SqWeylQuadSubgroup = AddSubgroup.closure ({(4, 4), (2, 6)} : Set (ℤ × ℤ)) := by
  apply le_antisymm
  · intro p hp
    obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := (mem_typeA3SqWeylQuadSubgroup_iff p).mp hp
    have hEq : p = (m + k) • ((4, 4) : ℤ × ℤ) + (-k) • ((2, 6) : ℤ × ℤ) := by
      ext <;> simp <;> omega
    rw [hEq]
    exact AddSubgroup.add_mem _
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) (m + k))
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) (-k))
  · rw [AddSubgroup.closure_le]
    rintro p (rfl | rfl) <;> exact (mem_typeA3SqWeylQuadSubgroup_iff _).mpr (by decide)

/-- Formal Chern jet of the fundamental `4`-dimensional representation of `SL₄` with weights
`x₁, x₂, x₃, -(x₁ + x₂ + x₃)`. -/
def sl4FundamentalChernJet {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) : ChernJet R :=
  (lineChernJet x₁).directSum ((lineChernJet x₂).directSum
    ((lineChernJet x₃).directSum (lineChernJet (-(x₁ + x₂ + x₃)))))

@[simp] theorem sl4FundamentalChernJet_rank {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) :
    (sl4FundamentalChernJet x₁ x₂ x₃).rank = 4 := rfl

@[simp] theorem sl4FundamentalChernJet_c1 {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) :
    (sl4FundamentalChernJet x₁ x₂ x₃).c1 = 0 := by
  simp only [sl4FundamentalChernJet, ChernJet.directSum_c1, lineChernJet_c1]; ring

@[simp] theorem sl4FundamentalChernJet_c2 {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) :
    (sl4FundamentalChernJet x₁ x₂ x₃).c2 =
      -(x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₁ * x₂ + x₁ * x₃ + x₂ * x₃) := by
  simp only [sl4FundamentalChernJet, ChernJet.directSum_c2, ChernJet.directSum_c1,
    lineChernJet_c1, lineChernJet_c2]; ring

/-- Formal Chern jet of the exterior square `⋀²(V)` of the fundamental `4`-dimensional
representation of `SL₄` (rank `6`, weights `xᵢ + xⱼ` for `1 ≤ i < j ≤ 4`). -/
def sl4Wedge2ChernJet {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) : ChernJet R :=
  let x₄ := -(x₁ + x₂ + x₃)
  (lineChernJet (x₁ + x₂)).directSum ((lineChernJet (x₁ + x₃)).directSum
    ((lineChernJet (x₁ + x₄)).directSum ((lineChernJet (x₂ + x₃)).directSum
      ((lineChernJet (x₂ + x₄)).directSum (lineChernJet (x₃ + x₄))))))

@[simp] theorem sl4Wedge2ChernJet_rank {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) :
    (sl4Wedge2ChernJet x₁ x₂ x₃).rank = 6 := rfl

@[simp] theorem sl4Wedge2ChernJet_c1 {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) :
    (sl4Wedge2ChernJet x₁ x₂ x₃).c1 = 0 := by
  simp only [sl4Wedge2ChernJet, ChernJet.directSum_c1, lineChernJet_c1]; ring

@[simp] theorem sl4Wedge2ChernJet_c2 {R : Type*} [CommRing R] (x₁ x₂ x₃ : R) :
    (sl4Wedge2ChernJet x₁ x₂ x₃).c2 =
      -2 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₁ * x₂ + x₁ * x₃ + x₂ * x₃) := by
  simp only [sl4Wedge2ChernJet, ChernJet.directSum_c2, ChernJet.directSum_c1,
    lineChernJet_c1, lineChernJet_c2]; ring

/-- Second Chern class of the adjoint representation `V₁ ⊗ V₁^*` of the first `SL₄` factor equals
`-8 q₁`. -/
theorem typeA3Sq_c2_adjoint1 :
    ((sl4FundamentalChernJet (X (0 : Fin 6)) (X 1) (X 2)).tensor
      (sl4FundamentalChernJet (-X (0 : Fin 6)) (-X 1) (-X 2))).c2 = typeA3SqQuad (-8) 0 := by
  rw [ChernJet.tensor_c2_of_c1_eq_zero (sl4FundamentalChernJet_c1 ..)
    (sl4FundamentalChernJet_c1 ..)]
  simp only [sl4FundamentalChernJet_rank, sl4FundamentalChernJet_c2, typeA3SqQuad, typeA3SqQuad1,
    typeA3SqQuad2, map_neg, map_ofNat, map_zero, zero_mul, add_zero]; ring

/-- Second Chern class of `⋀²(V₁) ⊗ ⋀²(V₂)` equals `-12 q₁ - 12 q₂`. -/
theorem typeA3Sq_c2_wedge2Tensor :
    ((sl4Wedge2ChernJet (X (0 : Fin 6)) (X 1) (X 2)).tensor
      (sl4Wedge2ChernJet (X (3 : Fin 6)) (X 4) (X 5))).c2 = typeA3SqQuad (-12) (-12) := by
  rw [ChernJet.tensor_c2_of_c1_eq_zero (sl4Wedge2ChernJet_c1 ..) (sl4Wedge2ChernJet_c1 ..)]
  simp only [sl4Wedge2ChernJet_rank, sl4Wedge2ChernJet_c2, typeA3SqQuad, typeA3SqQuad1,
    typeA3SqQuad2, map_neg, map_ofNat]; ring

/-- Second Chern class of the doubled-weight representation `(2 x̄) ⊗ (2 ȳ)` equals
`-16 q₁ - 16 q₂`. -/
theorem typeA3Sq_c2_doubledTensor :
    ((sl4FundamentalChernJet (2 * X (0 : Fin 6)) (2 * X 1) (2 * X 2)).tensor
      (sl4FundamentalChernJet (2 * X (3 : Fin 6)) (2 * X 4) (2 * X 5))).c2 =
    typeA3SqQuad (-16) (-16) := by
  rw [ChernJet.tensor_c2_of_c1_eq_zero (sl4FundamentalChernJet_c1 ..)
    (sl4FundamentalChernJet_c1 ..)]
  simp only [sl4FundamentalChernJet_rank, sl4FundamentalChernJet_c2, typeA3SqQuad, typeA3SqQuad1,
    typeA3SqQuad2, map_neg, map_ofNat]; ring

/-- The image of the second Chern class map `Im(c₂) ≤ S²(T_H^*)^W` for `H = (SL₄ × SL₄) / μ`,
generated by the second Chern classes of `Ad₁`, `⋀²(V₁) ⊗ ⋀²(V₂)`, and `(2 x̄) ⊗ (2 ȳ)`. -/
def typeA3SqChernImage : AddSubgroup (ℤ × ℤ) :=
  AddSubgroup.closure ({(-8, 0), (-12, -12), (-16, -16)} : Set (ℤ × ℤ))

/-- `Im(c₂)` for `H = (SL₄ × SL₄) / μ` equals the `AddSubgroup.closure` of `{8 q₁, 4 q₁ + 4 q₂}`. -/
theorem typeA3SqChernImage_eq_closure :
    typeA3SqChernImage = AddSubgroup.closure ({(8, 0), (4, 4)} : Set (ℤ × ℤ)) := by
  apply le_antisymm
  · rw [typeA3SqChernImage, AddSubgroup.closure_le]
    rintro p (rfl | rfl | rfl)
    · have hEq : ((-8, 0) : ℤ × ℤ) = -(8, 0) := rfl
      rw [hEq]; exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure (by simp))
    · rw [show ((-12, -12) : ℤ × ℤ) = (-3 : ℤ) • (4, 4) by ext <;> decide]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) (-3)
    · rw [show ((-16, -16) : ℤ × ℤ) = (-4 : ℤ) • (4, 4) by ext <;> decide]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) (-4)
  · rw [AddSubgroup.closure_le]
    rintro p (rfl | rfl)
    · rw [show ((8, 0) : ℤ × ℤ) = -(-8, 0) by ext <;> decide]
      exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure (by simp))
    · rw [show ((4, 4) : ℤ × ℤ) = ((-12, -12) : ℤ × ℤ) - (-16, -16) by ext <;> decide]
      exact AddSubgroup.sub_mem _
        (AddSubgroup.subset_closure (by simp)) (AddSubgroup.subset_closure (by simp))

/-- Congruence characterization of `Im(c₂)` for `H = (SL₄ × SL₄) / μ`:
`(a, b) ∈ Im(c₂) ↔ 4 ∣ a ∧ 4 ∣ b ∧ 8 ∣ a + b`. -/
theorem mem_typeA3SqChernImage_iff (p : ℤ × ℤ) :
    p ∈ typeA3SqChernImage ↔ 4 ∣ p.1 ∧ 4 ∣ p.2 ∧ 8 ∣ p.1 + p.2 := by
  rw [typeA3SqChernImage_eq_closure]
  constructor
  · intro hp
    induction hp using AddSubgroup.closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;> decide
    | zero => exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
    | add _ _ _ _ hx hy =>
      exact ⟨dvd_add hx.1 hy.1, dvd_add hx.2.1 hy.2.1,
        by simpa only [Prod.fst_add, Prod.snd_add, add_add_add_comm] using dvd_add hx.2.2 hy.2.2⟩
    | neg _ _ hx =>
      exact ⟨dvd_neg.mpr hx.1, dvd_neg.mpr hx.2.1,
        by simpa only [Prod.fst_neg, Prod.snd_neg, ← neg_add] using dvd_neg.mpr hx.2.2⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩
    have hEq : p = (w - v) • ((8, 0) : ℤ × ℤ) + v • ((4, 4) : ℤ × ℤ) := by
      ext <;> simp <;> omega
    rw [hEq]
    exact AddSubgroup.add_mem _
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) (w - v))
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) v)

/-- `Im(c₂) ≤ S²(T_H^*)^W` for `H = (SL₄ × SL₄) / μ`. -/
theorem typeA3SqChernImage_le_weylQuadSubgroup :
    typeA3SqChernImage ≤ typeA3SqWeylQuadSubgroup := by
  intro p hp
  rw [mem_typeA3SqChernImage_iff] at hp
  exact (mem_typeA3SqWeylQuadSubgroup_iff p).mpr ⟨hp.2.2, dvd_sub hp.1 hp.2.1⟩

/-- `Im(c₂)` viewed as an additive subgroup of `S²(T_H^*)^W` for `H = (SL₄ × SL₄) / μ`. -/
def typeA3SqChernImageSub : AddSubgroup typeA3SqWeylQuadSubgroup :=
  typeA3SqChernImage.comap typeA3SqWeylQuadSubgroup.subtype

@[simp]
theorem mem_typeA3SqChernImageSub_iff (x : typeA3SqWeylQuadSubgroup) :
    x ∈ typeA3SqChernImageSub ↔ (x : ℤ × ℤ) ∈ typeA3SqChernImage := Iff.rfl

/-- The canonical parity homomorphism `S²(T_H^*)^W →+ ZMod 2` for `H = (SL₄ × SL₄) / μ`,
sending `(a, b) ↦ (a / 2) mod 2`. -/
def typeA3SqParityHom : typeA3SqWeylQuadSubgroup →+ ZMod 2 where
  toFun x := ((x.1.1 / 2 : ℤ) : ZMod 2)
  map_zero' := by simp
  map_add' x y := by
    obtain ⟨⟨m1, hm1⟩, ⟨k1, hk1⟩⟩ := (mem_typeA3SqWeylQuadSubgroup_iff x.1).mp x.2
    obtain ⟨⟨m2, hm2⟩, ⟨k2, hk2⟩⟩ := (mem_typeA3SqWeylQuadSubgroup_iff y.1).mp y.2
    have hdiv : (x.1.1 + y.1.1) / 2 = x.1.1 / 2 + y.1.1 / 2 := by omega
    simp only [AddSubgroup.coe_add, Prod.fst_add, hdiv, Int.cast_add]

@[simp]
theorem typeA3SqParityHom_apply (x : typeA3SqWeylQuadSubgroup) :
    typeA3SqParityHom x = ((x.1.1 / 2 : ℤ) : ZMod 2) := rfl

/-- The kernel of `typeA3SqParityHom` is precisely `Im(c₂)`. -/
theorem ker_typeA3SqParityHom : typeA3SqParityHom.ker = typeA3SqChernImageSub := by
  ext x
  rw [AddMonoidHom.mem_ker, typeA3SqParityHom_apply, mem_typeA3SqChernImageSub_iff,
    mem_typeA3SqChernImage_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := (mem_typeA3SqWeylQuadSubgroup_iff x.1).mp x.2
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨⟨t, by omega⟩, ⟨t - k, by omega⟩, ⟨m, hm⟩⟩,
    fun ⟨⟨u, hu⟩, _, _⟩ ↦ ⟨u, by omega⟩⟩

/-- The canonical nontrivial generator `2 q₁ + 6 q₂ ∈ S²(T_H^*)^W` for `H = (SL₄ × SL₄) / μ`. -/
def typeA3SqGenerator : typeA3SqWeylQuadSubgroup :=
  ⟨(2, 6), by rw [mem_typeA3SqWeylQuadSubgroup_iff]; decide⟩

@[simp] theorem typeA3SqGenerator_val : (typeA3SqGenerator : ℤ × ℤ) = (2, 6) := rfl

theorem typeA3SqParityHom_generator : typeA3SqParityHom typeA3SqGenerator = 1 := by decide

/-- The canonical additive isomorphism `S²(T_H^*)^W ⧸ Im(c₂) ≃+ ZMod 2` for
`H = (SL₄ × SL₄) / μ`. -/
noncomputable def typeA3SqWeylQuadQuotientEquiv :
    (typeA3SqWeylQuadSubgroup ⧸ typeA3SqChernImageSub) ≃+ ZMod 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq ker_typeA3SqParityHom.symm).trans
    (QuotientAddGroup.quotientKerEquivOfRightInverse typeA3SqParityHom
      (fun a ↦ a.val • typeA3SqGenerator)
      (fun a ↦ by
        fin_cases a
        · change typeA3SqParityHom ((0 : ℕ) • typeA3SqGenerator) = 0; simp
        · change typeA3SqParityHom ((1 : ℕ) • typeA3SqGenerator) = 1; simp))

@[simp]
theorem typeA3SqWeylQuadQuotientEquiv_apply (x : typeA3SqWeylQuadSubgroup) :
    typeA3SqWeylQuadQuotientEquiv (QuotientAddGroup.mk x) = typeA3SqParityHom x := rfl

@[simp]
theorem typeA3SqWeylQuadQuotientEquiv_symm_apply (a : ZMod 2) :
    typeA3SqWeylQuadQuotientEquiv.symm a = QuotientAddGroup.mk (a.val • typeA3SqGenerator) := rfl

/-- Concrete positive membership witness: `2 q₁ + 6 q₂ ∈ S²(T_H^*)^W`. -/
theorem twoQ1AddSixQ2_mem_typeA3SqWeylQuadSubgroup :
    ((2, 6) : ℤ × ℤ) ∈ typeA3SqWeylQuadSubgroup := typeA3SqGenerator.2

/-- Concrete negative membership witness: `2 q₁ + 6 q₂ ∉ Im(c₂)`. -/
theorem twoQ1AddSixQ2_not_mem_typeA3SqChernImage :
    ((2, 6) : ℤ × ℤ) ∉ typeA3SqChernImage := by
  rw [mem_typeA3SqChernImage_iff]; decide

end TypeA3Sq

end LinearAlgebra.WeylQuadratic
