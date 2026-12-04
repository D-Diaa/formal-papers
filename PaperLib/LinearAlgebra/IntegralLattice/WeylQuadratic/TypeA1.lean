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
# Type `A₁ⁿ` Character Lattices and Weyl-Invariant Quadratic Quotients

For `n ≥ 2`, let `μ = {(λ₁, …, λₙ) ∈ (μ₂)ⁿ | λ₁ ⋯ λₙ = 1}` be the maximal central subgroup of
`(SL₂)ⁿ` inside `(GL₂)ⁿ`, and form the split reductive quotient `G = (GL₂)ⁿ / μ` and split
semisimple quotient `H = (SL₂)ⁿ / μ`. This module formalizes:

1. **Character lattices and explicit `ℤ`-basis**: the sublattices `T_G^* ≤ ℤⁿ × ℤⁿ`
   (`typeA1PowGLCharLattice`) and `T_H^* ≤ ℤⁿ` (`typeA1PowCharLattice`), the restriction surjection
   `typeA1PowGLToSL` (`map_typeA1PowGLCharLattice`), and the explicit `ℤ`-basis
   `{2 x̄ₖ (k < n - 1), ∑ᵢ x̄ᵢ}` (`typeA1PowCharBasis`) via the coordinate linear equivalence
   `typeA1PowCharRepr`.
2. **Sign-flip Weyl action and diagonal quadratic forms**: the `(S₂)ⁿ`-action `typeA1PowWeylAction`
   on `ℤ[x̄₁, …, x̄ₙ]` and the uniqueness theorem `existsUnique_typeA1PowDiagQuad_of_weylInv`
   identifying `S²(T̄_H^*)^W` with diagonal forms `∑ᵢ dᵢ x̄ᵢ²` (`typeA1PowDiagQuad`).
3. **Congruence and closure presentations of `S²(T_H^*)^W` and `Im(c₂)`**: exact characterizations
   for both `n = 2` (`mem_typeA1PowWeylQuadSubgroup_two_iff`,
   `typeA1PowWeylQuadSubgroup_eq_closure_two`, `mem_typeA1PowChernImage_two_iff`) and `n ≥ 3`
   (`mem_typeA1PowWeylQuadSubgroup_iff_of_three_le`, `typeA1PowWeylQuadSubgroup_eq_closure`,
   `mem_typeA1PowChernImage_iff_of_three_le`), matching `Im(c₂)` with `pairChernJet (2 x̄ᵢ)` and
   `tensorPairChernJet x̄`.
4. **Canonical quotient isomorphism**: the parity homomorphism `typeA1PowParityHom` with kernel
   `Im(c₂)` (`ker_typeA1PowParityHom`), yielding the canonical additive equivalence
   `S²(T_H^*)^W ⧸ Im(c₂) ≃+ ZMod 2` (`typeA1PowWeylQuadQuotientEquiv`) and non-vacuity separation
   witness (`typeA1PowGenerator_not_mem_chernImage`).

## Main declarations

* `typeA1PowGLCharLattice`, `typeA1PowGLToSL`, `typeA1PowCharLattice`,
  `map_typeA1PowGLCharLattice`, `typeA1PowCharBasisVec`, `typeA1PowCharRepr`, `typeA1PowCharBasis`.
* `typeA1PowWeylAction`, `typeA1PowDiagQuad`, `existsUnique_typeA1PowDiagQuad_of_weylInv`,
  `typeA1PowBasisPolyMap`, `typeA1PowWeylQuadSubgroup`, `mem_typeA1PowWeylQuadSubgroup_two_iff`,
  `mem_typeA1PowWeylQuadSubgroup_iff_of_three_le`, `typeA1PowWeylQuadSubgroup_eq_closure_two`,
  `typeA1PowWeylQuadSubgroup_eq_closure`.
* `typeA1PowChernImage`, `pairChernJet_two_X_c2`, `tensorPairChernJet_X_c2`,
  `typeA1PowChernImage_eq_closure`, `mem_typeA1PowChernImage_two_iff`,
  `mem_typeA1PowChernImage_iff_of_three_le`, `typeA1PowChernImage_le_weylQuadSubgroup`,
  `typeA1PowChernImageSub`, `typeA1PowParityHom`, `ker_typeA1PowParityHom`,
  `typeA1PowGenerator`, `typeA1PowWeylQuadQuotientEquiv`, `typeA1PowGenerator_not_mem_chernImage`.
-/

@[expose] public section

namespace LinearAlgebra.WeylQuadratic

open MvPolynomial

/-! ## Type `A₁ⁿ` character lattice and Weyl-invariant quadratic forms -/

section TypeA1Pow

/-- The character lattice `T_G^*` of `G = (GL₂)ⁿ / μ` inside `ℤⁿ × ℤⁿ`, consisting of pairs
`(a, b)` for which all coordinate sums `a i + b i` have the same parity. -/
def typeA1PowGLCharLattice (n : ℕ) : Submodule ℤ ((Fin n → ℤ) × (Fin n → ℤ)) where
  carrier := {p | ∀ i j : Fin n, (p.1 i + p.2 i) % 2 = (p.1 j + p.2 j) % 2}
  zero_mem' _ _ := by simp
  add_mem' {p q} hp hq i j := by
    have h1 := hp i j; have h2 := hq i j
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; omega
  smul_mem' c {p} hp i j := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← mul_add]
    rw [Int.mul_emod, hp i j, ← Int.mul_emod]

@[simp]
theorem mem_typeA1PowGLCharLattice_iff {n : ℕ} (p : (Fin n → ℤ) × (Fin n → ℤ)) :
    p ∈ typeA1PowGLCharLattice n ↔ ∀ i j : Fin n, (p.1 i + p.2 i) % 2 = (p.1 j + p.2 j) % 2 :=
  Iff.rfl

/-- The restriction homomorphism `ℤ²ⁿ → ℤⁿ` from the maximal torus character lattice of `(GL₂)ⁿ`
to that of `(SL₂)ⁿ`, sending `xᵢ ↦ x̄ᵢ` and `yᵢ ↦ -x̄ᵢ`. -/
def typeA1PowGLToSL (n : ℕ) : ((Fin n → ℤ) × (Fin n → ℤ)) →ₗ[ℤ] (Fin n → ℤ) where
  toFun p i := p.1 i - p.2 i
  map_add' p q := by ext i; simp; ring
  map_smul' c p := by ext i; simp [mul_sub]

@[simp]
theorem typeA1PowGLToSL_apply {n : ℕ} (p : (Fin n → ℤ) × (Fin n → ℤ)) (i : Fin n) :
    typeA1PowGLToSL n p i = p.1 i - p.2 i := rfl

/-- The character lattice `T_H^*` of `H = (SL₂)ⁿ / μ` inside `T̄_H^* = ℤⁿ`, consisting of integer
vectors whose coordinates all have the same parity. -/
def typeA1PowCharLattice (n : ℕ) : Submodule ℤ (Fin n → ℤ) where
  carrier := {v | ∀ i j : Fin n, v i % 2 = v j % 2}
  zero_mem' _ _ := by simp
  add_mem' {u v} hu hv i j := by
    have h1 := hu i j; have h2 := hv i j; simp only [Pi.add_apply]; omega
  smul_mem' c {v} hv i j := by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [Int.mul_emod, hv i j, ← Int.mul_emod]

@[simp]
theorem mem_typeA1PowCharLattice_iff {n : ℕ} (v : Fin n → ℤ) :
    v ∈ typeA1PowCharLattice n ↔ ∀ i j : Fin n, v i % 2 = v j % 2 := Iff.rfl

/-- The image of `T_G^*` under `typeA1PowGLToSL` equals `T_H^*`. -/
theorem map_typeA1PowGLCharLattice (n : ℕ) :
    (typeA1PowGLCharLattice n).map (typeA1PowGLToSL n) = typeA1PowCharLattice n := by
  ext v
  simp only [Submodule.mem_map, mem_typeA1PowGLCharLattice_iff, mem_typeA1PowCharLattice_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩ i j; have h := hp i j; simp only [typeA1PowGLToSL_apply]; omega
  · intro hv; exact ⟨(v, 0), fun i j ↦ by simpa using hv i j, by ext i; simp⟩

/-- The `k`-th basis vector of `T_H^*` for `(SL₂)ⁿ / μ`: `2 x̄ₖ` for `k < n - 1` and `∑ᵢ x̄ᵢ` for
`k = n - 1`. -/
def typeA1PowCharBasisVec {n : ℕ} (k : Fin n) : typeA1PowCharLattice n :=
  ⟨if k.1 + 1 < n then fun i ↦ if i = k then 2 else 0 else fun _ ↦ 1, by
    intro i j
    by_cases hk : k.1 + 1 < n
    · simp only [hk, ↓reduceIte]; split_ifs <;> rfl
    · simp [hk]⟩

@[simp]
theorem typeA1PowCharBasisVec_val_of_lt {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n) (i : Fin n) :
    (typeA1PowCharBasisVec k : Fin n → ℤ) i = if i = k then 2 else 0 := by
  simp [typeA1PowCharBasisVec, hk]

@[simp]
theorem typeA1PowCharBasisVec_val_last {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (typeA1PowCharBasisVec (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) : Fin n → ℤ) i = 1 := by
  have hnot : ¬ ((n - 1) + 1 < n) := by omega
  simp [typeA1PowCharBasisVec, hnot]

/-- The coordinate equivalence `T_H^* ≃ₗ[ℤ] (Fin n → ℤ)` relative to the `ℤ`-basis
`{2 x̄ₖ (k < n - 1), ∑ᵢ x̄ᵢ}`. -/
def typeA1PowCharRepr {n : ℕ} (hn : 1 ≤ n) : typeA1PowCharLattice n ≃ₗ[ℤ] (Fin n → ℤ) where
  toFun v k :=
    if k.1 + 1 < n then (v.1 k - v.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) / 2
    else v.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  invFun c :=
    ⟨fun i ↦
      if i.1 + 1 < n then 2 * c i + c ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      else c ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩,
      fun i j ↦ by dsimp only; split_ifs <;> omega⟩
  map_add' u v := by
    ext k; simp only [Submodule.coe_add, Pi.add_apply]
    split_ifs with hk
    · have hu := u.2 k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      have hv := v.2 k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩; omega
    · rfl
  map_smul' r v := by
    ext k; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul]
    split_ifs with hk
    · have hv := v.2 k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      obtain ⟨t, ht⟩ : ∃ t : ℤ, v.1 k - v.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 2 * t :=
        ⟨(v.1 k - v.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) / 2, by omega⟩
      rw [← mul_sub, ht, show r * (2 * t) = 2 * (r * t) by ring,
        Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    · rfl
  left_inv v := by
    ext i; dsimp only
    have hnot : ¬ ((n - 1) + 1 < n) := by omega
    by_cases hi : i.1 + 1 < n
    · have hv := v.2 i ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩; simp only [hi, hnot, ↓reduceIte]; omega
    · have hi_eq : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by apply Fin.ext; dsimp only; omega
      simp [hnot, hi_eq]
  right_inv c := by
    ext k; dsimp only
    have hnot : ¬ ((n - 1) + 1 < n) := by omega
    by_cases hk : k.1 + 1 < n
    · simp only [hk, hnot, ↓reduceIte]; omega
    · have hk_eq : k = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by apply Fin.ext; dsimp only; omega
      simp [hnot, hk_eq]

@[simp]
theorem typeA1PowCharRepr_apply {n : ℕ} (hn : 1 ≤ n) (v : typeA1PowCharLattice n) (k : Fin n) :
    typeA1PowCharRepr hn v k =
      if k.1 + 1 < n then (v.1 k - v.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) / 2
      else v.1 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := rfl

@[simp]
theorem typeA1PowCharRepr_symm_apply {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℤ) (i : Fin n) :
    ((typeA1PowCharRepr hn).symm c : Fin n → ℤ) i =
      if i.1 + 1 < n then 2 * c i + c ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      else c ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := rfl

/-- The explicit `ℤ`-basis `{2 x̄ₖ (k < n - 1), ∑ᵢ x̄ᵢ}` of `T_H^*` for `(SL₂)ⁿ / μ`. -/
noncomputable def typeA1PowCharBasis {n : ℕ} (hn : 1 ≤ n) :
    Module.Basis (Fin n) ℤ (typeA1PowCharLattice n) :=
  Module.Basis.ofEquivFun (typeA1PowCharRepr hn)

@[simp]
theorem typeA1PowCharBasis_apply {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    typeA1PowCharBasis hn k = typeA1PowCharBasisVec k := by
  ext i
  rw [typeA1PowCharBasis, Module.Basis.coe_ofEquivFun, typeA1PowCharRepr_symm_apply]
  by_cases hk : k.1 + 1 < n
  · rw [typeA1PowCharBasisVec_val_of_lt hk]
    have hne : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) ≠ k := fun h ↦ by
      have hv : n - 1 = k.1 := congrArg Fin.val h; omega
    by_cases hi : i.1 + 1 < n
    · by_cases hik : i = k
      · subst hik; simp [hi, hne]
      · simp [hi, hik, hne]
    · have hik : i ≠ k := fun h ↦ hi (h ▸ hk)
      simp [hi, hik, hne]
  · have hk_eq : k = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by apply Fin.ext; dsimp only; omega
    subst hk_eq; rw [typeA1PowCharBasisVec_val_last hn]
    by_cases hi : i.1 + 1 < n
    · have hne : i ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := fun h ↦ by
        have hv : i.1 = n - 1 := congrArg Fin.val h; omega
      simp [hi, hne]
    · simp [hi]

/-- The algebra automorphism of `ℤ[x̄₁, …, x̄ₙ]` induced by a sign-flip Weyl element
`ε : Fin n → Bool` in `(S₂)ⁿ`, sending `x̄ᵢ ↦ (-1)^{ε i} x̄ᵢ`. -/
noncomputable def typeA1PowWeylAction {n : ℕ} (ε : Fin n → Bool) :
    MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  aeval fun i ↦ if ε i then -(X i) else X i

@[simp]
theorem typeA1PowWeylAction_X {n : ℕ} (ε : Fin n → Bool) (i : Fin n) :
    typeA1PowWeylAction ε (X i) = if ε i then -(X i) else X i := by
  simp [typeA1PowWeylAction]

/-- The diagonal quadratic polynomial `∑ᵢ d i · x̄ᵢ²` in `S²(T̄_H^*)^W = ℤ[x̄₁, …, x̄ₙ]₂^W`. -/
noncomputable def typeA1PowDiagQuad {n : ℕ} (d : Fin n → ℤ) : MvPolynomial (Fin n) ℤ :=
  ∑ i : Fin n, C (d i) * X i ^ 2

/-- The diagonal quadratic polynomial `∑ᵢ d i · x̄ᵢ²` is homogeneous of degree `2`. -/
theorem isHomogeneous_typeA1PowDiagQuad {n : ℕ} (d : Fin n → ℤ) :
    (typeA1PowDiagQuad d).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ by
    simpa using (isHomogeneous_C (Fin n) (d i)).mul ((isHomogeneous_X ℤ i).pow 2)

/-- Every diagonal quadratic polynomial `∑ᵢ d i · x̄ᵢ²` is invariant under `(S₂)ⁿ`. -/
theorem typeA1PowWeylAction_diagQuad {n : ℕ} (ε : Fin n → Bool) (d : Fin n → ℤ) :
    typeA1PowWeylAction ε (typeA1PowDiagQuad d) = typeA1PowDiagQuad d := by
  simp only [typeA1PowDiagQuad, map_sum, map_mul, map_pow, typeA1PowWeylAction_X]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hC : typeA1PowWeylAction ε (C (d i)) = C (d i) := by simp [typeA1PowWeylAction]
  rw [hC]; cases ε i <;> simp

/-- Every `(S₂)ⁿ`-invariant homogeneous degree-`2` polynomial in `ℤ[x̄₁, …, x̄ₙ]` is uniquely of the
form `∑ᵢ d i · x̄ᵢ²`. -/
theorem existsUnique_typeA1PowDiagQuad_of_weylInv {n : ℕ} {p : MvPolynomial (Fin n) ℤ}
    (hp : p.IsHomogeneous 2) (hinv : ∀ ε : Fin n → Bool, typeA1PowWeylAction ε p = p) :
    ∃! d : Fin n → ℤ, p = typeA1PowDiagQuad d := by
  classical
  have hcoeff_diag (d : Fin n → ℤ) (i : Fin n) :
      (typeA1PowDiagQuad d).coeff (Finsupp.single i 2) = d i := by
    simp only [typeA1PowDiagQuad, coeff_sum, coeff_C_mul, X_pow_eq_monomial, coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : Finsupp.single j 2 ≠ Finsupp.single i 2 := fun h ↦ by
        have := DFunLike.congr_fun h j; simp [hji] at this
      simp [hne]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hdeg {q : MvPolynomial (Fin n) ℤ} (hq : q.IsHomogeneous 2) {m : Fin n →₀ ℕ}
      (hm : q.coeff m ≠ 0) : ∑ j ∈ m.support, m j = 2 := by
    simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum] using hq hm
  refine ⟨fun i ↦ p.coeff (Finsupp.single i 2), ?_, fun d hd ↦ by ext i; rw [hd, hcoeff_diag]⟩
  ext m
  by_cases hm_deg : ∑ j ∈ m.support, m j = 2
  · by_cases hm_even : ∀ i : Fin n, Even (m i)
    · have hne0 : m ≠ 0 := fun h0 ↦ by simp [h0] at hm_deg
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne0
      obtain ⟨t, ht⟩ := hm_even i
      have hi_pos : 0 < m i := Nat.pos_of_ne_zero hi
      have himem : i ∈ m.support := Finsupp.mem_support_iff.mpr hi
      have hrest : ∑ j ∈ m.support.erase i, m j = 0 := by
        have := Finset.add_sum_erase m.support (fun j ↦ m j) himem; omega
      have hm_eq : m = Finsupp.single i 2 := by
        ext j
        by_cases hji : j = i
        · subst hji; have := Finset.add_sum_erase m.support (fun j ↦ m j) himem
          simp only [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hji]
          by_cases hj : j ∈ m.support
          · exact Finset.sum_eq_zero_iff.mp hrest j (Finset.mem_erase.mpr ⟨hji, hj⟩)
          · exact Finsupp.notMem_support_iff.mp hj
      subst hm_eq; rw [hcoeff_diag]
    · push Not at hm_even
      obtain ⟨i, hi_odd⟩ := hm_even
      let ε : Fin n → Bool := fun j ↦ decide (j = i)
      have hact : ∀ q : MvPolynomial (Fin n) ℤ,
          (typeA1PowWeylAction ε q).coeff m = (-1 : ℤ) ^ (m i) * q.coeff m := by
        intro q
        induction q using MvPolynomial.induction_on' with
        | monomial s a =>
          have hmono : typeA1PowWeylAction ε (monomial s a) =
              monomial s (((-1 : ℤ) ^ (s i)) * a) := by
            rw [monomial_eq, map_mul, typeA1PowWeylAction, aeval_C, algebraMap_eq,
              map_finsuppProd, monomial_eq, map_mul]
            simp only [map_pow, aeval_X, Finsupp.prod]
            have hsign : ∏ j ∈ s.support,
                  ((if ε j then -(X j : MvPolynomial (Fin n) ℤ) else X j) ^ s j) =
                C ((-1 : ℤ) ^ (s i)) * ∏ j ∈ s.support, (X j : MvPolynomial (Fin n) ℤ) ^ s j := by
              have hfac (j : Fin n) :
                  (if ε j then -(X j : MvPolynomial (Fin n) ℤ) else X j) ^ s j =
                    C ((if ε j then (-1 : ℤ) else 1) ^ s j) * X j ^ s j := by
                cases ε j
                · simp
                · simp only [↓reduceIte]
                  rw [neg_eq_neg_one_mul (X j : MvPolynomial (Fin n) ℤ), mul_pow,
                    map_pow, map_neg, map_one]
              simp_rw [hfac, Finset.prod_mul_distrib, ← map_prod]
              congr 2
              by_cases him : i ∈ s.support
              · rw [Finset.prod_eq_single i]
                · simp [ε]
                · intro j _ hji; simp [ε, hji]
                · intro hi'; exact (hi' him).elim
              · rw [Finsupp.notMem_support_iff.mp him, pow_zero]
                exact Finset.prod_eq_one fun j hj ↦ by
                  have hji : j ≠ i := fun h ↦ him (h ▸ hj)
                  simp [ε, hji]
            rw [hsign, map_pow]; ring
          rw [hmono, coeff_monomial, coeff_monomial]
          split_ifs with hsm
          · subst hsm; rfl
          · simp
        | add _ _ ih₁ ih₂ =>
          rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, Finsupp.add_apply, ih₁, ih₂, mul_add]
      have heq := congrArg (fun r : MvPolynomial (Fin n) ℤ ↦ r.coeff m) (hinv ε)
      rw [hact, Odd.neg_one_pow hi_odd, neg_one_mul] at heq
      have hp0 : p.coeff m = 0 := by omega
      have hd0 : (typeA1PowDiagQuad fun j ↦ p.coeff (Finsupp.single j 2)).coeff m = 0 := by
        simp only [typeA1PowDiagQuad, coeff_sum, coeff_C_mul, X_pow_eq_monomial, coeff_monomial]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : Finsupp.single j 2 ≠ m := fun h ↦
          Nat.not_even_iff_odd.mpr hi_odd (by rw [← h, Finsupp.single_apply]; split_ifs <;> simp)
        simp [hne]
      rw [hp0, hd0]
  · have hp0 : p.coeff m = 0 := by by_contra hne; exact hm_deg (hdeg hp hne)
    have hd0 : (typeA1PowDiagQuad fun j ↦ p.coeff (Finsupp.single j 2)).coeff m = 0 := by
      by_contra hne; exact hm_deg (hdeg (isHomogeneous_typeA1PowDiagQuad _) hne)
    rw [hp0, hd0]

/-- The algebra inclusion `ℤ[z₁, …, zₙ] →ₐ[ℤ] ℤ[x̄₁, …, x̄ₙ]` induced by the `T_H^*`-basis
`zₖ ↦ 2 x̄ₖ` (`k < n - 1`) and `zₙ ↦ ∑ᵢ x̄ᵢ`, modeling `S(T_H^*) ↪ S(T̄_H^*)`. -/
noncomputable def typeA1PowBasisPolyMap {n : ℕ} :
    MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  aeval fun k ↦ if k.1 + 1 < n then 2 * X k else ∑ i : Fin n, X i

@[simp]
theorem typeA1PowBasisPolyMap_X_of_lt {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n) :
    typeA1PowBasisPolyMap (X k) = (2 : MvPolynomial (Fin n) ℤ) * X k := by
  simp [typeA1PowBasisPolyMap, hk]

@[simp]
theorem typeA1PowBasisPolyMap_X_last {n : ℕ} (hn : 1 ≤ n) :
    typeA1PowBasisPolyMap (X ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) = ∑ i : Fin n, X i := by
  have hnot : ¬ ((n - 1) + 1 < n) := by omega
  simp [typeA1PowBasisPolyMap, hnot]

/-- The subgroup `S²(T_H^*)^W` of Weyl-invariant integral quadratic forms on `T_H^*` for
`H = (SL₂)ⁿ / μ`, realized in the coordinate carrier `Fin n → ℤ` via `d ↦ ∑ᵢ d i · x̄ᵢ²`. -/
def typeA1PowWeylQuadSubgroup (n : ℕ) : AddSubgroup (Fin n → ℤ) where
  carrier := {d | ∃ q : MvPolynomial (Fin n) ℤ, q.IsHomogeneous 2 ∧
    typeA1PowBasisPolyMap q = typeA1PowDiagQuad d}
  zero_mem' := ⟨0, isHomogeneous_zero _ _ _, by simp [typeA1PowDiagQuad]⟩
  add_mem' {d₁ d₂} h₁ h₂ := by
    obtain ⟨q₁, hq₁, heq₁⟩ := h₁; obtain ⟨q₂, hq₂, heq₂⟩ := h₂
    refine ⟨q₁ + q₂, hq₁.add hq₂, ?_⟩
    rw [map_add, heq₁, heq₂]; simp [typeA1PowDiagQuad, Finset.sum_add_distrib, add_mul]
  neg_mem' {d} hd := by
    obtain ⟨q, hq, heq⟩ := hd
    exact ⟨-q, hq.neg, by rw [map_neg, heq]; simp [typeA1PowDiagQuad]⟩

@[simp]
theorem mem_typeA1PowWeylQuadSubgroup_iff {n : ℕ} (d : Fin n → ℤ) :
    d ∈ typeA1PowWeylQuadSubgroup n ↔
      ∃ q : MvPolynomial (Fin n) ℤ, q.IsHomogeneous 2 ∧
        typeA1PowBasisPolyMap q = typeA1PowDiagQuad d := Iff.rfl

private theorem single_four_mem_typeA1PowWeylQuadSubgroup {n : ℕ} {k : Fin n} (hk : k.1 + 1 < n) :
    Pi.single (M := fun _ ↦ ℤ) k (4 : ℤ) ∈ typeA1PowWeylQuadSubgroup n := by
  classical
  refine ⟨X k ^ 2, by simpa using (isHomogeneous_X ℤ k).pow 2, ?_⟩
  rw [map_pow, typeA1PowBasisPolyMap_X_of_lt hk, typeA1PowDiagQuad, Finset.sum_eq_single k]
  · simp [Pi.single_eq_same]; ring
  · intro i _ hik; simp [Pi.single_eq_of_ne hik]
  · intro hk'; exact (hk' (Finset.mem_univ k)).elim

private theorem const_two_mem_typeA1PowWeylQuadSubgroup {n : ℕ} (hn : 1 ≤ n) :
    (fun _ : Fin n ↦ (2 : ℤ)) ∈ typeA1PowWeylQuadSubgroup n := by
  classical
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  let T : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.1 + 1 < n
  let q : MvPolynomial (Fin n) ℤ :=
    (∑ k ∈ T, X k ^ 2) + 2 * X last ^ 2 +
      (∑ k ∈ T, ∑ l ∈ T.filter (fun l ↦ k.1 < l.1), X k * X l) -
      2 * X last * (∑ k ∈ T, X k)
  refine ⟨q, ?_, ?_⟩
  · have hx (i : Fin n) := isHomogeneous_X ℤ i
    have hsq (i : Fin n) : ((X i : MvPolynomial (Fin n) ℤ) ^ 2).IsHomogeneous 2 := by
      simpa using (hx i).pow 2
    have hC2 : ((2 : MvPolynomial (Fin n) ℤ)).IsHomogeneous 0 := by
      simpa using isHomogeneous_C (Fin n) (2 : ℤ)
    have h2last : ((2 : MvPolynomial (Fin n) ℤ) * X last ^ 2).IsHomogeneous 2 := by
      simpa using hC2.mul (hsq last)
    have h2xlast : ((2 : MvPolynomial (Fin n) ℤ) * X last).IsHomogeneous 1 := by
      simpa using hC2.mul (hx last)
    refine (((IsHomogeneous.sum _ _ _ fun k _ ↦ hsq k).add h2last).add
      (IsHomogeneous.sum _ _ _ fun k _ ↦ IsHomogeneous.sum _ _ _ fun l _ ↦ by
        simpa using (hx k).mul (hx l))).sub ?_
    simpa using h2xlast.mul (IsHomogeneous.sum _ _ _ fun k _ ↦ hx k)
  · let S : MvPolynomial (Fin n) ℤ := ∑ i ∈ T, X i
    have hT_eq : Finset.univ.erase last = T := by
      ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, T, Finset.mem_filter,
        true_and, ne_eq, Fin.ext_iff, last]; omega
    have hS_full : ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) = S + X last := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ last), hT_eq]
    have hS_sq : S ^ 2 = (∑ k ∈ T, (X k : MvPolynomial (Fin n) ℤ) ^ 2) +
        2 * ∑ k ∈ T, ∑ l ∈ T.filter (fun l ↦ k.1 < l.1),
          (X k : MvPolynomial (Fin n) ℤ) * X l := by
      have h1 : S ^ 2 = ∑ k ∈ T, ∑ l ∈ T, (X k : MvPolynomial (Fin n) ℤ) * X l := by
        simp only [S, sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      have h2 : ∑ k ∈ T, ∑ l ∈ T, (X k : MvPolynomial (Fin n) ℤ) * X l =
          (∑ k ∈ T, (X k : MvPolynomial (Fin n) ℤ) ^ 2) +
          (∑ k ∈ T, ∑ l ∈ T.filter (fun l ↦ k.1 < l.1), (X k : MvPolynomial (Fin n) ℤ) * X l) +
          (∑ k ∈ T, ∑ l ∈ T.filter (fun l ↦ l.1 < k.1), (X k : MvPolynomial (Fin n) ℤ) * X l) := by
        simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [add_assoc, ← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ hk]
        have hsum_er :
            ∑ x ∈ T, ((if k.1 < x.1 then (X k : MvPolynomial (Fin n) ℤ) * X x else 0) +
                if x.1 < k.1 then X k * X x else 0) =
              ∑ l ∈ T.erase k, (X k : MvPolynomial (Fin n) ℤ) * X l := by
          rw [← Finset.add_sum_erase _ _ hk]
          simp only [lt_irrefl, ↓reduceIte, add_zero, zero_add]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.mem_erase.mp hl).1) with h | h <;>
            simp [h, h.not_gt]
        rw [hsum_er, sq]
      have h3 : ∑ k ∈ T, ∑ l ∈ T.filter (fun l ↦ l.1 < k.1), (X k : MvPolynomial (Fin n) ℤ) * X l =
          ∑ k ∈ T, ∑ l ∈ T.filter (fun l ↦ k.1 < l.1), (X k : MvPolynomial (Fin n) ℤ) * X l := by
        simp only [Finset.sum_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          split_ifs <;> simp [mul_comm]
      rw [h1, h2, h3]; ring
    have h1 : ∑ k ∈ T, typeA1PowBasisPolyMap (X k) ^ 2 = 4 * ∑ k ∈ T, X k ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [typeA1PowBasisPolyMap_X_of_lt (Finset.mem_filter.mp hk).2]; ring
    have h3 : ∑ k ∈ T, ∑ l ∈ T.filter (fun l ↦ k.1 < l.1),
          typeA1PowBasisPolyMap (X k) * typeA1PowBasisPolyMap (X l) =
        4 * ∑ k ∈ T, ∑ l ∈ T.filter (fun l ↦ k.1 < l.1), X k * X l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [typeA1PowBasisPolyMap_X_of_lt (Finset.mem_filter.mp hk).2,
        typeA1PowBasisPolyMap_X_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2]; ring
    have h4 : ∑ k ∈ T, typeA1PowBasisPolyMap (X k) = 2 * S := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦
        typeA1PowBasisPolyMap_X_of_lt (Finset.mem_filter.mp hk).2
    have hdiag : typeA1PowDiagQuad (fun _ : Fin n ↦ (2 : ℤ)) =
        2 * (∑ k ∈ T, X k ^ 2) + 2 * X last ^ 2 := by
      unfold typeA1PowDiagQuad
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ last), hT_eq, Finset.mul_sum]; simp
    simp only [q, map_sub, map_add, map_sum, map_mul, map_pow, map_ofNat]
    rw [h1, h3, h4, typeA1PowBasisPolyMap_X_last hn, hS_full, hdiag]
    have hS2 : 2 * (∑ k ∈ T, (X k : MvPolynomial (Fin n) ℤ) ^ 2) +
          4 * (∑ k ∈ T, ∑ l ∈ T.filter (fun l ↦ k.1 < l.1),
            (X k : MvPolynomial (Fin n) ℤ) * X l) = 2 * S ^ 2 := by
      rw [hS_sq]; ring
    calc
      4 * ∑ k ∈ T, X k ^ 2 + 2 * (S + X last) ^ 2 +
          4 * ∑ k ∈ T, ∑ l ∈ T.filter (fun l ↦ k.1 < l.1), X k * X l -
          2 * (S + X last) * (2 * S)
        = (2 * ∑ k ∈ T, X k ^ 2 +
            4 * ∑ k ∈ T, ∑ l ∈ T.filter (fun l ↦ k.1 < l.1), X k * X l) +
            2 * ∑ k ∈ T, X k ^ 2 + 2 * X last ^ 2 - 2 * S ^ 2 := by ring
      _ = 2 * ∑ k ∈ T, X k ^ 2 + 2 * X last ^ 2 := by rw [hS2]; ring

/-- Necessity direction of the congruence characterization of `S²(T_H^*)^W` for `n ≥ 2`. -/
private theorem typeA1PowWeylQuadSubgroup_congruences {n : ℕ} (hn : 2 ≤ n) {d : Fin n → ℤ}
    (hd : d ∈ typeA1PowWeylQuadSubgroup n) :
    if n = 2 then 4 ∣ d ⟨0, by omega⟩ + d ⟨1, by omega⟩
    else (∀ i : Fin n, 2 ∣ d i) ∧ (∀ i j : Fin n, 4 ∣ d i - d j) := by
  classical
  obtain ⟨q, hq_hom, hq_eq⟩ := hd
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast_not : ¬ (last.1 + 1 < n) := by simp [last]; omega
  have heval (v : Fin n → ℤ) :
      eval (fun k : Fin n ↦ if k.1 + 1 < n then 2 * v k else ∑ i, v i) q =
        ∑ i : Fin n, d i * v i ^ 2 := by
    have h := congrArg (eval v) hq_eq
    rw [typeA1PowBasisPolyMap, eval_aeval_apply] at h
    have harg : (fun k : Fin n ↦ eval v
          (if k.1 + 1 < n then (2 : MvPolynomial (Fin n) ℤ) * X k else ∑ i : Fin n, X i)) =
        fun k : Fin n ↦ if k.1 + 1 < n then 2 * v k else ∑ i, v i := by
      funext k; split_ifs <;> simp
    rw [harg] at h; simpa [typeA1PowDiagQuad] using h
  have h4sum (k : Fin n) (hk : k.1 + 1 < n) : 4 ∣ d k + d last := by
    have hkne : k ≠ last := fun heq ↦ hlast_not (heq ▸ hk)
    let v : Fin n → ℤ := fun i ↦ if i = k then 1 else if i = last then -1 else 0
    have hv_sum : ∑ i : Fin n, v i = 0 := by
      rw [sum_fin_eq_of_support_pair hkne v (fun i h1 h2 ↦ by simp [v, h1, h2])]
      simp [v, hkne.symm]
    have harg : (fun i : Fin n ↦ if i.1 + 1 < n then 2 * v i else ∑ j, v j) =
        fun i ↦ 2 * Pi.single (M := fun _ ↦ ℤ) k (1 : ℤ) i := by
      funext i
      by_cases hilt : i.1 + 1 < n
      · have hil : i ≠ last := fun heq ↦ hlast_not (heq ▸ hilt)
        simp only [hilt, ↓reduceIte, v, Pi.single_apply]
        by_cases hik : i = k <;> simp [hik, hil]
      · have hik : i ≠ k := fun heq ↦ hilt (heq ▸ hk)
        simp [hilt, hv_sum, hik]
    have hrhs : ∑ i : Fin n, d i * v i ^ 2 = d k + d last := by
      rw [sum_fin_eq_of_support_pair hkne (fun i ↦ d i * v i ^ 2)
        (fun i h1 h2 ↦ by simp [v, h1, h2])]
      simp [v, hkne.symm]
    have h := heval v
    rw [harg, isHomogeneous_eval_smul hq_hom 2, hrhs] at h
    exact ⟨eval (Pi.single k 1) q, by linarith⟩
  split_ifs with hn2
  · subst hn2; exact h4sum (0 : Fin 2) (by decide)
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi0lt : i0.1 + 1 < n := by simp [i0]; omega
    have hi1lt : i1.1 + 1 < n := by simp [i1]; omega
    have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
    have hi0l : i0 ≠ last := fun h ↦ hlast_not (h ▸ hi0lt)
    have hi1l : i1 ≠ last := fun h ↦ hlast_not (h ▸ hi1lt)
    let v₁ : Fin n → ℤ := fun i ↦
      if i = i0 then 1 else if i = i1 then 1 else if i = last then -2 else 0
    let v₂ : Fin n → ℤ := fun i ↦ if i = i0 then 1 else if i = i1 then -1 else 0
    let u₁ : Fin n → ℤ := fun i ↦ if i = i0 then 1 else if i = i1 then 1 else 0
    let u₂ : Fin n → ℤ := fun i ↦ if i = i0 then 1 else if i = i1 then -1 else 0
    have hv₁_sum : ∑ i : Fin n, v₁ i = 0 := by
      rw [sum_fin_eq_of_support_triple hi01 hi0l hi1l v₁
        (fun i h1 h2 h3 ↦ by simp [v₁, h1, h2, h3])]
      simp [v₁, hi01.symm, hi0l.symm, hi1l.symm]
    have hv₂_sum : ∑ i : Fin n, v₂ i = 0 := by
      rw [sum_fin_eq_of_support_pair hi01 v₂ (fun i h1 h2 ↦ by simp [v₂, h1, h2])]
      simp [v₂, hi01.symm]
    have harg₁ : (fun i : Fin n ↦ if i.1 + 1 < n then 2 * v₁ i else ∑ j, v₁ j) =
        fun i ↦ 2 * u₁ i := by
      funext i; by_cases hilt : i.1 + 1 < n
      · have hil : i ≠ last := fun h ↦ hlast_not (h ▸ hilt)
        simp only [hilt, ↓reduceIte, v₁, u₁]; split_ifs <;> simp_all
      · have h0 : i ≠ i0 := fun h ↦ hilt (h ▸ hi0lt)
        have h1 : i ≠ i1 := fun h ↦ hilt (h ▸ hi1lt)
        simp [hilt, hv₁_sum, u₁, h0, h1]
    have harg₂ : (fun i : Fin n ↦ if i.1 + 1 < n then 2 * v₂ i else ∑ j, v₂ j) =
        fun i ↦ 2 * u₂ i := by
      funext i; by_cases hilt : i.1 + 1 < n
      · simp only [hilt, ↓reduceIte, v₂, u₂]
      · have h0 : i ≠ i0 := fun h ↦ hilt (h ▸ hi0lt)
        have h1 : i ≠ i1 := fun h ↦ hilt (h ▸ hi1lt)
        simp [hilt, hv₂_sum, u₂, h0, h1]
    have hrhs₁ : ∑ i : Fin n, d i * v₁ i ^ 2 = d i0 + d i1 + 4 * d last := by
      rw [sum_fin_eq_of_support_triple hi01 hi0l hi1l (fun i ↦ d i * v₁ i ^ 2)
        (fun i h1 h2 h3 ↦ by simp [v₁, h1, h2, h3])]
      simp only [v₁, ↓reduceIte, hi01.symm, hi0l.symm, hi1l.symm]; ring
    have hrhs₂ : ∑ i : Fin n, d i * v₂ i ^ 2 = d i0 + d i1 := by
      rw [sum_fin_eq_of_support_pair hi01 (fun i ↦ d i * v₂ i ^ 2)
        (fun i h1 h2 ↦ by simp [v₂, h1, h2])]
      simp only [v₂, ↓reduceIte, hi01.symm]; ring
    have h1 := heval v₁; have h2 := heval v₂
    rw [harg₁, isHomogeneous_eval_smul hq_hom 2, hrhs₁] at h1
    rw [harg₂, isHomogeneous_eval_smul hq_hom 2, hrhs₂] at h2
    obtain ⟨t, ht⟩ := eval_sub_eval_even_of_mod_two_eq u₁ u₂
      (fun i ↦ by dsimp [u₁, u₂]; split_ifs <;> rfl) q
    have hdlast_even : 2 ∣ d last := ⟨t, by linarith⟩
    have h4_all (i : Fin n) : 4 ∣ d i + d last := by
      by_cases hilt : i.1 + 1 < n
      · exact h4sum i hilt
      · have hi_eq : i = last := by ext; simp [last]; omega
        subst hi_eq; obtain ⟨u, hu⟩ := hdlast_even; exact ⟨u, by omega⟩
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · obtain ⟨a, ha⟩ := h4_all i; obtain ⟨u, hu⟩ := hdlast_even; exact ⟨2 * a - u, by omega⟩
    · obtain ⟨ti, hti⟩ := h4_all i; obtain ⟨tj, htj⟩ := h4_all j; exact ⟨ti - tj, by omega⟩

/-- Congruence characterization of `S²(T_H^*)^W` for `n = 2`: `4 ∣ d 0 + d 1`. -/
theorem mem_typeA1PowWeylQuadSubgroup_two_iff (d : Fin 2 → ℤ) :
    d ∈ typeA1PowWeylQuadSubgroup 2 ↔ 4 ∣ d 0 + d 1 := by
  constructor
  · intro hd; simpa using typeA1PowWeylQuadSubgroup_congruences (n := 2) (by decide) hd
  · rintro ⟨c, hc⟩
    have h1 : Pi.single (M := fun _ ↦ ℤ) (0 : Fin 2) (4 : ℤ) ∈ typeA1PowWeylQuadSubgroup 2 :=
      single_four_mem_typeA1PowWeylQuadSubgroup (by decide)
    have h2 : (fun i : Fin 2 ↦ if i = 0 then (-1 : ℤ) else 1) ∈ typeA1PowWeylQuadSubgroup 2 := by
      refine ⟨X 1 ^ 2 - X 0 * X 1, ?_, ?_⟩
      · have hsq : ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ 2).IsHomogeneous 2 := by
          simpa using (isHomogeneous_X ℤ (1 : Fin 2)).pow 2
        have hmul : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) * X 1).IsHomogeneous 2 := by
          simpa using (isHomogeneous_X ℤ (0 : Fin 2)).mul (isHomogeneous_X ℤ (1 : Fin 2))
        exact hsq.sub hmul
      · have hX0 := typeA1PowBasisPolyMap_X_of_lt (n := 2) (k := 0) (by decide)
        have hX1 : typeA1PowBasisPolyMap (X (1 : Fin 2)) = X (0 : Fin 2) + X (1 : Fin 2) := by
          simpa [Fin.sum_univ_two] using typeA1PowBasisPolyMap_X_last (n := 2) (by decide)
        have hne10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [map_sub, map_pow, map_mul, hX0, hX1, typeA1PowDiagQuad, Fin.sum_univ_two,
          ↓reduceIte, hne10, map_neg, map_one]; ring
    have hEq : d = c • Pi.single (M := fun _ ↦ ℤ) (0 : Fin 2) (4 : ℤ) +
        d 1 • (fun i : Fin 2 ↦ if i = 0 then (-1 : ℤ) else 1) := by
      ext i; fin_cases i <;> simp; omega
    rw [hEq]
    exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ h1 c) (AddSubgroup.zsmul_mem _ h2 (d 1))

private theorem typeA1Pow_decomp_of_three_le {n : ℕ} (hn : 3 ≤ n) {d : Fin n → ℤ}
    (heven : ∀ i : Fin n, 2 ∣ d i) (hmod4 : ∀ i j : Fin n, 4 ∣ d i - d j) :
    ∃ (c : Fin n → ℤ) (r : ℤ),
      d = (∑ k : Fin n with k.1 + 1 < n, c k • Pi.single (M := fun _ ↦ ℤ) k (4 : ℤ)) +
        r • (fun _ : Fin n ↦ (2 : ℤ)) := by
  classical
  let last : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨r, hr⟩ := heven last
  choose c hc using fun k : Fin n ↦ hmod4 k last
  refine ⟨c, r, ?_⟩
  ext i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hilt : i.1 + 1 < n
  · rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; have := hc i; omega
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hilt⟩)).elim
  · have hi_eq : i = last := by ext; simp [last]; omega
    subst hi_eq; rw [Finset.sum_eq_zero]
    · omega
    · intro k hk
      have hklt := (Finset.mem_filter.mp hk).2
      have hkne : last ≠ k := fun h ↦ by rw [← h] at hklt; simp [last] at hklt; omega
      simp [hkne]

/-- Congruence characterization of `S²(T_H^*)^W` for `n ≥ 3`: every `d i` is even and
`d i ≡ d j (mod 4)`. -/
theorem mem_typeA1PowWeylQuadSubgroup_iff_of_three_le {n : ℕ} (hn : 3 ≤ n) (d : Fin n → ℤ) :
    d ∈ typeA1PowWeylQuadSubgroup n ↔
      (∀ i : Fin n, 2 ∣ d i) ∧ (∀ i j : Fin n, 4 ∣ d i - d j) := by
  have hne : n ≠ 2 := by omega
  constructor
  · intro hd; simpa [hne] using typeA1PowWeylQuadSubgroup_congruences (by omega : 2 ≤ n) hd
  · rintro ⟨heven, hmod4⟩
    obtain ⟨c, r, hEq⟩ := typeA1Pow_decomp_of_three_le hn heven hmod4
    rw [hEq]
    exact AddSubgroup.add_mem _
      (AddSubgroup.sum_mem _ fun k hk ↦ AddSubgroup.zsmul_mem _
        (single_four_mem_typeA1PowWeylQuadSubgroup (Finset.mem_filter.mp hk).2) (c k))
      (AddSubgroup.zsmul_mem _ (const_two_mem_typeA1PowWeylQuadSubgroup (by omega)) r)

/-- For `n = 2`, `S²(T_H^*)^W` equals the `AddSubgroup.closure` of `{4 x̄₀², -x̄₀² + x̄₁²}`. -/
theorem typeA1PowWeylQuadSubgroup_eq_closure_two :
    typeA1PowWeylQuadSubgroup 2 =
      AddSubgroup.closure
        ({Pi.single (M := fun _ ↦ ℤ) (0 : Fin 2) (4 : ℤ),
          fun i ↦ if i = 0 then -1 else 1} : Set (Fin 2 → ℤ)) := by
  apply le_antisymm
  · intro d hd
    obtain ⟨k, hk⟩ := (mem_typeA1PowWeylQuadSubgroup_two_iff d).mp hd
    have hEq : d = k • Pi.single (M := fun _ ↦ ℤ) (0 : Fin 2) (4 : ℤ) +
        d 1 • (fun i : Fin 2 ↦ if i = 0 then (-1 : ℤ) else 1) := by
      ext i; fin_cases i <;> simp; omega
    rw [hEq]
    exact AddSubgroup.add_mem _
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) k)
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) (d 1))
  · rw [AddSubgroup.closure_le]
    rintro d (rfl | rfl) <;> exact (mem_typeA1PowWeylQuadSubgroup_two_iff _).mpr (by decide)

/-- For `n ≥ 3`, `S²(T_H^*)^W` equals the `AddSubgroup.closure` of
`{4 x̄ₖ² | k < n - 1} ∪ {2 ∑ᵢ x̄ᵢ²}`. -/
theorem typeA1PowWeylQuadSubgroup_eq_closure {n : ℕ} (hn : 3 ≤ n) :
    typeA1PowWeylQuadSubgroup n =
      AddSubgroup.closure
        (({d : Fin n → ℤ | ∃ k : Fin n, k.1 + 1 < n ∧ d = Pi.single (M := fun _ ↦ ℤ) k (4 : ℤ)}) ∪
          {fun _ ↦ (2 : ℤ)}) := by
  apply le_antisymm
  · intro d hd
    obtain ⟨heven, hmod4⟩ := (mem_typeA1PowWeylQuadSubgroup_iff_of_three_le hn d).mp hd
    obtain ⟨c, r, hEq⟩ := typeA1Pow_decomp_of_three_le hn heven hmod4
    rw [hEq]
    exact AddSubgroup.add_mem _
      (AddSubgroup.sum_mem _ fun k hk ↦ AddSubgroup.zsmul_mem _
        (AddSubgroup.subset_closure (Or.inl ⟨k, (Finset.mem_filter.mp hk).2, rfl⟩)) (c k))
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Or.inr rfl)) r)
  · rw [AddSubgroup.closure_le]
    rintro d (⟨k, hk, rfl⟩ | rfl)
    · exact single_four_mem_typeA1PowWeylQuadSubgroup hk
    · exact const_two_mem_typeA1PowWeylQuadSubgroup (by omega)

/-- The image of the second Chern class map `Im(c₂) ≤ S²(T_H^*)^W` for `H = (SL₂)ⁿ / μ`,
generated by `pairChernJet (2 x̄ᵢ)` (`-4 x̄ᵢ²`) and `tensorPairChernJet x̄` (`-2^{n-1} ∑ᵢ x̄ᵢ²`). -/
def typeA1PowChernImage (n : ℕ) : AddSubgroup (Fin n → ℤ) :=
  AddSubgroup.closure
    (Set.range (fun i : Fin n ↦ Pi.single (M := fun _ ↦ ℤ) i (-4 : ℤ)) ∪
      {fun _ ↦ -((2 ^ (n - 1) : ℕ) : ℤ)})

/-- The polynomial realized by `pairChernJet (2 x̄ᵢ)` matches
`typeA1PowDiagQuad (Pi.single i (-4))`. -/
theorem pairChernJet_two_X_c2 {n : ℕ} (i : Fin n) :
    (pairChernJet ((2 : MvPolynomial (Fin n) ℤ) * X i)).c2 =
      typeA1PowDiagQuad (Pi.single (M := fun _ ↦ ℤ) i (-4 : ℤ)) := by
  classical
  rw [pairChernJet_c2, typeA1PowDiagQuad, Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]; ring
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- The polynomial realized by `tensorPairChernJet X` matches
`typeA1PowDiagQuad (fun _ ↦ -(2 ^ (n - 1)))` for `n ≥ 1`. -/
theorem tensorPairChernJet_X_c2 {n : ℕ} (hn : 1 ≤ n) :
    (tensorPairChernJet (fun i : Fin n ↦ (X i : MvPolynomial (Fin n) ℤ))).c2 =
      typeA1PowDiagQuad (fun _ ↦ -((2 ^ (n - 1) : ℕ) : ℤ)) := by
  rw [tensorPairChernJet_c2 hn, typeA1PowDiagQuad, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- `Im(c₂)` equals the `AddSubgroup.closure` of the sign-normalized generators
`{4 x̄ᵢ² | i : Fin n} ∪ {2^{n-1} ∑ᵢ x̄ᵢ²}`. -/
theorem typeA1PowChernImage_eq_closure (n : ℕ) :
    typeA1PowChernImage n =
      AddSubgroup.closure
        (Set.range (fun i : Fin n ↦ Pi.single (M := fun _ ↦ ℤ) i (4 : ℤ)) ∪
          {fun _ ↦ ((2 ^ (n - 1) : ℕ) : ℤ)}) := by
  apply le_antisymm
  · rw [typeA1PowChernImage, AddSubgroup.closure_le]
    rintro d (⟨i, rfl⟩ | rfl)
    · change Pi.single (M := fun _ ↦ ℤ) i (-4 : ℤ) ∈ _
      rw [show Pi.single (M := fun _ ↦ ℤ) i (-4 : ℤ) = -(Pi.single (M := fun _ ↦ ℤ) i (4 : ℤ)) by
        ext j; simp [Pi.single_apply]; split_ifs <;> rfl]
      exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure (Or.inl ⟨i, rfl⟩))
    · exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure (Or.inr rfl))
  · rw [AddSubgroup.closure_le]
    rintro d (⟨i, rfl⟩ | rfl)
    · change Pi.single (M := fun _ ↦ ℤ) i (4 : ℤ) ∈ _
      rw [show Pi.single (M := fun _ ↦ ℤ) i (4 : ℤ) = -(Pi.single (M := fun _ ↦ ℤ) i (-4 : ℤ)) by
        ext j; simp [Pi.single_apply]; split_ifs <;> rfl]
      exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure (Or.inl ⟨i, rfl⟩))
    · change (fun _ : Fin n ↦ ((2 ^ (n - 1) : ℕ) : ℤ)) ∈ _
      rw [show (fun _ : Fin n ↦ ((2 ^ (n - 1) : ℕ) : ℤ)) =
          -(fun _ : Fin n ↦ -((2 ^ (n - 1) : ℕ) : ℤ)) by ext; simp]
      exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure (Or.inr rfl))

/-- For `n = 2`, membership in `Im(c₂)` is characterized by `2 ∣ d 0`, `2 ∣ d 1`, and
`4 ∣ d 0 + d 1`. -/
theorem mem_typeA1PowChernImage_two_iff (d : Fin 2 → ℤ) :
    d ∈ typeA1PowChernImage 2 ↔ 2 ∣ d 0 ∧ 2 ∣ d 1 ∧ 4 ∣ d 0 + d 1 := by
  rw [typeA1PowChernImage_eq_closure]
  constructor
  · intro hd
    induction hd using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩ | rfl
      · fin_cases i <;> decide
      · decide
    | zero => exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
    | add _ _ _ _ hx hy =>
      exact ⟨dvd_add hx.1 hy.1, dvd_add hx.2.1 hy.2.1,
        by simpa only [Pi.add_apply, add_add_add_comm] using dvd_add hx.2.2 hy.2.2⟩
    | neg _ _ hx =>
      exact ⟨dvd_neg.mpr hx.1, dvd_neg.mpr hx.2.1,
        by simpa only [Pi.neg_apply, ← neg_add] using dvd_neg.mpr hx.2.2⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨k, hk⟩⟩
    have hEq : d = a • (fun _ : Fin 2 ↦ (2 : ℤ)) +
        (k - a) • Pi.single (M := fun _ ↦ ℤ) (1 : Fin 2) (4 : ℤ) := by
      ext i; fin_cases i <;> simp <;> omega
    rw [hEq]
    exact AddSubgroup.add_mem _
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Or.inr rfl)) a)
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Or.inl ⟨1, rfl⟩)) (k - a))

/-- For `n ≥ 3`, `Im(c₂)` consists precisely of vectors all of whose coordinates are divisible
by `4`. -/
theorem mem_typeA1PowChernImage_iff_of_three_le {n : ℕ} (hn : 3 ≤ n) (d : Fin n → ℤ) :
    d ∈ typeA1PowChernImage n ↔ ∀ i : Fin n, 4 ∣ d i := by
  rw [typeA1PowChernImage_eq_closure]
  constructor
  · intro hd
    induction hd using AddSubgroup.closure_induction with
    | mem x hx =>
      intro i; rcases hx with ⟨j, rfl⟩ | rfl
      · simp only [Pi.single_apply]; split_ifs <;> decide
      · dsimp only
        have hdvd : (4 : ℕ) ∣ 2 ^ (n - 1) := by
          simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ n - 1)
        exact_mod_cast hdvd
    | zero => intro _; exact ⟨0, rfl⟩
    | add _ _ _ _ hx hy => intro i; exact dvd_add (hx i) (hy i)
    | neg _ _ hx => intro i; exact dvd_neg.mpr (hx i)
  · intro hd
    choose c hc using hd
    have hEq : d = ∑ i : Fin n, c i • Pi.single (M := fun _ ↦ ℤ) i (4 : ℤ) := by
      ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp [hc j, mul_comm]
      · intro i _ hij; simp [hij.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hEq]
    exact AddSubgroup.sum_mem _ fun i _ ↦
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Or.inl ⟨i, rfl⟩)) (c i)

/-- `Im(c₂) ≤ S²(T_H^*)^W` for all `n ≥ 2`. -/
theorem typeA1PowChernImage_le_weylQuadSubgroup {n : ℕ} (hn : 2 ≤ n) :
    typeA1PowChernImage n ≤ typeA1PowWeylQuadSubgroup n := by
  by_cases hn2 : n = 2
  · subst hn2; intro d hd
    exact (mem_typeA1PowWeylQuadSubgroup_two_iff d).mpr
      ((mem_typeA1PowChernImage_two_iff d).mp hd).2.2
  · have hn3 : 3 ≤ n := by omega
    intro d hd; have h4 := (mem_typeA1PowChernImage_iff_of_three_le hn3 d).mp hd
    exact (mem_typeA1PowWeylQuadSubgroup_iff_of_three_le hn3 d).mpr
      ⟨fun i ↦ dvd_trans (by decide : (2 : ℤ) ∣ 4) (h4 i), fun i j ↦ dvd_sub (h4 i) (h4 j)⟩

/-- `Im(c₂)` viewed as an additive subgroup of `S²(T_H^*)^W`. -/
def typeA1PowChernImageSub {n : ℕ} : AddSubgroup (typeA1PowWeylQuadSubgroup n) :=
  (typeA1PowChernImage n).comap (typeA1PowWeylQuadSubgroup n).subtype

@[simp]
theorem mem_typeA1PowChernImageSub_iff {n : ℕ} (x : typeA1PowWeylQuadSubgroup n) :
    x ∈ typeA1PowChernImageSub ↔ (x : Fin n → ℤ) ∈ typeA1PowChernImage n := Iff.rfl

/-- The canonical parity homomorphism `S²(T_H^*)^W →+ ZMod 2` for `H = (SL₂)ⁿ / μ` (`n ≥ 2`). -/
def typeA1PowParityHom {n : ℕ} (hn : 2 ≤ n) : typeA1PowWeylQuadSubgroup n →+ ZMod 2 where
  toFun x :=
    if n = 2 then ((x.1 ⟨0, by omega⟩ : ℤ) : ZMod 2)
    else ((x.1 ⟨0, by omega⟩ / 2 : ℤ) : ZMod 2)
  map_zero' := by simp
  map_add' x y := by
    split_ifs with hn2
    · simp
    · have hn3 : 3 ≤ n := by omega
      obtain ⟨a, ha⟩ := ((mem_typeA1PowWeylQuadSubgroup_iff_of_three_le hn3 x.1).mp x.2).1
        ⟨0, by omega⟩
      obtain ⟨b, hb⟩ := ((mem_typeA1PowWeylQuadSubgroup_iff_of_three_le hn3 y.1).mp y.2).1
        ⟨0, by omega⟩
      have hdiv : (x.1 ⟨0, by omega⟩ + y.1 ⟨0, by omega⟩) / 2 =
          x.1 ⟨0, by omega⟩ / 2 + y.1 ⟨0, by omega⟩ / 2 := by omega
      simp only [AddSubgroup.coe_add, Pi.add_apply, hdiv, Int.cast_add]

@[simp]
theorem typeA1PowParityHom_apply_two (x : typeA1PowWeylQuadSubgroup 2) :
    typeA1PowParityHom (n := 2) (by decide) x = ((x.1 0 : ℤ) : ZMod 2) := by
  simp [typeA1PowParityHom]

@[simp]
theorem typeA1PowParityHom_apply_of_three_le {n : ℕ} (hn : 3 ≤ n)
    (x : typeA1PowWeylQuadSubgroup n) :
    typeA1PowParityHom (by omega : 2 ≤ n) x = ((x.1 ⟨0, by omega⟩ / 2 : ℤ) : ZMod 2) := by
  have hne : n ≠ 2 := by omega
  simp [typeA1PowParityHom, hne]

/-- The kernel of `typeA1PowParityHom` is precisely `Im(c₂)`. -/
theorem ker_typeA1PowParityHom {n : ℕ} (hn : 2 ≤ n) :
    (typeA1PowParityHom hn).ker = typeA1PowChernImageSub := by
  ext x
  rw [AddMonoidHom.mem_ker, mem_typeA1PowChernImageSub_iff]
  by_cases hn2 : n = 2
  · subst hn2
    rw [typeA1PowParityHom_apply_two, mem_typeA1PowChernImage_two_iff,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h4 := (mem_typeA1PowWeylQuadSubgroup_two_iff x.1).mp x.2
    exact ⟨fun ⟨a, ha⟩ ↦ by obtain ⟨k, hk⟩ := h4; exact ⟨⟨a, ha⟩, ⟨2 * k - a, by omega⟩, ⟨k, hk⟩⟩,
      fun h ↦ h.1⟩
  · have hn3 : 3 ≤ n := by omega
    rw [typeA1PowParityHom_apply_of_three_le hn3, mem_typeA1PowChernImage_iff_of_three_le hn3,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨heven, hmod4⟩ := (mem_typeA1PowWeylQuadSubgroup_iff_of_three_le hn3 x.1).mp x.2
    constructor
    · intro ⟨t, ht⟩ i
      obtain ⟨a, ha⟩ := heven ⟨0, by omega⟩; obtain ⟨s, hs⟩ := hmod4 i ⟨0, by omega⟩
      exact ⟨s + t, by omega⟩
    · intro h4; obtain ⟨k, hk⟩ := h4 ⟨0, by omega⟩; exact ⟨k, by omega⟩

/-- The canonical nontrivial representative in `S²(T_H^*)^W` mapping to `1 ∈ ZMod 2`:
`(-1, 1)` for `n = 2` and `(2, 2, …, 2)` for `n ≥ 3`. -/
def typeA1PowGenerator {n : ℕ} (hn : 2 ≤ n) : typeA1PowWeylQuadSubgroup n :=
  if hn2 : n = 2 then
    ⟨fun i ↦ if i.1 = 0 then -1 else 1, by
      subst hn2; rw [mem_typeA1PowWeylQuadSubgroup_two_iff]; decide⟩
  else
    ⟨fun _ ↦ 2, by
      rw [mem_typeA1PowWeylQuadSubgroup_iff_of_three_le (by omega)]
      exact ⟨fun _ ↦ ⟨1, rfl⟩, fun _ _ ↦ ⟨0, by simp⟩⟩⟩

@[simp]
theorem typeA1PowParityHom_generator {n : ℕ} (hn : 2 ≤ n) :
    typeA1PowParityHom hn (typeA1PowGenerator hn) = 1 := by
  by_cases hn2 : n = 2
  · subst hn2; simp [typeA1PowGenerator, typeA1PowParityHom]
  · simp [typeA1PowGenerator, typeA1PowParityHom, hn2]

/-- The canonical additive isomorphism `S²(T_H^*)^W ⧸ Im(c₂) ≃+ ZMod 2` for `H = (SL₂)ⁿ / μ`
and every `n ≥ 2`. -/
noncomputable def typeA1PowWeylQuadQuotientEquiv {n : ℕ} (hn : 2 ≤ n) :
    (typeA1PowWeylQuadSubgroup n ⧸ typeA1PowChernImageSub) ≃+ ZMod 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_typeA1PowParityHom hn).symm).trans
    (QuotientAddGroup.quotientKerEquivOfRightInverse (typeA1PowParityHom hn)
      (fun a ↦ a.val • typeA1PowGenerator hn)
      (fun a ↦ by
        fin_cases a
        · change typeA1PowParityHom hn ((0 : ℕ) • typeA1PowGenerator hn) = 0; simp
        · change typeA1PowParityHom hn ((1 : ℕ) • typeA1PowGenerator hn) = 1; simp))

@[simp]
theorem typeA1PowWeylQuadQuotientEquiv_apply {n : ℕ} (hn : 2 ≤ n)
    (x : typeA1PowWeylQuadSubgroup n) :
    typeA1PowWeylQuadQuotientEquiv hn (QuotientAddGroup.mk x) = typeA1PowParityHom hn x := rfl

@[simp]
theorem typeA1PowWeylQuadQuotientEquiv_symm_apply {n : ℕ} (hn : 2 ≤ n) (a : ZMod 2) :
    (typeA1PowWeylQuadQuotientEquiv hn).symm a =
      QuotientAddGroup.mk (a.val • typeA1PowGenerator hn) := rfl

/-- Positive and negative membership witnesses for `n ≥ 2`: `typeA1PowGenerator hn` lies in
`S²(T_H^*)^W` but not in `Im(c₂)`. -/
theorem typeA1PowGenerator_not_mem_chernImage {n : ℕ} (hn : 2 ≤ n) :
    (typeA1PowGenerator hn : Fin n → ℤ) ∉ typeA1PowChernImage n := by
  intro hmem
  have hker : typeA1PowGenerator hn ∈ (typeA1PowParityHom hn).ker := by
    rw [ker_typeA1PowParityHom hn]; exact hmem
  rw [AddMonoidHom.mem_ker, typeA1PowParityHom_generator] at hker
  exact one_ne_zero hker

end TypeA1Pow

end LinearAlgebra.WeylQuadratic
