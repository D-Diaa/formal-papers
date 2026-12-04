/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.NumberTheory.Iwasawa.SouleChern.TorusWeyl
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.QuaternionModTwo
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.SolomonPartitionBound
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylKunneth

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.FiniteFieldChern

/-!
# Unified `GL_2(𝔽_q)` Mod-`2` Cohomology Pigeonhole (All Odd `q`)

Establishes the unified mod-`2` cohomology detection and Vandermonde-divisibility theorem for
`GL_2(𝔽_q)` across **every** odd finite field `Fq` (covering both `q ≡ 1 mod 4` and `q ≡ 3 mod 4`
simultaneously!) under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Monomial Index Count (`card_gl2Idx`)**:
   * `Gl2Idx d` indexes monomials `c₁^a c₂^b e₁^{ε₁} e₂^{ε₂}` (`ε₁, ε₂ ∈ {0, 1}`) of total degree
     `2a + 4b + ε₁ + 3ε₂ = d`, and `Fintype.card (Gl2Idx d) = gl2ModTwoBetti d`.
2. **Symmetric-Power Independence (`esymm2_monomials_linearIndependent`)**:
   * Over any field `K`, `{(X₀ + X₁)^{m - 2b} (X₀ X₁)^b | 0 ≤ b ≤ m / 2}` is linearly independent
     in `MvPolynomial (Fin 2) K`.
3. **Unified `GL_2(𝔽_q)` Mod-`2` Pigeonhole (`gl2_mod_two_pigeonhole`)**:
   * In `CohomologyRing (ZMod 2) (Fin 2 → Fqˣ)`, the relation
     `(u₀ + u₁)(u₀ t₁ + u₁ t₀) = (t₀ + t₁) u₀ u₁` holds identically whether `u_i^2 = 0`
     (`q ≡ 1 mod 4`) or `u_i^2 = t_i` (`q ≡ 3 mod 4`).
   * Given `y ∈ H^3(GL_2(Fq); ZMod 2)` restricting to `u₀ t₁ + u₁ t₀` and
     `z ∈ H^4(GL_2(Fq); ZMod 2)` restricting to `t₀ t₁`, comparing the `gl2ModTwoBetti d` linearly
     independent monomials against `QuaternionModTwo.finrank_groupCohomology_gl2_le` yields:
     - **Injectivity** of `res_{T_2}^{GL_2}` on `H^d(GL_2(Fq); ZMod 2)` for ALL `d`, and
     - **Divisibility** `(X 0 - X 1) ∣ polyOf Finset.univ v` for every class in
       `range (res_{T_2}^{GL_2})`.

## References

* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, Sections 5–9.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Rep groupCohomology MvPolynomial
open PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.FiniteFieldChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.QuaternionModTwo
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SolomonPartitionBound
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylKunneth
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlTwoPigeonhole

/-! ### 1. Monomial Index Count and Elementary-Symmetric Linear Independence -/

section MonomialCombinatorics

/-- Index set of monomials `c₁^a c₂^b e₁^{ε₁} e₂^{ε₂}` of total degree `d`
(`\label{def:sct-gtp-idx}`). -/
@[ext]
structure Gl2Idx (d : ℕ) : Type where
  /-- Exponent `a` of `c₁` (degree `2`). -/
  a : Fin (d + 1)
  /-- Exponent `b` of `c₂` (degree `4`). -/
  b : Fin (d + 1)
  /-- Parity bit `ε₁` of `e₁` (degree `1`). -/
  e1 : Fin 2
  /-- Parity bit `ε₂` of `e₂` (degree `3`). -/
  e2 : Fin 2
  /-- Total degree identity `2a + 4b + ε₁ + 3ε₂ = d`. -/
  deg_eq : 2 * a.val + 4 * b.val + e1.val + 3 * e2.val = d

instance instFintypeGl2Idx (d : ℕ) : Fintype (Gl2Idx d) :=
  Fintype.ofEquiv
    {q : Fin (d + 1) × Fin (d + 1) × Fin 2 × Fin 2 //
      2 * q.1.val + 4 * q.2.1.val + q.2.2.1.val + 3 * q.2.2.2.val = d}
    { toFun := fun q ↦ ⟨q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2⟩
      invFun := fun q ↦ ⟨(q.a, q.b, q.e1, q.e2), q.deg_eq⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }

/-- Exact cardinality `Fintype.card (Gl2Idx d) = gl2ModTwoBetti d` (`\label{lem:sct-gtp-card}`). -/
theorem card_gl2Idx (d : ℕ) : Fintype.card (Gl2Idx d) = gl2ModTwoBetti d := by
  classical
  let cnt (m : ℕ) : ℕ := if Even m then m / 4 + 1 else 0
  have hcnt_eq : ∀ ε₁ ε₂ : Fin 2,
      Fintype.card {q : Gl2Idx d // q.e1 = ε₁ ∧ q.e2 = ε₂} =
        if ε₁.val + 3 * ε₂.val ≤ d then cnt (d - (ε₁.val + 3 * ε₂.val)) else 0 := by
    intro ε₁ ε₂
    by_cases hle : ε₁.val + 3 * ε₂.val ≤ d
    · rw [ite_eq_left hle]
      set m := d - (ε₁.val + 3 * ε₂.val)
      by_cases hm : Even m
      · rw [show cnt m = m / 4 + 1 by simp [cnt, hm]]
        have heq : {q : Gl2Idx d // q.e1 = ε₁ ∧ q.e2 = ε₂} ≃ Fin (m / 4 + 1) :=
          { toFun := fun q ↦ ⟨q.1.b.val, by
              have hdeg := q.1.deg_eq
              rw [q.2.1, q.2.2] at hdeg; omega⟩
            invFun := fun b ↦
              ⟨⟨⟨(m - 4 * b.val) / 2, by omega⟩, ⟨b.val, by omega⟩, ε₁, ε₂, by
                obtain ⟨t, ht⟩ := hm; dsimp only; omega⟩, rfl, rfl⟩
            left_inv := fun ⟨⟨a, b, e1, e2, hdeg⟩, he1, he2⟩ ↦ by
              dsimp only at he1 he2 hdeg
              subst he1; subst he2
              exact Subtype.ext (Gl2Idx.ext (Fin.ext (by dsimp only; omega)) rfl rfl rfl)
            right_inv := fun b ↦ Fin.ext rfl }
        rw [Fintype.card_congr heq, Fintype.card_fin]
      · rw [show cnt m = 0 by simp [cnt, hm]]
        have : IsEmpty {q : Gl2Idx d // q.e1 = ε₁ ∧ q.e2 = ε₂} :=
          ⟨fun ⟨⟨a, b, _, _, hdeg⟩, he1, he2⟩ ↦ hm <| by
            dsimp only at he1 he2 hdeg
            rw [he1, he2] at hdeg
            exact ⟨a.val + 2 * b.val, by omega⟩⟩
        exact Fintype.card_eq_zero
    · rw [ite_eq_right hle]
      have : IsEmpty {q : Gl2Idx d // q.e1 = ε₁ ∧ q.e2 = ε₂} :=
        ⟨fun ⟨⟨a, b, _, _, hdeg⟩, he1, he2⟩ ↦ hle (by
          dsimp only at he1 he2 hdeg; rw [he1, he2] at hdeg; omega)⟩
      exact Fintype.card_eq_zero
  have htot : Fintype.card (Gl2Idx d) =
      ∑ p : Fin 2 × Fin 2, Fintype.card {q : Gl2Idx d // q.e1 = p.1 ∧ q.e2 = p.2} := by
    have heq : Gl2Idx d ≃
        Σ p : Fin 2 × Fin 2, {q : Gl2Idx d // q.e1 = p.1 ∧ q.e2 = p.2} :=
      { toFun := fun q ↦ ⟨(q.e1, q.e2), ⟨q, rfl, rfl⟩⟩
        invFun := fun s ↦ s.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨e1, e2⟩, ⟨q, h1, h2⟩⟩ ↦ by
          dsimp only at h1 h2
          cases h1; cases h2; rfl }
    rw [Fintype.card_congr heq, Fintype.card_sigma]
  rw [htot, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [hcnt_eq, Fin.val_zero, Fin.val_one, gl2ModTwoBetti_eq, cnt]
  have hmod : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · rcases eq_or_ne d 0 with rfl | hne
    · decide
    · have h4 : 4 ≤ d := by omega
      have h1' : 1 ≤ d := by omega
      have h3' : 3 ≤ d := by omega
      have hev0 : Even d := ⟨d / 2, by omega⟩
      have hev4 : Even (d - 4) := ⟨(d - 4) / 2, by omega⟩
      have hodd1 : ¬ Even (d - 1) := fun ⟨t, ht⟩ ↦ by omega
      have hodd3 : ¬ Even (d - 3) := fun ⟨t, ht⟩ ↦ by omega
      simp [h4, h1', h3', hev0, hev4, hodd1, hodd3, h0]; omega
  · by_cases h3' : 3 ≤ d
    · have h1' : 1 ≤ d := by omega
      have h4' : 4 ≤ d := by omega
      have hodd0 : ¬ Even d := fun ⟨t, ht⟩ ↦ by omega
      have hodd4 : ¬ Even (d - 4) := fun ⟨t, ht⟩ ↦ by omega
      have hev1 : Even (d - 1) := ⟨(d - 1) / 2, by omega⟩
      have hev3 : Even (d - 3) := ⟨(d - 3) / 2, by omega⟩
      simp [h1', h3', h4', hodd0, hodd4, hev1, hev3, h1]; omega
    · have hd1 : d = 1 := by omega
      subst hd1; decide
  · by_cases h4' : 4 ≤ d
    · have h1' : 1 ≤ d := by omega
      have h3' : 3 ≤ d := by omega
      have hev0 : Even d := ⟨d / 2, by omega⟩
      have hev4 : Even (d - 4) := ⟨(d - 4) / 2, by omega⟩
      have hodd1 : ¬ Even (d - 1) := fun ⟨t, ht⟩ ↦ by omega
      have hodd3 : ¬ Even (d - 3) := fun ⟨t, ht⟩ ↦ by omega
      simp [h1', h3', h4', hev0, hev4, hodd1, hodd3, h2]; omega
    · have hd2 : d = 2 := by omega
      subst hd2; decide
  · by_cases h4' : 4 ≤ d
    · have h1' : 1 ≤ d := by omega
      have h3' : 3 ≤ d := by omega
      have hodd0 : ¬ Even d := fun ⟨t, ht⟩ ↦ by omega
      have hodd4 : ¬ Even (d - 4) := fun ⟨t, ht⟩ ↦ by omega
      have hev1 : Even (d - 1) := ⟨(d - 1) / 2, by omega⟩
      have hev3 : Even (d - 3) := ⟨(d - 3) / 2, by omega⟩
      simp [h1', h3', h4', hodd0, hodd4, hev1, hev3, h3]; omega
    · have hd3 : d = 3 := by omega
      subst hd3; decide

/-- Linear independence of `{(X 0 + X 1)^(m - 2b) * (X 0 * X 1)^b | 0 ≤ b ≤ m / 2}` in
`MvPolynomial (Fin 2) K` over any field `K` (`\label{lem:sct-gtp-esymm-indep}`). -/
theorem esymm2_monomials_linearIndependent {K : Type*} [Field K] (m : ℕ) :
    LinearIndependent K (fun b : Fin (m / 2 + 1) ↦
      (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ (m - 2 * b.val) *
        (MvPolynomial.X 0 * MvPolynomial.X 1) ^ b.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  have hne_s : (Finset.univ.filter fun b : Fin (m / 2 + 1) ↦ c b ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne; intro b
    by_contra hcb
    have : b ∈ (Finset.univ.filter fun b : Fin (m / 2 + 1) ↦ c b ≠ 0) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hcb⟩
    rw [hemp] at this; exact Finset.notMem_empty _ this
  let b₀ := (Finset.univ.filter fun b : Fin (m / 2 + 1) ↦ c b ≠ 0).min' hne_s
  have hb₀_ne : c b₀ ≠ 0 := (Finset.mem_filter.1 (Finset.min'_mem _ hne_s)).2
  let α : Fin 2 →₀ ℕ := Finsupp.single 0 (m - b₀.val) + Finsupp.single 1 b₀.val
  have hcoeff_single : ∀ b : Fin (m / 2 + 1),
      ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ (m - 2 * b.val) *
        (MvPolynomial.X 0 * MvPolynomial.X 1) ^ b.val).coeff α =
        if b = b₀ then 1
        else if b < b₀ then ((m - 2 * b.val).choose (b₀.val - b.val) : K) else 0 := by
    intro b
    have hmul : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ b.val =
        MvPolynomial.monomial (Finsupp.single 0 b.val + Finsupp.single 1 b.val) (1 : K) := by
      rw [mul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
    rw [add_pow, hmul, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hterm : ∀ j ∈ Finset.range (m - 2 * b.val + 1),
        (MvPolynomial.X (0 : Fin 2) ^ j * MvPolynomial.X 1 ^ (m - 2 * b.val - j) *
          (((m - 2 * b.val).choose j : ℕ) : MvPolynomial (Fin 2) K) *
          MvPolynomial.monomial (Finsupp.single 0 b.val + Finsupp.single 1 b.val) (1 : K)).coeff α =
        if j + b.val = m - b₀.val ∧ (m - 2 * b.val - j) + b.val = b₀.val then
          ((m - 2 * b.val).choose j : K) else 0 := fun j _ ↦ by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, ← MvPolynomial.C_eq_natCast,
        mul_comm _ (MvPolynomial.C _), MvPolynomial.C_mul', MvPolynomial.smul_monomial,
        smul_eq_mul, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      have hiff : Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (m - 2 * b.val - j) +
            (Finsupp.single 0 b.val + Finsupp.single 1 b.val) = α ↔
          j + b.val = m - b₀.val ∧ (m - 2 * b.val - j) + b.val = b₀.val := by
        rw [DFunLike.ext_iff]
        constructor
        · intro h
          have h0 := h 0; have h1 := h 1
          simp only [α, Finsupp.add_apply, Finsupp.single_apply,
            show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
            add_zero, zero_add] at h0 h1
          exact ⟨h0, h1⟩
        · rintro ⟨h0, h1⟩ i
          fin_cases i <;> simp [α, h0, h1]
      by_cases hcond : j + b.val = m - b₀.val ∧ (m - 2 * b.val - j) + b.val = b₀.val
      · rw [ite_eq_left (hiff.2 hcond), ite_eq_left hcond]
      · rw [ite_eq_right (fun h ↦ hcond (hiff.1 h)), ite_eq_right hcond]
    rw [Finset.sum_congr rfl hterm]
    by_cases heq : b = b₀
    · subst heq
      rw [ite_eq_left rfl, Finset.sum_eq_single (m - 2 * b₀.val)]
      · rw [ite_eq_left (by constructor <;> omega), Nat.choose_self, Nat.cast_one]
      · intro j hj hne
        rw [Finset.mem_range] at hj
        rw [ite_eq_right (by intro ⟨h1, _⟩; omega)]
      · intro hm; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hm
    · rw [ite_eq_right heq]
      by_cases hlt : b < b₀
      · rw [ite_eq_left hlt, Finset.sum_eq_single (m - b.val - b₀.val)]
        · rw [ite_eq_left (by constructor <;> omega)]
          have hch : (m - 2 * b.val).choose (m - b.val - b₀.val) =
              (m - 2 * b.val).choose (b₀.val - b.val) := by
            rw [← Nat.choose_symm (by omega)]
            congr 1; omega
          rw [hch]
        · intro j hj hne
          rw [Finset.mem_range] at hj
          rw [ite_eq_right (by intro ⟨h1, _⟩; omega)]
        · intro hm; exact absurd (Finset.mem_range.2 (by omega)) hm
      · rw [ite_eq_right hlt]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hgt : b₀.val < b.val :=
          lt_of_le_of_ne (not_lt.1 hlt) (fun h ↦ heq (Fin.ext h.symm))
        rw [ite_eq_right (by intro ⟨_, h2⟩; omega)]
  have h0 := congrArg (fun P : MvPolynomial (Fin 2) K ↦ P.coeff α) hc
  rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
  rw [Finset.sum_eq_single b₀] at h0
  · rw [MvPolynomial.coeff_smul, hcoeff_single b₀, ite_eq_left rfl, smul_eq_mul, mul_one] at h0
    exact hb₀_ne h0
  · intro b _ hne_b
    rw [MvPolynomial.coeff_smul, hcoeff_single b, ite_eq_right hne_b]
    by_cases hlt : b < b₀
    · have hcb0 : c b = 0 := by
        by_contra hnz
        have hmem : b ∈ (Finset.univ.filter fun b : Fin (m / 2 + 1) ↦ c b ≠ 0) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hnz⟩
        exact absurd (Finset.min'_le _ b hmem) (not_le.2 hlt)
      rw [hcb0, zero_smul]
    · rw [ite_eq_right hlt, smul_zero]
  · intro hm; exact absurd (Finset.mem_univ b₀) hm

end MonomialCombinatorics

/-! ### 2. Torus Mod-`2` Ring Decomposition Helpers -/

private local instance commRingCohomologyModTwo (G : Type) [Group G] :
    CommRing (CohomologyRing (ZMod 2) G) :=
  { (inferInstance : Ring (CohomologyRing (ZMod 2) G)) with
    mul_comm := cohomologyRing_mul_comm_mod_two }

section TorusModTwoHelpers

private abbrev torus2Odd {C : Type} [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard2 : (Nat.card C : ZMod 2) = 0)
    (i : Fin 2) : CohomologyRing (ZMod 2) (Fin 2 → C) :=
  cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ C) i)
    (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) C (ZMod 2)) m : Type)) 1
      (cyclicGenOne (ZMod 2) g hg hcard2))

private abbrev torus2Even {C : Type} [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (i : Fin 2) :
    CohomologyRing (ZMod 2) (Fin 2 → C) :=
  cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ C) i)
    (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) C (ZMod 2)) m : Type)) 2
      (cyclicGenTwo (ZMod 2) g hg))

private abbrev torus2Eval {C : Type} [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] CohomologyRing (ZMod 2) (Fin 2 → C) :=
  MvPolynomial.aeval ![torus2Even g hg 0, torus2Even g hg 1]

private lemma torus2_ring_decomp {C : Type} [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard2 : (Nat.card C : ZMod 2) = 0)
    (d : ℕ) :
    let FT := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → C) (ZMod 2)) m : Type)
    let u₀ := torus2Odd g hg hcard2 0
    let u₁ := torus2Odd g hg hcard2 1
    let Ψ := torus2Eval g hg
    (∀ v : DegTuple 2 d → ZMod 2,
      DirectSum.of FT d (torusKunnethEquiv (ZMod 2) g hg hcard2 2 d v) =
        Ψ (polyOf ∅ v) + Ψ (polyOf {0} v) * u₀ + Ψ (polyOf {1} v) * u₁ +
          Ψ (polyOf Finset.univ v) * (u₀ * u₁)) ∧
    (∀ (P₀ P₁ P₂ P₃ : MvPolynomial (Fin 2) (ZMod 2)),
      P₀.IsHomogeneous (d / 2) → (2 * (d / 2) = d ∨ P₀ = 0) →
      P₁.IsHomogeneous ((d - 1) / 2) → (2 * ((d - 1) / 2) + 1 = d ∨ P₁ = 0) →
      P₂.IsHomogeneous ((d - 1) / 2) → (2 * ((d - 1) / 2) + 1 = d ∨ P₂ = 0) →
      P₃.IsHomogeneous ((d - 2) / 2) → (2 * ((d - 2) / 2) + 2 = d ∨ P₃ = 0) →
      Ψ P₀ + Ψ P₁ * u₀ + Ψ P₂ * u₁ + Ψ P₃ * (u₀ * u₁) = 0 →
      P₀ = 0 ∧ P₁ = 0 ∧ P₂ = 0 ∧ P₃ = 0) := by
  classical
  intro FT u₀ u₁ Ψ
  let FC := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) C (ZMod 2)) m : Type)
  let t₀ := torus2Even g hg 0
  let t₁ := torus2Even g hg 1
  have hgen_factor : ∀ (i : Fin 2) (k : ℕ) (b : Bool),
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ C) i)
        (DirectSum.of FC (2 * k + if b then 1 else 0)
          (cyclicGen (ZMod 2) g hg hcard2 (2 * k + if b then 1 else 0))) =
      (if b then cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ C) i)
          (DirectSum.of FC 1 (cyclicGenOne (ZMod 2) g hg hcard2)) else 1) *
        (cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ C) i)
          (DirectSum.of FC 2 (cyclicGenTwo (ZMod 2) g hg))) ^ k := by
    intro i k b
    cases b with
    | false =>
      change cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ C) i)
        (DirectSum.of FC (2 * k) (cyclicGen (ZMod 2) g hg hcard2 (2 * k))) = 1 * _
      rw [one_mul, cyclicGen_two_mul, of_cyclicGenEven_eq_pow, map_pow]
    | true =>
      change cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ C) i)
        (DirectSum.of FC (2 * k + 1) (cyclicGen (ZMod 2) g hg hcard2 (2 * k + 1))) = _
      simp only [↓reduceIte]
      rw [cyclicGen_two_mul_add_one, of_cyclicGenOdd_eq_mul_pow, map_mul, map_pow]
  have hordered_2 : ∀ (k0 k1 : ℕ) (b0 b1 : Bool),
      torusOrderedClass (ZMod 2) g hg hcard2 2
        ![2 * k0 + if b0 then 1 else 0, 2 * k1 + if b1 then 1 else 0] =
        (if b0 then u₀ else 1) * t₀ ^ k0 * ((if b1 then u₁ else 1) * t₁ ^ k1) := by
    intro k0 k1 b0 b1
    simp only [torusOrderedClass_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrArg₂ (· * ·) (hgen_factor 0 k0 b0) (hgen_factor 1 k1 b1)
  have hdecomp : ∀ v : DegTuple 2 d → ZMod 2,
      DirectSum.of FT d (torusKunnethEquiv (ZMod 2) g hg hcard2 2 d v) =
        Ψ (polyOf ∅ v) + Ψ (polyOf {0} v) * u₀ + Ψ (polyOf {1} v) * u₁ +
          Ψ (polyOf Finset.univ v) * (u₀ * u₁) := by
    intro v
    rw [of_torusKunnethEquiv]
    have hsplit_univ : (Finset.univ : Finset (DegTuple 2 d)) =
        (Finset.univ.filter fun e ↦ oddSupp e = ∅) ∪
        (Finset.univ.filter fun e ↦ oddSupp e = {0}) ∪
        (Finset.univ.filter fun e ↦ oddSupp e = {1}) ∪
        (Finset.univ.filter fun e ↦ oddSupp e = Finset.univ) := by
      ext e
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      by_cases h0 : (0 : Fin 2) ∈ oddSupp e <;> by_cases h1 : (1 : Fin 2) ∈ oddSupp e
      · right; ext i; fin_cases i <;> simp [h0, h1]
      · left; left; right; ext i; fin_cases i <;> simp [h0, h1]
      · left; right; ext i; fin_cases i <;> simp [h0, h1]
      · left; left; left; ext i; fin_cases i <;> simp [h0, h1]
    have hdisj : ∀ (A B : Finset (Fin 2)), A ≠ B →
        Disjoint (Finset.univ.filter fun e : DegTuple 2 d ↦ oddSupp e = A)
          (Finset.univ.filter fun e : DegTuple 2 d ↦ oddSupp e = B) := fun A B hAB ↦
      Finset.disjoint_left.2 fun e h1 h2 ↦
        hAB ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [hsplit_univ,
      Finset.sum_union (Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨hdisj _ _ (by decide), hdisj _ _ (by decide)⟩, hdisj _ _ (by decide)⟩),
      Finset.sum_union (Finset.disjoint_union_left.2
        ⟨hdisj _ _ (by decide), hdisj _ _ (by decide)⟩),
      Finset.sum_union (hdisj _ _ (by decide))]
    have hblock : ∀ (I : Finset (Fin 2)) (b0 b1 : Bool),
        (I = (if b0 then {0} else ∅) ∪ (if b1 then {1} else ∅)) →
        ∑ e ∈ Finset.univ.filter (fun e : DegTuple 2 d ↦ oddSupp e = I),
            v e • torusOrderedClass (ZMod 2) g hg hcard2 2 e.1 =
          Ψ (polyOf I v) * ((if b0 then u₀ else 1) * (if b1 then u₁ else 1)) := by
      intro I b0 b1 hI
      rw [polyOf_eq_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have heI : oddSupp e = I := (Finset.mem_filter.1 he).2
      have he_eq : e.1 = ![2 * evenExp e 0 + if b0 then 1 else 0,
          2 * evenExp e 1 + if b1 then 1 else 0] := by
        funext i
        have hmem : Odd (e.1 i) ↔ i ∈ I := by rw [← heI]; simp
        fin_cases i
        · change e.1 0 = 2 * (e.1 0 / 2) + if b0 then 1 else 0
          cases b0 <;> simp only [hI, Bool.false_eq_true, ↓reduceIte, Finset.empty_union,
            Finset.mem_union, Finset.mem_singleton] at hmem ⊢
          · have hne : ¬ Odd (e.1 0) := by
              intro ho; have := hmem.1 ho; cases b1 <;> simp at this
            have := Nat.even_iff.1 (Nat.not_odd_iff_even.1 hne); omega
          · have ho : Odd (e.1 0) := hmem.2 (Or.inl rfl)
            have := Nat.odd_iff.1 ho; omega
        · change e.1 1 = 2 * (e.1 1 / 2) + if b1 then 1 else 0
          cases b1 <;> simp only [hI, Bool.false_eq_true, ↓reduceIte, Finset.union_empty,
            Finset.mem_union, Finset.mem_singleton] at hmem ⊢
          · have hne : ¬ Odd (e.1 1) := by
              intro ho; have := hmem.1 ho; cases b0 <;> simp at this
            have := Nat.even_iff.1 (Nat.not_odd_iff_even.1 hne); omega
          · have ho : Odd (e.1 1) := hmem.2 (Or.inr rfl)
            have := Nat.odd_iff.1 ho; omega
      rw [he_eq, hordered_2]
      dsimp only [Ψ]
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
      change v e • ((if b0 then u₀ else 1) * t₀ ^ evenExp e 0 *
          ((if b1 then u₁ else 1) * t₁ ^ evenExp e 1)) =
        algebraMap (ZMod 2) _ (v e) * (t₀ ^ evenExp e 0 * t₁ ^ evenExp e 1) *
          ((if b0 then u₀ else 1) * (if b1 then u₁ else 1))
      rw [← Algebra.smul_def, smul_mul_assoc]
      congr 1; ring
    rw [hblock ∅ false false (by decide), hblock {0} true false (by decide),
      hblock {1} false true (by decide), hblock Finset.univ true true (by decide)]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul]
  refine ⟨hdecomp, fun P₀ P₁ P₂ P₃ hP0 hD0 hP1 hD1 hP2 hD2 hP3 hD3 hsum ↦ ?_⟩
  let v : DegTuple 2 d → ZMod 2 := fun e ↦
    let α := Finsupp.equivFunOnFinite.symm (evenExp e)
    if oddSupp e = ∅ then P₀.coeff α
    else if oddSupp e = {0} then P₁.coeff α
    else if oddSupp e = {1} then P₂.coeff α
    else P₃.coeff α
  have hmk : ∀ (I : Finset (Fin 2)) (P : MvPolynomial (Fin 2) (ZMod 2)) (r : ℕ),
      P.IsHomogeneous r → (2 * r + I.card = d ∨ P = 0) →
      (∀ e : DegTuple 2 d, oddSupp e = I →
        v e = P.coeff (Finsupp.equivFunOnFinite.symm (evenExp e))) →
      polyOf I v = P := fun I P r hPr hDr hvI ↦ by
    ext α
    by_cases hsum_α : 2 * (α 0 + α 1) + I.card = d
    · have hIcard : I.card = (if (0 : Fin 2) ∈ I then 1 else 0) +
          (if (1 : Fin 2) ∈ I then 1 else 0) := by
        by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
        · have : I = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1]
          subst this; decide
        · have : I = {0} := by ext i; fin_cases i <;> simp [h0, h1]
          subst this; decide
        · have : I = {1} := by ext i; fin_cases i <;> simp [h0, h1]
          subst this; decide
        · have : I = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
          subst this; decide
      let e : DegTuple 2 d :=
        ⟨![2 * α 0 + if (0 : Fin 2) ∈ I then 1 else 0,
           2 * α 1 + if (1 : Fin 2) ∈ I then 1 else 0], by
          rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega⟩
      have he_odd : oddSupp e = I := by
        ext i; fin_cases i
        · simp only [mem_oddSupp, e]
          by_cases h : (0 : Fin 2) ∈ I
          · simp [h]
          · simp [h, Nat.not_odd_iff_even]
        · simp only [mem_oddSupp, e]
          by_cases h : (1 : Fin 2) ∈ I
          · simp [h]
          · simp [h, Nat.not_odd_iff_even]
      have he_even : Finsupp.equivFunOnFinite.symm (evenExp e) = α := by
        ext i; fin_cases i
        · change (2 * α 0 + if (0 : Fin 2) ∈ I then 1 else 0) / 2 = α 0
          split_ifs <;> omega
        · change (2 * α 1 + if (1 : Fin 2) ∈ I then 1 else 0) / 2 = α 1
          split_ifs <;> omega
      rw [← he_even, coeff_polyOf I v e he_odd, hvI e he_odd]
    · rw [coeff_polyOf_eq_zero_of_sum_ne I v α (by rw [Fin.sum_univ_two]; exact hsum_α)]
      rcases hDr with hDr | rfl
      · have hdeg_ne : α.degree ≠ r := by
          have hd_eq : α.degree = α 0 + α 1 := by
            change α.sum (fun _ n ↦ n) = α 0 + α 1
            rw [Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl), Fin.sum_univ_two]
          omega
        exact (hPr.coeff_eq_zero hdeg_ne).symm
      · rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hpoly : polyOf ∅ v = P₀ ∧ polyOf {0} v = P₁ ∧ polyOf {1} v = P₂ ∧
      polyOf Finset.univ v = P₃ :=
    ⟨hmk ∅ P₀ (d / 2) hP0 (by simpa using hD0) (fun e he ↦ by simp [v, he]),
     hmk {0} P₁ ((d - 1) / 2) hP1 (by simpa using hD1)
       (fun e he ↦ by simp [v, he, show ({0} : Finset (Fin 2)) ≠ ∅ by decide]),
     hmk {1} P₂ ((d - 1) / 2) hP2 (by simpa using hD2)
       (fun e he ↦ by simp [v, he, show ({1} : Finset (Fin 2)) ≠ ∅ by decide,
         show ({1} : Finset (Fin 2)) ≠ {0} by decide]),
     hmk Finset.univ P₃ ((d - 2) / 2) hP3 (by simpa using hD3)
       (fun e he ↦ by simp [v, he, show (Finset.univ : Finset (Fin 2)) ≠ ∅ by decide,
         show (Finset.univ : Finset (Fin 2)) ≠ {0} by decide,
         show (Finset.univ : Finset (Fin 2)) ≠ {1} by decide])⟩
  have hv0 : v = 0 := by
    have hring0 : DirectSum.of FT d (torusKunnethEquiv (ZMod 2) g hg hcard2 2 d v) = 0 := by
      rw [hdecomp v, hpoly.1, hpoly.2.1, hpoly.2.2.1, hpoly.2.2.2, hsum]
    have hEq0 : torusKunnethEquiv (ZMod 2) g hg hcard2 2 d v =
        torusKunnethEquiv (ZMod 2) g hg hcard2 2 d 0 := by
      rw [map_zero]
      exact DirectSum.of_injective d (hring0.trans (map_zero _).symm)
    exact (torusKunnethEquiv (ZMod 2) g hg hcard2 2 d).injective hEq0
  rw [hv0] at hpoly
  simp only [polyOf_zero] at hpoly
  exact ⟨hpoly.1.symm, hpoly.2.1.symm, hpoly.2.2.1.symm, hpoly.2.2.2.symm⟩

private lemma exists_of_eq_monomial_pow {G : Type} [Group G]
    (a1 : groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) 2)
    (a2 : groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) 4)
    (a3 : groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) 1)
    (a4 : groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) 3)
    {d : ℕ} (q : Gl2Idx d) :
    let F := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) m : Type)
    ∃ ξ : groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) d,
      DirectSum.of F d ξ =
        (DirectSum.of F 2 a1) ^ q.a.val * (DirectSum.of F 4 a2) ^ q.b.val *
        (DirectSum.of F 1 a3) ^ q.e1.val * (DirectSum.of F 3 a4) ^ q.e2.val := by
  intro F
  have hpow : ∀ (r : ℕ) (α : F r) (n : ℕ), ∃ β : F (r * n),
      DirectSum.of F (r * n) β = (DirectSum.of F r α) ^ n := fun r α n ↦ by
    induction n with
    | zero =>
      rw [Nat.mul_zero, pow_zero]
      exact ⟨GradedMonoid.GOne.one, rfl⟩
    | succ n ih =>
      obtain ⟨β, hβ⟩ := ih
      refine ⟨cast (congrArg F (by ring)) (GradedMonoid.GMul.mul β α), ?_⟩
      rw [pow_succ, ← hβ, DirectSum.of_mul_of]
      refine DFinsupp.single_eq_of_sigma_eq (Sigma.ext (by ring) ?_)
      dsimp only
      exact cast_heq _ _
  rcases q with ⟨a, b, e1, e2, hdeg⟩
  dsimp only at hdeg ⊢
  obtain ⟨α1, hα1⟩ := hpow 2 a1 a.val
  obtain ⟨α2, hα2⟩ := hpow 4 a2 b.val
  obtain ⟨α3, hα3⟩ := hpow 1 a3 e1.val
  obtain ⟨α4, hα4⟩ := hpow 3 a4 e2.val
  have hdeg' : 2 * a.val + 4 * b.val + 1 * e1.val + 3 * e2.val = d := by omega
  refine ⟨cast (congrArg F hdeg')
      (GradedMonoid.GMul.mul (GradedMonoid.GMul.mul (GradedMonoid.GMul.mul α1 α2) α3) α4), ?_⟩
  rw [← hα1, ← hα2, ← hα3, ← hα4, DirectSum.of_mul_of, DirectSum.of_mul_of, DirectSum.of_mul_of]
  refine DFinsupp.single_eq_of_sigma_eq (Sigma.ext hdeg'.symm ?_)
  dsimp only
  exact cast_heq _ _

private lemma basePoly_isHomogeneous (a b : ℕ) :
    ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) ^ a *
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ b).IsHomogeneous (a + 2 * b) := by
  have h1 : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 :
      MvPolynomial (Fin 2) (ZMod 2)).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X (ZMod 2) 0).add (MvPolynomial.isHomogeneous_X (ZMod 2) 1)
  have h2 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) (ZMod 2)).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X (ZMod 2) 0).mul (MvPolynomial.isHomogeneous_X (ZMod 2) 1)
  simpa [mul_comm] using (h1.pow a).mul (h2.pow b)

private lemma gl2_res_linearIndependent {C : Type} [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard2 : (Nat.card C : ZMod 2) = 0)
    (d : ℕ)
    (w : Gl2Idx d → groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → C) (ZMod 2)) d)
    (hw : let FT := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → C) (ZMod 2)) m : Type)
      let u₀ := torus2Odd g hg hcard2 0
      let u₁ := torus2Odd g hg hcard2 1
      let Ψ := torus2Eval g hg
      let bp (a b : ℕ) : MvPolynomial (Fin 2) (ZMod 2) :=
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ a * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ b
      ∀ q : Gl2Idx d,
        DirectSum.of FT d (w q) =
          if q.e1 = 0 ∧ q.e2 = 0 then Ψ (bp q.a.val q.b.val)
          else if q.e1 = 1 ∧ q.e2 = 0 then
            Ψ (bp q.a.val q.b.val) * u₀ + Ψ (bp q.a.val q.b.val) * u₁
          else if q.e1 = 0 ∧ q.e2 = 1 then
            Ψ (bp q.a.val q.b.val * MvPolynomial.X 1) * u₀ +
            Ψ (bp q.a.val q.b.val * MvPolynomial.X 0) * u₁
          else
            Ψ (bp q.a.val q.b.val * (MvPolynomial.X 0 + MvPolynomial.X 1)) * (u₀ * u₁)) :
    LinearIndependent (ZMod 2) w := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let FT := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → C) (ZMod 2)) m : Type)
  let u₀ := torus2Odd g hg hcard2 0
  let u₁ := torus2Odd g hg hcard2 1
  let Ψ := torus2Eval g hg
  let bp (a b : ℕ) : MvPolynomial (Fin 2) (ZMod 2) :=
    (MvPolynomial.X 0 + MvPolynomial.X 1) ^ a * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ b
  have hΨ_unique := (torus2_ring_decomp g hg hcard2 d).2
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hof0 : ∑ q : Gl2Idx d, c q • DirectSum.of FT d (w q) = 0 := by
    have := congrArg (DirectSum.of FT d) hc
    rwa [map_sum, map_zero, Finset.sum_congr rfl fun q _ ↦ DirectSum.of_smul _ _ _ _] at this
  let P00 : MvPolynomial (Fin 2) (ZMod 2) :=
    ∑ q ∈ Finset.univ.filter (fun q : Gl2Idx d ↦ q.e1 = 0 ∧ q.e2 = 0),
      c q • bp q.a.val q.b.val
  let P10 : MvPolynomial (Fin 2) (ZMod 2) :=
    ∑ q ∈ Finset.univ.filter (fun q : Gl2Idx d ↦ q.e1 = 1 ∧ q.e2 = 0),
      c q • bp q.a.val q.b.val
  let P01 : MvPolynomial (Fin 2) (ZMod 2) :=
    ∑ q ∈ Finset.univ.filter (fun q : Gl2Idx d ↦ q.e1 = 0 ∧ q.e2 = 1),
      c q • bp q.a.val q.b.val
  let P11 : MvPolynomial (Fin 2) (ZMod 2) :=
    ∑ q ∈ Finset.univ.filter (fun q : Gl2Idx d ↦ q.e1 = 1 ∧ q.e2 = 1),
      c q • bp q.a.val q.b.val
  have hne01 : (0 : Fin 2) ≠ 1 := by decide
  have hne10 : (1 : Fin 2) ≠ 0 := by decide
  have hsum_eq : Ψ P00 + Ψ (P10 + P01 * MvPolynomial.X 1) * u₀ +
      Ψ (P10 + P01 * MvPolynomial.X 0) * u₁ +
      Ψ (P11 * (MvPolynomial.X 0 + MvPolynomial.X 1)) * (u₀ * u₁) = 0 := by
    rw [← hof0]
    have hpart : (Finset.univ : Finset (Gl2Idx d)) =
        (Finset.univ.filter fun q ↦ q.e1 = 0 ∧ q.e2 = 0) ∪
        (Finset.univ.filter fun q ↦ q.e1 = 1 ∧ q.e2 = 0) ∪
        (Finset.univ.filter fun q ↦ q.e1 = 0 ∧ q.e2 = 1) ∪
        (Finset.univ.filter fun q ↦ q.e1 = 1 ∧ q.e2 = 1) := by
      ext q
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      generalize q.e1 = e1; generalize q.e2 = e2
      fin_cases e1 <;> fin_cases e2 <;> simp
    have hdj : ∀ a1 b1 a2 b2 : Fin 2, (a1, b1) ≠ (a2, b2) →
        Disjoint (Finset.univ.filter fun q : Gl2Idx d ↦ q.e1 = a1 ∧ q.e2 = b1)
          (Finset.univ.filter fun q : Gl2Idx d ↦ q.e1 = a2 ∧ q.e2 = b2) :=
      fun a1 b1 a2 b2 hne ↦ Finset.disjoint_left.2 fun q h1 h2 ↦
        hne (Prod.ext ((Finset.mem_filter.1 h1).2.1.symm.trans (Finset.mem_filter.1 h2).2.1)
          ((Finset.mem_filter.1 h1).2.2.symm.trans (Finset.mem_filter.1 h2).2.2))
    conv_rhs =>
      rw [hpart,
        Finset.sum_union (Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
          ⟨hdj 0 0 1 1 (by decide), hdj 1 0 1 1 (by decide)⟩, hdj 0 1 1 1 (by decide)⟩),
        Finset.sum_union (Finset.disjoint_union_left.2
          ⟨hdj 0 0 0 1 (by decide), hdj 1 0 0 1 (by decide)⟩),
        Finset.sum_union (hdj 0 0 1 0 (by decide))]
    simp only [P00, P10, P01, P11, map_add, map_sum, map_smul, Finset.sum_mul, add_mul,
      smul_mul_assoc]
    have s1 : ∑ q ∈ Finset.univ.filter (fun q : Gl2Idx d ↦ q.e1 = 0 ∧ q.e2 = 0),
        c q • DirectSum.of FT d (w q) =
        ∑ q ∈ Finset.univ.filter (fun q : Gl2Idx d ↦ q.e1 = 0 ∧ q.e2 = 0),
        c q • Ψ (bp q.a.val q.b.val) :=
      Finset.sum_congr rfl fun q hq ↦ by
        have h := (Finset.mem_filter.1 hq).2
        rw [hw q, ite_eq_left h]
    have s2 : ∑ q ∈ Finset.univ.filter (fun q : Gl2Idx d ↦ q.e1 = 1 ∧ q.e2 = 0),
        c q • DirectSum.of FT d (w q) =
        ∑ q ∈ Finset.univ.filter (fun q : Gl2Idx d ↦ q.e1 = 1 ∧ q.e2 = 0),
        (c q • (Ψ (bp q.a.val q.b.val) * u₀) +
         c q • (Ψ (bp q.a.val q.b.val) * u₁)) :=
      Finset.sum_congr rfl fun q hq ↦ by
        have h := (Finset.mem_filter.1 hq).2
        rw [hw q, ite_eq_right (fun h' ↦ hne10 (h.1.symm.trans h'.1)), ite_eq_left h, smul_add]
    have s3 : ∑ q ∈ Finset.univ.filter (fun q : Gl2Idx d ↦ q.e1 = 0 ∧ q.e2 = 1),
        c q • DirectSum.of FT d (w q) =
        ∑ q ∈ Finset.univ.filter (fun q : Gl2Idx d ↦ q.e1 = 0 ∧ q.e2 = 1),
        (c q • (Ψ (bp q.a.val q.b.val * MvPolynomial.X 1) * u₀) +
         c q • (Ψ (bp q.a.val q.b.val * MvPolynomial.X 0) * u₁)) :=
      Finset.sum_congr rfl fun q hq ↦ by
        have h := (Finset.mem_filter.1 hq).2
        rw [hw q, ite_eq_right (fun h' ↦ hne10 (h.2.symm.trans h'.2)),
          ite_eq_right (fun h' ↦ hne01 (h.1.symm.trans h'.1)), ite_eq_left h, smul_add]
    have s4 : ∑ q ∈ Finset.univ.filter (fun q : Gl2Idx d ↦ q.e1 = 1 ∧ q.e2 = 1),
        c q • DirectSum.of FT d (w q) =
        ∑ q ∈ Finset.univ.filter (fun q : Gl2Idx d ↦ q.e1 = 1 ∧ q.e2 = 1),
        c q • (Ψ (bp q.a.val q.b.val * (MvPolynomial.X 0 + MvPolynomial.X 1)) * (u₀ * u₁)) :=
      Finset.sum_congr rfl fun q hq ↦ by
        have h := (Finset.mem_filter.1 hq).2
        rw [hw q, ite_eq_right (fun h' ↦ hne10 (h.1.symm.trans h'.1)),
          ite_eq_right (fun h' ↦ hne10 (h.2.symm.trans h'.2)),
          ite_eq_right (fun h' ↦ hne10 (h.1.symm.trans h'.1))]
    rw [s1, s2, s3, s4, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [map_mul]
    abel
  have hhom_sum : ∀ (S : Finset (Gl2Idx d)) (r : ℕ)
      (hr : ∀ q ∈ S, q.a.val + 2 * q.b.val = r),
      (∑ q ∈ S, c q • bp q.a.val q.b.val).IsHomogeneous r := fun S r hr ↦ by
    refine MvPolynomial.IsHomogeneous.sum S _ r fun q hq ↦ ?_
    rw [← hr q hq, ← MvPolynomial.C_mul']
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) (c q)).mul
      (basePoly_isHomogeneous q.a.val q.b.val)
  have hP00_hom : P00.IsHomogeneous (d / 2) := hhom_sum _ _ fun q hq ↦ by
    have h := (Finset.mem_filter.1 hq).2; have hd := q.deg_eq
    rw [h.1, h.2] at hd; simp at hd; omega
  have hP10_hom : P10.IsHomogeneous ((d - 1) / 2) := hhom_sum _ _ fun q hq ↦ by
    have h := (Finset.mem_filter.1 hq).2; have hd := q.deg_eq
    rw [h.1, h.2] at hd; simp at hd; omega
  have hP01_hom : (P01 * MvPolynomial.X (1 : Fin 2)).IsHomogeneous ((d - 1) / 2) := by
    by_cases h3 : 3 ≤ d
    · have hP01' : P01.IsHomogeneous ((d - 3) / 2) := hhom_sum _ _ fun q hq ↦ by
        have h := (Finset.mem_filter.1 hq).2; have hd := q.deg_eq
        rw [h.1, h.2] at hd; simp at hd; omega
      have heq : (d - 3) / 2 + 1 = (d - 1) / 2 := by omega
      rw [← heq]; exact hP01'.mul (MvPolynomial.isHomogeneous_X (ZMod 2) 1)
    · have h0 : P01 = 0 := Finset.sum_eq_zero fun q hq ↦ by
        have h := (Finset.mem_filter.1 hq).2; have hd := q.deg_eq
        rw [h.1, h.2] at hd; simp at hd; omega
      rw [h0, zero_mul]; exact MvPolynomial.isHomogeneous_zero _ _ _
  have hP01_hom' : (P01 * MvPolynomial.X (0 : Fin 2)).IsHomogeneous ((d - 1) / 2) := by
    by_cases h3 : 3 ≤ d
    · have hP01' : P01.IsHomogeneous ((d - 3) / 2) := hhom_sum _ _ fun q hq ↦ by
        have h := (Finset.mem_filter.1 hq).2; have hd := q.deg_eq
        rw [h.1, h.2] at hd; simp at hd; omega
      have heq : (d - 3) / 2 + 1 = (d - 1) / 2 := by omega
      rw [← heq]; exact hP01'.mul (MvPolynomial.isHomogeneous_X (ZMod 2) 0)
    · have h0 : P01 = 0 := Finset.sum_eq_zero fun q hq ↦ by
        have h := (Finset.mem_filter.1 hq).2; have hd := q.deg_eq
        rw [h.1, h.2] at hd; simp at hd; omega
      rw [h0, zero_mul]; exact MvPolynomial.isHomogeneous_zero _ _ _
  have hP11_hom : (P11 * (MvPolynomial.X 0 + MvPolynomial.X 1)).IsHomogeneous ((d - 2) / 2) := by
    by_cases h4 : 4 ≤ d
    · have hP11' : P11.IsHomogeneous ((d - 4) / 2) := hhom_sum _ _ fun q hq ↦ by
        have h := (Finset.mem_filter.1 hq).2; have hd := q.deg_eq
        rw [h.1, h.2] at hd; simp at hd; omega
      have heq : (d - 4) / 2 + 1 = (d - 2) / 2 := by omega
      rw [← heq]
      exact hP11'.mul ((MvPolynomial.isHomogeneous_X (ZMod 2) 0).add
        (MvPolynomial.isHomogeneous_X (ZMod 2) 1))
    · have h0 : P11 = 0 := Finset.sum_eq_zero fun q hq ↦ by
        have h := (Finset.mem_filter.1 hq).2; have hd := q.deg_eq
        rw [h.1, h.2] at hd; simp at hd; omega
      rw [h0, zero_mul]; exact MvPolynomial.isHomogeneous_zero _ _ _
  have hD0 : 2 * (d / 2) = d ∨ P00 = 0 := by
    by_cases h : 2 * (d / 2) = d
    · exact Or.inl h
    · right; exact Finset.sum_eq_zero fun q hq ↦ by
        have h' := (Finset.mem_filter.1 hq).2; have hd := q.deg_eq
        rw [h'.1, h'.2] at hd; simp at hd; omega
  have hD1 : 2 * ((d - 1) / 2) + 1 = d ∨ P10 + P01 * MvPolynomial.X 1 = 0 := by
    by_cases h : 2 * ((d - 1) / 2) + 1 = d
    · exact Or.inl h
    · right
      have h1 : P10 = 0 := Finset.sum_eq_zero fun q hq ↦ by
        have h' := (Finset.mem_filter.1 hq).2; have hd := q.deg_eq
        rw [h'.1, h'.2] at hd; simp at hd; omega
      have h2 : P01 = 0 := Finset.sum_eq_zero fun q hq ↦ by
        have h' := (Finset.mem_filter.1 hq).2; have hd := q.deg_eq
        rw [h'.1, h'.2] at hd; simp at hd; omega
      simp [h1, h2]
  have hD2 : 2 * ((d - 1) / 2) + 1 = d ∨ P10 + P01 * MvPolynomial.X 0 = 0 := by
    by_cases h : 2 * ((d - 1) / 2) + 1 = d
    · exact Or.inl h
    · right
      have h1 : P10 = 0 := Finset.sum_eq_zero fun q hq ↦ by
        have h' := (Finset.mem_filter.1 hq).2; have hd := q.deg_eq
        rw [h'.1, h'.2] at hd; simp at hd; omega
      have h2 : P01 = 0 := Finset.sum_eq_zero fun q hq ↦ by
        have h' := (Finset.mem_filter.1 hq).2; have hd := q.deg_eq
        rw [h'.1, h'.2] at hd; simp at hd; omega
      simp [h1, h2]
  have hD3 : 2 * ((d - 2) / 2) + 2 = d ∨ P11 * (MvPolynomial.X 0 + MvPolynomial.X 1) = 0 := by
    by_cases h : 2 * ((d - 2) / 2) + 2 = d
    · exact Or.inl h
    · right
      have h1 : P11 = 0 := Finset.sum_eq_zero fun q hq ↦ by
        have h' := (Finset.mem_filter.1 hq).2; have hd := q.deg_eq
        rw [h'.1, h'.2] at hd; simp at hd; omega
      simp [h1]
  obtain ⟨h00, h10_01, h10_01', h11_mul⟩ := hΨ_unique _ _ _ _
    hP00_hom hD0 (hP10_hom.add hP01_hom) hD1 (hP10_hom.add hP01_hom') hD2 hP11_hom hD3 hsum_eq
  have hXsub_ne : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1 :
      MvPolynomial (Fin 2) (ZMod 2)) ≠ 0 := by
    intro h0
    have hc := congrArg (fun P : MvPolynomial (Fin 2) (ZMod 2) ↦ P.coeff (Finsupp.single 0 1)) h0
    have hne : Finsupp.single (1 : Fin 2) (1 : ℕ) ≠ Finsupp.single 0 1 :=
      (Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0)).ne hne10
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X,
      ite_eq_left rfl, ite_eq_right hne, sub_zero, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hc
    exact one_ne_zero hc
  have hXadd_eq : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 :
      MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.X 0 - MvPolynomial.X 1 := by
    rw [sub_eq_add_neg]; congr 1
    have hneg1 : (-1 : ZMod 2) = 1 := rfl
    rw [← neg_one_smul (ZMod 2), hneg1, one_smul]
  have h01 : P01 = 0 := by
    have hdiff : P01 * (MvPolynomial.X 0 - MvPolynomial.X 1) = 0 := by
      linear_combination h10_01' - h10_01
    exact (mul_eq_zero.1 hdiff).resolve_right hXsub_ne
  have h10 : P10 = 0 := by rw [h01, zero_mul, add_zero] at h10_01; exact h10_01
  have h11 : P11 = 0 := by
    rw [hXadd_eq] at h11_mul
    exact (mul_eq_zero.1 h11_mul).resolve_right hXsub_ne
  have hextract : ∀ (ε₁ ε₂ : Fin 2) (m : ℕ),
      (∑ q ∈ Finset.univ.filter (fun q : Gl2Idx d ↦ q.e1 = ε₁ ∧ q.e2 = ε₂),
        c q • bp q.a.val q.b.val) = 0 →
      ∀ q : Gl2Idx d, q.e1 = ε₁ → q.e2 = ε₂ →
        q.a.val + 2 * q.b.val = m → c q = 0 := fun ε₁ ε₂ m hS0 q h1 h2 hm ↦ by
    let coeffB : Fin (m / 2 + 1) → ZMod 2 := fun b ↦
      if h : ∃ q' : Gl2Idx d, q'.e1 = ε₁ ∧ q'.e2 = ε₂ ∧ q'.b.val = b.val then
        c h.choose
      else 0
    have huniq : ∀ q₁ q₂ : Gl2Idx d, q₁.e1 = ε₁ → q₁.e2 = ε₂ →
        q₂.e1 = ε₁ → q₂.e2 = ε₂ → q₁.b.val = q₂.b.val → q₁ = q₂ := by
      rintro ⟨a₁, b₁, x1, y1, hd₁⟩ ⟨a₂, b₂, x2, y2, hd₂⟩ he11 he12 he21 he22 hb
      dsimp only at he11 he12 he21 he22 hb hd₁ hd₂
      rw [he11, he12] at hd₁; rw [he21, he22] at hd₂
      have ha : a₁.val = a₂.val := by omega
      exact Gl2Idx.ext (Fin.ext ha) (Fin.ext hb) (he11.trans he21.symm) (he12.trans he22.symm)
    have hcomb : ∑ b : Fin (m / 2 + 1), coeffB b • bp (m - 2 * b.val) b.val = 0 := by
      rw [← hS0]
      symm
      refine Finset.sum_nbij'
        (fun q' ↦ if hq' : q'.e1 = ε₁ ∧ q'.e2 = ε₂ then
            ⟨q'.b.val, by
              have hd1 := q.deg_eq; have hd2 := q'.deg_eq
              rw [h1, h2] at hd1; rw [hq'.1, hq'.2] at hd2; omega⟩
          else ⟨0, Nat.zero_lt_succ _⟩)
        (fun b ↦ if h : ∃ q' : Gl2Idx d, q'.e1 = ε₁ ∧ q'.e2 = ε₂ ∧
            q'.b.val = b.val then h.choose else q)
        ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro b _
        by_cases hb : ∃ q' : Gl2Idx d, q'.e1 = ε₁ ∧ q'.e2 = ε₂ ∧ q'.b.val = b.val
        · rw [dite_eq_left hb]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hb.choose_spec.1, hb.choose_spec.2.1⟩
        · exfalso; apply hb
          have hdeg_q := q.deg_eq; rw [h1, h2] at hdeg_q
          refine ⟨⟨⟨m - 2 * b.val, by omega⟩, ⟨b.val, by omega⟩, ε₁, ε₂, by
            dsimp only; omega⟩, rfl, rfl, rfl⟩
      · intro q' hq'
        have h' := (Finset.mem_filter.1 hq').2
        rw [dite_eq_left h']
        have hex : ∃ q'' : Gl2Idx d, q''.e1 = ε₁ ∧ q''.e2 = ε₂ ∧
            q''.b.val = q'.b.val := ⟨q', h'.1, h'.2, rfl⟩
        rw [dite_eq_left hex]
        exact huniq _ _ hex.choose_spec.1 hex.choose_spec.2.1 h'.1 h'.2 hex.choose_spec.2.2
      · intro b _
        have hdeg_q := q.deg_eq; rw [h1, h2] at hdeg_q
        have hex : ∃ q' : Gl2Idx d, q'.e1 = ε₁ ∧ q'.e2 = ε₂ ∧ q'.b.val = b.val :=
          ⟨⟨⟨m - 2 * b.val, by omega⟩, ⟨b.val, by omega⟩, ε₁, ε₂, by
            dsimp only; omega⟩, rfl, rfl, rfl⟩
        rw [dite_eq_left hex, dite_eq_left ⟨hex.choose_spec.1, hex.choose_spec.2.1⟩]
        ext; exact hex.choose_spec.2.2
      · intro q' hq'
        have h' := (Finset.mem_filter.1 hq').2
        rw [dite_eq_left h']
        have hex : ∃ q'' : Gl2Idx d, q''.e1 = ε₁ ∧ q''.e2 = ε₂ ∧
            q''.b.val = q'.b.val := ⟨q', h'.1, h'.2, rfl⟩
        have heq' := huniq _ _ hex.choose_spec.1 hex.choose_spec.2.1 h'.1 h'.2 hex.choose_spec.2.2
        have hd1 := q.deg_eq; have hd2 := q'.deg_eq
        rw [h1, h2] at hd1; rw [h'.1, h'.2] at hd2
        have ha' : m - 2 * q'.b.val = q'.a.val := by omega
        dsimp only [coeffB]; rw [dite_eq_left hex, heq', ha']
    have h0b := (Fintype.linearIndependent_iff.1
      (esymm2_monomials_linearIndependent (K := ZMod 2) m)) coeffB hcomb ⟨q.b.val, by omega⟩
    have hex : ∃ q' : Gl2Idx d, q'.e1 = ε₁ ∧ q'.e2 = ε₂ ∧
        q'.b.val = q.b.val := ⟨q, h1, h2, rfl⟩
    dsimp only [coeffB] at h0b; rw [dite_eq_left hex] at h0b
    rwa [huniq _ _ hex.choose_spec.1 hex.choose_spec.2.1 h1 h2 hex.choose_spec.2.2] at h0b
  intro q
  rcases q with ⟨a, b, e1, e2, hdeg⟩
  fin_cases e1 <;> fin_cases e2
  · exact hextract 0 0 (a.val + 2 * b.val) h00 ⟨a, b, 0, 0, hdeg⟩ rfl rfl rfl
  · exact hextract 0 1 (a.val + 2 * b.val) h01 ⟨a, b, 0, 1, hdeg⟩ rfl rfl rfl
  · exact hextract 1 0 (a.val + 2 * b.val) h10 ⟨a, b, 1, 0, hdeg⟩ rfl rfl rfl
  · exact hextract 1 1 (a.val + 2 * b.val) h11 ⟨a, b, 1, 1, hdeg⟩ rfl rfl rfl

private lemma gl2_gen_polyOf_dvd {C : Type} [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard2 : (Nat.card C : ZMod 2) = 0)
    (d : ℕ)
    (w : Gl2Idx d → groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → C) (ZMod 2)) d)
    (hw : let FT := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → C) (ZMod 2)) m : Type)
      let u₀ := torus2Odd g hg hcard2 0
      let u₁ := torus2Odd g hg hcard2 1
      let Ψ := torus2Eval g hg
      let bp (a b : ℕ) : MvPolynomial (Fin 2) (ZMod 2) :=
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ a * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ b
      ∀ q : Gl2Idx d,
        DirectSum.of FT d (w q) =
          if q.e1 = 0 ∧ q.e2 = 0 then Ψ (bp q.a.val q.b.val)
          else if q.e1 = 1 ∧ q.e2 = 0 then
            Ψ (bp q.a.val q.b.val) * u₀ + Ψ (bp q.a.val q.b.val) * u₁
          else if q.e1 = 0 ∧ q.e2 = 1 then
            Ψ (bp q.a.val q.b.val * MvPolynomial.X 1) * u₀ +
            Ψ (bp q.a.val q.b.val * MvPolynomial.X 0) * u₁
          else
            Ψ (bp q.a.val q.b.val * (MvPolynomial.X 0 + MvPolynomial.X 1)) * (u₀ * u₁))
    (q : Gl2Idx d) :
    (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) ∣
      polyOf Finset.univ ((torusKunnethEquiv (ZMod 2) g hg hcard2 2 d).symm (w q)) := by
  classical
  let FT := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → C) (ZMod 2)) m : Type)
  let u₀ := torus2Odd g hg hcard2 0
  let u₁ := torus2Odd g hg hcard2 1
  let Ψ := torus2Eval g hg
  let bp (a b : ℕ) : MvPolynomial (Fin 2) (ZMod 2) :=
    (MvPolynomial.X 0 + MvPolynomial.X 1) ^ a * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ b
  have ⟨hdecomp_v, hΨ_unique⟩ := torus2_ring_decomp g hg hcard2 d
  have hXadd_eq : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 :
      MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.X 0 - MvPolynomial.X 1 := by
    rw [sub_eq_add_neg]; congr 1
    have hneg1 : (-1 : ZMod 2) = 1 := rfl
    rw [← neg_one_smul (ZMod 2), hneg1, one_smul]
  set v := (torusKunnethEquiv (ZMod 2) g hg hcard2 2 d).symm (w q)
  have hv_of : DirectSum.of FT d (torusKunnethEquiv (ZMod 2) g hg hcard2 2 d v) =
      DirectSum.of FT d (w q) := by
    dsimp [v]; rw [LinearEquiv.apply_symm_apply]
  rw [hdecomp_v v, hw q] at hv_of
  have hpoly_valid : ∀ (I : Finset (Fin 2)),
      (polyOf I v).IsHomogeneous ((d - I.card) / 2) ∧
        (2 * ((d - I.card) / 2) + I.card = d ∨ polyOf I v = 0) := fun I ↦ by
    by_cases h : 2 * ((d - I.card) / 2) + I.card = d
    · refine ⟨fun α hα ↦ ?_, Or.inl h⟩
      by_contra hne
      have hwt : (Finsupp.weight (1 : Fin 2 → ℕ)) α = α.degree := by
        change α.sum (fun _ c ↦ c • (1 : ℕ)) = ∑ i ∈ α.support, α i; simp [Finsupp.sum]
      rw [hwt] at hne
      have hsum_eq : ∑ i : Fin 2, α i = α.degree := by
        change _ = α.sum (fun _ n ↦ n)
        exact (Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)).symm
      exact hα (coeff_polyOf_eq_zero_of_sum_ne I v α (by rw [hsum_eq]; omega))
    · have h0 : polyOf I v = 0 := by
        ext α; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        exact coeff_polyOf_eq_zero_of_sum_ne I v α (by omega)
      rw [h0]; exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, Or.inr rfl⟩
  have hP0 : (polyOf ∅ v).IsHomogeneous (d / 2) := by simpa using (hpoly_valid ∅).1
  have hP1 : (polyOf {0} v).IsHomogeneous ((d - 1) / 2) := by simpa using (hpoly_valid {0}).1
  have hP2 : (polyOf {1} v).IsHomogeneous ((d - 1) / 2) := by simpa using (hpoly_valid {1}).1
  have hP3 : (polyOf Finset.univ v).IsHomogeneous ((d - 2) / 2) := by
    simpa using (hpoly_valid Finset.univ).1
  rcases q with ⟨a, b, e1, e2, hdeg⟩
  fin_cases e1 <;> fin_cases e2
  · simp only [Fin.zero_eta, and_self, ↓reduceIte] at hv_of
    have hdiff : Ψ (polyOf ∅ v - bp a.val b.val) + Ψ (polyOf {0} v) * u₀ +
        Ψ (polyOf {1} v) * u₁ + Ψ (polyOf Finset.univ v) * (u₀ * u₁) = 0 := by
      rw [map_sub]; linear_combination hv_of
    have h0 := (hΨ_unique _ _ _ _
      (hP0.sub (by
        have : a.val + 2 * b.val = d / 2 := by simp at hdeg; omega
        rw [← this]; exact basePoly_isHomogeneous _ _))
      (Or.inl (by simp at hdeg; omega))
      hP1 (by simpa using (hpoly_valid {0}).2)
      hP2 (by simpa using (hpoly_valid {1}).2)
      hP3 (by simpa using (hpoly_valid Finset.univ).2)
      hdiff).2.2.2
    rw [h0]; exact dvd_zero _
  · simp only [Fin.zero_eta, Fin.mk_one, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, and_self, and_false, ↓reduceIte] at hv_of
    have hdiff : Ψ (polyOf ∅ v) +
        Ψ (polyOf {0} v - bp a.val b.val * MvPolynomial.X 1) * u₀ +
        Ψ (polyOf {1} v - bp a.val b.val * MvPolynomial.X 0) * u₁ +
        Ψ (polyOf Finset.univ v) * (u₀ * u₁) = 0 := by
      simp only [map_sub, sub_mul]; linear_combination hv_of
    have h0 := (hΨ_unique _ _ _ _
      hP0 (by simpa using (hpoly_valid ∅).2)
      (hP1.sub (by
        have : a.val + 2 * b.val + 1 = (d - 1) / 2 := by simp at hdeg; omega
        rw [← this]
        exact (basePoly_isHomogeneous _ _).mul (MvPolynomial.isHomogeneous_X (ZMod 2) 1)))
      (Or.inl (by simp at hdeg; omega))
      (hP2.sub (by
        have : a.val + 2 * b.val + 1 = (d - 1) / 2 := by simp at hdeg; omega
        rw [← this]
        exact (basePoly_isHomogeneous _ _).mul (MvPolynomial.isHomogeneous_X (ZMod 2) 0)))
      (Or.inl (by simp at hdeg; omega))
      hP3 (by simpa using (hpoly_valid Finset.univ).2)
      hdiff).2.2.2
    rw [h0]; exact dvd_zero _
  · simp only [Fin.zero_eta, Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide,
      and_self, false_and, ↓reduceIte] at hv_of
    have hdiff : Ψ (polyOf ∅ v) +
        Ψ (polyOf {0} v - bp a.val b.val) * u₀ +
        Ψ (polyOf {1} v - bp a.val b.val) * u₁ +
        Ψ (polyOf Finset.univ v) * (u₀ * u₁) = 0 := by
      simp only [map_sub, sub_mul]; linear_combination hv_of
    have h0 := (hΨ_unique _ _ _ _
      hP0 (by simpa using (hpoly_valid ∅).2)
      (hP1.sub (by
        have : a.val + 2 * b.val = (d - 1) / 2 := by simp at hdeg; omega
        rw [← this]; exact basePoly_isHomogeneous _ _))
      (Or.inl (by simp at hdeg; omega))
      (hP2.sub (by
        have : a.val + 2 * b.val = (d - 1) / 2 := by simp at hdeg; omega
        rw [← this]; exact basePoly_isHomogeneous _ _))
      (Or.inl (by simp at hdeg; omega))
      hP3 (by simpa using (hpoly_valid Finset.univ).2)
      hdiff).2.2.2
    rw [h0]; exact dvd_zero _
  · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, and_false, false_and,
      ↓reduceIte] at hv_of
    have hdiff : Ψ (polyOf ∅ v) + Ψ (polyOf {0} v) * u₀ + Ψ (polyOf {1} v) * u₁ +
        Ψ (polyOf Finset.univ v - bp a.val b.val * (MvPolynomial.X 0 + MvPolynomial.X 1)) *
          (u₀ * u₁) = 0 := by
      simp only [map_sub, sub_mul]; linear_combination hv_of
    have h0 := (hΨ_unique _ _ _ _
      hP0 (by simpa using (hpoly_valid ∅).2)
      hP1 (by simpa using (hpoly_valid {0}).2)
      hP2 (by simpa using (hpoly_valid {1}).2)
      (hP3.sub (by
        have : a.val + 2 * b.val + 1 = (d - 2) / 2 := by simp at hdeg; omega
        rw [← this]
        exact (basePoly_isHomogeneous _ _).mul ((MvPolynomial.isHomogeneous_X (ZMod 2) 0).add
          (MvPolynomial.isHomogeneous_X (ZMod 2) 1))))
      (Or.inl (by simp at hdeg; omega)) hdiff).2.2.2
    rw [sub_eq_zero.1 h0, hXadd_eq]
    exact dvd_mul_left _ _

end TorusModTwoHelpers

/-! ### 3. Unified `GL_2(𝔽_q)` Mod-`2` Pigeonhole (Both `q ≡ 1` and `q ≡ 3 mod 4`) -/

section Gl2ModTwoPigeonhole

/-- **Unified `GL_2(𝔽_q)` Mod-`2` Cohomology Pigeonhole (ALL odd `q`)**:
given `y ∈ H^3(GL_2(Fq); ZMod 2)` restricting to `u₀ t₁ + u₁ t₀` and
`z ∈ H^4(GL_2(Fq); ZMod 2)` restricting to `t₀ t₁`, for EVERY degree `d`:
1. `res_{T_2}^{GL_2} : H^d(GL_2(Fq); ZMod 2) → H^d(Fin 2 → Fqˣ; ZMod 2)` is **injective**;
2. for every `ξ ∈ H^d(GL_2(Fq); ZMod 2)`, its torus Künneth vector `v` satisfies
   `(X 0 - X 1) ∣ polyOf Finset.univ v` (`\label{thm:sct-gtp-pigeonhole}`). -/
theorem gl2_mod_two_pigeonhole {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hodd : Odd (Fintype.card Fq)) (g : Fqˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hcard2 : (Nat.card Fqˣ : ZMod 2) = 0)
    (he2 : ∃ y : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) 3,
      cohomologyRingMap (k := ZMod 2) (diagonalTorusHom Fq 2)
        (DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) m : Type)) 3 y) =
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 1
          (cyclicGenOne (ZMod 2) g hg hcard2)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)) +
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 1
          (cyclicGenOne (ZMod 2) g hg hcard2)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)))
    (hc2 : ∃ z : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) 4,
      cohomologyRingMap (k := ZMod 2) (diagonalTorusHom Fq 2)
        (DirectSum.of (fun m ↦ (groupCohomology
          (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) m : Type)) 4 z) =
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)) *
      cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
        (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)) 2
          (cyclicGenTwo (ZMod 2) g hg)))
    (d : ℕ) :
    Function.Injective
      (groupCohomology.map
        (A := Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2))
        (B := Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2))
        (diagonalTorusHom Fq 2) (𝟙 _) d) ∧
    ∀ ξ : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) d,
      (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) ∣
        polyOf (Finset.univ : Finset (Fin 2))
          ((torusKunnethEquiv (ZMod 2) g hg hcard2 2 d).symm
            (groupCohomology.map (diagonalTorusHom Fq 2) (𝟙 _) d ξ)) := by
  classical
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨y, hy⟩ := he2
  obtain ⟨z, hz⟩ := hc2
  let FGL := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) m : Type)
  let FT := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2)) m : Type)
  let FC := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) Fqˣ (ZMod 2)) m : Type)
  let resR := cohomologyRingMap (k := ZMod 2) (diagonalTorusHom Fq 2)
  let u₀ := cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
    (DirectSum.of FC 1 (cyclicGenOne (ZMod 2) g hg hcard2))
  let u₁ := cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
    (DirectSum.of FC 1 (cyclicGenOne (ZMod 2) g hg hcard2))
  let t₀ := cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
    (DirectSum.of FC 2 (cyclicGenTwo (ZMod 2) g hg))
  let t₁ := cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))
    (DirectSum.of FC 2 (cyclicGenTwo (ZMod 2) g hg))
  let a1 : FGL 2 := groupCohomology.map (Matrix.GeneralLinearGroup.det : GL (Fin 2) Fq →* Fqˣ)
    (𝟙 (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2))) 2 (cyclicGenTwo (ZMod 2) g hg)
  let a3 : FGL 1 := groupCohomology.map (Matrix.GeneralLinearGroup.det : GL (Fin 2) Fq →* Fqˣ)
    (𝟙 (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2))) 1 (cyclicGenOne (ZMod 2) g hg hcard2)
  have hdet2 : (Matrix.GeneralLinearGroup.det : GL (Fin 2) Fq →* Fqˣ).comp (diagonalTorusHom Fq 2) =
      mulMonoidHom.comp (MonoidHom.prod (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2))
        (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2))) :=
    MonoidHom.ext fun u ↦ by
      rw [MonoidHom.comp_apply, det_diagonalTorusHom, Fin.prod_univ_two]; rfl
  have hresE1 : resR (DirectSum.of FGL 1 a3) = u₀ + u₁ := by
    have ha3 : DirectSum.of FGL 1 a3 =
        cohomologyRingMap (k := ZMod 2) (Matrix.GeneralLinearGroup.det : GL (Fin 2) Fq →* Fqˣ)
          (DirectSum.of FC 1 (cyclicGenOne (ZMod 2) g hg hcard2)) :=
      (cohomologyRingMap_of (Matrix.GeneralLinearGroup.det : GL (Fin 2) Fq →* Fqˣ) 1 _).symm
    dsimp only [resR]
    rw [ha3, ← AlgHom.comp_apply, ← cohomologyRingMap_comp, hdet2, cohomologyRingMap_comp,
      AlgHom.comp_apply, cohomologyRingMap_of, map_mul_cyclicGenOne g hg hcard2, map_add, map_add,
      ← cohomologyRingMap_of, ← cohomologyRingMap_of]
    have h0 : cohomologyRingMap (k := ZMod 2)
        ((Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2)).prod
          (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2)))
        (cohomologyRingMap (k := ZMod 2) (MonoidHom.fst Fqˣ Fqˣ)
          (DirectSum.of FC 1 (cyclicGenOne (ZMod 2) g hg hcard2))) = u₀ := by
      rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp]; rfl
    have h1 : cohomologyRingMap (k := ZMod 2)
        ((Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2)).prod
          (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2)))
        (cohomologyRingMap (k := ZMod 2) (MonoidHom.snd Fqˣ Fqˣ)
          (DirectSum.of FC 1 (cyclicGenOne (ZMod 2) g hg hcard2))) = u₁ := by
      rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp]; rfl
    rw [h0, h1]
  have hresC1 : resR (DirectSum.of FGL 2 a1) = t₀ + t₁ := by
    have ha1 : DirectSum.of FGL 2 a1 =
        cohomologyRingMap (k := ZMod 2) (Matrix.GeneralLinearGroup.det : GL (Fin 2) Fq →* Fqˣ)
          (DirectSum.of FC 2 (cyclicGenTwo (ZMod 2) g hg)) :=
      (cohomologyRingMap_of (Matrix.GeneralLinearGroup.det : GL (Fin 2) Fq →* Fqˣ) 2 _).symm
    dsimp only [resR]
    rw [ha1, ← AlgHom.comp_apply, ← cohomologyRingMap_comp, hdet2, cohomologyRingMap_comp,
      AlgHom.comp_apply, cohomologyRingMap_of, map_mul_cyclicGenTwo g hg, map_add, map_add,
      ← cohomologyRingMap_of, ← cohomologyRingMap_of]
    have h0 : cohomologyRingMap (k := ZMod 2)
        ((Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2)).prod
          (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2)))
        (cohomologyRingMap (k := ZMod 2) (MonoidHom.fst Fqˣ Fqˣ)
          (DirectSum.of FC 2 (cyclicGenTwo (ZMod 2) g hg))) = t₀ := by
      rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp]; rfl
    have h1 : cohomologyRingMap (k := ZMod 2)
        ((Pi.evalMonoidHom (fun _ ↦ Fqˣ) (0 : Fin 2)).prod
          (Pi.evalMonoidHom (fun _ ↦ Fqˣ) (1 : Fin 2)))
        (cohomologyRingMap (k := ZMod 2) (MonoidHom.snd Fqˣ Fqˣ)
          (DirectSum.of FC 2 (cyclicGenTwo (ZMod 2) g hg))) = t₁ := by
      rw [← AlgHom.comp_apply, ← cohomologyRingMap_comp]; rfl
    rw [h0, h1]
  let ε : ZMod 2 := ((Nat.card Fqˣ / 2 : ℕ) : ZMod 2)
  have hu_sq : ∀ i : Fin 2,
      (cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) i)
        (DirectSum.of FC 1 (cyclicGenOne (ZMod 2) g hg hcard2))) *
      (cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) i)
        (DirectSum.of FC 1 (cyclicGenOne (ZMod 2) g hg hcard2))) =
      ε • cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) i)
        (DirectSum.of FC 2 (cyclicGenTwo (ZMod 2) g hg)) := fun i ↦ by
    rw [← map_mul, DirectSum.of_mul_of]
    change cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ Fqˣ) i)
      (DirectSum.of FC 2 (trivialCup (ZMod 2) Fqˣ 1 1 2 rfl
        (cyclicGenOne (ZMod 2) g hg hcard2) (cyclicGenOne (ZMod 2) g hg hcard2))) = _
    rw [trivialCup_cyclicGenOne_self_mod_two g hg hcard2, DirectSum.of_smul, map_smul]
  have hu0_sq : u₀ * u₀ = ε • t₀ := hu_sq 0
  have hu1_sq : u₁ * u₁ = ε • t₁ := hu_sq 1
  have hE1E2 : (u₀ + u₁) * (u₀ * t₁ + u₁ * t₀) = (t₀ + t₁) * (u₀ * u₁) := by
    have h2z : ∀ x : CohomologyRing (ZMod 2) (Fin 2 → Fqˣ), x + x = 0 := fun x ↦ by
      rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]
    calc (u₀ + u₁) * (u₀ * t₁ + u₁ * t₀)
        = (u₀ * u₀) * t₁ + (u₁ * u₁) * t₀ + (t₀ + t₁) * (u₀ * u₁) := by ring
      _ = ε • (t₀ * t₁) + ε • (t₀ * t₁) + (t₀ + t₁) * (u₀ * u₁) := by
            rw [hu0_sq, hu1_sq, smul_mul_assoc, smul_mul_assoc, mul_comm t₁ t₀]
      _ = (t₀ + t₁) * (u₀ * u₁) := by rw [h2z, zero_add]
  let Ψ : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] CohomologyRing (ZMod 2) (Fin 2 → Fqˣ) :=
    MvPolynomial.aeval ![t₀, t₁]
  let bp (a b : ℕ) : MvPolynomial (Fin 2) (ZMod 2) :=
    (MvPolynomial.X 0 + MvPolynomial.X 1) ^ a * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ b
  have hΨ_bp : ∀ a b : ℕ, Ψ (bp a b) = (t₀ + t₁) ^ a * (t₀ * t₁) ^ b := fun a b ↦ by
    simp [Ψ, bp]
  let glGen (q : Gl2Idx d) : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) d :=
    (exists_of_eq_monomial_pow a1 z a3 y q).choose
  let resMap : groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) d →ₗ[ZMod 2]
      groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2)) d :=
    (groupCohomology.map (diagonalTorusHom Fq 2) (𝟙 _) d).hom
  have hres_glGen : ∀ q : Gl2Idx d,
      DirectSum.of FT d (resMap (glGen q)) =
        (if q.e1 = 0 ∧ q.e2 = 0 then Ψ (bp q.a.val q.b.val)
        else if q.e1 = 1 ∧ q.e2 = 0 then
          Ψ (bp q.a.val q.b.val) * u₀ + Ψ (bp q.a.val q.b.val) * u₁
        else if q.e1 = 0 ∧ q.e2 = 1 then
          Ψ (bp q.a.val q.b.val * MvPolynomial.X 1) * u₀ +
          Ψ (bp q.a.val q.b.val * MvPolynomial.X 0) * u₁
        else
          Ψ (bp q.a.val q.b.val * (MvPolynomial.X 0 + MvPolynomial.X 1)) * (u₀ * u₁)) := by
    rintro ⟨a, b, e1, e2, hdeg⟩
    have hspec := (exists_of_eq_monomial_pow a1 z a3 y ⟨a, b, e1, e2, hdeg⟩).choose_spec
    have hL : DirectSum.of FT d (resMap (glGen ⟨a, b, e1, e2, hdeg⟩)) =
        resR (DirectSum.of FGL d (glGen ⟨a, b, e1, e2, hdeg⟩)) :=
      (cohomologyRingMap_of (diagonalTorusHom Fq 2) d _).symm
    rw [hL, hspec, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
      hresC1, hz, hresE1, hy, ← hΨ_bp]
    have hx0 : Ψ (MvPolynomial.X (0 : Fin 2)) = t₀ := by simp [Ψ]
    have hx1 : Ψ (MvPolynomial.X (1 : Fin 2)) = t₁ := by simp [Ψ]
    fin_cases e1 <;> fin_cases e2
    · simp [pow_zero, mul_one]
    · simp only [Fin.zero_eta, Fin.mk_one, pow_zero, pow_one, mul_one,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        and_self, and_false, ↓reduceIte, map_mul, hx0, hx1]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, pow_zero, pow_one, mul_one,
        show (1 : Fin 2) ≠ 0 by decide, and_self, false_and, ↓reduceIte]
      ring
    · simp only [Fin.mk_one, pow_one, show (1 : Fin 2) ≠ 0 by decide,
        and_false, false_and, ↓reduceIte, map_mul, map_add, hx0, hx1]
      rw [mul_assoc, hE1E2, ← mul_assoc]
  have hli : LinearIndependent (ZMod 2) (fun q : Gl2Idx d ↦ resMap (glGen q)) :=
    gl2_res_linearIndependent g hg hcard2 d (fun q ↦ resMap (glGen q)) hres_glGen
  let S : Submodule (ZMod 2) (groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2)) d) :=
    Submodule.span (ZMod 2) (Set.range fun q : Gl2Idx d ↦ resMap (glGen q))
  have hS_le : S ≤ LinearMap.range resMap := by
    rw [Submodule.span_le]; rintro _ ⟨q, rfl⟩; exact ⟨glGen q, rfl⟩
  have hS_rank : Module.finrank (ZMod 2) S = gl2ModTwoBetti d := by
    rw [finrank_span_eq_card hli, card_gl2Idx]
  have hGL_le : Module.finrank (ZMod 2)
      (groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) d) ≤ gl2ModTwoBetti d :=
    finrank_groupCohomology_gl2_le hodd d
  have _ : Module.Finite (ZMod 2)
      (groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → Fqˣ) (ZMod 2)) d) :=
    Module.Finite.equiv (torusKunnethEquiv (ZMod 2) g hg hcard2 2 d)
  have _ : Module.Finite (ZMod 2)
      (groupCohomology (Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)) d) := by
    let A := Rep.trivial (ZMod 2) (GL (Fin 2) Fq) (ZMod 2)
    have _ : Module.Finite (ZMod 2) ((inhomogeneousCochains A).X d) := by
      change Module.Finite (ZMod 2) ((Fin d → GL (Fin 2) Fq) → ZMod 2); infer_instance
    have _ : Module.Finite (ZMod 2) (cocycles A d) :=
      Module.Finite.of_injective (inhomogeneousCochains A |>.iCycles d).hom
        ((ModuleCat.mono_iff_injective _).1 inferInstance)
    exact Module.Finite.of_surjective (π A d).hom
      ((inhomogeneousCochains A).moduleCat_homologyπ_surjective d)
  have hrange_le := LinearMap.finrank_range_le resMap
  have hS_le_range := Submodule.finrank_mono hS_le
  have hker0 : LinearMap.ker resMap = ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker resMap
    exact Submodule.finrank_eq_zero.1 (by omega)
  have hS_eq : S = LinearMap.range resMap :=
    Submodule.eq_of_le_of_finrank_eq hS_le (by omega)
  refine ⟨LinearMap.ker_eq_bot.1 hker0, fun ξ ↦ ?_⟩
  have hmem : resMap ξ ∈ S := hS_eq ▸ ⟨ξ, rfl⟩
  refine Submodule.span_induction
    (p := fun x _ ↦
      (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) ∣
        polyOf Finset.univ ((torusKunnethEquiv (ZMod 2) g hg hcard2 2 d).symm x))
    (fun _ hx ↦ by
      obtain ⟨q, rfl⟩ := hx
      exact gl2_gen_polyOf_dvd g hg hcard2 d (fun q' ↦ resMap (glGen q')) hres_glGen q)
    (by simp [polyOf_zero])
    (fun x y _ _ hx hy ↦ by rw [map_add, polyOf_add]; exact dvd_add hx hy)
    (fun r x _ hx ↦ by
      rw [map_smul, polyOf_smul, ← MvPolynomial.C_mul']; exact dvd_mul_of_dvd_right hx _)
    hmem

end Gl2ModTwoPigeonhole

/-! ### 4. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `GlTwoPigeonhole`:
1. `Fintype.card (Gl2Idx 3) = 2 = gl2ModTwoBetti 3`;
2. `Fintype.card (Gl2Idx 4) = 3 = gl2ModTwoBetti 4`;
3. Sharpness: `esymm2_monomials_linearIndependent (K := ZMod 2) 2` gives `2` linearly independent
   degree-`2` symmetric polynomials `(X₀ + X₁)^2` and `X₀ X₁` (`\label{prop:sct-gtp-ground}`). -/
theorem ground_and_sharpness_glTwoPigeonhole :
    Fintype.card (Gl2Idx 3) = 2 ∧
      Fintype.card (Gl2Idx 4) = 3 ∧
      LinearIndependent (ZMod 2) (fun b : Fin 2 ↦
        (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) ^
            (2 - 2 * b.val) *
          (MvPolynomial.X 0 * MvPolynomial.X 1) ^ b.val) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨by rw [card_gl2Idx]; decide, by rw [card_gl2Idx]; decide,
    esymm2_monomials_linearIndependent (K := ZMod 2) 2⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlTwoPigeonhole
