/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.UpperUnipotentSplit

/-!
# Coset-Modified Congruence Cocycles and Linear Parabolic Discrepancies

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`PaperLib.Algebra.KTheory.GarlandSiegel.UpperUnipotentSplit`, the right-coset
section modification of real `2`-cocycles on `congElem F₀ N` and the exact linear decomposition of
parabolic conjugation discrepancies onto adjacent superdiagonal blocks (`5 ≤ N`):

1. **Right-`upperCongSub`-Equivariant Section `modSec` and Cohomologous Cocycle `modCocycle`**:
   constructs `modSec` using `upperSplit` on `congElem F₀ N ⧸ upperCongSub F₀ N` cosets and proves
   that `modCocycle` is cohomologous to `α`.
2. **Parabolic Levi–Unipotent Decomposition and Adjacent-Block Linearity (`conjDiscrep_sum`)**:
   defines `StepBlocks`, `IsLeviBlock`, `leviCongSub`, `IsUnipRad`, `radCongSub`, `conjDiscrep`,
   and `conjRootHom`, proves `modCocycle (m₁ * u₁, m₂ * u₂) = modCocycle (m₁, m₂) +
   conjDiscrep m₂ u₁`, and uses `3`-torsion-freeness of `ℝ` to prove that `conjDiscrep` vanishes on
   non-adjacent block pairs (`b i + 2 ≤ b j`) and reduces to a sum of additive homomorphisms
   `conjRootHom : 𝓞 F₀ →+ ℝ` evaluated on the adjacent superdiagonal quotients `threeQuot u.1`.
-/

public noncomputable section

open NumberField
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.UpperUnipotentSplit
open scoped BigOperators commutatorElement NumberField

namespace PaperLib.Algebra.KTheory.GarlandSiegel.UnipotentCocycleGrowth

universe u

/-! ### 1. Right-`upperCongSub`-Equivariant Section and Cohomologous Cocycle -/

/-- Inequality of indices from strict inequality of block assignments
(`\label{prop:gs-ucg-mod-laws}`). -/
theorem ne_map_lt {X : Type*} (b : X → ℕ) {i j : X} (h : b i < b j) : i ≠ j :=
  fun heq ↦ Nat.ne_of_lt h (congrArg b heq)

/-- Coset residual `(Quotient.out (mk γ))⁻¹ * γ` lies in `upperCongSub F₀ N`
(`\label{prop:gs-ucg-mod-laws}`). -/
theorem mem_upper_coset {F₀ : Type u} [Field F₀] {N : ℕ} (γ : congElem F₀ N) :
    ((Quotient.out (QuotientGroup.mk (s := upperCongSub F₀ N) γ))⁻¹ * γ) ∈
      upperCongSub F₀ N := by
  have heq : QuotientGroup.mk (s := upperCongSub F₀ N)
      (Quotient.out (QuotientGroup.mk (s := upperCongSub F₀ N) γ)) =
      QuotientGroup.mk (s := upperCongSub F₀ N) γ :=
    Quotient.out_eq _
  exact QuotientGroup.eq.mp heq

/-- Right-`upperCongSub`-equivariant central-cover section `congElem F₀ N → CentralCover`
(`\label{def:gs-ucg-mod}`). -/
@[expose]
def modSec {F₀ : Type u} [Field F₀] [CharZero F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)] (γ : congElem F₀ N) :
    CentralCover (congElem F₀ N) α :=
  let r := Quotient.out (QuotientGroup.mk (s := upperCongSub F₀ N) γ)
  (⟨r, 0⟩ : CentralCover (congElem F₀ N) α) *
    upperSplit hN ⟨r⁻¹ * γ, mem_upper_coset γ⟩

/-- Base projection `(modSec hN γ).base = γ` (`\label{def:gs-ucg-mod}`). -/
@[simp]
theorem modSec_base {F₀ : Type u} [Field F₀] [CharZero F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)] (γ : congElem F₀ N) :
    (modSec hN (α := α) γ).base = γ := by
  dsimp [modSec]
  let r := Quotient.out (QuotientGroup.mk (s := upperCongSub F₀ N) γ)
  change r * (upperSplit hN (α := α) ⟨r⁻¹ * γ, _⟩).base = γ
  rw [upperSplit_base]
  group

/-- Exact right multiplication equivariance `modSec hN (γ * u.1) = modSec hN γ * upperSplit hN u`
(`\label{prop:gs-ucg-mod-laws}`). -/
theorem modSec_mul {F₀ : Type u} [Field F₀] [CharZero F₀] {N : ℕ} (hN : 5 ≤ N)
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    (γ : congElem F₀ N) (u : upperCongSub F₀ N) :
    modSec hN (α := α) (γ * u.1) = modSec hN γ * upperSplit hN u := by
  have hcoset : QuotientGroup.mk (s := upperCongSub F₀ N) (γ * u.1) =
      QuotientGroup.mk (s := upperCongSub F₀ N) γ := by
    rw [QuotientGroup.eq]
    have hmem : (γ * u.1)⁻¹ * γ = (u.1)⁻¹ := by group
    rw [hmem]
    exact (upperCongSub F₀ N).inv_mem u.2
  dsimp [modSec]
  let r := Quotient.out (QuotientGroup.mk (s := upperCongSub F₀ N) γ)
  let rc := Quotient.out (QuotientGroup.mk (s := upperCongSub F₀ N) (γ * u.1))
  have hrr : rc = r := congrArg Quotient.out hcoset
  have hsub : (⟨rc⁻¹ * (γ * u.1), mem_upper_coset (γ * u.1)⟩ : upperCongSub F₀ N) =
      ⟨r⁻¹ * γ, mem_upper_coset γ⟩ * u := by
    apply Subtype.ext
    change rc⁻¹ * (γ * u.1) = (r⁻¹ * γ) * u.1
    rw [hrr]
    group
  change (⟨rc, 0⟩ : CentralCover _ α) *
      upperSplit hN ⟨rc⁻¹ * (γ * u.1), mem_upper_coset (γ * u.1)⟩ =
    (⟨r, 0⟩ : CentralCover _ α) * upperSplit hN ⟨r⁻¹ * γ, mem_upper_coset γ⟩ *
      upperSplit hN u
  rw [hsub, map_mul, hrr, mul_assoc]

/-- Cohomologous `2`-cocycle attached to `modSec hN` (`\label{def:gs-ucg-mod}`). -/
@[expose]
def modCocycle {F₀ : Type u} [Field F₀] [CharZero F₀] {N : ℕ} (hN : 5 ≤ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)] :
    congElem F₀ N × congElem F₀ N → ℝ :=
  fun p ↦ (modSec hN (α := α) p.1 * modSec hN p.2 *
    (modSec hN (p.1 * p.2))⁻¹).fiber

/-- Cohomology equivalence `Cohomologous (congElem F₀ N) α (modCocycle hN α)` and cocycle property
(`\label{prop:gs-ucg-mod-laws}`). -/
theorem modCocycle_cohom {F₀ : Type u} [Field F₀] [CharZero F₀] {N : ℕ} (hN : 5 ≤ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [hα : Fact (NormCocycle (congElem F₀ N) α)] :
    Cohomologous (congElem F₀ N) α (modCocycle hN α) ∧
      IsCocycle (congElem F₀ N) (modCocycle hN α) := by
  have hcoh : Cohomologous (congElem F₀ N) α (modCocycle hN α) := by
    rw [cohomologous_iff]
    refine ⟨fun γ ↦ -(modSec hN (α := α) γ).fiber, fun g h ↦ ?_⟩
    let sg := modSec hN (α := α) g
    let sh := modSec hN (α := α) h
    let sgh := modSec hN (α := α) (g * h)
    have hmul : sg * sh = ⟨g * h, sg.fiber + sh.fiber + α (g, h)⟩ := by
      refine CentralCover.ext ?_ ?_
      · change sg.base * sh.base = g * h
        rw [modSec_base, modSec_base]
      · change sg.fiber + sh.fiber + α (sg.base, sh.base) = _
        rw [modSec_base, modSec_base]
    have hinv : sgh⁻¹ = ⟨(g * h)⁻¹, -sgh.fiber - α (g * h, (g * h)⁻¹)⟩ := by
      refine CentralCover.ext ?_ ?_
      · change sgh.base⁻¹ = (g * h)⁻¹
        rw [modSec_base]
      · change -sgh.fiber - α (sgh.base, sgh.base⁻¹) = _
        rw [modSec_base]
    have hfib : (sg * sh * sgh⁻¹).fiber = sg.fiber + sh.fiber - sgh.fiber + α (g, h) := by
      rw [hmul, hinv]
      change (sg.fiber + sh.fiber + α (g, h)) + (-sgh.fiber - α (g * h, (g * h)⁻¹)) +
        α (g * h, (g * h)⁻¹) = _
      ring
    rw [cobdryPair_apply]
    dsimp [modCocycle]
    change α (g, h) - (sg * sh * sgh⁻¹).fiber = -sh.fiber - -sgh.fiber + -sg.fiber
    rw [hfib]
    ring
  exact ⟨hcoh, isCocycle_cohom hα.out.1 hcoh⟩

/-! ### 2. Parabolic Subgroups and Linear Adjacent-Block Discrepancy -/

/-- Contiguous monotone block-index predicate ensuring intermediate block indices exist whenever
`b i + 2 ≤ b j` (`\label{def:gs-ucg-parabolic}`). -/
@[expose]
def StepBlocks {N : ℕ} (b : Fin N → ℕ) : Prop :=
  Monotone b ∧ ∀ i j : Fin N, b i + 2 ≤ b j → ∃ k : Fin N, b k = b i + 1

/-- Standard Borel block map `Fin.val : Fin N → ℕ` satisfies `StepBlocks`
(`\label{def:gs-ucg-parabolic}`). -/
theorem stepBlocks_id (N : ℕ) :
    StepBlocks (Fin.val : Fin N → ℕ) :=
  ⟨fun _ _ h ↦ h, fun i _ hij ↦ ⟨⟨i.1 + 1, by omega⟩, rfl⟩⟩

/-- Block-diagonal Levi matrix predicate `∀ i j, b i ≠ b j → A i j = 0`
(`\label{def:gs-ucg-parabolic}`). -/
@[expose]
def IsLeviBlock {N : ℕ} {R : Type u} [CommRing R] (b : Fin N → ℕ)
    (A : Matrix (Fin N) (Fin N) R) : Prop :=
  ∀ i j : Fin N, b i ≠ b j → A i j = 0

/-- Diagonal-projection commutator characterization of `IsLeviBlock b A`
(`\label{thm:gs-ucg-parabolic}`). -/
theorem levi_comm_iff {N : ℕ} {R : Type u} [CommRing R] (b : Fin N → ℕ)
    (A : Matrix (Fin N) (Fin N) R) :
    IsLeviBlock b A ↔
      ∀ r : ℕ,
        Matrix.diagonal (fun k : Fin N ↦ if b k = r then (1 : R) else 0) * A =
          A * Matrix.diagonal (fun k : Fin N ↦ if b k = r then (1 : R) else 0) := by
  refine ⟨fun hA r ↦ ?_, fun hcomm i j hne ↦ ?_⟩
  · apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hbi : b i = r
    · by_cases hbj : b j = r
      · simp [hbi, hbj]
      · have hij : b i ≠ b j := fun heq ↦ hbj (heq ▸ hbi)
        simp [hbi, hbj, hA i j hij]
    · by_cases hbj : b j = r
      · have hij : b i ≠ b j := fun heq ↦ hbi (heq.trans hbj)
        simp [hbi, hbj, hA i j hij]
      · simp [hbi, hbj]
  · have h := congrArg (fun M : Matrix (Fin N) (Fin N) R ↦ M i j) (hcomm (b i))
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    simpa [hne.symm] using h

/-- Subgroup `H_N ∩ M_b` of block-diagonal elements in `congElem F₀ N`
(`\label{def:gs-ucg-parabolic}`). -/
@[expose]
def leviCongSub (F₀ : Type u) [Field F₀] (N : ℕ) (b : Fin N → ℕ) :
    Subgroup (congElem F₀ N) where
  carrier := {γ | IsLeviBlock b γ.1.1.1}
  one_mem' _ _ hne := Matrix.one_apply_ne (fun heq ↦ hne (congrArg b heq))
  mul_mem' {x y} hx hy := by
    have hx' : IsLeviBlock b x.1.1.1 := hx
    have hy' : IsLeviBlock b y.1.1.1 := hy
    change IsLeviBlock b (x * y).1.1.1
    rw [levi_comm_iff] at hx' hy' ⊢
    intro r
    have hxy : (x * y).1.1.1 = x.1.1.1 * y.1.1.1 := rfl
    rw [hxy, ← Matrix.mul_assoc, hx' r, Matrix.mul_assoc, hy' r, ← Matrix.mul_assoc]
  inv_mem' {x} hx := by
    have hx' : IsLeviBlock b x.1.1.1 := hx
    change IsLeviBlock b (x⁻¹).1.1.1
    rw [levi_comm_iff] at hx' ⊢
    intro r
    let P := Matrix.diagonal (fun k : Fin N ↦ if b k = r then (1 : 𝓞 F₀) else 0)
    have hAB : x.1.1.1 * (x⁻¹).1.1.1 = 1 :=
      congrArg (fun g : congElem F₀ N ↦ g.1.1.1) (mul_inv_cancel x)
    have hBA : (x⁻¹).1.1.1 * x.1.1.1 = 1 :=
      congrArg (fun g : congElem F₀ N ↦ g.1.1.1) (inv_mul_cancel x)
    calc P * (x⁻¹).1.1.1
        = ((x⁻¹).1.1.1 * x.1.1.1) * P * (x⁻¹).1.1.1 := by rw [hBA, Matrix.one_mul]
      _ = (x⁻¹).1.1.1 * (x.1.1.1 * P) * (x⁻¹).1.1.1 := by simp [Matrix.mul_assoc]
      _ = (x⁻¹).1.1.1 * (P * x.1.1.1) * (x⁻¹).1.1.1 := by rw [← hx' r]
      _ = (x⁻¹).1.1.1 * P * (x.1.1.1 * (x⁻¹).1.1.1) := by simp [Matrix.mul_assoc]
      _ = (x⁻¹).1.1.1 * P := by rw [hAB, Matrix.mul_one]

/-- Membership characterization for `leviCongSub F₀ N b` (`\label{def:gs-ucg-parabolic}`). -/
@[simp]
theorem mem_leviCong {F₀ : Type u} [Field F₀] {N : ℕ} {b : Fin N → ℕ} {γ : congElem F₀ N} :
    γ ∈ leviCongSub F₀ N b ↔ IsLeviBlock b γ.1.1.1 :=
  Iff.rfl

/-- Strictly block-upper-triangular unipotent radical predicate
(`\label{def:gs-ucg-parabolic}`). -/
@[expose]
def IsUnipRad {N : ℕ} {R : Type u} [CommRing R] (b : Fin N → ℕ)
    (A : Matrix (Fin N) (Fin N) R) : Prop :=
  (∀ i : Fin N, A i i = 1) ∧ ∀ i j : Fin N, b j ≤ b i → i ≠ j → A i j = 0

/-- Every matrix satisfying `IsUnipRad b` for monotone `b` is upper unitriangular
(`\label{thm:gs-ucg-parabolic}`). -/
theorem unipRad_upper {N : ℕ} {R : Type u} [CommRing R] {b : Fin N → ℕ}
    (hb : Monotone b) {A : Matrix (Fin N) (Fin N) R} (hA : IsUnipRad b A) :
    (∀ i : Fin N, A i i = 1) ∧ ∀ i j : Fin N, j < i → A i j = 0 :=
  ⟨hA.1, fun i j hji ↦ hA.2 i j (hb (le_of_lt hji)) (ne_of_gt hji)⟩

/-- Parabolic unipotent radical subgroup `H_N ∩ U_b ≤ congElem F₀ N` for monotone `b`
(`\label{def:gs-ucg-parabolic}`). -/
@[expose]
def radCongSub (F₀ : Type u) [Field F₀] (N : ℕ) {b : Fin N → ℕ} (hb : Monotone b) :
    Subgroup (congElem F₀ N) where
  carrier := {γ | IsUnipRad b γ.1.1.1}
  one_mem' := ⟨fun _ ↦ Matrix.one_apply_eq _, fun _ _ _ hij ↦ Matrix.one_apply_ne hij⟩
  mul_mem' {x y} hx hy := by
    have hxy : (x * y).1.1.1 = x.1.1.1 * y.1.1.1 := rfl
    refine ⟨fun i ↦ ?_, fun i j hji hij ↦ ?_⟩
    · rw [hxy, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hx.1 i, hy.1 i, one_mul]
      · intro k _ hki
        rcases le_total (b k) (b i) with hle | hge
        · rw [hx.2 i k hle hki.symm, zero_mul]
        · rw [hy.2 k i hge hki, mul_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    · rw [hxy, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki
        rw [hx.1 k, one_mul, hy.2 k j hji hij]
      · by_cases hkj : k = j
        · subst hkj
          rw [hy.1 k, mul_one, hx.2 i k hji hij]
        · by_cases hbk : b k ≤ b i
          · rw [hx.2 i k hbk (Ne.symm hki), zero_mul]
          · have hjk : b j ≤ b k := by omega
            rw [hy.2 k j hjk hkj, mul_zero]
  inv_mem' {x} hx := by
    have hBA : (x⁻¹).1.1.1 * x.1.1.1 = 1 :=
      congrArg (fun g : congElem F₀ N ↦ g.1.1.1) (inv_mul_cancel x)
    obtain ⟨hdiag, hlow⟩ := upper_tri_inv hBA hx.1 (unipRad_upper hb hx).2
    refine ⟨hdiag, fun i j hji hij ↦ ?_⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hb_eq : b i = b j := le_antisymm (hb (le_of_lt hlt)) hji
      have hstep : ∀ d : ℕ, ∀ p q : Fin N, q.1 = p.1 + d → p < q → b p = b q →
          (x⁻¹).1.1.1 p q = 0 := by
        intro d
        induction d using Nat.strongRecOn with
        | ind d ih =>
          intro p q hqd hpq hbpq
          have hz : ((x⁻¹).1.1.1 * x.1.1.1) p q = 0 := by
            rw [hBA]
            exact Matrix.one_apply_ne (ne_of_lt hpq)
          rw [Matrix.mul_apply, Finset.sum_eq_single q] at hz
          · rwa [hx.1 q, mul_one] at hz
          · intro k _ hkq
            rcases lt_trichotomy k p with hkp | rfl | hpk
            · rw [hlow p k hkp, zero_mul]
            · rw [hx.2 k q (le_of_eq hbpq.symm) (ne_of_lt hpq), mul_zero]
            · rcases lt_or_gt_of_ne hkq with hkq_lt | hkq_gt
              · have hbk : b p = b k :=
                  le_antisymm (hb (le_of_lt hpk)) (hbpq ▸ hb (le_of_lt hkq_lt))
                rw [ih (k.1 - p.1) (by omega) p k (by omega) hpk hbk, zero_mul]
              · rw [(unipRad_upper hb hx).2 k q hkq_gt, mul_zero]
          · intro hq
            exact False.elim (hq (Finset.mem_univ q))
      exact hstep (j.1 - i.1) i j (by omega) hlt hb_eq
    · exact hlow i j hgt

/-- Membership characterization for `radCongSub F₀ N hb` (`\label{def:gs-ucg-parabolic}`). -/
@[simp]
theorem mem_radCong {F₀ : Type u} [Field F₀] {N : ℕ} {b : Fin N → ℕ} (hb : Monotone b)
    {γ : congElem F₀ N} :
    γ ∈ radCongSub F₀ N hb ↔ IsUnipRad b γ.1.1.1 :=
  Iff.rfl

/-- Inclusion homomorphism `radCongSub F₀ N hb →* upperCongSub F₀ N`
(`\label{def:gs-ucg-parabolic}`). -/
@[expose]
def radToUpper {F₀ : Type u} [Field F₀] {N : ℕ} {b : Fin N → ℕ} (hb : Monotone b) :
    radCongSub F₀ N hb →* upperCongSub F₀ N where
  toFun u := ⟨u.1, mem_upperCongSub.mpr (unipRad_upper hb u.2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Normalizing conjugation `m.1⁻¹ * u.1 * m.1 ∈ radCongSub F₀ N hb` for `m ∈ leviCongSub`
(`\label{thm:gs-ucg-parabolic}`). -/
theorem conj_levi_rad {F₀ : Type u} [Field F₀] {N : ℕ} {b : Fin N → ℕ}
    (hb : Monotone b) (m : leviCongSub F₀ N b) (u : radCongSub F₀ N hb) :
    m.1⁻¹ * u.1 * m.1 ∈ radCongSub F₀ N hb := by
  have hmi : m.1⁻¹ ∈ leviCongSub F₀ N b := (leviCongSub F₀ N b).inv_mem m.2
  have hmi_m : (m.1⁻¹).1.1.1 * m.1.1.1 = 1 :=
    congrArg (fun g : congElem F₀ N ↦ g.1.1.1) (inv_mul_cancel m.1)
  refine ⟨fun i ↦ ?_, fun i j hji hij ↦ ?_⟩
  · change ((m.1⁻¹).1.1.1 * u.1.1.1 * m.1.1.1) i i = 1
    have hrow : ((m.1⁻¹).1.1.1 * u.1.1.1 * m.1.1.1) i i = ((m.1⁻¹).1.1.1 * m.1.1.1) i i := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.mul_apply]
      by_cases hbl : b l = b i
      · rw [Finset.sum_eq_single l]
        · rw [u.2.1 l, mul_one]
        · intro k _ hkl
          by_cases hbk : b k = b i
          · rw [u.2.2 k l (le_of_eq (hbl.trans hbk.symm)) hkl, mul_zero]
          · rw [hmi i k (Ne.symm hbk), zero_mul]
        · intro hl
          exact False.elim (hl (Finset.mem_univ l))
      · rw [m.2 l i hbl, mul_zero, mul_zero]
    rw [hrow, hmi_m, Matrix.one_apply_eq]
  · change ((m.1⁻¹).1.1.1 * u.1.1.1 * m.1.1.1) i j = 0
    by_cases hbij : b i = b j
    · have hrow : ((m.1⁻¹).1.1.1 * u.1.1.1 * m.1.1.1) i j = ((m.1⁻¹).1.1.1 * m.1.1.1) i j := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Matrix.mul_apply]
        by_cases hbl : b l = b j
        · rw [Finset.sum_eq_single l]
          · rw [u.2.1 l, mul_one]
          · intro k _ hkl
            by_cases hbk : b k = b i
            · rw [u.2.2 k l (le_of_eq (hbl.trans (hbij.symm.trans hbk.symm))) hkl, mul_zero]
            · rw [hmi i k (Ne.symm hbk), zero_mul]
          · intro hl
            exact False.elim (hl (Finset.mem_univ l))
        · rw [m.2 l j hbl, mul_zero, mul_zero]
      rw [hrow, hmi_m, Matrix.one_apply_ne hij]
    · have hlt_b : b j < b i := lt_of_le_of_ne hji (Ne.symm hbij)
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hbl : b l = b j
      · rw [Matrix.mul_apply]
        have hz : (∑ k : Fin N, (m.1⁻¹).1.1.1 i k * u.1.1.1 k l) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hbk : b k = b i
          · have hlt_lk : b l < b k := by omega
            rw [u.2.2 k l (le_of_lt hlt_lk) (ne_map_lt b hlt_lk).symm, mul_zero]
          · rw [hmi i k (Ne.symm hbk), zero_mul]
        rw [hz, zero_mul]
      · rw [m.2 l j hbl, mul_zero]

/-- Parabolic conjugation discrepancy homomorphism `radCongSub F₀ N hb →* Multiplicative ℝ`
attached to `m ∈ leviCongSub F₀ N b` (`\label{def:gs-ucg-parabolic}`). -/
@[expose]
def conjDiscrep {F₀ : Type u} [Field F₀] [CharZero F₀] {N : ℕ} (hN : 5 ≤ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [hα : Fact (NormCocycle (congElem F₀ N) α)]
    {b : Fin N → ℕ} (hb : Monotone b) (m : leviCongSub F₀ N b) :
    radCongSub F₀ N hb →* Multiplicative ℝ where
  toFun u :=
    let sm := modSec hN (α := α) m.1
    let su := upperSplit hN (α := α) (radToUpper hb u)
    let scu := upperSplit hN (α := α) ⟨m.1⁻¹ * u.1 * m.1, mem_upperCongSub.mpr
      (unipRad_upper hb (conj_levi_rad hb m u))⟩
    Multiplicative.ofAdd (sm⁻¹ * su * sm * scu⁻¹).fiber
  map_one' := by
    let sm := modSec hN (α := α) m.1
    have hsu : upperSplit hN (α := α) (radToUpper hb 1) = 1 := by
      rw [map_one, map_one]
    have hscu : upperSplit hN (α := α) ⟨m.1⁻¹ * (1 : radCongSub F₀ N hb).1 * m.1,
        mem_upperCongSub.mpr (unipRad_upper hb (conj_levi_rad hb m 1))⟩ = 1 := by
      have hone : (⟨m.1⁻¹ * (1 : radCongSub F₀ N hb).1 * m.1,
          mem_upperCongSub.mpr (unipRad_upper hb (conj_levi_rad hb m 1))⟩ :
            upperCongSub F₀ N) = 1 := by
        apply Subtype.ext
        change m.1⁻¹ * 1 * m.1 = 1
        group
      rw [hone, map_one]
    change Multiplicative.ofAdd (sm⁻¹ * _ * sm * _⁻¹).fiber = 1
    rw [hsu, hscu]
    have hcancel : sm⁻¹ * 1 * sm * (1 : CentralCover _ α)⁻¹ = 1 := by group
    rw [hcancel]
    rfl
  map_mul' u v := by
    let sm := modSec hN (α := α) m.1
    let φa : radCongSub F₀ N hb →* CentralCover (congElem F₀ N) α :=
      { toFun := fun x ↦ sm⁻¹ * upperSplit hN (radToUpper hb x) * sm
        map_one' := by
          rw [map_one, map_one]
          group
        map_mul' := fun x y ↦ by
          rw [map_mul, map_mul]
          group }
    let φb : radCongSub F₀ N hb →* CentralCover (congElem F₀ N) α :=
      { toFun := fun x ↦ upperSplit hN ⟨m.1⁻¹ * x.1 * m.1,
            mem_upperCongSub.mpr (unipRad_upper hb (conj_levi_rad hb m x))⟩
        map_one' := by
          have hone : (⟨m.1⁻¹ * (1 : radCongSub F₀ N hb).1 * m.1,
              mem_upperCongSub.mpr (unipRad_upper hb (conj_levi_rad hb m 1))⟩ :
                upperCongSub F₀ N) = 1 := by
            apply Subtype.ext
            change m.1⁻¹ * 1 * m.1 = 1
            group
          rw [hone, map_one]
        map_mul' := fun x y ↦ by
          have hmul : (⟨m.1⁻¹ * (x * y).1 * m.1,
              mem_upperCongSub.mpr (unipRad_upper hb (conj_levi_rad hb m (x * y)))⟩ :
                upperCongSub F₀ N) =
              ⟨m.1⁻¹ * x.1 * m.1,
                mem_upperCongSub.mpr (unipRad_upper hb (conj_levi_rad hb m x))⟩ *
              ⟨m.1⁻¹ * y.1 * m.1,
                mem_upperCongSub.mpr (unipRad_upper hb (conj_levi_rad hb m y))⟩ := by
            apply Subtype.ext
            change m.1⁻¹ * (x.1 * y.1) * m.1 = (m.1⁻¹ * x.1 * m.1) * (m.1⁻¹ * y.1 * m.1)
            group
          rw [hmul, map_mul] }
    have hbase_one : ∀ x : radCongSub F₀ N hb, (φa x * (φb x)⁻¹).base = 1 := fun x ↦ by
      change coverBase (α := α) (φa x * (φb x)⁻¹) = 1
      rw [map_mul, map_inv, coverBase_apply, coverBase_apply]
      dsimp [φa, φb]
      change sm.base⁻¹ * (upperSplit hN _).base * sm.base * ((upperSplit hN _).base)⁻¹ = 1
      rw [modSec_base, upperSplit_base, upperSplit_base]
      change m.1⁻¹ * x.1 * m.1 * (m.1⁻¹ * x.1 * m.1)⁻¹ = 1
      group
    have hprod : φa (u * v) * (φb (u * v))⁻¹ =
        (φa u * (φb u)⁻¹) * (φa v * (φb v)⁻¹) := by
      rw [φa.map_mul, φb.map_mul, mul_inv_rev]
      have hcomm : Commute (φa v * (φb v)⁻¹) (φb u) := comm_base_one (hbase_one v) (φb u)
      calc φa u * φa v * ((φb v)⁻¹ * (φb u)⁻¹)
          = (φa u * (φb u)⁻¹) * (φb u * (φa v * (φb v)⁻¹)) * (φb u)⁻¹ := by group
        _ = (φa u * (φb u)⁻¹) * ((φa v * (φb v)⁻¹) * φb u) * (φb u)⁻¹ := by
              rw [hcomm.symm.eq]
        _ = (φa u * (φb u)⁻¹) * (φa v * (φb v)⁻¹) := by group
    change Multiplicative.ofAdd (φa (u * v) * (φb (u * v))⁻¹).fiber =
      Multiplicative.ofAdd (φa u * (φb u)⁻¹).fiber * Multiplicative.ofAdd (φa v * (φb v)⁻¹).fiber
    rw [← ofAdd_add, hprod]
    congr 1
    change (φa u * (φb u)⁻¹).fiber + (φa v * (φb v)⁻¹).fiber +
        α ((φa u * (φb u)⁻¹).base, (φa v * (φb v)⁻¹).base) = _
    rw [hbase_one u, hbase_one v, hα.out.2, add_zero]

/-- Exact parabolic cocycle decomposition `modCocycle hN α (m₁ * u₁, m₂ * u₂) =
modCocycle hN α (m₁, m₂) + toAdd (conjDiscrep hN α hb m₂ u₁)`
(`\label{thm:gs-ucg-parabolic}`). -/
theorem modCocycle_parabolic {F₀ : Type u} [Field F₀] [CharZero F₀] {N : ℕ} (hN : 5 ≤ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [hα : Fact (NormCocycle (congElem F₀ N) α)]
    {b : Fin N → ℕ} (hb : Monotone b)
    (ma mb : leviCongSub F₀ N b) (ua ub : radCongSub F₀ N hb) :
    modCocycle hN α (ma.1 * ua.1, mb.1 * ub.1) =
      modCocycle hN α (ma.1, mb.1) + Multiplicative.toAdd (conjDiscrep hN α hb mb ua) := by
  let sma := modSec hN (α := α) ma.1
  let smb := modSec hN (α := α) mb.1
  let smab := modSec hN (α := α) (ma.1 * mb.1)
  let sua := upperSplit hN (α := α) (radToUpper hb ua)
  let sub := upperSplit hN (α := α) (radToUpper hb ub)
  let cua : radCongSub F₀ N hb := ⟨mb.1⁻¹ * ua.1 * mb.1, conj_levi_rad hb mb ua⟩
  let scua := upperSplit hN (α := α) (radToUpper hb cua)
  have hsa : modSec hN (α := α) (ma.1 * ua.1) = sma * sua :=
    modSec_mul hN ma.1 (radToUpper hb ua)
  have hsb : modSec hN (α := α) (mb.1 * ub.1) = smb * sub :=
    modSec_mul hN mb.1 (radToUpper hb ub)
  have hprod_eq : (ma.1 * ua.1) * (mb.1 * ub.1) =
      (ma.1 * mb.1) * (radToUpper hb (cua * ub)).1 := by
    change ma.1 * ua.1 * (mb.1 * ub.1) = ma.1 * mb.1 * ((mb.1⁻¹ * ua.1 * mb.1) * ub.1)
    group
  have hsab : modSec hN (α := α) ((ma.1 * ua.1) * (mb.1 * ub.1)) =
      smab * (scua * sub) := by
    rw [hprod_eq, modSec_mul hN (ma.1 * mb.1) (radToUpper hb (cua * ub)), map_mul, map_mul]
  let cM := sma * smb * smab⁻¹
  let cD := smb⁻¹ * sua * smb * scua⁻¹
  have hcD_one : cD.base = 1 := by
    change coverBase (α := α) (smb⁻¹ * sua * smb * scua⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    dsimp only [smb, sua, scua, cua]
    simp only [coverBase_apply, modSec_base, upperSplit_base]
    change mb.1⁻¹ * ua.1 * mb.1 * (mb.1⁻¹ * ua.1 * mb.1)⁻¹ = 1
    group
  have hcM_one : cM.base = 1 := by
    change coverBase (α := α) (sma * smb * smab⁻¹) = 1
    rw [map_mul, map_mul, map_inv]
    dsimp only [sma, smb, smab]
    simp only [coverBase_apply, modSec_base]
    group
  have hident : (sma * sua) * (smb * sub) * (smab * (scua * sub))⁻¹ = cM * cD := by
    have hcomm : Commute cD smab⁻¹ := comm_base_one hcD_one smab⁻¹
    calc (sma * sua) * (smb * sub) * (smab * (scua * sub))⁻¹
        = sma * smb * (cD * smab⁻¹) := by
            dsimp only [cD]
            group
      _ = sma * smb * (smab⁻¹ * cD) := by rw [hcomm.eq]
      _ = cM * cD := by
            dsimp only [cM]
            group
  dsimp [modCocycle]
  rw [hsa, hsb, hsab, hident]
  change cM.fiber + cD.fiber + α (cM.base, cD.base) = cM.fiber + _
  rw [hcM_one, hcD_one, hα.out.2, add_zero]
  rfl

/-- Elementary transvection in `radCongSub F₀ N hb` for `b i < b j`
(`\label{def:gs-ucg-parabolic}`). -/
@[expose]
def radTransvec {F₀ : Type u} [Field F₀] {N : ℕ} {b : Fin N → ℕ} (hb : Monotone b)
    {i j : Fin N} (hbij : b i < b j) (r : 𝓞 F₀) :
    radCongSub F₀ N hb :=
  ⟨congTransvec F₀ (ne_map_lt b hbij) r, ⟨fun k ↦ by
      rw [congTransvec_coe, Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq]
      by_cases hik : i = k
      · subst hik
        simp [(ne_map_lt b hbij).symm]
      · simp [hik],
    fun p q hqp hpq ↦ by
      rw [congTransvec_coe, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply_ne hpq, zero_add]
      by_cases hip : i = p
      · subst hip
        have hjq : j ≠ q := (ne_map_lt b (lt_of_le_of_lt hqp hbij)).symm
        simp [hjq]
      · simp [hip]⟩⟩

/-- Additive root-entry functional `𝓞 F₀ →+ ℝ` induced by `conjDiscrep` on an off-diagonal pair
`(i, j)` with `b i < b j` (`\label{def:gs-ucg-parabolic}`). -/
@[expose]
def conjRootHom {F₀ : Type u} [Field F₀] [CharZero F₀] {N : ℕ} (hN : 5 ≤ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)]
    {b : Fin N → ℕ} (hb : Monotone b) (m : leviCongSub F₀ N b)
    {i j : Fin N} (hbij : b i < b j) :
    𝓞 F₀ →+ ℝ where
  toFun r := Multiplicative.toAdd (conjDiscrep hN α hb m (radTransvec hb hbij r))
  map_zero' := by
    have hz : radTransvec (F₀ := F₀) hb hbij 0 = 1 := by
      apply Subtype.ext
      exact congTransvec_zero F₀ (ne_map_lt b hbij)
    rw [hz, map_one, toAdd_one]
  map_add' r s := by
    have hadd : radTransvec (F₀ := F₀) hb hbij (r + s) =
        radTransvec hb hbij r * radTransvec hb hbij s := by
      apply Subtype.ext
      exact (congTransvec_add F₀ (ne_map_lt b hbij) r s).symm
    rw [hadd, map_mul, toAdd_mul]

private theorem rootHom_zero {F₀ : Type u} [Field F₀] [CharZero F₀]
    {N : ℕ} (hN : 5 ≤ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)]
    {b : Fin N → ℕ} (hsb : StepBlocks b) (m : leviCongSub F₀ N b)
    {i j : Fin N} (hge : b i + 2 ≤ b j) (r : 𝓞 F₀) :
    conjRootHom hN α hsb.1 m (by omega : b i < b j) r = 0 := by
  obtain ⟨k, hbk⟩ := hsb.2 i j hge
  have hb_ik : b i < b k := by omega
  have hb_kj : b k < b j := by omega
  have hb_ij : b i < b j := by omega
  let x := radTransvec (F₀ := F₀) hsb.1 hb_ik 1
  let y := radTransvec (F₀ := F₀) hsb.1 hb_kj r
  have hcomm_xy : ⁅x, y⁆ = (radTransvec hsb.1 hb_ij r) ^ 3 := by
    apply Subtype.ext
    change ⁅congTransvec F₀ (ne_map_lt b hb_ik) 1, congTransvec F₀ (ne_map_lt b hb_kj) r⁆ =
      (congTransvec F₀ (ne_map_lt b hb_ij) r) ^ 3
    rw [congTransvec_chain F₀ (ne_map_lt b hb_ik) (ne_map_lt b hb_kj)
      (ne_map_lt b hb_ij), congTransvec_pow]
    congr 1
    push_cast
    ring
  let χ := conjDiscrep hN α hsb.1 m
  have hχ_comm : Multiplicative.toAdd (χ ⁅x, y⁆) = 0 := by
    have hcomm_one : χ ⁅x, y⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_def, mul_comm (χ x) (χ y)]
      group
    rw [hcomm_one, toAdd_one]
  rw [hcomm_xy, map_pow, toAdd_pow, nsmul_eq_mul] at hχ_comm
  exact (mul_eq_zero.mp hχ_comm).resolve_left (by norm_num)

private theorem adj_entry_mul {N : ℕ} {R : Type u} [CommRing R] {b : Fin N → ℕ}
    {A B : Matrix (Fin N) (Fin N) R} (hA : IsUnipRad b A) (hB : IsUnipRad b B)
    {i j : Fin N} (hadj : b j = b i + 1) :
    (A * B) i j = A i j + B i j := by
  have hij : i ≠ j := ne_map_lt b (by omega : b i < b j)
  rw [Matrix.mul_apply]
  have hsplit : (∑ k : Fin N, A i k * B k j) =
      A i i * B i j + (A i j * B j j +
        ∑ k ∈ (Finset.univ.erase i).erase j, A i k * B k j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    exact (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).symm
  rw [hsplit, hA.1 i, hB.1 j, one_mul, mul_one]
  have hrest : (∑ k ∈ (Finset.univ.erase i).erase j, A i k * B k j) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    by_cases hbk : b k ≤ b i
    · rw [hA.2 i k hbk hki.symm, zero_mul]
    · have hjk : b j ≤ b k := by omega
      rw [hB.2 k j hjk hkj, mul_zero]
  rw [hrest, add_zero, add_comm]

private theorem discrep_adj_zero {F₀ : Type u} [Field F₀] [CharZero F₀]
    {N : ℕ} (hN : 5 ≤ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)]
    {b : Fin N → ℕ} (hb : Monotone b)
    (hstep_b : ∀ i j : Fin N, b i + 2 ≤ b j → ∃ k : Fin N, b k = b i + 1)
    (m : leviCongSub F₀ N b) (w : radCongSub F₀ N hb)
    (hadj : ∀ i j : Fin N, b j = b i + 1 → w.1.1.1.1 i j = 0) :
    Multiplicative.toAdd (conjDiscrep hN α hb m w) = 0 := by
  have hcol : ∀ (k : ℕ) (hk : k ≤ N) (v : radCongSub F₀ N hb),
      v.1 ∈ colCongSub F₀ N k →
      (∀ i j : Fin N, b j ≤ b i + 1 → i ≠ j → v.1.1.1.1 i j = 0) →
      Multiplicative.toAdd (conjDiscrep hN α hb m v) = 0 := by
    intro k hk
    induction k with
    | zero =>
        intro v hvz _
        have hv_one : v = 1 := by
          apply Subtype.ext
          apply congElem_ext
          apply Matrix.ext
          intro i j
          change v.1.1.1.1 i j = (1 : Matrix (Fin N) (Fin N) (𝓞 F₀)) i j
          rcases lt_trichotomy i j with hij | rfl | hji
          · rw [hvz.2.2 i j hij (Nat.zero_le _), Matrix.one_apply_ne (ne_of_lt hij)]
          · rw [hvz.1 i, Matrix.one_apply_eq]
          · rw [hvz.2.1 i j hji, Matrix.one_apply_ne (ne_of_gt hji)]
        rw [hv_one, map_one, toAdd_one]
    | succ k ih =>
        intro v hvk hv_ge
        let fk : Fin k → radCongSub F₀ N hb := fun t ↦
          if hge : b ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩ + 2 ≤ b ⟨k, hk⟩ then
            radTransvec hb (by omega : b ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩ <
              b ⟨k, hk⟩)
              (threeQuot v.1 (fin_ne_val (ne_of_lt t.2) :
                (⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩ : Fin N) ≠ ⟨k, hk⟩))
          else 1
        let ck : radCongSub F₀ N hb := finProd k fk
        have hck_discrep : Multiplicative.toAdd (conjDiscrep hN α hb m ck) = 0 := by
          dsimp [ck]
          rw [finProd_add (conjDiscrep hN α hb m) k fk]
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          dsimp [fk]
          split_ifs with hge
          · exact rootHom_zero hN α ⟨hb, hstep_b⟩ m hge _
          · rw [map_one, toAdd_one]
        let kIdx : Fin N := ⟨k, hk⟩
        let colIdx : Fin k → Fin N := fun t ↦ ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩
        have hck_mat : ck.1.1.1.1 =
            1 + ∑ t : Fin k, Matrix.single (colIdx t) kIdx (v.1.1.1.1 (colIdx t) kIdx) := by
          have hstep : ∀ (s : ℕ) (hs : s ≤ k),
              (finProd s fun t : Fin s ↦ (fk ⟨t.1, lt_of_lt_of_le t.2 hs⟩).1).1.1.1 =
                1 + ∑ t : Fin s,
                  Matrix.single (colIdx ⟨t.1, lt_of_lt_of_le t.2 hs⟩) kIdx
                    (v.1.1.1.1 (colIdx ⟨t.1, lt_of_lt_of_le t.2 hs⟩) kIdx) := by
            intro s hs
            induction s with
            | zero => simp [finProd_zero]
            | succ s ihs =>
                let fs : Fin (s + 1) → congElem F₀ N :=
                  fun t ↦ (fk ⟨t.1, lt_of_lt_of_le t.2 hs⟩).1
                change (finProd (s + 1) fs).1.1.1 = _
                rw [finProd_succ]
                change (finProd s (fs ∘ Fin.castSucc)).1.1.1 * (fs (Fin.last s)).1.1.1 = _
                have hfs_eq : (fs ∘ Fin.castSucc) =
                    fun t : Fin s ↦ (fk ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hs)⟩).1 := rfl
                have hfk_mat : (fs (Fin.last s)).1.1.1 =
                    1 + Matrix.single (colIdx ⟨s, hs⟩) kIdx (v.1.1.1.1 (colIdx ⟨s, hs⟩) kIdx) := by
                  dsimp [fs, fk]
                  split_ifs with hge
                  · change (congTransvec F₀ _ _).1.1.1 = _
                    rw [congTransvec_coe, Matrix.transvection, mul_threeQuot]
                  · dsimp only [colIdx, kIdx]
                    have hvz :
                        v.1.1.1.1 ⟨s, lt_of_lt_of_le hs (Nat.le_of_succ_le hk)⟩ ⟨k, hk⟩ = 0 :=
                      hv_ge ⟨s, lt_of_lt_of_le hs (Nat.le_of_succ_le hk)⟩ ⟨k, hk⟩ (by omega)
                        (fin_ne_val (ne_of_lt hs))
                    rw [hvz]
                    simp
                rw [hfs_eq, ihs (Nat.le_of_succ_le hs), hfk_mat, mul_add, mul_one, add_mul,
                  one_mul, Finset.sum_mul]
                have hzero : (∑ t : Fin s,
                    Matrix.single (colIdx ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hs)⟩) kIdx
                      (v.1.1.1.1 (colIdx ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hs)⟩) kIdx) *
                    Matrix.single (colIdx ⟨s, hs⟩) kIdx
                      (v.1.1.1.1 (colIdx ⟨s, hs⟩) kIdx)) = 0 :=
                  Finset.sum_eq_zero fun t _ ↦
                    single_mul_ne (fin_ne_val (ne_of_gt (show s < k from hs))) _ _
                rw [hzero, add_zero, Fin.sum_univ_castSucc]
                simp [add_assoc]
          have hsub_map : ck.1 = finProd k (fun t ↦ (fk t).1) :=
            finProd_map (radCongSub F₀ N hb).subtype k fk
          change ck.1.1.1.1 = _
          rw [hsub_map]
          exact hstep k le_rfl
        have hck_inv_mat : (ck⁻¹).1.1.1.1 =
            1 + ∑ t : Fin k, Matrix.single (colIdx t) kIdx (-v.1.1.1.1 (colIdx t) kIdx) := by
          let invCand :=
            1 + ∑ t : Fin k, Matrix.single (colIdx t) kIdx (-v.1.1.1.1 (colIdx t) kIdx)
          have hmul_id : invCand * ck.1.1.1.1 = 1 := by
            dsimp [invCand]
            rw [hck_mat, mul_add, mul_one, add_mul, one_mul, Finset.sum_mul]
            have hz : (∑ x : Fin k,
                Matrix.single (colIdx x) kIdx (-v.1.1.1.1 (colIdx x) kIdx) *
                ∑ y : Fin k, Matrix.single (colIdx y) kIdx (v.1.1.1.1 (colIdx y) kIdx)) = 0 := by
              refine Finset.sum_eq_zero fun x _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_eq_zero fun y _ ↦
                single_mul_ne (fin_ne_val (ne_of_gt y.2)) _ _
            rw [hz, add_zero, add_assoc, ← Finset.sum_add_distrib]
            have hsum_neg : (∑ x : Fin k,
                (Matrix.single (colIdx x) kIdx (-v.1.1.1.1 (colIdx x) kIdx) +
                Matrix.single (colIdx x) kIdx (v.1.1.1.1 (colIdx x) kIdx))) = 0 := by
              refine Finset.sum_eq_zero fun x _ ↦ ?_
              apply Matrix.ext
              intro a b
              by_cases ha : colIdx x = a
              · by_cases hb_eq : kIdx = b
                · simp [ha, hb_eq]
                · simp [ha, hb_eq]
              · simp [ha]
            rw [hsum_neg, add_zero]
          have hck_id : ck.1.1.1.1 * (ck⁻¹).1.1.1.1 = 1 :=
            congrArg (fun g : radCongSub F₀ N hb ↦ g.1.1.1.1) (mul_inv_cancel ck)
          calc
            (ck⁻¹).1.1.1.1 = (invCand * ck.1.1.1.1) * (ck⁻¹).1.1.1.1 := by
              rw [hmul_id, Matrix.one_mul]
            _ = invCand * (ck.1.1.1.1 * (ck⁻¹).1.1.1.1) := by
              rw [Matrix.mul_assoc]
            _ = invCand := by
              rw [hck_id, Matrix.mul_one]
        let tail : radCongSub F₀ N hb := ck⁻¹ * v
        have htail_col : tail.1 ∈ colCongSub F₀ N k := by
          have hck_col : ck.1 ∈ colCongSub F₀ N (k + 1) := by
            rw [mem_colCongSub, hck_mat]
            refine ⟨fun i ↦ ?_, fun i j hji ↦ ?_, fun i j hij hkj ↦ ?_⟩
            · rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.sum_apply]
              suffices hz : (∑ t : Fin k,
                  Matrix.single (colIdx t) kIdx (v.1.1.1.1 (colIdx t) kIdx) i i) = 0 by
                rw [hz, add_zero]
              refine Finset.sum_eq_zero fun t _ ↦ ?_
              by_cases hti : colIdx t = i
              · subst hti
                have hne : kIdx ≠ colIdx t := fin_ne_val (ne_of_gt t.2)
                simp [hne]
              · simp [hti]
            · rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hji), zero_add, Matrix.sum_apply]
              refine Finset.sum_eq_zero fun t _ ↦ ?_
              by_cases hti : colIdx t = i
              · subst hti
                have hlt : j.1 < t.1 := hji
                have hne : kIdx ≠ j := fin_ne_val (ne_of_gt (lt_trans hlt t.2))
                simp [hne]
              · simp [hti]
            · rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hij), zero_add, Matrix.sum_apply]
              refine Finset.sum_eq_zero fun t _ ↦ ?_
              have hne : kIdx ≠ j := fin_ne_val (ne_of_lt hkj)
              by_cases hti : colIdx t = i
              · simp [hti, hne]
              · simp [hti]
          have hsucc : tail.1 ∈ colCongSub F₀ N (k + 1) :=
            (colCongSub F₀ N (k + 1)).mul_mem ((colCongSub F₀ N (k + 1)).inv_mem hck_col) hvk
          rw [mem_colCongSub] at hsucc ⊢
          refine ⟨hsucc.1, hsucc.2.1, fun i j hij hkj ↦ ?_⟩
          by_cases hjk : j.1 = k
          · have hj_eq : j = kIdx := Fin.ext hjk
            subst hj_eq
            have hi_lt : i.1 < k := hij
            let ti : Fin k := ⟨i.1, hi_lt⟩
            have htv : tail.1.1.1.1 = (ck⁻¹).1.1.1.1 * v.1.1.1.1 := rfl
            change tail.1.1.1.1 i kIdx = 0
            rw [htv, hck_inv_mat, add_mul, one_mul, Finset.sum_mul, Matrix.add_apply,
              Matrix.sum_apply]
            have hsum : (∑ t : Fin k,
                (Matrix.single (colIdx t) kIdx (-v.1.1.1.1 (colIdx t) kIdx) *
                  v.1.1.1.1) i kIdx) = -v.1.1.1.1 i kIdx := by
              rw [Finset.sum_eq_single ti]
              · rw [Matrix.mul_apply, Finset.sum_eq_single kIdx]
                · have hi_fin : colIdx ti = i := Fin.ext rfl
                  simp [hi_fin, hvk.1 kIdx]
                · intro l _ hlk
                  have hi_fin : colIdx ti = i := Fin.ext rfl
                  simp [hi_fin, hlk.symm]
                · intro hku
                  exact False.elim (hku (Finset.mem_univ _))
              · intro s _ hsti
                rw [Matrix.mul_apply]
                refine Finset.sum_eq_zero fun l _ ↦ ?_
                have hs_ne : colIdx s ≠ i :=
                  fun heq ↦ hsti (Fin.ext (congrArg (Fin.val (n := N)) heq))
                simp [hs_ne]
              · intro hti
                exact False.elim (hti (Finset.mem_univ ti))
            rw [hsum, add_neg_cancel]
          · exact hsucc.2.2 i j hij (by omega)
        have htail_ge : ∀ i j : Fin N, b j ≤ b i + 1 → i ≠ j → tail.1.1.1.1 i j = 0 := by
          intro i j hle hij
          by_cases hjk : j = kIdx
          · subst hjk
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · exact htail_col.2.2 i kIdx hlt le_rfl
            · exact htail_col.2.1 i kIdx hgt
          · have htv : tail.1.1.1.1 = (ck⁻¹).1.1.1.1 * v.1.1.1.1 := rfl
            change tail.1.1.1.1 i j = 0
            rw [htv, hck_inv_mat, add_mul, one_mul, Finset.sum_mul, Matrix.add_apply,
              hv_ge i j hle hij, zero_add, Matrix.sum_apply]
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun l _ ↦ ?_
            by_cases hlk : l = kIdx
            · subst hlk
              rcases lt_or_gt_of_ne (Ne.symm hjk) with hlt_kj | hgt_kj
              · have hkj_le : k + 1 ≤ j.1 := hlt_kj
                rw [hvk.2.2 kIdx j hlt_kj hkj_le, mul_zero]
              · rw [hvk.2.1 kIdx j hgt_kj, mul_zero]
            · by_cases hti : colIdx t = i
              · simp [hti, Ne.symm hlk]
              · simp [hti]
        have hv_eq : v = ck * tail := by
          dsimp [tail]
          group
        rw [hv_eq, map_mul, toAdd_mul, hck_discrep, zero_add]
        exact ih (Nat.le_of_succ_le hk) tail htail_col htail_ge
  refine hcol N le_rfl w (mem_upperCongSub.mpr (unipRad_upper hb w.2)) fun i j hle hij ↦ ?_
  by_cases hle_base : b j ≤ b i
  · exact w.2.2 i j hle_base hij
  · exact hadj i j (by omega)

/-- Adjacent-block decomposition of `conjDiscrep`: under `StepBlocks b`, `conjDiscrep` vanishes on
all block pairs with `b i + 2 ≤ b j` and equals the sum over `b j = b i + 1` of `conjRootHom`
evaluated at `threeQuot u.1` (`\label{thm:gs-ucg-adj-sum}`). -/
theorem conjDiscrep_sum {F₀ : Type u} [Field F₀] [CharZero F₀] {N : ℕ} (hN : 5 ≤ N)
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [Fact (NormCocycle (congElem F₀ N) α)]
    {b : Fin N → ℕ} {hb : Monotone b}
    (hstep_b : ∀ i j : Fin N, b i + 2 ≤ b j → ∃ k : Fin N, b k = b i + 1)
    (m : leviCongSub F₀ N b) (u : radCongSub F₀ N hb) :
    Multiplicative.toAdd (conjDiscrep hN α hb m u) =
      ∑ i : Fin N, ∑ j : Fin N,
        if hadj : b j = b i + 1 then
          conjRootHom hN α hb m (by omega : b i < b j)
            (threeQuot u.1 (ne_map_lt b (by omega : b i < b j)))
        else 0 := by
  let term : Fin N → Fin N → radCongSub F₀ N hb := fun i j ↦
    if hadj : b j = b i + 1 then
      radTransvec hb (by omega : b i < b j)
        (threeQuot u.1 (ne_map_lt b (by omega : b i < b j)))
    else 1
  let uAdj : radCongSub F₀ N hb := finProd N fun i ↦ finProd N fun j ↦ term i j
  have hadj_hom : ∀ (p q : Fin N) (hpq : b q = b p + 1),
      ∃ e : radCongSub F₀ N hb →* Multiplicative (𝓞 F₀),
        ∀ x : radCongSub F₀ N hb, Multiplicative.toAdd (e x) = x.1.1.1.1 p q := fun p q hpq ↦
    ⟨{ toFun := fun x ↦ Multiplicative.ofAdd (x.1.1.1.1 p q)
       map_one' := by
         change Multiplicative.ofAdd ((1 : Matrix (Fin N) (Fin N) (𝓞 F₀)) p q) = 1
         rw [Matrix.one_apply_ne (ne_map_lt b (by omega : b p < b q)), ofAdd_zero]
       map_mul' := fun x y ↦ by
         have hxy : (x * y).1.1.1.1 = x.1.1.1.1 * y.1.1.1.1 := rfl
         change Multiplicative.ofAdd ((x * y).1.1.1.1 p q) = _
         rw [hxy, adj_entry_mul x.2 y.2 hpq, ofAdd_add] }, fun _ ↦ rfl⟩
  have huAdj_entry : ∀ (p q : Fin N) (hpq : b q = b p + 1),
      uAdj.1.1.1.1 p q = u.1.1.1.1 p q := by
    intro p q hpq
    obtain ⟨e, he⟩ := hadj_hom p q hpq
    have hpq_ne : p ≠ q := ne_map_lt b (by omega : b p < b q)
    rw [← he uAdj, finProd_add e N]
    rw [Finset.sum_eq_single p]
    · rw [finProd_add e N, Finset.sum_eq_single q]
      · rw [he (term p q)]
        dsimp [term]
        simp only [hpq, ↓reduceDIte]
        change (congTransvec F₀ _ _).1.1.1 p q = u.1.1.1.1 p q
        rw [congTransvec_coe, Matrix.transvection, Matrix.add_apply,
          Matrix.one_apply_ne hpq_ne, zero_add, Matrix.single_apply_same, mul_threeQuot]
      · intro j _ hjq
        rw [he (term p j)]
        dsimp [term]
        split_ifs with hadj_pj
        · change (congTransvec F₀ _ _).1.1.1 p q = 0
          rw [congTransvec_coe, Matrix.transvection, Matrix.add_apply,
            Matrix.one_apply_ne hpq_ne, zero_add]
          simp [hjq]
        · exact Matrix.one_apply_ne hpq_ne
      · intro hq
        exact False.elim (hq (Finset.mem_univ q))
    · intro i _ hip
      rw [finProd_add e N]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [he (term i j)]
      dsimp [term]
      split_ifs with hadj_ij
      · change (congTransvec F₀ _ _).1.1.1 p q = 0
        rw [congTransvec_coe, Matrix.transvection, Matrix.add_apply,
          Matrix.one_apply_ne hpq_ne, zero_add]
        simp [hip]
      · exact Matrix.one_apply_ne hpq_ne
    · intro hp
      exact False.elim (hp (Finset.mem_univ p))
  let w : radCongSub F₀ N hb := uAdj⁻¹ * u
  have hw_adj : ∀ p q : Fin N, b q = b p + 1 → w.1.1.1.1 p q = 0 := by
    intro p q hpq
    obtain ⟨e, he⟩ := hadj_hom p q hpq
    rw [← he w]
    change Multiplicative.toAdd (e (uAdj⁻¹ * u)) = 0
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv, he uAdj, he u, huAdj_entry p q hpq,
      neg_add_cancel]
  have hw_zero := discrep_adj_zero hN α hb hstep_b m w hw_adj
  have hu_eq : u = uAdj * w := by
    dsimp [w]
    group
  conv_lhs => rw [hu_eq, map_mul, toAdd_mul, hw_zero, add_zero]
  let ψ := conjDiscrep hN α hb m
  dsimp [uAdj]
  rw [finProd_add ψ N]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finProd_add ψ N]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [term]
  split_ifs with hadj
  · rfl
  · rw [map_one, toAdd_one]

/-! ### 3. Concrete Rational Ground Witness (`F₀ = ℚ`, `N = 5`, `α = 0`) -/

/-- Ground witness exercising `modSec`, `modCocycle`, `StepBlocks`, `IsLeviBlock`, `leviCongSub`,
`IsUnipRad`, `radCongSub`, `radToUpper`, `radTransvec`, `conjDiscrep`, and `conjRootHom` over `ℚ`
at rank `5` (`\label{prop:gs-ucg-ground}`). -/
theorem ground_unip_growth :
    let hinst : Fact (NormCocycle (congElem ℚ 5) 0) := ⟨⟨fun _ _ _ ↦ by simp, rfl⟩⟩
    let hlt : (Fin.val (0 : Fin 5)) < Fin.val (1 : Fin 5) := Nat.zero_lt_one
    (@modSec ℚ _ _ 5 le_rfl 0 hinst 1).base = 1 ∧
      Cohomologous (congElem ℚ 5) 0 (@modCocycle ℚ _ _ 5 le_rfl 0 hinst) ∧
      StepBlocks (Fin.val : Fin 5 → ℕ) ∧
      (1 : congElem ℚ 5) ∈ leviCongSub ℚ 5 Fin.val ∧
      (1 : congElem ℚ 5) ∈ radCongSub ℚ 5 (stepBlocks_id 5).1 ∧
      radToUpper (F₀ := ℚ) (N := 5) (stepBlocks_id 5).1 1 = 1 ∧
      radTransvec (F₀ := ℚ) (N := 5) (stepBlocks_id 5).1 hlt 0 = 1 ∧
      Multiplicative.toAdd (@conjDiscrep ℚ _ _ 5 le_rfl 0 hinst _ (stepBlocks_id 5).1 1 1) = 0 ∧
      @conjRootHom ℚ _ _ 5 le_rfl 0 hinst _ (stepBlocks_id 5).1 1 0 1 hlt 0 = 0 := by
  let hinst : Fact (NormCocycle (congElem ℚ 5) 0) := ⟨⟨fun _ _ _ ↦ by simp, rfl⟩⟩
  let hlt : (Fin.val (0 : Fin 5)) < Fin.val (1 : Fin 5) := Nat.zero_lt_one
  refine ⟨@modSec_base ℚ _ _ 5 le_rfl 0 hinst 1,
    (@modCocycle_cohom ℚ _ _ 5 le_rfl 0 hinst).1,
    stepBlocks_id 5,
    (leviCongSub ℚ 5 Fin.val).one_mem,
    (radCongSub ℚ 5 (stepBlocks_id 5).1).one_mem,
    rfl, ?_,
    by rw [map_one, toAdd_one],
    map_zero _⟩
  apply Subtype.ext
  exact congTransvec_zero ℚ (ne_map_lt Fin.val hlt)

end PaperLib.Algebra.KTheory.GarlandSiegel.UnipotentCocycleGrowth

end
