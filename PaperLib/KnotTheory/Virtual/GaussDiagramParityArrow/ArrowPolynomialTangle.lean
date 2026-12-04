module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.PNat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.PNat.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arrow Polynomial State Sum and Finite-Boundary Tangle Contraction

This module defines the algebraic ring `ArrowPolyRing`, the bipartite state-sum evaluator
`loopTerm`, and the finite-boundary tangle contraction and gluing theorem `loopTerm_glue` used to
prove Reidemeister invariance of the Dye--Kauffman--Miyazawa arrow polynomial.

## Main declarations

* `KnotTheory.Virtual.ArrowPolyRing`,
  `KnotTheory.Virtual.arrowA`,
  `KnotTheory.Virtual.arrowLoopVal`,
  `KnotTheory.Virtual.arrowVar`,
  `KnotTheory.Virtual.negThreePow`.
* `KnotTheory.Virtual.permOrbit`,
  `KnotTheory.Virtual.compSet`,
  `KnotTheory.Virtual.loopComps`,
  `KnotTheory.Virtual.loopCuspAbs`,
  `KnotTheory.Virtual.loopTerm`.
* `KnotTheory.Virtual.retStep`,
  `KnotTheory.Virtual.retTime`,
  `KnotTheory.Virtual.retBdryFun`,
  `KnotTheory.Virtual.retBdry`,
  `KnotTheory.Virtual.bdryWeight`,
  `KnotTheory.Virtual.intComps`,
  `KnotTheory.Virtual.closedPart`,
  `KnotTheory.Virtual.glueBeta`,
  `KnotTheory.Virtual.loopTerm_of_segment_quotient`,
  `KnotTheory.Virtual.loopTerm_glue`.

## Formalization notes

None.
-/

public section

namespace KnotTheory.Virtual

open KnotTheory

/-- The polynomial ring `(ℤ[A, A⁻¹])[K₁, K₂, ...]` of the Dye--Kauffman--Miyazawa arrow
polynomial. -/
abbrev ArrowPolyRing : Type := MvPolynomial ℕ+ (LaurentPolynomial ℤ)

/-- The Kauffman bracket indeterminate `A = T¹ ∈ ℤ[A, A⁻¹]`. -/
noncomputable def arrowA : LaurentPolynomial ℤ := LaurentPolynomial.T 1

/-- Definitional formula for `arrowA`. -/
lemma arrowA_def : arrowA = LaurentPolynomial.T 1 := by rfl

/-- The loop value `d = -(A² + A⁻²)` in `ℤ[A, A⁻¹]`. -/
noncomputable def arrowLoopVal : LaurentPolynomial ℤ :=
  -(LaurentPolynomial.T 2 + LaurentPolynomial.T (-2))

/-- Definitional formula for `arrowLoopVal`. -/
lemma arrowLoopVal_def :
    arrowLoopVal = -(LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) := by rfl

/-- The writhe normalization `(-A³)^{-w}` in `ℤ[A, A⁻¹]`. -/
noncomputable def negThreePow (w : ℤ) : LaurentPolynomial ℤ :=
  (if Even w then (1 : ℤ) else -1) • LaurentPolynomial.T (-3 * w)

/-- Definitional formula for `negThreePow`. -/
lemma negThreePow_def (w : ℤ) :
    negThreePow w = (if Even w then (1 : ℤ) else -1) • LaurentPolynomial.T (-3 * w) := by rfl

/-- Normalization at zero writhe: `(-A³)⁰ = 1`. -/
@[simp]
lemma negThreePow_zero : negThreePow 0 = 1 := by
  simp [negThreePow_def, LaurentPolynomial.T_zero]

/-- Multiplicativity of `negThreePow` under addition of writhe exponents. -/
lemma negThreePow_add (w₁ w₂ : ℤ) :
    negThreePow (w₁ + w₂) = negThreePow w₁ * negThreePow w₂ := by
  rw [negThreePow_def, negThreePow_def, negThreePow_def]
  have hmul : -3 * (w₁ + w₂) = (-3 * w₁) + (-3 * w₂) := by ring
  rw [hmul, LaurentPolynomial.T_add, smul_mul_smul_comm]
  congr 1
  by_cases h₁ : Even w₁ <;> by_cases h₂ : Even w₂ <;> simp [Int.even_add, h₁, h₂]

/-- Variable `K_k` for `k ≥ 1`, and `1` when `k = 0`. -/
noncomputable def arrowVar (k : ℕ) : ArrowPolyRing :=
  if hk : 0 < k then MvPolynomial.X ⟨k, hk⟩ else 1

/-- `arrowVar 0 = 1`. -/
@[simp]
lemma arrowVar_zero : arrowVar 0 = 1 := by
  simp [arrowVar]

/-- For `0 < k`, `arrowVar k` equals the `k`-th variable generator `MvPolynomial.X ⟨k, hk⟩`. -/
lemma arrowVar_of_pos {k : ℕ} (hk : 0 < k) : arrowVar k = MvPolynomial.X ⟨k, hk⟩ := by
  simp [arrowVar, hk]

/-! ### Bipartite Involutions, Loop Components, and Tangle Contraction -/

section Bipartite

private lemma perm_pow_period {V : Type*} [Fintype V] (φ : Equiv.Perm V) (v : V) :
    ∃ p ≥ 1, p ≤ Fintype.card V ∧ ∀ q : ℕ, (φ ^ (p * q)) v = v := by
  have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
  obtain ⟨i, j, hij, hEq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card V + 1) ↦ (φ ^ (k : ℕ)) v) hlt
  have hper_of : ∀ {a b : ℕ}, a < b → (φ ^ a) v = (φ ^ b) v → (φ ^ (b - a)) v = v := by
    intro a b hab h
    exact (φ ^ a).injective <| by
      rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, Nat.sub_add_cancel hab.le, h]
  have ⟨p, hp1, hp2, hper⟩ : ∃ p ≥ 1, p ≤ Fintype.card V ∧ (φ ^ p) v = v := by
    rcases lt_trichotomy i j with hlt_ij | rfl | hgt_ij
    · exact ⟨j.1 - i.1, Nat.sub_pos_of_lt hlt_ij, by omega, hper_of hlt_ij hEq⟩
    · exact (hij rfl).elim
    · exact ⟨i.1 - j.1, Nat.sub_pos_of_lt hgt_ij, by omega, hper_of hgt_ij hEq.symm⟩
  refine ⟨p, hp1, hp2, fun q ↦ ?_⟩
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hper]

/-- Forward orbit of `v` under `φ : Equiv.Perm V` computed as `(φ ^ n) v` for `n < |V|`. -/
def permOrbit {V : Type*} [Fintype V] [DecidableEq V]
    (φ : Equiv.Perm V) (v : V) : Finset V :=
  (Finset.range (Fintype.card V)).image fun n ↦ (φ ^ n) v

/-- Definitional formula for `permOrbit`. -/
lemma permOrbit_def {V : Type*} [Fintype V] [DecidableEq V]
    (φ : Equiv.Perm V) (v : V) :
    permOrbit φ v = (Finset.range (Fintype.card V)).image fun n ↦ (φ ^ n) v := by rfl

/-- `v` belongs to its own permutation orbit `permOrbit φ v`. -/
lemma mem_permOrbit_self {V : Type*} [Fintype V] [DecidableEq V]
    (φ : Equiv.Perm V) (v : V) : v ∈ permOrbit φ v := by
  have _ : Nonempty V := ⟨v⟩
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr Fintype.card_pos, by simp⟩

/-- Every iterate `(φ ^ m) v` lies in `permOrbit φ v`. -/
lemma mem_permOrbit_pow {V : Type*} [Fintype V] [DecidableEq V]
    (φ : Equiv.Perm V) (v : V) (m : ℕ) : (φ ^ m) v ∈ permOrbit φ v := by
  rcases perm_pow_period φ v with ⟨p, hp, hle, hpow⟩
  have hmod : (φ ^ m) v = (φ ^ (m % p)) v := by
    conv_lhs => rw [← Nat.div_add_mod m p, add_comm, pow_add, Equiv.Perm.mul_apply, hpow]
  rw [hmod]
  exact Finset.mem_image.mpr
    ⟨m % p, Finset.mem_range.mpr (lt_of_lt_of_le (Nat.mod_lt m hp) hle), rfl⟩

/-- Characterization of `permOrbit φ v` as the set of all `(φ ^ n) v`. -/
lemma mem_permOrbit_iff {V : Type*} [Fintype V] [DecidableEq V]
    {φ : Equiv.Perm V} {u v : V} : u ∈ permOrbit φ v ↔ ∃ n : ℕ, (φ ^ n) v = u :=
  ⟨fun h ↦ let ⟨n, _, hn⟩ := Finset.mem_image.mp h; ⟨n, hn⟩,
    fun ⟨n, hn⟩ ↦ hn ▸ mem_permOrbit_pow φ v n⟩

private lemma permOrbit_apply {V : Type*} [Fintype V] [DecidableEq V]
    {φ : Equiv.Perm V} {u v : V} (h : u ∈ permOrbit φ v) : φ u ∈ permOrbit φ v := by
  rcases mem_permOrbit_iff.mp h with ⟨n, rfl⟩
  exact mem_permOrbit_iff.mpr ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩

private lemma mem_permOrbit_symm {V : Type*} [Fintype V] [DecidableEq V]
    {φ : Equiv.Perm V} {u v : V} (h : u ∈ permOrbit φ v) : v ∈ permOrbit φ u := by
  rcases perm_pow_period φ v with ⟨p, _, _, hpow⟩
  rcases Finset.mem_image.mp h with ⟨n, hn, rfl⟩
  have hn_lt : n < Fintype.card V := Finset.mem_range.mp hn
  have hmul : n ≤ p * Fintype.card V := by nlinarith
  refine mem_permOrbit_iff.mpr ⟨p * Fintype.card V - n, ?_⟩
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hmul, hpow]

/-- Elements in the same `permOrbit` generate the same orbit set. -/
lemma permOrbit_eq_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {φ : Equiv.Perm V} {u v : V} (h : u ∈ permOrbit φ v) :
    permOrbit φ u = permOrbit φ v := by
  ext x; constructor <;> intro hx
  · rcases mem_permOrbit_iff.mp hx with ⟨m, rfl⟩
    rcases mem_permOrbit_iff.mp h with ⟨n, rfl⟩
    exact mem_permOrbit_iff.mpr ⟨m + n, by rw [pow_add, Equiv.Perm.mul_apply]⟩
  · rcases mem_permOrbit_iff.mp hx with ⟨m, rfl⟩
    rcases mem_permOrbit_iff.mp (mem_permOrbit_symm h) with ⟨n, rfl⟩
    exact mem_permOrbit_iff.mpr ⟨m + n, by rw [pow_add, Equiv.Perm.mul_apply]⟩

private lemma permOrbit_inv {V : Type*} [Fintype V] [DecidableEq V]
    (φ : Equiv.Perm V) (v : V) : permOrbit φ⁻¹ v = permOrbit φ v := by
  have hc₁ : ∀ n : ℕ, (φ ^ n) ((φ⁻¹ ^ n) v) = v := fun n ↦ by
    rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
  have hc₂ : ∀ n : ℕ, (φ⁻¹ ^ n) ((φ ^ n) v) = v := fun n ↦ by
    rw [← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel, Equiv.Perm.coe_one, id_eq]
  ext u; constructor <;> intro hu <;> rcases mem_permOrbit_iff.mp hu with ⟨n, hn⟩
  · exact mem_permOrbit_symm (mem_permOrbit_iff.mpr ⟨n, hn ▸ hc₁ n⟩)
  · exact mem_permOrbit_symm (mem_permOrbit_iff.mpr ⟨n, hn ▸ hc₂ n⟩)

private lemma permOrbit_congr {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (e : V₁ ≃ V₂) {φ₁ : Equiv.Perm V₁} {φ₂ : Equiv.Perm V₂}
    (hconj : ∀ v, e (φ₁ v) = φ₂ (e v)) (v : V₁) :
    permOrbit φ₂ (e v) = (permOrbit φ₁ v).image e := by
  have hpow : ∀ n : ℕ, e ((φ₁ ^ n) v) = (φ₂ ^ n) (e v) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hconj, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
  ext y; constructor <;> intro hy
  · rcases mem_permOrbit_iff.mp hy with ⟨n, rfl⟩
    rw [← hpow n]; exact Finset.mem_image_of_mem e (mem_permOrbit_pow φ₁ v n)
  · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases mem_permOrbit_iff.mp hx with ⟨n, rfl⟩
    rw [hpow n]; exact mem_permOrbit_pow φ₂ (e v) n

private lemma permOrbit_conj_involution {V : Type*} [Fintype V] [DecidableEq V]
    {α β : Equiv.Perm V} (hα : ∀ v, α (α v) = v) (hβ : ∀ v, β (β v) = v) (v : V) :
    permOrbit (α * β) (β v) = (permOrbit (α * β) v).image β := by
  have hconj : ∀ x, β ((α * β)⁻¹ x) = (α * β) (β x) := by
    intro x
    have hinv : (α * β)⁻¹ x = β (α x) := (α * β).injective <| by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
      exact (by rw [Equiv.Perm.mul_apply, hβ, hα] : x = (α * β) (β (α x)))
    rw [hinv, hβ, Equiv.Perm.mul_apply, hβ]
  rw [permOrbit_congr β hconj v, permOrbit_inv]

/-- Connected component of `v` under the involutions `α` and `β`. -/
def compSet {V : Type*} [Fintype V] [DecidableEq V]
    (α β : Equiv.Perm V) (v : V) : Finset V :=
  permOrbit (α * β) v ∪ (permOrbit (α * β) v).image β

/-- Definitional formula for `compSet`. -/
lemma compSet_def {V : Type*} [Fintype V] [DecidableEq V]
    (α β : Equiv.Perm V) (v : V) :
    compSet α β v = permOrbit (α * β) v ∪ (permOrbit (α * β) v).image β := by rfl

/-- `v` belongs to its own component `compSet α β v`. -/
lemma mem_compSet_self {V : Type*} [Fintype V] [DecidableEq V]
    (α β : Equiv.Perm V) (v : V) : v ∈ compSet α β v :=
  Finset.mem_union_left _ (mem_permOrbit_self (α * β) v)

/-- Applying `β` preserves `compSet α β v` for involutions `α, β`. -/
lemma compSet_beta {V : Type*} [Fintype V] [DecidableEq V]
    {α β : Equiv.Perm V} (hα : ∀ v, α (α v) = v) (hβ : ∀ v, β (β v) = v) (v : V) :
    compSet α β (β v) = compSet α β v := by
  unfold compSet
  rw [permOrbit_conj_involution hα hβ v, Finset.image_image]
  have hid : (permOrbit (α * β) v).image (β ∘ β) = permOrbit (α * β) v := by
    ext x; simp [hβ]
  rw [hid, Finset.union_comm]

/-- Membership in `compSet α β v` decomposes into the `(α * β)`-orbits of `v` and `β v`. -/
lemma mem_compSet_iff {V : Type*} [Fintype V] [DecidableEq V]
    {α β : Equiv.Perm V} (hα : ∀ v, α (α v) = v) (hβ : ∀ v, β (β v) = v) (u v : V) :
    u ∈ compSet α β v ↔ u ∈ permOrbit (α * β) v ∨ u ∈ permOrbit (α * β) (β v) := by
  unfold compSet
  rw [Finset.mem_union, permOrbit_conj_involution hα hβ v]

/-- Elements in the same `compSet` generate the same connected component. -/
lemma compSet_eq_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {α β : Equiv.Perm V} (hα : ∀ v, α (α v) = v) (hβ : ∀ v, β (β v) = v) {u v : V}
    (h : u ∈ compSet α β v) : compSet α β u = compSet α β v := by
  rcases (mem_compSet_iff hα hβ u v).mp h with hu | hu
  · unfold compSet; rw [permOrbit_eq_of_mem hu]
  · rw [← compSet_beta hα hβ v]; unfold compSet; rw [permOrbit_eq_of_mem hu]

private lemma compSet_closed_beta {V : Type*} [Fintype V] [DecidableEq V]
    {α β : Equiv.Perm V} (hα : ∀ v, α (α v) = v) (hβ : ∀ v, β (β v) = v) {u v : V}
    (h : u ∈ compSet α β v) : β u ∈ compSet α β v := by
  rw [← compSet_eq_of_mem hα hβ h, ← compSet_beta hα hβ u]
  exact mem_compSet_self α β (β u)

/-- Finite set of connected components `{compSet α β v | v : V}`. -/
def loopComps {V : Type*} [Fintype V] [DecidableEq V]
    (α β : Equiv.Perm V) : Finset (Finset V) :=
  Finset.univ.image (compSet α β)

/-- Definitional formula for `loopComps`. -/
lemma loopComps_def {V : Type*} [Fintype V] [DecidableEq V]
    (α β : Equiv.Perm V) : loopComps α β = Finset.univ.image (compSet α β) := by rfl

/-- Absolute cusp weight of component `K`, maximizing `|∑_{y ∈ O_{αβ}(x)} w y|` over `x ∈ K`. -/
def loopCuspAbs {V : Type*} [Fintype V] [DecidableEq V]
    (α β : Equiv.Perm V) (w : V → ℤ) (K : Finset V) : ℕ :=
  K.sup fun x ↦ Int.natAbs (∑ y ∈ permOrbit (α * β) x, w y)

/-- Definitional formula for `loopCuspAbs`. -/
lemma loopCuspAbs_def {V : Type*} [Fintype V] [DecidableEq V]
    (α β : Equiv.Perm V) (w : V → ℤ) (K : Finset V) :
    loopCuspAbs α β w K = K.sup fun x ↦ Int.natAbs (∑ y ∈ permOrbit (α * β) x, w y) := by rfl

/-- When `w (α v) = -w v`, `loopCuspAbs` on `compSet α β x` reduces to `x`'s orbit sum. -/
lemma loopCuspAbs_compSet {V : Type*} [Fintype V] [DecidableEq V]
    {α β : Equiv.Perm V} (hα : ∀ v, α (α v) = v) (hβ : ∀ v, β (β v) = v)
    {w : V → ℤ} (hw : ∀ v, w (α v) = -w v) (x : V) :
    loopCuspAbs α β w (compSet α β x) = Int.natAbs (∑ y ∈ permOrbit (α * β) x, w y) := by
  have hconj : ∀ u, α ((α * β)⁻¹ u) = (α * β) (α u) := fun u ↦ by
    have hinv : (α * β)⁻¹ u = β (α u) := (α * β).injective <| by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
      exact (by rw [Equiv.Perm.mul_apply, hβ, hα] : u = (α * β) (β (α u)))
    rw [hinv]; rfl
  have horb_α : permOrbit (α * β) (α x) = (permOrbit (α * β) x).image α := by
    rw [permOrbit_congr α hconj x, permOrbit_inv]
  have horb_β : permOrbit (α * β) (β x) = permOrbit (α * β) (α x) :=
    (permOrbit_eq_of_mem <| by
      rw [show α x = (α * β) (β x) by rw [Equiv.Perm.mul_apply, hβ]]
      exact permOrbit_apply (mem_permOrbit_self (α * β) (β x))).symm
  have hsum_neg : Int.natAbs (∑ y ∈ permOrbit (α * β) (β x), w y) =
      Int.natAbs (∑ y ∈ permOrbit (α * β) x, w y) := by
    rw [horb_β, horb_α, Finset.sum_image (fun a _ b _ h ↦ α.injective h)]
    simp only [hw, Finset.sum_neg_distrib, Int.natAbs_neg]
  rw [loopCuspAbs_def]
  refine le_antisymm (Finset.sup_le fun y hy ↦ ?_) (Finset.le_sup
    (f := fun y ↦ Int.natAbs (∑ z ∈ permOrbit (α * β) y, w z)) (mem_compSet_self α β x))
  rcases (mem_compSet_iff hα hβ y x).mp hy with hy' | hy'
  · rw [permOrbit_eq_of_mem hy']
  · rw [permOrbit_eq_of_mem hy', hsum_neg]

/-- State-sum loop contribution `d^{|L| - 1} * ∏_{K ∈ L} K_{c(K) / 2}` for bipartite involutions
`(α, β)` and vertex cusp weights `w`. -/
noncomputable def loopTerm {V : Type*} [Fintype V] [DecidableEq V]
    (α β : Equiv.Perm V) (w : V → ℤ) : ArrowPolyRing :=
  MvPolynomial.C (arrowLoopVal ^ ((loopComps α β).card - 1)) *
    ∏ K ∈ loopComps α β, arrowVar (loopCuspAbs α β w K / 2)

/-- Definitional formula for `loopTerm`. -/
lemma loopTerm_def {V : Type*} [Fintype V] [DecidableEq V]
    (α β : Equiv.Perm V) (w : V → ℤ) :
    loopTerm α β w = MvPolynomial.C (arrowLoopVal ^ ((loopComps α β).card - 1)) *
      ∏ K ∈ loopComps α β, arrowVar (loopCuspAbs α β w K / 2) := by rfl

/-- On an empty vertex type, `loopTerm α β w = 1`. -/
lemma loopTerm_empty {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (α β : Equiv.Perm V) (w : V → ℤ) : loopTerm α β w = 1 := by
  have h0 : loopComps α β = ∅ := by simp [loopComps, Finset.univ_eq_empty]
  simp [loopTerm, h0]

/-- On at most one component with zero weight, `loopTerm α β 0 = 1`. -/
lemma loopTerm_eq_one_of_single_zero {V : Type*} [Fintype V] [DecidableEq V]
    (α β : Equiv.Perm V) (hcard : (loopComps α β).card ≤ 1) :
    loopTerm α β (0 : V → ℤ) = 1 := by
  have hpow : (loopComps α β).card - 1 = 0 := by omega
  have hcusp : ∀ K ∈ loopComps α β, loopCuspAbs α β (0 : V → ℤ) K = 0 := fun K _ ↦ by
    unfold loopCuspAbs
    simp
  rw [loopTerm_def, hpow, pow_zero, map_one, one_mul]
  exact Finset.prod_eq_one fun K hK ↦ by rw [hcusp K hK, Nat.zero_div, arrowVar_zero]

/-- Invariance of `loopTerm` under an equivariant bijection `e : V₁ ≃ V₂`. -/
lemma loopTerm_congr_equiv {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (e : V₁ ≃ V₂)
    {α₁ β₁ : Equiv.Perm V₁} {α₂ β₂ : Equiv.Perm V₂}
    {w₁ : V₁ → ℤ} {w₂ : V₂ → ℤ}
    (hα : ∀ v, e (α₁ v) = α₂ (e v)) (hβ : ∀ v, e (β₁ v) = β₂ (e v))
    (hw : ∀ v, w₂ (e v) = w₁ v) :
    loopTerm α₁ β₁ w₁ = loopTerm α₂ β₂ w₂ := by
  have hmul : ∀ v, e ((α₁ * β₁) v) = (α₂ * β₂) (e v) := fun v ↦ by
    simp [Equiv.Perm.mul_apply, hβ, hα]
  have hcomp : ∀ v, compSet α₂ β₂ (e v) = (compSet α₁ β₁ v).image e := by
    intro v
    unfold compSet
    rw [permOrbit_congr e hmul v, Finset.image_union, Finset.image_image, Finset.image_image]
    congr 1; ext y; simp [hβ]
  have hcomps : loopComps α₂ β₂ = (loopComps α₁ β₁).image (Finset.image e) := by
    unfold loopComps
    ext K
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨compSet α₁ β₁ (e.symm y), ⟨e.symm y, rfl⟩, by rw [← hcomp, e.apply_symm_apply]⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨e v, hcomp v⟩
  have hinj : Function.Injective (Finset.image e) :=
    fun s₁ s₂ h ↦ Finset.image_injective e.injective h
  have hcusp : ∀ K ∈ loopComps α₁ β₁,
      loopCuspAbs α₂ β₂ w₂ (K.image e) = loopCuspAbs α₁ β₁ w₁ K := by
    intro K hK
    rcases Finset.mem_image.mp hK with ⟨v, _, rfl⟩
    unfold loopCuspAbs
    rw [Finset.sup_image]
    refine Finset.sup_congr rfl fun x _ ↦ ?_
    simp only [Function.comp_apply]
    rw [permOrbit_congr e hmul x, Finset.sum_image (fun a _ b _ hab ↦ e.injective hab)]
    congr 1; exact Finset.sum_congr rfl fun y _ ↦ hw y
  unfold loopTerm
  rw [hcomps, Finset.card_image_of_injective _ hinj,
    Finset.prod_image (fun A _ B _ hAB ↦ hinj hAB)]
  congr 1
  exact Finset.prod_congr rfl fun K hK ↦ by rw [hcusp K hK]

/-! ### First Return on Half-Tangles and Contraction / Gluing -/

section TangleGlue

/-- Boundary return step permutation `α * (β ⊕ 1)` on `V ⊕ B`. -/
def retStep {V B : Type*} (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V) :
    Equiv.Perm (V ⊕ B) :=
  α * Equiv.sumCongr β 1

/-- Definitional formula for `retStep`. -/
lemma retStep_def {V B : Type*} (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V) :
    retStep α β = α * Equiv.sumCongr β 1 := by rfl

private lemma exists_retTime {V B : Type*} [Finite V] [Finite B]
    (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V) (b : B) :
    ∃ k ≥ 1, ∃ b' : B, ((retStep α β) ^ k) (Sum.inr b) = Sum.inr b' := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite B
  rcases perm_pow_period (retStep α β) (Sum.inr b) with ⟨p, hp, _, hper⟩
  exact ⟨p, hp, b, by simpa using hper 1⟩

/-- First positive return time `τ(b) ≥ 1` of `Sum.inr b` to `B` under `retStep α β`. -/
noncomputable def retTime {V B : Type*} [Fintype V] [Fintype B]
    (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V) (b : B) : ℕ :=
  by classical exact Nat.find (exists_retTime α β b)

private lemma retTime_pos {V B : Type*} [Fintype V] [Fintype B]
    (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V) (b : B) : 1 ≤ retTime α β b := by
  classical exact (Nat.find_spec (exists_retTime α β b)).1

private lemma retTime_spec {V B : Type*} [Fintype V] [Fintype B]
    (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V) (b : B) :
    ∃ b' : B, ((retStep α β) ^ (retTime α β b)) (Sum.inr b) = Sum.inr b' := by
  classical exact (Nat.find_spec (exists_retTime α β b)).2

private lemma retTime_lt_isLeft {V B : Type*} [Fintype V] [Fintype B]
    (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V) (b : B) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j < retTime α β b) :
    ∃ v : V, ((retStep α β) ^ j) (Sum.inr b) = Sum.inl v := by
  classical
  cases h : ((retStep α β) ^ j) (Sum.inr b) with
  | inl v => exact ⟨v, rfl⟩
  | inr b' =>
    have hmin : Nat.find (exists_retTime α β b) ≤ j :=
      Nat.find_min' (exists_retTime α β b) ⟨hj1, b', h⟩
    have hj' : j < Nat.find (exists_retTime α β b) := by simpa [retTime] using hj2
    omega

/-- Characterizes `retTime α β b = k` when iterates `1 ≤ j < k` remain in `V` and step `k` hits
`B`. -/
lemma retTime_eq_of_spec {V B : Type*} [Fintype V] [Fintype B]
    (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V) (b : B) {k : ℕ} (hk1 : 1 ≤ k)
    (hlt : ∀ j, 1 ≤ j → j < k → ∃ v : V, ((retStep α β) ^ j) (Sum.inr b) = Sum.inl v)
    (hspec : ∃ b' : B, ((retStep α β) ^ k) (Sum.inr b) = Sum.inr b') :
    retTime α β b = k := by
  classical
  have hle : retTime α β b ≤ k := Nat.find_min' (exists_retTime α β b) ⟨hk1, hspec⟩
  by_contra hne
  have hlt_k : retTime α β b < k := lt_of_le_of_ne hle hne
  rcases hlt (retTime α β b) (retTime_pos α β b) hlt_k with ⟨v, hv⟩
  rcases retTime_spec α β b with ⟨b', hb'⟩
  rw [hv] at hb'; cases hb'

/-- Underlying boundary return function mapping `b : B` to the `B`-target at `retTime α β b`. -/
noncomputable def retBdryFun {V B : Type*} [Fintype V] [Fintype B]
    (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V) (b : B) : B :=
  match ((retStep α β) ^ (retTime α β b)) (Sum.inr b) with
  | Sum.inr b' => b'
  | Sum.inl _ => b

/-- Definitional formula for `retBdryFun`. -/
lemma retBdryFun_def {V B : Type*} [Fintype V] [Fintype B]
    (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V) (b : B) :
    retBdryFun α β b = match ((retStep α β) ^ (retTime α β b)) (Sum.inr b) with
      | Sum.inr b' => b'
      | Sum.inl _ => b := by rfl

private lemma retStep_pow_retTime {V B : Type*} [Fintype V] [Fintype B]
    (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V) (b : B) :
    ((retStep α β) ^ (retTime α β b)) (Sum.inr b) = Sum.inr (retBdryFun α β b) := by
  unfold retBdryFun
  rcases retTime_spec α β b with ⟨b', hb'⟩
  rw [hb']

private lemma retStep_reverse_id {V B : Type*} [Fintype V] [Fintype B]
    {α : Equiv.Perm (V ⊕ B)} {β : Equiv.Perm V}
    (hα : ∀ z, α (α z) = z) (hβ : ∀ v, β (β v) = v) (b : B) :
    ∀ m ≤ retTime α β b,
      ((retStep α β) ^ m) (Sum.inr (retBdryFun α β b)) =
        (Equiv.sumCongr β 1) (((retStep α β) ^ (retTime α β b - m)) (Sum.inr b)) := by
  have hinv : ∀ z : V ⊕ B,
      (Equiv.sumCongr β (1 : Equiv.Perm B))
        ((Equiv.sumCongr β (1 : Equiv.Perm B)) z) = z := by
    rintro (v | x) <;> simp [hβ]
  intro m hm
  induction m with
  | zero =>
    simp [retStep_pow_retTime]
  | succ m ih =>
    have hm' : m ≤ retTime α β b := Nat.le_of_succ_le hm
    have hprev := ih hm'
    rw [pow_succ', Equiv.Perm.mul_apply, hprev]
    have hsub : retTime α β b - m = (retTime α β b - (m + 1)) + 1 := by omega
    calc
      retStep α β ((Equiv.sumCongr β 1) (((retStep α β) ^ (retTime α β b - m)) (Sum.inr b)))
        = α ((Equiv.sumCongr β 1) ((Equiv.sumCongr β 1)
            (((retStep α β) ^ (retTime α β b - m)) (Sum.inr b)))) := rfl
      _ = α (((retStep α β) ^ (retTime α β b - m)) (Sum.inr b)) := by rw [hinv]
      _ = α (retStep α β (((retStep α β) ^ (retTime α β b - (m + 1))) (Sum.inr b))) := by
            rw [hsub, pow_succ', Equiv.Perm.mul_apply]
      _ = α (α ((Equiv.sumCongr β 1)
            (((retStep α β) ^ (retTime α β b - (m + 1))) (Sum.inr b)))) := rfl
      _ = (Equiv.sumCongr β 1)
            (((retStep α β) ^ (retTime α β b - (m + 1))) (Sum.inr b)) := hα _

private lemma retTime_retBdry {V B : Type*} [Fintype V] [Fintype B]
    {α : Equiv.Perm (V ⊕ B)} {β : Equiv.Perm V}
    (hα : ∀ z, α (α z) = z) (hβ : ∀ v, β (β v) = v) (b : B) :
    retTime α β (retBdryFun α β b) = retTime α β b := by
  classical
  have hle : retTime α β (retBdryFun α β b) ≤ retTime α β b := by
    refine Nat.find_min' (exists_retTime α β (retBdryFun α β b))
      ⟨retTime_pos α β b, b, ?_⟩
    simpa using retStep_reverse_id hα hβ b (retTime α β b) le_rfl
  by_contra hne
  have hlt : retTime α β (retBdryFun α β b) < retTime α β b := lt_of_le_of_ne hle hne
  have hpos := retTime_pos α β (retBdryFun α β b)
  rcases retTime_spec α β (retBdryFun α β b) with ⟨b'', hb''⟩
  have hrev := retStep_reverse_id hα hβ b (retTime α β (retBdryFun α β b)) hlt.le
  rw [hb''] at hrev
  rcases retTime_lt_isLeft α β b
      (j := retTime α β b - retTime α β (retBdryFun α β b)) (by omega) (by omega) with ⟨v, hv⟩
  rw [hv] at hrev
  simp at hrev

private lemma retBdryFun_retBdryFun {V B : Type*} [Fintype V] [Fintype B]
    {α : Equiv.Perm (V ⊕ B)} {β : Equiv.Perm V}
    (hα : ∀ z, α (α z) = z) (hβ : ∀ v, β (β v) = v) (b : B) :
    retBdryFun α β (retBdryFun α β b) = b := by
  have h1 := retStep_pow_retTime α β (retBdryFun α β b)
  rw [retTime_retBdry hα hβ b] at h1
  have h2 := retStep_reverse_id hα hβ b (retTime α β b) le_rfl
  simp only [Nat.sub_self, pow_zero, Equiv.Perm.coe_one, id_eq, Equiv.sumCongr_apply,
    Sum.map_inr] at h2
  rw [h2] at h1
  exact Sum.inr.inj h1.symm

/-- Induced boundary involution `Equiv.Perm B` given by `retBdryFun α β`. -/
noncomputable def retBdry {V B : Type*} [Fintype V] [Fintype B]
    (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V)
    (hα : ∀ z, α (α z) = z) (hβ : ∀ v, β (β v) = v) : Equiv.Perm B where
  toFun := retBdryFun α β
  invFun := retBdryFun α β
  left_inv := retBdryFun_retBdryFun hα hβ
  right_inv := retBdryFun_retBdryFun hα hβ

/-- Application of `retBdry α β hα hβ` reduces to `retBdryFun α β`. -/
lemma retBdry_apply {V B : Type*} [Fintype V] [Fintype B]
    (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V)
    (hα : ∀ z, α (α z) = z) (hβ : ∀ v, β (β v) = v) (b : B) :
    retBdry α β hα hβ b = retBdryFun α β b := by rfl

/-- `retBdry α β hα hβ` is an involution on `B`. -/
lemma retBdry_involution {V B : Type*} [Fintype V] [Fintype B]
    {α : Equiv.Perm (V ⊕ B)} {β : Equiv.Perm V}
    (hα : ∀ z, α (α z) = z) (hβ : ∀ v, β (β v) = v) (b : B) :
    retBdry α β hα hβ (retBdry α β hα hβ b) = b :=
  retBdryFun_retBdryFun hα hβ b

/-- Accumulated cusp weight along the excursion from `b : B` before `retTime α β b`. -/
noncomputable def bdryWeight {V B : Type*} [Fintype V] [Fintype B]
    (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V) (w : V → ℤ) (b : B) : ℤ :=
  ∑ j ∈ Finset.Ico 1 (retTime α β b),
    match ((retStep α β) ^ j) (Sum.inr b) with
    | Sum.inl v => w v
    | Sum.inr _ => 0

/-- Definitional formula for `bdryWeight`. -/
lemma bdryWeight_def {V B : Type*} [Fintype V] [Fintype B]
    (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V) (w : V → ℤ) (b : B) :
    bdryWeight α β w b = ∑ j ∈ Finset.Ico 1 (retTime α β b),
      match ((retStep α β) ^ j) (Sum.inr b) with
      | Sum.inl v => w v
      | Sum.inr _ => 0 := by rfl

/-- `bdryWeight` negates under `retBdry` when `w ∘ α = -w` on `V ⊕ B`. -/
lemma bdryWeight_retBdry {V B : Type*} [Fintype V] [Fintype B]
    {α : Equiv.Perm (V ⊕ B)} {β : Equiv.Perm V} {w : V → ℤ}
    (hα : ∀ z, α (α z) = z) (hβ : ∀ v, β (β v) = v)
    (hw : ∀ z : V ⊕ B, Sum.elim w (0 : B → ℤ) (α z) = -Sum.elim w (0 : B → ℤ) z) (b : B) :
    bdryWeight α β w (retBdry α β hα hβ b) = -bdryWeight α β w b := by
  let k := retTime α β b
  let w' : V ⊕ B → ℤ := Sum.elim w (0 : B → ℤ)
  have hkpos : 1 ≤ k := retTime_pos α β b
  have hstep1 (x : B) : w' ((retStep α β ^ 1) (Sum.inr x)) = 0 := by
    rw [pow_one]
    change w' (α (Sum.inr x)) = 0
    dsimp only [w']
    rw [hw (Sum.inr x)]
    simp
  have hterm (x : B) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < retTime α β x) :
      (match ((retStep α β) ^ j) (Sum.inr x) with | Sum.inl v => w v | Sum.inr _ => 0) =
        w' (((retStep α β) ^ j) (Sum.inr x)) := by
    rcases retTime_lt_isLeft α β x hj1 hj2 with ⟨v, hv⟩
    rw [hv]; rfl
  have hbw (x : B) : bdryWeight α β w x =
      ∑ j ∈ Finset.Ico 2 (retTime α β x), w' (((retStep α β) ^ j) (Sum.inr x)) := by
    unfold bdryWeight
    rw [Finset.sum_congr rfl fun j hj ↦ hterm x j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2]
    rcases Nat.lt_or_eq_of_le (retTime_pos α β x) with hgt | heq
    · have hIco : Finset.Ico 1 (retTime α β x) =
          insert 1 (Finset.Ico 2 (retTime α β x)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), hstep1, zero_add]
    · have h1 : Finset.Ico 1 (retTime α β x) = ∅ := by simp [← heq]
      have h2 : Finset.Ico 2 (retTime α β x) = ∅ := by simp [← heq]
      simp [h1, h2]
  rw [hbw, hbw, show retTime α β (retBdry α β hα hβ b) = k from retTime_retBdry hα hβ b,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun m _ ↦ k + 1 - m) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
  · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Ico] at hm₁ hm₂; omega
  · intro j hj; rw [Finset.mem_Ico] at hj
    exact ⟨k + 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m hm
    rw [Finset.mem_Ico] at hm
    dsimp [retBdry]
    rw [retStep_reverse_id hα hβ b m hm.2.le]
    have hj_eq : k - m + 1 = k + 1 - m := by omega
    have hα_step : (Equiv.sumCongr β (1 : Equiv.Perm B)) (((retStep α β) ^ (k - m)) (Sum.inr b)) =
        α (((retStep α β) ^ (k + 1 - m)) (Sum.inr b)) := by
      rw [← hj_eq, pow_succ', Equiv.Perm.mul_apply]
      exact (hα _).symm
    rw [hα_step]
    dsimp only [w']
    rw [hw]

/-- Connected components of `(α, β ⊕ 1)` disjoint from the boundary `B`. -/
def intComps {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
    (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V) : Finset (Finset (V ⊕ B)) :=
  (loopComps α (Equiv.sumCongr β 1)).filter fun K ↦ ∀ b : B, Sum.inr b ∉ K

/-- Definitional formula for `intComps`. -/
lemma intComps_def {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
    (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V) :
    intComps α β = (loopComps α (Equiv.sumCongr β 1)).filter fun K ↦ ∀ b : B, Sum.inr b ∉ K := by
  rfl

/-- Interior closed-loop factor `d^{|L_int|} * ∏_{K ∈ L_int} K_{c(K) / 2}` on `V ⊕ B`. -/
noncomputable def closedPart {V B : Type*} [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B] (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V)
    (w : V → ℤ) : ArrowPolyRing :=
  MvPolynomial.C (arrowLoopVal ^ (intComps α β).card) *
    ∏ K ∈ intComps α β, arrowVar (loopCuspAbs α (Equiv.sumCongr β 1) (Sum.elim w 0) K / 2)

/-- Definitional formula for `closedPart`. -/
lemma closedPart_def {V B : Type*} [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B] (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V) (w : V → ℤ) :
    closedPart α β w = MvPolynomial.C (arrowLoopVal ^ (intComps α β).card) *
      ∏ K ∈ intComps α β,
        arrowVar (loopCuspAbs α (Equiv.sumCongr β 1) (Sum.elim w 0) K / 2) := by rfl

/-- When every interior vertex reaches `B` under `retStep α β`, `closedPart α β w = 1`. -/
lemma closedPart_eq_one_of_forall_bdry {V B : Type*} [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B] (α : Equiv.Perm (V ⊕ B)) (β : Equiv.Perm V) (w : V → ℤ)
    (hb : ∀ v : V, ∃ n : ℕ, ∃ b : B, ((retStep α β) ^ n) (Sum.inl v) = Sum.inr b) :
    closedPart α β w = 1 := by
  have hint : intComps α β = ∅ := by
    rw [intComps_def, Finset.filter_eq_empty_iff]
    intro K hK
    rcases Finset.mem_image.mp (by rw [loopComps_def] at hK; exact hK) with ⟨z, _, rfl⟩
    push Not
    cases z with
    | inr b => exact ⟨b, mem_compSet_self _ _ (Sum.inr b)⟩
    | inl v =>
      rcases hb v with ⟨n, b, hn⟩
      exact ⟨b, Finset.mem_union_left _ (hn ▸ mem_permOrbit_pow (retStep α β) (Sum.inl v) n)⟩
  simp [closedPart_def, hint]

private lemma mem_compSet_iff_alpha {V : Type*} [Fintype V] [DecidableEq V]
    {α β : Equiv.Perm V} (hα : ∀ v, α (α v) = v) (hβ : ∀ v, β (β v) = v) (u v : V) :
    u ∈ compSet α β v ↔ u ∈ permOrbit (α * β) v ∨ u ∈ permOrbit (α * β) (α v) := by
  rw [mem_compSet_iff hα hβ]
  have heq : permOrbit (α * β) (α v) = permOrbit (α * β) (β v) :=
    permOrbit_eq_of_mem <| by
      rw [show α v = (α * β) (β v) by rw [Equiv.Perm.mul_apply, hβ]]
      exact permOrbit_apply (mem_permOrbit_self _ _)
  rw [heq]

private lemma bipartite_segment_quotient {U B : Type*} [Fintype U] [DecidableEq U]
    [Fintype B] [DecidableEq B] {αU βU : Equiv.Perm U} {αB βB : Equiv.Perm B}
    (hαU : ∀ u, αU (αU u) = u) (hβU : ∀ u, βU (βU u) = u)
    (hαB : ∀ x, αB (αB x) = x) (hβB : ∀ x, βB (βB x) = x)
    {wU : U → ℤ} {wB : B → ℤ} (emb : B → U) (hemb : Function.Injective emb)
    (hconj : (∀ x, βU (emb x) = emb (βB x)) ∨ (∀ x, αU (emb x) = emb (αB x)))
    (k : B → ℕ) (hk_pos : ∀ x, 1 ≤ k x)
    (hnot_emb : ∀ x {j : ℕ}, 1 ≤ j → j < k x → ∀ y, ((αU * βU) ^ j) (emb x) ≠ emb y)
    (hret : ∀ x, ((αU * βU) ^ (k x)) (emb x) = emb ((αB * βB) x))
    (hseg_w : ∀ x, ∑ j ∈ Finset.range (k x), wU (((αU * βU) ^ j) (emb x)) = wB x) :
    let φU := αU * βU
    let φB := αB * βB
    let CB := (loopComps αU βU).filter fun K ↦ ∃ x : B, emb x ∈ K
    (∀ x : B, ∑ u ∈ permOrbit φU (emb x), wU u = ∑ y ∈ permOrbit φB x, wB y) ∧
      (∀ x : B, (compSet αU βU (emb x)).preimage emb hemb.injOn = compSet αB βB x) ∧
      loopComps αB βB = CB.image (fun K ↦ K.preimage emb hemb.injOn) ∧
      Set.InjOn (fun K : Finset U ↦ K.preimage emb hemb.injOn) ↑CB ∧
      (∀ K ∈ CB,
        loopCuspAbs αB βB wB (K.preimage emb hemb.injOn) = loopCuspAbs αU βU wU K) := by
  intro φU φB CB
  let seg (x : B) : Finset U := (Finset.range (k x)).image fun j ↦ (φU ^ j) (emb x)
  have hseg_disj : ∀ x₁ x₂ : B, x₁ ≠ x₂ → Disjoint (seg x₁) (seg x₂) := by
    intro x₁ x₂ hne
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_image.mp hu₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨j₂, hj₂, heq⟩
    rw [Finset.mem_range] at hj₁ hj₂
    rcases eq_or_lt_of_le (Nat.zero_le j₁) with rfl | hj₁_pos <;>
      rcases eq_or_lt_of_le (Nat.zero_le j₂) with rfl | hj₂_pos
    · simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at heq
      exact hne (hemb heq.symm)
    · rw [pow_zero, Equiv.Perm.coe_one, id_eq] at heq
      exact hnot_emb x₂ hj₂_pos hj₂ x₁ heq
    · rw [pow_zero, Equiv.Perm.coe_one, id_eq] at heq
      exact hnot_emb x₁ hj₁_pos hj₁ x₂ heq.symm
    · have hhit (x : B) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < k x) :
          (∀ m, 1 ≤ m → m < k x - j → ∀ y, (φU ^ m) ((φU ^ j) (emb x)) ≠ emb y) ∧
            (φU ^ (k x - j)) ((φU ^ j) (emb x)) = emb (φB x) := by
        constructor
        · intro m hm1 hm2 y
          rw [← Equiv.Perm.mul_apply, ← pow_add]
          exact hnot_emb x (by omega) (by omega) y
        · rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hj2.le, hret]
      have hA := hhit x₁ j₁ hj₁_pos hj₁
      have hB := hhit x₂ j₂ hj₂_pos hj₂
      have hm_eq : k x₁ - j₁ = k x₂ - j₂ := by
        rcases lt_trichotomy (k x₁ - j₁) (k x₂ - j₂) with hlt | heq' | hgt
        · exact (hB.1 (k x₁ - j₁) (by omega) hlt (φB x₁) (by rw [heq, hA.2])).elim
        · exact heq'
        · exact (hA.1 (k x₂ - j₂) (by omega) hgt (φB x₂) (by rw [← heq, hB.2])).elim
      have hemb_eq : emb (φB x₁) = emb (φB x₂) := by rw [← hA.2, ← hB.2, heq, hm_eq]
      exact hne (φB.injective (hemb hemb_eq))
  have hseg_sum (x : B) : ∑ u ∈ seg x, wU u = wB x := by
    have hlt_abs {a b : ℕ} (hab : a < b) (hb : b < k x)
        (heq : (φU ^ a) (emb x) = (φU ^ b) (emb x)) : False := by
      have hadd : (φU ^ (k x - b)) ((φU ^ a) (emb x)) =
          (φU ^ (k x - b)) ((φU ^ b) (emb x)) := congrArg (φU ^ (k x - b)) heq
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, ← pow_add,
        Nat.sub_add_cancel hb.le, hret, show k x - b + a = k x - (b - a) by omega] at hadd
      exact hnot_emb x (j := k x - (b - a)) (by omega) (by omega) (φB x) hadd
    have hinj : Set.InjOn (fun j ↦ (φU ^ j) (emb x)) ↑(Finset.range (k x)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exact (hlt_abs hlt hj₂ heq).elim
      · rfl
      · exact (hlt_abs hgt hj₁ heq.symm).elim
    rw [Finset.sum_image (fun j₁ hj₁ j₂ hj₂ ↦ hinj hj₁ hj₂)]
    exact hseg_w x
  have hsub_orb (x₀ x : B) (hx : x ∈ permOrbit φB x₀) : emb x ∈ permOrbit φU (emb x₀) := by
    rcases mem_permOrbit_iff.mp hx with ⟨m, rfl⟩
    clear hx
    induction m with
    | zero => exact mem_permOrbit_self φU (emb x₀)
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← hret ((φB ^ m) x₀)]
      rcases mem_permOrbit_iff.mp ih with ⟨N, hN⟩
      exact mem_permOrbit_iff.mpr
        ⟨k ((φB ^ m) x₀) + N, by rw [pow_add, Equiv.Perm.mul_apply, hN]⟩
  have horb_eq (x₀ : B) : permOrbit φU (emb x₀) = (permOrbit φB x₀).biUnion seg := by
    ext u
    constructor
    · intro hu
      rcases mem_permOrbit_iff.mp hu with ⟨n, rfl⟩
      clear hu
      induction n with
      | zero =>
        exact Finset.mem_biUnion.mpr ⟨x₀, mem_permOrbit_self φB x₀,
          Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (hk_pos x₀), by simp⟩⟩
      | succ n ih =>
        rcases Finset.mem_biUnion.mp ih with ⟨x, hx, hu'⟩
        rcases Finset.mem_image.mp hu' with ⟨j, hj, hxj⟩
        rw [Finset.mem_range] at hj
        rw [pow_succ', Equiv.Perm.mul_apply, ← hxj, ← Equiv.Perm.mul_apply, ← pow_succ']
        by_cases hj1 : j + 1 < k x
        · exact Finset.mem_biUnion.mpr
            ⟨x, hx, Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr hj1, rfl⟩⟩
        · have hj_eq : j + 1 = k x := by omega
          rw [hj_eq, hret x]
          exact Finset.mem_biUnion.mpr ⟨φB x, permOrbit_apply hx,
            Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (hk_pos (φB x)), by simp [φB]⟩⟩
    · intro hu
      rcases Finset.mem_biUnion.mp hu with ⟨x, hx, hu'⟩
      rcases Finset.mem_image.mp hu' with ⟨j, _, rfl⟩
      rw [← permOrbit_eq_of_mem (hsub_orb x₀ x hx)]
      exact mem_permOrbit_pow φU (emb x) j
  have hsum (x₀ : B) : ∑ u ∈ permOrbit φU (emb x₀), wU u = ∑ y ∈ permOrbit φB x₀, wB y := by
    rw [horb_eq x₀, Finset.sum_biUnion (fun x₁ _ x₂ _ hne ↦ hseg_disj x₁ x₂ hne)]
    exact Finset.sum_congr rfl fun x _ ↦ hseg_sum x
  have hmem (y x : B) : emb x ∈ permOrbit φU (emb y) ↔ x ∈ permOrbit φB y := by
    rw [horb_eq y, Finset.mem_biUnion]
    constructor
    · rintro ⟨x', hx', hx_seg⟩
      rcases Finset.mem_image.mp hx_seg with ⟨j, hj, heq⟩
      rw [Finset.mem_range] at hj
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
      · simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at heq
        rwa [hemb heq] at hx'
      · exact (hnot_emb x' hjpos hj x heq).elim
    · intro hx
      exact ⟨x, hx, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (hk_pos x), by simp⟩⟩
  have hpre (x₀ : B) : (compSet αU βU (emb x₀)).preimage emb hemb.injOn = compSet αB βB x₀ := by
    ext x
    rw [Finset.mem_preimage]
    rcases hconj with hβc | hαc
    · rw [mem_compSet_iff hαU hβU, mem_compSet_iff hαB hβB, hβc x₀]
      exact or_congr (hmem x₀ x) (hmem (βB x₀) x)
    · rw [mem_compSet_iff_alpha hαU hβU, mem_compSet_iff_alpha hαB hβB, hαc x₀]
      exact or_congr (hmem x₀ x) (hmem (αB x₀) x)
  have hCB_eq : loopComps αB βB = CB.image (fun K ↦ K.preimage emb hemb.injOn) := by
    ext S
    simp only [CB, loopComps, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨compSet αU βU (emb x), ⟨⟨emb x, rfl⟩, ⟨x, mem_compSet_self αU βU (emb x)⟩⟩,
        hpre x⟩
    · rintro ⟨K, ⟨⟨u, rfl⟩, ⟨x, hx⟩⟩, rfl⟩
      rw [← compSet_eq_of_mem hαU hβU hx, hpre x]
      exact ⟨x, rfl⟩
  have hCB_inj : Set.InjOn (fun K : Finset U ↦ K.preimage emb hemb.injOn) ↑CB := by
    intro K₁ hK₁ K₂ hK₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hK₁ hK₂
    rcases Finset.mem_image.mp hK₁.1 with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hK₂.1 with ⟨u₂, _, rfl⟩
    rcases hK₁.2 with ⟨x₁, hx₁⟩
    rcases hK₂.2 with ⟨x₂, hx₂⟩
    rw [← compSet_eq_of_mem hαU hβU hx₁, ← compSet_eq_of_mem hαU hβU hx₂] at heq ⊢
    dsimp only at heq
    rw [hpre x₁, hpre x₂] at heq
    have hx₁_B : x₁ ∈ compSet αB βB x₂ := by rw [← heq]; exact mem_compSet_self αB βB x₁
    have hx₁_U : emb x₁ ∈ compSet αU βU (emb x₂) :=
      Finset.mem_preimage.mp (by rw [hpre x₂]; exact hx₁_B)
    exact compSet_eq_of_mem hαU hβU hx₁_U
  have hcusp : ∀ K ∈ CB,
      loopCuspAbs αB βB wB (K.preimage emb hemb.injOn) = loopCuspAbs αU βU wU K := by
    intro K hK
    rw [Finset.mem_filter] at hK
    rcases Finset.mem_image.mp hK.1 with ⟨z, _, rfl⟩
    rcases hK.2 with ⟨x, hx⟩
    rw [← compSet_eq_of_mem hαU hβU hx, hpre x]
    unfold loopCuspAbs
    apply le_antisymm
    · refine Finset.sup_le fun x' hx' ↦ ?_
      have hx'_U : emb x' ∈ compSet αU βU (emb x) :=
        Finset.mem_preimage.mp (by rw [hpre x]; exact hx')
      rw [← hsum x']
      exact Finset.le_sup (f := fun u ↦ Int.natAbs (∑ y ∈ permOrbit φU u, wU y)) hx'_U
    · refine Finset.sup_le fun u hu ↦ ?_
      have hfrom {y : B} (hy : y ∈ compSet αB βB x) (hu' : u ∈ permOrbit φU (emb y)) :
          ∃ x' ∈ compSet αB βB x, u ∈ permOrbit φU (emb x') := by
        rw [horb_eq y, Finset.mem_biUnion] at hu'
        rcases hu' with ⟨x', hx', hj⟩
        rcases Finset.mem_image.mp hj with ⟨j, _, rfl⟩
        exact ⟨x', compSet_eq_of_mem hαB hβB hy ▸ Finset.mem_union_left _ hx',
          mem_permOrbit_pow φU (emb x') j⟩
      have hu' : ∃ x' ∈ compSet αB βB x, u ∈ permOrbit φU (emb x') := by
        rcases hconj with hβc | hαc
        · rcases (mem_compSet_iff hαU hβU u (emb x)).mp hu with hu' | hu'
          · exact hfrom (mem_compSet_self αB βB x) hu'
          · exact hfrom (compSet_closed_beta hαB hβB (mem_compSet_self _ _ _)) (hβc x ▸ hu')
        · rcases (mem_compSet_iff_alpha hαU hβU u (emb x)).mp hu with hu' | hu'
          · exact hfrom (mem_compSet_self αB βB x) hu'
          · have hα_mem : αB x ∈ compSet αB βB x :=
              (mem_compSet_iff_alpha hαB hβB (αB x) x).mpr (Or.inr (mem_permOrbit_self _ _))
            exact hfrom hα_mem (hαc x ▸ hu')
      rcases hu' with ⟨x', hx', hu_orb⟩
      rw [permOrbit_eq_of_mem hu_orb, hsum x']
      exact Finset.le_sup (f := fun y ↦ Int.natAbs (∑ z ∈ permOrbit φB y, wB z)) hx'
  exact ⟨hsum, hpre, hCB_eq, hCB_inj, hcusp⟩

private lemma iterate_eq_perm_pow {U : Type*} (αU βU : Equiv.Perm U) :
    ∀ (n : ℕ) (u : U), Nat.iterate (fun z ↦ αU (βU z)) n u = ((αU * βU) ^ n) u := by
  intro n
  induction n with
  | zero => intro u; rfl
  | succ n ih =>
    intro u
    rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply]; rfl

/-- Segment-quotient reduction: `loopTerm αU βU wU = loopTerm αV βV wV` when every `U`-component
meets `emb V` and excursion weights sum to `wV`. -/
theorem loopTerm_of_segment_quotient {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {αU βU : Equiv.Perm U} {αV βV : Equiv.Perm V}
    (hαU : ∀ u, αU (αU u) = u) (hβU : ∀ u, βU (βU u) = u)
    (hαV : ∀ x, αV (αV x) = x) (hβV : ∀ x, βV (βV x) = x)
    {wU : U → ℤ} {wV : V → ℤ} (emb : V → U) (hemb : Function.Injective emb)
    (hα_conj : ∀ x, αU (emb x) = emb (αV x))
    (k : V → ℕ) (hk_pos : ∀ x, 1 ≤ k x)
    (hnot_emb : ∀ x {j : ℕ}, 1 ≤ j → j < k x →
      ∀ y, Nat.iterate (fun z ↦ αU (βU z)) j (emb x) ≠ emb y)
    (hret : ∀ x, Nat.iterate (fun z ↦ αU (βU z)) (k x) (emb x) = emb (αV (βV x)))
    (hseg_w : ∀ x, ∑ j ∈ Finset.range (k x),
      wU (Nat.iterate (fun z ↦ αU (βU z)) j (emb x)) = wV x)
    (htouch : ∀ u : U, ∃ n : ℕ, ∃ x : V, Nat.iterate (fun z ↦ αU (βU z)) n u = emb x) :
    loopTerm αU βU wU = loopTerm αV βV wV := by
  have hnot' : ∀ x {j : ℕ}, 1 ≤ j → j < k x → ∀ y, ((αU * βU) ^ j) (emb x) ≠ emb y :=
    fun x {j} hj1 hj2 y ↦ by rw [← iterate_eq_perm_pow]; exact hnot_emb x hj1 hj2 y
  have hret' : ∀ x, ((αU * βU) ^ (k x)) (emb x) = emb ((αV * βV) x) := fun x ↦ by
    rw [← iterate_eq_perm_pow]; exact hret x
  have hseg_w' : ∀ x, ∑ j ∈ Finset.range (k x), wU (((αU * βU) ^ j) (emb x)) = wV x := fun x ↦ by
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [← iterate_eq_perm_pow]]; exact hseg_w x
  rcases bipartite_segment_quotient hαU hβU hαV hβV emb hemb (Or.inr hα_conj)
      k hk_pos hnot' hret' hseg_w' with ⟨_, _, hCB_eq, hCB_inj, hcusp⟩
  have hfilt : (loopComps αU βU).filter (fun K ↦ ∃ x : V, emb x ∈ K) = loopComps αU βU := by
    rw [Finset.filter_eq_self]
    intro K hK
    rcases Finset.mem_image.mp hK with ⟨u, _, rfl⟩
    rcases htouch u with ⟨n, x, hx⟩
    rw [iterate_eq_perm_pow] at hx
    exact ⟨x, Finset.mem_union_left _ (hx ▸ mem_permOrbit_pow (αU * βU) u n)⟩
  rw [hfilt] at hCB_eq hCB_inj hcusp
  unfold loopTerm
  rw [hCB_eq, Finset.card_image_of_injOn hCB_inj, Finset.prod_image hCB_inj]
  congr 1
  exact Finset.prod_congr rfl fun K hK ↦ by rw [hcusp K hK]

/-- Glued interior arc involution on `(V₁ ⊕ B) ⊕ (V₂ ⊕ B)` swapping the two boundary copies. -/
def glueBeta {V₁ V₂ B : Type*} (β₁ : Equiv.Perm V₁) (β₂ : Equiv.Perm V₂) :
    Equiv.Perm ((V₁ ⊕ B) ⊕ (V₂ ⊕ B)) where
  toFun
    | Sum.inl (Sum.inl v) => Sum.inl (Sum.inl (β₁ v))
    | Sum.inl (Sum.inr b) => Sum.inr (Sum.inr b)
    | Sum.inr (Sum.inl v) => Sum.inr (Sum.inl (β₂ v))
    | Sum.inr (Sum.inr b) => Sum.inl (Sum.inr b)
  invFun
    | Sum.inl (Sum.inl v) => Sum.inl (Sum.inl (β₁⁻¹ v))
    | Sum.inl (Sum.inr b) => Sum.inr (Sum.inr b)
    | Sum.inr (Sum.inl v) => Sum.inr (Sum.inl (β₂⁻¹ v))
    | Sum.inr (Sum.inr b) => Sum.inl (Sum.inr b)
  left_inv := by rintro ((v | b) | (v | b)) <;> simp
  right_inv := by rintro ((v | b) | (v | b)) <;> simp

/-- Action of `glueBeta β₁ β₂` on `V₁` vertices. -/
@[simp]
lemma glueBeta_inl_inl {V₁ V₂ B : Type*} (β₁ : Equiv.Perm V₁) (β₂ : Equiv.Perm V₂) (v : V₁) :
    (@glueBeta V₁ V₂ B β₁ β₂) (Sum.inl (Sum.inl v)) = Sum.inl (Sum.inl (β₁ v)) := by rfl

/-- Action of `glueBeta β₁ β₂` on the left copy of `B`. -/
@[simp]
lemma glueBeta_inl_inr {V₁ V₂ B : Type*} (β₁ : Equiv.Perm V₁) (β₂ : Equiv.Perm V₂) (b : B) :
    glueBeta β₁ β₂ (Sum.inl (Sum.inr b)) = Sum.inr (Sum.inr b) := by rfl

/-- Action of `glueBeta β₁ β₂` on `V₂` vertices. -/
@[simp]
lemma glueBeta_inr_inl {V₁ V₂ B : Type*} (β₁ : Equiv.Perm V₁) (β₂ : Equiv.Perm V₂) (v : V₂) :
    (@glueBeta V₁ V₂ B β₁ β₂) (Sum.inr (Sum.inl v)) = Sum.inr (Sum.inl (β₂ v)) := by rfl

/-- Action of `glueBeta β₁ β₂` on the right copy of `B`. -/
@[simp]
lemma glueBeta_inr_inr {V₁ V₂ B : Type*} (β₁ : Equiv.Perm V₁) (β₂ : Equiv.Perm V₂) (b : B) :
    glueBeta β₁ β₂ (Sum.inr (Sum.inr b)) = Sum.inl (Sum.inr b) := by rfl

private def embB {V₁ V₂ B : Type*} : B ⊕ B → (V₁ ⊕ B) ⊕ (V₂ ⊕ B) :=
  Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr)

private lemma embB_injective {V₁ V₂ B : Type*} : Function.Injective (@embB V₁ V₂ B) := by
  rintro (b | b) (b' | b') h <;> cases h <;> rfl

private lemma glue_inl_comp_iff {V₁ V₂ B : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype B] [DecidableEq B]
    {α₁ : Equiv.Perm (V₁ ⊕ B)} {β₁ : Equiv.Perm V₁}
    {α₂ : Equiv.Perm (V₂ ⊕ B)} {β₂ : Equiv.Perm V₂}
    (hα₁ : ∀ z, α₁ (α₁ z) = z) (hβ₁ : ∀ v, β₁ (β₁ v) = v)
    (hα₂ : ∀ z, α₂ (α₂ z) = z) (hβ₂ : ∀ v, β₂ (β₂ v) = v) (z₀ : V₁ ⊕ B) :
    ((∀ x : B ⊕ B, embB x ∉ compSet (Equiv.sumCongr α₁ α₂) (glueBeta β₁ β₂) (Sum.inl z₀)) ↔
      (∀ b : B, Sum.inr b ∉ compSet α₁ (Equiv.sumCongr β₁ 1) z₀)) ∧
    ((∀ b : B, Sum.inr b ∉ compSet α₁ (Equiv.sumCongr β₁ 1) z₀) →
      compSet (Equiv.sumCongr α₁ α₂) (glueBeta β₁ β₂) (Sum.inl z₀) =
        (compSet α₁ (Equiv.sumCongr β₁ 1) z₀).image Sum.inl ∧
      ∀ z ∈ compSet α₁ (Equiv.sumCongr β₁ 1) z₀,
        permOrbit (Equiv.sumCongr α₁ α₂ * glueBeta β₁ β₂) (Sum.inl z) =
          (permOrbit (retStep α₁ β₁) z).image Sum.inl) := by
  let αU : Equiv.Perm ((V₁ ⊕ B) ⊕ (V₂ ⊕ B)) := Equiv.sumCongr α₁ α₂
  let βU : Equiv.Perm ((V₁ ⊕ B) ⊕ (V₂ ⊕ B)) := glueBeta β₁ β₂
  let φU := αU * βU
  let β₁' : Equiv.Perm (V₁ ⊕ B) := Equiv.sumCongr β₁ 1
  have hαU : ∀ u, αU (αU u) = u := by rintro (z | z) <;> simp [αU, hα₁, hα₂]
  have hβU : ∀ u, βU (βU u) = u := by
    rintro ((v | b) | (v | b)) <;> simp [βU, glueBeta, hβ₁, hβ₂]
  have hβ₁' : ∀ z, β₁' (β₁' z) = z := by rintro (v | b) <;> simp [β₁', hβ₁]
  have hstep_notB (z : V₁ ⊕ B) (hz : ∀ b : B, Sum.inr b ∉ compSet α₁ β₁' z) :
      ∀ n : ℕ, (φU ^ n) (Sum.inl z) = Sum.inl (((retStep α₁ β₁) ^ n) z) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hmem : ((retStep α₁ β₁) ^ n) z ∈ compSet α₁ β₁' z :=
        Finset.mem_union_left _ (mem_permOrbit_pow (retStep α₁ β₁) z n)
      have hne : ∀ b : B, ((retStep α₁ β₁) ^ n) z ≠ Sum.inr b := fun b hb ↦ hz b (hb ▸ hmem)
      cases hcur : ((retStep α₁ β₁) ^ n) z with
      | inr b => exact (hne b hcur).elim
      | inl v =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, hcur]
        have hstepR : ((retStep α₁ β₁) ^ (n + 1)) z = retStep α₁ β₁ (Sum.inl v) := by
          rw [pow_succ', Equiv.Perm.mul_apply, hcur]
        rw [hstepR]
        rfl
  have hno_U (z : V₁ ⊕ B) (hz : ∀ x : B ⊕ B, embB x ∉ compSet αU βU (Sum.inl z)) :
      ∀ n : ℕ, (∀ b : B, ((retStep α₁ β₁) ^ n) z ≠ Sum.inr b) ∧
        (φU ^ n) (Sum.inl z) = Sum.inl (((retStep α₁ β₁) ^ n) z) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun b heq ↦ hz (Sum.inl b) ?_, rfl⟩
      have hz0 : z = Sum.inr b := heq
      change Sum.inl (Sum.inr b) ∈ compSet αU βU (Sum.inl z)
      rw [← hz0]
      exact mem_compSet_self αU βU (Sum.inl z)
    | succ n ih =>
      rcases ih with ⟨ih_ne, ih_eq⟩
      cases hcur : ((retStep α₁ β₁) ^ n) z with
      | inr b => exact (ih_ne b hcur).elim
      | inl v =>
        have hstep : (φU ^ (n + 1)) (Sum.inl z) = Sum.inl (((retStep α₁ β₁) ^ (n + 1)) z) := by
          rw [pow_succ', Equiv.Perm.mul_apply, ih_eq, hcur]
          have hstepR : ((retStep α₁ β₁) ^ (n + 1)) z = retStep α₁ β₁ (Sum.inl v) := by
            rw [pow_succ', Equiv.Perm.mul_apply, hcur]
          rw [hstepR]
          rfl
        refine ⟨fun b heq ↦ hz (Sum.inl b) ?_, hstep⟩
        have hp : (φU ^ (n + 1)) (Sum.inl z) ∈ compSet αU βU (Sum.inl z) :=
          Finset.mem_union_left _ (mem_permOrbit_pow φU (Sum.inl z) (n + 1))
        rwa [hstep, heq] at hp
  have hmain (hno : ∀ b : B, Sum.inr b ∉ compSet α₁ β₁' z₀) :
      compSet αU βU (Sum.inl z₀) = (compSet α₁ β₁' z₀).image Sum.inl ∧
      ∀ z ∈ compSet α₁ β₁' z₀, permOrbit φU (Sum.inl z) =
        (permOrbit (retStep α₁ β₁) z).image Sum.inl := by
    have hz_orb (z : V₁ ⊕ B) (hz : z ∈ compSet α₁ β₁' z₀) :
        permOrbit φU (Sum.inl z) = (permOrbit (retStep α₁ β₁) z).image Sum.inl := by
      have hz_no : ∀ b : B, Sum.inr b ∉ compSet α₁ β₁' z := by
        rw [compSet_eq_of_mem hα₁ hβ₁' hz]; exact hno
      ext u
      rw [Finset.mem_image, mem_permOrbit_iff]
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨((retStep α₁ β₁) ^ n) z, mem_permOrbit_pow _ _ n, (hstep_notB z hz_no n).symm⟩
      · rintro ⟨w, hw, rfl⟩
        rcases mem_permOrbit_iff.mp hw with ⟨n, rfl⟩
        exact mem_permOrbit_iff.mp (by rw [← hstep_notB z hz_no n]; exact mem_permOrbit_pow φU _ n)
    have hz₀_inl : ∃ v : V₁, z₀ = Sum.inl v := by
      cases z₀ with
      | inl v => exact ⟨v, rfl⟩
      | inr b => exact (hno b (mem_compSet_self α₁ β₁' (Sum.inr b))).elim
    rcases hz₀_inl with ⟨v₀, rfl⟩
    have hβ_eq : βU (Sum.inl (Sum.inl v₀)) = Sum.inl (β₁' (Sum.inl v₀)) := rfl
    have horb1 := hz_orb (Sum.inl v₀) (mem_compSet_self α₁ β₁' (Sum.inl v₀))
    have horb2 := hz_orb (β₁' (Sum.inl v₀)) (compSet_closed_beta hα₁ hβ₁' (mem_compSet_self _ _ _))
    refine ⟨?_, hz_orb⟩
    ext u
    rw [mem_compSet_iff hαU hβU, horb1, hβ_eq, horb2]
    simp only [Finset.mem_image]
    constructor
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨z, (mem_compSet_iff hα₁ hβ₁' z (Sum.inl v₀)).mpr (Or.inl hz), rfl⟩
      · exact ⟨z, (mem_compSet_iff hα₁ hβ₁' z (Sum.inl v₀)).mpr (Or.inr hz), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rcases (mem_compSet_iff hα₁ hβ₁' z (Sum.inl v₀)).mp hz with hz' | hz'
      · exact Or.inl ⟨z, hz', rfl⟩
      · exact Or.inr ⟨z, hz', rfl⟩
  refine ⟨⟨fun hdisj b hb ↦ ?_, fun hno ↦ ?_⟩, hmain⟩
  · have hz₀_inl : ∃ v : V₁, z₀ = Sum.inl v := by
      cases z₀ with
      | inl v => exact ⟨v, rfl⟩
      | inr b' => exact (hdisj (Sum.inl b') (mem_compSet_self αU βU (embB (Sum.inl b')))).elim
    rcases hz₀_inl with ⟨v₀, rfl⟩
    have hdisj_b : ∀ x : B ⊕ B, embB x ∉ compSet αU βU (Sum.inl (β₁' (Sum.inl v₀))) := by
      intro x hx
      rw [show Sum.inl (β₁' (Sum.inl v₀)) = βU (Sum.inl (Sum.inl v₀)) from rfl,
        compSet_beta hαU hβU] at hx
      exact hdisj x hx
    rcases (mem_compSet_iff hα₁ hβ₁' (Sum.inr b) (Sum.inl v₀)).mp hb with hb' | hb'
    · rcases mem_permOrbit_iff.mp hb' with ⟨n, hn⟩; exact (hno_U _ hdisj n).1 b hn
    · rcases mem_permOrbit_iff.mp hb' with ⟨n, hn⟩; exact (hno_U _ hdisj_b n).1 b hn
  · rcases (hmain hno).1 with hceq
    rintro (b | b) hx <;> rw [hceq] at hx <;> rcases Finset.mem_image.mp hx with ⟨w, hw, hw_eq⟩
    · exact hno b (by cases hw_eq; exact hw)
    · cases hw_eq

private lemma glue_inr_comp_iff {V₁ V₂ B : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype B] [DecidableEq B]
    {α₁ : Equiv.Perm (V₁ ⊕ B)} {β₁ : Equiv.Perm V₁}
    {α₂ : Equiv.Perm (V₂ ⊕ B)} {β₂ : Equiv.Perm V₂}
    (hα₁ : ∀ z, α₁ (α₁ z) = z) (hβ₁ : ∀ v, β₁ (β₁ v) = v)
    (hα₂ : ∀ z, α₂ (α₂ z) = z) (hβ₂ : ∀ v, β₂ (β₂ v) = v) (z₀ : V₂ ⊕ B) :
    ((∀ x : B ⊕ B, embB x ∉ compSet (Equiv.sumCongr α₁ α₂) (glueBeta β₁ β₂) (Sum.inr z₀)) ↔
      (∀ b : B, Sum.inr b ∉ compSet α₂ (Equiv.sumCongr β₂ 1) z₀)) ∧
    ((∀ b : B, Sum.inr b ∉ compSet α₂ (Equiv.sumCongr β₂ 1) z₀) →
      compSet (Equiv.sumCongr α₁ α₂) (glueBeta β₁ β₂) (Sum.inr z₀) =
        (compSet α₂ (Equiv.sumCongr β₂ 1) z₀).image Sum.inr ∧
      ∀ z ∈ compSet α₂ (Equiv.sumCongr β₂ 1) z₀,
        permOrbit (Equiv.sumCongr α₁ α₂ * glueBeta β₁ β₂) (Sum.inr z) =
          (permOrbit (retStep α₂ β₂) z).image Sum.inr) := by
  let e : (V₁ ⊕ B) ⊕ (V₂ ⊕ B) ≃ (V₂ ⊕ B) ⊕ (V₁ ⊕ B) := Equiv.sumComm _ _
  let αU : Equiv.Perm ((V₁ ⊕ B) ⊕ (V₂ ⊕ B)) := Equiv.sumCongr α₁ α₂
  let βU : Equiv.Perm ((V₁ ⊕ B) ⊕ (V₂ ⊕ B)) := glueBeta β₁ β₂
  let αU' : Equiv.Perm ((V₂ ⊕ B) ⊕ (V₁ ⊕ B)) := Equiv.sumCongr α₂ α₁
  let βU' : Equiv.Perm ((V₂ ⊕ B) ⊕ (V₁ ⊕ B)) := glueBeta β₂ β₁
  have hαU : ∀ u, αU (αU u) = u := by rintro (z | z) <;> simp [αU, hα₁, hα₂]
  have hβU : ∀ u, βU (βU u) = u := by
    rintro ((v | b) | (v | b)) <;> simp [βU, glueBeta, hβ₁, hβ₂]
  have hα_c : ∀ u, e (αU u) = αU' (e u) := by rintro (z | z) <;> rfl
  have hβ_c : ∀ u, e (βU u) = βU' (e u) := by rintro ((v | b) | (v | b)) <;> rfl
  have hmul_c : ∀ u, e ((αU * βU) u) = (αU' * βU') (e u) := fun u ↦ by
    simp [Equiv.Perm.mul_apply, hα_c, hβ_c]
  have hcomp_c : ∀ u, compSet αU' βU' (e u) = (compSet αU βU u).image e := by
    intro u
    unfold compSet
    rw [permOrbit_congr e hmul_c u, Finset.image_union, Finset.image_image, Finset.image_image]
    congr 1; ext y; simp [hβ_c]
  have hL := glue_inl_comp_iff hα₂ hβ₂ hα₁ hβ₁ z₀
  have hemb_c : ∀ x : B ⊕ B, e (embB x) = embB (Equiv.sumComm B B x) := by rintro (b | b) <;> rfl
  have hsc_inv : ∀ x : B ⊕ B, Equiv.sumComm B B (Equiv.sumComm B B x) = x := by
    rintro (b | b) <;> rfl
  have hiff : (∀ x : B ⊕ B, embB x ∉ compSet αU βU (Sum.inr z₀)) ↔
      (∀ x : B ⊕ B, embB x ∉ compSet αU' βU' (Sum.inl z₀)) := by
    constructor <;> intro h x hx
    · have hx1 : embB (Equiv.sumComm B B (Equiv.sumComm B B x)) ∈ compSet αU' βU' (e (Sum.inr z₀))
      := by
        rw [hsc_inv]; exact hx
      have hx2 : e (embB (Equiv.sumComm B B x)) ∈ (compSet αU βU (Sum.inr z₀)).image e := by
        rw [← hcomp_c (Sum.inr z₀), hemb_c]; exact hx1
      rcases Finset.mem_image.mp hx2 with ⟨u, hu, hu_eq⟩
      exact h (Equiv.sumComm B B x) (e.injective hu_eq ▸ hu)
    · have hx' : embB (Equiv.sumComm B B x) ∈ compSet αU' βU' (Sum.inl z₀) := by
        rw [← hemb_c, show Sum.inl z₀ = e (Sum.inr z₀) from rfl, hcomp_c]
        exact Finset.mem_image_of_mem e hx
      exact h _ hx'
  refine ⟨hiff.trans hL.1, fun hno ↦ ?_⟩
  rcases hL.2 hno with ⟨hcomp', horb'⟩
  refine ⟨?_, fun z hz ↦ ?_⟩
  · apply Finset.image_injective e.injective
    rw [← hcomp_c (Sum.inr z₀)]
    change compSet αU' βU' (Sum.inl z₀) = _
    rw [hcomp', Finset.image_image]
    rfl
  · apply Finset.image_injective e.injective
    rw [← permOrbit_congr e hmul_c (Sum.inr z)]
    change permOrbit (αU' * βU') (Sum.inl z) = _
    rw [horb' z hz, Finset.image_image]
    rfl

/-- **Tangle Gluing Factorization**: gluing two involutive half-tangles across finite nonempty
boundary `B` factors `loopTerm` into the product of the two interior `closedPart` factors and the
boundary return contraction. -/
theorem loopTerm_glue {V₁ V₂ B : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype B] [DecidableEq B] [Nonempty B]
    {α₁ : Equiv.Perm (V₁ ⊕ B)} {β₁ : Equiv.Perm V₁} {w₁ : V₁ → ℤ}
    (hα₁ : ∀ z, α₁ (α₁ z) = z) (hβ₁ : ∀ v, β₁ (β₁ v) = v)
    {α₂ : Equiv.Perm (V₂ ⊕ B)} {β₂ : Equiv.Perm V₂} {w₂ : V₂ → ℤ}
    (hα₂ : ∀ z, α₂ (α₂ z) = z) (hβ₂ : ∀ v, β₂ (β₂ v) = v) :
    loopTerm (Equiv.sumCongr α₁ α₂) (glueBeta β₁ β₂)
        (Sum.elim (Sum.elim w₁ 0) (Sum.elim w₂ 0)) =
      closedPart α₁ β₁ w₁ * closedPart α₂ β₂ w₂ *
        loopTerm (Equiv.sumCongr (retBdry α₁ β₁ hα₁ hβ₁) (retBdry α₂ β₂ hα₂ hβ₂))
          (Equiv.sumComm B B) (Sum.elim (bdryWeight α₂ β₂ w₂) (bdryWeight α₁ β₁ w₁)) := by
  let αU : Equiv.Perm ((V₁ ⊕ B) ⊕ (V₂ ⊕ B)) := Equiv.sumCongr α₁ α₂
  let βU : Equiv.Perm ((V₁ ⊕ B) ⊕ (V₂ ⊕ B)) := glueBeta β₁ β₂
  let wU : ((V₁ ⊕ B) ⊕ (V₂ ⊕ B)) → ℤ := Sum.elim (Sum.elim w₁ 0) (Sum.elim w₂ 0)
  let π₁ := retBdry α₁ β₁ hα₁ hβ₁
  let π₂ := retBdry α₂ β₂ hα₂ hβ₂
  let w'₁ := bdryWeight α₁ β₁ w₁
  let w'₂ := bdryWeight α₂ β₂ w₂
  let φU := αU * βU
  let αB : Equiv.Perm (B ⊕ B) := Equiv.sumCongr π₁ π₂
  let βB : Equiv.Perm (B ⊕ B) := Equiv.sumComm B B
  let wB : B ⊕ B → ℤ := Sum.elim w'₂ w'₁
  have hαU : ∀ u, αU (αU u) = u := by rintro (z | z) <;> simp [αU, hα₁, hα₂]
  have hβU : ∀ u, βU (βU u) = u := by
    rintro ((v | b) | (v | b)) <;> simp [βU, glueBeta, hβ₁, hβ₂]
  have hαB : ∀ x, αB (αB x) = x := by rintro (b | b) <;> simp [αB, π₁, π₂, retBdry_involution]
  have hβB : ∀ x, βB (βB x) = x := by rintro (b | b) <;> simp [βB]
  have hk_inl (b : B) : ∀ j : ℕ, 1 ≤ j → j ≤ retTime α₂ β₂ b →
      (φU ^ j) (embB (Sum.inl b)) = Sum.inr (((retStep α₂ β₂) ^ j) (Sum.inr b)) := by
    intro j hj1 hj2; induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero => simp [φU, αU, βU, glueBeta, embB, retStep]
      | succ j =>
        have hj_lt : j + 1 < retTime α₂ β₂ b := by omega
        rcases retTime_lt_isLeft α₂ β₂ b (by omega) hj_lt with ⟨v, hv⟩
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) hj_lt.le, hv]
        change Sum.inr (retStep α₂ β₂ (Sum.inl v)) =
          Sum.inr (((retStep α₂ β₂) ^ (j + 1 + 1)) (Sum.inr b))
        rw [← hv, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hk_inr (b : B) : ∀ j : ℕ, 1 ≤ j → j ≤ retTime α₁ β₁ b →
      (φU ^ j) (embB (Sum.inr b)) = Sum.inl (((retStep α₁ β₁) ^ j) (Sum.inr b)) := by
    intro j hj1 hj2; induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero => simp [φU, αU, βU, glueBeta, embB, retStep]
      | succ j =>
        have hj_lt : j + 1 < retTime α₁ β₁ b := by omega
        rcases retTime_lt_isLeft α₁ β₁ b (by omega) hj_lt with ⟨v, hv⟩
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) hj_lt.le, hv]
        change Sum.inl (retStep α₁ β₁ (Sum.inl v)) =
          Sum.inl (((retStep α₁ β₁) ^ (j + 1 + 1)) (Sum.inr b))
        rw [← hv, ← Equiv.Perm.mul_apply, ← pow_succ']
  let kG : B ⊕ B → ℕ := Sum.elim (retTime α₂ β₂) (retTime α₁ β₁)
  have hkG_pos (x : B ⊕ B) : 1 ≤ kG x := by
    cases x <;> [exact retTime_pos α₂ β₂ _; exact retTime_pos α₁ β₁ _]
  have hnotG (x : B ⊕ B) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < kG x) (y : B ⊕ B) :
      (φU ^ j) (embB x) ≠ embB y := by
    cases x with
    | inl b =>
      rw [hk_inl b j hj1 hj2.le]
      rcases retTime_lt_isLeft α₂ β₂ b hj1 hj2 with ⟨v, hv⟩
      rw [hv]; rcases y with b' | b' <;> intro h <;> cases h
    | inr b =>
      rw [hk_inr b j hj1 hj2.le]
      rcases retTime_lt_isLeft α₁ β₁ b hj1 hj2 with ⟨v, hv⟩
      rw [hv]; rcases y with b' | b' <;> intro h <;> cases h
  have hretG (x : B ⊕ B) : (φU ^ (kG x)) (embB x) = embB ((αB * βB) x) := by
    cases x with
    | inl b => rw [show kG (Sum.inl b) = retTime α₂ β₂ b from rfl,
        hk_inl b _ (retTime_pos α₂ β₂ b) le_rfl, retStep_pow_retTime]; rfl
    | inr b => rw [show kG (Sum.inr b) = retTime α₁ β₁ b from rfl,
        hk_inr b _ (retTime_pos α₁ β₁ b) le_rfl, retStep_pow_retTime]; rfl
  have hseg_wG (x : B ⊕ B) : ∑ j ∈ Finset.range (kG x), wU ((φU ^ j) (embB x)) = wB x := by
    have h0 : (0 : ℕ) ∈ Finset.range (kG x) := Finset.mem_range.mpr (hkG_pos x)
    rw [← Finset.add_sum_erase _ _ h0,
      show wU ((φU ^ 0) (embB x)) = 0 from by cases x <;> simp [wU, embB], zero_add,
      show (Finset.range (kG x)).erase 0 = Finset.Ico 1 (kG x) from by
        ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega]
    cases x with
    | inl b =>
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj; rw [hk_inl b j hj.1 hj.2.le]
      rcases retTime_lt_isLeft α₂ β₂ b hj.1 hj.2 with ⟨v, hv⟩; rw [hv]; rfl
    | inr b =>
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj; rw [hk_inr b j hj.1 hj.2.le]
      rcases retTime_lt_isLeft α₁ β₁ b hj.1 hj.2 with ⟨v, hv⟩; rw [hv]; rfl
  rcases bipartite_segment_quotient hαU hβU hαB hβB embB embB_injective
      (Or.inl (by rintro (b | b) <;> rfl)) kG hkG_pos hnotG hretG hseg_wG with
    ⟨_, _, hCB_eq, hCB_inj, hCB_cusp⟩
  let CB := (loopComps αU βU).filter fun K ↦ ∃ x : B ⊕ B, embB x ∈ K
  let C1 := (loopComps αU βU).filter fun K ↦
    (∀ x : B ⊕ B, embB x ∉ K) ∧ ∃ z : V₁ ⊕ B, Sum.inl z ∈ K
  let C2 := (loopComps αU βU).filter fun K ↦
    (∀ x : B ⊕ B, embB x ∉ K) ∧ ∃ z : V₂ ⊕ B, Sum.inr z ∈ K
  have hC1_eq : C1 = (intComps α₁ β₁).image (Finset.image Sum.inl) := by
    ext K; simp only [C1, intComps, loopComps, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u, rfl⟩, hno, z, hz⟩
      rw [← compSet_eq_of_mem hαU hβU hz] at hno ⊢
      have hgl := glue_inl_comp_iff hα₁ hβ₁ hα₂ hβ₂ z
      exact ⟨_, ⟨⟨z, rfl⟩, hgl.1.mp hno⟩, (hgl.2 (hgl.1.mp hno)).1.symm⟩
    · rintro ⟨_, ⟨⟨z, rfl⟩, hno1⟩, rfl⟩
      have hgl := glue_inl_comp_iff hα₁ hβ₁ hα₂ hβ₂ z
      refine ⟨⟨Sum.inl z, (hgl.2 hno1).1⟩, ?_, z,
        Finset.mem_image_of_mem Sum.inl (mem_compSet_self _ _ z)⟩
      rw [← (hgl.2 hno1).1]; exact hgl.1.mpr hno1
  have hC2_eq : C2 = (intComps α₂ β₂).image (Finset.image Sum.inr) := by
    ext K; simp only [C2, intComps, loopComps, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u, rfl⟩, hno, z, hz⟩
      rw [← compSet_eq_of_mem hαU hβU hz] at hno ⊢
      have hgl := glue_inr_comp_iff hα₁ hβ₁ hα₂ hβ₂ z
      exact ⟨_, ⟨⟨z, rfl⟩, hgl.1.mp hno⟩, (hgl.2 (hgl.1.mp hno)).1.symm⟩
    · rintro ⟨_, ⟨⟨z, rfl⟩, hno2⟩, rfl⟩
      have hgl := glue_inr_comp_iff hα₁ hβ₁ hα₂ hβ₂ z
      refine ⟨⟨Sum.inr z, (hgl.2 hno2).1⟩, ?_, z,
        Finset.mem_image_of_mem Sum.inr (mem_compSet_self _ _ z)⟩
      rw [← (hgl.2 hno2).1]; exact hgl.1.mpr hno2
  have hC1_cusp : ∀ K₁ ∈ intComps α₁ β₁,
      loopCuspAbs αU βU wU (K₁.image Sum.inl) =
        loopCuspAbs α₁ (Equiv.sumCongr β₁ 1) (Sum.elim w₁ 0) K₁ := by
    intro K₁ hK₁; rw [intComps, Finset.mem_filter] at hK₁
    rcases Finset.mem_image.mp hK₁.1 with ⟨z₀, _, rfl⟩
    have hgl := glue_inl_comp_iff hα₁ hβ₁ hα₂ hβ₂ z₀
    unfold loopCuspAbs; rw [Finset.sup_image]
    refine Finset.sup_congr rfl fun z hz ↦ ?_
    simp only [Function.comp_apply]
    rw [(hgl.2 hK₁.2).2 z hz, Finset.sum_image (fun a _ b _ hab ↦ Sum.inl.inj hab)]; rfl
  have hC2_cusp : ∀ K₂ ∈ intComps α₂ β₂,
      loopCuspAbs αU βU wU (K₂.image Sum.inr) =
        loopCuspAbs α₂ (Equiv.sumCongr β₂ 1) (Sum.elim w₂ 0) K₂ := by
    intro K₂ hK₂; rw [intComps, Finset.mem_filter] at hK₂
    rcases Finset.mem_image.mp hK₂.1 with ⟨z₀, _, rfl⟩
    have hgl := glue_inr_comp_iff hα₁ hβ₁ hα₂ hβ₂ z₀
    unfold loopCuspAbs; rw [Finset.sup_image]
    refine Finset.sup_congr rfl fun z hz ↦ ?_
    simp only [Function.comp_apply]
    rw [(hgl.2 hK₂.2).2 z hz, Finset.sum_image (fun a _ b _ hab ↦ Sum.inr.inj hab)]; rfl
  have hdisj_B1 : Disjoint CB C1 := Finset.disjoint_filter.mpr fun _ _ ⟨x, hx⟩ h2 ↦ h2.1 x hx
  have hdisj_B2 : Disjoint CB C2 := Finset.disjoint_filter.mpr fun _ _ ⟨x, hx⟩ h2 ↦ h2.1 x hx
  have hdisj_12 : Disjoint C1 C2 := by
    rw [hC1_eq, hC2_eq, Finset.disjoint_left]; intro K h1 h2
    rcases Finset.mem_image.mp h1 with ⟨K₁, hK₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨K₂, _, heq⟩
    rw [intComps, Finset.mem_filter] at hK₁
    rcases Finset.mem_image.mp hK₁.1 with ⟨z, _, rfl⟩
    have hmem : Sum.inl z ∈ K₂.image Sum.inr :=
      heq ▸ Finset.mem_image_of_mem Sum.inl (mem_compSet_self _ _ z)
    rcases Finset.mem_image.mp hmem with ⟨_, _, hcon⟩; cases hcon
  have hcov : CB ∪ C1 ∪ C2 = loopComps αU βU := by
    ext K; simp only [Finset.mem_union, CB, C1, C2, Finset.mem_filter]
    refine ⟨fun h ↦ by rcases h with (h | h) | h <;> exact h.1, fun hK ↦ ?_⟩
    by_cases hB : ∃ x : B ⊕ B, embB x ∈ K
    · exact Or.inl (Or.inl ⟨hK, hB⟩)
    · push Not at hB; rcases Finset.mem_image.mp hK with ⟨u, _, rfl⟩
      cases u with
      | inl z => exact Or.inl (Or.inr ⟨hK, hB, z, mem_compSet_self _ _ _⟩)
      | inr z => exact Or.inr ⟨hK, hB, z, mem_compSet_self _ _ _⟩
  have hCB_pos : 1 ≤ CB.card := by
    obtain ⟨b⟩ := ‹Nonempty B›
    exact Finset.card_pos.mpr ⟨compSet αU βU (embB (Sum.inl b)), Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ⟨Sum.inl b, mem_compSet_self _ _ _⟩⟩⟩
  have hcard_U : (loopComps αU βU).card - 1 =
      (intComps α₁ β₁).card + (intComps α₂ β₂).card + ((loopComps αB βB).card - 1) := by
    have hcard_cov : (loopComps αU βU).card = CB.card + C1.card + C2.card := by
      rw [← hcov, Finset.card_union_of_disjoint
          (Finset.disjoint_union_left.mpr ⟨hdisj_B2, hdisj_12⟩),
        Finset.card_union_of_disjoint hdisj_B1]
    have hc1 : C1.card = (intComps α₁ β₁).card := by
      rw [hC1_eq, Finset.card_image_of_injective _ (Finset.image_injective Sum.inl_injective)]
    have hc2 : C2.card = (intComps α₂ β₂).card := by
      rw [hC2_eq, Finset.card_image_of_injective _ (Finset.image_injective Sum.inr_injective)]
    have hcb : (loopComps αB βB).card = CB.card := by
      rw [hCB_eq, Finset.card_image_of_injOn hCB_inj]
    omega
  have hprod_U :
      ∏ K ∈ loopComps αU βU, arrowVar (loopCuspAbs αU βU wU K / 2) =
        (∏ K₁ ∈ intComps α₁ β₁,
            arrowVar (loopCuspAbs α₁ (Equiv.sumCongr β₁ 1) (Sum.elim w₁ 0) K₁ / 2)) *
        (∏ K₂ ∈ intComps α₂ β₂,
            arrowVar (loopCuspAbs α₂ (Equiv.sumCongr β₂ 1) (Sum.elim w₂ 0) K₂ / 2)) *
        (∏ KB ∈ loopComps αB βB, arrowVar (loopCuspAbs αB βB wB KB / 2)) := by
    rw [← hcov, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_B2, hdisj_12⟩),
      Finset.prod_union hdisj_B1]
    have hp1 : ∏ K ∈ C1, arrowVar (loopCuspAbs αU βU wU K / 2) =
        ∏ K₁ ∈ intComps α₁ β₁,
          arrowVar (loopCuspAbs α₁ (Equiv.sumCongr β₁ 1) (Sum.elim w₁ 0) K₁ / 2) := by
      rw [hC1_eq, Finset.prod_image (fun _ _ _ _ h ↦ Finset.image_injective Sum.inl_injective h)]
      exact Finset.prod_congr rfl fun K₁ hK₁ ↦ by rw [hC1_cusp K₁ hK₁]
    have hp2 : ∏ K ∈ C2, arrowVar (loopCuspAbs αU βU wU K / 2) =
        ∏ K₂ ∈ intComps α₂ β₂,
          arrowVar (loopCuspAbs α₂ (Equiv.sumCongr β₂ 1) (Sum.elim w₂ 0) K₂ / 2) := by
      rw [hC2_eq, Finset.prod_image (fun _ _ _ _ h ↦ Finset.image_injective Sum.inr_injective h)]
      exact Finset.prod_congr rfl fun K₂ hK₂ ↦ by rw [hC2_cusp K₂ hK₂]
    have hpB : ∏ KB ∈ loopComps αB βB, arrowVar (loopCuspAbs αB βB wB KB / 2) =
        ∏ K ∈ CB, arrowVar (loopCuspAbs αU βU wU K / 2) := by
      rw [hCB_eq, Finset.prod_image hCB_inj]
      exact Finset.prod_congr rfl fun K hK ↦ by rw [hCB_cusp K hK]
    rw [hp1, hp2, ← hpB]; ring
  change loopTerm αU βU wU = closedPart α₁ β₁ w₁ * closedPart α₂ β₂ w₂ * loopTerm αB βB wB
  unfold loopTerm closedPart
  rw [hcard_U, pow_add, pow_add, map_mul, map_mul, hprod_U]; ring

end TangleGlue

end Bipartite

end KnotTheory.Virtual
