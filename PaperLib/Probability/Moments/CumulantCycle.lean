module

public import PaperLib.Probability.CentralLimitTheorem.JointCumulant
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Sign
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Cyclic Cauchy Identities and Determinantal Edge-Indicator Joint Cumulants

Full-support cycles, the cyclic Cauchy rational identity (`3 ≤ card ι`), principal-minor
expansions (`det (1 + B)`), the determinantal generating polynomial, Stirling
cancellation, and exact single-cycle joint cumulant formulas with shift invariance.

## Main declarations

* `ProbabilityTheory.fullCycles`, `ProbabilityTheory.mem_fullCycles`,
  `ProbabilityTheory.fullCycles_eq_empty_of_card_le_one`, `ProbabilityTheory.singleOrbitPerms`,
  `ProbabilityTheory.mem_fullCycles_iff_isCycleOn`, `ProbabilityTheory.card_singleOrbitPerms`,
  `ProbabilityTheory.card_fullCycles`.
* `ProbabilityTheory.cauchy_cycle_identity`, `ProbabilityTheory.cauchy_cycle_identity_fin`,
  `ProbabilityTheory.cauchy_cycle_identity_fin3_witness`.
* `ProbabilityTheory.det_one_add_eq_sum_submatrix`,
  `ProbabilityTheory.det_one_add_diagonal_mul_eq_sum_submatrix`,
  `ProbabilityTheory.integrable_finset_prod_of_mem_zero_one`,
  `ProbabilityTheory.integral_prod_one_add_mul_eq_det`,
  `ProbabilityTheory.integral_prod_one_add_mul_eq_det_of_zero_one`.
* `ProbabilityTheory.sum_finpartition_neg_one_pow_factorial_card_eq`,
  `ProbabilityTheory.sum_stirlingSecond_mul_neg_one_pow_factorial`,
  `ProbabilityTheory.jointCumulant_eq_sum_singleOrbitPerms`,
  `ProbabilityTheory.jointCumulant_eq_sum_fullCycles`, `ProbabilityTheory.jointCumulant_sub_const`,
  `ProbabilityTheory.jointCumulant_sub_const_eq_sum_fullCycles`,
  `ProbabilityTheory.exists_det_indicator_cumulant_fin2_witness`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Nat

namespace ProbabilityTheory

/-! ### 1. Full-Support Cycles, Single-Orbit Permutations, and Insertion Bijection -/

section FullCycles

/-- Full-support cycles on `α`: permutations `σ` with `σ.IsCycle` and `σ.support.card =
Fintype.card α` (empty when `Fintype.card α ≤ 1`). -/
noncomputable def fullCycles (α : Type*) [Fintype α] [DecidableEq α] : Finset (Equiv.Perm α) := by
  classical exact Finset.univ.filter fun σ ↦ σ.IsCycle ∧ σ.support.card = Fintype.card α

/-- Unfolding identity for `ProbabilityTheory.fullCycles`. -/
theorem fullCycles_def (α : Type*) [Fintype α] [DecidableEq α] : fullCycles α = by
    classical exact Finset.univ.filter fun σ ↦ σ.IsCycle ∧ σ.support.card = Fintype.card α := rfl

@[simp, grind =] theorem mem_fullCycles {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} : σ ∈ fullCycles α ↔ σ.IsCycle ∧ σ.support.card = Fintype.card α := by
  classical simp only [fullCycles, Finset.mem_filter, Finset.mem_univ, true_and]

/-- When `Fintype.card α ≤ 1`, `fullCycles α` is empty. -/
theorem fullCycles_eq_empty_of_card_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α ≤ 1) : fullCycles α = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro σ hσ
  obtain ⟨hcyc, hsup⟩ := mem_fullCycles.mp hσ; have := hcyc.two_le_card_support; omega

/-- Permutations acting transitively in a single orbit on `α` (`σ.IsCycleOn Set.univ`), coinciding
with `fullCycles α` for `2 ≤ Fintype.card α` and `{1}` for `Fintype.card α ≤ 1`. -/
noncomputable def singleOrbitPerms (α : Type*) [Fintype α] [DecidableEq α] :
    Finset (Equiv.Perm α) := by
  classical exact Finset.univ.filter fun σ ↦ σ.IsCycleOn Set.univ

/-- Unfolding identity for `ProbabilityTheory.singleOrbitPerms`. -/
theorem singleOrbitPerms_def (α : Type*) [Fintype α] [DecidableEq α] :
    singleOrbitPerms α = by classical exact Finset.univ.filter fun σ ↦ σ.IsCycleOn Set.univ := rfl

@[simp, grind =] theorem mem_singleOrbitPerms {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} : σ ∈ singleOrbitPerms α ↔ σ.IsCycleOn Set.univ := by
  classical simp only [singleOrbitPerms, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For `2 ≤ Fintype.card α`, `σ ∈ fullCycles α ↔ σ.IsCycleOn Set.univ`. -/
theorem mem_fullCycles_iff_isCycleOn {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) {σ : Equiv.Perm α} :
    σ ∈ fullCycles α ↔ σ.IsCycleOn Set.univ := by
  rw [mem_fullCycles]; constructor
  · rintro ⟨hcyc, hsup⟩
    have huniv : σ.support = Finset.univ := Finset.eq_univ_of_card _ hsup
    refine ⟨Set.bijOn_univ.mpr σ.bijective, fun x _ y _ ↦ hcyc.sameCycle ?_ ?_⟩ <;>
      exact Equiv.Perm.mem_support.mp (huniv ▸ Finset.mem_univ _)
  · intro hon; have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne α
    have hnt : (Set.univ : Set α).Nontrivial := ⟨x₀, Set.mem_univ _, y₀, Set.mem_univ _, hxy₀⟩
    have hsup : σ.support = Finset.univ := by
      ext x; simp [Equiv.Perm.mem_support, hon.apply_ne hnt (Set.mem_univ x)]
    exact ⟨Equiv.Perm.isCycle_iff_exists_isCycleOn.mpr
      ⟨Set.univ, hnt, hon, fun _ _ ↦ Set.mem_univ _⟩, by rw [hsup, card_univ]⟩

/-- For `2 ≤ Fintype.card α`, `singleOrbitPerms α = fullCycles α`. -/
theorem singleOrbitPerms_eq_fullCycles {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) : singleOrbitPerms α = fullCycles α := by
  ext σ; rw [mem_singleOrbitPerms, mem_fullCycles_iff_isCycleOn hcard]

private def extendFix {α : Type*} [DecidableEq α] (a : α)
    (τ : Equiv.Perm {x : α // x ≠ a}) : Equiv.Perm α where
  toFun x := if hx : x = a then a else (τ ⟨x, hx⟩).1
  invFun x := if hx : x = a then a else (τ⁻¹ ⟨x, hx⟩).1
  left_inv x := by
    by_cases hx : x = a
    · simp [hx]
    · dsimp only; rw [dite_eq_right hx, dite_eq_right (τ ⟨x, hx⟩).2]; simp
  right_inv x := by
    by_cases hx : x = a
    · simp [hx]
    · dsimp only; rw [dite_eq_right hx, dite_eq_right (τ⁻¹ ⟨x, hx⟩).2]; simp

@[simp] private lemma extendFix_self {α : Type*} [DecidableEq α] (a : α)
    (τ : Equiv.Perm {x : α // x ≠ a}) : extendFix a τ a = a := by simp [extendFix]

private lemma extendFix_of_ne {α : Type*} [DecidableEq α] (a : α)
    (τ : Equiv.Perm {x : α // x ≠ a}) {x : α} (hx : x ≠ a) :
    extendFix a τ x = (τ ⟨x, hx⟩).1 := by simp [extendFix, hx]

private def insertCycle {α : Type*} [DecidableEq α] (a : α)
    (τ : Equiv.Perm {x : α // x ≠ a}) (u : {x : α // x ≠ a}) : Equiv.Perm α :=
  extendFix a τ * Equiv.swap a u.1

private lemma insertCycle_apply_self {α : Type*} [DecidableEq α] (a : α)
    (τ : Equiv.Perm {x : α // x ≠ a}) (u : {x : α // x ≠ a}) :
    insertCycle a τ u a = (τ u).1 := by simp [insertCycle, extendFix_of_ne a τ u.2]

private lemma insertCycle_apply_target {α : Type*} [DecidableEq α] (a : α)
    (τ : Equiv.Perm {x : α // x ≠ a}) (u : {x : α // x ≠ a}) :
    insertCycle a τ u u.1 = a := by simp [insertCycle]

private lemma insertCycle_apply_of_ne {α : Type*} [DecidableEq α] (a : α)
    (τ : Equiv.Perm {x : α // x ≠ a}) (u : {x : α // x ≠ a}) {x : α}
    (hxa : x ≠ a) (hxu : x ≠ u.1) : insertCycle a τ u x = (τ ⟨x, hxa⟩).1 := by
  simp [insertCycle, Equiv.swap_apply_of_ne_of_ne hxa hxu, extendFix_of_ne a τ hxa]

private lemma isCycleOn_pow_inj {β : Type*} [Fintype β]
    {ρ : Equiv.Perm β} (hρ : ρ.IsCycleOn Set.univ) (b : β) :
    Function.Injective (fun j : Fin (Fintype.card β) ↦ (ρ ^ j.1) b) := by
  classical
  have haux : ∀ j₁ j₂ : Fin (Fintype.card β), j₁.1 ≤ j₂.1 →
      (ρ ^ j₁.1) b = (ρ ^ j₂.1) b → j₁ = j₂ := fun j₁ j₂ hle hjeq ↦ by
    rcases eq_or_lt_of_le hle with h | hlt
    · exact Fin.ext h
    · have heq : (ρ ^ (j₂.1 - j₁.1)) b = b := (ρ ^ j₁.1).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle]; exact hjeq.symm)
      have hdvd : (Finset.univ : Finset β).card ∣ (j₂.1 - j₁.1) :=
        (Finset.coe_univ (α := β) ▸ hρ).pow_apply_eq (Finset.mem_univ b) |>.mp heq
      rw [Finset.card_univ] at hdvd; exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  intro j₁ j₂ hjeq; rcases le_total j₁.1 j₂.1 with hle | hle
  exacts [haux j₁ j₂ hle hjeq, (haux j₂ j₁ hle hjeq.symm).symm]

private lemma insertCycle_isCycleOn {α : Type*} [Finite α] [DecidableEq α] (a : α)
    {τ : Equiv.Perm {x : α // x ≠ a}} (hτ : τ.IsCycleOn Set.univ) (u : {x : α // x ≠ a}) :
    (insertCycle a τ u).IsCycleOn Set.univ := by
  cases nonempty_fintype α
  have hcardT : 0 < Fintype.card {x : α // x ≠ a} := Fintype.card_pos_iff.mpr ⟨u⟩
  have hpow_ne : ∀ {j : ℕ}, 1 ≤ j → j < Fintype.card {x : α // x ≠ a} → (τ ^ j) u ≠ u :=
    fun hj1 hjlt heq ↦ by
      have hdvd := ((Finset.coe_univ (α := {x : α // x ≠ a}) ▸ hτ).pow_apply_eq
        (Finset.mem_univ u)).mp heq
      rw [Finset.card_univ] at hdvd; exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hpow_step : ∀ j : ℕ, 1 ≤ j → j ≤ Fintype.card {x : α // x ≠ a} →
      ((insertCycle a τ u) ^ j) a = ((τ ^ j) u).1 := fun j ↦ by
    induction j with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk; rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
      · simp [insertCycle_apply_self]
      · rw [pow_succ', Equiv.Perm.mul_apply, ih hk0 (by omega),
          insertCycle_apply_of_ne a τ u ((τ ^ k) u).2
            (fun h ↦ hpow_ne hk0 (by omega) (Subtype.ext h)), pow_succ', Equiv.Perm.mul_apply]
  have hsame : ∀ x : α, (insertCycle a τ u).SameCycle a x := fun x ↦ by
    by_cases hxa : x = a
    · subst hxa; exact Equiv.Perm.SameCycle.rfl
    · obtain ⟨j, hj⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨isCycleOn_pow_inj hτ u, Fintype.card_fin _⟩).2 ⟨x, hxa⟩
      rcases eq_or_lt_of_le (Nat.zero_le j.1) with hj0 | hjpos
      · have hTpow := ((Finset.coe_univ (α := {x : α // x ≠ a}) ▸ hτ).pow_apply_eq
          (Finset.mem_univ u)).mpr
          (by simp : (Finset.univ : Finset {x : α // x ≠ a}).card ∣ Fintype.card {x : α // x ≠ a})
        have hyu : u = ⟨x, hxa⟩ := by simpa [← hj0] using hj
        exact ⟨Fintype.card {x : α // x ≠ a}, by
          rw [zpow_natCast, hpow_step _ hcardT le_rfl, hTpow, hyu]⟩
      · exact ⟨j.1, by rw [zpow_natCast, hpow_step j.1 hjpos j.2.le]; exact congrArg Subtype.val hj⟩
  exact ⟨Set.bijOn_univ.mpr (insertCycle a τ u).bijective,
    fun x _ y _ ↦ (hsame x).symm.trans (hsame y)⟩

private noncomputable def cycleInsertEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (ha : 2 ≤ Fintype.card α) :
    singleOrbitPerms {x : α // x ≠ a} × {x : α // x ≠ a} ≃ singleOrbitPerms α where
  toFun p := ⟨insertCycle a p.1.1 p.2,
    mem_singleOrbitPerms.mpr (insertCycle_isCycleOn a (mem_singleOrbitPerms.mp p.1.2) p.2)⟩
  invFun σ :=
    let hσ : σ.1.IsCycleOn Set.univ := mem_singleOrbitPerms.mp σ.2
    have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hnt : (Set.univ : Set α).Nontrivial :=
      let ⟨x, y, hxy⟩ := exists_pair_ne α; ⟨x, Set.mem_univ _, y, Set.mem_univ _, hxy⟩
    have hσa : σ.1 a ≠ a := hσ.apply_ne hnt (Set.mem_univ a)
    let u : {x : α // x ≠ a} := ⟨σ.1⁻¹ a, fun h ↦ hσa (by simpa using (congrArg σ.1 h).symm)⟩
    let τ' : Equiv.Perm α := σ.1 * Equiv.swap a u.1
    have hτ'a : τ' a = a := by simp [τ', u]
    let τ : Equiv.Perm {x : α // x ≠ a} := τ'.subtypePerm fun x ↦ by
      rw [ne_eq, ne_eq, not_iff_not]
      exact ⟨fun h ↦ τ'.injective (h.trans hτ'a.symm), fun h ↦ h ▸ hτ'a⟩
    have hτ_cyc : τ.IsCycleOn Set.univ := by
      let n := Fintype.card α; have hinj := isCycleOn_pow_inj hσ a
      have hsurj := ((Fintype.bijective_iff_injective_and_card
        (fun j : Fin n ↦ (σ.1 ^ j.1) a)).mpr ⟨hinj, Fintype.card_fin _⟩).2
      have hσn : (σ.1 ^ n) a = a :=
        ((Finset.coe_univ (α := α) ▸ hσ).pow_apply_eq (Finset.mem_univ a)).mpr (by simp [n])
      have hlast : (σ.1 ^ (n - 1)) a = u.1 := σ.1.injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', show n - 1 + 1 = n by omega, hσn]; simp [u])
      have hτ_pow : ∀ k : ℕ, k ≤ n - 2 → ((τ ^ k) ⟨σ.1 a, hσa⟩).1 = (σ.1 ^ (k + 1)) a := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hne_a : (σ.1 ^ (k + 1)) a ≠ a := fun h ↦ by
            have h0 := congrArg Fin.val (@hinj ⟨k + 1, by omega⟩ ⟨0, by omega⟩ (by simpa using h))
            dsimp only at h0; omega
          have hne_u : (σ.1 ^ (k + 1)) a ≠ u.1 := fun h ↦ by
            have h1 := congrArg Fin.val
              (@hinj ⟨k + 1, by omega⟩ ⟨n - 1, by omega⟩ (h.trans hlast.symm))
            dsimp only at h1; omega
          rw [pow_succ', Equiv.Perm.mul_apply]
          change τ' ((τ ^ k) ⟨σ.1 a, hσa⟩).1 = (σ.1 ^ (k + 1 + 1)) a
          rw [ih (by omega)]; dsimp [τ']; rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_u,
            ← Equiv.Perm.mul_apply, ← pow_succ']
      have hfrom : ∀ z : {x : α // x ≠ a}, τ.SameCycle ⟨σ.1 a, hσa⟩ z := fun z ↦ by
        obtain ⟨j, hj⟩ := hsurj z.1; dsimp only at hj
        have hj0 : j.1 ≠ 0 := fun h0 ↦ z.2 (by simpa [h0] using hj.symm)
        exact ⟨(j.1 - 1 : ℕ), Subtype.ext (by
          rw [zpow_natCast, hτ_pow (j.1 - 1) (by omega),
            Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0), hj])⟩
      exact ⟨Set.bijOn_univ.mpr τ.bijective, fun x _ y _ ↦ (hfrom x).symm.trans (hfrom y)⟩
    (⟨τ, mem_singleOrbitPerms.mpr hτ_cyc⟩, u)
  left_inv p := by
    rcases p with ⟨⟨τ, _⟩, u⟩
    have hinv : (insertCycle a τ u)⁻¹ a = u.1 :=
      (insertCycle a τ u).injective (by simp [insertCycle_apply_target])
    ext1
    · ext1; ext x; simp only [Equiv.Perm.subtypePerm_apply]
      rw [hinv]; dsimp [insertCycle]; simp [extendFix_of_ne a τ x.2]
    · exact Subtype.ext hinv
  right_inv σ := by
    ext1; ext x; dsimp [insertCycle]
    change (if hx : (Equiv.swap a (σ.1⁻¹ a)) x = a then a else
      ((σ.1 * Equiv.swap a (σ.1⁻¹ a)).subtypePerm _ ⟨_, hx⟩).1) = σ.1 x
    split_ifs with hx
    · have hxa : x = σ.1⁻¹ a := by simpa using congrArg (Equiv.swap a (σ.1⁻¹ a)) hx
      subst hxa; simp
    · simp only [Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply]
      change (σ.1 * Equiv.swap a (σ.1⁻¹ a)) ((Equiv.swap a (σ.1⁻¹ a)) x) = σ.1 x
      rw [← Equiv.Perm.mul_apply, mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Exact cardinality of `singleOrbitPerms α`: `(Fintype.card α - 1)!` for `1 ≤ Fintype.card α`. -/
theorem card_singleOrbitPerms {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ n : ℕ, Fintype.card α = n → 1 ≤ n → (singleOrbitPerms α).card = (n - 1)!
  | 0, _, hn => by omega
  | 1, _, _ => by
    have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have huniv : singleOrbitPerms α = {1} := by
      ext σ; rw [mem_singleOrbitPerms, Subsingleton.elim σ 1, Equiv.Perm.isCycleOn_one]
      simp [Set.subsingleton_of_subsingleton]
    rw [huniv, Finset.card_singleton]; rfl
  | m + 2, hn, _ => by
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    let T := {x : α // x ≠ a}
    have hcardT : Fintype.card T = m + 1 := by rw [Fintype.card_subtype_compl, hn]; simp
    have heq := Fintype.card_congr (cycleInsertEquiv a (by omega)).symm
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe,
      card_singleOrbitPerms (α := T) (m + 1) hcardT (by omega), hcardT] at heq
    rw [heq, show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega,
      Nat.factorial_succ, mul_comm]

/-- Exact cardinality of `fullCycles α` for `2 ≤ Fintype.card α`: `(Fintype.card α - 1)!`. -/
theorem card_fullCycles {α : Type*} [Fintype α] [DecidableEq α] (hcard : 2 ≤ Fintype.card α) :
    (fullCycles α).card = (Fintype.card α - 1)! := by
  rw [← singleOrbitPerms_eq_fullCycles hcard]
  exact card_singleOrbitPerms (Fintype.card α) rfl (by omega)
end FullCycles
/-! ### 2. Cyclic Cauchy Rational Identity -/
section CauchyCycleIdentity
/-- **Cyclic Cauchy rational identity**: over any field `𝕂`, for
`3 ≤ Fintype.card ι` and injective `z : ι → 𝕂`,
`∑ σ ∈ fullCycles ι, ∏ r : ι, (z r - z (σ r))⁻¹ = 0`. -/
theorem cauchy_cycle_identity {𝕂 ι : Type*} [Field 𝕂] [Fintype ι] [DecidableEq ι]
    (hcard : 3 ≤ Fintype.card ι) {z : ι → 𝕂} (hz : Function.Injective z) :
    ∑ σ ∈ fullCycles ι, ∏ r : ι, (z r - z (σ r))⁻¹ = 0 := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  let T := {x : ι // x ≠ a}
  have hcardT : 2 ≤ Fintype.card T := by rw [Fintype.card_subtype_compl]; simp; omega
  have : Nontrivial T := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne T
  have hntT : (Set.univ : Set T).Nontrivial := ⟨x₀, Set.mem_univ _, y₀, Set.mem_univ _, hxy₀⟩
  rw [← singleOrbitPerms_eq_fullCycles (by omega)]
  have hsum_eq : ∑ σ ∈ singleOrbitPerms ι, ∏ r : ι, (z r - z (σ r))⁻¹ =
      ∑ p : singleOrbitPerms T × T,
        ∏ r : ι, (z r - z ((cycleInsertEquiv a (by omega) p).1 r))⁻¹ := by
    rw [← Finset.sum_coe_sort (singleOrbitPerms ι)]
    exact (Equiv.sum_comp (cycleInsertEquiv a (by omega)) _).symm
  rw [hsum_eq, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  let τ : Equiv.Perm T := p.1; let P : 𝕂 := ∏ v : T, (z v.1 - z (τ v).1)⁻¹
  have hτ_cyc : τ.IsCycleOn Set.univ := mem_singleOrbitPerms.mp p.2
  have hterm : ∀ u : T, (∏ r : ι, (z r - z (insertCycle a τ u r))⁻¹) =
      P * ((z a - z (τ u).1)⁻¹ - (z a - z u.1)⁻¹) := fun u ↦ by
    have hτu_ne : τ u ≠ u := hτ_cyc.apply_ne hntT (Set.mem_univ u)
    have hza_u : z u.1 - z a ≠ 0 := sub_ne_zero.mpr (fun h ↦ u.2 (hz h))
    have hza_τu : z a - z (τ u).1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ (τ u).2 (hz h).symm)
    have hu_τu : z u.1 - z (τ u).1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hτu_ne (Subtype.ext (hz h).symm))
    have hrest : (∏ r ∈ Finset.univ.erase a, (z r - z (insertCycle a τ u r))⁻¹) =
        ∏ v : T, (z v.1 - z (insertCycle a τ u v.1))⁻¹ :=
      Finset.prod_bij (fun r hr ↦ ⟨r, (Finset.mem_erase.mp hr).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun v _ ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
    have hsplit : (∏ r : ι, (z r - z (insertCycle a τ u r))⁻¹) =
        (z a - z (τ u).1)⁻¹ * (z u.1 - z a)⁻¹ *
          ∏ v ∈ Finset.univ.erase u, (z v.1 - z (τ v).1)⁻¹ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), insertCycle_apply_self,
        hrest, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
        insertCycle_apply_target, ← mul_assoc]
      exact congrArg _ (Finset.prod_congr rfl fun v hv ↦ by
        rw [insertCycle_apply_of_ne a τ u v.2 (fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h))])
    have hP_val := (Finset.mul_prod_erase Finset.univ (fun v : T ↦ (z v.1 - z (τ v).1)⁻¹)
      (Finset.mem_univ u)).symm
    have hza_u' : z a - z u.1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ u.2 (hz h).symm)
    have hpartial : (z u.1 - z (τ u).1) * (z u.1 - z a)⁻¹ * (z a - z (τ u).1)⁻¹ =
        (z a - z (τ u).1)⁻¹ - (z a - z u.1)⁻¹ := by field_simp [hza_u, hza_u', hza_τu]; ring
    dsimp only [P]; rw [hsplit, hP_val, ← hpartial]; field_simp [hu_τu, hza_u, hza_u', hza_τu]
  have hterm' : ∀ u : T, (∏ r : ι, (z r - z ((cycleInsertEquiv a (by omega) (p, u)).1 r))⁻¹) =
      P * ((z a - z (τ u).1)⁻¹ - (z a - z u.1)⁻¹) := hterm
  simp_rw [hterm']
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    Equiv.sum_comp τ (fun u : T ↦ (z a - z u.1)⁻¹), sub_self, mul_zero]

/-- Specialization of `ProbabilityTheory.cauchy_cycle_identity` to `Fin m` (`3 ≤ m`). -/
theorem cauchy_cycle_identity_fin {𝕂 : Type*} [Field 𝕂] {m : ℕ} (hm : 3 ≤ m)
    {z : Fin m → 𝕂} (hz : Function.Injective z) :
    ∑ σ ∈ fullCycles (Fin m), ∏ r : Fin m, (z r - z (σ r))⁻¹ = 0 :=
  cauchy_cycle_identity (by simpa using hm) hz

/-- Concrete `Fin 3` witness over `ℂ` for `ProbabilityTheory.cauchy_cycle_identity`. -/
theorem cauchy_cycle_identity_fin3_witness :
    ∑ σ ∈ fullCycles (Fin 3),
      ∏ r : Fin 3, ((![(0 : ℂ), 1, Complex.I] : Fin 3 → ℂ) r - ![0, 1, Complex.I] (σ r))⁻¹ = 0 := by
  refine cauchy_cycle_identity_fin le_rfl fun i j hij ↦ ?_
  have hv0 : (![(0 : ℂ), 1, Complex.I] : Fin 3 → ℂ) ⟨0, by decide⟩ = 0 := rfl
  have hv1 : (![(0 : ℂ), 1, Complex.I] : Fin 3 → ℂ) ⟨1, by decide⟩ = 1 := rfl
  have hv2 : (![(0 : ℂ), 1, Complex.I] : Fin 3 → ℂ) ⟨2, by decide⟩ = Complex.I := rfl
  fin_cases i <;> fin_cases j <;> try exact Fin.ext rfl
  · have h := congrArg Complex.re hij; dsimp only at h; rw [hv0, hv1] at h; norm_num at h
  · have h := congrArg Complex.im hij; dsimp only at h; rw [hv0, hv2] at h; norm_num at h
  · have h := congrArg Complex.re hij; dsimp only at h; rw [hv1, hv0] at h; norm_num at h
  · have h := congrArg Complex.re hij; dsimp only at h; rw [hv1, hv2] at h; norm_num at h
  · have h := congrArg Complex.im hij; dsimp only at h; rw [hv2, hv0] at h; norm_num at h
  · have h := congrArg Complex.re hij; dsimp only at h; rw [hv2, hv1] at h; norm_num at h
end CauchyCycleIdentity
/-! ### 3. Principal-Minor Determinant Expansion and Generating Polynomial -/
section GeneratingPolynomial
/-- Principal-minor expansion `(1 + B).det = ∑ I : Finset ι, (B.submatrix (↑) (↑)).det`. -/
theorem det_one_add_eq_sum_submatrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (B : Matrix ι ι R) :
    (1 + B).det = ∑ I : Finset ι, (B.submatrix ((↑) : I → ι) ((↑) : I → ι)).det := by
  rw [Matrix.det_apply]
  have hperm : ∀ σ : Equiv.Perm ι, ∏ i : ι, (1 + B) (σ i) i =
      ∑ I ∈ Finset.univ.filter (fun I : Finset ι ↦ σ.support ⊆ I), ∏ i ∈ I, B (σ i) i := fun σ ↦ by
    have hsplit : (∏ i : ι, (1 + B) (σ i) i) =
        (∏ i ∈ σ.support, B (σ i) i) * (∏ i ∈ σ.supportᶜ, (1 + B i i)) := by
      rw [← Finset.prod_compl_mul_prod σ.support, mul_comm]; congr 1
      · exact Finset.prod_congr rfl fun i hi ↦ by
          simp [Matrix.one_apply_ne (Equiv.Perm.mem_support.mp hi)]
      · exact Finset.prod_congr rfl fun i hi ↦ by
          simp [Equiv.Perm.notMem_support.mp (Finset.mem_compl.mp hi)]
    rw [hsplit, Finset.prod_one_add, Finset.mul_sum]
    have hdisj : ∀ {K : Finset ι}, K ∈ σ.supportᶜ.powerset → Disjoint σ.support K := fun hK ↦
      Finset.disjoint_right.mpr fun _ hx hxs ↦
        (Finset.mem_compl.mp (Finset.mem_powerset.mp hK hx)) hxs
    refine Finset.sum_bij (fun K _ ↦ σ.support ∪ K)
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
      (fun K₁ hK₁ K₂ hK₂ h ↦ by simpa [Finset.union_sdiff_cancel_left (hdisj hK₁),
        Finset.union_sdiff_cancel_left (hdisj hK₂)] using congrArg (· \ σ.support) h)
      (fun I hI ↦ ⟨I \ σ.support, Finset.mem_powerset.mpr fun _ hx ↦
        Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2,
        Finset.union_sdiff_of_subset (Finset.mem_filter.mp hI).2⟩)
      (fun K hK ↦ by rw [Finset.prod_union (hdisj hK)]; exact congrArg _ (Finset.prod_congr rfl
        fun i hi ↦ by rw [Equiv.Perm.notMem_support.mp (Finset.mem_compl.mp
          (Finset.mem_powerset.mp hK hi))]))
  simp_rw [hperm, Finset.smul_sum, Finset.sum_filter]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_filter]; refine Finset.sum_congr rfl fun I _ ↦ ?_; rw [Matrix.det_apply]
  have hfix : ∀ (σ : Equiv.Perm ι) (hσ : σ.support ⊆ I) {x : ι}, σ x ∈ I ↔ x ∈ I :=
    fun σ hσ {x} ↦ by
    by_cases hx : x ∈ I
    · refine ⟨fun _ ↦ hx, fun _ ↦ ?_⟩
      by_cases hfx : σ x = x
      · rw [hfx]; exact hx
      · exact hσ (Equiv.Perm.mem_support.mpr fun h ↦ hfx (σ.injective h))
    · have hfx : σ x = x := Equiv.Perm.notMem_support.mp fun hm ↦ hx (hσ hm); simp [hx, hfx]
  refine (Finset.sum_bij (fun τ _ ↦ Equiv.Perm.ofSubtype τ)
    (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ by
      by_contra hxn; exact Equiv.Perm.mem_support.mp hx
        (Equiv.Perm.ofSubtype_apply_of_not_mem τ hxn)⟩)
    (fun _ _ _ _ h ↦ Equiv.Perm.ofSubtype_injective h)
    (fun σ hσ ↦ ⟨σ.subtypePerm (fun _ ↦ hfix σ (Finset.mem_filter.mp hσ).2), Finset.mem_univ _, by
      ext x; by_cases hx : x ∈ I
      · exact Equiv.Perm.ofSubtype_apply_of_mem _ hx
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
        exact (Equiv.Perm.notMem_support.mp fun hm ↦ hx ((Finset.mem_filter.mp hσ).2 hm)).symm⟩)
    (fun τ _ ↦ by
      rw [Equiv.Perm.sign_ofSubtype]; congr 1; simp only [Matrix.submatrix_apply]
      rw [← Finset.prod_coe_sort I (fun i ↦ B ((Equiv.Perm.ofSubtype τ) i) i)]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Equiv.Perm.ofSubtype_apply_of_mem τ i.2])).symm

/-- Principal-minor expansion of `(1 + Matrix.diagonal v * A).det`. -/
theorem det_one_add_diagonal_mul_eq_sum_submatrix {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (v : ι → R) (A : Matrix ι ι R) :
    (1 + Matrix.diagonal v * A).det =
      ∑ I : Finset ι, (∏ r ∈ I, v r) * (A.submatrix ((↑) : I → ι) ((↑) : I → ι)).det := by
  rw [det_one_add_eq_sum_submatrix]; refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hsub : (Matrix.diagonal v * A).submatrix ((↑) : I → ι) ((↑) : I → ι) =
      Matrix.diagonal (fun r : I ↦ v r.1) * A.submatrix ((↑) : I → ι) ((↑) : I → ι) := by
    ext r q; simp [Matrix.diagonal_mul]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_coe_sort I v]

/-- Measurable `{0, 1}`-valued random variables on a finite measure space have integrable finite
products over every `I : Finset ι`. -/
theorem integrable_finset_prod_of_mem_zero_one {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ι → Ω → ℝ}
    (h01 : ∀ r ω, X r ω = 0 ∨ X r ω = 1) (hm : ∀ r, Measurable (X r)) (I : Finset ι) :
    Integrable (fun ω ↦ ∏ r ∈ I, X r ω) μ := by
  classical
  refine Integrable.of_bound (Finset.measurable_prod I fun r _ ↦ hm r).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; induction I using Finset.induction with
  | empty => simp
  | insert r s hrs ih =>
    rw [Finset.prod_insert hrs, abs_mul]; rcases h01 r ω with h | h <;> simp [h, ih]

/-- **Generating polynomial expansion**: under integrable determinantal moment
identities, `∫ ω, ∏ r : ι, (1 + v r * X r ω) ∂μ = (1 + Matrix.diagonal v * A).det`. -/
theorem integral_prod_one_add_mul_eq_det {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} {A : Matrix ι ι ℝ} {X : ι → Ω → ℝ}
    (hInt : ∀ I : Finset ι, Integrable (fun ω ↦ ∏ r ∈ I, X r ω) μ)
    (hdet : ∀ I : Finset ι,
      ∫ ω, (∏ r ∈ I, X r ω) ∂μ = (A.submatrix ((↑) : I → ι) ((↑) : I → ι)).det) (v : ι → ℝ) :
    ∫ ω, (∏ r : ι, (1 + v r * X r ω)) ∂μ = (1 + Matrix.diagonal v * A).det := by
  have hexp : (fun ω ↦ ∏ r : ι, (1 + v r * X r ω)) =
      fun ω ↦ ∑ I : Finset ι, (∏ r ∈ I, v r) * (∏ r ∈ I, X r ω) := by
    ext ω; rw [Finset.prod_one_add]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib
  rw [hexp, integral_finsetSum Finset.univ fun I _ ↦ (hInt I).const_mul _]
  simp_rw [integral_const_mul, hdet]; exact (det_one_add_diagonal_mul_eq_sum_submatrix v A).symm

/-- Generating polynomial expansion specialized to `{0, 1}`-valued measurable
random variables on a probability space. -/
theorem integral_prod_one_add_mul_eq_det_of_zero_one {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Matrix ι ι ℝ} {X : ι → Ω → ℝ} (h01 : ∀ r ω, X r ω = 0 ∨ X r ω = 1)
    (hm : ∀ r, Measurable (X r)) (hdet : ∀ I : Finset ι,
      ∫ ω, (∏ r ∈ I, X r ω) ∂μ = (A.submatrix ((↑) : I → ι) ((↑) : I → ι)).det) (v : ι → ℝ) :
    ∫ ω, (∏ r : ι, (1 + v r * X r ω)) ∂μ = (1 + Matrix.diagonal v * A).det :=
  integral_prod_one_add_mul_eq_det (integrable_finset_prod_of_mem_zero_one h01 hm) hdet v
end GeneratingPolynomial
/-! ### 4. Stirling `coeff 1`, Single-Cycle Cumulant, and Witness -/
section CumulantCycleFormula
/-- **Partition-lattice `coeff 1` identity**: for nonempty `S : Finset α`,
`∑ P : Finpartition S, (-1)^(|P|-1) * (|P|-1)! = if S.card = 1 then 1 else 0`. -/
theorem sum_finpartition_neg_one_pow_factorial_card_eq {α : Type*} [DecidableEq α]
    {S : Finset α} (hS : S.Nonempty) :
    ∑ P : Finpartition S, (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1)! : ℝ) =
      if S.card = 1 then 1 else 0 := by
  have hcum : setCumulant S (fun _ ↦ (1 : ℝ)) =
      ∑ P : Finpartition S, (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1)! : ℝ) := by
    rw [setCumulant_eq_sum_finpartition]; simp
  rw [← hcum]; by_cases h1 : S.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1; rw [ite_eq_left (by simp), setCumulant_singleton]
  · have hge2 : 2 ≤ S.card := by have := hS.card_pos; omega
    obtain ⟨a, ha⟩ := hS; rw [ite_eq_right h1]
    exact setCumulant_eq_zero_of_mul_disjoint (M := {a}) (N := S.erase a)
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase a S))
      ⟨a, Finset.mem_singleton_self a⟩
      (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega))
      (by ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
          exact ⟨fun h ↦ h.elim (· ▸ ha) (·.2), fun hx ↦ by by_cases hxa : x = a <;> tauto⟩)
      (fun _ _ _ _ ↦ by ring)

/-- **`coeff 1` Stirling cancellation identity** via `TauCeti.RingTheory.Polynomial.Pochhammer`. -/
theorem sum_stirlingSecond_mul_neg_one_pow_factorial (c : ℕ) :
    ∑ k ∈ Finset.Icc 1 c, (Nat.stirlingSecond c k : ℝ) * (-1 : ℝ) ^ (k - 1) * ((k - 1)! : ℝ) =
      if c = 1 then 1 else 0 := by
  let P : Polynomial ℝ := Polynomial.X ^ c -
    ∑ k ∈ Finset.range (c + 1), (Nat.stirlingSecond c k : ℝ) • descPochhammer ℝ k
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot _
    (Set.infinite_univ.mono fun x _ ↦ by
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, P, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul]
      exact sub_eq_zero.mpr (TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval c x))
  have hcoeff := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff 1) hP0
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_zero, sub_eq_zero,
    ← Polynomial.lcoeff_apply, map_sum] at hcoeff
  have hdesc_coeff : ∀ k : ℕ, (descPochhammer ℝ k).coeff 1 =
      if k = 0 then 0 else (-1 : ℝ) ^ (k - 1) * ((k - 1)! : ℝ) := fun k ↦ by
    induction k with
    | zero => simp [Polynomial.coeff_one]
    | succ m ih =>
      cases m with
      | zero => simp
      | succ n =>
        rw [descPochhammer_succ_right, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_X_sub_C,
          show (descPochhammer ℝ (n + 1)).coeff 0 = 0 from by
            simp [Polynomial.coeff_zero_eq_eval_zero],
          zero_sub, ih, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel,
          Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; rw [pow_succ]; ring
  simp only [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hcoeff
  rw [Finset.sum_range_succ' _ c, hdesc_coeff 0, ite_eq_left rfl, mul_zero, add_zero] at hcoeff
  have hIcc : Finset.Icc 1 c = (Finset.range c).image (· + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, hc⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨m, hm, hk⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans
    (hcoeff.symm.trans (by by_cases hc : c = 1 <;> simp [hc, eq_comm]))
  rw [hdesc_coeff (m + 1), ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, mul_assoc]

private def sameCycleSetoid {ι : Type*} (σ : Equiv.Perm ι) : Setoid ι where
  r x y := σ.SameCycle x y
  iseqv := ⟨fun _ ↦ Equiv.Perm.SameCycle.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private lemma sameCycle_mem_of_forall_mem {ι : Type*} {σ : Equiv.Perm ι}
    {I : Finset ι} (hI : ∀ r ∈ I, σ r ∈ I) {x y : ι} (hx : x ∈ I)
    (hsc : σ.SameCycle x y) : y ∈ I := by
  classical
  have himg : I.image σ = I := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr hI) (by rw [Finset.card_image_of_injective _ σ.injective])
  obtain ⟨k, rfl⟩ := hsc; induction k using Int.induction_on with
  | zero => simpa using hx
  | succ _ ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact hI _ ih
  | pred _ ih =>
    rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    rw [← himg, Finset.mem_image] at ih; obtain ⟨w, hw, hweq⟩ := ih
    rwa [← hweq, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

private noncomputable def finpartitionQuotientEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) [DecidableRel (sameCycleSetoid σ).r]
    [DecidableEq (Quotient (sameCycleSetoid σ))] :
    Finpartition (Finset.univ : Finset (Quotient (sameCycleSetoid σ))) ≃
      { P : Finpartition (Finset.univ : Finset ι) // ∀ I ∈ P.parts, ∀ r ∈ I, σ r ∈ I } where
  toFun Q :=
    ⟨{ parts := Q.parts.image (fun J ↦ Finset.univ.filter fun r : ι ↦ Quotient.mk _ r ∈ J)
       supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ hA _ hB hAB ↦ by
         obtain ⟨J₁, hJ₁, rfl⟩ := Finset.mem_image.mp hA
         obtain ⟨J₂, hJ₂, rfl⟩ := Finset.mem_image.mp hB
         exact Finset.disjoint_left.mpr fun _ hr₁ hr₂ ↦ Finset.disjoint_left.mp
           (Q.disjoint hJ₁ hJ₂ fun h ↦ hAB (congrArg (fun J : Finset _ ↦
             Finset.univ.filter fun r : ι ↦ Quotient.mk (sameCycleSetoid σ) r ∈ J) h))
           (Finset.mem_filter.mp hr₁).2 (Finset.mem_filter.mp hr₂).2
       sup_parts := by
         ext r; simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_filter,
           Finset.mem_univ, true_and, exists_exists_and_eq_and, iff_true]
         exact Finset.mem_sup.mp (Q.sup_parts.symm ▸ Finset.mem_univ _)
       bot_notMem := by
         simp only [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨J, hJ, hemp⟩
         obtain ⟨q, hq⟩ := Q.nonempty_of_mem_parts hJ; obtain ⟨r, rfl⟩ := Quotient.exists_rep q
         exact Finset.notMem_empty r (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩) },
     fun I hI r hr ↦ by
       obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hI; rw [Finset.mem_filter] at hr ⊢
       have hq : Quotient.mk (sameCycleSetoid σ) (σ r) = Quotient.mk (sameCycleSetoid σ) r :=
         Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)
       exact ⟨Finset.mem_univ _, hq ▸ hr.2⟩⟩
  invFun P :=
    { parts := P.1.parts.image (Finset.image (Quotient.mk (sameCycleSetoid σ)))
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ hA _ hB hAB ↦ by
        obtain ⟨I₁, hI₁, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨I₂, hI₂, rfl⟩ := Finset.mem_image.mp hB
        refine Finset.disjoint_left.mpr fun _ hq₁ hq₂ ↦ ?_
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hq₁
        obtain ⟨x₂, hx₂, hqx⟩ := Finset.mem_image.mp hq₂
        exact Finset.disjoint_left.mp (P.1.disjoint hI₁ hI₂ (fun h ↦ hAB (congrArg _ h)))
          hx₁ (sameCycle_mem_of_forall_mem (P.2 I₂ hI₂) hx₂ (Quotient.exact hqx))
      sup_parts := by
        ext q; obtain ⟨r, rfl⟩ := Quotient.exists_rep q
        simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, iff_true]
        obtain ⟨I, hI, hrI⟩ := Finset.mem_sup.mp (P.1.sup_parts.symm ▸ Finset.mem_univ r)
        exact ⟨I.image (Quotient.mk _), ⟨I, hI, rfl⟩, Finset.mem_image.mpr ⟨r, hrI, rfl⟩⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨I, hI, hemp⟩
        obtain ⟨r, hr⟩ := P.1.nonempty_of_mem_parts hI; exact Finset.notMem_empty
          (Quotient.mk (sameCycleSetoid σ) r) (hemp ▸ Finset.mem_image.mpr ⟨r, hr, rfl⟩) }
  left_inv Q := by
    have heq (J : Finset (Quotient (sameCycleSetoid σ))) :
        (Finset.univ.filter fun r ↦ Quotient.mk _ r ∈ J).image (Quotient.mk _) = J := by
      ext q; obtain ⟨r, rfl⟩ := Quotient.exists_rep q
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hr', hq⟩ ↦ (congrArg (· ∈ J) hq) ▸ hr', fun hq ↦ ⟨r, hq, rfl⟩⟩
    ext J; simp only [Finset.mem_image]; exact ⟨by rintro ⟨_, ⟨J', hJ', rfl⟩, rfl⟩; rwa [heq J'],
      fun hJ ↦ ⟨Finset.univ.filter fun r ↦ Quotient.mk _ r ∈ J, ⟨J, hJ, rfl⟩, heq J⟩⟩
  right_inv P := by
    have heq {I : Finset ι} (hI : ∀ r ∈ I, σ r ∈ I) : Finset.univ.filter
        (fun r ↦ Quotient.mk (sameCycleSetoid σ) r ∈ I.image (Quotient.mk _)) = I := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨_, hr', hq⟩ ↦ sameCycle_mem_of_forall_mem hI hr' (Quotient.exact hq),
        fun hr ↦ ⟨r, hr, rfl⟩⟩
    ext1; ext I; simp only [Finset.mem_image]
    exact ⟨by rintro ⟨_, ⟨I', hI', rfl⟩, rfl⟩; rwa [heq (P.2 I' hI')],
      fun hI ↦ ⟨I.image (Quotient.mk _), ⟨I, hI, rfl⟩, heq (P.2 I hI)⟩⟩

private lemma finpartitionQuotientEquiv_card_parts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) [DecidableRel (sameCycleSetoid σ).r]
    [DecidableEq (Quotient (sameCycleSetoid σ))]
    (Q : Finpartition (Finset.univ : Finset (Quotient (sameCycleSetoid σ)))) :
    (finpartitionQuotientEquiv σ Q).1.parts.card = Q.parts.card :=
  Finset.card_image_of_injOn fun J₁ _ J₂ _ h ↦ by
    ext q; obtain ⟨r, rfl⟩ := Quotient.exists_rep q
    have hmem : r ∈ Finset.univ.filter (fun r : ι ↦ Quotient.mk (sameCycleSetoid σ) r ∈ J₁) ↔
        r ∈ Finset.univ.filter (fun r : ι ↦ Quotient.mk (sameCycleSetoid σ) r ∈ J₂) := by rw [h]
    simpa using hmem

private noncomputable def finpartitionPermEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (Σ P : Finpartition (Finset.univ : Finset ι), (I : P.parts) → Equiv.Perm I.1) ≃
      (Σ σ : Equiv.Perm ι,
        { P : Finpartition (Finset.univ : Finset ι) // ∀ I ∈ P.parts, ∀ r ∈ I, σ r ∈ I }) where
  toFun := fun ⟨P, τ⟩ ↦
    let f r := (τ ⟨P.part r, P.part_mem.mpr (Finset.mem_univ r)⟩
      ⟨r, P.mem_part_self.mpr (Finset.mem_univ r)⟩).1
    let g r := ((τ ⟨P.part r, P.part_mem.mpr (Finset.mem_univ r)⟩)⁻¹
      ⟨r, P.mem_part_self.mpr (Finset.mem_univ r)⟩).1
    have hpf : ∀ (b : Bool) (r : ι), P.part (if b then f r else g r) = P.part r := fun b r ↦
      P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_univ _)) (P.part_mem.mpr (Finset.mem_univ _))
        (P.mem_part_self.mpr (Finset.mem_univ _))
        (by cases b with | false => exact ((τ _)⁻¹ _).2 | true => exact (τ _ _).2)
    have hc : ∀ {I₁ I₂ : P.parts}, I₁ = I₂ → ∀ (x : I₁.1) (y : I₂.1), x.1 = y.1 →
        (τ I₁ x).1 = (τ I₂ y).1 ∧ ((τ I₁)⁻¹ x).1 = ((τ I₂)⁻¹ y).1 := by
      rintro I₁ I₂ rfl x y hxy; obtain rfl := Subtype.ext hxy; exact ⟨rfl, rfl⟩
    ⟨{ toFun := f, invFun := g
       left_inv := fun r ↦ (@hc ⟨P.part (f r), P.part_mem.mpr (Finset.mem_univ (f r))⟩
         ⟨P.part r, P.part_mem.mpr (Finset.mem_univ r)⟩ (Subtype.ext (hpf true r))
         ⟨f r, P.mem_part_self.mpr (Finset.mem_univ (f r))⟩ ⟨f r, (τ _ _).2⟩ rfl).2.trans
         (by simp [f])
       right_inv := fun r ↦ (@hc ⟨P.part (g r), P.part_mem.mpr (Finset.mem_univ (g r))⟩
         ⟨P.part r, P.part_mem.mpr (Finset.mem_univ r)⟩ (Subtype.ext (hpf false r))
         ⟨g r, P.mem_part_self.mpr (Finset.mem_univ (g r))⟩ ⟨g r, ((τ _)⁻¹ _).2⟩ rfl).1.trans
         (by simp [g]) },
     ⟨P, fun I hI r hr ↦ by rw [← P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_univ r)) hI
       (P.mem_part_self.mpr (Finset.mem_univ r)) hr]; exact (τ _ _).2⟩⟩
  invFun := fun ⟨σ, P⟩ ↦ ⟨P.1, fun I ↦ σ.subtypePerm fun r ↦ by
    have himg : I.1.image σ = I.1 := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun x hx ↦ P.2 I.1 I.2 x hx)
      (by rw [Finset.card_image_of_injective _ σ.injective])
    exact ⟨fun h ↦ by rw [← himg, Finset.mem_image] at h; obtain ⟨_, _, hweq⟩ := h
                      rwa [← σ.injective hweq], fun h ↦ P.2 I.1 I.2 r h⟩⟩
  left_inv := fun ⟨P, τ⟩ ↦ by
    refine Sigma.ext rfl (heq_of_eq (funext fun I ↦ Equiv.ext fun r ↦ Subtype.ext ?_))
    have hPI := P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_univ r.1)) I.2
      (P.mem_part_self.mpr (Finset.mem_univ r.1)) r.2
    have hc : ∀ {J₁ J₂ : P.parts}, J₁ = J₂ → ∀ (x : J₁.1) (y : J₂.1),
        x.1 = y.1 → (τ J₁ x).1 = (τ J₂ y).1 := by
      rintro J₁ J₂ rfl x y hxy; obtain rfl := Subtype.ext hxy; rfl
    exact @hc ⟨P.part r.1, P.part_mem.mpr (Finset.mem_univ r.1)⟩ I (Subtype.ext hPI)
      ⟨r.1, P.mem_part_self.mpr (Finset.mem_univ r.1)⟩ r rfl
  right_inv := fun ⟨_, _⟩ ↦
    Sigma.ext (Equiv.Perm.ext fun _ ↦ rfl) ((Subtype.heq_iff_coe_eq (fun _ ↦ Iff.rfl)).mpr rfl)

private lemma finpartitionPermEquiv_sign_and_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (P : Finpartition (Finset.univ : Finset ι))
    (τ : (I : P.parts) → Equiv.Perm I.1) :
    (Equiv.Perm.sign (finpartitionPermEquiv ⟨P, τ⟩).1 : ℝ) =
        ∏ I : P.parts, (Equiv.Perm.sign (τ I) : ℝ) ∧
      (∏ I : P.parts, ∏ r : I.1, A r.1 (τ I r).1) =
        ∏ r : ι, A r ((finpartitionPermEquiv ⟨P, τ⟩).1 r) := by
  let σ := (finpartitionPermEquiv ⟨P, τ⟩).1
  have hcomm : (P.parts.attach : Set P.parts).Pairwise
      (fun I₁ I₂ ↦ Commute (Equiv.Perm.ofSubtype (τ I₁)) (Equiv.Perm.ofSubtype (τ I₂))) := by
    intro I₁ _ I₂ _ hne; refine Equiv.Perm.Disjoint.commute
      (Equiv.Perm.disjoint_iff_disjoint_support.mpr (Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ ?_))
    have hm₁ : r ∈ I₁.1 := by_contra fun hn ↦
      Equiv.Perm.mem_support.mp hr₁ (Equiv.Perm.ofSubtype_apply_of_not_mem _ hn)
    have hm₂ : r ∈ I₂.1 := by_contra fun hn ↦
      Equiv.Perm.mem_support.mp hr₂ (Equiv.Perm.ofSubtype_apply_of_not_mem _ hn)
    exact Finset.disjoint_left.mp (P.disjoint I₁.2 I₂.2 (fun h ↦ hne (Subtype.ext h))) hm₁ hm₂
  have hprod_eq : P.parts.attach.noncommProd (fun I ↦ Equiv.Perm.ofSubtype (τ I)) hcomm = σ := by
    ext r; let I₀ : P.parts := ⟨P.part r, P.part_mem.mpr (Finset.mem_univ r)⟩
    have hother : ∀ I ∈ P.parts.attach.erase I₀, ∀ z ∈ I₀.1,
        (Equiv.Perm.ofSubtype (τ I)) z = z := fun I hI z hz ↦
      Equiv.Perm.ofSubtype_apply_of_not_mem _ fun hzI ↦ Finset.disjoint_left.mp
        (P.disjoint I.2 I₀.2 fun h ↦ (Finset.mem_erase.mp hI).1 (Subtype.ext h)) hzI hz
    have hrec : ∀ (s : Finset P.parts) (z : ι), (∀ I ∈ s, (Equiv.Perm.ofSubtype (τ I)) z = z) →
        ∀ hs, s.noncommProd (fun I ↦ Equiv.Perm.ofSubtype (τ I)) hs z = z := by
      intro s z; induction s using Finset.induction with
      | empty => intros; simp
      | insert I s hIs ih =>
        intro hall hs; rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hIs, Equiv.Perm.mul_apply,
          ih (fun J hJ ↦ hall J (Finset.mem_insert_of_mem hJ)) _,
          hall I (Finset.mem_insert_self _ _)]
    have hzI₀ : (Equiv.Perm.ofSubtype (τ I₀)) r ∈ I₀.1 := by
      rw [Equiv.Perm.ofSubtype_apply_of_mem _ (P.mem_part_self.mpr (Finset.mem_univ r))]
      exact (τ I₀ _).2
    have h1 : (P.parts.attach.noncommProd (fun I ↦ Equiv.Perm.ofSubtype (τ I)) hcomm) r =
        ((P.parts.attach.erase I₀).noncommProd (fun I ↦ Equiv.Perm.ofSubtype (τ I))
          (hcomm.mono (Finset.erase_subset _ _))) ((Equiv.Perm.ofSubtype (τ I₀)) r) := by
      rw [← Equiv.Perm.mul_apply, Finset.noncommProd_erase_mul P.parts.attach
        (Finset.mem_attach _ I₀) (fun I ↦ Equiv.Perm.ofSubtype (τ I)) hcomm]
    rw [h1, hrec (P.parts.attach.erase I₀) ((Equiv.Perm.ofSubtype (τ I₀)) r)
      (fun I hI ↦ hother I hI _ hzI₀) _,
      Equiv.Perm.ofSubtype_apply_of_mem _ (P.mem_part_self.mpr (Finset.mem_univ r))]; rfl
  have hsig : Equiv.Perm.sign σ = ∏ I : P.parts, Equiv.Perm.sign (τ I) := by
    rw [← hprod_eq, Finset.map_noncommProd, Finset.noncommProd_eq_prod]
    simp_rw [Equiv.Perm.sign_ofSubtype, ← Finset.univ_eq_attach]
  refine ⟨by change (Equiv.Perm.sign σ : ℝ) = _; rw [hsig]; simp, ?_⟩
  have h1 : ∀ (I : P.parts) (r : I.1), A r.1 (τ I r).1 = A r.1 (σ r.1) := fun I r ↦ by
    have hPI := P.eq_of_mem_parts (P.part_mem.mpr (Finset.mem_univ r.1)) I.2
      (P.mem_part_self.mpr (Finset.mem_univ r.1)) r.2
    have hc : ∀ {J₁ J₂ : P.parts}, J₁ = J₂ → ∀ (x : J₁.1) (y : J₂.1),
        x.1 = y.1 → (τ J₁ x).1 = (τ J₂ y).1 := by
      rintro J₁ J₂ rfl x y hxy; obtain rfl := Subtype.ext hxy; rfl
    exact congrArg (A r.1)
      (hc (Subtype.ext hPI.symm) r ⟨r.1, P.mem_part_self.mpr (Finset.mem_univ r.1)⟩ rfl)
  simp_rw [h1]; have hsig2 : (∏ I : P.parts, ∏ r : I.1, A r.1 (σ r.1)) =
      ∏ p : (Σ I : P.parts, I.1), A p.2.1 (σ p.2.1) :=
    (Fintype.prod_sigma (α := fun I : P.parts ↦ I.1) fun p ↦ A p.2.1 (σ p.2.1)).symm
  rw [hsig2]; exact Fintype.prod_equiv (P.equivSigmaParts.symm.trans
    (Equiv.subtypeUnivEquiv Finset.mem_univ)) _ _ fun _ ↦ rfl

/-- **Exact single-cycle joint cumulant formula** for `1 ≤ Fintype.card ι`. -/
theorem jointCumulant_eq_sum_singleOrbitPerms {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] (hcard : 1 ≤ Fintype.card ι)
    {μ : Measure Ω} {A : Matrix ι ι ℝ} {X : ι → Ω → ℝ}
    (hdet : ∀ I : Finset ι, I.Nonempty →
      ∫ ω, (∏ r ∈ I, X r ω) ∂μ = (A.submatrix ((↑) : I → ι) ((↑) : I → ι)).det) :
    jointCumulant Finset.univ X μ =
      (-1 : ℝ) ^ (Fintype.card ι - 1) * ∑ σ ∈ singleOrbitPerms ι, ∏ r : ι, A r (σ r) := by
  classical
  rw [jointCumulant_eq_sum_finpartition]
  have hpart : ∀ P : Finpartition (Finset.univ : Finset ι),
      (∏ I ∈ P.parts, ∫ ω, ∏ i ∈ I, X i ω ∂μ) =
        ∑ τ : (I : P.parts) → Equiv.Perm I.1, (∏ I : P.parts, (Equiv.Perm.sign (τ I) : ℝ)) *
          ∏ I : P.parts, ∏ r : I.1, A r.1 (τ I r).1 := fun P ↦ by
    have hblock : ∀ I ∈ P.parts, ∫ ω, ∏ i ∈ I, X i ω ∂μ =
        ∑ τ : Equiv.Perm I, (Equiv.Perm.sign τ : ℝ) * ∏ r : I, A r.1 (τ r).1 := fun I hI ↦ by
      rw [hdet I (P.nonempty_of_mem_parts hI), Matrix.det_apply]
      refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm I)) _).symm.trans
        (Finset.sum_congr rfl fun τ _ ↦ ?_)
      simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul]; congr 1
      refine (Equiv.prod_comp τ fun r : I ↦
          A.submatrix ((↑) : I → ι) ((↑) : I → ι) (τ⁻¹ r) r).symm.trans
        (Finset.prod_congr rfl fun r _ ↦ ?_)
      rw [Matrix.submatrix_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [Finset.prod_congr rfl hblock, ← Finset.prod_coe_sort P.parts
      (fun I ↦ ∑ τ : Equiv.Perm I, (Equiv.Perm.sign τ : ℝ) * ∏ r : I, A r.1 (τ r).1),
      Fintype.prod_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib
  simp_rw [hpart, Finset.mul_sum]
  have hsig_sum : (∑ P : Finpartition (Finset.univ : Finset ι),
      ∑ τ : (I : P.parts) → Equiv.Perm I.1, (-1 : ℝ) ^ (P.parts.card - 1) *
        ((P.parts.card - 1)! : ℝ) * ((∏ I : P.parts, (Equiv.Perm.sign (τ I) : ℝ)) *
          ∏ I : P.parts, ∏ r : I.1, A r.1 (τ I r).1)) =
      ∑ x : (Σ P : Finpartition (Finset.univ : Finset ι), (I : P.parts) → Equiv.Perm I.1),
        (-1 : ℝ) ^ (x.1.parts.card - 1) * ((x.1.parts.card - 1)! : ℝ) *
          ((∏ I : x.1.parts, (Equiv.Perm.sign (x.2 I) : ℝ)) *
            ∏ I : x.1.parts, ∏ r : I.1, A r.1 (x.2 I r).1) :=
    (Fintype.sum_sigma (α := fun P : Finpartition (Finset.univ : Finset ι) ↦
      (I : P.parts) → Equiv.Perm I.1) fun x ↦ (-1 : ℝ) ^ (x.1.parts.card - 1) *
        ((x.1.parts.card - 1)! : ℝ) * ((∏ I : x.1.parts, (Equiv.Perm.sign (x.2 I) : ℝ)) *
          ∏ I : x.1.parts, ∏ r : I.1, A r.1 (x.2 I r).1)).symm
  have hterm_eq : ∀ x : (Σ P : Finpartition (Finset.univ : Finset ι),
        (I : P.parts) → Equiv.Perm I.1),
      (-1 : ℝ) ^ (x.1.parts.card - 1) * ((x.1.parts.card - 1)! : ℝ) *
        ((∏ I : x.1.parts, (Equiv.Perm.sign (x.2 I) : ℝ)) *
          ∏ I : x.1.parts, ∏ r : I.1, A r.1 (x.2 I r).1) =
      (-1 : ℝ) ^ ((finpartitionPermEquiv x).2.1.parts.card - 1) *
        (((finpartitionPermEquiv x).2.1.parts.card - 1)! : ℝ) *
        ((Equiv.Perm.sign (finpartitionPermEquiv x).1 : ℝ) *
          ∏ r : ι, A r ((finpartitionPermEquiv x).1 r)) := fun ⟨P, τ⟩ ↦ by
    obtain ⟨hs, ha⟩ := finpartitionPermEquiv_sign_and_prod A P τ; rw [hs, ha]; rfl
  rw [hsig_sum, Fintype.sum_congr _ _ hterm_eq, Fintype.sum_equiv finpartitionPermEquiv _
    (fun y ↦ (-1 : ℝ) ^ (y.2.1.parts.card - 1) * ((y.2.1.parts.card - 1)! : ℝ) *
      ((Equiv.Perm.sign y.1 : ℝ) * ∏ r : ι, A r (y.1 r))) (fun _ ↦ rfl), Fintype.sum_sigma]
  have hinner : ∀ σ : Equiv.Perm ι,
      (∑ P : { P : Finpartition (Finset.univ : Finset ι) // ∀ I ∈ P.parts, ∀ r ∈ I, σ r ∈ I },
        (-1 : ℝ) ^ (P.1.parts.card - 1) * ((P.1.parts.card - 1)! : ℝ) *
          ((Equiv.Perm.sign σ : ℝ) * ∏ r : ι, A r (σ r))) =
      if σ ∈ singleOrbitPerms ι then (-1 : ℝ) ^ (Fintype.card ι - 1) * ∏ r : ι, A r (σ r)
      else 0 := fun σ ↦ by
    rw [← Finset.sum_mul, ← Fintype.sum_equiv (finpartitionQuotientEquiv σ)
      (fun Q ↦ (-1 : ℝ) ^ (Q.parts.card - 1) * ((Q.parts.card - 1)! : ℝ))
      (fun P ↦ (-1 : ℝ) ^ (P.1.parts.card - 1) * ((P.1.parts.card - 1)! : ℝ))
      (fun Q ↦ by rw [finpartitionQuotientEquiv_card_parts])]
    obtain ⟨r₀⟩ := Fintype.card_pos_iff.mp hcard
    rw [sum_finpartition_neg_one_pow_factorial_card_eq ⟨Quotient.mk _ r₀, Finset.mem_univ _⟩,
      Finset.card_univ]
    have hcard_one : Fintype.card (Quotient (sameCycleSetoid σ)) = 1 ↔ σ ∈ singleOrbitPerms ι := by
      rw [mem_singleOrbitPerms, Fintype.card_eq_one_iff]
      exact ⟨fun ⟨q₀, hq₀⟩ ↦ ⟨Set.bijOn_univ.mpr σ.bijective, fun x _ y _ ↦
          Quotient.exact ((hq₀ (Quotient.mk _ x)).trans (hq₀ (Quotient.mk _ y)).symm)⟩,
        fun hcyc ↦ ⟨Quotient.mk _ r₀, fun q ↦ by
          obtain ⟨r, rfl⟩ := Quotient.exists_rep q
          exact Quotient.sound (hcyc.2 (Set.mem_univ r) (Set.mem_univ r₀))⟩⟩
    by_cases hσ : σ ∈ singleOrbitPerms ι
    · rw [ite_eq_left (hcard_one.mpr hσ), ite_eq_left hσ, one_mul]
      have hsign_σ : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (Fintype.card ι - 1) := by
        rcases eq_or_lt_of_le hcard with h1 | hgt1
        · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          rw [Subsingleton.elim σ 1, Equiv.Perm.sign_one, ← h1]; rfl
        · obtain ⟨hcyc, hsup⟩ := mem_fullCycles.mp ((mem_fullCycles_iff_isCycleOn hgt1).mpr
            (mem_singleOrbitPerms.mp hσ))
          rw [hcyc.sign, hsup, show Fintype.card ι = (Fintype.card ι - 1) + 1 by omega, pow_succ]
          simp
      rw [hsign_σ, Units.val_pow_eq_pow_val]; push_cast; rfl
    · rw [ite_eq_right (mt hcard_one.mp hσ), ite_eq_right hσ, zero_mul]
  simp_rw [hinner, ← Finset.sum_filter, ← Finset.mul_sum]
  exact congrArg ((-1 : ℝ) ^ (Fintype.card ι - 1) * ·)
    (Finset.sum_congr (by ext σ; simp) fun _ _ ↦ rfl)

/-- **Exact single-cycle joint cumulant formula** for `2 ≤ Fintype.card ι`. -/
theorem jointCumulant_eq_sum_fullCycles {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι)
    {μ : Measure Ω} {A : Matrix ι ι ℝ} {X : ι → Ω → ℝ}
    (hdet : ∀ I : Finset ι, I.Nonempty →
      ∫ ω, (∏ r ∈ I, X r ω) ∂μ = (A.submatrix ((↑) : I → ι) ((↑) : I → ι)).det) :
    jointCumulant Finset.univ X μ =
      (-1 : ℝ) ^ (Fintype.card ι - 1) * ∑ σ ∈ fullCycles ι, ∏ r : ι, A r (σ r) := by
  rw [← singleOrbitPerms_eq_fullCycles hcard]
  exact jointCumulant_eq_sum_singleOrbitPerms (by omega) hdet

private noncomputable def finpartitionSingletonEquiv {α : Type*} [DecidableEq α]
    {I : Finset α} {r₀ : α} (hr₀ : r₀ ∈ I) :
    Finpartition (I.erase r₀) ≃ { P : Finpartition I // {r₀} ∈ P.parts } where
  toFun Q := ⟨Q.extend (Finset.singleton_ne_empty r₀) (Finset.disjoint_singleton_right.mpr
    (Finset.notMem_erase r₀ I)) (by rw [Finset.union_comm, Finset.singleton_union,
      Finset.insert_erase hr₀]), Finset.mem_insert_self {r₀} Q.parts⟩
  invFun P := P.1.ofSubset (Finset.erase_subset {r₀} P.1.parts) (by
    ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_erase]; constructor
    · rintro ⟨B, ⟨hBne, hBP⟩, hxB⟩; refine ⟨fun hxr ↦ hBne ?_, P.1.le hBP hxB⟩
      subst hxr; exact P.1.eq_of_mem_parts hBP P.2 hxB (Finset.mem_singleton_self x)
    · rintro ⟨hxne, hxI⟩; exact ⟨P.1.part x, ⟨fun h ↦ hxne (Finset.mem_singleton.mp
        (h ▸ P.1.mem_part_self.mpr hxI)), P.1.part_mem.mpr hxI⟩, P.1.mem_part_self.mpr hxI⟩)
  left_inv Q := Finpartition.ext (by
    have hnot : {r₀} ∉ Q.parts := fun h ↦
      (Finset.mem_erase.mp (Q.le h (Finset.mem_singleton_self r₀))).1 rfl
    simp [Finset.erase_insert hnot])
  right_inv P := Subtype.ext (Finpartition.ext (by simp [Finset.insert_erase P.2]))

private lemma jointCumulant_update_sub_const {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Finset ι} (hS : 2 ≤ S.card) {r₀ : ι} (hr₀ : r₀ ∈ S) (a : ℝ) {X : ι → Ω → ℝ}
    (hInt : ∀ I ⊆ S, Integrable (fun ω ↦ ∏ r ∈ I, X r ω) μ) :
    jointCumulant S (fun r ω ↦ if r = r₀ then X r ω - a else X r ω) μ =
      jointCumulant S X μ := by
  classical
  let X' : ι → Ω → ℝ := fun r ω ↦ if r = r₀ then X r ω - a else X r ω
  let ψ := jointMomentSetFun X μ; let ψ' := jointMomentSetFun X' μ
  let κ₀ : Finset ι → ℝ := fun I ↦ setCumulant I ψ
  let κ' : Finset ι → ℝ := fun I ↦ if I = {r₀} then κ₀ {r₀} - a else κ₀ I
  have hψ' : ∀ I ⊆ S, ψ' I = if r₀ ∈ I then ψ I - a * ψ (I.erase r₀) else ψ I := fun I hIS ↦ by
    by_cases hrI : r₀ ∈ I
    · rw [ite_eq_left hrI]
      have hprod : (fun ω ↦ ∏ r ∈ I, X' r ω) =
          fun ω ↦ (∏ r ∈ I, X r ω) - a * (∏ r ∈ I.erase r₀, X r ω) := by
        ext ω; rw [← Finset.mul_prod_erase I _ hrI, ← Finset.mul_prod_erase I _ hrI,
          Finset.prod_congr rfl fun r hr ↦ ite_eq_right (Finset.mem_erase.mp hr).1]
        simp only [X', ↓reduceIte]; ring
      rw [show ψ' I = ∫ ω, ∏ r ∈ I, X' r ω ∂μ from jointMomentSetFun_def X' μ I, hprod,
        integral_sub (hInt I hIS)
          ((hInt (I.erase r₀) ((Finset.erase_subset r₀ I).trans hIS)).const_mul a),
        integral_const_mul]; simp only [ψ, jointMomentSetFun_def]
    · rw [ite_eq_right hrI]
      exact jointMomentSetFun_congr fun r hr _ ↦ ite_eq_right (fun (h : r = r₀) ↦ hrI (h ▸ hr))
  have hmob : ∀ I ⊆ S, I.Nonempty → ∑ P : Finpartition I, ∏ B ∈ P.parts, κ' B = ψ' I := by
    intro I hIS hIne; by_cases hrI : r₀ ∈ I
    · rcases (Finset.one_le_card.mpr hIne).eq_or_lt with h1 | hge2
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1.symm
        have hxr : x = r₀ := (Finset.mem_singleton.mp hrI).symm; subst hxr
        have huniv : (Finset.univ : Finset (Finpartition ({x} : Finset ι))) =
            {Finpartition.indiscrete (Finset.singleton_ne_empty x)} := by
          ext P; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          have h1' := P.card_parts_le_card; have h2' := Finset.one_le_card.mpr
            (P.parts_nonempty (Finset.singleton_ne_empty x)); simp at h1'
          obtain ⟨B, hB⟩ := Finset.card_eq_one.mp (by omega : P.parts.card = 1)
          have hBS : B = {x} := by have := P.sup_parts; rw [hB] at this; simpa using this
          ext J; simp [hB, hBS]
        rw [huniv, Finset.sum_singleton, Finpartition.indiscrete_parts, Finset.prod_singleton,
          hψ' {x} hIS, ite_eq_left hrI, Finset.erase_singleton,
          show ψ ∅ = 1 from by simp [ψ], mul_one]; simp [κ', κ₀, setCumulant_singleton]
      · have hIne' : (I.erase r₀).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hrI]; omega)
        have hP_split : ∀ P : Finpartition I, ∏ B ∈ P.parts, κ' B =
            (∏ B ∈ P.parts, setCumulant B ψ) -
              if {r₀} ∈ P.parts then a * ∏ B ∈ P.parts.erase {r₀}, setCumulant B ψ else 0 :=
          fun P ↦ by
            by_cases hmem : {r₀} ∈ P.parts
            · rw [ite_eq_left hmem, ← Finset.mul_prod_erase P.parts κ' hmem,
                ← Finset.mul_prod_erase P.parts (fun B ↦ setCumulant B ψ) hmem]
              have hrest : ∏ B ∈ P.parts.erase {r₀}, κ' B =
                  ∏ B ∈ P.parts.erase {r₀}, setCumulant B ψ :=
                Finset.prod_congr rfl fun B hB ↦ by
                  dsimp only [κ', κ₀]; rw [ite_eq_right (Finset.mem_erase.mp hB).1]
              rw [hrest]; simp only [κ', κ₀, ↓reduceIte]; ring
            · rw [ite_eq_right hmem, sub_zero]; exact Finset.prod_congr rfl fun B hB ↦ by
                dsimp only [κ', κ₀]; rw [ite_eq_right (fun (h : B = {r₀}) ↦ hmem (h ▸ hB))]
        simp_rw [hP_split, Finset.sum_sub_distrib, ← eq_sum_finpartition_prod_setCumulant hIne ψ,
          ← Finset.sum_filter]
        have hsub : ∑ P ∈ Finset.univ.filter (fun P : Finpartition I ↦ {r₀} ∈ P.parts),
            a * ∏ B ∈ P.parts.erase {r₀}, setCumulant B ψ = a * ψ (I.erase r₀) := by
          rw [← Finset.mul_sum, eq_sum_finpartition_prod_setCumulant hIne' ψ]
          congr 1; refine (Finset.sum_bij (fun Q _ ↦ (finpartitionSingletonEquiv hrI Q).1)
            (fun Q _ ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (finpartitionSingletonEquiv hrI Q).2⟩)
            (fun Q₁ _ Q₂ _ h ↦ (finpartitionSingletonEquiv hrI).injective (Subtype.ext h))
            (fun P hP ↦ ⟨(finpartitionSingletonEquiv hrI).symm ⟨P, (Finset.mem_filter.mp hP).2⟩,
              Finset.mem_univ _, congrArg Subtype.val ((finpartitionSingletonEquiv
                hrI).apply_symm_apply ⟨P, (Finset.mem_filter.mp hP).2⟩)⟩)
            (fun Q _ ↦ by
              have hnot : {r₀} ∉ Q.parts := fun h ↦
                (Finset.mem_erase.mp (Q.le h (Finset.mem_singleton_self r₀))).1 rfl
              simp [finpartitionSingletonEquiv, Finset.erase_insert hnot])).symm
        rw [hsub, hψ' I hIS, ite_eq_left hrI]
    · rw [hψ' I hIS, ite_eq_right hrI, eq_sum_finpartition_prod_setCumulant hIne ψ]
      refine Finset.sum_congr rfl fun P _ ↦ Finset.prod_congr rfl fun B hB ↦ ?_
      dsimp only [κ', κ₀]
      exact ite_eq_right fun (h : B = {r₀}) ↦ hrI (P.le hB (h ▸ Finset.mem_singleton_self r₀))
  have hind : ∀ n : ℕ, ∀ I ⊆ S, I.Nonempty → I.card = n → setCumulant I ψ' = κ' I := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro I hIS hIne hIn
      have heq1 := eq_sum_finpartition_prod_setCumulant hIne ψ'; have heq2 := hmob I hIS hIne
      have hrest : ∀ P : Finpartition I, P ≠ Finpartition.indiscrete hIne.ne_empty →
          ∏ B ∈ P.parts, setCumulant B ψ' = ∏ B ∈ P.parts, κ' B := fun P hP ↦
        Finset.prod_congr rfl fun B hB ↦ ih B.card (by
          have hle := Finset.card_le_card (P.le hB); rw [hIn] at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · exfalso; apply hP
            have hBI := Finset.eq_of_subset_of_card_le (P.le hB) (by rw [heq, hIn])
            have hIP : I ∈ P.parts := hBI ▸ hB
            ext J; simp only [Finpartition.indiscrete_parts, Finset.mem_singleton]
            exact ⟨fun hJ ↦ by_contra fun hne ↦ (P.nonempty_of_mem_parts hJ).ne_empty
              (disjoint_self.mp ((P.disjoint hJ hIP hne).mono_right (P.le hJ))), fun hJ ↦ hJ ▸ hIP⟩
          · exact hlt) B ((P.le hB).trans hIS) (P.nonempty_of_mem_parts hB) rfl
      rw [← Finset.add_sum_erase Finset.univ _
        (Finset.mem_univ (Finpartition.indiscrete hIne.ne_empty))] at heq1 heq2
      rw [heq1, Finset.sum_congr rfl fun P hP ↦ hrest P (Finset.mem_erase.mp hP).1] at heq2
      simp only [Finpartition.indiscrete_parts, Finset.prod_singleton] at heq2; linarith
  have hS_ne : S ≠ {r₀} := fun h ↦ by rw [h, Finset.card_singleton] at hS; omega
  rw [jointCumulant_def]
  calc setCumulant S ψ' = κ' S := hind S.card S Subset.rfl (Finset.card_pos.mp (by omega)) rfl
    _ = jointCumulant S X μ := by rw [jointCumulant_def]; simp [κ', κ₀, hS_ne, ψ]

/-- **Shift invariance of joint cumulants**: for `2 ≤ S.card`, `IsProbabilityMeasure μ`, and
integrable sub-products on `S`,
`jointCumulant S (fun r ω ↦ X r ω - c r) μ = jointCumulant S X μ`. -/
theorem jointCumulant_sub_const {ι Ω : Type*} {mΩ : MeasurableSpace Ω} [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Finset ι} (hS : 2 ≤ S.card) (c : ι → ℝ)
    {X : ι → Ω → ℝ} (hInt : ∀ I ⊆ S, I.Nonempty → Integrable (fun ω ↦ ∏ r ∈ I, X r ω) μ) :
    jointCumulant S (fun r ω ↦ X r ω - c r) μ = jointCumulant S X μ := by
  have hInt_all : ∀ I ⊆ S, Integrable (fun ω ↦ ∏ r ∈ I, X r ω) μ := fun I hIS ↦ by
    rcases I.eq_empty_or_nonempty with rfl | hIne
    · simp
    · exact hInt I hIS hIne
  suffices hstep : ∀ T ⊆ S,
      (∀ I ⊆ S, Integrable (fun ω ↦ ∏ r ∈ I, (if r ∈ T then X r ω - c r else X r ω)) μ) ∧
      jointCumulant S (fun r ω ↦ if r ∈ T then X r ω - c r else X r ω) μ =
        jointCumulant S X μ by
    refine Eq.trans ?_ (hstep S Subset.rfl).2; rw [jointCumulant_def, jointCumulant_def]
    exact setCumulant_congr fun _ hIS _ ↦ jointMomentSetFun_congr fun r hr _ ↦ by simp [hIS hr]
  intro T hTS; induction T using Finset.induction with
  | empty => exact ⟨fun I hIS ↦ hInt_all I hIS, by simp⟩
  | @insert r₀ T hr₀T ih =>
    have hr₀S := hTS (Finset.mem_insert_self r₀ T)
    obtain ⟨ih_int, ih_cum⟩ := ih (Finset.Subset.trans (Finset.subset_insert r₀ T) hTS)
    let Y : ι → Ω → ℝ := fun r ω ↦ if r ∈ T then X r ω - c r else X r ω
    have hY_eq : ∀ r ω, (if r ∈ insert r₀ T then X r ω - c r else X r ω) =
        if r = r₀ then Y r ω - c r₀ else Y r ω := fun r ω ↦ by
      by_cases hrr₀ : r = r₀ <;> simp [Y, hrr₀, hr₀T]
    refine ⟨fun I hIS ↦ ?_, ?_⟩
    · by_cases hrI : r₀ ∈ I
      · have hsplit : (fun ω ↦ ∏ r ∈ I, (if r ∈ insert r₀ T then X r ω - c r else X r ω)) =
            fun ω ↦ (∏ r ∈ I, Y r ω) - c r₀ * (∏ r ∈ I.erase r₀, Y r ω) := by
          ext ω; simp_rw [hY_eq]
          rw [← Finset.mul_prod_erase I _ hrI, ← Finset.mul_prod_erase I _ hrI, ite_eq_left rfl,
            Finset.prod_congr rfl fun r hr ↦ ite_eq_right (Finset.mem_erase.mp hr).1]; ring
        rw [hsplit]; exact (ih_int I hIS).sub
          ((ih_int (I.erase r₀) ((Finset.erase_subset r₀ I).trans hIS)).const_mul (c r₀))
      · refine (ih_int I hIS).congr (Filter.Eventually.of_forall fun ω ↦
          Finset.prod_congr rfl fun r hr ↦ ?_); simp [show r ≠ r₀ from fun h ↦ hrI (h ▸ hr)]
    · have hcongr : jointCumulant S (fun r ω ↦ if r ∈ insert r₀ T then X r ω - c r else X r ω) μ =
          jointCumulant S (fun r ω ↦ if r = r₀ then Y r ω - c r₀ else Y r ω) μ := by
        rw [jointCumulant_def, jointCumulant_def]
        exact setCumulant_congr fun _ _ _ ↦ jointMomentSetFun_congr fun r _ ω ↦ hY_eq r ω
      rw [hcongr, jointCumulant_update_sub_const hS hr₀S (c r₀) ih_int, ih_cum]

/-- **Centered determinantal edge-indicator joint cumulant formula** for
`2 ≤ Fintype.card ι`. -/
theorem jointCumulant_sub_const_eq_sum_fullCycles {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Matrix ι ι ℝ} {X : ι → Ω → ℝ}
    (hInt : ∀ I : Finset ι, I.Nonempty → Integrable (fun ω ↦ ∏ r ∈ I, X r ω) μ)
    (hdet : ∀ I : Finset ι, I.Nonempty →
      ∫ ω, (∏ r ∈ I, X r ω) ∂μ = (A.submatrix ((↑) : I → ι) ((↑) : I → ι)).det) (c : ι → ℝ) :
    jointCumulant Finset.univ (fun r ω ↦ X r ω - c r) μ =
      (-1 : ℝ) ^ (Fintype.card ι - 1) * ∑ σ ∈ fullCycles ι, ∏ r : ι, A r (σ r) := by
  rw [jointCumulant_sub_const (by simpa using hcard) c (fun I _ hI ↦ hInt I hI),
    jointCumulant_eq_sum_fullCycles hcard hdet]

/-- Concrete `Fin 2` witness on a `Fin 4` probability space with cumulant `-1 / 16`. -/
theorem exists_det_indicator_cumulant_fin2_witness :
    ∃ (μ : Measure (Fin 4)) (_ : IsProbabilityMeasure μ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (X : Fin 2 → Fin 4 → ℝ), (∀ r ω, X r ω = 0 ∨ X r ω = 1) ∧
      (∀ I : Finset (Fin 2),
        ∫ ω, (∏ r ∈ I, X r ω) ∂μ = (A.submatrix ((↑) : I → Fin 2) ((↑) : I → Fin 2)).det) ∧
      (∀ v : Fin 2 → ℝ,
        ∫ ω, (∏ r : Fin 2, (1 + v r * X r ω)) ∂μ = (1 + Matrix.diagonal v * A).det) ∧
      jointCumulant Finset.univ X μ = -(1 / 16 : ℝ) ∧
      jointCumulant Finset.univ (fun r ω ↦ X r ω - 1 / 2) μ = -(1 / 16 : ℝ) ∧
      jointCumulant Finset.univ X μ = (-1 : ℝ) ^ (Fintype.card (Fin 2) - 1) *
        ∑ σ ∈ fullCycles (Fin 2), ∏ r : Fin 2, A r (σ r) := by
  let μ : Measure (Fin 4) := (3 / 16 : ℝ≥0∞) • Measure.dirac 0 +
    (5 / 16 : ℝ≥0∞) • Measure.dirac 1 + (5 / 16 : ℝ≥0∞) • Measure.dirac 2 +
    (3 / 16 : ℝ≥0∞) • Measure.dirac 3
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div]; norm_num
    exact ENNReal.div_self (by simp) (by simp)⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else 1 / 4
  let X : Fin 2 → Fin 4 → ℝ := fun r ω ↦ match r with
    | 0 => if ω = 0 ∨ ω = 1 then 1 else 0 | 1 => if ω = 0 ∨ ω = 2 then 1 else 0
  have h01 : ∀ r ω, X r ω = 0 ∨ X r ω = 1 := fun r ω ↦ by fin_cases r <;> fin_cases ω <;> simp [X]
  have hint_eval : ∀ g : Fin 4 → ℝ, ∫ ω, g ω ∂μ = (3 / 16 : ℝ) * g 0 +
      (5 / 16 : ℝ) * g 1 + (5 / 16 : ℝ) * g 2 + (3 / 16 : ℝ) * g 3 := fun g ↦ by
    have hi : ∀ (c : ℝ≥0∞) (k : Fin 4), c ≠ ∞ → Integrable g (c • Measure.dirac k) :=
      fun _ _ hc ↦ Integrable.of_finite.smul_measure hc
    have h0 := hi (3 / 16) 0 (ENNReal.div_ne_top (by simp) (by simp))
    have h1 := hi (5 / 16) 1 (ENNReal.div_ne_top (by simp) (by simp))
    have h2 := hi (5 / 16) 2 (ENNReal.div_ne_top (by simp) (by simp))
    have h3 := hi (3 / 16) 3 (ENNReal.div_ne_top (by simp) (by simp))
    simp only [μ, integral_add_measure ((h0.add_measure h1).add_measure h2) h3,
      integral_add_measure (h0.add_measure h1) h2, integral_add_measure h0 h1,
      integral_smul_measure, integral_dirac, smul_eq_mul]; norm_num [ENNReal.toReal_div]
  have hdet : ∀ I : Finset (Fin 2),
      ∫ ω, (∏ r ∈ I, X r ω) ∂μ = (A.submatrix ((↑) : I → Fin 2) ((↑) : I → Fin 2)).det := by
    intro I; rw [hint_eval]
    have hcases : I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {0, 1} := by
      by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
      exacts [Or.inr (Or.inr (Or.inr (by ext x; fin_cases x <;> simp [h0, h1]))),
        Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1])),
        Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1]))),
        Or.inl (by ext x; fin_cases x <;> simp [h0, h1])]
    rcases hcases with rfl | rfl | rfl | rfl <;> try (simp [X, A]; norm_num; done)
    · rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
      let e : Fin 2 ≃ ({0, 1} : Finset (Fin 2)) := ⟨fun i ↦ ⟨i, by fin_cases i <;> simp⟩,
        fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩
      rw [← Matrix.det_submatrix_equiv_self e, Matrix.submatrix_submatrix, Matrix.det_fin_two]
      simp [e, A, X]; norm_num
  have hcum := jointCumulant_eq_sum_fullCycles (μ := μ) le_rfl (fun I _ ↦ hdet I)
  have hcum_sub := jointCumulant_sub_const_eq_sum_fullCycles (μ := μ) le_rfl
    (fun I _ ↦ integrable_finset_prod_of_mem_zero_one h01 (fun _ ↦ measurable_of_finite _) I)
    (fun I _ ↦ hdet I) (fun _ ↦ 1 / 2)
  have hval : (-1 : ℝ) ^ (Fintype.card (Fin 2) - 1) *
      ∑ σ ∈ fullCycles (Fin 2), ∏ r : Fin 2, A r (σ r) = -(1 / 16 : ℝ) := by
    have hcyc_univ : fullCycles (Fin 2) = {Equiv.swap 0 1} := by
      ext σ; rw [mem_fullCycles, Finset.mem_singleton]; constructor
      · rintro ⟨hcyc, _⟩; by_cases h0 : σ 0 = 0
        · have h1 : σ 1 = 1 := by by_contra hne; have h01 : σ 1 = 0 := by omega
                                  exact absurd (σ.injective (h0.trans h01.symm)) (by decide)
          have hσ1 : σ = 1 := by ext i; fin_cases i <;> simp [h0, h1]
          exact absurd (hσ1 ▸ hcyc) Equiv.Perm.not_isCycle_one
        · have h0' : σ 0 = 1 := by omega
          have h1 : σ 1 = 0 := by by_contra hne; have h11 : σ 1 = 1 := by omega
                                  exact absurd (σ.injective (h0'.trans h11.symm)) (by decide)
          ext i; fin_cases i <;> simp [h0', h1]
      · rintro rfl; exact ⟨Equiv.Perm.isCycle_swap (by decide : (0 : Fin 2) ≠ 1),
          by rw [Equiv.Perm.support_swap (by decide : (0 : Fin 2) ≠ 1)]; simp⟩
    rw [hcyc_univ, Finset.sum_singleton, Fintype.card_fin]; simp [A, Fin.prod_univ_two]; norm_num
  exact ⟨μ, hprob, A, X, h01, hdet, integral_prod_one_add_mul_eq_det_of_zero_one (μ := μ) h01
    (fun _ ↦ measurable_of_finite _) hdet, hcum.trans hval, hcum_sub.trans hval, hcum⟩
end CumulantCycleFormula
end ProbabilityTheory
