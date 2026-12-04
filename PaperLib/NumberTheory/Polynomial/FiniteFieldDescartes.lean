module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.FieldTheory.Finite.Basic

/-!
# Strong Finite-Field Descartes Rule Conjecture

Canonical open-conjecture `Prop` predicate and unconditional boundary results for the strong
finite-field Descartes rule over prime-order subgroups of $(\mathbb{Z}/p\mathbb{Z})^\times$
(Li and Wu, 2026; Malavolta and Rosen, 2026).

## Main declarations

- `PaperLib.ZMod.sparseSubgroupPoly`, `PaperLib.ZMod.sparseSubgroupPoly_def`,
  `PaperLib.ZMod.eval_sparseSubgroupPoly`, `PaperLib.ZMod.sparseSubgroupPoly_zero`,
  `PaperLib.ZMod.orderSubgroup`, `PaperLib.ZMod.orderSubgroup_def`,
  `PaperLib.ZMod.mem_orderSubgroup`, `PaperLib.ZMod.instDecidablePredMemOrderSubgroup`,
  `PaperLib.ZMod.orderSubgroup_eq_zpowers`, `PaperLib.ZMod.natCard_orderSubgroup_eq`,
  `PaperLib.ZMod.card_orderSubgroup_eq`, `PaperLib.ZMod.exists_orderOf_eq_of_dvd`.
- `PaperLib.ZMod.StrongFiniteFieldDescartesRuleFor`,
  `PaperLib.ZMod.strongFiniteFieldDescartesRuleFor_def`,
  `PaperLib.ZMod.strongFiniteFieldDescartesRuleFor_iff`,
  `PaperLib.ZMod.StrongFiniteFieldDescartesRuleFor.mono`,
  `PaperLib.ZMod.StrongFiniteFieldDescartesRule`,
  `PaperLib.ZMod.strongFiniteFieldDescartesRule_def`,
  `PaperLib.ZMod.strongFiniteFieldDescartesRule_iff`,
  `PaperLib.ZMod.StrongFiniteFieldDescartesRule.exists_eval_ne_zero`.
- `PaperLib.ZMod.card_roots_sparseSubgroupPoly_le_zero_of_k_eq_one`,
  `PaperLib.ZMod.card_roots_sparseSubgroupPoly_le_one_of_k_eq_two`,
  `PaperLib.ZMod.not_strongFiniteFieldDescartesRuleFor_of_one_le_delta`,
  `PaperLib.ZMod.strongFiniteFieldDescartesRuleFor_nonpos_delta`,
  `PaperLib.ZMod.strongFiniteFieldDescartesRuleFor_of_one_le_eps`,
  `PaperLib.ZMod.not_strongFiniteFieldDescartesRuleFor_of_nonpos_eps_of_pos_delta`.

## References

- J. Li and M. Wu, *Identity Testing for Circuits with Exponentiation Gates*,
  17th Innovations in Theoretical Computer Science Conference (ITCS 2026), LIPIcs.
- G. Malavolta and A. Rosen, *Uncertainty Principles for the Number Theoretic Transform*, 2026.
-/

public section

open scoped Polynomial

namespace PaperLib.ZMod

/-! ### 1. Sparse Subgroup Polynomials and Torsion Subgroups -/

/-- The sparse subgroup polynomial `∑ j : Fin k, C (β j) * X ^ (α j).val` over `ZMod p`
supported on exponents `(α j).val` lifted from `ZMod q` with coefficients `β j`. -/
noncomputable def sparseSubgroupPoly {p q k : ℕ} (α : Fin k → ZMod q) (β : Fin k → ZMod p) :
    (ZMod p)[X] :=
  ∑ j : Fin k, Polynomial.C (β j) * Polynomial.X ^ (α j).val

lemma sparseSubgroupPoly_def {p q k : ℕ} (α : Fin k → ZMod q) (β : Fin k → ZMod p) :
    sparseSubgroupPoly α β = ∑ j : Fin k, Polynomial.C (β j) * Polynomial.X ^ (α j).val := by
  rfl

@[simp, grind =]
theorem eval_sparseSubgroupPoly {p q k : ℕ} (α : Fin k → ZMod q) (β : Fin k → ZMod p)
    (z : ZMod p) : (sparseSubgroupPoly α β).eval z = ∑ j : Fin k, β j * z ^ (α j).val := by
  simp [sparseSubgroupPoly, Polynomial.eval_finsetSum]

@[simp, grind =]
theorem sparseSubgroupPoly_zero {p q k : ℕ} (α : Fin k → ZMod q) :
    sparseSubgroupPoly α (0 : Fin k → ZMod p) = 0 := by simp [sparseSubgroupPoly]

/-- The subgroup `{u : (ZMod p)ˣ | u ^ q = 1}` of `q`-torsion units modulo `p`. -/
def orderSubgroup (p q : ℕ) : Subgroup (ZMod p)ˣ where
  carrier := {u : (ZMod p)ˣ | u ^ q = 1}
  mul_mem' {u v} hu hv := by simp_all [mul_pow]
  one_mem' := one_pow q
  inv_mem' {u} hu := by simp_all [inv_pow]

lemma orderSubgroup_def (p q : ℕ) :
    (orderSubgroup p q : Set (ZMod p)ˣ) = {u : (ZMod p)ˣ | u ^ q = 1} := by
  rfl

@[simp, grind =]
theorem mem_orderSubgroup {p q : ℕ} {u : (ZMod p)ˣ} : u ∈ orderSubgroup p q ↔ u ^ q = 1 := Iff.rfl

/-- Decidability of membership in `PaperLib.ZMod.orderSubgroup p q`. -/
instance instDecidablePredMemOrderSubgroup (p q : ℕ) : DecidablePred (· ∈ orderSubgroup p q) :=
  fun u ↦ decidable_of_iff (u ^ q = 1) mem_orderSubgroup.symm

/-- For a prime `p` and `γ : (ZMod p)ˣ` of order `q`, `PaperLib.ZMod.orderSubgroup p q` equals
`Subgroup.zpowers γ` via cyclicity of `(ZMod p)ˣ`. -/
theorem orderSubgroup_eq_zpowers {p q : ℕ} (hp : p.Prime) {γ : (ZMod p)ˣ}
    (hγ : orderOf γ = q) : orderSubgroup p q = Subgroup.zpowers γ := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hp_ne : NeZero p := ⟨hp.ne_zero⟩
  have hle : Subgroup.zpowers γ ≤ orderSubgroup p q := by
    rintro u hu; obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    rw [mem_orderSubgroup, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      ← hγ, pow_orderOf_eq_one, one_zpow]
  have hcard_le : Nat.card (orderSubgroup p q) ≤ Nat.card (Subgroup.zpowers γ) := by
    classical
    rw [Nat.card_zpowers, hγ, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simpa [mem_orderSubgroup] using
      IsCyclic.card_pow_eq_one_le (α := (ZMod p)ˣ) (hγ ▸ orderOf_pos γ)
  exact (Subgroup.eq_of_le_of_card_ge hle hcard_le).symm

/-- For a prime `p` and `γ : (ZMod p)ˣ` of order `q`, `Nat.card (orderSubgroup p q) = q`. -/
theorem natCard_orderSubgroup_eq {p q : ℕ} (hp : p.Prime) {γ : (ZMod p)ˣ}
    (hγ : orderOf γ = q) : Nat.card (orderSubgroup p q) = q := by
  rw [orderSubgroup_eq_zpowers hp hγ, Nat.card_zpowers, hγ]

/-- For a prime `p` (with `[NeZero p]`) and `γ : (ZMod p)ˣ` of order `q`,
`Fintype.card (orderSubgroup p q) = q`. -/
theorem card_orderSubgroup_eq {p q : ℕ} [NeZero p] (hp : p.Prime) {γ : (ZMod p)ˣ}
    (hγ : orderOf γ = q) : Fintype.card (orderSubgroup p q) = q := by
  rw [← Nat.card_eq_fintype_card, natCard_orderSubgroup_eq hp hγ]

/-- For every prime `p` and divisor `q ∣ p - 1`, there exists `γ : (ZMod p)ˣ` with
`orderOf γ = q`. -/
theorem exists_orderOf_eq_of_dvd {p q : ℕ} (hp : p.Prime) (hdvd : q ∣ p - 1) :
    ∃ γ : (ZMod p)ˣ, orderOf γ = q := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hp_ne : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ Nat.sub_pos_of_lt hp.one_lt)
  refine ⟨g ^ m, ?_⟩
  rw [orderOf_pow g, hg, hm, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ hm0]

private lemma exists_prime_pair_with_orderOf (Q₀ P₀ N₀ : ℕ) :
    ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ Q₀ ≤ q ∧ N₀ ≤ q ∧ P₀ ≤ p ∧ q ∣ p - 1 ∧
      ∃ γ : (ZMod p)ˣ, orderOf γ = q := by
  obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (max Q₀ (max 2 N₀))
  set K : ℕ := max P₀ 2; set M : ℕ := K.factorial * q; set S : ℕ := ∑ i ∈ Finset.range q, M ^ i
  have hM2 : 2 ≤ M := le_trans hq.two_le (Nat.le_mul_of_pos_left q K.factorial_pos)
  have hS1 : 1 < S := by
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range q := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by have := hq.two_le; omega)
    have hsum : 1 + M ≤ S := by simpa using Finset.sum_le_sum_of_subset (f := fun i ↦ M ^ i) hsub
    omega
  set p : ℕ := S.minFac
  have hp : p.Prime := Nat.minFac_prime hS1.ne'; have hpS : p ∣ S := Nat.minFac_dvd S
  have hS_split : S = (∑ i ∈ Finset.range (q - 1), M ^ (i + 1)) + 1 := by
    dsimp [S]; conv_lhs => rw [← Nat.sub_add_cancel hq.pos, Finset.sum_range_succ']; simp
  have hnpM : ¬ p ∣ M := fun hpM ↦ hp.ne_one <| Nat.dvd_one.mp <| (Nat.dvd_add_right
    (Finset.dvd_sum fun i _ ↦ dvd_trans hpM (dvd_pow_self M (Nat.succ_ne_zero i)))).mp
    (hS_split ▸ hpS)
  have hKp : K ≤ p :=
    not_lt.mp fun hlt ↦ hnpM (dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hlt.le) q)
  have hnpq : ¬ p ∣ q := fun hpq ↦ hnpM (dvd_mul_of_dvd_right hpq K.factorial)
  have hp_fact : Fact p.Prime := ⟨hp⟩
  let γ : (ZMod p)ˣ := Units.mk0 (M : ZMod p) (mt (ZMod.natCast_eq_zero_iff M p).mp hnpM)
  have hS0 : (S : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff S p).mpr hpS
  have hγq : γ ^ q = 1 := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0, ← sub_eq_zero,
      ← geom_sum_mul (M : ZMod p) q]
    have hS_cast : (∑ i ∈ Finset.range q, (M : ZMod p) ^ i) = (S : ZMod p) := by simp [S]
    rw [hS_cast, hS0, zero_mul]
  have hγ_ne : γ ≠ 1 := fun h1 ↦ hnpq <| (ZMod.natCast_eq_zero_iff q p).mp <| by
    have hM1 : (M : ZMod p) = 1 := by simpa [γ] using congr_arg Units.val h1
    have hq_cast : (q : ZMod p) = (S : ZMod p) := by simp [S, hM1]
    rw [hq_cast, hS0]
  have hord : orderOf γ = q := (hq.eq_one_or_self_of_dvd _
    (orderOf_dvd_of_pow_eq_one hγq)).resolve_left (mt orderOf_eq_one_iff.mp hγ_ne)
  exact ⟨q, p, hq, hp, (le_max_left _ _).trans hq_ge,
    (le_max_right _ _).trans ((le_max_right _ _).trans hq_ge), (le_max_left P₀ 2).trans hKp,
    hord ▸ ZMod.orderOf_units_dvd_card_sub_one γ, γ, hord⟩

private lemma injective_natCast_fin {k q : ℕ} (hq0 : 0 < q) (hk : k ≤ q) :
    Function.Injective (fun j : Fin k ↦ (j.val : ZMod q)) := fun i j hij ↦ by
  have hq_ne : NeZero q := ⟨hq0.ne'⟩
  have hval := congr_arg ZMod.val hij
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hk),
    Nat.mod_eq_of_lt (j.isLt.trans_le hk)] at hval
  exact Fin.ext hval

/-! ### 2. Statement of the Strong Finite-Field Descartes Rule Conjecture -/

/-- Parameterized strong finite-field Descartes rule at root-fraction threshold `ε` and sparsity
exponent `δ`: for all sufficiently large primes `q` and `p` with `q ∣ p - 1`, any `γ : (ZMod p)ˣ`
of order `q`, and any nonzero `k`-sparse subgroup polynomial with `k ≤ q ^ δ` and distinct
exponents in `ZMod q`, at most `ε * q` elements of `orderSubgroup p q` are roots. -/
def StrongFiniteFieldDescartesRuleFor (ε δ : ℝ) : Prop :=
  ∃ Q₀ P₀ : ℕ, ∀ q p : ℕ, q.Prime → ∀ (hp : p.Prime), Q₀ ≤ q → P₀ ≤ p → q ∣ p - 1 →
    ∀ (γ : (ZMod p)ˣ), orderOf γ = q → ∀ (k : ℕ), (k : ℝ) ≤ (q : ℝ) ^ δ →
      ∀ (α : Fin k → ZMod q), Function.Injective α → ∀ (β : Fin k → ZMod p), β ≠ 0 →
        have : NeZero p := ⟨hp.ne_zero⟩
        ((Finset.univ.filter fun u : orderSubgroup p q ↦
          (sparseSubgroupPoly α β).eval (u.1 : ZMod p) = 0).card : ℝ) ≤ ε * (q : ℝ)

lemma strongFiniteFieldDescartesRuleFor_def (ε δ : ℝ) :
    StrongFiniteFieldDescartesRuleFor ε δ =
      (∃ Q₀ P₀ : ℕ, ∀ q p : ℕ, q.Prime → ∀ (hp : p.Prime), Q₀ ≤ q → P₀ ≤ p → q ∣ p - 1 →
        ∀ (γ : (ZMod p)ˣ), orderOf γ = q → ∀ (k : ℕ), (k : ℝ) ≤ (q : ℝ) ^ δ →
          ∀ (α : Fin k → ZMod q), Function.Injective α → ∀ (β : Fin k → ZMod p), β ≠ 0 →
            have : NeZero p := ⟨hp.ne_zero⟩
            ((Finset.univ.filter fun u : orderSubgroup p q ↦
              (sparseSubgroupPoly α β).eval (u.1 : ZMod p) = 0).card : ℝ) ≤ ε * (q : ℝ)) := by
  rfl

@[grind =]
theorem strongFiniteFieldDescartesRuleFor_iff (ε δ : ℝ) :
    StrongFiniteFieldDescartesRuleFor ε δ ↔
      ∃ Q₀ P₀ : ℕ, ∀ q p : ℕ, q.Prime → ∀ (hp : p.Prime), Q₀ ≤ q → P₀ ≤ p → q ∣ p - 1 →
        ∀ (γ : (ZMod p)ˣ), orderOf γ = q → ∀ (k : ℕ), (k : ℝ) ≤ (q : ℝ) ^ δ →
          ∀ (α : Fin k → ZMod q), Function.Injective α → ∀ (β : Fin k → ZMod p), β ≠ 0 →
            have : NeZero p := ⟨hp.ne_zero⟩
            ((Finset.univ.filter fun u : orderSubgroup p q ↦
              (sparseSubgroupPoly α β).eval (u.1 : ZMod p) = 0).card : ℝ) ≤ ε * (q : ℝ) :=
  Iff.rfl

/-- **Strong Finite-Field Descartes Rule** (open conjecture): there exist constants
$\varepsilon \in (0, 1)$ and $\delta \in (0, 1)$ such that `StrongFiniteFieldDescartesRuleFor ε δ`
holds. Formulated by J. Li and M. Wu (*Identity Testing for Circuits with Exponentiation Gates*,
ITCS 2026) and studied by G. Malavolta and A. Rosen (*Uncertainty Principles for the Number
Theoretic Transform*, 2026). -/
def StrongFiniteFieldDescartesRule : Prop :=
  ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ ∈ Set.Ioo (0 : ℝ) 1, StrongFiniteFieldDescartesRuleFor ε δ

lemma strongFiniteFieldDescartesRule_def : StrongFiniteFieldDescartesRule =
    (∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      StrongFiniteFieldDescartesRuleFor ε δ) := by
  rfl

@[grind =]
theorem strongFiniteFieldDescartesRule_iff : StrongFiniteFieldDescartesRule ↔
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      StrongFiniteFieldDescartesRuleFor ε δ := Iff.rfl

/-- Monotonicity of `StrongFiniteFieldDescartesRuleFor`: increasing `ε` or decreasing `δ`
preserves the bound. -/
theorem StrongFiniteFieldDescartesRuleFor.mono {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h : StrongFiniteFieldDescartesRuleFor ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₂ ≤ δ₁) :
    StrongFiniteFieldDescartesRuleFor ε₂ δ₂ := by
  obtain ⟨Q₀, P₀, h⟩ := h
  refine ⟨Q₀, P₀, fun q p hq hp hQ hP hdvd γ hγ k hk α hα β hβ ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.one_lt.le
  exact (h q p hq hp hQ hP hdvd γ hγ k
    (hk.trans (Real.rpow_le_rpow_of_exponent_le hq1 hδ)) α hα β hβ).trans
    (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg q))

/-- Conditional identity-testing consequence: assuming `StrongFiniteFieldDescartesRule`, for
some `δ ∈ (0, 1)` and thresholds `Q₀, P₀`, every nonzero `k`-sparse subgroup polynomial with
`k ≤ q ^ δ` has at least one non-root in `orderSubgroup p q`. -/
theorem StrongFiniteFieldDescartesRule.exists_eval_ne_zero (hD : StrongFiniteFieldDescartesRule) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ Q₀ P₀ : ℕ,
      ∀ q p : ℕ, q.Prime → p.Prime → Q₀ ≤ q → P₀ ≤ p → q ∣ p - 1 →
        ∀ (γ : (ZMod p)ˣ), orderOf γ = q → ∀ (k : ℕ), (k : ℝ) ≤ (q : ℝ) ^ δ →
          ∀ (α : Fin k → ZMod q), Function.Injective α → ∀ (β : Fin k → ZMod p), β ≠ 0 →
            ∃ u : orderSubgroup p q, (sparseSubgroupPoly α β).eval (u.1 : ZMod p) ≠ 0 := by
  obtain ⟨ε, hε, δ, hδ, Q₀, P₀, hrule⟩ := hD
  refine ⟨δ, hδ, Q₀, P₀, fun q p hq hp hQ hP hdvd γ hγ k hk α hα β hβ ↦ ?_⟩
  have hp0 : NeZero p := ⟨hp.ne_zero⟩
  by_contra hall; push Not at hall
  have hcard : (Finset.univ.filter fun u : orderSubgroup p q ↦
      (sparseSubgroupPoly α β).eval (u.1 : ZMod p) = 0).card = q := by
    rw [Finset.filter_true_of_mem (fun u _ ↦ hall u), Finset.card_univ, card_orderSubgroup_eq hp hγ]
  have hle := hrule q p hq hp hQ hP hdvd γ hγ k hk α hα β hβ
  dsimp only at hle; rw [hcard] at hle
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  nlinarith [hε.2]

/-! ### 3. Unconditional Bounds for `k = 1` and `k = 2` -/

/-- Unconditional `k = 1` bound: a nonzero 1-term sparse subgroup polynomial has zero roots in
`orderSubgroup p q`. -/
theorem card_roots_sparseSubgroupPoly_le_zero_of_k_eq_one {p q : ℕ} [NeZero p]
    {α : Fin 1 → ZMod q} {β : Fin 1 → ZMod p} (hβ : β ≠ 0) :
    (Finset.univ.filter fun u : orderSubgroup p q ↦
      (sparseSubgroupPoly α β).eval (u.1 : ZMod p) = 0).card ≤ 0 := by
  have hβ0 : β 0 ≠ 0 := fun h0 ↦ hβ (funext fun i ↦ Fin.fin_one_eq_zero i ▸ h0)
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ hev; rw [eval_sparseSubgroupPoly, Fin.sum_univ_one] at hev
  exact hβ0 ((u.1.isUnit.pow _).mul_left_eq_zero.mp hev)

/-- Unconditional `k = 2` bound: for primes `p, q`, injective `α : Fin 2 → ZMod q`, and nonzero
`β : Fin 2 → ZMod p`, `sparseSubgroupPoly α β` has at most `1` root in `orderSubgroup p q`. -/
theorem card_roots_sparseSubgroupPoly_le_one_of_k_eq_two {p q : ℕ} [NeZero p]
    (hq : q.Prime) (hp : p.Prime) {α : Fin 2 → ZMod q} (hα : Function.Injective α)
    {β : Fin 2 → ZMod p} (hβ : β ≠ 0) :
    (Finset.univ.filter fun u : orderSubgroup p q ↦
      (sparseSubgroupPoly α β).eval (u.1 : ZMod p) = 0).card ≤ 1 := by
  have hp_fact : Fact p.Prime := ⟨hp⟩; have hq_ne : NeZero q := ⟨hq.ne_zero⟩
  by_cases h0 : β 0 = 0
  · have h1 : β 1 ≠ 0 := fun h1 ↦ hβ (funext fun i ↦ by fin_cases i <;> assumption)
    refine Finset.card_le_one.mpr fun u₁ hu₁ ↦ False.elim ?_
    have hev := (Finset.mem_filter.mp hu₁).2
    rw [eval_sparseSubgroupPoly, Fin.sum_univ_two, h0, zero_mul, zero_add] at hev
    exact h1 ((u₁.1.isUnit.pow _).mul_left_eq_zero.mp hev)
  · refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
    have hev₁ := (Finset.mem_filter.mp hu₁).2; have hev₂ := (Finset.mem_filter.mp hu₂).2
    rw [eval_sparseSubgroupPoly, Fin.sum_univ_two] at hev₁ hev₂
    have hmul : β 0 * ((u₁.1 : ZMod p) ^ (α 0).val * (u₂.1 : ZMod p) ^ (α 1).val -
        (u₂.1 : ZMod p) ^ (α 0).val * (u₁.1 : ZMod p) ^ (α 1).val) = 0 := by
      have e1 := eq_neg_of_add_eq_zero_left hev₁; have e2 := eq_neg_of_add_eq_zero_left hev₂
      linear_combination (u₂.1 : ZMod p) ^ (α 1).val * e1 - (u₁.1 : ZMod p) ^ (α 1).val * e2
    have heq_units : u₁.1 ^ (α 0).val * u₂.1 ^ (α 1).val =
        u₂.1 ^ (α 0).val * u₁.1 ^ (α 1).val := Units.val_injective <| by
      simpa [Units.val_mul, Units.val_pow_eq_pow_val] using
        sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h0)
    let w : (ZMod p)ˣ := u₁.1 * u₂.1⁻¹
    have hw_zpow : w ^ (((α 0).val : ℤ) - ((α 1).val : ℤ)) = 1 := by
      rw [zpow_sub, zpow_natCast, zpow_natCast, mul_inv_eq_one]
      simp only [w, mul_pow, inv_pow]
      calc u₁.1 ^ (α 0).val * (u₂.1 ^ (α 0).val)⁻¹
          = (u₁.1 ^ (α 0).val * u₂.1 ^ (α 1).val) * (u₂.1 ^ (α 1).val)⁻¹ *
              (u₂.1 ^ (α 0).val)⁻¹ := by rw [mul_inv_cancel_right]
        _ = (u₁.1 ^ (α 1).val * (u₂.1 ^ (α 1).val)⁻¹) *
              (u₂.1 ^ (α 0).val * (u₂.1 ^ (α 0).val)⁻¹) := by rw [heq_units]; ac_rfl
        _ = u₁.1 ^ (α 1).val * (u₂.1 ^ (α 1).val)⁻¹ := by rw [mul_inv_cancel, mul_one]
    have hwq : w ^ q = 1 := by
      dsimp [w]; rw [mul_pow, inv_pow, mem_orderSubgroup.mp u₁.2, mem_orderSubgroup.mp u₂.2]
      simp
    rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hwq) with hord1 | hordq
    · exact Subtype.ext (mul_inv_eq_one.mp (orderOf_eq_one_iff.mp hord1))
    · exfalso
      have hdvd_z : (orderOf w : ℤ) ∣ ((α 0).val : ℤ) - ((α 1).val : ℤ) :=
        orderOf_dvd_iff_zpow_eq_one.mpr hw_zpow
      rw [hordq] at hdvd_z
      have ha01 : α 0 = α 1 := by
        rw [← ZMod.natCast_zmod_val (α 0), ← ZMod.natCast_zmod_val (α 1)]
        simpa [sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd_z
      exact absurd (hα ha01) (by decide)

/-! ### 4. Boundary Sharpness Witnesses -/

/-- Unconditional sharpness at `δ ≥ 1`: for every `ε < 1` and `1 ≤ δ`,
`StrongFiniteFieldDescartesRuleFor ε δ` fails, witnessed by `∑ j : Fin q, X ^ j.val`, which
vanishes on every nontrivial element of `orderSubgroup p q` (`q - 1` roots). -/
theorem not_strongFiniteFieldDescartesRuleFor_of_one_le_delta {ε δ : ℝ} (hε : ε < 1)
    (hδ : 1 ≤ δ) : ¬ StrongFiniteFieldDescartesRuleFor ε δ := by
  intro ⟨Q₀, P₀, hrule⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - ε))
  obtain ⟨q, p, hq, hp, hqQ, hqN, hpP, hq_dvd, γ, hγ⟩ := exists_prime_pair_with_orderOf Q₀ P₀ N
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hq_ne : NeZero q := ⟨hq.ne_zero⟩; have hp_ne : NeZero p := ⟨hp.ne_zero⟩
  let α : Fin q → ZMod q := fun j ↦ (j.val : ZMod q); let β : Fin q → ZMod p := fun _ ↦ 1
  have hk : (q : ℝ) ≤ (q : ℝ) ^ δ := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq.one_lt.le) hδ
  have hβ : β ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [β] using congr_fun h0 ⟨0, hq.pos⟩)
  have hbound := hrule q p hq hp hqQ hpP hq_dvd γ hγ q hk α
    (injective_natCast_fin hq.pos le_rfl) β hβ
  dsimp only at hbound
  have hsub : Finset.univ.erase (1 : orderSubgroup p q) ⊆ Finset.univ.filter fun u :
      orderSubgroup p q ↦ (sparseSubgroupPoly α β).eval (u.1 : ZMod p) = 0 := fun u hu ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
    have hu_sub : (u.1 : ZMod p) - 1 ≠ 0 := sub_ne_zero.mpr fun hval ↦
      (Finset.mem_erase.mp hu).1 (Subtype.ext (Units.val_injective hval))
    have hev : (sparseSubgroupPoly α β).eval (u.1 : ZMod p) =
        ∑ j ∈ Finset.range q, (u.1 : ZMod p) ^ j := by
      rw [eval_sparseSubgroupPoly, ← Fin.sum_univ_eq_sum_range (fun j ↦ (u.1 : ZMod p) ^ j) q]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [α, β, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
    have hmul : (sparseSubgroupPoly α β).eval (u.1 : ZMod p) * ((u.1 : ZMod p) - 1) = 0 := by
      rw [hev, geom_sum_mul]
      have hpow : (u.1 : ZMod p) ^ q = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val (mem_orderSubgroup.mp u.2)
      rw [hpow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right hu_sub
  have hcard : q - 1 ≤ (Finset.univ.filter fun u : orderSubgroup p q ↦
      (sparseSubgroupPoly α β).eval (u.1 : ZMod p) = 0).card :=
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      card_orderSubgroup_eq hp hγ] :
      (Finset.univ.erase (1 : orderSubgroup p q)).card = q - 1) ▸ Finset.card_le_card hsub
  have hcardR : (q : ℝ) - 1 ≤ ε * (q : ℝ) :=
    (by rw [Nat.cast_sub hq.pos, Nat.cast_one] : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1) ▸
      (Nat.cast_le (α := ℝ).mpr hcard).trans hbound
  have h1e : 0 < 1 - ε := sub_pos.mpr hε
  have hlt : 1 < (1 - ε) * (q : ℝ) :=
    calc 1 = (1 - ε) * (1 / (1 - ε)) := by field_simp
      _ < (1 - ε) * (N : ℝ) := mul_lt_mul_of_pos_left hN h1e
      _ ≤ (1 - ε) * (q : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hqN) h1e.le
  linarith

/-- Unconditional validity for `δ ≤ 0` (and `0 ≤ ε`, in particular every `ε > 0`): when `δ ≤ 0`,
`k ≤ q ^ δ ≤ 1`, so every nonzero polynomial satisfies `k = 1` and has zero roots in
`orderSubgroup p q`. -/
theorem strongFiniteFieldDescartesRuleFor_nonpos_delta {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : δ ≤ 0) :
    StrongFiniteFieldDescartesRuleFor ε δ := by
  refine ⟨2, 2, fun q p hq hp _ _ _ _ _ k hk α _ β hβ ↦ ?_⟩
  have hp_ne : NeZero p := ⟨hp.ne_zero⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.one_lt.le
  have hk_le : k ≤ 1 := by exact_mod_cast hk.trans (Real.rpow_le_one_of_one_le_of_nonpos hq1 hδ)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le with rfl | rfl
  · exact absurd (Subsingleton.elim β 0) hβ
  · have hzero : (Finset.univ.filter fun u : orderSubgroup p q ↦
        (sparseSubgroupPoly α β).eval (u.1 : ZMod p) = 0).card = 0 :=
      Nat.le_zero.mp (card_roots_sparseSubgroupPoly_le_zero_of_k_eq_one hβ)
    dsimp only; rw [hzero, Nat.cast_zero]; exact mul_nonneg hε (Nat.cast_nonneg q)

/-- Unconditional validity for `1 ≤ ε`: every filter on `orderSubgroup p q` has size at most
`Fintype.card (orderSubgroup p q) = q ≤ ε * q`. -/
theorem strongFiniteFieldDescartesRuleFor_of_one_le_eps {ε : ℝ} (δ : ℝ) (hε : 1 ≤ ε) :
    StrongFiniteFieldDescartesRuleFor ε δ := by
  refine ⟨2, 2, fun q p _ hp _ _ _ γ hγ _ _ α _ β _ ↦ ?_⟩
  have hp_ne : NeZero p := ⟨hp.ne_zero⟩
  have hcard : (Finset.univ.filter fun u : orderSubgroup p q ↦
      (sparseSubgroupPoly α β).eval (u.1 : ZMod p) = 0).card ≤ q :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (card_orderSubgroup_eq hp hγ))
  dsimp only
  calc ((Finset.univ.filter fun u : orderSubgroup p q ↦
          (sparseSubgroupPoly α β).eval (u.1 : ZMod p) = 0).card : ℝ)
      ≤ (q : ℝ) := by exact_mod_cast hcard
    _ = 1 * (q : ℝ) := (one_mul _).symm
    _ ≤ ε * (q : ℝ) := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg q)

/-- Unconditional failure for `ε ≤ 0` and `0 < δ`: witnessed by `1 - X`, which vanishes at `1`
inside `orderSubgroup p q`. -/
theorem not_strongFiniteFieldDescartesRuleFor_of_nonpos_eps_of_pos_delta {ε δ : ℝ}
    (hε : ε ≤ 0) (hδ : 0 < δ) : ¬ StrongFiniteFieldDescartesRuleFor ε δ := by
  intro ⟨Q₀, P₀, hrule⟩
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 : ℝ) ^ (1 / δ))
  obtain ⟨q, p, hq, hp, hqQ, hqN, hpP, hq_dvd, γ, hγ⟩ := exists_prime_pair_with_orderOf Q₀ P₀ N
  have hp_fact : Fact p.Prime := ⟨hp⟩; have hp_ne : NeZero p := ⟨hp.ne_zero⟩
  let α : Fin 2 → ZMod q := fun i ↦ (i.val : ZMod q)
  let β : Fin 2 → ZMod p := fun i ↦ if i = 0 then 1 else -1
  have hk : ((2 : ℕ) : ℝ) ≤ (q : ℝ) ^ δ := by
    calc ((2 : ℕ) : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne']; norm_num
      _ ≤ (q : ℝ) ^ δ := Real.rpow_le_rpow (by positivity)
          (hN.trans (by exact_mod_cast hqN)) hδ.le
  have hβ : β ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [β] using congr_fun h0 0)
  have hbound := hrule q p hq hp hqQ hpP hq_dvd γ hγ 2 hk α
    (injective_natCast_fin hq.pos hq.two_le) β hβ
  dsimp only at hbound
  have hmem : (1 : orderSubgroup p q) ∈ Finset.univ.filter fun u : orderSubgroup p q ↦
      (sparseSubgroupPoly α β).eval (u.1 : ZMod p) = 0 :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [eval_sparseSubgroupPoly, Fin.sum_univ_two, β]⟩
  have h1 : (1 : ℝ) ≤ ((Finset.univ.filter fun u : orderSubgroup p q ↦
      (sparseSubgroupPoly α β).eval (u.1 : ZMod p) = 0).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, hmem⟩
  have h0 : ε * (q : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hε (Nat.cast_nonneg q)
  linarith

end PaperLib.ZMod
