module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import TauCeti.Computability.Jump.Basic

import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Computability.Primrec.Bitwise

/-!
# Order Functions, Computable Orders, and Power-of-Two Orders

Foundational theory of order functions $h : \mathbb{N} \to \mathbb{N}$ (monotone unbounded
sequences), computable order functions, non-computable order separation via the halting indicator,
and power-of-two computable order functions used to calibrate branching bounds in bushy-tree
forcing.

## Main declarations

- Order functions: `Computability.IsOrderFunction`, `Computability.isOrderFunction_def`,
  `Computability.isOrderFunction_iff`, `Computability.IsOrderFunction.monotone`,
  `Computability.IsOrderFunction.exists_ge`, `Computability.IsOrderFunction.exists_gt`,
  `Computability.IsOrderFunction.exists_forall_ge`, `Computability.IsOrderFunction.tendsto_atTop`,
  `Computability.isOrderFunction_iff_monotone_and_tendsto`,
  `Computability.isOrderFunction_iff_monotone_and_not_bddAbove`,
  `Computability.IsOrderFunction.add_const`, `Computability.IsOrderFunction.max_const`,
  `Computability.IsOrderFunction.exists_forall_max_eq`,
  `Computability.forall_ge_iff_apply_zero_of_monotone`,
  `Computability.IsOrderFunction.forall_ge_iff_apply_zero`,
  `Computability.IsOrderFunction.two_pow`, `Computability.IsOrderFunction.mul_const`,
  `Computability.isOrderFunction_id`, `Computability.isOrderFunction_succ`,
  `Computability.not_isOrderFunction_const`.
- Non-computable order separation: `Computability.haltingIndicator`,
  `Computability.haltingIndicator_def`, `Computability.haltingIndicator_apply`,
  `Computability.not_computable_haltingIndicator`,
  `Computability.isOrderFunction_add_haltingIndicator`.
- Computable order functions: `Computability.IsComputableOrder`,
  `Computability.isComputableOrder_def`, `Computability.isComputableOrder_iff`,
  `Computability.IsComputableOrder.isOrderFunction`,
  `Computability.IsComputableOrder.computable`, `Computability.IsComputableOrder.add_const`,
  `Computability.IsComputableOrder.max_const`, `Computability.IsComputableOrder.two_pow`,
  `Computability.IsComputableOrder.mul_const`, `Computability.isComputableOrder_id`,
  `Computability.isComputableOrder_succ`, `Computability.not_isComputableOrder_const`,
  `Computability.not_isComputableOrder_add_haltingIndicator`,
  `Computability.exists_isComputableOrder`,
  `Computability.exists_isOrderFunction_and_not_isComputableOrder`.
- Power-of-two computable orders: `Computability.IsPowTwoOrder`,
  `Computability.isPowTwoOrder_def`, `Computability.isPowTwoOrder_iff`,
  `Computability.IsPowTwoOrder.isComputableOrder`, `Computability.IsPowTwoOrder.pos`,
  `Computability.IsPowTwoOrder.one_le`, `Computability.IsComputableOrder.two_pow_isPowTwoOrder`,
  `Computability.IsPowTwoOrder.mul_two_pow`, `Computability.IsPowTwoOrder.max_div_two_pow_two`,
  `Computability.isPowTwoOrder_two_pow_succ`, `Computability.not_isPowTwoOrder_id`.
-/

@[expose] public section

namespace Computability

/-! ### Order functions -/

section OrderFunctions

/-- A function `h : ℕ → ℕ` is an **order function** if it is monotone and unbounded above
(`∀ b : ℕ, ∃ n : ℕ, b ≤ h n`). -/
def IsOrderFunction (h : ℕ → ℕ) : Prop :=
  Monotone h ∧ ∀ b : ℕ, ∃ n : ℕ, b ≤ h n

/-- Definitional unfolding of `IsOrderFunction`. -/
theorem isOrderFunction_def (h : ℕ → ℕ) :
    IsOrderFunction h = (Monotone h ∧ ∀ b : ℕ, ∃ n : ℕ, b ≤ h n) := rfl

/-- Characterization of `IsOrderFunction`. -/
@[simp, grind =]
theorem isOrderFunction_iff {h : ℕ → ℕ} :
    IsOrderFunction h ↔ Monotone h ∧ ∀ b : ℕ, ∃ n : ℕ, b ≤ h n := Iff.rfl

/-- Every order function is monotone. -/
theorem IsOrderFunction.monotone {h : ℕ → ℕ} (hh : IsOrderFunction h) : Monotone h :=
  hh.1

/-- An order function attains values at or above every natural number `b`. -/
theorem IsOrderFunction.exists_ge {h : ℕ → ℕ} (hh : IsOrderFunction h) (b : ℕ) :
    ∃ n : ℕ, b ≤ h n :=
  hh.2 b

/-- An order function attains values strictly above every natural number `b`. -/
theorem IsOrderFunction.exists_gt {h : ℕ → ℕ} (hh : IsOrderFunction h) (b : ℕ) :
    ∃ n : ℕ, b < h n :=
  hh.exists_ge (b + 1)

/-- An order function eventually stays at or above every natural number `b`. -/
theorem IsOrderFunction.exists_forall_ge {h : ℕ → ℕ} (hh : IsOrderFunction h) (b : ℕ) :
    ∃ N : ℕ, ∀ n, N ≤ n → b ≤ h n := by
  obtain ⟨N, hN⟩ := hh.exists_ge b
  exact ⟨N, fun _ hn ↦ hN.trans (hh.monotone hn)⟩

/-- Every order function tends to `Filter.atTop` along `Filter.atTop`. -/
theorem IsOrderFunction.tendsto_atTop {h : ℕ → ℕ} (hh : IsOrderFunction h) :
    Filter.Tendsto h Filter.atTop Filter.atTop :=
  hh.monotone.tendsto_atTop_atTop hh.exists_ge

/-- A function `h : ℕ → ℕ` is an order function if and only if it is monotone and tends to
`Filter.atTop`. -/
theorem isOrderFunction_iff_monotone_and_tendsto {h : ℕ → ℕ} :
    IsOrderFunction h ↔ Monotone h ∧ Filter.Tendsto h Filter.atTop Filter.atTop :=
  ⟨fun hh ↦ ⟨hh.monotone, hh.tendsto_atTop⟩,
    fun ⟨hm, ht⟩ ↦ ⟨hm, hm.tendsto_atTop_atTop_iff.mp ht⟩⟩

/-- A function `h : ℕ → ℕ` is an order function if and only if it is monotone and its range is not
bounded above. -/
theorem isOrderFunction_iff_monotone_and_not_bddAbove {h : ℕ → ℕ} :
    IsOrderFunction h ↔ Monotone h ∧ ¬ BddAbove (Set.range h) := by
  rw [isOrderFunction_iff_monotone_and_tendsto]
  refine and_congr_right fun hm ↦ ⟨fun ht hbdd ↦ ?_, fun hnb ↦ ?_⟩
  · obtain ⟨M, hM⟩ := hbdd
    obtain ⟨n, hn⟩ := (hm.tendsto_atTop_atTop_iff.mp ht) (M + 1)
    have hle : h n ≤ M := hM (Set.mem_range_self n)
    omega
  · exact Filter.tendsto_atTop_atTop_of_monotone' hm hnb

/-- Adding a constant preserves order functions. -/
theorem IsOrderFunction.add_const {h : ℕ → ℕ} (hh : IsOrderFunction h) (c : ℕ) :
    IsOrderFunction (fun n ↦ h n + c) := by
  refine ⟨fun _ _ hab ↦ Nat.add_le_add_right (hh.monotone hab) c, fun b ↦ ?_⟩
  obtain ⟨n, hn⟩ := hh.exists_ge b
  exact ⟨n, hn.trans (Nat.le_add_right _ c)⟩

/-- Clamping below by a constant `c` preserves order functions. -/
theorem IsOrderFunction.max_const {h : ℕ → ℕ} (hh : IsOrderFunction h) (c : ℕ) :
    IsOrderFunction (fun n ↦ max (h n) c) := by
  refine ⟨fun _ _ hab ↦ max_le_max_right c (hh.monotone hab), fun b ↦ ?_⟩
  obtain ⟨n, hn⟩ := hh.exists_ge b
  exact ⟨n, hn.trans (le_max_left _ c)⟩

/-- For any order function `h` and constant `c`, `max (h n) c = h n` for all sufficiently large
`n`. -/
theorem IsOrderFunction.exists_forall_max_eq {h : ℕ → ℕ} (hh : IsOrderFunction h) (c : ℕ) :
    ∃ N : ℕ, ∀ n, N ≤ n → max (h n) c = h n := by
  obtain ⟨N, hN⟩ := hh.exists_forall_ge c
  exact ⟨N, fun n hn ↦ max_eq_left (hN n hn)⟩

/-- A monotone function `h : ℕ → ℕ` is bounded below everywhere by `c` if and only if
`c ≤ h 0`. -/
theorem forall_ge_iff_apply_zero_of_monotone {h : ℕ → ℕ} (hm : Monotone h) (c : ℕ) :
    (∀ n : ℕ, c ≤ h n) ↔ c ≤ h 0 :=
  ⟨fun hn ↦ hn 0, fun h0 n ↦ h0.trans (hm (Nat.zero_le n))⟩

/-- An order function `h : ℕ → ℕ` is bounded below everywhere by `c` if and only if `c ≤ h 0`. -/
theorem IsOrderFunction.forall_ge_iff_apply_zero {h : ℕ → ℕ} (hh : IsOrderFunction h) (c : ℕ) :
    (∀ n : ℕ, c ≤ h n) ↔ c ≤ h 0 :=
  forall_ge_iff_apply_zero_of_monotone hh.monotone c

/-- Base-`2` exponentiation `fun n ↦ 2 ^ h n` of an order function is an order function. -/
theorem IsOrderFunction.two_pow {h : ℕ → ℕ} (hh : IsOrderFunction h) :
    IsOrderFunction (fun n ↦ 2 ^ h n) := by
  refine ⟨fun _ _ hab ↦ Nat.pow_le_pow_right (by decide : 0 < 2) (hh.monotone hab), fun b ↦ ?_⟩
  obtain ⟨n, hn⟩ := hh.exists_ge b
  exact ⟨n, (Nat.lt_two_pow_self (n := b)).le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hn)⟩

/-- Scaling an order function by a positive constant `c` yields an order function. -/
theorem IsOrderFunction.mul_const {h : ℕ → ℕ} (hh : IsOrderFunction h) {c : ℕ} (hc : 0 < c) :
    IsOrderFunction (fun n ↦ c * h n) := by
  refine ⟨fun _ _ hab ↦ Nat.mul_le_mul_left c (hh.monotone hab), fun b ↦ ?_⟩
  obtain ⟨n, hn⟩ := hh.exists_ge b
  exact ⟨n, hn.trans (Nat.le_mul_of_pos_left (h n) hc)⟩

/-- The identity function `id : ℕ → ℕ` is an order function. -/
theorem isOrderFunction_id : IsOrderFunction id :=
  ⟨monotone_id, fun b ↦ ⟨b, le_rfl⟩⟩

/-- The successor function `Nat.succ : ℕ → ℕ` is an order function. -/
theorem isOrderFunction_succ : IsOrderFunction Nat.succ :=
  ⟨fun _ _ h ↦ Nat.succ_le_succ h, fun b ↦ ⟨b, Nat.le_succ b⟩⟩

/-- No constant function `ℕ → ℕ` is an order function. -/
theorem not_isOrderFunction_const (c : ℕ) : ¬ IsOrderFunction (fun _ ↦ c) := fun h ↦ by
  obtain ⟨_, hn⟩ := h.exists_gt c
  exact (lt_irrefl c hn).elim

end OrderFunctions

/-! ### Non-computable order separation via the halting indicator -/

section NonComputableOrder

/-- The characteristic indicator `ℕ → ℕ` of the diagonal halting set `(∅ : Set ℕ).jump`,
taking value `1` on `(∅ : Set ℕ).jump` and `0` outside it. -/
noncomputable def haltingIndicator : ℕ → ℕ :=
  (∅ : Set ℕ).jump.indicator 1

/-- Definitional unfolding of `haltingIndicator`. -/
theorem haltingIndicator_def : haltingIndicator = (∅ : Set ℕ).jump.indicator 1 := rfl

/-- Pointwise evaluation of `haltingIndicator`. -/
@[simp, grind =]
theorem haltingIndicator_apply (n : ℕ) :
    haltingIndicator n = (∅ : Set ℕ).jump.indicator 1 n := rfl

/-- `haltingIndicator` takes values in `{0, 1}`. -/
theorem haltingIndicator_le_one (n : ℕ) : haltingIndicator n ≤ 1 := by
  classical
  by_cases hn : n ∈ (∅ : Set ℕ).jump <;> simp [hn]

/-- The halting indicator `haltingIndicator` is not computable. -/
theorem not_computable_haltingIndicator : ¬ Computable haltingIndicator := by
  intro hcomp
  have hpart : Partrec (∅ : Set ℕ).jump.oracle :=
    hcomp.partrec.of_eq fun n ↦ by simp [Set.oracle_apply]
  have hred : TuringReducible (∅ : Set ℕ).jump.oracle (∅ : Set ℕ).oracle := by
    rw [Set.oracle_empty]
    exact hpart.turingReducible
  exact (∅ : Set ℕ).not_jump_turingReducible hred

/-- Perturbing `2 * n` by `haltingIndicator n` produces an order function. -/
theorem isOrderFunction_add_haltingIndicator :
    IsOrderFunction (fun n ↦ 2 * n + haltingIndicator n) := by
  refine ⟨fun m n hmn ↦ ?_, fun b ↦ ⟨b, by dsimp only; omega⟩⟩
  dsimp only
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · have hm : haltingIndicator m ≤ 1 := haltingIndicator_le_one m
    omega

end NonComputableOrder

/-! ### Computable order functions -/

section ComputableOrders

/-- A function `h : ℕ → ℕ` is a **computable order** if it is both an order function and
computable. -/
def IsComputableOrder (h : ℕ → ℕ) : Prop :=
  IsOrderFunction h ∧ Computable h

/-- Definitional unfolding of `IsComputableOrder`. -/
theorem isComputableOrder_def (h : ℕ → ℕ) :
    IsComputableOrder h = (IsOrderFunction h ∧ Computable h) := rfl

/-- Characterization of `IsComputableOrder`. -/
@[simp, grind =]
theorem isComputableOrder_iff {h : ℕ → ℕ} :
    IsComputableOrder h ↔ IsOrderFunction h ∧ Computable h := Iff.rfl

/-- Every computable order is an order function. -/
theorem IsComputableOrder.isOrderFunction {h : ℕ → ℕ} (hh : IsComputableOrder h) :
    IsOrderFunction h := hh.1

/-- Every computable order is computable. -/
theorem IsComputableOrder.computable {h : ℕ → ℕ} (hh : IsComputableOrder h) : Computable h :=
  hh.2

/-- Adding a constant preserves computable orders. -/
theorem IsComputableOrder.add_const {h : ℕ → ℕ} (hh : IsComputableOrder h) (c : ℕ) :
    IsComputableOrder (fun n ↦ h n + c) :=
  ⟨hh.isOrderFunction.add_const c,
    Primrec.nat_add.to_comp.comp hh.computable (Computable.const c)⟩

/-- Clamping below by a constant `c` preserves computable orders. -/
theorem IsComputableOrder.max_const {h : ℕ → ℕ} (hh : IsComputableOrder h) (c : ℕ) :
    IsComputableOrder (fun n ↦ max (h n) c) :=
  ⟨hh.isOrderFunction.max_const c,
    Primrec.nat_max.to_comp.comp hh.computable (Computable.const c)⟩

/-- Base-`2` exponentiation `fun n ↦ 2 ^ h n` of a computable order is a computable order. -/
theorem IsComputableOrder.two_pow {h : ℕ → ℕ} (hh : IsComputableOrder h) :
    IsComputableOrder (fun n ↦ 2 ^ h n) :=
  ⟨hh.isOrderFunction.two_pow,
    Primrec.nat_pow.to_comp.comp (Computable.const 2) hh.computable⟩

/-- Scaling a computable order by a positive constant `c` yields a computable order. -/
theorem IsComputableOrder.mul_const {h : ℕ → ℕ} (hh : IsComputableOrder h) {c : ℕ} (hc : 0 < c) :
    IsComputableOrder (fun n ↦ c * h n) :=
  ⟨hh.isOrderFunction.mul_const hc,
    Primrec.nat_mul.to_comp.comp (Computable.const c) hh.computable⟩

/-- The identity function `id : ℕ → ℕ` is a computable order. -/
theorem isComputableOrder_id : IsComputableOrder id :=
  ⟨isOrderFunction_id, Computable.id⟩

/-- The successor function `Nat.succ : ℕ → ℕ` is a computable order. -/
theorem isComputableOrder_succ : IsComputableOrder Nat.succ :=
  ⟨isOrderFunction_succ, Computable.succ⟩

/-- No constant function `ℕ → ℕ` is a computable order. -/
theorem not_isComputableOrder_const (c : ℕ) : ¬ IsComputableOrder (fun _ ↦ c) :=
  fun h ↦ not_isOrderFunction_const c h.isOrderFunction

/-- The order function `fun n ↦ 2 * n + haltingIndicator n` is not a computable order. -/
theorem not_isComputableOrder_add_haltingIndicator :
    ¬ IsComputableOrder (fun n ↦ 2 * n + haltingIndicator n) := by
  intro h
  have hsub : Computable haltingIndicator :=
    (Primrec.nat_sub.to_comp.comp h.computable Primrec.nat_double.to_comp).of_eq fun n ↦
      Nat.add_sub_cancel_left (2 * n) (haltingIndicator n)
  exact not_computable_haltingIndicator hsub

/-- There exists a computable order bounded below everywhere by `2`. -/
theorem exists_isComputableOrder : ∃ h : ℕ → ℕ, IsComputableOrder h ∧ ∀ n, 2 ≤ h n :=
  ⟨fun n ↦ n + 2, isComputableOrder_id.add_const 2, fun n ↦ Nat.le_add_left 2 n⟩

/-- There exists an order function that is not a computable order. -/
theorem exists_isOrderFunction_and_not_isComputableOrder :
    ∃ h : ℕ → ℕ, IsOrderFunction h ∧ ¬ IsComputableOrder h :=
  ⟨fun n ↦ 2 * n + haltingIndicator n,
    isOrderFunction_add_haltingIndicator, not_isComputableOrder_add_haltingIndicator⟩

end ComputableOrders

/-! ### Power-of-two computable orders -/

section PowTwoOrders

/-- A function `h : ℕ → ℕ` is a **power-of-two order** if it is a computable order whose values
are all powers of `2`. -/
def IsPowTwoOrder (h : ℕ → ℕ) : Prop :=
  IsComputableOrder h ∧ ∀ n, ∃ k : ℕ, h n = 2 ^ k

/-- Definitional unfolding of `IsPowTwoOrder`. -/
theorem isPowTwoOrder_def (h : ℕ → ℕ) :
    IsPowTwoOrder h = (IsComputableOrder h ∧ ∀ n, ∃ k : ℕ, h n = 2 ^ k) := rfl

/-- Characterization of `IsPowTwoOrder`. -/
@[simp, grind =]
theorem isPowTwoOrder_iff {h : ℕ → ℕ} :
    IsPowTwoOrder h ↔ IsComputableOrder h ∧ ∀ n, ∃ k : ℕ, h n = 2 ^ k := Iff.rfl

/-- Every power-of-two order is a computable order. -/
theorem IsPowTwoOrder.isComputableOrder {h : ℕ → ℕ} (hh : IsPowTwoOrder h) :
    IsComputableOrder h := hh.1

/-- Every value of a power-of-two order is strictly positive. -/
theorem IsPowTwoOrder.pos {h : ℕ → ℕ} (hh : IsPowTwoOrder h) (n : ℕ) : 0 < h n := by
  obtain ⟨k, hk⟩ := hh.2 n
  rw [hk]
  exact Nat.two_pow_pos k

/-- Every value of a power-of-two order is at least `1`. -/
theorem IsPowTwoOrder.one_le {h : ℕ → ℕ} (hh : IsPowTwoOrder h) (n : ℕ) : 1 ≤ h n :=
  hh.pos n

/-- Base-`2` exponentiation `fun n ↦ 2 ^ h n` turns any computable order into a power-of-two
order. -/
theorem IsComputableOrder.two_pow_isPowTwoOrder {h : ℕ → ℕ} (hh : IsComputableOrder h) :
    IsPowTwoOrder (fun n ↦ 2 ^ h n) :=
  ⟨hh.two_pow, fun n ↦ ⟨h n, rfl⟩⟩

/-- Multiplying a power-of-two order by `2 ^ c` preserves being a power-of-two order. -/
theorem IsPowTwoOrder.mul_two_pow {h : ℕ → ℕ} (hh : IsPowTwoOrder h) (c : ℕ) :
    IsPowTwoOrder (fun n ↦ 2 ^ c * h n) := by
  refine ⟨hh.isComputableOrder.mul_const (Nat.two_pow_pos c), fun n ↦ ?_⟩
  obtain ⟨k, hk⟩ := hh.2 n
  exact ⟨c + k, by dsimp only; rw [hk, pow_add]⟩

/-- Scaling a power-of-two order down by `2 ^ c` and clamping at `2` yields a power-of-two
order. -/
theorem IsPowTwoOrder.max_div_two_pow_two {h : ℕ → ℕ} (hh : IsPowTwoOrder h) (c : ℕ) :
    IsPowTwoOrder (fun n ↦ max (h n / 2 ^ c) 2) := by
  have hpow_pos : 0 < 2 ^ c := Nat.two_pow_pos c
  have hord : IsOrderFunction (fun n ↦ max (h n / 2 ^ c) 2) := by
    refine ⟨fun _ _ hab ↦ max_le_max_right 2
      (Nat.div_le_div_right (hh.isComputableOrder.isOrderFunction.monotone hab)), fun b ↦ ?_⟩
    obtain ⟨n, hn⟩ := hh.isComputableOrder.isOrderFunction.exists_ge (b * 2 ^ c)
    exact ⟨n, ((Nat.le_div_iff_mul_le hpow_pos).mpr hn).trans (le_max_left _ 2)⟩
  have hcomp : Computable (fun n ↦ max (h n / 2 ^ c) 2) :=
    Primrec.nat_max.to_comp.comp
      (Primrec.nat_div.to_comp.comp hh.isComputableOrder.computable (Computable.const (2 ^ c)))
      (Computable.const 2)
  refine ⟨⟨hord, hcomp⟩, fun n ↦ ?_⟩
  obtain ⟨m, hm⟩ := hh.2 n
  dsimp only
  rw [hm]
  by_cases hmc : m ≤ c
  · have hdiv : 2 ^ m / 2 ^ c ≤ 1 := by
      calc 2 ^ m / 2 ^ c
          ≤ 2 ^ c / 2 ^ c :=
            Nat.div_le_div_right (Nat.pow_le_pow_right (by decide : 0 < 2) hmc)
        _ = 1 := Nat.div_self hpow_pos
    exact ⟨1, by rw [max_eq_right (hdiv.trans (by decide : 1 ≤ 2)), pow_one]⟩
  · have hcm : c < m := Nat.lt_of_not_le hmc
    have hsplit : 2 ^ m = 2 ^ c * 2 ^ (m - c) := by
      rw [← pow_add, Nat.add_sub_of_le hcm.le]
    have hdiv : 2 ^ m / 2 ^ c = 2 ^ (m - c) := by
      rw [hsplit, Nat.mul_div_cancel_left _ hpow_pos]
    have hge : 2 ≤ 2 ^ (m - c) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m - c by omega)
    exact ⟨m - c, by rw [hdiv, max_eq_left hge]⟩

/-- Positive witness for `IsPowTwoOrder`: `fun n ↦ 2 ^ (n + 1)` is a power-of-two order. -/
theorem isPowTwoOrder_two_pow_succ : IsPowTwoOrder (fun n ↦ 2 ^ (n + 1)) :=
  isComputableOrder_succ.two_pow_isPowTwoOrder

/-- Negative witness for `IsPowTwoOrder`: the identity function `id : ℕ → ℕ` is a computable
order that is not a power-of-two order. -/
theorem not_isPowTwoOrder_id : ¬ IsPowTwoOrder id := fun h ↦
  Nat.not_lt_zero 0 (h.pos 0)

end PowTwoOrders

end Computability
