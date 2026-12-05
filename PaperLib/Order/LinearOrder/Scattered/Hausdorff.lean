module

public import PaperLib.Order.LinearOrder.Scattered.VeryDiscrete

import PaperLib.Order.Hom.SigmaLex
import Mathlib.Data.Finset.Sort

/-!
# Hausdorff's Classification of Countable Scattered Linear Orders

This module proves **Hausdorff's Classification Theorem for Countable Scattered Linear Orders**
(Rosenstein, Theorem 5.24): for a linear order `L : Type u` with order type `o = OrderType.type L`,
the following three conditions are equivalent:

1. `L` is countable and scattered (`Countable L ∧ PaperLib.Order.IsScattered L`, or
   `o.card ≤ Cardinal.aleph0 ∧ PaperLib.OrderType.IsScattered o`).
2. `L` is very discrete (`PaperLib.Order.IsVeryDiscrete L`, i.e.,
   `PaperLib.OrderType.IsVeryDiscrete o`: `o ∈ VD_α` for some countable ordinal `α < ω₁`).
3. `o` belongs to Hausdorff's constructive closure class `𝓒`
   (`PaperLib.OrderType.IsHausdorffConstructible`, `PaperLib.Order.IsHausdorffConstructible`),
   inductively generated from `1` under indexed lexicographic sums over finite chains `Fin k`
   (`k : ℕ`), `ℕ` (`ω`), and `ℕᵒᵈ` (`ω*`).

The implication `(1) → (2)` is proved under standard Lean axioms via Hausdorff's
very-discrete-interval condensation relation
`PaperLib.Order.VeryDiscreteIntervalRel L x y ↔ PaperLib.Order.IsVeryDiscrete ↥(Set.uIcc x y)`:
every countable equivalence class is exhausted by a monotone/antitone two-sided cofinal sequence and
decomposed as an `ℕᵒᵈ`-sum, a singleton, and an `ℕ`-sum of half-open subintervals, while the
condensation quotient `PaperLib.Order.VeryDiscreteCondensation L` is densely ordered whenever `L` is
countable and embeds back into `L`, forcing the quotient to collapse when `L` is scattered.

## Main definitions

- `PaperLib.OrderType.IsHausdorffConstructible`, `PaperLib.Order.IsHausdorffConstructible`:
  Hausdorff's constructive closure class `𝓒` on `OrderType` and linear orders.
- `PaperLib.Order.VeryDiscreteIntervalRel`, `PaperLib.Order.veryDiscreteCondensationSetoid`,
  `PaperLib.Order.VeryDiscreteCondensation`, `PaperLib.Order.VeryDiscreteCondensation.Fiber`,
  `PaperLib.Order.VeryDiscreteCondensation.repOrderEmbedding`: Hausdorff's very-discrete-interval
  condensation quotient, fibers, and representative embedding.

## Main results

- `PaperLib.OrderType.IsHausdorffConstructible.minimal`,
  `PaperLib.OrderType.IsHausdorffConstructible.{add,sum_of_finite,sum_nat,sum_nat_dual,sum_int,
  dual}`, `PaperLib.OrderType.isHausdorffConstructible_lift`,
  `PaperLib.OrderType.isHausdorffConstructible_iff_isVeryDiscrete`,
  `PaperLib.Order.isHausdorffConstructible_iff_isVeryDiscrete`: closure API and equivalence of
  Hausdorff constructibility with the very discrete hierarchy.
- `PaperLib.Order.isVeryDiscrete_of_forall_veryDiscreteIntervalRel`,
  `PaperLib.Order.instDenselyOrderedVeryDiscreteCondensation`,
  `PaperLib.Order.instIsScatteredVeryDiscreteCondensation`,
  `PaperLib.Order.instSubsingletonVeryDiscreteCondensation`: exhaustion of countable classes,
  density of the condensation quotient, and scattered collapse.
- `PaperLib.Order.isVeryDiscrete_iff_countable_and_isScattered`,
  `PaperLib.Order.isHausdorffConstructible_iff_countable_and_isScattered`,
  `PaperLib.Order.countable_scattered_tfae`,
  `PaperLib.OrderType.isVeryDiscrete_iff_card_le_aleph0_and_isScattered`,
  `PaperLib.OrderType.isHausdorffConstructible_iff_card_le_aleph0_and_isScattered`,
  `PaperLib.OrderType.countable_scattered_tfae`,
  `PaperLib.OrderType.card_eq_aleph0_and_isScattered_iff_isVeryDiscrete`: Hausdorff's classification
  theorems for linear orders and order types.
- `PaperLib.Order.instIsHausdorffConstructibleInt`,
  `PaperLib.Order.not_isHausdorffConstructible_{rat,real}`,
  `PaperLib.Order.isScattered_and_not_isVeryDiscrete_omega1`,
  `PaperLib.Order.isScattered_and_not_isHausdorffConstructible_omega1`: positive, negative, and
  uncountable sharpness witnesses.

## References

- F. Hausdorff, *Grundzüge einer Theorie der geordneten Mengen*, Math. Ann. 65 (1908), 435–505,
  doi:10.1007/bf01451165.
- J. G. Rosenstein, *Linear Orderings*, Ch. 5, Pure and Applied Mathematics 98, Academic Press,
  New York, 1982, doi:10.1016/s0079-8169(08)60590-5.
-/

public section

universe u v

/-! ### Private order-decomposition and indexed-sum helpers -/

section PrivateHelpers

private noncomputable def orderIsoOfStrictMonoSurjective {α : Type u} {β : Type v}
    [LinearOrder α] [LinearOrder β] (f : α → β) (hf : StrictMono f)
    (hsurj : Function.Surjective f) : α ≃o β where
  toEquiv := Equiv.ofBijective f ⟨hf.injective, hsurj⟩
  map_rel_iff' := hf.le_iff_le

private noncomputable def intOrderIsoNatDualSumLexNat : ℤ ≃o ℕᵒᵈ ⊕ₗ ℕ := by
  let ψ : ℕᵒᵈ ⊕ₗ ℕ → ℤ := fun s ↦
    match ofLex s with
    | Sum.inl n => -((OrderDual.ofDual n : ℕ) : ℤ) - 1
    | Sum.inr n => (n : ℤ)
  have hψ_strict : StrictMono ψ := fun s₁ s₂ hlt ↦ by
    induction s₁ using Lex.rec with | h s₁ =>
    induction s₂ using Lex.rec with | h s₂ =>
    rcases s₁ with n₁ | n₁ <;> rcases s₂ with n₂ | n₂
    · have hn : OrderDual.ofDual n₂ < OrderDual.ofDual n₁ :=
        OrderDual.toDual_lt_toDual.mp (Sum.Lex.inl_lt_inl_iff.mp hlt)
      dsimp only [ψ, ofLex_toLex]; omega
    · dsimp only [ψ, ofLex_toLex]; omega
    · exact (Sum.Lex.not_inr_le_inl hlt.le).elim
    · have hn : n₁ < n₂ := Sum.Lex.inr_lt_inr_iff.mp hlt
      dsimp only [ψ, ofLex_toLex]; omega
  have hψ_surj : Function.Surjective ψ := fun z ↦ by
    by_cases hz : 0 ≤ z
    · exact ⟨toLex (Sum.inr z.toNat), Int.toNat_of_nonneg hz⟩
    · have hz' : 0 ≤ -z - 1 := by omega
      refine ⟨toLex (Sum.inl (OrderDual.toDual (-z - 1).toNat)), ?_⟩
      dsimp only [ψ, ofLex_toLex, OrderDual.ofDual_toDual]
      have hcast : ((-z - 1).toNat : ℤ) = -z - 1 := Int.toNat_of_nonneg hz'
      omega
  exact (orderIsoOfStrictMonoSurjective ψ hψ_strict hψ_surj).symm

private noncomputable def iccSplitOrderIso {L : Type u} [LinearOrder L] {a y c : L} (hay : a ≤ y)
    (hyc : y ≤ c) :
    ↥(Set.Icc a c) ≃o ↥(Set.Ico a y) ⊕ₗ ↥(Set.Icc y c) := by
  let ψ : ↥(Set.Ico a y) ⊕ₗ ↥(Set.Icc y c) → ↥(Set.Icc a c) := fun s ↦
    match ofLex s with
    | Sum.inl v => ⟨v.1, (Set.mem_Ico.mp v.2).1, (Set.mem_Ico.mp v.2).2.le.trans hyc⟩
    | Sum.inr w => ⟨w.1, hay.trans (Set.mem_Icc.mp w.2).1, (Set.mem_Icc.mp w.2).2⟩
  have hψ_strict : StrictMono ψ := fun s₁ s₂ hlt ↦ by
    induction s₁ using Lex.rec with | h s₁ =>
    induction s₂ using Lex.rec with | h s₂ =>
    rcases s₁ with v₁ | w₁ <;> rcases s₂ with v₂ | w₂
    · exact Subtype.mk_lt_mk.mpr (Subtype.coe_lt_coe.mpr (Sum.Lex.inl_lt_inl_iff.mp hlt))
    · exact Subtype.mk_lt_mk.mpr ((Set.mem_Ico.mp v₁.2).2.trans_le (Set.mem_Icc.mp w₂.2).1)
    · exact (Sum.Lex.not_inr_le_inl hlt.le).elim
    · exact Subtype.mk_lt_mk.mpr (Subtype.coe_lt_coe.mpr (Sum.Lex.inr_lt_inr_iff.mp hlt))
  have hψ_surj : Function.Surjective ψ := fun u ↦ by
    by_cases h : u.1 < y
    · exact ⟨toLex (Sum.inl ⟨u.1, Set.mem_Ico.mpr ⟨(Set.mem_Icc.mp u.2).1, h⟩⟩), rfl⟩
    · exact ⟨toLex (Sum.inr ⟨u.1, Set.mem_Icc.mpr ⟨not_lt.mp h, (Set.mem_Icc.mp u.2).2⟩⟩), rfl⟩
  exact (orderIsoOfStrictMonoSurjective ψ hψ_strict hψ_surj).symm

private noncomputable def iccBinaryClassOrderIso {L : Type u} [LinearOrder L] {x y : L}
    (P : L → Prop) (hsep : ∀ u v : ↥(Set.Icc x y), P u.1 → ¬ P v.1 → u.1 < v.1) :
    ↥(Set.Icc x y) ≃o
      ↥({z : L | P z} ∩ Set.Icc x y) ⊕ₗ ↥({z : L | ¬ P z} ∩ Set.Icc x y) := by
  let ψ : ↥({z : L | P z} ∩ Set.Icc x y) ⊕ₗ ↥({z : L | ¬ P z} ∩ Set.Icc x y) →
      ↥(Set.Icc x y) := fun s ↦
    match ofLex s with
    | Sum.inl v => ⟨v.1, ((Set.mem_inter_iff _ _ _).mp v.2).2⟩
    | Sum.inr w => ⟨w.1, ((Set.mem_inter_iff _ _ _).mp w.2).2⟩
  have hψ_strict : StrictMono ψ := fun s₁ s₂ hlt ↦ by
    induction s₁ using Lex.rec with | h s₁ =>
    induction s₂ using Lex.rec with | h s₂ =>
    rcases s₁ with v₁ | w₁ <;> rcases s₂ with v₂ | w₂
    · exact Subtype.mk_lt_mk.mpr (Subtype.coe_lt_coe.mpr (Sum.Lex.inl_lt_inl_iff.mp hlt))
    · have hv₁ := (Set.mem_inter_iff _ _ _).mp v₁.2
      have hw₂ := (Set.mem_inter_iff _ _ _).mp w₂.2
      exact Subtype.mk_lt_mk.mpr (hsep ⟨v₁.1, hv₁.2⟩ ⟨w₂.1, hw₂.2⟩ hv₁.1 hw₂.1)
    · exact (Sum.Lex.not_inr_le_inl hlt.le).elim
    · exact Subtype.mk_lt_mk.mpr (Subtype.coe_lt_coe.mpr (Sum.Lex.inr_lt_inr_iff.mp hlt))
  have hψ_surj : Function.Surjective ψ := fun u ↦ by
    by_cases h : P u.1
    · exact ⟨toLex (Sum.inl ⟨u.1, Set.mem_inter h u.2⟩), rfl⟩
    · exact ⟨toLex (Sum.inr ⟨u.1, Set.mem_inter h u.2⟩), rfl⟩
  exact (orderIsoOfStrictMonoSurjective ψ hψ_strict hψ_surj).symm

private def lowerSeq {α : Type u} [LinearOrder α] (c : ℕ → α) : ℕ → α
  | 0 => c 0
  | n + 1 => min (lowerSeq c n) (c (n + 1))

private def upperSeq {α : Type u} [LinearOrder α] (c : ℕ → α) : ℕ → α
  | 0 => c 0
  | n + 1 => max (upperSeq c n) (c (n + 1))

private lemma lowerSeq_antitone {α : Type u} [LinearOrder α] (c : ℕ → α) :
    Antitone (lowerSeq c) :=
  antitone_nat_of_succ_le fun _ ↦ min_le_left _ _

private lemma upperSeq_monotone {α : Type u} [LinearOrder α] (c : ℕ → α) :
    Monotone (upperSeq c) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private lemma lowerSeq_le_apply {α : Type u} [LinearOrder α] (c : ℕ → α) (n : ℕ) :
    lowerSeq c n ≤ c n := by
  cases n with | zero => exact le_rfl | succ _ => exact min_le_right _ _

private lemma apply_le_upperSeq {α : Type u} [LinearOrder α] (c : ℕ → α) (n : ℕ) :
    c n ≤ upperSeq c n := by
  cases n with | zero => exact le_rfl | succ _ => exact le_max_right _ _

private noncomputable def countableExhaustionOrderIso {α : Type u} [LinearOrder α]
    (c : ℕ → α) (hc : Function.Surjective c) :
    α ≃o
      (Σₗ n : ℕᵒᵈ,
          ↥{u : α | lowerSeq c (OrderDual.ofDual n + 1) ≤ u ∧
            u < lowerSeq c (OrderDual.ofDual n)}) ⊕ₗ
        (PUnit.{u + 1} ⊕ₗ
          (Σₗ n : ℕ, ↥{u : α | upperSeq c n < u ∧ u ≤ upperSeq c (n + 1)})) := by
  let a := lowerSeq c
  let b := upperSeq c
  have ha_anti : Antitone a := lowerSeq_antitone c
  have hb_mono : Monotone b := upperSeq_monotone c
  have hab0 : b 0 = a 0 := rfl
  let A (n : ℕ) : Type u := ↥{u : α | a (n + 1) ≤ u ∧ u < a n}
  let B (n : ℕ) : Type u := ↥{u : α | b n < u ∧ u ≤ b (n + 1)}
  let Target : Type u :=
    (Σₗ n : ℕᵒᵈ, A (OrderDual.ofDual n)) ⊕ₗ (PUnit.{u + 1} ⊕ₗ (Σₗ n : ℕ, B n))
  let ψ : Target → α := fun s ↦
    match ofLex s with
    | Sum.inl p => (ofLex p).2.1
    | Sum.inr q =>
      match ofLex q with
      | Sum.inl _ => a 0
      | Sum.inr p => (ofLex p).2.1
  have hψ_strict : StrictMono ψ := fun s₁ s₂ hlt ↦ by
    induction s₁ using Lex.rec with | h s₁ =>
    induction s₂ using Lex.rec with | h s₂ =>
    rcases s₁ with p₁ | q₁ <;> rcases s₂ with p₂ | q₂
    · induction p₁ using Lex.rec with | h p₁ =>
      induction p₂ using Lex.rec with | h p₂ =>
      obtain ⟨n₁, u₁, hu₁⟩ := p₁; obtain ⟨n₂, u₂, hu₂⟩ := p₂
      dsimp only [ψ, ofLex_toLex]
      rcases Sigma.Lex.lt_def.mp (Sum.Lex.inl_lt_inl_iff.mp hlt) with hn | ⟨heq, hu⟩
      · have hn' : OrderDual.ofDual n₂ + 1 ≤ OrderDual.ofDual n₁ :=
          Nat.succ_le_of_lt (OrderDual.toDual_lt_toDual.mp hn)
        exact hu₁.2.trans_le ((ha_anti hn').trans hu₂.1)
      · change n₁ = n₂ at heq; subst heq; exact Subtype.coe_lt_coe.mpr hu
    · induction p₁ using Lex.rec with | h p₁ =>
      obtain ⟨n₁, u₁, hu₁⟩ := p₁
      have hu₁_lt : u₁ < a 0 := hu₁.2.trans_le (ha_anti (Nat.zero_le _))
      induction q₂ using Lex.rec with | h q₂ =>
      rcases q₂ with _ | p₂
      · exact hu₁_lt
      · induction p₂ using Lex.rec with | h p₂ =>
        obtain ⟨n₂, u₂, hu₂⟩ := p₂
        exact hu₁_lt.trans ((hab0 ▸ hb_mono (Nat.zero_le n₂)).trans_lt hu₂.1)
    · exact (Sum.Lex.not_inr_le_inl hlt.le).elim
    · have hq : q₁ < q₂ := Sum.Lex.inr_lt_inr_iff.mp hlt
      induction q₁ using Lex.rec with | h q₁ =>
      induction q₂ using Lex.rec with | h q₂ =>
      rcases q₁ with ⟨⟩ | p₁ <;> rcases q₂ with ⟨⟩ | p₂
      · exact (lt_irrefl _ (Sum.Lex.inl_lt_inl_iff.mp hq)).elim
      · induction p₂ using Lex.rec with | h p₂ =>
        obtain ⟨n₂, u₂, hu₂⟩ := p₂
        exact (hab0 ▸ hb_mono (Nat.zero_le n₂)).trans_lt hu₂.1
      · exact (Sum.Lex.not_inr_le_inl hq.le).elim
      · induction p₁ using Lex.rec with | h p₁ =>
        induction p₂ using Lex.rec with | h p₂ =>
        obtain ⟨n₁, u₁, hu₁⟩ := p₁; obtain ⟨n₂, u₂, hu₂⟩ := p₂
        dsimp only [ψ, ofLex_toLex]
        rcases Sigma.Lex.lt_def.mp (Sum.Lex.inr_lt_inr_iff.mp hq) with hn | ⟨heq, hu⟩
        · exact (hu₁.2.trans (hb_mono (Nat.succ_le_of_lt hn))).trans_lt hu₂.1
        · change n₁ = n₂ at heq; subst heq; exact Subtype.coe_lt_coe.mpr hu
  have hψ_surj : Function.Surjective ψ := by
    classical
    intro u
    rcases lt_trichotomy u (a 0) with hlt | rfl | hgt
    · have hex : ∃ n : ℕ, a (n + 1) ≤ u := by
        obtain ⟨m, rfl⟩ := hc u
        exact ⟨m, (ha_anti (Nat.le_succ m)).trans (lowerSeq_le_apply c m)⟩
      let n := Nat.find hex
      have hn_lt : u < a n := by
        cases hnk : n with
        | zero => exact hlt
        | succ k => exact lt_of_not_ge (Nat.find_min hex (by change k < n; omega))
      exact ⟨toLex (Sum.inl (toLex ⟨OrderDual.toDual n, ⟨u, Nat.find_spec hex, hn_lt⟩⟩)), rfl⟩
    · exact ⟨toLex (Sum.inr (toLex (Sum.inl PUnit.unit))), rfl⟩
    · have hex : ∃ n : ℕ, u ≤ b (n + 1) := by
        obtain ⟨m, rfl⟩ := hc u
        exact ⟨m, (apply_le_upperSeq c m).trans (hb_mono (Nat.le_succ m))⟩
      let n := Nat.find hex
      have hn_gt : b n < u := by
        cases hnk : n with
        | zero => exact hab0 ▸ hgt
        | succ k => exact lt_of_not_ge (Nat.find_min hex (by change k < n; omega))
      exact ⟨toLex (Sum.inr (toLex (Sum.inr (toLex ⟨n, ⟨u, hn_gt, Nat.find_spec hex⟩⟩)))), rfl⟩
  exact (orderIsoOfStrictMonoSurjective ψ hψ_strict hψ_surj).symm

end PrivateHelpers

/-! ### Hausdorff's Constructive Closure Class on `OrderType` -/

namespace PaperLib.OrderType
open _root_.OrderType PaperLib

section HausdorffConstructible

/-- Hausdorff's constructive closure class `𝓒` of order types in `OrderType.{u}`: the smallest
predicate containing `1` and closed under indexed lexicographic sums over finite linear orders
`Fin k` (`k : ℕ`), `ℕ` (`ω`), and `ℕᵒᵈ` (`ω*`). -/
inductive IsHausdorffConstructible : OrderType.{u} → Prop where
  /-- The singleton order type `1` belongs to `𝓒`. -/
  | one : IsHausdorffConstructible 1
  /-- `𝓒` is closed under `Fin k`-indexed lexicographic sums for every `k : ℕ`. -/
  | sum_fin {k : ℕ} {f : Fin k → OrderType.{u}}
      (hf : ∀ i, IsHausdorffConstructible (f i)) : IsHausdorffConstructible (sum f)
  /-- `𝓒` is closed under `ℕ`-indexed (`ω`) lexicographic sums. -/
  | sum_nat {f : ℕ → OrderType.{u}}
      (hf : ∀ n, IsHausdorffConstructible (f n)) : IsHausdorffConstructible (sum f)
  /-- `𝓒` is closed under `ℕᵒᵈ`-indexed (`ω*`) lexicographic sums. -/
  | sum_nat_dual {f : ℕᵒᵈ → OrderType.{u}}
      (hf : ∀ n, IsHausdorffConstructible (f n)) : IsHausdorffConstructible (sum f)

/-- Minimality of `PaperLib.OrderType.IsHausdorffConstructible`: any predicate
`P : OrderType.{u} → Prop` containing `1` and closed under `Fin k`, `ℕ`, and `ℕᵒᵈ` lexicographic
sums holds on all of `𝓒`. -/
theorem IsHausdorffConstructible.minimal {P : OrderType.{u} → Prop} (hone : P 1)
    (hfin : ∀ {k : ℕ} {f : Fin k → OrderType.{u}}, (∀ i, P (f i)) → P (sum f))
    (hnat : ∀ {f : ℕ → OrderType.{u}}, (∀ n, P (f n)) → P (sum f))
    (hdual : ∀ {f : ℕᵒᵈ → OrderType.{u}}, (∀ n, P (f n)) → P (sum f)) {o : OrderType.{u}}
    (ho : IsHausdorffConstructible o) : P o := by
  induction ho with
  | one => exact hone
  | sum_fin _ ih => exact hfin ih
  | sum_nat _ ih => exact hnat ih
  | sum_nat_dual _ ih => exact hdual ih

/-- The singleton order type `1` is Hausdorff-constructible. -/
@[simp high] theorem isHausdorffConstructible_one :
    IsHausdorffConstructible (1 : OrderType.{u}) := .one

/-- The empty order type `0` is Hausdorff-constructible as the empty `Fin 0`-indexed sum. -/
@[simp high] theorem isHausdorffConstructible_zero :
    IsHausdorffConstructible (0 : OrderType.{u}) := by
  rw [← sum_fin_zero (fun _ : Fin 0 ↦ (1 : OrderType.{u}))]; exact .sum_fin fun i ↦ Fin.elim0 i

/-- Binary addition of Hausdorff-constructible order types preserves Hausdorff
constructibility. -/
theorem IsHausdorffConstructible.add {o₁ o₂ : OrderType.{u}} (ho₁ : IsHausdorffConstructible o₁)
    (ho₂ : IsHausdorffConstructible o₂) : IsHausdorffConstructible (o₁ + o₂) := by
  let f : Fin 2 → OrderType.{u} := fun i ↦ if i = 0 then o₁ else o₂
  have hsum : o₁ + o₂ = sum f := by rw [sum_fin_two f]; simp [f]
  rw [hsum]; refine .sum_fin fun i ↦ ?_
  rcases i with ⟨_ | _ | _, hi⟩
  · exact ho₁
  · exact ho₂
  · omega

/-- Every finite natural-number order type `(k : OrderType)` is Hausdorff-constructible. -/
@[simp high] theorem isHausdorffConstructible_natCast (k : ℕ) :
    IsHausdorffConstructible (k : OrderType.{u}) := by
  induction k with
  | zero => exact isHausdorffConstructible_zero
  | succ k ih => rw [Nat.cast_succ]; exact ih.add isHausdorffConstructible_one

private lemma sum_const_one_uzero (ι : Type 0) [LinearOrder ι] :
    sum (fun _ : ι ↦ (1 : OrderType.{u})) = lift.{u} (type ι) := by
  rw [sum_def, ← type_ulift]
  have e₁ : (1 : OrderType.{u}).ToType ≃o PUnit.{u + 1} :=
    (type_eq_type.mp (by rw [type_toType, type_of_unique (α := PUnit.{u + 1})])).some
  exact (((OrderIso.sigmaLexCongr (OrderIso.refl ι) fun _ ↦ e₁).trans
    (OrderIso.sigmaLexUnique ι fun _ ↦ PUnit.{u + 1})).trans ULift.orderIso.symm).type_congr

private lemma sum_congr_uzero {ι₀ : Type 0} {ι : Type u} [LinearOrder ι₀] [LinearOrder ι]
    (e : ι₀ ≃o ι) (f : ι → OrderType.{u}) : sum (fun j : ι₀ ↦ f (e j)) = sum f := by
  rw [sum_def, sum_def]
  exact (OrderIso.sigmaLexCongr e fun j ↦ OrderIso.refl (f (e j)).ToType).type_congr

private lemma sum_sumLex_uzero {ι₁ ι₂ : Type 0} [LinearOrder ι₁] [LinearOrder ι₂]
    (f : (ι₁ ⊕ₗ ι₂) → OrderType.{u}) :
    sum f = sum (fun i : ι₁ ↦ f (toLex (Sum.inl i))) +
      sum (fun j : ι₂ ↦ f (toLex (Sum.inr j))) := by
  rw [sum_def, sum_def, sum_def, ← type_lex_sum]
  let ψ : (Σₗ i : ι₁, (f (toLex (Sum.inl i))).ToType) ⊕ₗ
      (Σₗ j : ι₂, (f (toLex (Sum.inr j))).ToType) →
      (Σₗ s : ι₁ ⊕ₗ ι₂, (f s).ToType) := fun q ↦
    match ofLex q with
    | Sum.inl p => toLex ⟨toLex (Sum.inl (ofLex p).1), (ofLex p).2⟩
    | Sum.inr p => toLex ⟨toLex (Sum.inr (ofLex p).1), (ofLex p).2⟩
  have hψ_strict : StrictMono ψ := fun q₁ q₂ hlt ↦ by
    induction q₁ using Lex.rec with | h q₁ =>
    induction q₂ using Lex.rec with | h q₂ =>
    rcases q₁ with p₁ | p₁ <;> rcases q₂ with p₂ | p₂
    · induction p₁ using Lex.rec with | h p₁ =>
      induction p₂ using Lex.rec with | h p₂ =>
      obtain ⟨i₁, x₁⟩ := p₁; obtain ⟨i₂, x₂⟩ := p₂
      rcases Sigma.Lex.lt_def.mp (Sum.Lex.inl_lt_inl_iff.mp hlt) with hi | ⟨heq, hx⟩
      · exact Sigma.Lex.lt_def.mpr (Or.inl (Sum.Lex.inl_lt_inl_iff.mpr hi))
      · change i₁ = i₂ at heq; subst heq; exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, hx⟩)
    · induction p₁ using Lex.rec with | h p₁ =>
      induction p₂ using Lex.rec with | h p₂ =>
      obtain ⟨i₁, _⟩ := p₁; obtain ⟨j₂, _⟩ := p₂
      exact Sigma.Lex.lt_def.mpr (Or.inl (Sum.Lex.inl_lt_inr i₁ j₂))
    · exact (Sum.Lex.not_inr_le_inl hlt.le).elim
    · induction p₁ using Lex.rec with | h p₁ =>
      induction p₂ using Lex.rec with | h p₂ =>
      obtain ⟨j₁, x₁⟩ := p₁; obtain ⟨j₂, x₂⟩ := p₂
      rcases Sigma.Lex.lt_def.mp (Sum.Lex.inr_lt_inr_iff.mp hlt) with hj | ⟨heq, hx⟩
      · exact Sigma.Lex.lt_def.mpr (Or.inl (Sum.Lex.inr_lt_inr_iff.mpr hj))
      · change j₁ = j₂ at heq; subst heq; exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, hx⟩)
  have hψ_surj : Function.Surjective ψ := fun r ↦ by
    induction r using Lex.rec with | h r =>
    obtain ⟨s, x⟩ := r; revert x
    induction s using Lex.rec with | h s =>
    intro x; rcases s with i | j
    · exact ⟨toLex (Sum.inl (toLex ⟨i, x⟩)), rfl⟩
    · exact ⟨toLex (Sum.inr (toLex ⟨j, x⟩)), rfl⟩
  exact (orderIsoOfStrictMonoSurjective ψ hψ_strict hψ_surj).symm.type_congr

private lemma card_natCast_lt_aleph0 (k : ℕ) : (k : OrderType.{u}).card < Cardinal.aleph0 := by
  induction k with
  | zero => simp [Cardinal.aleph0_pos]
  | succ k ih =>
    have hadd : ∀ a b : OrderType.{u}, (a + b).card = a.card + b.card := fun a b ↦
      inductionOn₂ a b fun α _ β _ ↦ by
        rw [← type_lex_sum, card_type, card_type, card_type, Cardinal.mk_congr ofLex,
          Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    rw [Nat.cast_succ, hadd, card_one]
    exact Cardinal.add_lt_aleph0 ih Cardinal.one_lt_aleph0

/-- The natural-number order type `ω` is Hausdorff-constructible. -/
@[simp high] theorem isHausdorffConstructible_omega0 :
    IsHausdorffConstructible (omega0 : OrderType.{u}) := by
  have heq : sum (fun _ : ℕ ↦ (1 : OrderType.{u})) = omega0 := by
    rw [sum_const_one_uzero, type_nat, lift_omega0]
  rw [← heq]; exact .sum_nat fun _ ↦ .one

/-- The reverse-natural order type `ω*` is Hausdorff-constructible. -/
@[simp high] theorem isHausdorffConstructible_omegaStar :
    IsHausdorffConstructible (omegaStar : OrderType.{u}) := by
  have heq : sum (fun _ : ℕᵒᵈ ↦ (1 : OrderType.{u})) = omegaStar := by
    rw [sum_const_one_uzero, type_nat_dual, lift_omegaStar]
  rw [← heq]; exact .sum_nat_dual fun _ ↦ .one

/-- The integer order type `ζ = ω* + ω` is Hausdorff-constructible. -/
@[simp high] theorem isHausdorffConstructible_zeta :
    IsHausdorffConstructible (zeta : OrderType.{u}) := by
  rw [zeta_def]; exact isHausdorffConstructible_omegaStar.add isHausdorffConstructible_omega0

/-- `ℤ`-indexed (`ζ`) lexicographic sums of Hausdorff-constructible order types are
Hausdorff-constructible. -/
theorem IsHausdorffConstructible.sum_int {f : ℤ → OrderType.{u}}
    (hf : ∀ z, IsHausdorffConstructible (f z)) : IsHausdorffConstructible (sum f) := by
  have heq : sum f = sum (fun s : ℕᵒᵈ ⊕ₗ ℕ ↦ f (intOrderIsoNatDualSumLexNat.symm s)) :=
    sum_congr intOrderIsoNatDualSumLexNat fun _ ↦ by simp
  rw [heq, sum_sumLex_uzero]
  exact (IsHausdorffConstructible.sum_nat_dual fun _ ↦ hf _).add
    (IsHausdorffConstructible.sum_nat fun _ ↦ hf _)

/-- Basic-indexed lexicographic sums of Hausdorff-constructible order types are
Hausdorff-constructible. -/
theorem IsHausdorffConstructible.sum_of_isBasicIndex {ι : Type u} [LinearOrder ι]
    (hι : IsBasicIndex (type ι)) {f : ι → OrderType.{u}}
    (hf : ∀ i, IsHausdorffConstructible (f i)) : IsHausdorffConstructible (sum f) := by
  rcases hι with ⟨k, hk⟩ | hω | hωs | hζ
  · have : Finite ι := Cardinal.lt_aleph0_iff_finite.mp <| by
      rw [← card_type, hk]; exact card_natCast_lt_aleph0 k
    cases nonempty_fintype ι
    rw [← sum_congr_uzero (Fintype.orderIsoFinOfCardEq ι rfl) f]
    exact .sum_fin fun _ ↦ hf _
  · rw [← lift_omega0.{u, 0}, ← type_nat, ← type_ulift, type_eq_type] at hω
    obtain ⟨e⟩ := hω
    rw [← sum_congr_uzero (ULift.orderIso.symm.trans e.symm) f]
    exact .sum_nat fun _ ↦ hf _
  · rw [← lift_omegaStar.{u, 0}, ← type_nat_dual, ← type_ulift, type_eq_type] at hωs
    obtain ⟨e⟩ := hωs
    rw [← sum_congr_uzero (ULift.orderIso.symm.trans e.symm) f]
    exact .sum_nat_dual fun _ ↦ hf _
  · rw [← lift_zeta.{u, 0}, ← type_int, ← type_ulift, type_eq_type] at hζ
    obtain ⟨e⟩ := hζ
    rw [← sum_congr_uzero (ULift.orderIso.symm.trans e.symm) f]
    exact IsHausdorffConstructible.sum_int fun _ ↦ hf _

/-- Order-type reversal preserves `PaperLib.OrderType.IsHausdorffConstructible`. -/
theorem IsHausdorffConstructible.dual {o : OrderType.{u}} (ho : IsHausdorffConstructible o) :
    IsHausdorffConstructible (OrderType.dual o) := by
  induction ho with
  | one => rw [dual_one]; exact .one
  | @sum_fin k f _ ih =>
    rw [dual_sum, sum_congr
      (f₂ := fun j : Fin k ↦ OrderType.dual (f (OrderDual.ofDual (Fin.revOrderIso.symm j))))
      Fin.revOrderIso fun i ↦ congrArg OrderType.dual
        (congrArg f (congrArg OrderDual.ofDual (Fin.revOrderIso.symm_apply_apply i).symm))]
    exact .sum_fin fun _ ↦ ih _
  | sum_nat _ ih =>
    rw [dual_sum]; exact .sum_nat_dual fun i ↦ ih (OrderDual.ofDual i)
  | @sum_nat_dual f _ ih =>
    rw [dual_sum, ← sum_congr (f₁ := fun n : ℕ ↦ OrderType.dual (f (OrderDual.toDual n)))
      (OrderIso.dualDual ℕ) fun _ ↦ rfl]
    exact .sum_nat fun n ↦ ih (OrderDual.toDual n)

/-- `dual o` is Hausdorff-constructible if and only if `o` is Hausdorff-constructible. -/
@[grind =] theorem isHausdorffConstructible_dual {o : OrderType.{u}} :
    IsHausdorffConstructible (dual o) ↔ IsHausdorffConstructible o :=
  ⟨fun h ↦ dual_dual o ▸ h.dual, IsHausdorffConstructible.dual⟩

/-- Every Hausdorff-constructible order type belongs to the very discrete hierarchy `VD`. -/
theorem IsHausdorffConstructible.isVeryDiscrete {o : OrderType.{u}}
    (ho : IsHausdorffConstructible o) : IsVeryDiscrete o := by
  induction ho with
  | one => exact isVeryDiscrete_one
  | sum_fin _ ih => exact IsVeryDiscrete.sum_fin ih
  | sum_nat _ ih => exact IsVeryDiscrete.sum_nat ih
  | sum_nat_dual _ ih => exact IsVeryDiscrete.sum_nat_dual ih

/-- Every stage `VD_α` of Hausdorff's very discrete hierarchy is contained in `𝓒`. -/
theorem IsVeryDiscreteAt.isHausdorffConstructible {α : Ordinal.{u}} {o : OrderType.{u}}
    (ho : IsVeryDiscreteAt α o) : IsHausdorffConstructible o := by
  induction α using WellFoundedLT.induction generalizing o with | ind α ih =>
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ α) with rfl | hα
  · rcases isVeryDiscreteAt_zero_iff.mp ho with rfl | rfl
    · exact isHausdorffConstructible_zero
    · exact isHausdorffConstructible_one
  · obtain ⟨ι, inst, hι, f, hf, rfl⟩ := (isVeryDiscreteAt_pos_iff hα).mp ho
    exact @IsHausdorffConstructible.sum_of_isBasicIndex ι inst hι f fun i ↦
      let ⟨β, hβα, hβ⟩ := hf i; ih β hβα hβ

/-- Every very discrete order type belongs to Hausdorff's constructive closure class `𝓒`. -/
theorem IsVeryDiscrete.isHausdorffConstructible {o : OrderType.{u}} (ho : IsVeryDiscrete o) :
    IsHausdorffConstructible o :=
  let ⟨_, _, h⟩ := ho; h.isHausdorffConstructible

/-- Equivalence of Hausdorff constructibility and very discreteness on `OrderType`: `o ∈ 𝓒` if and
only if `o ∈ VD = ⋃_{α < ω₁} VD_α`. -/
theorem isHausdorffConstructible_iff_isVeryDiscrete {o : OrderType.{u}} :
    IsHausdorffConstructible o ↔ IsVeryDiscrete o :=
  ⟨IsHausdorffConstructible.isVeryDiscrete, IsVeryDiscrete.isHausdorffConstructible⟩

/-- Universe lifting preserves `PaperLib.OrderType.IsHausdorffConstructible`. -/
@[grind =] theorem isHausdorffConstructible_lift {o : OrderType.{v}} :
    IsHausdorffConstructible (lift.{u} o) ↔ IsHausdorffConstructible o := by
  rw [isHausdorffConstructible_iff_isVeryDiscrete, isHausdorffConstructible_iff_isVeryDiscrete,
    isVeryDiscrete_lift]

/-- Forward universe lifting preserves `PaperLib.OrderType.IsHausdorffConstructible`. -/
theorem IsHausdorffConstructible.lift {o : OrderType.{v}} (ho : IsHausdorffConstructible o) :
    IsHausdorffConstructible (_root_.OrderType.lift.{u} o) :=
  isHausdorffConstructible_lift.mpr ho

/-- Indexed lexicographic sums of Hausdorff-constructible order types over any finite linear order
are Hausdorff-constructible. -/
theorem IsHausdorffConstructible.sum_of_finite {ι : Type v} [LinearOrder ι] [Finite ι]
    {f : ι → OrderType.{u}} (hf : ∀ i, IsHausdorffConstructible (f i)) :
    IsHausdorffConstructible (sum f) := by
  cases nonempty_fintype ι
  let k : ℕ := Fintype.card ι
  let e : Fin k ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  let g : Fin k → OrderType.{max v u} := fun j ↦ _root_.OrderType.lift.{v} (f (e j))
  have hfib : ∀ j : Fin k, Nonempty ((g j).ToType ≃o (f (e j)).ToType) := fun j ↦ by
    obtain ⟨e₀⟩ := type_eq_type.mp
      (show type (g j).ToType = type (ULift.{v} (f (e j)).ToType) by
        rw [type_toType (g j), type_ulift, type_toType (f (e j))])
    exact ⟨e₀.trans ULift.orderIso⟩
  have hsum : sum f = sum g := by
    rw [sum_def, sum_def]
    exact (OrderIso.sigmaLexCongr e fun j ↦ (hfib j).some).symm.type_congr
  rw [hsum]; exact .sum_fin fun j ↦ (hf (e j)).lift

/-- Hausdorff constructibility is downward closed under order-type embeddability `≤`. -/
theorem IsHausdorffConstructible.of_le {o₁ o₂ : OrderType.{u}}
    (ho₂ : IsHausdorffConstructible o₂) (hle : o₁ ≤ o₂) : IsHausdorffConstructible o₁ :=
  (ho₂.isVeryDiscrete.of_le hle).isHausdorffConstructible

/-- Every Hausdorff-constructible order type has cardinality at most `ℵ₀`. -/
theorem IsHausdorffConstructible.card_le_aleph0 {o : OrderType.{u}}
    (ho : IsHausdorffConstructible o) : o.card ≤ Cardinal.aleph0 :=
  ho.isVeryDiscrete.card_le_aleph0

/-- Every Hausdorff-constructible order type is scattered. -/
theorem IsHausdorffConstructible.isScattered {o : OrderType.{u}}
    (ho : IsHausdorffConstructible o) : IsScattered o :=
  ho.isVeryDiscrete.isScattered

/-- Every finite power `ω^n` (`PaperLib.OrderType.omegaPow n`) is Hausdorff-constructible. -/
@[simp] theorem isHausdorffConstructible_omegaPow (n : ℕ) :
    IsHausdorffConstructible (omegaPow n : OrderType.{u}) :=
  (isVeryDiscrete_omegaPow n).isHausdorffConstructible

/-- `OrderType.eta` (`type ℚ`) is not Hausdorff-constructible. -/
@[simp high] theorem not_isHausdorffConstructible_eta_uzero : ¬ IsHausdorffConstructible eta :=
  fun h ↦ not_isVeryDiscrete_eta_uzero h.isVeryDiscrete

/-- `lift.{u} OrderType.eta` is not Hausdorff-constructible. -/
theorem not_isHausdorffConstructible_eta : ¬ IsHausdorffConstructible (lift.{u} eta) :=
  fun h ↦ not_isVeryDiscrete_eta h.isVeryDiscrete

/-- `OrderType.theta` (`type ℝ`) is not Hausdorff-constructible. -/
@[simp high] theorem not_isHausdorffConstructible_theta : ¬ IsHausdorffConstructible theta :=
  fun h ↦ not_isVeryDiscrete_theta h.isVeryDiscrete

end HausdorffConstructible

end PaperLib.OrderType

/-! ### Hausdorff Constructibility on Linear Orders -/

namespace PaperLib.Order

section HausdorffConstructibleLinearOrder

/-- A linear order `L : Type u` is *Hausdorff-constructible* when its order type `OrderType.type L`
belongs to Hausdorff's constructive closure class `𝓒`. -/
class IsHausdorffConstructible (L : Type u) [LinearOrder L] : Prop where
  /-- The order type of `L` belongs to `PaperLib.OrderType.IsHausdorffConstructible`. -/
  isHausdorffConstructible_type : OrderType.IsHausdorffConstructible (_root_.OrderType.type L)

/-- Definitional expansion of `PaperLib.Order.IsHausdorffConstructible`. -/
theorem isHausdorffConstructible_def (L : Type u) [LinearOrder L] :
    IsHausdorffConstructible L ↔ OrderType.IsHausdorffConstructible (_root_.OrderType.type L) :=
  ⟨fun h ↦ h.isHausdorffConstructible_type, fun h ↦ ⟨h⟩⟩

/-- Characterization of `PaperLib.Order.IsHausdorffConstructible` via `OrderType.type`. -/
@[grind =] theorem isHausdorffConstructible_iff {L : Type u} [LinearOrder L] :
    IsHausdorffConstructible L ↔ OrderType.IsHausdorffConstructible (_root_.OrderType.type L) :=
  isHausdorffConstructible_def L

/-- Equivalence of `PaperLib.Order.IsHausdorffConstructible` and `PaperLib.Order.IsVeryDiscrete`
for any linear order. -/
theorem isHausdorffConstructible_iff_isVeryDiscrete {L : Type u} [LinearOrder L] :
    IsHausdorffConstructible L ↔ IsVeryDiscrete L := by
  rw [isHausdorffConstructible_iff, isVeryDiscrete_iff,
    OrderType.isHausdorffConstructible_iff_isVeryDiscrete]

/-- Order isomorphisms preserve `PaperLib.Order.IsHausdorffConstructible`, even across universe
levels. -/
theorem OrderIso.isHausdorffConstructible_iff {L₁ : Type u} {L₂ : Type v}
    [LinearOrder L₁] [LinearOrder L₂] (e : L₁ ≃o L₂) :
    IsHausdorffConstructible L₁ ↔ IsHausdorffConstructible L₂ := by
  rw [isHausdorffConstructible_iff_isVeryDiscrete, isHausdorffConstructible_iff_isVeryDiscrete,
    OrderIso.isVeryDiscrete_iff e]

/-- `PaperLib.Order.IsHausdorffConstructible` pulls back along any order embedding, even across
universe levels. -/
theorem IsHausdorffConstructible.of_orderEmbedding {L₁ : Type u} {L₂ : Type v}
    [LinearOrder L₁] [LinearOrder L₂] [hL₂ : IsHausdorffConstructible L₂] (f : L₁ ↪o L₂) :
    IsHausdorffConstructible L₁ := by
  have : IsVeryDiscrete L₂ := isHausdorffConstructible_iff_isVeryDiscrete.mp hL₂
  exact isHausdorffConstructible_iff_isVeryDiscrete.mpr (IsVeryDiscrete.of_orderEmbedding f)

/-- Every subtype of a Hausdorff-constructible linear order is Hausdorff-constructible. -/
instance instIsHausdorffConstructibleSubtype {L : Type u} [LinearOrder L]
    [IsHausdorffConstructible L] (s : Set L) : IsHausdorffConstructible ↥s :=
  IsHausdorffConstructible.of_orderEmbedding (OrderEmbedding.subtype (· ∈ s))

/-- Subsets of a linear order inherit Hausdorff constructibility along inclusion. -/
theorem IsHausdorffConstructible.subset {L : Type u} [LinearOrder L] {s t : Set L}
    (ht : IsHausdorffConstructible ↥t) (hst : s ⊆ t) : IsHausdorffConstructible ↥s :=
  @IsHausdorffConstructible.of_orderEmbedding ↥s ↥t _ _ ht
    (OrderEmbedding.ofStrictMono (Set.inclusion hst) fun _ _ h ↦ h)

/-- Reversing a Hausdorff-constructible linear order yields a Hausdorff-constructible linear
order. -/
instance instIsHausdorffConstructibleOrderDual {L : Type u} [LinearOrder L]
    [h : IsHausdorffConstructible L] : IsHausdorffConstructible Lᵒᵈ := by
  rw [isHausdorffConstructible_def, ← OrderType.dual_type]
  exact h.isHausdorffConstructible_type.dual

/-- Binary lexicographic sums preserve `PaperLib.Order.IsHausdorffConstructible`. -/
instance instIsHausdorffConstructibleSumLex {L₁ L₂ : Type u} [LinearOrder L₁] [LinearOrder L₂]
    [h₁ : IsHausdorffConstructible L₁] [h₂ : IsHausdorffConstructible L₂] :
    IsHausdorffConstructible (L₁ ⊕ₗ L₂) := by
  rw [isHausdorffConstructible_def, _root_.OrderType.type_lex_sum]
  exact h₁.isHausdorffConstructible_type.add h₂.isHausdorffConstructible_type

/-- Finite-indexed lexicographic dependent sums preserve
`PaperLib.Order.IsHausdorffConstructible`. -/
instance instIsHausdorffConstructibleSigmaLexOfFinite {ι : Type v} [LinearOrder ι] [Finite ι]
    {L : ι → Type u} [∀ i, LinearOrder (L i)] [hL : ∀ i, IsHausdorffConstructible (L i)] :
    IsHausdorffConstructible (Σₗ i : ι, L i) := by
  rw [isHausdorffConstructible_def, ← OrderType.sum_type]
  exact OrderType.IsHausdorffConstructible.sum_of_finite
    fun i ↦ (hL i).isHausdorffConstructible_type

/-- `ℕ`-indexed lexicographic dependent sums preserve
`PaperLib.Order.IsHausdorffConstructible`. -/
instance instIsHausdorffConstructibleSigmaLexNat {L : ℕ → Type u} [∀ n, LinearOrder (L n)]
    [hL : ∀ n, IsHausdorffConstructible (L n)] : IsHausdorffConstructible (Σₗ n : ℕ, L n) := by
  rw [isHausdorffConstructible_def, ← OrderType.sum_type]
  exact OrderType.IsHausdorffConstructible.sum_nat fun n ↦ (hL n).isHausdorffConstructible_type

/-- `ℕᵒᵈ`-indexed lexicographic dependent sums preserve
`PaperLib.Order.IsHausdorffConstructible`. -/
instance instIsHausdorffConstructibleSigmaLexNatDual {L : ℕᵒᵈ → Type u} [∀ n, LinearOrder (L n)]
    [hL : ∀ n, IsHausdorffConstructible (L n)] : IsHausdorffConstructible (Σₗ n : ℕᵒᵈ, L n) := by
  rw [isHausdorffConstructible_def, ← OrderType.sum_type]
  exact OrderType.IsHausdorffConstructible.sum_nat_dual
    fun n ↦ (hL n).isHausdorffConstructible_type

/-- `ℤ`-indexed lexicographic dependent sums preserve
`PaperLib.Order.IsHausdorffConstructible`. -/
instance instIsHausdorffConstructibleSigmaLexInt {L : ℤ → Type u} [∀ z, LinearOrder (L z)]
    [hL : ∀ z, IsHausdorffConstructible (L z)] : IsHausdorffConstructible (Σₗ z : ℤ, L z) := by
  rw [isHausdorffConstructible_def, ← OrderType.sum_type]
  exact OrderType.IsHausdorffConstructible.sum_int fun z ↦ (hL z).isHausdorffConstructible_type

/-- Basic-indexed lexicographic dependent sums preserve
`PaperLib.Order.IsHausdorffConstructible`. -/
theorem IsHausdorffConstructible.sigmaLex {ι : Type u} [LinearOrder ι]
    (hι : OrderType.IsBasicIndex (_root_.OrderType.type ι)) {L : ι → Type u}
    [∀ i, LinearOrder (L i)] [hL : ∀ i, IsHausdorffConstructible (L i)] :
    IsHausdorffConstructible (Σₗ i : ι, L i) := by
  rw [isHausdorffConstructible_def, ← OrderType.sum_type]
  exact OrderType.IsHausdorffConstructible.sum_of_isBasicIndex hι
    fun i ↦ (hL i).isHausdorffConstructible_type

/-- Every Hausdorff-constructible linear order is countable. -/
theorem IsHausdorffConstructible.countable {L : Type u} [LinearOrder L]
    (h : IsHausdorffConstructible L) : Countable L :=
  (isHausdorffConstructible_iff_isVeryDiscrete.mp h).countable

/-- Every Hausdorff-constructible linear order is scattered. -/
theorem IsHausdorffConstructible.isScattered {L : Type u} [LinearOrder L]
    (h : IsHausdorffConstructible L) : IsScattered L :=
  (isHausdorffConstructible_iff_isVeryDiscrete.mp h).isScattered

/-- Every finite linear order is Hausdorff-constructible. -/
instance instIsHausdorffConstructibleOfFinite (L : Type u) [LinearOrder L] [Finite L] :
    IsHausdorffConstructible L :=
  isHausdorffConstructible_iff_isVeryDiscrete.mpr inferInstance

/-- `ℕ` is Hausdorff-constructible. -/
instance instIsHausdorffConstructibleNat : IsHausdorffConstructible ℕ := by
  rw [isHausdorffConstructible_def, _root_.OrderType.type_nat]
  exact OrderType.isHausdorffConstructible_omega0

/-- `ℕᵒᵈ` is Hausdorff-constructible. -/
instance instIsHausdorffConstructibleNatDual : IsHausdorffConstructible ℕᵒᵈ := by
  rw [isHausdorffConstructible_def, OrderType.type_nat_dual]
  exact OrderType.isHausdorffConstructible_omegaStar

/-- `ℤ` is a `[Nontrivial]` Hausdorff-constructible linear order. -/
instance instIsHausdorffConstructibleInt : IsHausdorffConstructible ℤ := by
  rw [isHausdorffConstructible_def, OrderType.type_int]
  exact OrderType.isHausdorffConstructible_zeta

end HausdorffConstructibleLinearOrder

/-! ### Hausdorff's Very-Discrete-Interval Condensation -/

section VeryDiscreteCondensation

/-- Two elements `x, y : L` of a linear order satisfy Hausdorff's very-discrete-interval relation
when the unordered closed interval `Set.uIcc x y` is very discrete. -/
def VeryDiscreteIntervalRel (L : Type u) [LinearOrder L] (x y : L) : Prop :=
  IsVeryDiscrete ↥(Set.uIcc x y)

/-- Definitional expansion of `PaperLib.Order.VeryDiscreteIntervalRel`. -/
theorem veryDiscreteIntervalRel_def (L : Type u) [LinearOrder L] (x y : L) :
    VeryDiscreteIntervalRel L x y ↔ IsVeryDiscrete ↥(Set.uIcc x y) := Iff.rfl

/-- `PaperLib.Order.VeryDiscreteIntervalRel L x y` holds iff `↥(Set.uIcc x y)` is very
discrete. -/
@[simp, grind =] theorem veryDiscreteIntervalRel_iff {L : Type u} [LinearOrder L] {x y : L} :
    VeryDiscreteIntervalRel L x y ↔ IsVeryDiscrete ↥(Set.uIcc x y) := Iff.rfl

/-- When `x ≤ y`, `PaperLib.Order.VeryDiscreteIntervalRel L x y` holds iff `Set.Icc x y` is very
discrete. -/
theorem veryDiscreteIntervalRel_iff_Icc {L : Type u} [LinearOrder L] {x y : L} (hxy : x ≤ y) :
    VeryDiscreteIntervalRel L x y ↔ IsVeryDiscrete ↥(Set.Icc x y) := by
  rw [veryDiscreteIntervalRel_iff, Set.uIcc_of_le hxy]

/-- `PaperLib.Order.VeryDiscreteIntervalRel L` is reflexive. -/
theorem veryDiscreteIntervalRel_refl (L : Type u) [LinearOrder L] (x : L) :
    VeryDiscreteIntervalRel L x x := by
  rw [veryDiscreteIntervalRel_iff, Set.uIcc_self]; infer_instance

/-- `PaperLib.Order.VeryDiscreteIntervalRel L` is symmetric. -/
theorem veryDiscreteIntervalRel_symm {L : Type u} [LinearOrder L] {x y : L}
    (h : VeryDiscreteIntervalRel L x y) : VeryDiscreteIntervalRel L y x := by
  rwa [veryDiscreteIntervalRel_iff, Set.uIcc_comm]

/-- Symmetry of `PaperLib.Order.VeryDiscreteIntervalRel L` as a biconditional. -/
theorem veryDiscreteIntervalRel_comm {L : Type u} [LinearOrder L] {x y : L} :
    VeryDiscreteIntervalRel L x y ↔ VeryDiscreteIntervalRel L y x :=
  ⟨veryDiscreteIntervalRel_symm, veryDiscreteIntervalRel_symm⟩

private lemma veryDiscreteIntervalRel_trans_of_le {L : Type u} [LinearOrder L] {x y z : L}
    (hxz : x ≤ z) (hxy : VeryDiscreteIntervalRel L x y) (hyz : VeryDiscreteIntervalRel L y z) :
    VeryDiscreteIntervalRel L x z := by
  rw [veryDiscreteIntervalRel_iff_Icc hxz]
  rcases le_or_gt y x with hyx | hxy_lt
  · exact ((veryDiscreteIntervalRel_iff_Icc (hyx.trans hxz)).mp hyz).subset
      (Set.Icc_subset_Icc_left hyx)
  · rcases le_or_gt z y with hzy | hyz_lt
    · exact ((veryDiscreteIntervalRel_iff_Icc (hxz.trans hzy)).mp hxy).subset
        (Set.Icc_subset_Icc_right hzy)
    · have hleft : IsVeryDiscrete ↥(Set.Ico x y) :=
        ((veryDiscreteIntervalRel_iff_Icc hxy_lt.le).mp hxy).subset Set.Ico_subset_Icc_self
      have hright : IsVeryDiscrete ↥(Set.Icc y z) :=
        (veryDiscreteIntervalRel_iff_Icc hyz_lt.le).mp hyz
      exact (OrderIso.isVeryDiscrete_iff (iccSplitOrderIso hxy_lt.le hyz_lt.le)).mpr inferInstance

/-- `PaperLib.Order.VeryDiscreteIntervalRel L` is transitive. -/
theorem veryDiscreteIntervalRel_trans {L : Type u} [LinearOrder L] {x y z : L}
    (hxy : VeryDiscreteIntervalRel L x y) (hyz : VeryDiscreteIntervalRel L y z) :
    VeryDiscreteIntervalRel L x z := by
  rcases le_total x z with hxz | hzx
  · exact veryDiscreteIntervalRel_trans_of_le hxz hxy hyz
  · exact veryDiscreteIntervalRel_symm
      (veryDiscreteIntervalRel_trans_of_le hzx (veryDiscreteIntervalRel_symm hyz)
        (veryDiscreteIntervalRel_symm hxy))

/-- Every equivalence class `{y : L | VeryDiscreteIntervalRel L x y}` is order-convex in `L`. -/
theorem ordConnected_veryDiscreteIntervalRel (L : Type u) [LinearOrder L] (x : L) :
    Set.OrdConnected {y : L | VeryDiscreteIntervalRel L x y} := by
  refine ⟨fun a ha b hb z hz ↦ ?_⟩
  have hab := veryDiscreteIntervalRel_trans (veryDiscreteIntervalRel_symm ha) hb
  have haz := (veryDiscreteIntervalRel_iff_Icc hz.1).mpr <|
    ((veryDiscreteIntervalRel_iff_Icc (hz.1.trans hz.2)).mp hab).subset
      (Set.Icc_subset_Icc_right hz.2)
  exact veryDiscreteIntervalRel_trans ha haz

/-- Congruence of `x ≤ y ∨ VeryDiscreteIntervalRel L x y` across `VeryDiscreteIntervalRel L`. -/
theorem veryDiscreteIntervalRel_le_or_congr {L : Type u} [LinearOrder L] {x₁ x₂ y₁ y₂ : L}
    (hx : VeryDiscreteIntervalRel L x₁ x₂) (hy : VeryDiscreteIntervalRel L y₁ y₂)
    (h : x₁ ≤ y₁ ∨ VeryDiscreteIntervalRel L x₁ y₁) :
    x₂ ≤ y₂ ∨ VeryDiscreteIntervalRel L x₂ y₂ := by
  rcases h with hle | hrel
  · by_cases hle₂ : x₂ ≤ y₂
    · exact Or.inl hle₂
    · have hgt : y₂ < x₂ := lt_of_not_ge hle₂
      by_cases hy₁x₂ : y₁ ≤ x₂
      · have hy₁mem := (ordConnected_veryDiscreteIntervalRel L x₁).out
          (veryDiscreteIntervalRel_refl L x₁) hx ⟨hle, hy₁x₂⟩
        exact Or.inr (veryDiscreteIntervalRel_trans (veryDiscreteIntervalRel_symm hx)
          (veryDiscreteIntervalRel_trans hy₁mem hy))
      · have hx₂mem := (ordConnected_veryDiscreteIntervalRel L y₁).out
          hy (veryDiscreteIntervalRel_refl L y₁) ⟨hgt.le, (lt_of_not_ge hy₁x₂).le⟩
        exact Or.inr (veryDiscreteIntervalRel_trans (veryDiscreteIntervalRel_symm hx₂mem) hy)
  · exact Or.inr (veryDiscreteIntervalRel_trans (veryDiscreteIntervalRel_symm hx)
      (veryDiscreteIntervalRel_trans hrel hy))

/-- In a countable linear order `L`, every subset `C : Set L` whose elements are pairwise related by
`PaperLib.Order.VeryDiscreteIntervalRel L` is very discrete. -/
theorem isVeryDiscrete_of_forall_veryDiscreteIntervalRel {L : Type u} [LinearOrder L] [Countable L]
    {C : Set L} (hC : ∀ x ∈ C, ∀ y ∈ C, VeryDiscreteIntervalRel L x y) :
    IsVeryDiscrete ↥C := by
  by_cases hne : Nonempty ↥C
  · obtain ⟨c, hc⟩ := exists_surjective_nat ↥C
    let a := lowerSeq c
    let b := upperSeq c
    let A (n : ℕ) : Type u := ↥{u : ↥C | a (n + 1) ≤ u ∧ u < a n}
    let B (n : ℕ) : Type u := ↥{u : ↥C | b n < u ∧ u ≤ b (n + 1)}
    have hA : ∀ n : ℕ, IsVeryDiscrete (A n) := fun n ↦ by
      have hle : (a (n + 1)).1 ≤ (a n).1 :=
        Subtype.coe_le_coe.mpr (lowerSeq_antitone c (Nat.le_succ n))
      have hIcc : IsVeryDiscrete ↥(Set.Icc (a (n + 1)).1 (a n).1) :=
        (veryDiscreteIntervalRel_iff_Icc hle).mp (hC _ (a (n + 1)).2 _ (a n).2)
      exact @IsVeryDiscrete.of_orderEmbedding (A n) ↥(Set.Icc (a (n + 1)).1 (a n).1) _ _ hIcc
        (OrderEmbedding.ofStrictMono
          (fun u ↦ ⟨u.1.1, Subtype.coe_le_coe.mpr u.2.1, (Subtype.coe_lt_coe.mpr u.2.2).le⟩)
          fun _ _ h ↦ h)
    have hB : ∀ n : ℕ, IsVeryDiscrete (B n) := fun n ↦ by
      have hle : (b n).1 ≤ (b (n + 1)).1 :=
        Subtype.coe_le_coe.mpr (upperSeq_monotone c (Nat.le_succ n))
      have hIcc : IsVeryDiscrete ↥(Set.Icc (b n).1 (b (n + 1)).1) :=
        (veryDiscreteIntervalRel_iff_Icc hle).mp (hC _ (b n).2 _ (b (n + 1)).2)
      exact @IsVeryDiscrete.of_orderEmbedding (B n) ↥(Set.Icc (b n).1 (b (n + 1)).1) _ _ hIcc
        (OrderEmbedding.ofStrictMono
          (fun u ↦ ⟨u.1.1, (Subtype.coe_lt_coe.mpr u.2.1).le, Subtype.coe_le_coe.mpr u.2.2⟩)
          fun _ _ h ↦ h)
    have hLeft : IsVeryDiscrete (Σₗ n : ℕᵒᵈ, A (OrderDual.ofDual n)) := by
      rw [isVeryDiscrete_def, ← OrderType.sum_type]
      exact OrderType.IsVeryDiscrete.sum_nat_dual
        fun n ↦ (hA (OrderDual.ofDual n)).isVeryDiscrete_type
    have hRight : IsVeryDiscrete (Σₗ n : ℕ, B n) := by
      rw [isVeryDiscrete_def, ← OrderType.sum_type]
      exact OrderType.IsVeryDiscrete.sum_nat fun n ↦ (hB n).isVeryDiscrete_type
    exact (OrderIso.isVeryDiscrete_iff (countableExhaustionOrderIso c hc)).mpr inferInstance
  · have : IsEmpty ↥C := not_nonempty_iff.mp hne
    infer_instance

/-- In a countable linear order `L`, every `PaperLib.Order.VeryDiscreteIntervalRel` equivalence
class is very discrete. -/
theorem isVeryDiscrete_veryDiscreteIntervalRel_class {L : Type u} [LinearOrder L] [Countable L]
    (x : L) : IsVeryDiscrete ↥{y : L | VeryDiscreteIntervalRel L x y} :=
  isVeryDiscrete_of_forall_veryDiscreteIntervalRel fun _ ha _ hb ↦
    veryDiscreteIntervalRel_trans (veryDiscreteIntervalRel_symm ha) hb

/-- The setoid on a linear order `L` induced by `PaperLib.Order.VeryDiscreteIntervalRel L`. -/
@[instance_reducible]
def veryDiscreteCondensationSetoid (L : Type u) [LinearOrder L] : Setoid L where
  r := VeryDiscreteIntervalRel L
  iseqv := ⟨veryDiscreteIntervalRel_refl L, veryDiscreteIntervalRel_symm,
    veryDiscreteIntervalRel_trans⟩

/-- Definitional relation of `PaperLib.Order.veryDiscreteCondensationSetoid`. -/
theorem veryDiscreteCondensationSetoid_def (L : Type u) [LinearOrder L] (x y : L) :
    (veryDiscreteCondensationSetoid L).r x y ↔ VeryDiscreteIntervalRel L x y := Iff.rfl

/-- Equivalence in `PaperLib.Order.veryDiscreteCondensationSetoid L` reduces to
`PaperLib.Order.VeryDiscreteIntervalRel`. -/
@[simp, grind =] theorem veryDiscreteCondensationSetoid_rel {L : Type u} [LinearOrder L]
    {x y : L} : (veryDiscreteCondensationSetoid L).r x y ↔ VeryDiscreteIntervalRel L x y := Iff.rfl

/-- Hausdorff's very-discrete condensation quotient `L / ≡` of a linear order `L` by the convex
equivalence relation `x ≡ y ↔ PaperLib.Order.IsVeryDiscrete ↥(Set.uIcc x y)`. -/
@[expose] def VeryDiscreteCondensation (L : Type u) [LinearOrder L] : Type u :=
  Quotient (veryDiscreteCondensationSetoid L)

/-- The canonical quotient linear order on `PaperLib.Order.VeryDiscreteCondensation L`. -/
noncomputable instance instLinearOrderVeryDiscreteCondensation (L : Type u) [LinearOrder L] :
    LinearOrder (VeryDiscreteCondensation L) where
  le c₁ c₂ :=
    Quotient.liftOn₂ c₁ c₂ (fun x y ↦ x ≤ y ∨ VeryDiscreteIntervalRel L x y) fun _ _ _ _ hx hy ↦
      have hx' := veryDiscreteCondensationSetoid_rel.mp hx
      have hy' := veryDiscreteCondensationSetoid_rel.mp hy
      propext ⟨veryDiscreteIntervalRel_le_or_congr hx' hy',
        veryDiscreteIntervalRel_le_or_congr (veryDiscreteIntervalRel_symm hx')
          (veryDiscreteIntervalRel_symm hy')⟩
  le_refl c := Quotient.inductionOn c fun _ ↦ Or.inl le_rfl
  le_trans c₁ c₂ c₃ := Quotient.inductionOn₃ c₁ c₂ c₃ fun x _ z hxy hyz ↦ by
    rcases hxy with hle₁ | hrel₁
    · rcases hyz with hle₂ | hrel₂
      · exact Or.inl (hle₁.trans hle₂)
      · exact veryDiscreteIntervalRel_le_or_congr (veryDiscreteIntervalRel_refl L x) hrel₂
          (Or.inl hle₁)
    · exact veryDiscreteIntervalRel_le_or_congr (veryDiscreteIntervalRel_symm hrel₁)
        (veryDiscreteIntervalRel_refl L z) hyz
  le_antisymm c₁ c₂ := Quotient.inductionOn₂ c₁ c₂ fun x _ hxy hyx ↦ Quotient.sound <| by
    rcases hxy with hle₁ | hrel₁
    · rcases hyx with hle₂ | hrel₂
      · exact le_antisymm hle₁ hle₂ ▸ veryDiscreteIntervalRel_refl L x
      · exact veryDiscreteIntervalRel_symm hrel₂
    · exact hrel₁
  le_total c₁ c₂ := Quotient.inductionOn₂ c₁ c₂ fun x y ↦ (le_total x y).imp Or.inl Or.inl
  toDecidableLE := Classical.decRel _

namespace VeryDiscreteCondensation

section QuotientAPI

variable {L : Type u} [LinearOrder L]

/-- Canonical quotient projection from `L` to `PaperLib.Order.VeryDiscreteCondensation L`. -/
@[expose] def mk (x : L) : VeryDiscreteCondensation L :=
  Quotient.mk (veryDiscreteCondensationSetoid L) x

/-- Quotient induction for `PaperLib.Order.VeryDiscreteCondensation L`. -/
@[elab_as_elim] theorem inductionOn {motive : VeryDiscreteCondensation L → Prop}
    (c : VeryDiscreteCondensation L) (h : ∀ x : L, motive (mk x)) : motive c :=
  Quotient.inductionOn c h

/-- Binary quotient induction for `PaperLib.Order.VeryDiscreteCondensation L`. -/
@[elab_as_elim] theorem inductionOn₂
    {motive : VeryDiscreteCondensation L → VeryDiscreteCondensation L → Prop}
    (c₁ c₂ : VeryDiscreteCondensation L) (h : ∀ x y : L, motive (mk x) (mk y)) : motive c₁ c₂ :=
  Quotient.inductionOn₂ c₁ c₂ h

/-- Two elements have the same very-discrete condensation class iff the closed interval between
them is very discrete. -/
@[simp, grind =] theorem mk_eq_mk_iff {x y : L} : mk x = mk y ↔ VeryDiscreteIntervalRel L x y :=
  Quotient.eq

/-- Quotient comparison `mk x ≤ mk y` holds iff `x ≤ y` or `x` and `y` lie in the same
very-discrete condensation class. -/
@[simp, grind =] theorem mk_le_mk_iff {x y : L} :
    mk x ≤ mk y ↔ x ≤ y ∨ VeryDiscreteIntervalRel L x y := Iff.rfl

/-- Strict quotient comparison `mk x < mk y` holds iff `x < y` and `Set.uIcc x y` is not very
discrete. -/
@[simp, grind =] theorem mk_lt_mk_iff {x y : L} :
    mk x < mk y ↔ x < y ∧ ¬ VeryDiscreteIntervalRel L x y := by
  rw [lt_iff_le_not_ge, mk_le_mk_iff, mk_le_mk_iff]
  refine ⟨?_, fun ⟨hlt, hn⟩ ↦ ⟨Or.inl hlt.le, fun h ↦
    h.elim (not_le_of_gt hlt) (fun hyx ↦ hn (veryDiscreteIntervalRel_symm hyx))⟩⟩
  rintro ⟨hxy, hnyx⟩
  have hn : ¬ VeryDiscreteIntervalRel L x y := fun hrel ↦
    hnyx (Or.inr (veryDiscreteIntervalRel_symm hrel))
  exact ⟨lt_of_le_of_ne (hxy.resolve_right hn)
    (fun heq ↦ hn (heq ▸ veryDiscreteIntervalRel_refl L x)), hn⟩

/-- The fiber of `PaperLib.Order.VeryDiscreteCondensation L` over `c`, consisting of all `x : L`
with `mk x = c`. -/
abbrev Fiber (c : VeryDiscreteCondensation L) : Type u := {x : L // mk x = c}

/-- Definitional expansion of `PaperLib.Order.VeryDiscreteCondensation.Fiber`. -/
theorem fiber_def (c : VeryDiscreteCondensation L) :
    c.Fiber = {x : L // (⟦x⟧ : VeryDiscreteCondensation L) = c} := rfl

/-- Every condensation fiber `c.Fiber` is nonempty. -/
instance instNonemptyFiber (c : VeryDiscreteCondensation L) : Nonempty c.Fiber :=
  inductionOn c fun x ↦ ⟨⟨x, rfl⟩⟩

/-- When `L` is countable, every condensation fiber `c.Fiber` is very discrete. -/
instance instIsVeryDiscreteFiber [Countable L] (c : VeryDiscreteCondensation L) :
    IsVeryDiscrete c.Fiber :=
  isVeryDiscrete_of_forall_veryDiscreteIntervalRel (C := {x : L | mk x = c})
    fun _ hx _ hy ↦ mk_eq_mk_iff.mp (hx.trans hy.symm)

end QuotientAPI

/-- Choosing one representative per fiber embeds `PaperLib.Order.VeryDiscreteCondensation L`
order-isomorphically into `L`. -/
noncomputable def repOrderEmbedding (L : Type u) [LinearOrder L] :
    VeryDiscreteCondensation L ↪o L :=
  OrderEmbedding.ofStrictMono (fun c ↦ (Classical.arbitrary c.Fiber).1) fun c₁ c₂ hlt ↦ by
    have h₁ : mk (Classical.arbitrary c₁.Fiber).1 = c₁ := (Classical.arbitrary c₁.Fiber).2
    have h₂ : mk (Classical.arbitrary c₂.Fiber).1 = c₂ := (Classical.arbitrary c₂.Fiber).2
    rw [← h₁, ← h₂, mk_lt_mk_iff] at hlt; exact hlt.1

/-- Evaluation of `PaperLib.Order.VeryDiscreteCondensation.repOrderEmbedding` returns the chosen
representative of the fiber `c.Fiber`. -/
theorem repOrderEmbedding_apply {L : Type u} [LinearOrder L] (c : VeryDiscreteCondensation L) :
    repOrderEmbedding L c = (Classical.arbitrary c.Fiber).1 := by rfl

/-- Projecting `repOrderEmbedding L c` back to `VeryDiscreteCondensation L` recovers `c`. -/
@[simp, grind =] theorem mk_repOrderEmbedding_apply {L : Type u} [LinearOrder L]
    (c : VeryDiscreteCondensation L) : mk (repOrderEmbedding L c) = c :=
  (Classical.arbitrary c.Fiber).2

end VeryDiscreteCondensation

/-- For any countable linear order `L`, its very-discrete condensation quotient
`PaperLib.Order.VeryDiscreteCondensation L` is densely ordered. -/
instance instDenselyOrderedVeryDiscreteCondensation (L : Type u) [LinearOrder L] [Countable L] :
    DenselyOrdered (VeryDiscreteCondensation L) where
  dense c₁ c₂ := VeryDiscreteCondensation.inductionOn₂ c₁ c₂ fun x y hlt ↦ by
    obtain ⟨hxy, hn⟩ := VeryDiscreteCondensation.mk_lt_mk_iff.mp hlt
    by_contra! hno
    have heq_y : ∀ z ∈ Set.Icc x y, VeryDiscreteCondensation.mk z ≠ VeryDiscreteCondensation.mk x →
        VeryDiscreteCondensation.mk z = VeryDiscreteCondensation.mk y := fun z hz hzx ↦
      le_antisymm (VeryDiscreteCondensation.mk_le_mk_iff.mpr (Or.inl hz.2))
        (hno (VeryDiscreteCondensation.mk z)
          (lt_of_le_of_ne (VeryDiscreteCondensation.mk_le_mk_iff.mpr (Or.inl hz.1)) hzx.symm))
    have hsep : ∀ u v : ↥(Set.Icc x y),
        VeryDiscreteCondensation.mk u.1 = VeryDiscreteCondensation.mk x →
        VeryDiscreteCondensation.mk v.1 ≠ VeryDiscreteCondensation.mk x → u.1 < v.1 := by
      intro u v hu hv
      by_contra! hvu
      have hle : VeryDiscreteCondensation.mk y ≤ VeryDiscreteCondensation.mk x := by
        rw [← heq_y v.1 v.2 hv, ← hu]
        exact VeryDiscreteCondensation.mk_le_mk_iff.mpr (Or.inl hvu)
      exact not_le_of_gt hlt hle
    have hfx : IsVeryDiscrete
        ↥{z : L | VeryDiscreteCondensation.mk z = VeryDiscreteCondensation.mk x} :=
      VeryDiscreteCondensation.instIsVeryDiscreteFiber (VeryDiscreteCondensation.mk x)
    have hfy : IsVeryDiscrete
        ↥{z : L | VeryDiscreteCondensation.mk z = VeryDiscreteCondensation.mk y} :=
      VeryDiscreteCondensation.instIsVeryDiscreteFiber (VeryDiscreteCondensation.mk y)
    have hLeft : IsVeryDiscrete
        ↥({z : L | VeryDiscreteCondensation.mk z = VeryDiscreteCondensation.mk x} ∩
          Set.Icc x y) :=
      hfx.subset Set.inter_subset_left
    have hRight : IsVeryDiscrete
        ↥({z : L | ¬ VeryDiscreteCondensation.mk z = VeryDiscreteCondensation.mk x} ∩
          Set.Icc x y) :=
      hfy.subset fun z hz ↦ heq_y z hz.2 hz.1
    have hIcc : IsVeryDiscrete ↥(Set.Icc x y) :=
      (OrderIso.isVeryDiscrete_iff (iccBinaryClassOrderIso
        (fun z ↦ VeryDiscreteCondensation.mk z = VeryDiscreteCondensation.mk x)
        hsep)).mpr inferInstance
    exact hn ((veryDiscreteIntervalRel_iff_Icc hxy.le).mpr hIcc)

/-- When `L` is scattered, `PaperLib.Order.VeryDiscreteCondensation L` is scattered. -/
instance instIsScatteredVeryDiscreteCondensation (L : Type u) [LinearOrder L] [IsScattered L] :
    IsScattered (VeryDiscreteCondensation L) :=
  IsScattered.of_orderEmbedding (VeryDiscreteCondensation.repOrderEmbedding L)

/-- When `L` is countable and scattered, `PaperLib.Order.VeryDiscreteCondensation L` has at most
one equivalence class. -/
instance instSubsingletonVeryDiscreteCondensation (L : Type u) [LinearOrder L] [Countable L]
    [IsScattered L] : Subsingleton (VeryDiscreteCondensation L) :=
  ⟨fun c₁ c₂ ↦ by
    by_contra hne
    refine isScattered_iff_forall_nontrivial_not_denselyOrdered.mp
      (inferInstance : IsScattered (VeryDiscreteCondensation L))
      Set.univ ⟨c₁, trivial, c₂, trivial, hne⟩ ⟨fun a b hab ↦ ?_⟩
    obtain ⟨m, ham, hmb⟩ := exists_between (Subtype.coe_lt_coe.mpr hab)
    exact ⟨⟨m, trivial⟩, ham, hmb⟩⟩

end VeryDiscreteCondensation

/-! ### Main Classification Theorems and Sharpness Witnesses -/

section ClassificationAndWitnesses

/-- Every countable scattered linear order is very discrete. -/
theorem IsScattered.isVeryDiscrete_of_countable {L : Type u} [LinearOrder L] [Countable L]
    [IsScattered L] : IsVeryDiscrete L := by
  by_cases hne : Nonempty L
  · let x₀ : L := Classical.arbitrary L
    let c₀ : VeryDiscreteCondensation L := VeryDiscreteCondensation.mk x₀
    let f : L ↪o c₀.Fiber :=
      OrderEmbedding.ofStrictMono (fun x ↦ ⟨x, Subsingleton.elim _ _⟩) fun _ _ h ↦ h
    exact IsVeryDiscrete.of_orderEmbedding f
  · have : IsEmpty L := not_nonempty_iff.mp hne
    infer_instance

/-- Every countable scattered linear order is Hausdorff-constructible. -/
theorem IsScattered.isHausdorffConstructible_of_countable {L : Type u} [LinearOrder L]
    [Countable L] [IsScattered L] : IsHausdorffConstructible L :=
  isHausdorffConstructible_iff_isVeryDiscrete.mpr IsScattered.isVeryDiscrete_of_countable

/-- **Hausdorff's Classification of Countable Scattered Linear Orders
(`PaperLib.Order.IsVeryDiscrete` form)**: a linear order `L` is very discrete if and only if `L` is
countable and scattered. -/
theorem isVeryDiscrete_iff_countable_and_isScattered {L : Type u} [LinearOrder L] :
    IsVeryDiscrete L ↔ Countable L ∧ IsScattered L :=
  ⟨fun h ↦ ⟨h.countable, h.isScattered⟩,
    fun ⟨_, _⟩ ↦ IsScattered.isVeryDiscrete_of_countable⟩

/-- **Hausdorff's Classification of Countable Scattered Linear Orders
(`PaperLib.Order.IsHausdorffConstructible` form)**: a linear order `L` is Hausdorff-constructible
if and only if `L` is countable and scattered. -/
theorem isHausdorffConstructible_iff_countable_and_isScattered {L : Type u} [LinearOrder L] :
    IsHausdorffConstructible L ↔ Countable L ∧ IsScattered L := by
  rw [isHausdorffConstructible_iff_isVeryDiscrete, isVeryDiscrete_iff_countable_and_isScattered]

/-- **Hausdorff's Classification Theorem (`List.TFAE` on linear orders)**: for any linear order
`L`, being countable and scattered, being very discrete, and being Hausdorff-constructible are
equivalent. -/
theorem countable_scattered_tfae (L : Type u) [LinearOrder L] :
    List.TFAE [Countable L ∧ IsScattered L, IsVeryDiscrete L, IsHausdorffConstructible L] := by
  refine List.tfae_of_forall (b := IsVeryDiscrete L) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact isVeryDiscrete_iff_countable_and_isScattered.symm
  · rfl
  · exact isHausdorffConstructible_iff_isVeryDiscrete

/-- `ℚ` is a `[Nontrivial]` countable linear order that is not Hausdorff-constructible. -/
theorem not_isHausdorffConstructible_rat : ¬ IsHausdorffConstructible ℚ :=
  fun h ↦ not_isVeryDiscrete_rat (isHausdorffConstructible_iff_isVeryDiscrete.mp h)

/-- `ℝ` is a `[Nontrivial]` linear order that is not Hausdorff-constructible. -/
theorem not_isHausdorffConstructible_real : ¬ IsHausdorffConstructible ℝ :=
  fun h ↦ not_isVeryDiscrete_real (isHausdorffConstructible_iff_isVeryDiscrete.mp h)

/-- The first uncountable ordinal carrier `(Ordinal.omega 1 : Ordinal.{0}).ToType` is
nontrivial. -/
scoped instance instNontrivialOmega1ToType : Nontrivial (Ordinal.omega 1 : Ordinal.{0}).ToType := by
  rw [← Cardinal.one_lt_iff_nontrivial, Cardinal.mk_toType, Ordinal.card_omega]
  exact Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one

/-- **Uncountable sharpness witness (`PaperLib.Order.IsVeryDiscrete`)**: the first uncountable
ordinal `(Ordinal.omega 1 : Ordinal.{0}).ToType` is scattered yet not very discrete, showing that
`Countable L` cannot be dropped in `PaperLib.Order.isVeryDiscrete_iff_countable_and_isScattered`.
-/
theorem isScattered_and_not_isVeryDiscrete_omega1 :
    IsScattered (Ordinal.omega 1 : Ordinal.{0}).ToType ∧
      ¬ IsVeryDiscrete (Ordinal.omega 1 : Ordinal.{0}).ToType :=
  ⟨inferInstance, not_isVeryDiscrete_omega1⟩

/-- **Uncountable sharpness witness (`PaperLib.Order.IsHausdorffConstructible`)**: the first
uncountable ordinal `(Ordinal.omega 1 : Ordinal.{0}).ToType` is scattered yet not
Hausdorff-constructible. -/
theorem isScattered_and_not_isHausdorffConstructible_omega1 :
    IsScattered (Ordinal.omega 1 : Ordinal.{0}).ToType ∧
      ¬ IsHausdorffConstructible (Ordinal.omega 1 : Ordinal.{0}).ToType :=
  ⟨inferInstance,
    fun h ↦ not_isVeryDiscrete_omega1 (isHausdorffConstructible_iff_isVeryDiscrete.mp h)⟩

end ClassificationAndWitnesses

end PaperLib.Order

/-! ### Order-Type Classification Theorems -/

namespace PaperLib.OrderType
open _root_.OrderType PaperLib

section OrderTypeClassification

/-- **Hausdorff's Classification of Countable Scattered Order Types
(`PaperLib.OrderType.IsVeryDiscrete` form)**: an order type `o` is very discrete if and only if
`o.card ≤ ℵ₀` and `o` is scattered. -/
theorem isVeryDiscrete_iff_card_le_aleph0_and_isScattered {o : OrderType.{u}} :
    IsVeryDiscrete o ↔ o.card ≤ Cardinal.aleph0 ∧ IsScattered o := by
  induction o using inductionOn with | H L =>
  rw [← Order.isVeryDiscrete_iff, Order.isVeryDiscrete_iff_countable_and_isScattered,
    ← Cardinal.mk_le_aleph0_iff, card_type, isScattered_type]

/-- **Hausdorff's Classification of Countable Scattered Order Types
(`PaperLib.OrderType.IsHausdorffConstructible` form)**: an order type `o` is
Hausdorff-constructible if and only if `o.card ≤ ℵ₀` and `o` is scattered. -/
theorem isHausdorffConstructible_iff_card_le_aleph0_and_isScattered {o : OrderType.{u}} :
    IsHausdorffConstructible o ↔ o.card ≤ Cardinal.aleph0 ∧ IsScattered o := by
  rw [isHausdorffConstructible_iff_isVeryDiscrete,
    isVeryDiscrete_iff_card_le_aleph0_and_isScattered]

/-- **Hausdorff's Classification Theorem (`List.TFAE` on `OrderType`)**: for any order type `o`,
satisfying `o.card ≤ ℵ₀ ∧ IsScattered o`, being very discrete, and being Hausdorff-constructible
are equivalent. -/
theorem countable_scattered_tfae (o : OrderType.{u}) :
    List.TFAE [o.card ≤ Cardinal.aleph0 ∧ IsScattered o, IsVeryDiscrete o,
      IsHausdorffConstructible o] := by
  refine List.tfae_of_forall (b := IsVeryDiscrete o) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact isVeryDiscrete_iff_card_le_aleph0_and_isScattered.symm
  · rfl
  · exact isHausdorffConstructible_iff_isVeryDiscrete

/-- Countably infinite scattered order types coincide with countably infinite very discrete order
types. -/
theorem card_eq_aleph0_and_isScattered_iff_isVeryDiscrete {o : OrderType.{u}} :
    o.card = Cardinal.aleph0 ∧ IsScattered o ↔ o.card = Cardinal.aleph0 ∧ IsVeryDiscrete o :=
  and_congr_right fun hcard ↦ by
    rw [isVeryDiscrete_iff_card_le_aleph0_and_isScattered]
    exact ⟨fun hs ↦ ⟨hcard.le, hs⟩, And.right⟩

/-- Countably infinite scattered order types coincide with countably infinite
Hausdorff-constructible order types. -/
theorem card_eq_aleph0_and_isScattered_iff_isHausdorffConstructible {o : OrderType.{u}} :
    o.card = Cardinal.aleph0 ∧ IsScattered o ↔
      o.card = Cardinal.aleph0 ∧ IsHausdorffConstructible o := by
  rw [isHausdorffConstructible_iff_isVeryDiscrete,
    card_eq_aleph0_and_isScattered_iff_isVeryDiscrete]

end OrderTypeClassification

end PaperLib.OrderType
