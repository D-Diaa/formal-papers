module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Setoid.Partition
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Partition-Lattice Möbius Function and Naslund's Distinctness Indicator

This module develops the Möbius function $\mu(\pi, \sigma)$ of the finite partition lattice
`Setoid α` ordered by refinement (`⊥` = discrete equality, `⊤` = single-block universal relation),
block-equality and subset-equality indicator functions, the falling-factorial polynomial identity
$\sum_{\pi} \mu(\bot, \pi) X^{|\alpha / \pi|} = \prod_{k=0}^{|\alpha|-1} (X - k)$ over $\mathbb{Z}$,
the closed-form evaluation $\mu(\bot, \top) = (-1)^{|\alpha|-1} (|\alpha|-1)!$, and Naslund's
distinctness indicator
$$I_\alpha(x) = \sum_{\pi \neq \top} \mu(\bot, \pi) \, \delta_\pi(x)$$
together with its three-regime piecewise evaluation and characteristic-sharp diagonal nonvanishing
over fields.

## Main declarations

* `PaperLib.Setoid.instFinite`: finiteness of the partition lattice `Setoid α` on a finite type `α`.
* `PaperLib.Setoid.allSetoids`: the `Finset` of all equivalence relations on a finite type `α`,
  avoiding `Fintype` and `DecidableEq` hypotheses on `Setoid α`.
* `PaperLib.Setoid.moebius`: the Möbius function $\mu(\pi, \sigma)$ of the refinement order on
  `Setoid α`.
* `PaperLib.Setoid.sum_moebius_Icc`, `PaperLib.Setoid.sum_moebius_Icc_right`,
  `PaperLib.Setoid.moebius_inversion_le`, `PaperLib.Setoid.moebius_inversion_ge`: left and right
  interval orthogonality and Möbius inversion on `Setoid α`.
* `PaperLib.Setoid.le_ker_iff`, `PaperLib.Setoid.top_le_ker_iff`, `PaperLib.Setoid.blockDelta`,
  `PaperLib.Setoid.subsetDelta`: refinement characterizations of `Setoid.ker`, block-equality
  indicator $\delta_\pi(x)$, and subset-equality indicator $\delta_P(x)$, together with
  single-block factorization `PaperLib.Setoid.blockDelta_eq_subsetDelta_mul_of_mem_classes`.
* `PaperLib.Setoid.sum_moebius_bot_mul_X_pow`: the polynomial identity
  $\sum_{\pi} \mu(\bot, \pi) X^{|\alpha / \pi|} = \prod_{k < |\alpha|} (X - k)$ in $\mathbb{Z}[X]$.
* `PaperLib.Setoid.moebius_bot_top`: closed form $\mu(\bot, \top) = (-1)^{|\alpha|-1} (|\alpha|-1)!$
  for nonempty finite $\alpha$.
* `PaperLib.Setoid.distinctnessIndicator`, `PaperLib.Setoid.distinctnessIndicator_eq`,
  `PaperLib.Setoid.distinctnessIndicator_const_ne_zero`,
  `PaperLib.Setoid.distinctnessIndicator_const_ne_zero_of_lt_char`: Naslund's distinctness
  indicator, its piecewise formula for $|\alpha| \ge 2$, and diagonal nonvanishing over fields.
-/

public section

namespace PaperLib.Setoid

open _root_.Setoid

/-! ### Finiteness of `Setoid α` and `allSetoids α` -/

section FiniteSetoid

/-- The lattice `Setoid α` of equivalence relations on a finite type `α` is finite, as coercion to
`α → α → Prop` embeds `Setoid α` injectively. -/
scoped instance instFinite {α : Type*} [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun π : Setoid α ↦ ⇑π) fun _ _ ↦ eq_iff_rel_eq.mpr

/-- The finite set of all equivalence relations on a finite type `α`, packaged without requiring
`Fintype (Setoid α)` or `DecidableEq (Setoid α)` in caller signatures. -/
noncomputable def allSetoids (α : Type*) [Finite α] : Finset (Setoid α) :=
  @Finset.univ (Setoid α) (Fintype.ofFinite (Setoid α))

/-- Every equivalence relation on `α` belongs to `Setoid.allSetoids α`. -/
@[simp, grind ←]
theorem mem_allSetoids {α : Type*} [Finite α] (π : Setoid α) : π ∈ allSetoids α :=
  @Finset.mem_univ (Setoid α) (Fintype.ofFinite (Setoid α)) π

/-- Coercing `Setoid.allSetoids α` to `Set (Setoid α)` recovers `Set.univ`. -/
@[simp, grind =]
theorem coe_allSetoids (α : Type*) [Finite α] :
    (allSetoids α : Set (Setoid α)) = Set.univ := by
  ext π
  simp

/-- `Setoid.allSetoids α` is always nonempty since it contains `⊥`. -/
@[simp]
theorem allSetoids_nonempty (α : Type*) [Finite α] : (allSetoids α).Nonempty :=
  ⟨⊥, mem_allSetoids ⊥⟩

/-- The cardinality of `Setoid.allSetoids α` equals `Nat.card (Setoid α)`. -/
theorem card_allSetoids (α : Type*) [Finite α] :
    (allSetoids α).card = Nat.card (Setoid α) := by
  unfold allSetoids
  exact (@Finset.card_univ (Setoid α) (Fintype.ofFinite (Setoid α))).trans
    (@Nat.card_eq_fintype_card (Setoid α) (Fintype.ofFinite (Setoid α))).symm

/-- On a nontrivial type, the discrete setoid `⊥` and the indiscrete setoid `⊤` are distinct. -/
theorem bot_ne_top_of_nontrivial {α : Type*} [Nontrivial α] : (⊥ : Setoid α) ≠ ⊤ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  intro h
  have hrel : (⊥ : Setoid α) a b := by
    rw [h]
    trivial
  exact hab hrel

/-- On a nonempty type `α`, a quotient `Quotient π` has cardinality `1` if and only if `π = ⊤`. -/
theorem natCard_quotient_eq_one_iff {α : Type*} [hα : Nonempty α] {π : Setoid α} :
    Nat.card (Quotient π) = 1 ↔ π = ⊤ := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨fun ⟨hsub, _⟩ ↦ Quotient.subsingleton_iff.mp hsub, fun hπ ↦ ?_⟩
  subst hπ
  obtain ⟨a⟩ := hα
  exact ⟨Quotient.subsingleton_iff.mpr rfl, ⟨⟦a⟧⟩⟩

/-- The quotient by the discrete setoid `⊥` has the same `Nat.card` as `α`. -/
@[simp]
theorem natCard_quotient_bot (α : Type*) :
    Nat.card (Quotient (⊥ : Setoid α)) = Nat.card α :=
  Nat.card_congr (Setoid.quotientBotEquiv (α := α))

end FiniteSetoid

/-! ### Partition-lattice Möbius function and Möbius inversion -/

section Moebius

variable {α : Type*} [Finite α]

/-- Closed refinement interval $[\pi, \sigma]$ in `Setoid α` as a `Finset`. -/
noncomputable def intervalFinset (π σ : Setoid α) : Finset (Setoid α) :=
  by classical exact (allSetoids α).filter fun τ ↦ π ≤ τ ∧ τ ≤ σ

@[simp, grind =]
theorem mem_intervalFinset {π σ τ : Setoid α} :
    τ ∈ intervalFinset π σ ↔ π ≤ τ ∧ τ ≤ σ := by
  unfold intervalFinset
  classical
  simp

/-- The Möbius function $\mu(\pi, \sigma)$ of the partition lattice `Setoid α` ordered by
refinement, defined by well-founded recursion on the cardinality of the closed interval
$[\pi, \sigma]$. -/
noncomputable def moebius (π : Setoid α) : Setoid α → ℤ
  | σ => by
    classical
    exact if ¬ π ≤ σ then 0
      else if π = σ then 1
      else - ∑ τ ∈ ((allSetoids α).filter fun τ ↦ π ≤ τ ∧ τ < σ).attach,
        have : (intervalFinset π τ.1).card < (intervalFinset π σ).card := by
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun ρ hρ ↦ ?_, fun hEq ↦ ?_⟩
          · rw [mem_intervalFinset] at hρ ⊢
            exact ⟨hρ.1, hρ.2.trans (Finset.mem_filter.mp τ.2).2.2.le⟩
          · have hσ : σ ∈ intervalFinset π σ := by
              rw [mem_intervalFinset]
              exact ⟨(Finset.mem_filter.mp τ.2).2.1.trans (Finset.mem_filter.mp τ.2).2.2.le,
                le_rfl⟩
            rw [← hEq, mem_intervalFinset] at hσ
            exact (Finset.mem_filter.mp τ.2).2.2.not_ge hσ.2
        moebius π τ.1
termination_by σ => (intervalFinset π σ).card

/-- Recursive unfolding formula for `Setoid.moebius`. -/
theorem moebius_def (π σ : Setoid α) :
    moebius π σ = by
      classical
      exact if ¬ π ≤ σ then 0
        else if π = σ then 1
        else - ∑ τ ∈ (allSetoids α).filter (fun τ ↦ π ≤ τ ∧ τ < σ), moebius π τ := by
  classical
  conv_lhs => unfold moebius
  dsimp only
  split_ifs
  · rfl
  · exact congr_arg Neg.neg
      (Finset.sum_attach ((allSetoids α).filter fun τ ↦ π ≤ τ ∧ τ < σ) (moebius π))
  · rfl

/-- `Setoid.moebius π σ` vanishes whenever `π` does not refine `σ`. -/
theorem moebius_of_not_le {π σ : Setoid α} (h : ¬ π ≤ σ) : moebius π σ = 0 := by
  classical
  rw [moebius_def, ite_eq_left h]

/-- `Setoid.moebius` equals `1` on the diagonal. -/
@[simp, grind =]
theorem moebius_self (π : Setoid α) : moebius π π = 1 := by
  classical
  rw [moebius_def, ite_eq_right (not_not.mpr le_rfl), ite_eq_left rfl]

/-- For `π < σ`, `Setoid.moebius π σ` is minus the sum of `Setoid.moebius π τ` over the half-open
interval `π ≤ τ < σ`. -/
theorem moebius_of_lt {π σ : Setoid α} (h : π < σ) :
    moebius π σ =
      - ∑ τ ∈ (by classical exact (allSetoids α).filter fun τ ↦ π ≤ τ ∧ τ < σ), moebius π τ := by
  classical
  rw [moebius_def, ite_eq_right (not_not.mpr h.le), ite_eq_right h.ne]

/-- Left interval orthogonality (Möbius recursion identity) on `Setoid α`: for `π ≤ σ`, summing
`moebius π τ` over `π ≤ τ ≤ σ` yields `1` if `π = σ` and `0` otherwise. -/
theorem sum_moebius_Icc {π σ : Setoid α} (h : π ≤ σ) :
    ∑ τ ∈ (by classical exact (allSetoids α).filter fun τ ↦ π ≤ τ ∧ τ ≤ σ), moebius π τ =
      by classical exact if π = σ then 1 else 0 := by
  classical
  by_cases hEq : π = σ
  · subst hEq
    have hsingleton :
        ((allSetoids α).filter fun τ ↦ π ≤ τ ∧ τ ≤ π) = {π} := by
      ext τ
      simp only [Finset.mem_filter, mem_allSetoids, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun hτ ↦ hτ ▸ ⟨le_rfl, le_rfl⟩⟩
    rw [hsingleton, Finset.sum_singleton, moebius_self, ite_eq_left rfl]
  · have hlt : π < σ := lt_of_le_of_ne h hEq
    have hinsert :
        ((allSetoids α).filter fun τ ↦ π ≤ τ ∧ τ ≤ σ) =
          insert σ ((allSetoids α).filter fun τ ↦ π ≤ τ ∧ τ < σ) := by
      ext τ
      simp only [Finset.mem_filter, mem_allSetoids, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h₁, h₂⟩
        rcases eq_or_lt_of_le h₂ with rfl | hlt'
        · exact Or.inl rfl
        · exact Or.inr ⟨h₁, hlt'⟩
      · rintro (rfl | ⟨h₁, h₂⟩)
        · exact ⟨h, le_rfl⟩
        · exact ⟨h₁, h₂.le⟩
    have hnotmem : σ ∉ (allSetoids α).filter fun τ ↦ π ≤ τ ∧ τ < σ := by
      simp
    rw [hinsert, Finset.sum_insert hnotmem, moebius_of_lt hlt, neg_add_cancel, ite_eq_right hEq]

private lemma sum_filter_rel_swap {β M : Type*} [AddCommMonoid M] (s : Finset β)
    (r : β → β → Prop) (htrans : ∀ ⦃x y z : β⦄, r x y → r y z → r x z) (b : β)
    (F : β → β → M) :
    (∑ y ∈ (by classical exact s.filter (fun y ↦ r y b)),
        ∑ x ∈ (by classical exact s.filter (fun x ↦ r x y)), F x y) =
      ∑ x ∈ (by classical exact s.filter (fun x ↦ r x b)),
        ∑ y ∈ (by classical exact s.filter (fun y ↦ r x y ∧ r y b)), F x y := by
  classical
  have hite : ∀ (P : Prop) [Decidable P] (g : β → M),
      (if P then ∑ x ∈ s, g x else 0) = ∑ x ∈ s, if P then g x else 0 := by
    intro P _ g
    split_ifs <;> simp
  simp_rw [Finset.sum_filter, hite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : r x y <;> by_cases hyb : r y b <;> by_cases hxb : r x b
  · simp [hxy, hyb, hxb]
  · exact absurd (htrans hxy hyb) hxb
  · simp [hyb, hxb]
  · simp [hyb, hxb]
  · simp [hxy, hyb, hxb]
  · simp [hxy, hyb, hxb]
  · simp [hyb, hxb]
  · simp [hyb, hxb]

/-- Right interval orthogonality on `Setoid α`: for `π ≤ σ`, summing `moebius τ σ` over
`π ≤ τ ≤ σ` yields `1` if `π = σ` and `0` otherwise. -/
theorem sum_moebius_Icc_right {π σ : Setoid α} (h : π ≤ σ) :
    ∑ τ ∈ (by classical exact (allSetoids α).filter fun τ ↦ π ≤ τ ∧ τ ≤ σ), moebius τ σ =
      by classical exact if π = σ then 1 else 0 := by
  classical
  generalize hn : ((allSetoids α).filter fun τ ↦ π ≤ τ ∧ τ ≤ σ).card = n
  induction n using Nat.strong_induction_on generalizing π σ with
  | _ n ih =>
    by_cases hEq : π = σ
    · subst hEq
      have hsingleton :
          ((allSetoids α).filter fun τ ↦ π ≤ τ ∧ τ ≤ π) = {π} := by
        ext τ
        simp only [Finset.mem_filter, mem_allSetoids, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun hτ ↦ hτ ▸ ⟨le_rfl, le_rfl⟩⟩
      rw [hsingleton, Finset.sum_singleton, moebius_self, ite_eq_left rfl]
    · have hlt : π < σ := lt_of_le_of_ne h hEq
      let sπ := (allSetoids α).filter (π ≤ ·)
      have hfilter_eq :
          ∀ a b : Setoid α, π ≤ a →
            (sπ.filter fun τ ↦ a ≤ τ ∧ τ ≤ b) =
              (allSetoids α).filter fun τ ↦ a ≤ τ ∧ τ ≤ b := by
        intro a b hπa
        ext τ
        simp only [sπ, Finset.mem_filter, mem_allSetoids, true_and]
        exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hπa.trans h'.1, h'⟩⟩
      have hdouble :
          (∑ ρ ∈ sπ.filter (· ≤ σ),
              ∑ τ ∈ sπ.filter (fun τ ↦ ρ ≤ τ ∧ τ ≤ σ), moebius ρ τ) = 1 := by
        have hcongr :
            ∀ ρ ∈ sπ.filter (· ≤ σ),
              (∑ τ ∈ sπ.filter (fun τ ↦ ρ ≤ τ ∧ τ ≤ σ), moebius ρ τ) =
                if ρ = σ then 1 else 0 := by
          intro ρ hρ
          have hρ' := Finset.mem_filter.mp hρ
          have hπρ : π ≤ ρ := (Finset.mem_filter.mp hρ'.1).2
          rw [hfilter_eq ρ σ hπρ]
          exact sum_moebius_Icc hρ'.2
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
        have hσ : σ ∈ sπ.filter (· ≤ σ) := by
          simp [sπ, h]
        rw [ite_eq_left hσ]
      have hswap' :
          (∑ ρ ∈ sπ.filter (· ≤ σ),
              ∑ τ ∈ sπ.filter (fun τ ↦ ρ ≤ τ ∧ τ ≤ σ), moebius ρ τ) =
            ∑ τ ∈ (allSetoids α).filter (fun τ ↦ π ≤ τ ∧ τ ≤ σ),
              ∑ ρ ∈ (allSetoids α).filter (fun ρ ↦ π ≤ ρ ∧ ρ ≤ τ), moebius ρ τ := by
        have hswap₂ :=
          sum_filter_rel_swap sπ (· ≤ ·) (fun _ _ _ h₁ h₂ ↦ h₁.trans h₂) σ
            (fun ρ τ ↦ moebius ρ τ)
        symm
        calc
          (∑ τ ∈ (allSetoids α).filter (fun τ ↦ π ≤ τ ∧ τ ≤ σ),
              ∑ ρ ∈ (allSetoids α).filter (fun ρ ↦ π ≤ ρ ∧ ρ ≤ τ), moebius ρ τ) =
              ∑ τ ∈ sπ.filter (· ≤ σ), ∑ ρ ∈ sπ.filter (· ≤ τ), moebius ρ τ := by
            have hdom :
                ((allSetoids α).filter fun τ ↦ π ≤ τ ∧ τ ≤ σ) = sπ.filter (· ≤ σ) := by
              ext τ
              simp [sπ]
            rw [hdom]
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            have hdom₂ :
                ((allSetoids α).filter fun ρ ↦ π ≤ ρ ∧ ρ ≤ τ) = sπ.filter (· ≤ τ) := by
              ext ρ
              simp [sπ]
            rw [hdom₂]
          _ = ∑ ρ ∈ sπ.filter (· ≤ σ),
              ∑ τ ∈ sπ.filter (fun τ ↦ ρ ≤ τ ∧ τ ≤ σ), moebius ρ τ := hswap₂
      rw [hswap'] at hdouble
      have hinsert :
          ((allSetoids α).filter fun τ ↦ π ≤ τ ∧ τ ≤ σ) =
            insert σ ((allSetoids α).filter fun τ ↦ π ≤ τ ∧ τ < σ) := by
        ext τ
        simp only [Finset.mem_filter, mem_allSetoids, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h₁, h₂⟩
          rcases eq_or_lt_of_le h₂ with rfl | hlt'
          · exact Or.inl rfl
          · exact Or.inr ⟨h₁, hlt'⟩
        · rintro (rfl | ⟨h₁, h₂⟩)
          · exact ⟨h, le_rfl⟩
          · exact ⟨h₁, h₂.le⟩
      have hnotmem : σ ∉ (allSetoids α).filter fun τ ↦ π ≤ τ ∧ τ < σ := by simp
      rw [hinsert, Finset.sum_insert hnotmem] at hdouble
      have hrest :
          (∑ τ ∈ (allSetoids α).filter (fun τ ↦ π ≤ τ ∧ τ < σ),
            ∑ ρ ∈ (allSetoids α).filter (fun ρ ↦ π ≤ ρ ∧ ρ ≤ τ), moebius ρ τ) = 1 := by
        have hcongr :
            ∀ τ ∈ (allSetoids α).filter (fun τ ↦ π ≤ τ ∧ τ < σ),
              (∑ ρ ∈ (allSetoids α).filter (fun ρ ↦ π ≤ ρ ∧ ρ ≤ τ), moebius ρ τ) =
                if π = τ then 1 else 0 := by
          intro τ hτ
          have hτ' := (Finset.mem_filter.mp hτ).2
          have hcard :
              ((allSetoids α).filter fun ρ ↦ π ≤ ρ ∧ ρ ≤ τ).card < n := by
            rw [← hn]
            apply Finset.card_lt_card
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun ρ hρ ↦ ?_, fun hEq' ↦ ?_⟩
            · simp only [Finset.mem_filter, mem_allSetoids, true_and] at hρ ⊢
              exact ⟨hρ.1, hρ.2.trans hτ'.2.le⟩
            · have hσ : σ ∈ (allSetoids α).filter fun ρ ↦ π ≤ ρ ∧ ρ ≤ σ := by
                simp [h]
              rw [← hEq'] at hσ
              exact hτ'.2.not_ge (Finset.mem_filter.mp hσ).2.2
          exact ih _ hcard hτ'.1 rfl
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq]
        have hπ : π ∈ (allSetoids α).filter fun τ ↦ π ≤ τ ∧ τ < σ := by
          simp [hlt]
        rw [ite_eq_left hπ]
      rw [hrest] at hdouble
      rw [ite_eq_right hEq]
      lia

/-- Downward Möbius inversion on `Setoid α`: for functions `f, g : Setoid α → M` into an additive
commutative group `M`, `g σ = ∑_{π ≤ σ} f π` for all `σ` if and only if
`f σ = ∑_{π ≤ σ} moebius π σ • g π` for all `σ`. -/
theorem moebius_inversion_le {M : Type*} [AddCommGroup M] (f g : Setoid α → M) :
    (∀ σ : Setoid α,
        g σ = ∑ π ∈ (by classical exact (allSetoids α).filter (· ≤ σ)), f π) ↔
      (∀ σ : Setoid α,
        f σ = ∑ π ∈ (by classical exact (allSetoids α).filter (· ≤ σ)), moebius π σ • g π) := by
  classical
  constructor
  · intro hg σ
    simp_rw [hg, Finset.smul_sum]
    rw [sum_filter_rel_swap (allSetoids α) (· ≤ ·) (fun _ _ _ h₁ h₂ ↦ h₁.trans h₂) σ
      (fun ρ π ↦ moebius π σ • f ρ)]
    have hcongr :
        ∀ ρ ∈ (allSetoids α).filter (· ≤ σ),
          (∑ π ∈ (allSetoids α).filter (fun π ↦ ρ ≤ π ∧ π ≤ σ), moebius π σ • f ρ) =
            if ρ = σ then f ρ else 0 := by
      intro ρ hρ
      rw [← Finset.sum_smul, sum_moebius_Icc_right (Finset.mem_filter.mp hρ).2]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    simp
  · intro hf σ
    simp_rw [hf]
    rw [sum_filter_rel_swap (allSetoids α) (· ≤ ·) (fun _ _ _ h₁ h₂ ↦ h₁.trans h₂) σ
      (fun ρ π ↦ moebius ρ π • g ρ)]
    have hcongr :
        ∀ ρ ∈ (allSetoids α).filter (· ≤ σ),
          (∑ π ∈ (allSetoids α).filter (fun π ↦ ρ ≤ π ∧ π ≤ σ), moebius ρ π • g ρ) =
            if ρ = σ then g ρ else 0 := by
      intro ρ hρ
      rw [← Finset.sum_smul, sum_moebius_Icc (Finset.mem_filter.mp hρ).2]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    simp

/-- Upward Möbius inversion on `Setoid α`: for functions `f, g : Setoid α → M` into an additive
commutative group `M`, `g π = ∑_{σ ≥ π} f σ` for all `π` if and only if
`f π = ∑_{σ ≥ π} moebius π σ • g σ` for all `π`. -/
theorem moebius_inversion_ge {M : Type*} [AddCommGroup M] (f g : Setoid α → M) :
    (∀ π : Setoid α,
        g π = ∑ σ ∈ (by classical exact (allSetoids α).filter (π ≤ ·)), f σ) ↔
      (∀ π : Setoid α,
        f π = ∑ σ ∈ (by classical exact (allSetoids α).filter (π ≤ ·)), moebius π σ • g σ) := by
  classical
  have hcomm :
      ∀ π τ : Setoid α,
        ((allSetoids α).filter fun σ ↦ σ ≤ τ ∧ π ≤ σ) =
          (allSetoids α).filter fun σ ↦ π ≤ σ ∧ σ ≤ τ := by
    intro π τ
    exact Finset.filter_congr fun _ _ ↦ and_comm
  constructor
  · intro hg π
    simp_rw [hg, Finset.smul_sum]
    rw [sum_filter_rel_swap (allSetoids α) (fun x y ↦ y ≤ x)
      (fun _ _ _ h₁ h₂ ↦ h₂.trans h₁) π (fun τ σ ↦ moebius π σ • f τ)]
    have hcongr :
        ∀ τ ∈ (allSetoids α).filter (π ≤ ·),
          (∑ σ ∈ (allSetoids α).filter (fun σ ↦ σ ≤ τ ∧ π ≤ σ), moebius π σ • f τ) =
            if π = τ then f τ else 0 := by
      intro τ hτ
      rw [hcomm π τ, ← Finset.sum_smul, sum_moebius_Icc (Finset.mem_filter.mp hτ).2]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq]
    simp
  · intro hf π
    simp_rw [hf]
    rw [sum_filter_rel_swap (allSetoids α) (fun x y ↦ y ≤ x)
      (fun _ _ _ h₁ h₂ ↦ h₂.trans h₁) π (fun τ σ ↦ moebius σ τ • g τ)]
    have hcongr :
        ∀ τ ∈ (allSetoids α).filter (π ≤ ·),
          (∑ σ ∈ (allSetoids α).filter (fun σ ↦ σ ≤ τ ∧ π ≤ σ), moebius σ τ • g τ) =
            if π = τ then g τ else 0 := by
      intro τ hτ
      rw [hcomm π τ, ← Finset.sum_smul, sum_moebius_Icc_right (Finset.mem_filter.mp hτ).2]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq]
    simp

end Moebius

/-! ### Block-equality indicator `blockDelta` and subset-equality indicator `subsetDelta` -/

section Indicators

/-- A setoid `π` refines `Setoid.ker x` if and only if `x` is constant on every equivalence class
of `π`. -/
theorem le_ker_iff {α β : Type*} {π : Setoid α} {x : α → β} :
    π ≤ Setoid.ker x ↔ ∀ i j, π i j → x i = x j :=
  Iff.rfl

/-- The indiscrete setoid `⊤` refines `Setoid.ker x` if and only if all coordinates of `x` are
equal. -/
theorem top_le_ker_iff {α β : Type*} {x : α → β} :
    (⊤ : Setoid α) ≤ Setoid.ker x ↔ ∀ i j : α, x i = x j :=
  ⟨fun h _ _ ↦ h trivial, fun h i j _ ↦ h i j⟩

/-- Block-equality indicator $\delta_\pi(x) \in R$, equal to `1` if `x` is constant on every block
of `π` (`π ≤ Setoid.ker x`) and `0` otherwise. -/
noncomputable def blockDelta (R : Type*) [Zero R] [One R] {α β : Type*} (π : Setoid α)
    (x : α → β) : R :=
  by classical exact if π ≤ Setoid.ker x then 1 else 0

/-- Definitional unfolding of `Setoid.blockDelta`. -/
theorem blockDelta_def (R : Type*) [Zero R] [One R] {α β : Type*} (π : Setoid α) (x : α → β) :
    blockDelta R π x = by classical exact if π ≤ Setoid.ker x then 1 else 0 := by
  rfl

/-- `Setoid.blockDelta R π x = 1` when `π ≤ Setoid.ker x`. -/
theorem blockDelta_of_le_ker {R : Type*} [Zero R] [One R] {α β : Type*} {π : Setoid α}
    {x : α → β} (h : π ≤ Setoid.ker x) : blockDelta R π x = 1 := by
  classical
  rw [blockDelta_def, ite_eq_left h]

/-- `Setoid.blockDelta R π x = 0` when `¬ π ≤ Setoid.ker x`. -/
theorem blockDelta_of_not_le_ker {R : Type*} [Zero R] [One R] {α β : Type*} {π : Setoid α}
    {x : α → β} (h : ¬ π ≤ Setoid.ker x) : blockDelta R π x = 0 := by
  classical
  rw [blockDelta_def, ite_eq_right h]

/-- At the discrete partition `⊥`, `Setoid.blockDelta` is identically `1`. -/
@[simp, grind =]
theorem blockDelta_bot (R : Type*) [Zero R] [One R] {α β : Type*} (x : α → β) :
    blockDelta R (⊥ : Setoid α) x = 1 :=
  blockDelta_of_le_ker bot_le

/-- At the single-block partition `⊤`, `Setoid.blockDelta` evaluates to `1` on every constant
tuple. -/
@[simp]
theorem blockDelta_top_const (R : Type*) [Zero R] [One R] {α β : Type*} (b : β) :
    blockDelta R (⊤ : Setoid α) (fun _ : α ↦ b) = 1 :=
  blockDelta_of_le_ker (top_le_ker_iff.mpr fun _ _ ↦ rfl)

/-- At `⊤`, `Setoid.blockDelta R ⊤ x = 1` whenever all coordinates of `x` are equal. -/
theorem blockDelta_top_of_forall_eq {R : Type*} [Zero R] [One R] {α β : Type*} {x : α → β}
    (h : ∀ i j : α, x i = x j) : blockDelta R (⊤ : Setoid α) x = 1 :=
  blockDelta_of_le_ker (top_le_ker_iff.mpr h)

/-- At `⊤`, `Setoid.blockDelta R ⊤ x = 0` whenever `x` takes two distinct values. -/
theorem blockDelta_top_of_exists_ne {R : Type*} [Zero R] [One R] {α β : Type*} {x : α → β}
    (h : ∃ i j : α, x i ≠ x j) : blockDelta R (⊤ : Setoid α) x = 0 := by
  refine blockDelta_of_not_le_ker ?_
  rw [top_le_ker_iff]
  push Not
  exact h

/-- Casting `Setoid.blockDelta ℤ π x` into an `AddGroupWithOne` `R` yields `blockDelta R π x`. -/
@[simp, norm_cast]
theorem intCast_blockDelta (R : Type*) [AddGroupWithOne R] {α β : Type*} (π : Setoid α)
    (x : α → β) : ((blockDelta ℤ π x : ℤ) : R) = blockDelta R π x := by
  classical
  rw [blockDelta_def, blockDelta_def]
  split_ifs <;> simp

/-- Subset-equality indicator $\delta_P(x) \in R$, equal to `1` if all coordinates of `x` indexed
by `P` are equal and `0` otherwise. -/
noncomputable def subsetDelta (R : Type*) [Zero R] [One R] {α β : Type*} (P : Set α)
    (x : α → β) : R :=
  by classical exact if ∀ i ∈ P, ∀ j ∈ P, x i = x j then 1 else 0

/-- Definitional unfolding of `Setoid.subsetDelta`. -/
theorem subsetDelta_def (R : Type*) [Zero R] [One R] {α β : Type*} (P : Set α) (x : α → β) :
    subsetDelta R P x = by classical exact if ∀ i ∈ P, ∀ j ∈ P, x i = x j then 1 else 0 := by
  rfl

/-- `Setoid.subsetDelta R P x = 1` when `x` is constant on `P`. -/
theorem subsetDelta_of_forall_eq {R : Type*} [Zero R] [One R] {α β : Type*} {P : Set α}
    {x : α → β} (h : ∀ i ∈ P, ∀ j ∈ P, x i = x j) : subsetDelta R P x = 1 := by
  classical
  rw [subsetDelta_def, ite_eq_left h]

/-- `Setoid.subsetDelta R P x = 0` when `x` takes two distinct values on `P`. -/
theorem subsetDelta_of_exists_ne {R : Type*} [Zero R] [One R] {α β : Type*} {P : Set α}
    {x : α → β} (h : ∃ i ∈ P, ∃ j ∈ P, x i ≠ x j) : subsetDelta R P x = 0 := by
  classical
  have hnot : ¬ ∀ i ∈ P, ∀ j ∈ P, x i = x j := by
    push Not
    exact h
  rw [subsetDelta_def, ite_eq_right hnot]

/-- `Setoid.subsetDelta` depends only on the restriction of `x` to `P`. -/
theorem subsetDelta_congr {R : Type*} [Zero R] [One R] {α β : Type*} {P : Set α} {x y : α → β}
    (h : ∀ i ∈ P, x i = y i) : subsetDelta R P x = subsetDelta R P y := by
  classical
  rw [subsetDelta_def, subsetDelta_def]
  congr 1
  exact propext ⟨fun hx i hi j hj ↦ (h i hi).symm.trans ((hx i hi j hj).trans (h j hj)),
    fun hy i hi j hj ↦ (h i hi).trans ((hy i hi j hj).trans (h j hj).symm)⟩

/-- `Setoid.subsetDelta R P x` equals `blockDelta R ⊤` applied to the restriction `u : P ↦ x u.1`.
-/
theorem subsetDelta_eq_blockDelta_top_subtype (R : Type*) [Zero R] [One R] {α β : Type*}
    (P : Set α) (x : α → β) :
    subsetDelta R P x = blockDelta R (⊤ : Setoid P) (fun u : P ↦ x u.1) := by
  classical
  rw [subsetDelta_def, blockDelta_def, top_le_ker_iff]
  congr 1
  exact propext ⟨fun h ⟨i, hi⟩ ⟨j, hj⟩ ↦ h i hi j hj, fun h i hi j hj ↦ h ⟨i, hi⟩ ⟨j, hj⟩⟩

@[simp, grind =]
theorem subsetDelta_empty (R : Type*) [Zero R] [One R] {α β : Type*} (x : α → β) :
    subsetDelta R (∅ : Set α) x = 1 :=
  subsetDelta_of_forall_eq (by simp)

@[simp, grind =]
theorem subsetDelta_singleton (R : Type*) [Zero R] [One R] {α β : Type*} (a : α) (x : α → β) :
    subsetDelta R ({a} : Set α) x = 1 :=
  subsetDelta_of_forall_eq (by simp)

@[simp]
theorem subsetDelta_const (R : Type*) [Zero R] [One R] {α β : Type*} (P : Set α) (b : β) :
    subsetDelta R P (fun _ : α ↦ b) = 1 :=
  subsetDelta_of_forall_eq fun _ _ _ _ ↦ rfl

/-- `Setoid.blockDelta` is idempotent in any `MulZeroOneClass`. -/
@[simp]
theorem blockDelta_mul_self {R : Type*} [MulZeroOneClass R] {α β : Type*} (π : Setoid α)
    (x : α → β) : blockDelta R π x * blockDelta R π x = blockDelta R π x := by
  classical
  rw [blockDelta_def]
  split_ifs <;> simp

/-- `Setoid.subsetDelta` is idempotent in any `MulZeroOneClass`. -/
@[simp]
theorem subsetDelta_mul_self {R : Type*} [MulZeroOneClass R] {α β : Type*} (P : Set α)
    (x : α → β) : subsetDelta R P x * subsetDelta R P x = subsetDelta R P x := by
  classical
  rw [subsetDelta_def]
  split_ifs <;> simp

/-- Single-block factorization of `Setoid.blockDelta`: for any equivalence class `P ∈ π.classes`,
$\delta_\pi(x)$ factors as $\delta_P(x)$ times $\delta_{\pi|_{P^c}}(x|_{P^c})$. -/
theorem blockDelta_eq_subsetDelta_mul_of_mem_classes {R : Type*} [MulZeroOneClass R]
    {α β : Type*} {π : Setoid α} {P : Set α} (hP : P ∈ π.classes) (x : α → β) :
    blockDelta R π x =
      subsetDelta R P x *
        blockDelta R (π.comap ((↑) : (Pᶜ : Set α) → α)) (fun u : (Pᶜ : Set α) ↦ x u.1) := by
  classical
  obtain ⟨a, rfl⟩ := hP
  have hsplit :
      π ≤ Setoid.ker x ↔
        (∀ i ∈ ({z : α | π z a} : Set α), ∀ j ∈ ({z : α | π z a} : Set α), x i = x j) ∧
          π.comap ((↑) : (({z : α | π z a} : Set α)ᶜ : Set α) → α) ≤
            Setoid.ker (fun u : (({z : α | π z a} : Set α)ᶜ : Set α) ↦ x u.1) := by
    rw [le_ker_iff, le_ker_iff]
    constructor
    · intro h
      refine ⟨fun i hi j hj ↦ h i j (π.trans' hi (π.symm' hj)), fun u v huv ↦ h u.1 v.1 huv⟩
    · rintro ⟨hcls, hcompl⟩ i j hij
      by_cases hia : π i a
      · exact hcls i hia j (π.trans' (π.symm' hij) hia)
      · have hja : ¬ π j a := fun hja ↦ hia (π.trans' hij hja)
        exact hcompl ⟨i, hia⟩ ⟨j, hja⟩ hij
  rw [blockDelta_def, subsetDelta_def, blockDelta_def, hsplit]
  by_cases h₁ : ∀ i ∈ ({z : α | π z a} : Set α), ∀ j ∈ ({z : α | π z a} : Set α), x i = x j
  · by_cases h₂ : π.comap ((↑) : (({z : α | π z a} : Set α)ᶜ : Set α) → α) ≤
        Setoid.ker (fun u : (({z : α | π z a} : Set α)ᶜ : Set α) ↦ x u.1)
    · rw [ite_eq_left ⟨h₁, h₂⟩, ite_eq_left h₁, ite_eq_left h₂, mul_one]
    · rw [ite_eq_right (fun h ↦ h₂ h.2), ite_eq_left h₁, ite_eq_right h₂, mul_zero]
  · rw [ite_eq_right (fun h ↦ h₁ h.1), ite_eq_right h₁, zero_mul]

end Indicators

/-! ### Falling-factorial polynomial identity and evaluation of `moebius ⊥ ⊤` -/

section FallingFactorial

/-- Pointwise Möbius inversion identity at `(⊥, Setoid.ker x)`: summing
`moebius ⊥ π * blockDelta R π x` over all partitions `π` detects injectivity of `x`. -/
theorem sum_moebius_bot_mul_blockDelta (R : Type*) [Ring R] {α : Type*} [Finite α] {β : Type*}
    (x : α → β) :
    ∑ π ∈ allSetoids α, (moebius ⊥ π : R) * blockDelta R π x =
      by classical exact if Function.Injective x then 1 else 0 := by
  classical
  have hterm :
      ∀ π : Setoid α,
        (moebius ⊥ π : R) * blockDelta R π x =
          if ⊥ ≤ π ∧ π ≤ Setoid.ker x then (moebius ⊥ π : R) else 0 := by
    intro π
    rw [blockDelta_def]
    simp only [bot_le, true_and]
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_filter, ← Int.cast_sum, sum_moebius_Icc (bot_le (a := Setoid.ker x))]
  have hinj : ((⊥ : Setoid α) = Setoid.ker x) ↔ Function.Injective x := by
    rw [eq_comm, Setoid.ker_eq_bot_iff]
  by_cases hx : Function.Injective x
  · rw [ite_eq_left (hinj.mpr hx), ite_eq_left hx, Int.cast_one]
  · rw [ite_eq_right (mt hinj.mp hx), ite_eq_right hx, Int.cast_zero]

private lemma intCast_descFactorial_eq_prod (m n : ℕ) :
    (m.descFactorial n : ℤ) = ∏ k ∈ Finset.range n, ((m : ℤ) - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hnm : n ≤ m
    · rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih, Nat.cast_mul, Nat.cast_sub hnm,
        mul_comm]
    · have hlt : m < n + 1 := by lia
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero]
      exact (Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _)).symm

/-- Counting identity over `α → Fin m`: summing `moebius ⊥ π * m ^ |α / π|` over all setoids `π`
on a finite type `α` yields the falling factorial $\prod_{k < |\alpha|} (m - k)$ in `ℤ`. -/
theorem sum_moebius_bot_mul_pow_natCard_quotient {α : Type*} [Fintype α] (m : ℕ) :
    ∑ π ∈ allSetoids α, moebius ⊥ π * (m : ℤ) ^ Nat.card (Quotient π) =
      ∏ k ∈ Finset.range (Fintype.card α), ((m : ℤ) - k) := by
  classical
  have hlhs :
      ∑ π ∈ allSetoids α, moebius ⊥ π * (m : ℤ) ^ Nat.card (Quotient π) =
        ∑ x : α → Fin m, ∑ π ∈ allSetoids α, moebius ⊥ π * blockDelta ℤ π x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [blockDelta_def]
    rw [Finset.sum_boole, ← Fintype.card_subtype]
    have : Fintype (Quotient π) := Fintype.ofFinite (Quotient π)
    rw [Fintype.card_congr (Setoid.liftEquiv π), Fintype.card_fun, Fintype.card_fin,
      Nat.card_eq_fintype_card, Nat.cast_pow]
  have hrhs :
      (∑ x : α → Fin m, ∑ π ∈ allSetoids α, moebius ⊥ π * blockDelta ℤ π x) =
        ∏ k ∈ Finset.range (Fintype.card α), ((m : ℤ) - k) := by
    have hcongr :
        ∀ x : α → Fin m,
          (∑ π ∈ allSetoids α, moebius ⊥ π * blockDelta ℤ π x) =
            if Function.Injective x then (1 : ℤ) else 0 := by
      intro x
      convert sum_moebius_bot_mul_blockDelta ℤ x
    simp_rw [hcongr]
    rw [Finset.sum_boole, ← Fintype.card_subtype]
    have hemb : {x : α → Fin m // Function.Injective x} ≃ (α ↪ Fin m) :=
      ⟨fun f ↦ ⟨f.1, f.2⟩, fun f ↦ ⟨f, f.injective⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr hemb, Fintype.card_embedding_eq, Fintype.card_fin,
      intCast_descFactorial_eq_prod]
  exact hlhs.trans hrhs

/-- Falling-factorial polynomial identity for the partition lattice:
$\sum_{\pi \in \Pi_\alpha} \mu(\bot, \pi) X^{|\alpha / \pi|} = \prod_{k=0}^{|\alpha|-1} (X - k)$
in $\mathbb{Z}[X]$. -/
theorem sum_moebius_bot_mul_X_pow {α : Type*} [Fintype α] :
    ∑ π ∈ allSetoids α, Polynomial.C (moebius ⊥ π) * Polynomial.X ^ Nat.card (Quotient π) =
      ∏ k ∈ Finset.range (Fintype.card α), (Polynomial.X - Polynomial.C (k : ℤ)) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → ℤ)) ?_
    (Set.infinite_range_of_injective Nat.cast_injective)
  rintro _ ⟨m, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod,
    Polynomial.eval_sub]
  exact sum_moebius_bot_mul_pow_natCard_quotient (α := α) m

/-- Closed-form formula for the Möbius invariant $\mu(\bot, \top)$ of the partition lattice on a
nonempty `Fintype` `α`: $\mu(\bot, \top) = (-1)^{|\alpha|-1} (|\alpha|-1)!$. -/
theorem moebius_bot_top {α : Type*} [Fintype α] [Nonempty α] :
    moebius (⊥ : Setoid α) ⊤ =
      (-1) ^ (Fintype.card α - 1) * ((Fintype.card α - 1).factorial : ℤ) := by
  classical
  have hpoly := congr_arg (fun p : Polynomial ℤ ↦ p.coeff 1) (sum_moebius_bot_mul_X_pow (α := α))
  have hlhs :
      (∑ π ∈ allSetoids α,
          Polynomial.C (moebius ⊥ π) * Polynomial.X ^ Nat.card (Quotient π)).coeff 1 =
        moebius (⊥ : Setoid α) ⊤ := by
    rw [Polynomial.finsetSum_coeff]
    have hterm :
        ∀ π ∈ allSetoids α,
          (Polynomial.C (moebius ⊥ π) * Polynomial.X ^ Nat.card (Quotient π)).coeff 1 =
            if π = ⊤ then moebius ⊥ π else 0 := by
      intro π _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
      have hcard : (1 = Nat.card (Quotient π)) ↔ π = ⊤ := by
        rw [eq_comm, natCard_quotient_eq_one_iff]
      by_cases hπ : π = ⊤
      · rw [ite_eq_left (hcard.mpr hπ), ite_eq_left hπ]
      · rw [ite_eq_right (mt hcard.mp hπ), ite_eq_right hπ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp
  have hrhs :
      (∏ k ∈ Finset.range (Fintype.card α), (Polynomial.X - Polynomial.C (k : ℤ))).coeff 1 =
        (-1) ^ (Fintype.card α - 1) * ((Fintype.card α - 1).factorial : ℤ) := by
    set m := Fintype.card α - 1
    have hm : Fintype.card α = m + 1 := (Nat.sub_add_cancel Fintype.card_pos).symm
    rw [hm, Finset.prod_range_succ']
    simp only [Nat.cast_zero, map_zero, sub_zero]
    rw [Polynomial.coeff_mul_X, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    have hfac :
        (∏ k ∈ Finset.range m,
            Polynomial.eval (0 : ℤ) (Polynomial.X - Polynomial.C ((k + 1 : ℕ) : ℤ))) =
          ∏ k ∈ Finset.range m, ((-1 : ℤ) * ((k + 1 : ℕ) : ℤ)) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp
    rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  exact hlhs.symm.trans (hpoly.trans hrhs)

/-- `Nat.card` formulation of `Setoid.moebius_bot_top` for any finite nonempty type `α`. -/
theorem moebius_bot_top_natCard {α : Type*} [Finite α] [Nonempty α] :
    moebius (⊥ : Setoid α) ⊤ =
      (-1) ^ (Nat.card α - 1) * ((Nat.card α - 1).factorial : ℤ) := by
  have : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  exact moebius_bot_top

end FallingFactorial

/-! ### Naslund's distinctness indicator and diagonal nonvanishing -/

section DistinctnessIndicator

/-- Naslund's distinctness indicator
$I_\alpha(x) = \sum_{\pi \neq \top} \mu(\bot, \pi) \, \delta_\pi(x) \in R$, omitting the
single-block partition `⊤` from the Möbius sum. -/
noncomputable def distinctnessIndicator (R : Type*) [Ring R] {α : Type*} [Finite α] {β : Type*}
    (x : α → β) : R :=
  by classical exact ∑ π ∈ (allSetoids α).erase ⊤, (moebius ⊥ π : R) * blockDelta R π x

/-- Definitional unfolding of `Setoid.distinctnessIndicator`. -/
theorem distinctnessIndicator_def (R : Type*) [Ring R] {α : Type*} [Finite α] {β : Type*}
    (x : α → β) :
    distinctnessIndicator R x =
      by classical exact ∑ π ∈ (allSetoids α).erase ⊤, (moebius ⊥ π : R) * blockDelta R π x := by
  rfl

/-- Expressing `Setoid.distinctnessIndicator` by subtracting the `⊤` summand from the full Möbius
sum `Setoid.sum_moebius_bot_mul_blockDelta`. -/
theorem distinctnessIndicator_eq_sub_top (R : Type*) [Ring R] {α : Type*} [Finite α] {β : Type*}
    (x : α → β) :
    distinctnessIndicator R x =
      (by classical exact if Function.Injective x then (1 : R) else 0) -
        (moebius (⊥ : Setoid α) ⊤ : R) * blockDelta R ⊤ x := by
  classical
  have hsum := sum_moebius_bot_mul_blockDelta R x
  rw [← Finset.add_sum_erase (allSetoids α) _ (mem_allSetoids (⊤ : Setoid α))] at hsum
  rw [distinctnessIndicator_def, eq_sub_iff_add_eq', hsum]

/-- When `x` is neither injective nor constant, `Setoid.distinctnessIndicator R x = 0`. -/
theorem distinctnessIndicator_of_not_injective_of_exists_ne {R : Type*} [Ring R] {α : Type*}
    [Finite α] {β : Type*} {x : α → β} (h₁ : ¬ Function.Injective x)
    (h₂ : ∃ i j : α, x i ≠ x j) :
    distinctnessIndicator R x = 0 := by
  classical
  rw [distinctnessIndicator_eq_sub_top, ite_eq_right h₁, blockDelta_top_of_exists_ne h₂, mul_zero,
    sub_zero]

/-- For `2 ≤ Fintype.card α` and injective `x`, `Setoid.distinctnessIndicator R x = 1`. -/
theorem distinctnessIndicator_of_injective {R : Type*} [Ring R] {α : Type*} [Fintype α]
    {β : Type*} {x : α → β} (hα : 2 ≤ Fintype.card α) (hx : Function.Injective x) :
    distinctnessIndicator R x = 1 := by
  classical
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by lia)
  obtain ⟨i, j, hij⟩ := exists_pair_ne α
  have hne : ∃ i j : α, x i ≠ x j := ⟨i, j, hx.ne hij⟩
  rw [distinctnessIndicator_eq_sub_top, ite_eq_left hx, blockDelta_top_of_exists_ne hne, mul_zero,
    sub_zero]

/-- For `2 ≤ Fintype.card α` and constant `x` (`∀ i j, x i = x j`),
`Setoid.distinctnessIndicator R x = (-1) ^ Fintype.card α * (Fintype.card α - 1)!`. -/
theorem distinctnessIndicator_of_forall_eq {R : Type*} [Ring R] {α : Type*} [Fintype α]
    {β : Type*} {x : α → β} (hα : 2 ≤ Fintype.card α) (hx : ∀ i j : α, x i = x j) :
    distinctnessIndicator R x =
      (-1) ^ Fintype.card α * ((Fintype.card α - 1).factorial : R) := by
  classical
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by lia)
  have hne : Nonempty α := inferInstance
  obtain ⟨i, j, hij⟩ := exists_pair_ne α
  have hnotinj : ¬ Function.Injective x := fun hinj ↦ hij (hinj (hx i j))
  rw [distinctnessIndicator_eq_sub_top, ite_eq_right hnotinj, blockDelta_top_of_forall_eq hx,
    mul_one, zero_sub, moebius_bot_top]
  push_cast
  have hpow : (-1 : R) ^ Fintype.card α = -((-1 : R) ^ (Fintype.card α - 1)) := by
    have hcard : Fintype.card α = (Fintype.card α - 1) + 1 := (Nat.sub_add_cancel (by lia)).symm
    conv_lhs => rw [hcard, pow_succ', neg_one_mul]
  rw [hpow, neg_mul]

/-- Evaluation of `Setoid.distinctnessIndicator` on the constant tuple `fun _ ↦ b` when
`2 ≤ Fintype.card α`. -/
@[simp]
theorem distinctnessIndicator_const {R : Type*} [Ring R] {α : Type*} [Fintype α] {β : Type*}
    (hα : 2 ≤ Fintype.card α) (b : β) :
    distinctnessIndicator R (fun _ : α ↦ b) =
      (-1) ^ Fintype.card α * ((Fintype.card α - 1).factorial : R) :=
  distinctnessIndicator_of_forall_eq hα fun _ _ ↦ rfl

/-- Three-regime piecewise characterization of Naslund's distinctness indicator for
`2 ≤ Fintype.card α`: `1` on all-distinct tuples, `(-1) ^ |α| * (|α| - 1)!` on constant tuples,
and `0` otherwise. -/
theorem distinctnessIndicator_eq {R : Type*} [Ring R] {α : Type*} [Fintype α] {β : Type*}
    (hα : 2 ≤ Fintype.card α) (x : α → β) :
    distinctnessIndicator R x = by
      classical
      exact if Function.Injective x then 1
        else if ∀ i j, x i = x j then
          (-1) ^ Fintype.card α * ((Fintype.card α - 1).factorial : R)
        else 0 := by
  classical
  split_ifs with hinj hconst
  · exact distinctnessIndicator_of_injective hα hinj
  · exact distinctnessIndicator_of_forall_eq hα hconst
  · push Not at hconst
    exact distinctnessIndicator_of_not_injective_of_exists_ne hinj hconst

/-- Over a field `F`, the diagonal value `Setoid.distinctnessIndicator F (fun _ : α ↦ b)` is
nonzero whenever `2 ≤ Fintype.card α` and `ringChar F = 0 ∨ Fintype.card α ≤ ringChar F`. -/
theorem distinctnessIndicator_const_ne_zero {F : Type*} [Field F] {α : Type*} [Fintype α]
    {β : Type*} (hα : 2 ≤ Fintype.card α) (hF : ringChar F = 0 ∨ Fintype.card α ≤ ringChar F)
    (b : β) :
    distinctnessIndicator F (fun _ : α ↦ b) ≠ 0 := by
  rw [distinctnessIndicator_const hα b]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  rcases hF with hzero | hle
  · have : CharP F 0 := ringChar.of_eq hzero
    have : CharZero F := CharP.charP_to_charZero F
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  · have hp0 : ringChar F ≠ 0 := by lia
    rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
    · rw [Ne, ringChar.spec, Nat.Prime.dvd_factorial hp]
      lia
    · exact absurd h0 hp0

/-- Exact characteristic criterion for diagonal nonvanishing of `Setoid.distinctnessIndicator`
over a field `F` when `2 ≤ Fintype.card α`. -/
theorem distinctnessIndicator_const_ne_zero_iff {F : Type*} [Field F] {α : Type*} [Fintype α]
    {β : Type*} (hα : 2 ≤ Fintype.card α) (b : β) :
    distinctnessIndicator F (fun _ : α ↦ b) ≠ 0 ↔
      ringChar F = 0 ∨ Fintype.card α ≤ ringChar F := by
  refine ⟨fun hne ↦ ?_, fun hF ↦ distinctnessIndicator_const_ne_zero hα hF b⟩
  by_contra! hbad
  apply hne
  rw [distinctnessIndicator_const hα b]
  have hdvd : ringChar F ∣ (Fintype.card α - 1).factorial :=
    Nat.dvd_factorial (Nat.pos_of_ne_zero hbad.1) (by lia)
  have hzero : (((Fintype.card α - 1).factorial : ℕ) : F) = 0 :=
    (ringChar.spec F _).mpr hdvd
  rw [hzero, mul_zero]

/-- Corollary of `Setoid.distinctnessIndicator_const_ne_zero` in positive characteristic `p` with
`Fintype.card α < p`. -/
theorem distinctnessIndicator_const_ne_zero_of_lt_char {F : Type*} [Field F] {p : ℕ} [CharP F p]
    {α : Type*} [Fintype α] {β : Type*} (hα : 2 ≤ Fintype.card α) (hp : Fintype.card α < p)
    (b : β) :
    distinctnessIndicator F (fun _ : α ↦ b) ≠ 0 := by
  refine distinctnessIndicator_const_ne_zero hα (Or.inr ?_) b
  rw [ringChar.eq F p]
  exact hp.le

end DistinctnessIndicator

/-! ### Concrete benchmarks on `Fin 3` -/

section FinThreeBenchmarks

/-- On `Fin 3`, the partition-lattice Möbius invariant is $\mu(\bot, \top) = 2$. -/
theorem moebius_bot_top_fin_three : moebius (⊥ : Setoid (Fin 3)) ⊤ = 2 := by
  rw [moebius_bot_top]
  norm_num

/-- On `Fin 3`, Naslund's distinctness indicator evaluates to `-2` on the constant tuple
`![0, 0, 0]`. -/
theorem distinctnessIndicator_fin_three_const :
    distinctnessIndicator ℤ (![0, 0, 0] : Fin 3 → ℕ) = -2 := by
  have hα : 2 ≤ Fintype.card (Fin 3) := by decide
  have hconst : ∀ i j : Fin 3, (![0, 0, 0] : Fin 3 → ℕ) i = (![0, 0, 0] : Fin 3 → ℕ) j := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [distinctnessIndicator_of_forall_eq hα hconst]
  norm_num

/-- On `Fin 3`, Naslund's distinctness indicator evaluates to `1` on the all-distinct tuple
`![0, 1, 2]`. -/
theorem distinctnessIndicator_fin_three_injective :
    distinctnessIndicator ℤ (![0, 1, 2] : Fin 3 → ℕ) = 1 := by
  have hα : 2 ≤ Fintype.card (Fin 3) := by decide
  have hinj : Function.Injective (![0, 1, 2] : Fin 3 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  exact distinctnessIndicator_of_injective hα hinj

/-- On `Fin 3`, Naslund's distinctness indicator evaluates to `0` on the partially-equal tuple
`![0, 0, 1]`. -/
theorem distinctnessIndicator_fin_three_mixed :
    distinctnessIndicator ℤ (![0, 0, 1] : Fin 3 → ℕ) = 0 := by
  refine distinctnessIndicator_of_not_injective_of_exists_ne ?_ ⟨0, 2, by decide⟩
  intro hinj
  have h01 : (0 : Fin 3) = 1 := hinj (show (![0, 0, 1] : Fin 3 → ℕ) 0 = ![0, 0, 1] 1 from rfl)
  exact absurd h01 (by decide)

/-- Sharpness of the characteristic bound `Fintype.card α ≤ ringChar F`: over `ZMod 2`,
`distinctnessIndicator` vanishes on the constant tuple on `Fin 3` because `2 < 3`. -/
theorem distinctnessIndicator_fin_three_zmod_two_eq_zero :
    distinctnessIndicator (ZMod 2) (fun _ : Fin 3 ↦ (0 : ℕ)) = 0 := by
  have hα : 2 ≤ Fintype.card (Fin 3) := by decide
  rw [distinctnessIndicator_const hα (0 : ℕ)]
  decide

end FinThreeBenchmarks

end PaperLib.Setoid
