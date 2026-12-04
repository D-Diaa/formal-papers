module

public import PaperLib.SetTheory.Cardinal.ErdosRado
public import PaperLib.SetTheory.Cardinal.PartitionCalculus
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Order.Cofinal
import Mathlib.Order.SuccPred.Limit
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Erdős–Rado Partition Calculus, Polarized Stepping-Up, and Sierpiński Negative Relations

This module develops balanced and polarized cardinal partition calculus together with classical
negative partition relations under standard Lean axioms:

1. **Iterated Beth Numbers and Partition Arrows**: `iterBeth` (compatible with
   `Cardinal.bethFrom`), `CardPartitionArrow` (reusing `Cardinal.CardPartitionArrow` from
   `PaperLib.SetTheory.Cardinal.ErdosRado`), and `PolarizedPartitionArrow` with definitional
   characterizations and monotonicity lemmas.
2. **Erdős–Rado Partition Theorem and Polarized Stepping-Up**: deriving
   `erdosRado_bethSucc_partitionTheorem` ($(\beth_r(\kappa))^+ \to (\kappa^+)^{r+1}_\kappa$ for
   all infinite $\kappa$ and $r \in \mathbb{N}$), `erdosRado_continuumSucc_pairs_aleph0`,
   `erdosRado_beth_omega_partitionTheorem`, and polarized stepping-up theorems from
   `PaperLib.SetTheory.Cardinal.ErdosRado`.
3. **Sierpiński Negative Relations and First-Difference Obstructions**: comparing lexicographic
   order on $\kappa \to \mathrm{Bool}$ against a well-ordering via coordinate stabilization
   using regularity of $\kappa^+$ to prove $2^\kappa \not\to (\kappa^+)^2_2$, Sierpiński's
   theorem on $\mathbb{R}$ (`sierpinskiColoring_continuumPairs_negative`, $\mathfrak{c} \not\to
   (\aleph_1)^2_2$), and first-difference obstructions $2^\kappa \not\to (3)^2_\kappa$ and
   $\mathfrak{c} \not\to (3)^2_{\aleph_0}$.
-/

namespace PaperLib.SetTheory.Ramsey

public section

open Function Order Set
open scoped Cardinal

universe u

/-! ## Section 1: Iterated Beth Hierarchy and Partition Arrows -/

section IterBethAndArrows

/-- Finite iterated base-$2$ cardinal exponentiation starting at `κ`:
`iterBeth κ 0 = κ` and `iterBeth κ (r + 1) = 2 ^ iterBeth κ r`. -/
noncomputable def iterBeth (κ : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => κ
  | r + 1 => 2 ^ iterBeth κ r

/-- Unapplied definitional equation for `iterBeth`. -/
theorem iterBeth_def (κ : Cardinal.{u}) :
    iterBeth κ = fun r ↦ Nat.rec κ (fun _ c ↦ 2 ^ c) r := by
  funext r; induction r with | zero => rfl | succ r ih => simp [iterBeth, ih]

/-- Base value `iterBeth κ 0 = κ`. -/
@[simp, grind =] theorem iterBeth_zero (κ : Cardinal.{u}) : iterBeth κ 0 = κ := by rfl

/-- Successor step `iterBeth κ (r + 1) = 2 ^ iterBeth κ r`. -/
@[simp, grind =] theorem iterBeth_succ (κ : Cardinal.{u}) (r : ℕ) :
    iterBeth κ (r + 1) = 2 ^ iterBeth κ r := by rfl

/-- Agreement of finite iterated base-$2$ exponentiation `iterBeth` with transfinite
`Cardinal.bethFrom` at natural numbers. -/
theorem iterBeth_eq_bethFrom (κ : Cardinal.{u}) (r : ℕ) :
    iterBeth κ r = Cardinal.bethFrom κ r := by
  induction r with
  | zero => simp [Cardinal.bethFrom_zero]
  | succ r ih =>
    rw [iterBeth_succ, Nat.cast_succ, Cardinal.bethFrom_add_one, ih]

/-- Monotonicity lower bound `κ ≤ iterBeth κ r`. -/
theorem le_iterBeth (κ : Cardinal.{u}) (r : ℕ) : κ ≤ iterBeth κ r := by
  rw [iterBeth_eq_bethFrom]; exact Cardinal.le_bethFrom κ r

/-- Strict step growth `iterBeth κ r < iterBeth κ (r + 1)`. -/
theorem iterBeth_lt_iterBeth_succ (κ : Cardinal.{u}) (r : ℕ) :
    iterBeth κ r < iterBeth κ (r + 1) := by rw [iterBeth_succ]; exact Cardinal.cantor _

/-- `r ↦ iterBeth κ r` is strictly monotone in `r : ℕ`. -/
theorem iterBeth_strictMono (κ : Cardinal.{u}) : StrictMono (iterBeth κ) :=
  strictMono_nat_of_lt_succ (iterBeth_lt_iterBeth_succ κ)

/-- `r ↦ iterBeth κ r` is monotone in `r : ℕ`. -/
theorem iterBeth_mono (κ : Cardinal.{u}) : Monotone (iterBeth κ) :=
  (iterBeth_strictMono κ).monotone

/-- Every `iterBeth κ r` is infinite when `ℵ₀ ≤ κ`. -/
theorem aleph0_le_iterBeth {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (r : ℕ) : ℵ₀ ≤ iterBeth κ r :=
  hκ.trans (le_iterBeth κ r)

/-- Balanced cardinal-color Erdős–Rado partition arrow `CardPartitionArrow κ lam n θ`
(`κ → (lam)^n_θ`), wrapping canonical `Cardinal.CardPartitionArrow`. -/
def CardPartitionArrow (κ lam : Cardinal.{u}) (n : ℕ) (θ : Cardinal.{u}) : Prop :=
  Cardinal.CardPartitionArrow κ lam n θ

/-- Unapplied definitional equation for `CardPartitionArrow`. -/
theorem cardPartitionArrow_def (κ lam : Cardinal.{u}) (n : ℕ) (θ : Cardinal.{u}) :
    CardPartitionArrow κ lam n θ =
      ∀ (X : Type u), #X = κ → ∀ (Θ : Type u), #Θ = θ →
        ∀ c : {s : Finset X // s.card = n} → Θ,
          ∃ H : Set X, #H = lam ∧ Set.IsMonochromatic n c H :=
  Cardinal.cardPartitionArrow_def κ lam n θ

/-- Characterization of `CardPartitionArrow`. -/
theorem cardPartitionArrow_iff {κ lam : Cardinal.{u}} {n : ℕ} {θ : Cardinal.{u}} :
    CardPartitionArrow κ lam n θ ↔
      ∀ (X : Type u), #X = κ → ∀ (Θ : Type u), #Θ = θ →
        ∀ c : {s : Finset X // s.card = n} → Θ,
          ∃ H : Set X, #H = lam ∧ Set.IsMonochromatic n c H :=
  Cardinal.cardPartitionArrow_iff

/-- Compatibility of `CardPartitionArrow` at finite color cardinalities with
`Cardinal.PartitionArrow` from `PartitionCalculus`. -/
theorem cardPartitionArrow_natCast_iff (κ lam : Cardinal.{u}) (n k : ℕ) :
    CardPartitionArrow κ lam n (k : Cardinal.{u}) ↔ Cardinal.PartitionArrow κ lam n k :=
  Cardinal.cardPartitionArrow_natCast_iff κ lam n k

/-- At exponent `0`, `κ → (lam)^0_θ` holds whenever `lam ≤ κ`. -/
theorem cardPartitionArrow_zero {κ lam : Cardinal.{u}} (hlam : lam ≤ κ) (θ : Cardinal.{u}) :
    CardPartitionArrow κ lam 0 θ :=
  Cardinal.cardPartitionArrow_zero hlam θ

/-- Source monotonicity for `CardPartitionArrow`. -/
theorem CardPartitionArrow.mono_left {κ κ' lam θ : Cardinal.{u}} {n : ℕ} (hκ : κ ≤ κ')
    (h : CardPartitionArrow κ lam n θ) : CardPartitionArrow κ' lam n θ :=
  Cardinal.CardPartitionArrow.mono_left hκ h

/-- Target monotonicity for `CardPartitionArrow`. -/
theorem CardPartitionArrow.mono_right {κ lam lam' θ : Cardinal.{u}} {n : ℕ} (hlam : lam' ≤ lam)
    (h : CardPartitionArrow κ lam n θ) : CardPartitionArrow κ lam' n θ :=
  Cardinal.CardPartitionArrow.mono_right hlam h

/-- Color monotonicity for `CardPartitionArrow` (`1 ≤ θ₁ ≤ θ₂`). -/
theorem CardPartitionArrow.mono_colors {κ lam θ₁ θ₂ : Cardinal.{u}} {n : ℕ} (hθ₁ : 1 ≤ θ₁)
    (hθ : θ₁ ≤ θ₂) (h : CardPartitionArrow κ lam n θ₂) : CardPartitionArrow κ lam n θ₁ :=
  Cardinal.CardPartitionArrow.mono_colors hθ₁ hθ h

/-- Negative witness: `κ → (lam)^n_θ` fails whenever `κ < lam` and `0 < θ`. -/
theorem not_cardPartitionArrow_of_lt {κ lam θ : Cardinal.{u}} {n : ℕ}
    (hκ : κ < lam) (hθ : 0 < θ) : ¬ CardPartitionArrow κ lam n θ := by
  intro h
  obtain ⟨i₀⟩ := Cardinal.mk_ne_zero_iff.mp (by rw [Cardinal.mk_out]; exact hθ.ne')
  obtain ⟨H, hHcard, -⟩ :=
    h (Quotient.out κ) (Cardinal.mk_out κ) (Quotient.out θ) (Cardinal.mk_out θ) fun _ ↦ i₀
  have hle : #H ≤ #(Quotient.out κ) := Cardinal.mk_set_le H
  rw [hHcard, Cardinal.mk_out] at hle; exact hκ.not_ge hle

/-- Negative witness: `0 → (1)^0_1` fails. -/
theorem not_cardPartitionArrow_zero_one : ¬ CardPartitionArrow.{u} 0 1 0 1 :=
  not_cardPartitionArrow_of_lt zero_lt_one zero_lt_one

/-- Cardinal polarized partition arrow `PolarizedPartitionArrow κ₁ κ₂ lam₁ lam₂ θ`, asserting that
every coloring of `X₁ × X₂` (`#X₁ = κ₁`, `#X₂ = κ₂`) in `θ` colors admits `H₁ ⊆ X₁`, `H₂ ⊆ X₂`
with `#H₁ = lam₁`, `#H₂ = lam₂` monochromatic on `H₁ × H₂`. -/
def PolarizedPartitionArrow (κ₁ κ₂ lam₁ lam₂ θ : Cardinal.{u}) : Prop :=
  ∀ (X₁ X₂ : Type u), #X₁ = κ₁ → #X₂ = κ₂ → ∀ (Θ : Type u), #Θ = θ →
    ∀ c : X₁ → X₂ → Θ,
      ∃ (i : Θ) (H₁ : Set X₁) (H₂ : Set X₂),
        #H₁ = lam₁ ∧ #H₂ = lam₂ ∧ ∀ x ∈ H₁, ∀ y ∈ H₂, c x y = i

/-- Unapplied definitional equation for `PolarizedPartitionArrow`. -/
theorem polarizedPartitionArrow_def (κ₁ κ₂ lam₁ lam₂ θ : Cardinal.{u}) :
    PolarizedPartitionArrow κ₁ κ₂ lam₁ lam₂ θ =
      ∀ (X₁ X₂ : Type u), #X₁ = κ₁ → #X₂ = κ₂ → ∀ (Θ : Type u), #Θ = θ →
        ∀ c : X₁ → X₂ → Θ,
          ∃ (i : Θ) (H₁ : Set X₁) (H₂ : Set X₂),
            #H₁ = lam₁ ∧ #H₂ = lam₂ ∧ ∀ x ∈ H₁, ∀ y ∈ H₂, c x y = i := by rfl

/-- Characterization of `PolarizedPartitionArrow`. -/
theorem polarizedPartitionArrow_iff {κ₁ κ₂ lam₁ lam₂ θ : Cardinal.{u}} :
    PolarizedPartitionArrow κ₁ κ₂ lam₁ lam₂ θ ↔
      ∀ (X₁ X₂ : Type u), #X₁ = κ₁ → #X₂ = κ₂ → ∀ (Θ : Type u), #Θ = θ →
        ∀ c : X₁ → X₂ → Θ,
          ∃ (i : Θ) (H₁ : Set X₁) (H₂ : Set X₂),
            #H₁ = lam₁ ∧ #H₂ = lam₂ ∧ ∀ x ∈ H₁, ∀ y ∈ H₂, c x y = i := Iff.rfl

/-- Transpose symmetry for `PolarizedPartitionArrow`. -/
theorem PolarizedPartitionArrow.symm {κ₁ κ₂ lam₁ lam₂ θ : Cardinal.{u}}
    (h : PolarizedPartitionArrow κ₁ κ₂ lam₁ lam₂ θ) :
    PolarizedPartitionArrow κ₂ κ₁ lam₂ lam₁ θ := by
  intro X₂ X₁ hX₂ hX₁ Θ hΘ c
  obtain ⟨i, H₁, H₂, hH₁, hH₂, hc⟩ := h X₁ X₂ hX₁ hX₂ Θ hΘ fun x y ↦ c y x
  exact ⟨i, H₂, H₁, hH₂, hH₁, fun y hy x hx ↦ hc x hx y hy⟩

/-- Commutativity equivalence for `PolarizedPartitionArrow`. -/
theorem polarizedPartitionArrow_comm {κ₁ κ₂ lam₁ lam₂ θ : Cardinal.{u}} :
    PolarizedPartitionArrow κ₁ κ₂ lam₁ lam₂ θ ↔ PolarizedPartitionArrow κ₂ κ₁ lam₂ lam₁ θ :=
  ⟨PolarizedPartitionArrow.symm, PolarizedPartitionArrow.symm⟩

/-- Left source monotonicity for `PolarizedPartitionArrow`. -/
theorem PolarizedPartitionArrow.mono_left {κ₁ κ₁' κ₂ lam₁ lam₂ θ : Cardinal.{u}}
    (hκ : κ₁ ≤ κ₁') (h : PolarizedPartitionArrow κ₁ κ₂ lam₁ lam₂ θ) :
    PolarizedPartitionArrow κ₁' κ₂ lam₁ lam₂ θ := by
  intro X₁' X₂ hX₁' hX₂ Θ hΘ c
  obtain ⟨Y₁, _, hY₁⟩ := Cardinal.le_mk_iff_exists_subset.mp
    (hκ.trans_eq ((Cardinal.mk_univ (α := X₁')).trans hX₁').symm)
  obtain ⟨i, H₁, H₂, hH₁, hH₂, hc⟩ := h Y₁ X₂ hY₁ hX₂ Θ hΘ fun y x₂ ↦ c y.1 x₂
  exact ⟨i, Subtype.val '' H₁, H₂, (Cardinal.mk_image_eq Subtype.val_injective).trans hH₁,
    hH₂, fun _ ⟨y, hy, hyEq⟩ x₂ hx₂ ↦ hyEq ▸ hc y hy x₂ hx₂⟩

/-- Right source monotonicity for `PolarizedPartitionArrow`. -/
theorem PolarizedPartitionArrow.mono_right {κ₁ κ₂ κ₂' lam₁ lam₂ θ : Cardinal.{u}}
    (hκ : κ₂ ≤ κ₂') (h : PolarizedPartitionArrow κ₁ κ₂ lam₁ lam₂ θ) :
    PolarizedPartitionArrow κ₁ κ₂' lam₁ lam₂ θ := (h.symm.mono_left hκ).symm

/-- Left target antitonicity for `PolarizedPartitionArrow`. -/
theorem PolarizedPartitionArrow.anti_target_left {κ₁ κ₂ lam₁ lam₁' lam₂ θ : Cardinal.{u}}
    (hlam : lam₁' ≤ lam₁) (h : PolarizedPartitionArrow κ₁ κ₂ lam₁ lam₂ θ) :
    PolarizedPartitionArrow κ₁ κ₂ lam₁' lam₂ θ := by
  intro X₁ X₂ hX₁ hX₂ Θ hΘ c; obtain ⟨i, H₁, H₂, hH₁, hH₂, hc⟩ := h X₁ X₂ hX₁ hX₂ Θ hΘ c
  obtain ⟨H₁', hsub, hcard⟩ := Cardinal.le_mk_iff_exists_subset.mp (hlam.trans_eq hH₁.symm)
  exact ⟨i, H₁', H₂, hcard, hH₂, fun x hx y hy ↦ hc x (hsub hx) y hy⟩

/-- Right target antitonicity for `PolarizedPartitionArrow`. -/
theorem PolarizedPartitionArrow.anti_target_right {κ₁ κ₂ lam₁ lam₂ lam₂' θ : Cardinal.{u}}
    (hlam : lam₂' ≤ lam₂) (h : PolarizedPartitionArrow κ₁ κ₂ lam₁ lam₂ θ) :
    PolarizedPartitionArrow κ₁ κ₂ lam₁ lam₂' θ := (h.symm.anti_target_left hlam).symm

/-- Color-count antitonicity for `PolarizedPartitionArrow`. -/
theorem PolarizedPartitionArrow.anti_colors {κ₁ κ₂ lam₁ lam₂ θ₁ θ₂ : Cardinal.{u}}
    (hθ₁ : 1 ≤ θ₁) (hθ : θ₁ ≤ θ₂) (h : PolarizedPartitionArrow κ₁ κ₂ lam₁ lam₂ θ₂) :
    PolarizedPartitionArrow κ₁ κ₂ lam₁ lam₂ θ₁ := by
  intro X₁ X₂ hX₁ hX₂ Θ₁ hΘ₁ c
  have hle : #Θ₁ ≤ #(Quotient.out θ₂) := by rw [hΘ₁, Cardinal.mk_out]; exact hθ
  rw [Cardinal.le_def] at hle; obtain ⟨f⟩ := hle
  obtain ⟨_, H₁, H₂, hH₁, hH₂, hc⟩ :=
    h X₁ X₂ hX₁ hX₂ (Quotient.out θ₂) (Cardinal.mk_out θ₂) fun x y ↦ f (c x y)
  by_cases hne : H₁.Nonempty ∧ H₂.Nonempty
  · obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := hne
    exact ⟨c x₀ y₀, H₁, H₂, hH₁, hH₂,
      fun x hx y hy ↦ f.injective ((hc x hx y hy).trans (hc x₀ hx₀ y₀ hy₀).symm)⟩
  · have hΘ₁ne : Nonempty Θ₁ :=
      Cardinal.mk_ne_zero_iff.mp (hΘ₁ ▸ (zero_lt_one.trans_le hθ₁).ne')
    exact ⟨hΘ₁ne.some, H₁, H₂, hH₁, hH₂, fun x hx y hy ↦ False.elim (hne ⟨⟨x, hx⟩, ⟨y, hy⟩⟩)⟩

/-- Degenerate left polarized partition relation `lam₁ = 0`. -/
theorem polarizedPartitionArrow_zero_left {κ₁ κ₂ lam₂ θ : Cardinal.{u}}
    (hlam₂ : lam₂ ≤ κ₂) (hθ : 0 < θ) : PolarizedPartitionArrow κ₁ κ₂ 0 lam₂ θ := by
  intro X₁ X₂ _ hX₂ Θ hΘ _; obtain ⟨i₀⟩ := Cardinal.mk_ne_zero_iff.mp (hΘ ▸ hθ.ne')
  obtain ⟨H₂, -, hH₂⟩ := Cardinal.le_mk_iff_exists_subset.mp
    (hlam₂.trans_eq ((Cardinal.mk_univ (α := X₂)).trans hX₂).symm)
  exact ⟨i₀, ∅, H₂, by simp, hH₂, fun _ hx ↦ False.elim hx⟩

/-- Singleton-row polarized pigeonhole base case on regular cardinals. -/
theorem polarizedPartitionArrow_one_left {κ₁ κ₂ lam₂ θ : Cardinal.{u}}
    (hκ₁ : 1 ≤ κ₁) (hlam₂ : lam₂.IsRegular) (hlam₂_le : lam₂ ≤ κ₂)
    (hθ₀ : 1 ≤ θ) (hθ : θ < lam₂) :
    PolarizedPartitionArrow κ₁ κ₂ 1 lam₂ θ := by
  intro X₁ X₂ hX₁ hX₂ Θ hΘ c
  have hX₁ne : Nonempty X₁ := Cardinal.mk_ne_zero_iff.mp (hX₁ ▸ (zero_lt_one.trans_le hκ₁).ne')
  obtain ⟨Y₂, -, hY₂⟩ := Cardinal.le_mk_iff_exists_subset.mp
    (hlam₂_le.trans_eq ((Cardinal.mk_univ (α := X₂)).trans hX₂).symm)
  let x₀ : X₁ := hX₁ne.some
  have _ : Nonempty Θ := Cardinal.mk_ne_zero_iff.mp (hΘ ▸ (zero_lt_one.trans_le hθ₀).ne')
  obtain ⟨i, hi⟩ := Cardinal.infinite_pigeonhole (fun y : Y₂ ↦ c x₀ y.1)
    (hY₂.symm ▸ hlam₂.aleph0_le) (by rw [hΘ, hY₂, hlam₂.cof_ord]; exact hθ)
  refine ⟨i, {x₀}, Subtype.val '' ((fun y : Y₂ ↦ c x₀ y.1) ⁻¹' {i}), by simp,
    by rw [Cardinal.mk_image_eq Subtype.val_injective, hi, hY₂], fun x hx y hy ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hx]; obtain ⟨y', hy', rfl⟩ := hy; exact Set.mem_singleton_iff.mp hy'

/-- Negative polarized witness: left target strictly larger than source. -/
theorem not_polarizedPartitionArrow_of_lt_left {κ₁ κ₂ lam₁ lam₂ θ : Cardinal.{u}}
    (hθ : 1 ≤ θ) (hκ₁ : κ₁ < lam₁) : ¬ PolarizedPartitionArrow κ₁ κ₂ lam₁ lam₂ θ := by
  intro h
  obtain ⟨i₀⟩ := Cardinal.mk_ne_zero_iff.mp
    (by rw [Cardinal.mk_out]; exact (zero_lt_one.trans_le hθ).ne')
  obtain ⟨_, H₁, _, hH₁, -, -⟩ :=
    h (Quotient.out κ₁) (Quotient.out κ₂) (Cardinal.mk_out κ₁) (Cardinal.mk_out κ₂)
      (Quotient.out θ) (Cardinal.mk_out θ) (fun _ _ ↦ i₀)
  have hle : #H₁ ≤ #(Quotient.out κ₁) := Cardinal.mk_set_le H₁
  rw [hH₁, Cardinal.mk_out] at hle; exact hκ₁.not_ge hle

/-- Negative witness on `ℕ × ℕ`: `binom(ℵ₀, ℵ₀) ↛ binom(2, ℵ₀)^{1,1}_{ℵ₀}`. -/
theorem not_polarizedPartitionArrow_aleph0_aleph0_two_aleph0 :
    ¬ PolarizedPartitionArrow.{u} ℵ₀ ℵ₀ 2 ℵ₀ ℵ₀ := by
  intro h; have hN : #(ULift.{u} ℕ) = ℵ₀ := by simp
  obtain ⟨_, H₁, H₂, hH₁, hH₂, hc⟩ :=
    h (ULift.{u} ℕ) (ULift.{u} ℕ) hN hN (ULift.{u} ℕ) hN (fun _ y ↦ y)
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_coe_sort.mp (Cardinal.mk_ne_zero_iff.mp (hH₁ ▸ two_ne_zero))
  have hle : #H₂ ≤ 1 := Cardinal.mk_le_one_iff_set_subsingleton.mpr
    fun y₁ hy₁ y₂ hy₂ ↦ (hc x₀ hx₀ y₁ hy₁).trans (hc x₀ hx₀ y₂ hy₂).symm
  rw [hH₂] at hle; exact Cardinal.one_lt_aleph0.not_ge hle

end IterBethAndArrows

/-! ## Section 2: Erdős–Rado Partition Theorem and Polarized Stepping-Up -/

section ErdosRadoSteppingUp

private lemma exists_orderEmb_of_mk_eq {X Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
    (e : X → Ω) (he : Injective e) {μ : Cardinal.{u}} {H : Set X} (hH : #H = μ) :
    ∃ φ : μ.ord.ToType → X, Injective φ ∧ (∀ α, φ α ∈ H) ∧
      ∀ {α β : μ.ord.ToType}, α < β → e (φ α) < e (φ β) := by
  let S : Set Ω := e '' H
  have hS_card : #S = μ := (Cardinal.mk_image_eq he).trans hH
  have hcard_type : (Ordinal.type (· < · : S → S → Prop)).card = #S := Ordinal.card_type _
  have hord_le : μ.ord ≤ Ordinal.type (· < · : S → S → Prop) := by
    rw [Cardinal.ord_le, hcard_type]; exact hS_card.symm.le
  rw [← Ordinal.type_toType μ.ord] at hord_le
  obtain ⟨g⟩ := Ordinal.type_le_iff'.mp hord_le
  let φ : μ.ord.ToType → X := fun α ↦ (g α).2.choose
  have hφ_mem : ∀ α, φ α ∈ H := fun α ↦ (g α).2.choose_spec.1
  have he_φ : ∀ α, e (φ α) = (g α).1 := fun α ↦ (g α).2.choose_spec.2
  refine ⟨φ, fun α β h ↦ g.injective (Subtype.ext (by rw [← he_φ α, ← he_φ β, h])), hφ_mem,
    fun hαβ ↦ ?_⟩
  rw [he_φ, he_φ]; exact g.map_rel_iff.mpr hαβ

private lemma finset_pair_min_max {X Ω : Type u} [DecidableEq X] [DecidableEq Ω] [LinearOrder Ω]
    (e : X → Ω) {x y : X} (hxy : e x < e y) :
    let S : Finset Ω := ({x, y} : Finset X).image e
    let hS : S.Nonempty := ⟨e x, Finset.mem_image.mpr ⟨x, Finset.mem_insert_self x {y}, rfl⟩⟩
    S.min' hS = e x ∧ S.max' hS = e y := by
  intro S hS
  have himg : S = {e x, e y} := by simp [S]
  refine ⟨le_antisymm (Finset.min'_le _ _ (by simp [himg]))
      (Finset.le_min' S hS (e x) fun z hz ↦ ?_),
    le_antisymm (Finset.max'_le S hS (e y) fun z hz ↦ ?_)
      (Finset.le_max' _ _ (by simp [himg]))⟩
  · simp only [himg, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> [exact le_rfl; exact hxy.le]
  · simp only [himg, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> [exact hxy.le; exact le_rfl]

/-- **Base Case of Erdős–Rado (`θ⁺ → (θ⁺)^1_θ`)**: for every infinite cardinal `θ`, every
`θ`-coloring of singletons of a set of size `θ⁺` admits a monochromatic subset of size `θ⁺`. -/
theorem cardPartitionArrow_succ_one {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) :
    CardPartitionArrow (Order.succ θ) (Order.succ θ) 1 θ :=
  Cardinal.cardPartitionArrow_succ_one hθ

/-- **Erdős–Rado Stepping-Up Lemma**: for `ℵ₀ ≤ θ ≤ μ`, `(μ⁺ → (θ⁺)^{r+1}_θ)` implies
`((2^μ)⁺ → (θ⁺)^{r+2}_θ)`. -/
theorem cardPartitionArrow_twoPowSucc_step {θ μ : Cardinal.{u}} {r : ℕ}
    (hθ : ℵ₀ ≤ θ) (hθμ : θ ≤ μ)
    (ih : CardPartitionArrow (Order.succ μ) (Order.succ θ) (r + 1) θ) :
    CardPartitionArrow (Order.succ (2 ^ μ)) (Order.succ θ) (r + 2) θ :=
  Cardinal.cardPartitionArrow_two_pow_succ hθ hθμ ih

/-- **Erdős–Rado Partition Theorem**: for every infinite cardinal `κ` (`ℵ₀ ≤ κ`) and every
`r : ℕ`, `(iterBeth κ r)⁺ → (κ⁺)^{r+1}_κ`. -/
theorem erdosRado_bethSucc_partitionTheorem {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (r : ℕ) :
    CardPartitionArrow (Order.succ (iterBeth κ r)) (Order.succ κ) (r + 1) κ := by
  rw [iterBeth_eq_bethFrom]
  exact Cardinal.cardPartitionArrow_bethFrom_succ hκ r

/-- **Erdős–Rado Continuum-Successor Pair Theorem**: `(2 ^ ℵ₀)⁺ → (ℵ₁)²_{ℵ₀}`. -/
theorem erdosRado_continuumSucc_pairs_aleph0 :
    CardPartitionArrow.{u} (Order.succ (2 ^ ℵ₀)) ℵ₁ 2 ℵ₀ := by
  rw [← Cardinal.succ_aleph0]
  simpa only [iterBeth_succ, iterBeth_zero] using
    erdosRado_bethSucc_partitionTheorem (le_rfl : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀) 1

/-- **Erdős–Rado `⨆ r, iterBeth κ r` Partition Theorem**: for every infinite cardinal `κ` and
every `n : ℕ`, `(⨆ r : ℕ, iterBeth κ r) → (κ⁺)^n_κ`. -/
theorem erdosRado_beth_omega_partitionTheorem {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (n : ℕ) :
    CardPartitionArrow (⨆ r : ℕ, iterBeth κ r) (Order.succ κ) n κ := by
  cases n with
  | zero =>
    exact cardPartitionArrow_zero
      ((Order.succ_le_of_lt (Cardinal.cantor κ)).trans (le_ciSup Cardinal.bddAbove_of_small 1)) κ
  | succ m =>
    exact (erdosRado_bethSucc_partitionTheorem hκ m).mono_left
      ((Order.succ_le_of_lt (iterBeth_lt_iterBeth_succ κ m)).trans
        (le_ciSup Cardinal.bddAbove_of_small (m + 1)))

/-- **Countable-Target Corollary at `⨆ r, iterBeth κ r`**: `(⨆ r : ℕ, iterBeth κ r) → (ℵ₀)^n_κ`. -/
theorem erdosRado_beth_omega_aleph0 {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (n : ℕ) :
    CardPartitionArrow (⨆ r : ℕ, iterBeth κ r) ℵ₀ n κ :=
  (erdosRado_beth_omega_partitionTheorem hκ n).mono_right (hκ.trans (Order.le_succ κ))

/-- **Polarized Profile-Stabilization Stepping Theorem**: for `ℵ₀ ≤ μ`, a regular cardinal
`lam ≤ μ` with `lam ≤ κ₂`, and `1 ≤ θ < lam`, `binom((2^μ)⁺, κ₂) → binom((2^μ)⁺, lam)^{1,1}_θ`. -/
theorem polarizedPartitionArrow_twoPowSucc_profileStep {μ κ₂ lam θ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hlam : lam.IsRegular) (hlamμ : lam ≤ μ) (hlamκ₂ : lam ≤ κ₂)
    (hθ₀ : 1 ≤ θ) (hθ : θ < lam) :
    PolarizedPartitionArrow (Order.succ ((2 : Cardinal.{u}) ^ μ)) κ₂
      (Order.succ ((2 : Cardinal.{u}) ^ μ)) lam θ := by
  intro X₁ X₂ hX₁ hX₂ Θ hΘ c
  have hκ₁_reg : (Order.succ ((2 : Cardinal.{u}) ^ μ)).IsRegular :=
    Cardinal.isRegular_succ (hμ.trans (Cardinal.cantor μ).le)
  obtain ⟨Y₂, -, hY₂⟩ := Cardinal.le_mk_iff_exists_subset.mp
    (hlamκ₂.trans_eq ((Cardinal.mk_univ (α := X₂)).trans hX₂).symm)
  let prof : X₁ → (Y₂ → Θ) := fun x y ↦ c x y.1
  have hprof_card : #(Y₂ → Θ) ≤ (2 : Cardinal.{u}) ^ μ := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, hY₂, hΘ]
    calc θ ^ lam
        ≤ ((2 : Cardinal.{u}) ^ μ) ^ μ :=
          (Cardinal.power_le_power_right (hθ.le.trans (hlamμ.trans (Cardinal.cantor μ).le))).trans
            (Cardinal.power_le_power_left
              (Cardinal.aleph0_pos.trans_le (hμ.trans (Cardinal.cantor μ).le)).ne' hlamμ)
      _ = 2 ^ (μ * μ) := by rw [← Cardinal.power_mul]
      _ = 2 ^ μ := by rw [Cardinal.mul_eq_self hμ]
  have _ : Nonempty (Y₂ → Θ) :=
    ⟨fun _ ↦ (Cardinal.mk_ne_zero_iff.mp (hΘ ▸ (zero_lt_one.trans_le hθ₀).ne')).some⟩
  obtain ⟨f, hf⟩ := Cardinal.infinite_pigeonhole prof
    (hX₁.symm ▸ (hμ.trans (Cardinal.cantor μ).le).trans (Order.le_succ _))
    (by rw [hX₁, hκ₁_reg.cof_ord]; exact Order.lt_succ_iff.mpr hprof_card)
  have _ : Nonempty Θ := Cardinal.mk_ne_zero_iff.mp (hΘ ▸ (zero_lt_one.trans_le hθ₀).ne')
  obtain ⟨i, hi⟩ := Cardinal.infinite_pigeonhole f (hY₂.symm ▸ hlam.aleph0_le)
    (by rw [hΘ, hY₂, hlam.cof_ord]; exact hθ)
  refine ⟨i, prof ⁻¹' {f}, Subtype.val '' (f ⁻¹' {i}), hf.trans hX₁,
    by rw [Cardinal.mk_image_eq Subtype.val_injective, hi, hY₂], fun x hx y hy ↦ ?_⟩
  obtain ⟨y', hy', rfl⟩ := hy
  exact (congrFun (Set.mem_singleton_iff.mp hx) y').trans (Set.mem_singleton_iff.mp hy')

/-- **Polarized Stepping from Symmetric Pair Arrows**: if `ℵ₀ ≤ θ`, `ℵ₀ ≤ lam`, `ν < lam`, and
`CardPartitionArrow κ lam 2 θ`, then `PolarizedPartitionArrow κ κ ν lam θ`. -/
theorem polarizedPartitionArrow_of_cardPartitionArrow_two {κ lam ν θ : Cardinal.{u}}
    (hθ : ℵ₀ ≤ θ) (hlam : ℵ₀ ≤ lam) (hν : ν < lam)
    (harrow : CardPartitionArrow κ lam 2 θ) :
    PolarizedPartitionArrow κ κ ν lam θ := by
  classical
  intro X₁ X₂ hX₁ hX₂ Θ hΘ c
  obtain ⟨eX⟩ := Cardinal.eq.mp (hX₁.trans hX₂.symm)
  obtain ⟨eO⟩ := Cardinal.eq.mp (show #(κ.ord.ToType) = #X₁ by simp [hX₁])
  have hprod : #(Θ × Θ) = θ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, hΘ, Cardinal.mul_eq_self hθ]
  let d : {s : Finset X₁ // s.card = 2} → Θ × Θ := fun s ↦
    let S := s.1.image eO.symm
    let hS : S.Nonempty := Finset.card_pos.mp
      (by rw [Finset.card_image_of_injective _ eO.symm.injective, s.2]; decide)
    (c (eO (S.min' hS)) (eX (eO (S.max' hS))), c (eO (S.max' hS)) (eX (eO (S.min' hS))))
  obtain ⟨H, hH_card, hH_mono⟩ := harrow X₁ hX₁ (Θ × Θ) hprod d
  obtain ⟨⟨i₁, _⟩, hcol⟩ := Set.isMonochromatic_iff.mp hH_mono
  obtain ⟨φ, hφ_inj, hφ_mem, hφ_mono⟩ := exists_orderEmb_of_mk_eq eO.symm eO.symm.injective hH_card
  let α₀ : lam.ord.ToType :=
    Ordinal.ToType.mk ⟨ν.ord, Set.mem_Iio.mpr (Cardinal.ord_lt_ord.mpr hν)⟩
  let L₁ : Set lam.ord.ToType := Set.Iio α₀
  let L₂ : Set lam.ord.ToType := Set.Ici α₀
  have hL₁_card : #L₁ = ν := by
    let eν : ν.ord.ToType ≃ L₁ :=
      { toFun := fun x ↦ ⟨Ordinal.ToType.mk
          ⟨(Ordinal.ToType.mk.symm x).1,
            (Set.mem_Iio.mp (Ordinal.ToType.mk.symm x).2).trans (Cardinal.ord_lt_ord.mpr hν)⟩,
          Set.mem_Iio.mpr (Ordinal.ToType.mk.lt_iff_lt.mpr
            (Subtype.mk_lt_mk.mpr (Set.mem_Iio.mp (Ordinal.ToType.mk.symm x).2)))⟩
        invFun := fun y ↦ Ordinal.ToType.mk
          ⟨(Ordinal.ToType.mk.symm y.1).1, by
            have hlt : Ordinal.ToType.mk.symm y.1 < Ordinal.ToType.mk.symm α₀ :=
              Ordinal.ToType.mk.symm.lt_iff_lt.mpr (Set.mem_Iio.mp y.2)
            dsimp only [α₀] at hlt
            rw [OrderIso.symm_apply_apply] at hlt
            exact Set.mem_Iio.mpr hlt⟩
        left_inv := fun x ↦ by
          simp only [OrderIso.symm_apply_apply, Subtype.coe_eta, OrderIso.apply_symm_apply]
        right_inv := fun y ↦ by
          ext; simp only [OrderIso.symm_apply_apply, Subtype.coe_eta, OrderIso.apply_symm_apply] }
    rw [← Cardinal.mk_congr eν, Cardinal.mk_ord_toType]
  have hL₂_card : #L₂ = lam := by
    refine le_antisymm ((Cardinal.mk_set_le _).trans_eq (Cardinal.mk_ord_toType lam)) ?_
    by_contra! hlt
    have hsum : lam ≤ #L₁ + #L₂ := by
      calc lam = #(Set.univ : Set lam.ord.ToType) := by simp
        _ ≤ #(L₁ ∪ L₂ : Set lam.ord.ToType) :=
            Cardinal.mk_le_mk_of_subset fun x _ ↦ (lt_or_ge x α₀).imp id id
        _ ≤ #L₁ + #L₂ := Cardinal.mk_union_le _ _
    exact (Cardinal.add_lt_of_lt hlam (hL₁_card ▸ hν) hlt).not_ge hsum
  refine ⟨i₁, φ '' L₁, (eX ∘ φ) '' L₂,
    (Cardinal.mk_image_eq hφ_inj).trans hL₁_card,
    (Cardinal.mk_image_eq (eX.injective.comp hφ_inj)).trans hL₂_card, ?_⟩
  rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩
  have hlt : eO.symm (φ α) < eO.symm (φ β) :=
    hφ_mono ((Set.mem_Iio.mp hα).trans_le (Set.mem_Ici.mp hβ))
  let s : {s : Finset X₁ // s.card = 2} :=
    ⟨{φ α, φ β}, Finset.card_pair fun h ↦ hlt.ne (congrArg eO.symm h)⟩
  have hs_sub : (s.1 : Set X₁) ⊆ H := fun z hz ↦
    (Finset.mem_insert.mp (Finset.mem_coe.mp hz)).elim (· ▸ hφ_mem α)
      fun hz' ↦ Finset.mem_singleton.mp hz' ▸ hφ_mem β
  obtain ⟨hmin, hmax⟩ := finset_pair_min_max eO.symm hlt
  have hd_eq : d s = (c (φ α) (eX (φ β)), c (φ β) (eX (φ α))) := by
    dsimp only [d]; rw [hmin, hmax, eO.apply_symm_apply, eO.apply_symm_apply]
  exact congrArg Prod.fst (hd_eq ▸ hcol s hs_sub)

/-- **Polarized Erdős–Rado Pair Theorem**: for every infinite `κ`,
`binom((2^κ)⁺, (2^κ)⁺) → binom(κ, κ⁺)^{1,1}_κ`. -/
theorem polarizedPartitionArrow_erdosRado_step {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    PolarizedPartitionArrow (Order.succ ((2 : Cardinal.{u}) ^ κ))
      (Order.succ ((2 : Cardinal.{u}) ^ κ)) κ (Order.succ κ) κ :=
  polarizedPartitionArrow_of_cardPartitionArrow_two hκ (hκ.trans (Order.le_succ κ))
    (Order.lt_succ κ) (by simpa [iterBeth_succ, iterBeth_zero] using
      erdosRado_bethSucc_partitionTheorem hκ 1)

/-- **Polarized Continuum-Successor Theorem**:
`binom((2^ℵ₀)⁺, (2^ℵ₀)⁺) → binom(ℵ₀, ℵ₁)^{1,1}_{ℵ₀}`. -/
theorem polarizedPartitionArrow_continuumSucc_aleph0_aleph1 :
    PolarizedPartitionArrow.{u} (Order.succ (2 ^ ℵ₀)) (Order.succ (2 ^ ℵ₀)) ℵ₀ ℵ₁ ℵ₀ := by
  rw [← Cardinal.succ_aleph0]; exact polarizedPartitionArrow_erdosRado_step le_rfl

end ErdosRadoSteppingUp

/-! ## Section 3: Sierpiński Negative Relations and First-Difference Obstructions -/

section SierpinskiNegativeRelations

private def lexLt {I : Type u} [LinearOrder I] (f g : I → Bool) : Prop :=
  ∃ i : I, (∀ j < i, f j = g j) ∧ f i = false ∧ g i = true

private lemma lexLt_irrefl {I : Type u} [LinearOrder I] (f : I → Bool) : ¬ lexLt f f := by
  rintro ⟨i, -, h1, h2⟩; rw [h1] at h2; exact Bool.noConfusion h2

private lemma lexLt_total_of_ne {I : Type u} [LinearOrder I] [WellFoundedLT I]
    {f g : I → Bool} (hne : f ≠ g) : lexLt f g ∨ lexLt g f := by
  have hex : {k : I | f k ≠ g k}.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hne (funext fun k ↦ by_contra fun hk ↦ (Set.eq_empty_iff_forall_notMem.mp hemp) k hk)
  let i := WellFounded.min wellFounded_lt {k : I | f k ≠ g k} hex
  have hi_mem : f i ≠ g i := WellFounded.min_mem wellFounded_lt _ hex
  have hi_min : ∀ j < i, f j = g j := fun j hj ↦ by
    by_contra hjne; exact not_lt_of_ge (WellFoundedLT.min_le (s := {k : I | f k ≠ g k}) hjne) hj
  cases hfi : f i <;> cases hgi : g i
  · exact False.elim (hi_mem (hfi.trans hgi.symm))
  · exact Or.inl ⟨i, hi_min, hfi, hgi⟩
  · exact Or.inr ⟨i, fun j hj ↦ (hi_min j hj).symm, hgi, hfi⟩
  · exact False.elim (hi_mem (hfi.trans hgi.symm))

private lemma lexLt_not_iff {I : Type u} [LinearOrder I] (f g : I → Bool) :
    lexLt (fun i ↦ !(f i)) (fun i ↦ !(g i)) ↔ lexLt g f := by
  constructor
  · rintro ⟨i, hpre, hf, hg⟩
    refine ⟨i, fun j hj ↦ ?_, ?_, ?_⟩
    · have := hpre j hj; cases hfj : f j <;> cases hgj : g j <;> simp_all
    · cases hgi : g i <;> simp_all
    · cases hfi : f i <;> simp_all
  · rintro ⟨i, hpre, hg, hf⟩
    refine ⟨i, fun j hj ↦ ?_, by simp [hf], by simp [hg]⟩
    dsimp only; rw [hpre j hj]

private lemma exists_strict_upper_bound_of_regular {μ : Cardinal.{u}} (hμ : μ.IsRegular)
    {ι : Type u} (hι : #ι < μ) (g : ι → μ.ord.ToType) :
    ∃ b : μ.ord.ToType, ∀ i : ι, g i < b := by
  by_contra! hall
  have hle := Order.cof_le (fun b ↦ let ⟨i, hi⟩ := hall b; ⟨g i, Set.mem_range_self i, hi⟩)
  rw [Ordinal.cof_toType, hμ.cof_ord] at hle
  exact (hle.trans Cardinal.mk_range_le).not_gt hι

private lemma no_strict_lex_chain_of_succ {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (h : (Order.succ κ).ord.ToType → (κ.ord.ToType → Bool))
    (hmono : ∀ α β : (Order.succ κ).ord.ToType, α < β → lexLt (h α) (h β)) : False := by
  classical
  let I := κ.ord.ToType
  let Ω := (Order.succ κ).ord.ToType
  have hreg : (Order.succ κ).IsRegular := Cardinal.isRegular_succ hκ
  have hI_lt : #I < Order.succ κ := by rw [Cardinal.mk_ord_toType]; exact Order.lt_succ κ
  let P : I → Ω → Prop := fun i γᵢ ↦ ∀ α β, γᵢ ≤ α → α ≤ β → h α i = h β i
  let step : ∀ (i : I), (∀ j : I, j < i → {γ : Ω // P j γ}) → {γ : Ω // P i γ} :=
    fun i rec ↦ by
      have hex_δ : ∃ δ : Ω, ∀ j : {j : I // j < i}, (rec j.1 j.2).1 < δ :=
        exists_strict_upper_bound_of_regular hreg ((Cardinal.mk_subtype_le _).trans_lt hI_lt)
          (fun j ↦ (rec j.1 j.2).1)
      let δ := hex_δ.choose
      have hδ := hex_δ.choose_spec
      have hbool_mono : ∀ ⦃α β : Ω⦄, δ ≤ α → α < β → h α i = true → h β i = true := by
        intro α β hδα hαβ hαt
        obtain ⟨k, hpre, hαk, hβk⟩ := hmono α β hαβ
        rcases lt_trichotomy k i with hki | rfl | hik
        · have heq := (rec k hki).2 α β ((hδ ⟨k, hki⟩).le.trans hδα) hαβ.le
          rw [hαk, hβk] at heq; exact False.elim (Bool.noConfusion heq)
        · rw [hαt] at hαk; exact False.elim (Bool.noConfusion hαk)
        · rw [← hpre i hik, hαt]
      by_cases hex_true : ∃ γ₀ : Ω, δ ≤ γ₀ ∧ h γ₀ i = true
      · refine ⟨hex_true.choose, fun α β hγα hαβ ↦ ?_⟩
        have hαt : h α i = true := hγα.eq_or_lt.elim (· ▸ hex_true.choose_spec.2)
          fun hlt ↦ hbool_mono hex_true.choose_spec.1 hlt hex_true.choose_spec.2
        have hβt : h β i = true := hαβ.eq_or_lt.elim (· ▸ hαt)
          fun hlt ↦ hbool_mono (hex_true.choose_spec.1.trans hγα) hlt hαt
        rw [hαt, hβt]
      · push Not at hex_true
        refine ⟨δ, fun α β hδα hαβ ↦ ?_⟩
        rw [Bool.eq_false_iff.mpr (hex_true α hδα),
          Bool.eq_false_iff.mpr (hex_true β (hδα.trans hαβ))]
  let stab : ∀ i : I, {γ : Ω // P i γ} := WellFounded.fix wellFounded_lt step
  have h1_lt : #(ULift.{u} Unit) < Order.succ κ := by
    simpa using Cardinal.one_lt_aleph0.trans_le (hκ.trans (Order.le_succ κ))
  obtain ⟨α, hα⟩ := exists_strict_upper_bound_of_regular hreg hI_lt (fun i : I ↦ (stab i).1)
  obtain ⟨β, hβ⟩ := exists_strict_upper_bound_of_regular hreg h1_lt (fun _ : ULift.{u} Unit ↦ α)
  have heq : h α = h β := funext fun i ↦ (stab i).2 α β (hα i).le (hβ ⟨()⟩).le
  exact lexLt_irrefl (h β) (heq ▸ hmono α β (hβ ⟨()⟩))

/-- **Sierpiński's Negative Partition Relation (`2^κ ↛ (κ⁺)²_2`)**: for every infinite cardinal
`κ : Cardinal.{u}`, there exists a `2`-coloring of pairs of a set of size `2^κ` with no
monochromatic subset of size `κ⁺`. -/
theorem sierpinski_twoPow_partition_negative {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ¬ CardPartitionArrow (2 ^ κ) (Order.succ κ) 2 2 := by
  classical
  intro h
  let X := κ.ord.ToType → Bool
  let Θ := ULift.{u} (Fin 2)
  have hX : #X = 2 ^ κ := by rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_ord_toType]; simp
  have hΘ : #Θ = 2 := by simp [Θ]
  obtain ⟨eW⟩ := Cardinal.eq.mp (show #X = #((2 ^ κ : Cardinal.{u}).ord.ToType) by simp [hX])
  let c : {s : Finset X // s.card = 2} → Θ := fun s ↦
    let S := s.1.image eW
    let hS : S.Nonempty := Finset.card_pos.mp
      (by rw [Finset.card_image_of_injective _ eW.injective, s.2]; decide)
    if lexLt (eW.symm (S.min' hS)) (eW.symm (S.max' hS)) then ULift.up 0 else ULift.up 1
  obtain ⟨H, hH_card, hH_mono⟩ := h X hX Θ hΘ c
  obtain ⟨col, hcol⟩ := Set.isMonochromatic_iff.mp hH_mono
  obtain ⟨hseq, -, hseq_mem, hseq_wo⟩ := exists_orderEmb_of_mk_eq eW eW.injective hH_card
  have hc_eval : ∀ {α β}, (hαβ : α < β) →
      c ⟨{hseq α, hseq β}, Finset.card_pair fun heq ↦ (hseq_wo hαβ).ne (congrArg eW heq)⟩ =
        if lexLt (hseq α) (hseq β) then ULift.up 0 else ULift.up 1 := by
    intro α β hαβ
    obtain ⟨hmin, hmax⟩ := finset_pair_min_max eW (hseq_wo hαβ)
    dsimp only [c]; rw [hmin, hmax, eW.symm_apply_apply, eW.symm_apply_apply]
  have hseq_c : ∀ {α β}, (hαβ : α < β) →
      c ⟨{hseq α, hseq β}, Finset.card_pair fun heq ↦ (hseq_wo hαβ).ne (congrArg eW heq)⟩ =
        col := fun hαβ ↦ hcol _ fun z hz ↦
    (Finset.mem_insert.mp (Finset.mem_coe.mp hz)).elim (· ▸ hseq_mem _)
      fun hz' ↦ Finset.mem_singleton.mp hz' ▸ hseq_mem _
  rcases col with ⟨col⟩
  fin_cases col
  · refine no_strict_lex_chain_of_succ hκ hseq fun α β hαβ ↦ ?_
    have hev := (hc_eval hαβ).symm.trans (hseq_c hαβ)
    by_contra hnot
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hev
    exact Fin.zero_ne_one (ULift.up.inj hev).symm
  · refine no_strict_lex_chain_of_succ hκ (fun α i ↦ !(hseq α i)) fun α β hαβ ↦ ?_
    rw [lexLt_not_iff]
    have hev := (hc_eval hαβ).symm.trans (hseq_c hαβ)
    have hnot : ¬ lexLt (hseq α) (hseq β) := fun hl ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h] at hev
      exact Fin.zero_ne_one (ULift.up.inj hev)
    exact (lexLt_total_of_ne fun heq ↦ (hseq_wo hαβ).ne (congrArg eW heq)).resolve_left hnot

/-- **Sierpiński's Continuum Negative Partition Relation (`2^ℵ₀ ↛ (ℵ₁)²_2`)**. -/
theorem sierpinski_continuum_partition_negative :
    ¬ CardPartitionArrow.{u} (2 ^ ℵ₀) ℵ₁ 2 2 := by
  rw [← Cardinal.succ_aleph0]
  exact sierpinski_twoPow_partition_negative (le_rfl : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀)

/-- **Sierpiński's Theorem on `ℝ` (`𝔠 ↛ (ℵ₁)²_2`)**: there exists a `2`-coloring of `2`-element
subsets of `ℝ` (comparing the standard order `<` on `ℝ` against a well-ordering) with no
monochromatic subset of cardinality `ℵ₁`. -/
theorem sierpinskiColoring_continuumPairs_negative :
    ∃ c : {s : Finset ℝ // s.card = 2} → Fin 2,
      ∀ H : Set ℝ, #H = ℵ₁ → ¬ Set.IsMonochromatic 2 c H := by
  classical
  obtain ⟨eW⟩ := Cardinal.eq.mp
    (show #ℝ = #(Cardinal.continuum.ord.ToType) by rw [Cardinal.mk_real, Cardinal.mk_ord_toType])
  let c : {s : Finset ℝ // s.card = 2} → Fin 2 := fun s ↦
    let hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
    if eW (s.1.min' hne) < eW (s.1.max' hne) then 0 else 1
  refine ⟨c, fun H hH hmono ↦ ?_⟩
  obtain ⟨col, hcol⟩ := Set.isMonochromatic_iff.mp hmono
  obtain ⟨f, -, hf_mem, hf_wo⟩ := exists_orderEmb_of_mk_eq eW eW.injective hH
  have h_no_strictMono : ∀ u : (ℵ₁ : Cardinal.{0}).ord.ToType → ℝ, ¬ StrictMono u := by
    intro u hu
    have hlim : Order.IsSuccLimit (ℵ₁ : Cardinal.{0}).ord :=
      Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le
    let succOrd : (ℵ₁ : Cardinal.{0}).ord.ToType → (ℵ₁ : Cardinal.{0}).ord.ToType := fun α ↦
      Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm α).1 + 1,
        hlim.add_one_lt (Ordinal.ToType.mk.symm α).2⟩
    have hlt_succ : ∀ α, α < succOrd α := fun α ↦ by
      rw [← Ordinal.ToType.mk.symm.lt_iff_lt]
      dsimp only [succOrd]
      rw [OrderIso.symm_apply_apply]
      change (Ordinal.ToType.mk.symm α).1 < (Ordinal.ToType.mk.symm α).1 + 1
      exact Order.lt_add_one_iff.mpr le_rfl
    have hsucc_le : ∀ {α β}, α < β → succOrd α ≤ β := fun {α β} hαβ ↦ by
      rw [← Ordinal.ToType.mk.symm.le_iff_le]
      dsimp only [succOrd]
      rw [OrderIso.symm_apply_apply]
      change (Ordinal.ToType.mk.symm α).1 + 1 ≤ (Ordinal.ToType.mk.symm β).1
      have hlt : (Ordinal.ToType.mk.symm α).1 < (Ordinal.ToType.mk.symm β).1 :=
        Ordinal.ToType.mk.symm.lt_iff_lt.mpr hαβ
      exact Order.add_one_le_iff.mpr hlt
    choose q hq_left hq_right using fun α ↦ exists_rat_btwn (hu (hlt_succ α))
    have hq_inj : Injective q := fun α₁ α₂ hq ↦
      (lt_trichotomy α₁ α₂).elim
        (fun h12 ↦ False.elim (lt_irrefl _ <|
          hq ▸ (hq_right α₁).trans_le ((hu.monotone (hsucc_le h12)).trans (hq_left α₂).le)))
        (fun h ↦ h.elim id fun h21 ↦ False.elim (lt_irrefl _ <|
          hq ▸ (hq_right α₂).trans_le ((hu.monotone (hsucc_le h21)).trans (hq_left α₁).le)))
    have hle_rat : #((ℵ₁ : Cardinal.{0}).ord.ToType) ≤ #ℚ := Cardinal.mk_le_of_injective hq_inj
    rw [Cardinal.mk_ord_toType, Cardinal.mk_eq_aleph0 ℚ] at hle_rat
    exact Cardinal.aleph0_lt_aleph_one.not_ge hle_rat
  have hreal_c : ∀ {x y : ℝ}, (hxy : x < y) →
      c ⟨{x, y}, Finset.card_pair (ne_of_lt hxy)⟩ = if eW x < eW y then 0 else 1 := by
    intro x y hxy
    obtain ⟨hmin, hmax⟩ := finset_pair_min_max id hxy
    simp only [Finset.image_id, id_eq] at hmin hmax
    dsimp only [c]; rw [hmin, hmax]
  fin_cases col
  · refine h_no_strictMono f fun α β hαβ ↦ ?_
    rcases lt_trichotomy (f α) (f β) with hlt | heq | hgt
    · exact hlt
    · exact False.elim ((hf_wo hαβ).ne (congrArg eW heq))
    · have hc0 : c ⟨{f β, f α}, Finset.card_pair hgt.ne⟩ = 0 := hcol _ fun z hz ↦
        (Finset.mem_insert.mp (Finset.mem_coe.mp hz)).elim (· ▸ hf_mem β)
          fun hz' ↦ Finset.mem_singleton.mp hz' ▸ hf_mem α
      have heval : c ⟨{f β, f α}, Finset.card_pair hgt.ne⟩ =
          if eW (f β) < eW (f α) then 0 else 1 := hreal_c hgt
      rw [hc0, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hf_wo hαβ).le)] at heval
      exact False.elim (Fin.zero_ne_one heval)
  · refine h_no_strictMono (fun α ↦ - f α) fun α β hαβ ↦ ?_
    rw [neg_lt_neg_iff]
    rcases lt_trichotomy (f β) (f α) with hlt | heq | hgt
    · exact hlt
    · exact False.elim ((hf_wo hαβ).ne (congrArg eW heq.symm))
    · have hc1 : c ⟨{f α, f β}, Finset.card_pair hgt.ne⟩ = 1 := hcol _ fun z hz ↦
        (Finset.mem_insert.mp (Finset.mem_coe.mp hz)).elim (· ▸ hf_mem α)
          fun hz' ↦ Finset.mem_singleton.mp hz' ▸ hf_mem β
      have heval : c ⟨{f α, f β}, Finset.card_pair hgt.ne⟩ =
          if eW (f α) < eW (f β) then 0 else 1 := hreal_c hgt
      rw [hc1, ite_eq_left_iff.mpr fun h ↦ absurd (hf_wo hαβ) h] at heval
      exact False.elim (Fin.zero_ne_one heval.symm)

/-- **First-Difference Negative Relation (`2^κ ↛ (3)²_κ`)**: for every cardinal `κ`, there exists
a `κ`-coloring of pairs of a set of size `2^κ` with no monochromatic `3`-subset. -/
theorem firstDifference_twoPow_partition_negative {κ : Cardinal.{u}} :
    ¬ CardPartitionArrow (2 ^ κ) 3 2 κ := by
  classical
  intro h
  let I := κ.ord.ToType
  let X := I → Bool
  have hX : #X = 2 ^ κ := by rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_ord_toType]; simp
  have hI : #I = κ := Cardinal.mk_ord_toType κ
  let diffSet : {s : Finset X // s.card = 2} → Set I := fun s ↦
    {i : I | ∃ f ∈ s.1, ∃ g ∈ s.1, f i ≠ g i}
  have hdiff_ne : ∀ s : {s : Finset X // s.card = 2}, (diffSet s).Nonempty := by
    intro s; obtain ⟨f, g, hfg, hseq⟩ := Finset.card_eq_two.mp s.2
    obtain ⟨i, hi⟩ : ∃ i : I, f i ≠ g i := by by_contra! hall; exact hfg (funext hall)
    exact ⟨i, f, hseq ▸ Finset.mem_insert_self f {g},
      g, hseq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self g), hi⟩
  let c : {s : Finset X // s.card = 2} → I := fun s ↦
    WellFounded.min wellFounded_lt (diffSet s) (hdiff_ne s)
  obtain ⟨H, hH_card, hH_mono⟩ := h X hX I hI c
  obtain ⟨i₀, hi₀⟩ := Set.isMonochromatic_iff.mp hH_mono
  obtain ⟨e3⟩ := Cardinal.eq.mp (show #(ULift.{u} (Fin 3)) = #H by simp [hH_card])
  have pair_diff : ∀ {a b : H}, a ≠ b → a.1 i₀ ≠ b.1 i₀ := by
    intro a b hab
    let s : {s : Finset X // s.card = 2} :=
      ⟨{a.1, b.1}, Finset.card_pair fun heq ↦ hab (Subtype.ext heq)⟩
    have hs_sub : (s.1 : Set X) ⊆ H := fun z hz ↦
      (Finset.mem_insert.mp (Finset.mem_coe.mp hz)).elim (· ▸ a.2)
        fun hz' ↦ Finset.mem_singleton.mp hz' ▸ b.2
    have hi₀_mem : i₀ ∈ diffSet s :=
      hi₀ s hs_sub ▸ WellFounded.min_mem wellFounded_lt (diffSet s) (hdiff_ne s)
    obtain ⟨u, hu, v, hv, huv⟩ := hi₀_mem
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact False.elim (huv rfl)
    · exact huv
    · exact huv.symm
    · exact False.elim (huv rfl)
  have d01 := pair_diff (a := e3 ⟨0⟩) (b := e3 ⟨1⟩)
    (fun heq ↦ absurd (ULift.up.inj (e3.injective heq)) (by decide))
  have d12 := pair_diff (a := e3 ⟨1⟩) (b := e3 ⟨2⟩)
    (fun heq ↦ absurd (ULift.up.inj (e3.injective heq)) (by decide))
  have d02 := pair_diff (a := e3 ⟨0⟩) (b := e3 ⟨2⟩)
    (fun heq ↦ absurd (ULift.up.inj (e3.injective heq)) (by decide))
  cases h0 : (e3 ⟨0⟩).1 i₀ <;> cases h1 : (e3 ⟨1⟩).1 i₀ <;> cases h2 : (e3 ⟨2⟩).1 i₀
  all_goals simp_all

/-- **First-Difference Continuum Obstruction (`2^ℵ₀ ↛ (3)²_{ℵ₀}`)**. -/
theorem firstDifference_continuum_partition_negative :
    ¬ CardPartitionArrow.{u} (2 ^ ℵ₀) 3 2 ℵ₀ :=
  firstDifference_twoPow_partition_negative

/-- **First-Difference Witness on `ℝ` (`𝔠 ↛ (3)²_{ℵ₀}`)**: there is a countable coloring of
pairs of reals with no monochromatic `3`-element subset. -/
theorem firstDifference_real_negative :
    ∃ c : {s : Finset ℝ // s.card = 2} → ℕ,
      ∀ H : Set ℝ, #H = 3 → ¬ Set.IsMonochromatic 2 c H := by
  by_contra! hall; apply firstDifference_continuum_partition_negative.{0}
  intro X hX Θ hΘ c
  obtain ⟨eX⟩ := Cardinal.eq.mp (show #X =
    #ℝ by rw [hX, Cardinal.mk_real, Cardinal.two_power_aleph0])
  obtain ⟨eΘ⟩ := Cardinal.eq.mp (show #Θ = #ℕ by rw [hΘ, Cardinal.mk_nat])
  let cR : {s : Finset ℝ // s.card = 2} → ℕ := fun s ↦
    eΘ (c ⟨s.1.map eX.symm.toEmbedding, by rw [Finset.card_map, s.2]⟩)
  obtain ⟨HR, hHR_card, hHR_mono⟩ := hall cR
  obtain ⟨k, hk⟩ := Set.isMonochromatic_iff.mp hHR_mono
  refine ⟨eX.symm '' HR, (Cardinal.mk_image_eq eX.symm.injective).trans hHR_card,
    Set.isMonochromatic_iff.mpr ⟨eΘ.symm k, fun s hs ↦ ?_⟩⟩
  let sR : {s : Finset ℝ // s.card = 2} :=
    ⟨s.1.map eX.toEmbedding, by rw [Finset.card_map, s.2]⟩
  have hsR_sub : (sR.1 : Set ℝ) ⊆ HR := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    obtain ⟨y', hy', hyx⟩ := hs hx; simpa [← hyx] using hy'
  have hs_eq : s = ⟨sR.1.map eX.symm.toEmbedding, by rw [Finset.card_map, sR.2]⟩ :=
    Subtype.ext (by ext x; simp [sR])
  have hk_eq := hk sR hsR_sub
  dsimp only [cR] at hk_eq; rw [← hs_eq] at hk_eq
  exact (eΘ.symm_apply_eq.mpr hk_eq.symm).symm

end SierpinskiNegativeRelations

end

end PaperLib.SetTheory.Ramsey
