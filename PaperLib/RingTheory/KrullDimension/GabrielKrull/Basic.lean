module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Int.Basic
import Mathlib.SetTheory.Ordinal.Family

/-!
# Transfinite Poset Deviation and Gabriel–Rentschler Krull Dimension

This module develops the transfinite poset deviation introduced by Gabriel and Rentschler and its
specialization to the Gabriel–Rentschler Krull dimension of modules and rings over arbitrary
(not necessarily commutative) semirings and rings, following J. C. McConnell and J. C. Robson,
*Noncommutative Noetherian Rings*, Chapter 6 (§§6.1–6.2), and C. Năstăsescu and
F. Van Oystaeyen, *Dimensions of Ring Theory*, Chapter I:

1. **Gabriel–Rentschler poset deviation (`Order.HasGabrielDeviationLE`,
   `Order.HasGabrielDeviation`, `Order.gabrielDeviation`)**:
   - Transfinite recursion over `WithBot Ordinal.{w}` measuring descending-chain interval factors,
     with base characterization at `⊥`, ordinal unfolding at `(β : Ordinal.{w})`, monotonicity in
     the ordinal bound, characterization at `0` via `WellFoundedLT`, transfer along monotone
     strictly increasing maps and order embeddings, cross-universe existence transfer, `OrderIso`
     invariance, and concrete evaluations on `ℕ` (`0`) and `ℕᵒᵈ` (`1`).
2. **Gabriel–Rentschler Krull dimension of modules and rings (`Module.HasGabrielKrullDimLE`,
   `Module.HasGabrielKrullDim`, `Module.gabrielKrullDim`, `Ring.HasLeftGabrielKrullDim`,
   `Ring.leftGabrielKrullDim`)**:
   - Subsingleton (`⊥`) and Artinian (`0`) characterizations, functoriality along injective and
     surjective linear maps (submodules and quotients), invariance under `LinearEquiv` and
     `RingEquiv`, and the canonical interval–subquotient order isomorphism
     `Submodule.quotientComapSubtypeOrderIso` between `Set.Icc N L` and
     `Submodule R (↥L ⧸ N.comap L.subtype)` yielding the McConnell–Robson §6.2.2 descending
     subquotient characterization.
3. **Submodule–quotient exactness, Noetherian existence, and `ℤ` benchmarks**:
   - Exact-sequence maximum law (`Module.gabrielKrullDim_eq_max_quotient`, McConnell–Robson
     Lemma 6.2.4), binary product formula `Module.gabrielKrullDim_prod`, universal existence of
     Gabriel–Rentschler Krull dimension for left Noetherian modules and rings (McConnell–Robson
     Lemma 6.2.5), and exact evaluations `Ring.leftGabrielKrullDim ℤ = 1` and
     `Module.gabrielKrullDim ℤ (ℤ × ℤ) = 1`.

## Main declarations

* `PaperLib.Order.HasGabrielDeviationLE`, `PaperLib.Order.hasGabrielDeviationLE_bot_iff`,
  `PaperLib.Order.hasGabrielDeviationLE_coe_iff`, `PaperLib.Order.HasGabrielDeviationLE.mono`,
  `PaperLib.Order.HasGabrielDeviation`, `PaperLib.Order.gabrielDeviation`,
  `PaperLib.Order.hasGabrielDeviationLE_zero_iff`,
  `PaperLib.Order.HasGabrielDeviationLE.of_monotone_of_strictMono`,
  `PaperLib.Order.HasGabrielDeviationLE.of_strictMono`,
  `PaperLib.OrderEmbedding.hasGabrielDeviationLE`, `PaperLib.OrderEmbedding.gabrielDeviation_le`,
  `PaperLib.OrderIso.hasGabrielDeviationLE_iff`, `PaperLib.OrderIso.hasGabrielDeviation_iff`,
  `PaperLib.OrderIso.gabrielDeviation_eq`
* `PaperLib.Module.HasGabrielKrullDimLE`, `PaperLib.Module.HasGabrielKrullDim`,
  `PaperLib.Module.gabrielKrullDim`, `PaperLib.Module.gabrielKrullDim_ne_top_iff`,
  `PaperLib.Ring.HasLeftGabrielKrullDim`, `PaperLib.Ring.leftGabrielKrullDim`
* `PaperLib.Submodule.quotientComapSubtypeOrderIso`,
  `PaperLib.Module.hasGabrielKrullDimLE_coe_iff_quotient`,
  `PaperLib.Module.hasGabrielKrullDimLE_coe_iff_antitone_quotient`,
  `PaperLib.Module.hasGabrielKrullDimLE_bot_iff`,
  `PaperLib.Module.hasGabrielKrullDimLE_zero_iff`, `PaperLib.Module.gabrielKrullDim_eq_zero_iff`,
  `PaperLib.LinearEquiv.hasGabrielKrullDimLE_iff`, `PaperLib.LinearEquiv.hasGabrielKrullDim_iff`,
  `PaperLib.LinearEquiv.gabrielKrullDim_eq`, `PaperLib.RingEquiv.hasGabrielKrullDimLE_iff`,
  `PaperLib.RingEquiv.hasLeftGabrielKrullDim_iff`, `PaperLib.RingEquiv.leftGabrielKrullDim_eq`,
  `PaperLib.Submodule.hasGabrielKrullDimLE`, `PaperLib.Module.HasGabrielKrullDim.of_injective`,
  `PaperLib.Module.HasGabrielKrullDim.of_surjective`
* `PaperLib.Module.hasGabrielKrullDimLE_iff_submodule_and_quotient`,
  `PaperLib.Module.hasGabrielKrullDim_iff_submodule_and_quotient`,
  `PaperLib.Module.gabrielKrullDim_eq_max_quotient`, `PaperLib.Module.gabrielKrullDim_prod`,
  `PaperLib.Module.hasGabrielKrullDim_of_isNoetherian`,
  `PaperLib.Ring.hasLeftGabrielKrullDim_of_isNoetherianRing`,
  `PaperLib.Int.hasLeftGabrielKrullDim`, `PaperLib.Int.leftGabrielKrullDim_eq_one`,
  `PaperLib.Int.gabrielKrullDim_prod_eq_one`
-/

public section

universe u u' v v' w w'

namespace PaperLib

/-! ### 1. Transfinite Poset Deviation of Gabriel and Rentschler -/

namespace Order

/-- Transfinite **Gabriel–Rentschler poset deviation bound** $\mathrm{dev}(\alpha) \le \gamma$ for a
preordered set $\alpha$ in universe `w` and $\gamma \in \mathrm{WithBot}\;\mathrm{Ordinal}.\{w\}$:
* at $\gamma = \bot$, every $a \le b$ in $\alpha$ satisfies $b \le a$ ($\alpha$ is trivial);
* at $\gamma = (\beta : \mathrm{Ordinal})$, for every descending chain $c : \mathbb{N} \to_o
  \alpha^{\mathrm{od}}$, all sufficiently large interval factors $[c(n + 1), c(n)]$ have deviation
  strictly below $\beta$. -/
@[expose]
def HasGabrielDeviationLE (α : Type w) [Preorder α] (γ : WithBot Ordinal.{w}) : Prop :=
  WellFounded.fix (C := fun _ ↦ ∀ (β : Type w) [Preorder β], Prop) wellFounded_lt
    (fun δ ih ↦
      δ.recBotCoe
        (C := fun δ ↦
          (∀ (η : WithBot Ordinal.{w}), η < δ → ∀ (β : Type w) [Preorder β], Prop) →
            ∀ (β : Type w) [Preorder β], Prop)
        (fun _ β _ ↦ ∀ a b : β, a ≤ b → b ≤ a)
        (fun (ξ : Ordinal.{w}) ih β _ ↦
          ∀ c : ℕ →o βᵒᵈ, ∃ N : ℕ, ∀ n ≥ N, ∃ η : WithBot Ordinal.{w},
            ∃ hη : @LT.lt (WithBot Ordinal.{w}) _ η ↑ξ,
              ih η hη (Set.Icc (OrderDual.ofDual (c (n + 1))) (OrderDual.ofDual (c n))))
        ih)
    γ α

/-- Base unfolding of `PaperLib.Order.HasGabrielDeviationLE` at `⊥`. -/
@[grind =]
theorem hasGabrielDeviationLE_bot_iff {α : Type w} [Preorder α] :
    HasGabrielDeviationLE α ⊥ ↔ ∀ a b : α, a ≤ b → b ≤ a := by
  dsimp only [HasGabrielDeviationLE]
  rw [WellFounded.fix_eq, WithBot.recBotCoe_bot]

/-- Transfinite unfolding of `PaperLib.Order.HasGabrielDeviationLE` at `(β : Ordinal.{w})`. -/
@[grind =]
theorem hasGabrielDeviationLE_coe_iff {α : Type w} [Preorder α] (β : Ordinal.{w}) :
    HasGabrielDeviationLE α (β : WithBot Ordinal.{w}) ↔
      ∀ c : ℕ →o αᵒᵈ, ∃ N : ℕ, ∀ n ≥ N, ∃ δ < (β : WithBot Ordinal.{w}),
        HasGabrielDeviationLE
          (Set.Icc (OrderDual.ofDual (c (n + 1))) (OrderDual.ofDual (c n))) δ := by
  dsimp only [HasGabrielDeviationLE]
  rw [WellFounded.fix_eq, WithBot.recBotCoe_coe]
  simp only [exists_prop]

/-- Upper-bound monotonicity of `Order.HasGabrielDeviationLE`: if $\gamma_1 \le \gamma_2$ and
$\mathrm{dev}(\alpha) \le \gamma_1$, then $\mathrm{dev}(\alpha) \le \gamma_2$. -/
theorem HasGabrielDeviationLE.mono {α : Type w} [Preorder α] {γ₁ γ₂ : WithBot Ordinal.{w}}
    (h : γ₁ ≤ γ₂) (hα : HasGabrielDeviationLE α γ₁) : HasGabrielDeviationLE α γ₂ := by
  cases γ₁ with
  | bot =>
    cases γ₂ with
    | bot => exact hα
    | coe β₂ =>
      rw [hasGabrielDeviationLE_bot_iff] at hα
      rw [hasGabrielDeviationLE_coe_iff]
      refine fun c ↦ ⟨0, fun n _ ↦ ⟨⊥, WithBot.bot_lt_coe β₂, ?_⟩⟩
      rw [hasGabrielDeviationLE_bot_iff]
      exact fun u v huv ↦ hα u.1 v.1 huv
  | coe β₁ =>
    cases γ₂ with
    | bot => exact absurd h (not_le_of_gt (WithBot.bot_lt_coe β₁))
    | coe β₂ =>
      rw [hasGabrielDeviationLE_coe_iff] at hα ⊢
      intro c
      obtain ⟨N, hN⟩ := hα c
      exact ⟨N, fun n hn ↦ let ⟨δ, hδ, hIcc⟩ := hN n hn; ⟨δ, hδ.trans_le h, hIcc⟩⟩

/-- On a partially ordered set $\alpha$, $\mathrm{dev}(\alpha) \le \bot$ holds if and only if
$a \le b \implies a = b$ for all $a, b \in \alpha$. -/
theorem hasGabrielDeviationLE_bot_iff_eq {α : Type w} [PartialOrder α] :
    HasGabrielDeviationLE α ⊥ ↔ ∀ a b : α, a ≤ b → a = b := by
  rw [hasGabrielDeviationLE_bot_iff]
  exact ⟨fun h a b hab ↦ le_antisymm hab (h a b hab), fun h a b hab ↦ (h a b hab).ge⟩

/-- On a bounded partially ordered set $\alpha$, $\mathrm{dev}(\alpha) \le \bot$ holds if and only
if $\alpha$ is a subsingleton. -/
theorem hasGabrielDeviationLE_bot_iff_subsingleton {α : Type w} [PartialOrder α] [BoundedOrder α] :
    HasGabrielDeviationLE α ⊥ ↔ Subsingleton α := by
  rw [hasGabrielDeviationLE_bot_iff_eq]
  refine ⟨fun h ↦ subsingleton_of_bot_eq_top (h ⊥ ⊤ bot_le), fun _ _ _ _ ↦ Subsingleton.elim _ _⟩

/-- For $y \le x$ in a preordered set $\alpha$, the closed interval $[y, x]$ has deviation at most
$\bot$ if and only if $x \le y$. -/
theorem hasGabrielDeviationLE_Icc_bot_iff {α : Type w} [Preorder α] {y x : α} (hyx : y ≤ x) :
    HasGabrielDeviationLE (Set.Icc y x) ⊥ ↔ x ≤ y := by
  rw [hasGabrielDeviationLE_bot_iff]
  refine ⟨fun h ↦ h ⟨y, le_rfl, hyx⟩ ⟨x, hyx, le_rfl⟩ hyx, fun hxy u v _ ↦ ?_⟩
  exact v.2.2.trans (hxy.trans u.2.1)

/-- A preordered set $\alpha$ in universe `w` **has Gabriel–Rentschler deviation** if
$\mathrm{dev}(\alpha) \le \gamma$ holds for some $\gamma$ in `WithBot Ordinal.{w}`. -/
@[expose]
def HasGabrielDeviation (α : Type w) [Preorder α] : Prop :=
  ∃ γ : WithBot Ordinal.{w}, HasGabrielDeviationLE α γ

/-- Definitional equation for `Order.HasGabrielDeviation`. -/
theorem hasGabrielDeviation_def (α : Type w) [Preorder α] :
    HasGabrielDeviation α = ∃ γ : WithBot Ordinal.{w}, HasGabrielDeviationLE α γ :=
  rfl

/-- Existential characterization of `Order.HasGabrielDeviation`. -/
@[grind =]
theorem hasGabrielDeviation_iff {α : Type w} [Preorder α] :
    HasGabrielDeviation α ↔ ∃ γ : WithBot Ordinal.{w}, HasGabrielDeviationLE α γ :=
  Iff.rfl

/-- The **Gabriel–Rentschler deviation** $\mathrm{dev}(\alpha) \in
\mathrm{WithTop}(\mathrm{WithBot}\;\mathrm{Ordinal}.\{w\})$ of a preordered set $\alpha$, equal to
the minimum $\gamma$ satisfying `Order.HasGabrielDeviationLE α γ` when `Order.HasGabrielDeviation α`
holds, and `⊤` otherwise. -/
@[expose]
noncomputable def gabrielDeviation (α : Type w) [Preorder α] : WithTop (WithBot Ordinal.{w}) := by
  classical
  exact if h : HasGabrielDeviation α then
    ↑(wellFounded_lt.min {γ : WithBot Ordinal.{w} | HasGabrielDeviationLE α γ} h)
  else
    ⊤

/-- Definitional unfolding of `Order.gabrielDeviation`. -/
theorem gabrielDeviation_def (α : Type w) [Preorder α] :
    gabrielDeviation α =
      by
        classical
        exact if h : HasGabrielDeviation α then
          ↑(wellFounded_lt.min {γ : WithBot Ordinal.{w} | HasGabrielDeviationLE α γ} h)
        else
          ⊤ :=
  rfl

/-- `Order.gabrielDeviation α` equals `⊤` if and only if $\alpha$ does not have Gabriel–Rentschler
deviation. -/
@[simp, grind =]
theorem gabrielDeviation_eq_top_iff {α : Type w} [Preorder α] :
    gabrielDeviation α = ⊤ ↔ ¬ HasGabrielDeviation α := by
  classical
  rw [gabrielDeviation_def]
  split_ifs with h <;> simp [h]

/-- `Order.gabrielDeviation α` is not `⊤` if and only if $\alpha$ has Gabriel–Rentschler
deviation. -/
@[grind =]
theorem gabrielDeviation_ne_top_iff {α : Type w} [Preorder α] :
    gabrielDeviation α ≠ ⊤ ↔ HasGabrielDeviation α :=
  gabrielDeviation_eq_top_iff.not_left

/-- Upper-bound Galois correspondence between `Order.gabrielDeviation α` and
`Order.HasGabrielDeviationLE α γ`. -/
@[simp, grind =]
theorem gabrielDeviation_le_coe_iff {α : Type w} [Preorder α] (γ : WithBot Ordinal.{w}) :
    gabrielDeviation α ≤ (γ : WithTop (WithBot Ordinal.{w})) ↔ HasGabrielDeviationLE α γ := by
  classical
  rw [gabrielDeviation_def]
  split_ifs with h
  · rw [WithTop.coe_le_coe]
    refine ⟨fun hle ↦ (wellFounded_lt.min_mem {δ | HasGabrielDeviationLE α δ} h).mono hle,
      fun hγ ↦ not_lt.mp (wellFounded_lt.not_lt_min {δ | HasGabrielDeviationLE α δ} hγ)⟩
  · simp only [top_le_iff, WithTop.coe_ne_top, false_iff]
    exact fun hγ ↦ h ⟨γ, hγ⟩

/-- `Order.gabrielDeviation α` equals `⊥` if and only if $\alpha$ is trivial. -/
@[grind =]
theorem gabrielDeviation_eq_bot_iff {α : Type w} [Preorder α] :
    gabrielDeviation α = ⊥ ↔ ∀ a b : α, a ≤ b → b ≤ a := by
  rw [← le_bot_iff, ← WithTop.coe_bot, gabrielDeviation_le_coe_iff, hasGabrielDeviationLE_bot_iff]

private lemma wellFoundedLT_iff_forall_not_descending {α : Type w} [Preorder α] :
    WellFoundedLT α ↔ ∀ f : ℕ → α, ¬ ∀ n, f (n + 1) < f n := by
  refine ⟨fun _ f hf ↦ ?_, fun h ↦ ?_⟩
  · let s : Set α := Set.range f
    have hs : s.Nonempty := ⟨f 0, 0, rfl⟩
    obtain ⟨k, hk⟩ := wellFounded_lt.min_mem s hs
    exact wellFounded_lt.not_lt_min s ⟨k + 1, rfl⟩ (hk ▸ hf k)
  · classical
    have hwf : WellFounded ((· < ·) : α → α → Prop) := by
      rw [WellFounded.wellFounded_iff_has_min]
      intro s hs
      by_contra! hmin
      choose g hg_mem hg_lt using fun x : s ↦ hmin x.1 x.2
      obtain ⟨x₀, hx₀⟩ := hs
      let seq : ℕ → s := fun n ↦ (fun x : s ↦ ⟨g x, hg_mem x⟩)^[n] ⟨x₀, hx₀⟩
      refine h (fun n ↦ (seq n).1) fun n ↦ ?_
      have hsucc : seq (n + 1) = ⟨g (seq n), hg_mem (seq n)⟩ :=
        Function.iterate_succ_apply' (fun x : s ↦ ⟨g x, hg_mem x⟩) n ⟨x₀, hx₀⟩
      rw [hsucc]
      exact hg_lt (seq n)
    exact hwf

/-- A preordered set $\alpha$ satisfies $\mathrm{dev}(\alpha) \le 0$ if and only if the strict
relation $<$ on $\alpha$ is well-founded (`WellFoundedLT α`). -/
@[simp, grind =]
theorem hasGabrielDeviationLE_zero_iff {α : Type w} [Preorder α] :
    HasGabrielDeviationLE α 0 ↔ WellFoundedLT α := by
  have hzero : (0 : WithBot Ordinal.{w}) = ((0 : Ordinal.{w}) : WithBot Ordinal.{w}) := rfl
  rw [hzero, hasGabrielDeviationLE_coe_iff, wellFoundedLT_iff_forall_not_descending]
  have hlt0 : ∀ δ : WithBot Ordinal.{w}, δ < ((0 : Ordinal.{w}) : WithBot Ordinal.{w}) ↔ δ = ⊥ := by
    intro δ
    cases δ with
    | bot => simp
    | coe ξ => simp
  simp_rw [hlt0, exists_eq_left]
  constructor
  · intro h f hf
    let c : ℕ →o αᵒᵈ :=
      { toFun := fun n ↦ OrderDual.toDual (f n)
        monotone' := fun m n hmn ↦ by
          induction hmn with
          | refl => exact le_rfl
          | @step k _ ih => exact (hf k).le.trans ih }
    obtain ⟨N, hN⟩ := h c
    have hle := (hasGabrielDeviationLE_Icc_bot_iff (hf N).le).mp (hN N le_rfl)
    exact not_lt_of_ge hle (hf N)
  · intro hno c
    by_contra! hinf
    classical
    choose m hm_ge hm_not using hinf
    let idx : ℕ → ℕ := fun k ↦ Nat.rec (m 0) (fun _ prev ↦ m (prev + 1)) k
    refine hno (fun k ↦ OrderDual.ofDual (c (idx k))) fun k ↦ ?_
    have hstep : ¬ HasGabrielDeviationLE
        (Set.Icc (OrderDual.ofDual (c (idx k + 1))) (OrderDual.ofDual (c (idx k)))) ⊥ := by
      cases k with
      | zero => exact hm_not 0
      | succ j => exact hm_not (idx j + 1)
    have hc_le : OrderDual.ofDual (c (idx k + 1)) ≤ OrderDual.ofDual (c (idx k)) :=
      c.monotone (Nat.le_succ _)
    have hlt : OrderDual.ofDual (c (idx k + 1)) < OrderDual.ofDual (c (idx k)) :=
      lt_of_le_not_ge hc_le ((hasGabrielDeviationLE_Icc_bot_iff hc_le).not.mp hstep)
    have hidx_le : idx k + 1 ≤ idx (k + 1) := hm_ge (idx k + 1)
    have hco : OrderDual.ofDual (c (idx (k + 1))) ≤ OrderDual.ofDual (c (idx k + 1)) :=
      c.monotone hidx_le
    exact hco.trans_lt hlt

/-- `Order.gabrielDeviation α` equals `0` if and only if `<` is well-founded on $\alpha$ and
$\alpha$ contains a strict inequality $a < b$. -/
theorem gabrielDeviation_eq_zero_iff {α : Type w} [Preorder α] :
    gabrielDeviation α = 0 ↔ WellFoundedLT α ∧ ∃ a b : α, a < b := by
  have hcoe0 : (0 : WithTop (WithBot Ordinal.{w})) =
      ((0 : WithBot Ordinal.{w}) : WithTop (WithBot Ordinal.{w})) := rfl
  refine ⟨fun h ↦ ?_, fun ⟨hwf, a, b, hab⟩ ↦ ?_⟩
  · have hle0 : HasGabrielDeviationLE α 0 :=
      (gabrielDeviation_le_coe_iff 0).mp (h.trans_le (by rfl))
    have hne_bot : ¬ (∀ a b : α, a ≤ b → b ≤ a) := by
      rw [← gabrielDeviation_eq_bot_iff, h, hcoe0, ← WithTop.coe_bot]
      exact WithTop.coe_inj.not.mpr WithBot.zero_ne_bot
    push Not at hne_bot
    obtain ⟨a, b, hab, hnba⟩ := hne_bot
    exact ⟨hasGabrielDeviationLE_zero_iff.mp hle0, a, b, lt_of_le_not_ge hab hnba⟩
  · apply le_antisymm
    · rw [hcoe0, gabrielDeviation_le_coe_iff, hasGabrielDeviationLE_zero_iff]
      exact hwf
    · by_contra! hlt
      cases hdev : gabrielDeviation α with
      | top =>
        rw [hdev] at hlt
        exact not_top_lt hlt
      | coe γ =>
        rw [hdev, hcoe0, WithTop.coe_lt_coe] at hlt
        cases γ with
        | bot =>
          have htriv := gabrielDeviation_eq_bot_iff.mp hdev
          exact not_le_of_gt hab (htriv a b hab.le)
        | coe ξ =>
          exact not_lt_of_ge (zero_le : (0 : Ordinal.{w}) ≤ ξ) (WithBot.coe_lt_coe.mp hlt)

/-- **McConnell–Robson Lemma 6.1.4** (preorder form): if $f : \beta \to \alpha$ between preordered
sets in the same universe is both monotone and strictly increasing, then $\mathrm{dev}(\alpha) \le
\gamma \implies \mathrm{dev}(\beta) \le \gamma$. -/
theorem HasGabrielDeviationLE.of_monotone_of_strictMono {α β : Type w} [Preorder α] [Preorder β]
    {f : β → α} (hmono : Monotone f) (hstrict : StrictMono f) {γ : WithBot Ordinal.{w}}
    (hα : HasGabrielDeviationLE α γ) : HasGabrielDeviationLE β γ := by
  induction γ using WellFoundedLT.induction generalizing α β with
  | ind γ ih =>
    cases γ with
    | bot =>
      rw [hasGabrielDeviationLE_bot_iff] at hα ⊢
      intro b₁ b₂ hb
      by_contra hnb
      have hlt : f b₁ < f b₂ := hstrict (lt_of_le_not_ge hb hnb)
      exact not_le_of_gt hlt (hα (f b₁) (f b₂) hlt.le)
    | coe ξ =>
      rw [hasGabrielDeviationLE_coe_iff] at hα ⊢
      intro c
      let c' : ℕ →o αᵒᵈ :=
        { toFun := fun n ↦ OrderDual.toDual (f (OrderDual.ofDual (c n)))
          monotone' := fun m n hmn ↦ hmono (c.monotone hmn) }
      obtain ⟨N, hN⟩ := hα c'
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨δ, hδ, hIcc⟩ := hN n hn
      let g : Set.Icc (OrderDual.ofDual (c (n + 1))) (OrderDual.ofDual (c n)) →
          Set.Icc (f (OrderDual.ofDual (c (n + 1)))) (f (OrderDual.ofDual (c n))) :=
        fun z ↦ ⟨f z.1, hmono z.2.1, hmono z.2.2⟩
      exact ⟨δ, hδ, ih δ hδ (f := g) (fun _ _ huv ↦ hmono huv) (fun _ _ huv ↦ hstrict huv) hIcc⟩

/-- **McConnell–Robson Lemma 6.1.4** (poset form): if $\beta$ is partially ordered and $f : \beta
\to \alpha$ is strictly increasing (`StrictMono f`), then $\mathrm{dev}(\alpha) \le \gamma \implies
\mathrm{dev}(\beta) \le \gamma$. -/
theorem HasGabrielDeviationLE.of_strictMono {α β : Type w} [Preorder α] [PartialOrder β]
    {f : β → α} (hstrict : StrictMono f) {γ : WithBot Ordinal.{w}}
    (hα : HasGabrielDeviationLE α γ) : HasGabrielDeviationLE β γ := by
  refine hα.of_monotone_of_strictMono (fun a b hb ↦ ?_) hstrict
  rcases eq_or_lt_of_le hb with rfl | hlt
  · exact le_rfl
  · exact (hstrict hlt).le

end Order

/-- An order embedding $e : \beta \hookrightarrow_o \alpha$ in the same universe reflects upper
bounds on Gabriel–Rentschler deviation. -/
theorem OrderEmbedding.hasGabrielDeviationLE {α β : Type w} [Preorder α] [Preorder β]
    (e : β ↪o α) {γ : WithBot Ordinal.{w}} (hα : Order.HasGabrielDeviationLE α γ) :
    Order.HasGabrielDeviationLE β γ :=
  hα.of_monotone_of_strictMono e.monotone e.strictMono

/-- An order embedding $e : \beta \hookrightarrow_o \alpha$ in the same universe induces
$\mathrm{dev}(\beta) \le \mathrm{dev}(\alpha)$. -/
theorem OrderEmbedding.gabrielDeviation_le {α β : Type w} [Preorder α] [Preorder β]
    (e : β ↪o α) : Order.gabrielDeviation β ≤ Order.gabrielDeviation α := by
  cases h : Order.gabrielDeviation α with
  | top => exact le_top
  | coe γ =>
    rw [Order.gabrielDeviation_le_coe_iff]
    exact OrderEmbedding.hasGabrielDeviationLE e ((Order.gabrielDeviation_le_coe_iff γ).mp h.le)

/-- An order isomorphism $o : \alpha \simeq_o \beta$ in the same universe preserves and reflects
`PaperLib.Order.HasGabrielDeviationLE`. -/
theorem OrderIso.hasGabrielDeviationLE_iff {α β : Type w} [Preorder α] [Preorder β]
    (o : α ≃o β) (γ : WithBot Ordinal.{w}) :
    Order.HasGabrielDeviationLE α γ ↔ Order.HasGabrielDeviationLE β γ :=
  ⟨OrderEmbedding.hasGabrielDeviationLE o.symm.toOrderEmbedding,
    OrderEmbedding.hasGabrielDeviationLE o.toOrderEmbedding⟩

/-- An order isomorphism $o : \alpha \simeq_o \beta$ in the same universe preserves
`PaperLib.Order.gabrielDeviation`. -/
theorem OrderIso.gabrielDeviation_eq {α β : Type w} [Preorder α] [Preorder β]
    (o : α ≃o β) : Order.gabrielDeviation α = Order.gabrielDeviation β :=
  le_antisymm (OrderEmbedding.gabrielDeviation_le o.toOrderEmbedding)
    (OrderEmbedding.gabrielDeviation_le o.symm.toOrderEmbedding)

namespace Order

private def uliftIccOrderIso {α : Type w} [Preorder α] (y x : α) :
    Set.Icc (ULift.up.{u} y) (ULift.up.{u} x) ≃o ULift.{u} (Set.Icc y x) where
  toFun z := ULift.up ⟨z.1.down, z.2.1, z.2.2⟩
  invFun z := ⟨ULift.up z.down.1, z.down.2.1, z.down.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma hasGabrielDeviationLE_ulift_map_iff {α : Type w} [Preorder α]
    (γ : WithBot Ordinal.{w}) :
    HasGabrielDeviationLE (ULift.{u} α) (γ.map Ordinal.lift.{u, w}) ↔
      HasGabrielDeviationLE α γ := by
  induction γ using WellFoundedLT.induction generalizing α with
  | ind γ ih =>
    cases γ with
    | bot =>
      change HasGabrielDeviationLE (ULift.{u} α) ⊥ ↔ HasGabrielDeviationLE α ⊥
      simp only [hasGabrielDeviationLE_bot_iff]
      exact ⟨fun h a b hab ↦ h (ULift.up a) (ULift.up b) hab, fun h a b hab ↦ h a.down b.down hab⟩
    | coe β =>
      change HasGabrielDeviationLE (ULift.{u} α) (Ordinal.lift.{u, w} β : WithBot _) ↔ _
      rw [hasGabrielDeviationLE_coe_iff, hasGabrielDeviationLE_coe_iff]
      constructor
      · intro h c
        let c' : ℕ →o (ULift.{u} α)ᵒᵈ :=
          { toFun := fun n ↦ OrderDual.toDual (ULift.up (OrderDual.ofDual (c n)))
            monotone' := fun m n hmn ↦ c.monotone hmn }
        obtain ⟨N, hN⟩ := h c'
        refine ⟨N, fun n hn ↦ ?_⟩
        obtain ⟨δ', hδ', hIcc'⟩ := hN n hn
        have hIcc_iso := (OrderIso.hasGabrielDeviationLE_iff (uliftIccOrderIso.{u, w}
          (OrderDual.ofDual (c (n + 1))) (OrderDual.ofDual (c n))) δ').mp
          hIcc'
        cases δ' with
        | bot =>
          exact ⟨⊥, WithBot.bot_lt_coe β, (ih ⊥ (WithBot.bot_lt_coe β)).mp hIcc_iso⟩
        | coe ξ' =>
          obtain ⟨ξ, hξ_lt, rfl⟩ := Ordinal.lt_lift_iff.mp (WithBot.coe_lt_coe.mp hδ')
          exact ⟨ξ, WithBot.coe_lt_coe.mpr hξ_lt,
            (ih ξ (WithBot.coe_lt_coe.mpr hξ_lt)).mp hIcc_iso⟩
      · intro h c'
        let c : ℕ →o αᵒᵈ :=
          { toFun := fun n ↦ OrderDual.toDual (OrderDual.ofDual (c' n)).down
            monotone' := fun m n hmn ↦ c'.monotone hmn }
        obtain ⟨N, hN⟩ := h c
        refine ⟨N, fun n hn ↦ ?_⟩
        obtain ⟨δ, hδ, hIcc⟩ := hN n hn
        have hmap_lt : δ.map Ordinal.lift.{u, w} < (Ordinal.lift.{u, w} β : WithBot _) := by
          cases δ with
          | bot => exact WithBot.bot_lt_coe _
          | coe ξ =>
            exact WithBot.coe_lt_coe.mpr (Ordinal.lift_lt.mpr (WithBot.coe_lt_coe.mp hδ))
        have hIcc_lift := (ih δ hδ).mpr hIcc
        exact ⟨δ.map Ordinal.lift.{u, w}, hmap_lt,
          (OrderIso.hasGabrielDeviationLE_iff (uliftIccOrderIso.{u, w} _ _) _).mpr hIcc_lift⟩

private def succOfWithBot (γ : WithBot Ordinal.{w}) : Ordinal.{w} :=
  match γ with
  | ⊥ => 0
  | (ξ : Ordinal.{w}) => ξ + 1

private lemma lt_coe_succOfWithBot (γ : WithBot Ordinal.{w}) :
    γ < (succOfWithBot γ : WithBot Ordinal.{w}) := by
  cases γ with
  | bot => exact WithBot.bot_lt_coe _
  | coe ξ => exact WithBot.coe_lt_coe.mpr (_root_.Order.lt_add_one_iff.mpr le_rfl)

private lemma hasGabrielDeviation_of_ulift {α : Type w} [Preorder α]
    {γ' : WithBot Ordinal.{max u w}} (h : HasGabrielDeviationLE (ULift.{u} α) γ') :
    HasGabrielDeviation α := by
  induction γ' using WellFoundedLT.induction generalizing α with
  | ind γ' ih =>
    cases γ' with
    | bot =>
      exact ⟨⊥, (hasGabrielDeviationLE_ulift_map_iff.{u, w} ⊥).mp h⟩
    | coe β' =>
      classical
      rw [hasGabrielDeviationLE_coe_iff] at h
      have hchain : ∀ c : ℕ →o αᵒᵈ, ∃ N : ℕ, ∀ n ≥ N,
          HasGabrielDeviation
            (Set.Icc (OrderDual.ofDual (c (n + 1))) (OrderDual.ofDual (c n))) := by
        intro c
        let c' : ℕ →o (ULift.{u} α)ᵒᵈ :=
          { toFun := fun n ↦ OrderDual.toDual (ULift.up (OrderDual.ofDual (c n)))
            monotone' := fun m n hmn ↦ c.monotone hmn }
        obtain ⟨N, hN⟩ := h c'
        refine ⟨N, fun n hn ↦ ?_⟩
        obtain ⟨δ', hδ', hIcc'⟩ := hN n hn
        exact ih δ' hδ'
          ((OrderIso.hasGabrielDeviationLE_iff (uliftIccOrderIso.{u, w} _ _) δ').mp hIcc')
      choose N hN using hchain
      let Idx : Type w := Σ c : ℕ →o αᵒᵈ, {n : ℕ // n ≥ N c}
      choose δ hδ using fun i : Idx ↦ hN i.1 i.2.1 i.2.2
      let f : Idx → Ordinal.{w} := fun i ↦ succOfWithBot (δ i)
      let β : Ordinal.{w} := ⨆ i : Idx, f i
      refine ⟨(β : WithBot Ordinal.{w}), (hasGabrielDeviationLE_coe_iff β).mpr fun c ↦
        ⟨N c, fun n hn ↦ ?_⟩⟩
      let i : Idx := ⟨c, ⟨n, hn⟩⟩
      have hfi_le : f i ≤ β := le_ciSup Ordinal.bddAbove_of_small i
      refine ⟨δ i, (lt_coe_succOfWithBot (δ i)).trans_le (WithBot.coe_le_coe.mpr hfi_le), hδ i⟩

private lemma hasGabrielDeviation_ulift_iff {α : Type w} [Preorder α] :
    HasGabrielDeviation (ULift.{u} α) ↔ HasGabrielDeviation α :=
  ⟨fun ⟨_, h⟩ ↦ hasGabrielDeviation_of_ulift h,
    fun ⟨γ, hγ⟩ ↦ ⟨γ.map Ordinal.lift.{u, w}, (hasGabrielDeviationLE_ulift_map_iff γ).mpr hγ⟩⟩

/-- Cross-universe transfer of `PaperLib.Order.HasGabrielDeviation` along monotone strictly
increasing maps $f : \beta \to \alpha$. -/
theorem HasGabrielDeviation.of_monotone_of_strictMono {α : Type w} {β : Type w'} [Preorder α]
    [Preorder β] {f : β → α} (hmono : Monotone f) (hstrict : StrictMono f)
    (hα : HasGabrielDeviation α) : HasGabrielDeviation β := by
  obtain ⟨γ, hγ⟩ := (hasGabrielDeviation_ulift_iff.{w', w} (α := α)).mpr hα
  let g : ULift.{w} β → ULift.{w'} α := fun z ↦ ULift.up (f z.down)
  have hg_mono : Monotone g := fun x y h ↦ (hmono (a := x.down) (b := y.down) h : f x.down ≤ _)
  have hg_strict : StrictMono g := by
    intro x y h
    have hdown : x.down < y.down := lt_of_le_not_ge h.le fun hge ↦ not_le_of_gt h hge
    have hf : f x.down < f y.down := hstrict hdown
    exact lt_of_le_not_ge hf.le fun hge ↦ not_le_of_gt hf hge
  have hg : HasGabrielDeviationLE (ULift.{w} β) γ :=
    hγ.of_monotone_of_strictMono hg_mono hg_strict
  exact (hasGabrielDeviation_ulift_iff.{w, w'} (α := β)).mp ⟨γ, hg⟩

/-- Cross-universe transfer of `PaperLib.Order.HasGabrielDeviation` along strictly increasing maps
from a partially ordered set $\beta$. -/
theorem HasGabrielDeviation.of_strictMono {α : Type w} {β : Type w'} [Preorder α] [PartialOrder β]
    {f : β → α} (hstrict : StrictMono f) (hα : HasGabrielDeviation α) : HasGabrielDeviation β := by
  refine hα.of_monotone_of_strictMono (fun a b hb ↦ ?_) hstrict
  rcases eq_or_lt_of_le hb with rfl | hlt
  · exact le_rfl
  · exact (hstrict hlt).le

end Order

/-- Any order isomorphism $o : \alpha \simeq_o \beta$ across arbitrary universes preserves and
reflects `PaperLib.Order.HasGabrielDeviation`. -/
theorem OrderIso.hasGabrielDeviation_iff {α : Type w} {β : Type w'} [Preorder α]
    [Preorder β] (o : α ≃o β) : Order.HasGabrielDeviation α ↔ Order.HasGabrielDeviation β :=
  ⟨fun h ↦ h.of_monotone_of_strictMono o.symm.monotone o.symm.strictMono,
    fun h ↦ h.of_monotone_of_strictMono o.monotone o.strictMono⟩

namespace Order

/-- The natural numbers $\mathbb{N}$ under their standard linear order have Gabriel–Rentschler
deviation $0$. -/
theorem gabrielDeviation_nat_eq_zero : gabrielDeviation ℕ = 0 :=
  gabrielDeviation_eq_zero_iff.mpr ⟨inferInstance, 0, 1, Nat.zero_lt_one⟩

private lemma withBot_ordinal_le_zero_of_lt_one {γ : WithBot Ordinal.{w}}
    (hlt : γ < (1 : WithBot Ordinal.{w})) : γ ≤ 0 := by
  cases γ with
  | bot => exact bot_le
  | coe ξ =>
    have hξ : ξ < (0 : Ordinal.{w}) + 1 := by
      simpa only [zero_add] using WithBot.coe_lt_coe.mp hlt
    exact WithBot.coe_le_coe.mpr (_root_.Order.lt_add_one_iff.mp hξ)

/-- The order dual $\mathbb{N}^{\mathrm{od}}$ of the natural numbers has Gabriel–Rentschler
deviation $1$. -/
theorem gabrielDeviation_orderDual_nat_eq_one : gabrielDeviation ℕᵒᵈ = 1 := by
  have hnot0 : ¬ HasGabrielDeviationLE ℕᵒᵈ 0 := by
    rw [hasGabrielDeviationLE_zero_iff, wellFoundedLT_iff_forall_not_descending]
    push Not
    exact ⟨fun n ↦ OrderDual.toDual n, fun n ↦ Nat.lt_succ_self n⟩
  have hle1 : HasGabrielDeviationLE ℕᵒᵈ 1 := by
    have hone : (1 : WithBot Ordinal.{0}) = ((1 : Ordinal.{0}) : WithBot Ordinal.{0}) := rfl
    rw [hone, hasGabrielDeviationLE_coe_iff]
    intro c
    refine ⟨0, fun n _ ↦ ⟨0, by simp, ?_⟩⟩
    rw [hasGabrielDeviationLE_zero_iff]
    let B : ℕ := OrderDual.ofDual (OrderDual.ofDual (c (n + 1)))
    let emb : Set.Icc (OrderDual.ofDual (c (n + 1))) (OrderDual.ofDual (c n)) ↪ Fin (B + 1) :=
      { toFun := fun z ↦ ⟨OrderDual.ofDual z.1, Nat.lt_succ_of_le z.2.1⟩
        inj' := fun _ _ h ↦ Subtype.ext (OrderDual.ofDual.injective (Fin.ext_iff.mp h)) }
    have : Finite (Set.Icc (OrderDual.ofDual (c (n + 1))) (OrderDual.ofDual (c n))) :=
      Finite.of_injective emb emb.injective
    exact Finite.wellFounded_of_trans_of_irrefl _
  apply le_antisymm
  · exact (gabrielDeviation_le_coe_iff 1).mpr hle1
  · by_contra! hlt
    cases hdev : gabrielDeviation ℕᵒᵈ with
    | top =>
      rw [hdev] at hlt
      exact not_top_lt hlt
    | coe γ =>
      have hγ : HasGabrielDeviationLE ℕᵒᵈ γ := (gabrielDeviation_le_coe_iff γ).mp hdev.le
      rw [hdev] at hlt
      exact hnot0 (hγ.mono (withBot_ordinal_le_zero_of_lt_one (WithTop.coe_lt_coe.mp hlt)))

end Order

/-! ### 2. Gabriel–Rentschler Krull Dimension of Modules and Rings -/

section SemiringModule

section ModuleDefs

variable (R : Type u) [Semiring R] (M : Type v) [AddCommMonoid M] [Module R M]

/-- A left $R$-module $M$ in universe `v` has **Gabriel–Rentschler Krull dimension at most
$\gamma$** (`PaperLib.Module.HasGabrielKrullDimLE R M γ`) if its submodule lattice
`Submodule R M` has Gabriel–Rentschler poset deviation at most $\gamma$. -/
@[expose]
def Module.HasGabrielKrullDimLE (γ : WithBot Ordinal.{v}) : Prop :=
  Order.HasGabrielDeviationLE (Submodule R M) γ

/-- Definitional equation for `PaperLib.Module.HasGabrielKrullDimLE`. -/
theorem Module.hasGabrielKrullDimLE_def (γ : WithBot Ordinal.{v}) :
    Module.HasGabrielKrullDimLE R M γ = Order.HasGabrielDeviationLE (Submodule R M) γ :=
  rfl

/-- A left $R$-module $M$ **has Gabriel–Rentschler Krull dimension**
(`PaperLib.Module.HasGabrielKrullDim`) if there exists
$\gamma \in \mathrm{WithBot}\;\mathrm{Ordinal}.\{v\}$ such that
`PaperLib.Module.HasGabrielKrullDimLE R M γ`. -/
@[expose]
def Module.HasGabrielKrullDim : Prop :=
  ∃ γ : WithBot Ordinal.{v}, Module.HasGabrielKrullDimLE R M γ

/-- Definitional equation for `PaperLib.Module.HasGabrielKrullDim`. -/
theorem Module.hasGabrielKrullDim_def :
    Module.HasGabrielKrullDim R M = ∃ γ : WithBot Ordinal.{v}, Module.HasGabrielKrullDimLE R M γ :=
  rfl

/-- The **Gabriel–Rentschler Krull dimension** $\mathrm{Kdim}_R(M) \in
\mathrm{WithTop}(\mathrm{WithBot}\;\mathrm{Ordinal}.\{v\})$ of a left $R$-module $M$, attaining the
minimum $\gamma$ satisfying `PaperLib.Module.HasGabrielKrullDimLE R M γ` when
`PaperLib.Module.HasGabrielKrullDim R M` holds, and `⊤` otherwise. -/
@[expose]
noncomputable def Module.gabrielKrullDim : WithTop (WithBot Ordinal.{v}) :=
  Order.gabrielDeviation (Submodule R M)

/-- Definitional equation for `PaperLib.Module.gabrielKrullDim`. -/
theorem Module.gabrielKrullDim_def :
    Module.gabrielKrullDim R M = Order.gabrielDeviation (Submodule R M) :=
  rfl

end ModuleDefs

section ModuleLemmas

variable {R : Type u} [Semiring R] {M : Type v} [AddCommMonoid M] [Module R M]

@[grind =]
theorem Module.hasGabrielKrullDimLE_iff {γ : WithBot Ordinal.{v}} :
    Module.HasGabrielKrullDimLE R M γ ↔ Order.HasGabrielDeviationLE (Submodule R M) γ :=
  Iff.rfl

/-- Monotonicity of `PaperLib.Module.HasGabrielKrullDimLE` in the ordinal bound $\gamma$. -/
theorem Module.HasGabrielKrullDimLE.mono {γ₁ γ₂ : WithBot Ordinal.{v}} (h : γ₁ ≤ γ₂)
    (hM : Module.HasGabrielKrullDimLE R M γ₁) : Module.HasGabrielKrullDimLE R M γ₂ :=
  Order.HasGabrielDeviationLE.mono h hM

@[grind =]
theorem Module.hasGabrielKrullDim_iff :
    Module.HasGabrielKrullDim R M ↔ ∃ γ : WithBot Ordinal.{v}, Module.HasGabrielKrullDimLE R M γ :=
  Iff.rfl

/-- `PaperLib.Module.gabrielKrullDim R M` is not `⊤` if and only if $M$ has Gabriel–Rentschler
Krull dimension (`PaperLib.Module.HasGabrielKrullDim R M`). -/
@[grind =]
theorem Module.gabrielKrullDim_ne_top_iff :
    Module.gabrielKrullDim R M ≠ ⊤ ↔ Module.HasGabrielKrullDim R M :=
  Order.gabrielDeviation_ne_top_iff

@[simp, grind =]
theorem Module.gabrielKrullDim_eq_top_iff :
    Module.gabrielKrullDim R M = ⊤ ↔ ¬ Module.HasGabrielKrullDim R M :=
  Order.gabrielDeviation_eq_top_iff

@[simp, grind =]
theorem Module.gabrielKrullDim_le_coe_iff (γ : WithBot Ordinal.{v}) :
    Module.gabrielKrullDim R M ≤ (γ : WithTop (WithBot Ordinal.{v})) ↔
      Module.HasGabrielKrullDimLE R M γ :=
  Order.gabrielDeviation_le_coe_iff γ

/-- A left $R$-module $M$ has Gabriel–Rentschler Krull dimension at most `⊥` if and only if $M$ is
a subsingleton. -/
@[simp, grind =]
theorem Module.hasGabrielKrullDimLE_bot_iff :
    Module.HasGabrielKrullDimLE R M ⊥ ↔ Subsingleton M :=
  Order.hasGabrielDeviationLE_bot_iff_subsingleton.trans (_root_.Submodule.subsingleton_iff R)

@[simp, grind =]
theorem Module.gabrielKrullDim_eq_bot_iff :
    Module.gabrielKrullDim R M = ⊥ ↔ Subsingleton M := by
  rw [← le_bot_iff, ← WithTop.coe_bot, Module.gabrielKrullDim_le_coe_iff,
    Module.hasGabrielKrullDimLE_bot_iff]

/-- A left $R$-module $M$ has Gabriel–Rentschler Krull dimension at most `0` if and only if $M$ is
an Artinian $R$-module (`IsArtinian R M`). -/
@[simp, grind =]
theorem Module.hasGabrielKrullDimLE_zero_iff :
    Module.HasGabrielKrullDimLE R M 0 ↔ IsArtinian R M :=
  Order.hasGabrielDeviationLE_zero_iff

/-- A left $R$-module $M$ has Gabriel–Rentschler Krull dimension `0` if and only if $M$ is Artinian
and nontrivial. -/
theorem Module.gabrielKrullDim_eq_zero_iff :
    Module.gabrielKrullDim R M = 0 ↔ IsArtinian R M ∧ Nontrivial M := by
  rw [Module.gabrielKrullDim_def, Order.gabrielDeviation_eq_zero_iff]
  refine and_congr_right' ⟨fun ⟨I, J, hIJ⟩ ↦ ?_, fun _ ↦ ⟨⊥, ⊤, bot_lt_top⟩⟩
  have hns : ¬ Subsingleton (Submodule R M) := fun _ ↦ hIJ.ne (Subsingleton.elim I J)
  rwa [_root_.Submodule.subsingleton_iff R, not_subsingleton_iff_nontrivial] at hns

end ModuleLemmas

section ModuleFunctoriality

variable {R : Type u} [Semiring R] {M N : Type v} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- An injective $R$-linear map $f : N \to_R M$ in the same universe reflects upper bounds on
Gabriel–Rentschler Krull dimension. -/
theorem Module.HasGabrielKrullDimLE.of_injective {f : N →ₗ[R] M} (hf : Function.Injective f)
    {γ : WithBot Ordinal.{v}} (hM : Module.HasGabrielKrullDimLE R M γ) :
    Module.HasGabrielKrullDimLE R N γ :=
  Order.HasGabrielDeviationLE.of_strictMono (_root_.Submodule.map_strictMono_of_injective hf) hM

/-- Every submodule $K \le M$ inherits upper bounds on Gabriel–Rentschler Krull dimension from the
ambient module $M$. -/
theorem Submodule.hasGabrielKrullDimLE (K : Submodule R M) {γ : WithBot Ordinal.{v}}
    (hM : Module.HasGabrielKrullDimLE R M γ) : Module.HasGabrielKrullDimLE R K γ :=
  hM.of_injective K.injective_subtype

/-- Every submodule $K \le M$ of a module with Gabriel–Rentschler Krull dimension also has
Gabriel–Rentschler Krull dimension. -/
theorem Submodule.hasGabrielKrullDim (K : Submodule R M) (hM : Module.HasGabrielKrullDim R M) :
    Module.HasGabrielKrullDim R K :=
  ⟨hM.choose, Submodule.hasGabrielKrullDimLE K hM.choose_spec⟩

/-- An injective $R$-linear map $f : N \to_R M$ in the same universe induces
$\mathrm{Kdim}_R(N) \le \mathrm{Kdim}_R(M)$. -/
theorem Module.gabrielKrullDim_le_of_injective {f : N →ₗ[R] M} (hf : Function.Injective f) :
    Module.gabrielKrullDim R N ≤ Module.gabrielKrullDim R M := by
  cases h : Module.gabrielKrullDim R M with
  | top => exact le_top
  | coe γ =>
    exact (Module.gabrielKrullDim_le_coe_iff γ).mpr
      (((Module.gabrielKrullDim_le_coe_iff γ).mp h.le).of_injective hf)

/-- For any submodule $K \le M$, $\mathrm{Kdim}_R(K) \le \mathrm{Kdim}_R(M)$. -/
theorem Submodule.gabrielKrullDim_le (K : Submodule R M) :
    Module.gabrielKrullDim R K ≤ Module.gabrielKrullDim R M :=
  Module.gabrielKrullDim_le_of_injective K.injective_subtype

/-- A surjective $R$-linear map $f : M \to_R N$ in the same universe transfers upper bounds on
Gabriel–Rentschler Krull dimension from $M$ to $N$. -/
theorem Module.HasGabrielKrullDimLE.of_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f)
    {γ : WithBot Ordinal.{v}} (hM : Module.HasGabrielKrullDimLE R M γ) :
    Module.HasGabrielKrullDimLE R N γ :=
  Order.HasGabrielDeviationLE.of_strictMono (_root_.Submodule.comap_strictMono_of_surjective hf) hM

/-- A surjective $R$-linear map $f : M \to_R N$ in the same universe induces
$\mathrm{Kdim}_R(N) \le \mathrm{Kdim}_R(M)$. -/
theorem Module.gabrielKrullDim_le_of_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Module.gabrielKrullDim R N ≤ Module.gabrielKrullDim R M := by
  cases h : Module.gabrielKrullDim R M with
  | top => exact le_top
  | coe γ =>
    exact (Module.gabrielKrullDim_le_coe_iff γ).mpr
      (((Module.gabrielKrullDim_le_coe_iff γ).mp h.le).of_surjective hf)

/-- An $R$-linear equivalence $e : M \simeq_R N$ in the same universe preserves and reflects
`PaperLib.Module.HasGabrielKrullDimLE`. -/
theorem LinearEquiv.hasGabrielKrullDimLE_iff (e : M ≃ₗ[R] N) (γ : WithBot Ordinal.{v}) :
    Module.HasGabrielKrullDimLE R M γ ↔ Module.HasGabrielKrullDimLE R N γ :=
  OrderIso.hasGabrielDeviationLE_iff (_root_.Submodule.orderIsoMapComap e) γ

/-- An $R$-linear equivalence $e : M \simeq_R N$ in the same universe preserves
`PaperLib.Module.gabrielKrullDim`. -/
theorem LinearEquiv.gabrielKrullDim_eq (e : M ≃ₗ[R] N) :
    Module.gabrielKrullDim R M = Module.gabrielKrullDim R N :=
  OrderIso.gabrielDeviation_eq (_root_.Submodule.orderIsoMapComap e)

end ModuleFunctoriality

section CrossUniverseModuleFunctoriality

variable {R : Type u} [Semiring R] {M : Type v} {N : Type v'} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- An injective $R$-linear map $f : N \to_R M$ across arbitrary universes transfers existence of
Gabriel–Rentschler Krull dimension from $M$ to $N$. -/
theorem Module.HasGabrielKrullDim.of_injective {f : N →ₗ[R] M} (hf : Function.Injective f)
    (hM : Module.HasGabrielKrullDim R M) : Module.HasGabrielKrullDim R N :=
  Order.HasGabrielDeviation.of_strictMono (_root_.Submodule.map_strictMono_of_injective hf) hM

/-- A surjective $R$-linear map $f : M \to_R N$ across arbitrary universes transfers existence of
Gabriel–Rentschler Krull dimension from $M$ to $N$. -/
theorem Module.HasGabrielKrullDim.of_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f)
    (hM : Module.HasGabrielKrullDim R M) : Module.HasGabrielKrullDim R N :=
  Order.HasGabrielDeviation.of_strictMono (_root_.Submodule.comap_strictMono_of_surjective hf) hM

/-- An $R$-linear equivalence $e : M \simeq_R N$ across arbitrary universes preserves and reflects
`PaperLib.Module.HasGabrielKrullDim`. -/
theorem LinearEquiv.hasGabrielKrullDim_iff (e : M ≃ₗ[R] N) :
    Module.HasGabrielKrullDim R M ↔ Module.HasGabrielKrullDim R N :=
  OrderIso.hasGabrielDeviation_iff (_root_.Submodule.orderIsoMapComap e)

end CrossUniverseModuleFunctoriality

section SemiringLeftKrullDim

/-- A semiring $R$ **has left Gabriel–Rentschler Krull dimension**
(`PaperLib.Ring.HasLeftGabrielKrullDim R`) if its left regular module ${}_R R$ has
Gabriel–Rentschler Krull dimension. -/
@[expose]
def Ring.HasLeftGabrielKrullDim (R : Type u) [Semiring R] : Prop :=
  Module.HasGabrielKrullDim R R

/-- Definitional equation for `PaperLib.Ring.HasLeftGabrielKrullDim`. -/
theorem Ring.hasLeftGabrielKrullDim_def (R : Type u) [Semiring R] :
    Ring.HasLeftGabrielKrullDim R = Module.HasGabrielKrullDim R R :=
  rfl

@[simp, grind =]
theorem Ring.hasLeftGabrielKrullDim_iff {R : Type u} [Semiring R] :
    Ring.HasLeftGabrielKrullDim R ↔ Module.HasGabrielKrullDim R R :=
  Iff.rfl

/-- The **left Gabriel–Rentschler Krull dimension** $\mathrm{l.Kdim}(R) \in
\mathrm{WithTop}(\mathrm{WithBot}\;\mathrm{Ordinal}.\{u\})$ of a semiring $R$, defined as the
Gabriel–Rentschler Krull dimension of the left regular module ${}_R R$. -/
@[expose]
noncomputable def Ring.leftGabrielKrullDim (R : Type u) [Semiring R] :
    WithTop (WithBot Ordinal.{u}) :=
  Module.gabrielKrullDim R R

/-- Definitional equation for `PaperLib.Ring.leftGabrielKrullDim`. -/
theorem Ring.leftGabrielKrullDim_def (R : Type u) [Semiring R] :
    Ring.leftGabrielKrullDim R = Module.gabrielKrullDim R R :=
  rfl

/-- A semiring $R$ has left Gabriel–Rentschler Krull dimension `0` if and only if $R$ is left
Artinian and nontrivial. -/
theorem Ring.leftGabrielKrullDim_eq_zero_iff {R : Type u} [Semiring R] :
    Ring.leftGabrielKrullDim R = 0 ↔ IsArtinianRing R ∧ Nontrivial R :=
  Module.gabrielKrullDim_eq_zero_iff

/-- A ring equivalence $e : R \simeq S$ in the same universe preserves and reflects
`PaperLib.Module.HasGabrielKrullDimLE` on the left regular module. -/
theorem RingEquiv.hasGabrielKrullDimLE_iff {R S : Type u} [Semiring R] [Semiring S] (e : R ≃+* S)
    (γ : WithBot Ordinal.{u}) :
    Module.HasGabrielKrullDimLE R R γ ↔ Module.HasGabrielKrullDimLE S S γ := by
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let l : R →ₛₗ[e.toRingHom] S := ⟨e.toAddEquiv.toAddHom, e.map_mul⟩
  exact OrderIso.hasGabrielDeviationLE_iff
    (_root_.Submodule.orderIsoMapComapOfBijective l e.bijective) γ

/-- A ring equivalence $e : R \simeq S$ across arbitrary universes preserves and reflects
`PaperLib.Ring.HasLeftGabrielKrullDim`. -/
theorem RingEquiv.hasLeftGabrielKrullDim_iff {R : Type u} {S : Type u'} [Semiring R] [Semiring S]
    (e : R ≃+* S) :
    Ring.HasLeftGabrielKrullDim R ↔ Ring.HasLeftGabrielKrullDim S := by
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let l : R →ₛₗ[e.toRingHom] S := ⟨e.toAddEquiv.toAddHom, e.map_mul⟩
  exact OrderIso.hasGabrielDeviation_iff
    (_root_.Submodule.orderIsoMapComapOfBijective l e.bijective)

/-- A ring equivalence $e : R \simeq S$ in the same universe preserves
`PaperLib.Ring.leftGabrielKrullDim`. -/
theorem RingEquiv.leftGabrielKrullDim_eq {R S : Type u} [Semiring R] [Semiring S] (e : R ≃+* S) :
    Ring.leftGabrielKrullDim R = Ring.leftGabrielKrullDim S := by
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let l : R →ₛₗ[e.toRingHom] S := ⟨e.toAddEquiv.toAddHom, e.map_mul⟩
  exact OrderIso.gabrielDeviation_eq
    (_root_.Submodule.orderIsoMapComapOfBijective l e.bijective)

end SemiringLeftKrullDim

end SemiringModule

/-! ### 3. Canonical Quotient-Factor Characterization, Exact Sequences, and `ℤ` Benchmark -/

section RingModule

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Every quotient module $M \⧸ N$ inherits upper bounds on Gabriel–Rentschler Krull dimension
from $M$. -/
theorem Submodule.Quotient.hasGabrielKrullDimLE (N : Submodule R M) {γ : WithBot Ordinal.{v}}
    (hM : Module.HasGabrielKrullDimLE R M γ) : Module.HasGabrielKrullDimLE R (M ⧸ N) γ :=
  hM.of_surjective (_root_.Submodule.mkQ_surjective N)

/-- Every quotient module $M \⧸ N$ of a module with Gabriel–Rentschler Krull dimension also has
Gabriel–Rentschler Krull dimension. -/
theorem Submodule.Quotient.hasGabrielKrullDim (N : Submodule R M)
    (hM : Module.HasGabrielKrullDim R M) : Module.HasGabrielKrullDim R (M ⧸ N) :=
  hM.of_surjective (_root_.Submodule.mkQ_surjective N)

/-- For any submodule $N \le M$, $\mathrm{Kdim}_R(M \⧸ N) \le \mathrm{Kdim}_R(M)$. -/
theorem Submodule.Quotient.gabrielKrullDim_le (N : Submodule R M) :
    Module.gabrielKrullDim R (M ⧸ N) ≤ Module.gabrielKrullDim R M :=
  Module.gabrielKrullDim_le_of_surjective (_root_.Submodule.mkQ_surjective N)

/-- For submodules $N \le L$ of a left $R$-module $M$ over a ring $R$, the closed interval
`Set.Icc N L` in `Submodule R M` is canonically order-isomorphic to the submodule lattice of the
subquotient `↥L ⧸ N.comap L.subtype`. -/
@[expose]
def Submodule.quotientComapSubtypeOrderIso {N L : Submodule R M} (hNL : N ≤ L) :
    Set.Icc N L ≃o Submodule R (↥L ⧸ N.comap L.subtype) :=
  OrderIso.trans
    { toFun := fun K ↦ ⟨K.1.comap L.subtype, _root_.Submodule.comap_mono K.2.1⟩
      invFun := fun P ↦
        ⟨P.1.map L.subtype,
          by
            have h1 : (N.comap L.subtype).map L.subtype ≤ P.1.map L.subtype :=
              _root_.Submodule.map_mono P.2
            rwa [_root_.Submodule.map_comap_subtype, inf_of_le_right hNL] at h1,
          by
            rintro _ ⟨⟨x, hxL⟩, -, rfl⟩
            exact hxL⟩
      left_inv := fun K ↦
        Subtype.ext ((_root_.Submodule.map_comap_subtype L K.1).trans (inf_of_le_right K.2.2))
      right_inv := fun P ↦
        Subtype.ext (_root_.Submodule.comap_map_eq_of_injective L.injective_subtype P.1)
      map_rel_iff' := fun {K₁ K₂} ↦ by
        change K₁.1.comap L.subtype ≤ K₂.1.comap L.subtype ↔ K₁.1 ≤ K₂.1
        rw [← _root_.Submodule.map_le_map_iff_of_injective L.injective_subtype,
          _root_.Submodule.map_comap_subtype, _root_.Submodule.map_comap_subtype,
          inf_of_le_right K₁.2.2, inf_of_le_right K₂.2.2] }
    (_root_.Submodule.comapMkQRelIso (N.comap L.subtype)).symm

@[simp, grind =]
theorem Submodule.quotientComapSubtypeOrderIso_apply {N L : Submodule R M} (hNL : N ≤ L)
    (K : Set.Icc N L) :
    Submodule.quotientComapSubtypeOrderIso hNL K =
      (K.1.comap L.subtype).map (N.comap L.subtype).mkQ :=
  rfl

@[simp, grind =]
theorem Submodule.quotientComapSubtypeOrderIso_symm_coe {N L : Submodule R M} (hNL : N ≤ L)
    (Q : Submodule R (↥L ⧸ N.comap L.subtype)) :
    ((Submodule.quotientComapSubtypeOrderIso hNL).symm Q : Submodule R M) =
      (Q.comap (N.comap L.subtype).mkQ).map L.subtype :=
  rfl

/-- **McConnell–Robson §6.2.2** subquotient characterization of Gabriel–Rentschler Krull dimension:
over a ring $R$, a left $R$-module $M$ satisfies $\mathrm{Kdim}_R(M) \le \beta$ if and only if
along every descending chain $c : \mathbb{N} \to_o (\mathrm{Submodule}\;R\;M)^{\mathrm{od}}$, all
sufficiently large subquotient factors $c(n) / c(n + 1)$ have Gabriel–Rentschler Krull dimension
strictly below $\beta$. -/
theorem Module.hasGabrielKrullDimLE_coe_iff_quotient (β : Ordinal.{v}) :
    Module.HasGabrielKrullDimLE R M (β : WithBot Ordinal.{v}) ↔
      ∀ c : ℕ →o (Submodule R M)ᵒᵈ, ∃ N : ℕ, ∀ n ≥ N, ∃ δ < (β : WithBot Ordinal.{v}),
        Module.HasGabrielKrullDimLE R
          (↥(OrderDual.ofDual (c n)) ⧸
            (OrderDual.ofDual (c (n + 1))).comap (OrderDual.ofDual (c n)).subtype) δ := by
  rw [Module.hasGabrielKrullDimLE_iff, Order.hasGabrielDeviationLE_coe_iff]
  refine forall_congr' fun c ↦ exists_congr fun N ↦ forall₂_congr fun n _ ↦ exists_congr fun δ ↦
    and_congr_right fun _ ↦ ?_
  have hle : OrderDual.ofDual (c (n + 1)) ≤ OrderDual.ofDual (c n) := c.monotone (Nat.le_succ n)
  exact OrderIso.hasGabrielDeviationLE_iff (Submodule.quotientComapSubtypeOrderIso hle) δ

/-- Antitone-sequence formulation of `PaperLib.Module.hasGabrielKrullDimLE_coe_iff_quotient`
quantified over antitone sequences `C : ℕ → Submodule R M`. -/
theorem Module.hasGabrielKrullDimLE_coe_iff_antitone_quotient (β : Ordinal.{v}) :
    Module.HasGabrielKrullDimLE R M (β : WithBot Ordinal.{v}) ↔
      ∀ C : ℕ → Submodule R M, Antitone C → ∃ N : ℕ, ∀ n ≥ N, ∃ δ < (β : WithBot Ordinal.{v}),
        Module.HasGabrielKrullDimLE R (↥(C n) ⧸ (C (n + 1)).comap (C n).subtype) δ := by
  rw [Module.hasGabrielKrullDimLE_coe_iff_quotient]
  constructor
  · intro h C hC
    exact h ⟨fun n ↦ OrderDual.toDual (C n), fun _ _ hmn ↦ hC hmn⟩
  · intro h c
    exact h (fun n ↦ OrderDual.ofDual (c n)) fun _ _ hmn ↦ c.monotone hmn

/-- **McConnell–Robson Lemma 6.2.4**: for any submodule $N \le M$ of a left $R$-module $M$ over a
ring $R$ and any $\gamma \in \mathrm{WithBot}\;\mathrm{Ordinal}.\{v\}$, one has
$\mathrm{Kdim}_R(M) \le \gamma \iff \mathrm{Kdim}_R(N) \le \gamma \wedge
\mathrm{Kdim}_R(M \⧸ N) \le \gamma$. -/
theorem Module.hasGabrielKrullDimLE_iff_submodule_and_quotient (N : Submodule R M)
    (γ : WithBot Ordinal.{v}) :
    Module.HasGabrielKrullDimLE R M γ ↔
      Module.HasGabrielKrullDimLE R N γ ∧ Module.HasGabrielKrullDimLE R (M ⧸ N) γ := by
  refine ⟨fun h ↦ ⟨Submodule.hasGabrielKrullDimLE N h,
    Submodule.Quotient.hasGabrielKrullDimLE N h⟩, ?_⟩
  induction γ using WellFoundedLT.induction generalizing M with
  | ind γ ih =>
    rintro ⟨hN, hMN⟩
    cases γ with
    | bot =>
      rw [Module.hasGabrielKrullDimLE_bot_iff] at hN hMN ⊢
      refine ⟨fun x y ↦ ?_⟩
      have hsub : N.mkQ (x - y) = 0 := Subsingleton.elim _ _
      have hmem : x - y ∈ N := (_root_.Submodule.ker_mkQ N) ▸ LinearMap.mem_ker.mp hsub
      have hzero : (⟨x - y, hmem⟩ : N) = 0 := Subsingleton.elim _ _
      exact sub_eq_zero.mp (congrArg Subtype.val hzero)
    | coe β =>
      rw [Module.hasGabrielKrullDimLE_coe_iff_antitone_quotient] at hN hMN ⊢
      intro C hC
      let A : ℕ → Submodule R N := fun n ↦ (C n).comap N.subtype
      let B : ℕ → Submodule R (M ⧸ N) := fun n ↦ (C n).map N.mkQ
      have hA : Antitone A := fun _ _ hmn ↦ _root_.Submodule.comap_mono (hC hmn)
      have hB : Antitone B := fun _ _ hmn ↦ _root_.Submodule.map_mono (hC hmn)
      obtain ⟨N₁, hN₁⟩ := hN A hA
      obtain ⟨N₂, hN₂⟩ := hMN B hB
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      obtain ⟨δ₁, hδ₁, hQ₁⟩ := hN₁ n ((le_max_left N₁ N₂).trans hn)
      obtain ⟨δ₂, hδ₂, hQ₂⟩ := hN₂ n ((le_max_right N₁ N₂).trans hn)
      let δ := max δ₁ δ₂
      have hδ_lt : δ < (β : WithBot Ordinal.{v}) := max_lt hδ₁ hδ₂
      let Csub : Submodule R ↥(C n) := (C (n + 1)).comap (C n).subtype
      let Bsub : Submodule R ↥(B n) := (B (n + 1)).comap (B n).subtype
      let toB : ↥(C n) →ₗ[R] ↥(B n) :=
        (N.mkQ.comp (C n).subtype).codRestrict (B n) fun x ↦ _root_.Submodule.mem_map_of_mem x.2
      have hker_le : Csub ≤ Bsub.comap toB := fun x hx ↦ _root_.Submodule.mem_map_of_mem hx
      let ψbar : (↥(C n) ⧸ Csub) →ₗ[R] (↥(B n) ⧸ Bsub) :=
        _root_.Submodule.mapQ Csub Bsub toB hker_le
      let K : Submodule R (↥(C n) ⧸ Csub) := LinearMap.ker ψbar
      have hQK_inj : Function.Injective (K.liftQ ψbar le_rfl) :=
        LinearMap.ker_eq_bot.mp (_root_.Submodule.ker_liftQ_eq_bot K ψbar le_rfl le_rfl)
      have hQK : Module.HasGabrielKrullDimLE R ((↥(C n) ⧸ Csub) ⧸ K) δ :=
        (hQ₂.mono (le_max_right δ₁ δ₂)).of_injective hQK_inj
      let Asub : Submodule R ↥(A n) := (A (n + 1)).comap (A n).subtype
      let toC : ↥(A n) →ₗ[R] ↥(C n) := (N.subtype.comp (A n).subtype).codRestrict (C n) fun y ↦ y.2
      have hA_ker : Asub ≤ Csub.comap toC := fun y hy ↦ hy
      let θ : (↥(A n) ⧸ Asub) →ₗ[R] (↥(C n) ⧸ Csub) :=
        _root_.Submodule.mapQ Asub Csub toC hA_ker
      have hθ_range : LinearMap.range θ = K := by
        refine le_antisymm ?_ ?_
        · rintro _ ⟨q, rfl⟩
          obtain ⟨y, rfl⟩ := _root_.Submodule.Quotient.mk_surjective _ q
          change ψbar (θ (_root_.Submodule.Quotient.mk y)) = 0
          change _root_.Submodule.Quotient.mk (toB (toC y)) = 0
          rw [_root_.Submodule.Quotient.mk_eq_zero]
          change N.mkQ y.1.1 ∈ B (n + 1)
          rw [_root_.Submodule.mkQ_apply, (_root_.Submodule.Quotient.mk_eq_zero N).mpr y.1.2]
          exact (B (n + 1)).zero_mem
        · intro q hq
          obtain ⟨x, rfl⟩ := _root_.Submodule.Quotient.mk_surjective _ q
          have hxB : toB x ∈ Bsub :=
            (_root_.Submodule.Quotient.mk_eq_zero Bsub).mp hq
          change N.mkQ x.1 ∈ (C (n + 1)).map N.mkQ at hxB
          obtain ⟨c, hcC, hcx⟩ := _root_.Submodule.mem_map.mp hxB
          have hsub_N : x.1 - c ∈ N := by
            rw [← _root_.Submodule.ker_mkQ N, LinearMap.mem_ker, map_sub, hcx, sub_self]
          have hc_Cn : c ∈ C n := hC (Nat.le_succ n) hcC
          have hsub_Cn : x.1 - c ∈ C n := (C n).sub_mem x.2 hc_Cn
          let y : ↥(A n) := ⟨⟨x.1 - c, hsub_N⟩, hsub_Cn⟩
          refine ⟨_root_.Submodule.Quotient.mk y, ?_⟩
          change _root_.Submodule.Quotient.mk (toC y) = _root_.Submodule.Quotient.mk x
          rw [_root_.Submodule.Quotient.eq]
          change (x.1 - c) - x.1 ∈ C (n + 1)
          have heq : (x.1 - c) - x.1 = -c := by abel
          rw [heq]
          exact (C (n + 1)).neg_mem hcC
      let θ_surj : (↥(A n) ⧸ Asub) →ₗ[R] K := θ.codRestrict K fun q ↦ hθ_range ▸ ⟨q, rfl⟩
      have hθ_surj : Function.Surjective θ_surj := by
        intro ⟨z, hz⟩
        obtain ⟨q, rfl⟩ := hθ_range ▸ hz
        exact ⟨q, rfl⟩
      have hK : Module.HasGabrielKrullDimLE R K δ :=
        (hQ₁.mono (le_max_left δ₁ δ₂)).of_surjective hθ_surj
      exact ⟨δ, hδ_lt, ih δ hδ_lt K ⟨hK, hQK⟩⟩

/-- Existence of Gabriel–Rentschler Krull dimension satisfies the two-out-of-three exactness law
for any submodule $N \le M$ over a ring $R$. -/
theorem Module.hasGabrielKrullDim_iff_submodule_and_quotient (N : Submodule R M) :
    Module.HasGabrielKrullDim R M ↔
      Module.HasGabrielKrullDim R N ∧ Module.HasGabrielKrullDim R (M ⧸ N) := by
  refine ⟨fun h ↦ ⟨Submodule.hasGabrielKrullDim N h, Submodule.Quotient.hasGabrielKrullDim N h⟩, ?_⟩
  rintro ⟨⟨γ₁, h₁⟩, ⟨γ₂, h₂⟩⟩
  exact ⟨max γ₁ γ₂, (Module.hasGabrielKrullDimLE_iff_submodule_and_quotient N _).mpr
    ⟨h₁.mono (le_max_left γ₁ γ₂), h₂.mono (le_max_right γ₁ γ₂)⟩⟩

/-- Exact-sequence maximum formula for Gabriel–Rentschler Krull dimension:
$\mathrm{Kdim}_R(M) = \max\{\mathrm{Kdim}_R(N), \mathrm{Kdim}_R(M \⧸ N)\}$. -/
theorem Module.gabrielKrullDim_eq_max_quotient (N : Submodule R M) :
    Module.gabrielKrullDim R M =
      max (Module.gabrielKrullDim R N) (Module.gabrielKrullDim R (M ⧸ N)) := by
  apply le_antisymm
  · cases hmax : max (Module.gabrielKrullDim R N) (Module.gabrielKrullDim R (M ⧸ N)) with
    | top => exact le_top
    | coe γ =>
      have hle : max (Module.gabrielKrullDim R N) (Module.gabrielKrullDim R (M ⧸ N)) ≤ ↑γ := hmax.le
      rw [max_le_iff, Module.gabrielKrullDim_le_coe_iff, Module.gabrielKrullDim_le_coe_iff] at hle
      exact (Module.gabrielKrullDim_le_coe_iff γ).mpr
        ((Module.hasGabrielKrullDimLE_iff_submodule_and_quotient N γ).mpr hle)
  · exact max_le (Submodule.gabrielKrullDim_le N) (Submodule.Quotient.gabrielKrullDim_le N)

/-- Binary direct product formula for Gabriel–Rentschler Krull dimension in the same universe:
$\mathrm{Kdim}_R(M \times P) = \max\{\mathrm{Kdim}_R(M), \mathrm{Kdim}_R(P)\}$. -/
theorem Module.gabrielKrullDim_prod {P : Type v} [AddCommGroup P] [Module R P] :
    Module.gabrielKrullDim R (M × P) =
      max (Module.gabrielKrullDim R M) (Module.gabrielKrullDim R P) := by
  let N : Submodule R (M × P) := LinearMap.ker (LinearMap.snd R M P)
  rw [Module.gabrielKrullDim_eq_max_quotient (M := M × P) N]
  have eN : M ≃ₗ[R] N :=
    _root_.LinearEquiv.ofBijective
      ((LinearMap.inl R M P).codRestrict N fun x ↦ by simp [N])
      ⟨fun x y h ↦ congrArg (fun z : N ↦ z.1.1) h, fun ⟨⟨x, y⟩, hy⟩ ↦ by
        have hy0 : y = 0 := hy
        subst hy0
        exact ⟨x, rfl⟩⟩
  have eQ : ((M × P) ⧸ N) ≃ₗ[R] P :=
    (LinearMap.snd R M P).quotKerEquivOfSurjective Prod.snd_surjective
  rw [LinearEquiv.gabrielKrullDim_eq eN, LinearEquiv.gabrielKrullDim_eq eQ]

/-- **McConnell–Robson Lemma 6.2.5**: every left Noetherian $R$-module over a ring $R$ has
Gabriel–Rentschler Krull dimension (`PaperLib.Module.HasGabrielKrullDim R M`). -/
theorem Module.hasGabrielKrullDim_of_isNoetherian [IsNoetherian R M] :
    Module.HasGabrielKrullDim R M := by
  have hquot : ∀ K : Submodule R M, Module.HasGabrielKrullDim R (M ⧸ K) := by
    intro K
    refine WellFounded.induction
      (C := fun K ↦ Module.HasGabrielKrullDim R (M ⧸ K)) wellFounded_gt K ?_
    intro K ih
    classical
    let Idx : Type v := {J : Submodule R M // K < J}
    choose γ hγ using fun j : Idx ↦ ih j.1 j.2
    let f : Idx → Ordinal.{v} := fun j ↦ Order.succOfWithBot (γ j)
    let β : Ordinal.{v} := ⨆ j : Idx, f j
    refine ⟨(β : WithBot Ordinal.{v}),
      (Module.hasGabrielKrullDimLE_coe_iff_antitone_quotient β).mpr fun C hC ↦ ?_⟩
    by_cases hzero : ∃ N₀ : ℕ, C N₀ = ⊥
    · obtain ⟨N₀, hN₀⟩ := hzero
      refine ⟨N₀, fun n hn ↦ ⟨⊥, WithBot.bot_lt_coe β, ?_⟩⟩
      have hCn : C n = ⊥ := eq_bot_iff.mpr (hN₀ ▸ hC hn)
      rw [Module.hasGabrielKrullDimLE_bot_iff]
      have hsub : Subsingleton ↥(C n) := hCn ▸ inferInstance
      exact ⟨fun a b ↦ by
        obtain ⟨x, rfl⟩ := _root_.Submodule.Quotient.mk_surjective _ a
        obtain ⟨y, rfl⟩ := _root_.Submodule.Quotient.mk_surjective _ b
        exact congrArg _root_.Submodule.Quotient.mk (@Subsingleton.elim _ hsub x y)⟩
    · push Not at hzero
      refine ⟨0, fun n _ ↦ ?_⟩
      let J : Submodule R M := (C (n + 1)).comap K.mkQ
      have hKJ : K < J := by
        refine lt_of_le_of_ne (_root_.Submodule.le_comap_mkQ K (C (n + 1))) fun heq ↦
          hzero (n + 1) ?_
        have hmap := congrArg (_root_.Submodule.map K.mkQ) heq.symm
        rwa [_root_.Submodule.map_comap_eq_of_surjective (_root_.Submodule.mkQ_surjective K),
          _root_.Submodule.mkQ_map_self] at hmap
      let j : Idx := ⟨J, hKJ⟩
      let Csub : Submodule R ↥(C n) := (C (n + 1)).comap (C n).subtype
      let φ : ↥(C n) →ₗ[R] M ⧸ J :=
        (_root_.Submodule.factor hKJ.le).comp (C n).subtype
      have hker : LinearMap.ker φ = Csub := by
        ext x
        obtain ⟨m, hm⟩ := _root_.Submodule.Quotient.mk_surjective K x.1
        change _root_.Submodule.factor hKJ.le x.1 = 0 ↔ x.1 ∈ C (n + 1)
        rw [← hm, _root_.Submodule.mapQ_apply, LinearMap.id_apply,
          _root_.Submodule.Quotient.mk_eq_zero]
        rfl
      have hinj : Function.Injective (Csub.liftQ φ hker.ge) :=
        LinearMap.ker_eq_bot.mp (_root_.Submodule.ker_liftQ_eq_bot Csub φ hker.ge hker.le)
      have hfj : f j ≤ β := le_ciSup Ordinal.bddAbove_of_small j
      exact ⟨γ j, (Order.lt_coe_succOfWithBot (γ j)).trans_le (WithBot.coe_le_coe.mpr hfj),
        (hγ j).of_injective hinj⟩
  exact (LinearEquiv.hasGabrielKrullDim_iff
    (_root_.Submodule.quotEquivOfEqBot (⊥ : Submodule R M) rfl)).mp (hquot ⊥)

end RingModule

section RingAndIntWitnesses

/-- Every left Noetherian ring $R$ has left Gabriel–Rentschler Krull dimension
(`PaperLib.Ring.HasLeftGabrielKrullDim R`). -/
theorem Ring.hasLeftGabrielKrullDim_of_isNoetherianRing {R : Type u} [Ring R]
    [IsNoetherianRing R] : Ring.HasLeftGabrielKrullDim R :=
  Module.hasGabrielKrullDim_of_isNoetherian

/-- The ring of integers $\mathbb{Z}$ has left Gabriel–Rentschler Krull dimension. -/
theorem Int.hasLeftGabrielKrullDim : Ring.HasLeftGabrielKrullDim ℤ :=
  Ring.hasLeftGabrielKrullDim_of_isNoetherianRing

/-- The ring of integers $\mathbb{Z}$ has left Gabriel–Rentschler Krull dimension equal to $1$. -/
theorem Int.leftGabrielKrullDim_eq_one : Ring.leftGabrielKrullDim ℤ = 1 := by
  have hnot0 : ¬ Module.HasGabrielKrullDimLE ℤ ℤ 0 := by
    rw [Module.hasGabrielKrullDimLE_zero_iff, ← monotone_stabilizes_iff_artinian]
    intro hstab
    let c : ℕ →o (Ideal ℤ)ᵒᵈ :=
      { toFun := fun n ↦ OrderDual.toDual (Ideal.span ({((2 : ℤ) ^ n)} : Set ℤ))
        monotone' := fun m n hmn ↦ by
          change Ideal.span ({((2 : ℤ) ^ n)} : Set ℤ) ≤ Ideal.span ({((2 : ℤ) ^ m)} : Set ℤ)
          rw [Ideal.span_singleton_le_span_singleton]
          exact pow_dvd_pow 2 hmn }
    obtain ⟨n, hn⟩ := hstab c
    have heq : Ideal.span ({((2 : ℤ) ^ n)} : Set ℤ) = Ideal.span ({((2 : ℤ) ^ (n + 1))} : Set ℤ) :=
      congrArg OrderDual.ofDual (hn (n + 1) (Nat.le_succ n))
    have hdvd : ((2 : ℤ) ^ (n + 1)) ∣ ((2 : ℤ) ^ n) :=
      Ideal.span_singleton_le_span_singleton.mp heq.le
    obtain ⟨q, hq⟩ := hdvd
    have hpow_ne : ((2 : ℤ) ^ n) ≠ 0 := pow_ne_zero n (by decide)
    have h1 : 1 = 2 * q :=
      mul_left_cancel₀ hpow_ne (by rw [mul_one, ← mul_assoc, ← pow_succ, ← hq])
    omega
  have hle1 : Module.HasGabrielKrullDimLE ℤ ℤ 1 := by
    have hone : (1 : WithBot Ordinal.{0}) = ((1 : Ordinal.{0}) : WithBot Ordinal.{0}) := rfl
    rw [hone, Module.hasGabrielKrullDimLE_coe_iff_antitone_quotient]
    intro C hC
    by_cases hzero : ∃ N₀ : ℕ, C N₀ = ⊥
    · obtain ⟨N₀, hN₀⟩ := hzero
      refine ⟨N₀, fun n hn ↦ ⟨⊥, WithBot.bot_lt_coe 1, ?_⟩⟩
      have hCn : C n = ⊥ := eq_bot_iff.mpr (hN₀ ▸ hC hn)
      rw [Module.hasGabrielKrullDimLE_bot_iff]
      have hsub : Subsingleton ↥(C n) := hCn ▸ inferInstance
      exact ⟨fun a b ↦ by
        obtain ⟨x, rfl⟩ := _root_.Submodule.Quotient.mk_surjective _ a
        obtain ⟨y, rfl⟩ := _root_.Submodule.Quotient.mk_surjective _ b
        exact congrArg _root_.Submodule.Quotient.mk (@Subsingleton.elim _ hsub x y)⟩
    · push Not at hzero
      refine ⟨0, fun n _ ↦ ⟨0, by simp, ?_⟩⟩
      rw [Module.hasGabrielKrullDimLE_zero_iff]
      obtain ⟨k, hkC, hk0⟩ := (_root_.Submodule.ne_bot_iff (C (n + 1))).mp (hzero (n + 1))
      have hspan_le : Ideal.span ({(k.natAbs : ℤ)} : Set ℤ) ≤ C (n + 1) := by
        rw [Ideal.span_singleton_le_iff_mem]
        rcases _root_.Int.natAbs_eq k with hpos | hneg
        · exact hpos ▸ hkC
        · exact neg_mem_iff.mp (hneg ▸ hkC)
      have hpos : 0 < k.natAbs := _root_.Int.natAbs_pos.mpr hk0
      have : NeZero k.natAbs := ⟨hpos.ne'⟩
      let eZMod : (ℤ ⧸ Ideal.span ({(k.natAbs : ℤ)} : Set ℤ)) ≃+* ZMod k.natAbs :=
        _root_.Int.quotientSpanNatEquivZMod k.natAbs
      have : Finite (ℤ ⧸ Ideal.span ({(k.natAbs : ℤ)} : Set ℤ)) :=
        Finite.of_equiv _ eZMod.symm.toEquiv
      have : Finite (ℤ ⧸ C (n + 1)) :=
        Finite.of_surjective _ (_root_.Submodule.factor_surjective hspan_le)
      let Csub : Submodule ℤ ↥(C n) := (C (n + 1)).comap (C n).subtype
      let ιQ : (↥(C n) ⧸ Csub) →ₗ[ℤ] ℤ ⧸ C (n + 1) :=
        _root_.Submodule.mapQ Csub (C (n + 1)) (C n).subtype le_rfl
      have hιQ : Function.Injective ιQ := by
        rw [← LinearMap.ker_eq_bot, _root_.Submodule.ker_mapQ]
        exact _root_.Submodule.mkQ_map_self Csub
      have : Finite (↥(C n) ⧸ Csub) := Finite.of_injective ιQ hιQ
      exact isArtinian_of_finite
  rw [Ring.leftGabrielKrullDim_def]
  apply le_antisymm
  · exact (Module.gabrielKrullDim_le_coe_iff 1).mpr hle1
  · by_contra! hlt
    cases hdev : Module.gabrielKrullDim ℤ ℤ with
    | top =>
      rw [hdev] at hlt
      exact not_top_lt hlt
    | coe γ =>
      have hγ : Module.HasGabrielKrullDimLE ℤ ℤ γ :=
        (Module.gabrielKrullDim_le_coe_iff γ).mp hdev.le
      rw [hdev] at hlt
      exact hnot0 (hγ.mono (Order.withBot_ordinal_le_zero_of_lt_one (WithTop.coe_lt_coe.mp hlt)))

/-- The rank-$2$ free $\mathbb{Z}$-module $\mathbb{Z} \times \mathbb{Z}$ has Gabriel–Rentschler
Krull dimension $1$. -/
theorem Int.gabrielKrullDim_prod_eq_one : Module.gabrielKrullDim ℤ (ℤ × ℤ) = 1 := by
  rw [Module.gabrielKrullDim_prod, ← Ring.leftGabrielKrullDim_def, Int.leftGabrielKrullDim_eq_one,
    max_self]

end RingAndIntWitnesses

end PaperLib
