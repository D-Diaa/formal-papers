/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RingTheory.Valuation.AlgebraicExtension
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

import PaperLib.RingTheory.Henselian.Valuation
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Ostrowski–Kaplansky Pseudo-Cauchy Sequences and Immediate Extensions

This module develops Ostrowski–Kaplansky pseudo-Cauchy sequences in Krull valued fields under
standard Lean axioms:

1. **Pseudo-Cauchy sequences and breadth**: defines `IsPseudoCauchySeq`, `IsPseudoLimit`, and the
   canonical breadth gauge `kaplanskyBreadth`, establishing breadth stability, strict monotonicity,
   finiteness, and the pseudo-limit characterization `kaplansky_isPseudoLimit_iff`.
2. **All-characteristic polynomial dichotomy**: defines `EventuallyValuationFixed`,
   `EventuallyValuationIncreasing`, `IsTranscendentalPseudoCauchy`, and
   `IsAlgebraicPseudoCauchy`, proving Kaplansky's all-characteristic polynomial dichotomy
   `kaplansky_polynomial_dichotomy` and mutual exclusivity `kaplansky_not_fixed_and_increasing`.
3. **Algebraic vs. transcendental immediate extensions**: proves the Ostrowski–Kaplansky immediate
   extension theorem `kaplansky_pseudoCauchy_algebraicOscillate`, yielding a minimal-degree monic
   irreducible polynomial in the algebraic case and the immediate transcendental extension
   `kaplanskyTranscendentalRatFuncVal` on `RatFunc K` in the transcendental case.

## Main definitions

- `PaperLib.ModelTheory.ValuedField.IsPseudoCauchySeq`,
  `PaperLib.ModelTheory.ValuedField.IsPseudoLimit`,
  `PaperLib.ModelTheory.ValuedField.kaplanskyBreadth`: pseudo-Cauchy sequences, pseudo-limits,
  and the canonical breadth gauge.
- `PaperLib.ModelTheory.ValuedField.EventuallyValuationFixed`,
  `PaperLib.ModelTheory.ValuedField.EventuallyValuationIncreasing`,
  `PaperLib.ModelTheory.ValuedField.IsTranscendentalPseudoCauchy`,
  `PaperLib.ModelTheory.ValuedField.IsAlgebraicPseudoCauchy`: polynomial valuation behavior and
  transcendental vs. algebraic type.
- `PaperLib.ModelTheory.ValuedField.kaplanskyTranscendentalPolyVal`,
  `PaperLib.ModelTheory.ValuedField.kaplanskyTranscendentalRatFuncVal`: eventual valuation on
  `K[X]` and its extension to `RatFunc K` in the transcendental case.

## Main results

- `PaperLib.ModelTheory.ValuedField.kaplanskyBreadth_eq_of_lt`,
  `PaperLib.ModelTheory.ValuedField.kaplanskyBreadth_strictMono`,
  `PaperLib.ModelTheory.ValuedField.kaplanskyBreadth_ne_top`,
  `PaperLib.ModelTheory.ValuedField.kaplansky_isPseudoLimit_iff`: breadth laws and pseudo-limit
  characterization.
- `PaperLib.ModelTheory.ValuedField.kaplansky_not_fixed_and_increasing`,
  `PaperLib.ModelTheory.ValuedField.kaplansky_polynomial_dichotomy`: Kaplansky's
  all-characteristic polynomial dichotomy.
- `PaperLib.ModelTheory.ValuedField.kaplansky_pseudoCauchy_algebraicOscillate`: Ostrowski–Kaplansky
  immediate extension theorem.

## References

* Irving Kaplansky, *Maximal fields with valuations*, Duke Mathematical Journal 9(2) (1942),
  pp. 303–321, DOI `10.1215/s0012-7094-42-00922-0`.
* Antonio J. Engler and Alexander Prestel, *Valued Fields*, Springer Monographs in Mathematics,
  Springer-Verlag, Berlin–Heidelberg, 2005, ISBN `978-3-540-24221-5`.
* Franz-Viktor Kuhlmann, *The algebra and model theory of tame valued fields*, Journal für die
  reine und angewandte Mathematik 719 (2016), pp. 1–43, DOI `10.1515/crelle-2014-0029`.

## Tags

valued field, pseudo-Cauchy sequence, Ostrowski–Kaplansky theorem, immediate extension,
model theory
-/

public section

namespace PaperLib.ModelTheory.ValuedField

open Polynomial IsLocalRing

section KaplanskyPseudoCauchy

variable {K Γ ι : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [LinearOrder ι]

/-- An Ostrowski–Kaplansky pseudo-Cauchy sequence in `(K, v)`. -/
def IsPseudoCauchySeq (v : AddValuation K (WithTop Γ)) (a : ι → K) : Prop :=
  ∀ α β γ, α < β → β < γ → v (a β - a α) < v (a γ - a β)

/-- Defining equality for `IsPseudoCauchySeq`. -/
theorem isPseudoCauchySeq_def (v : AddValuation K (WithTop Γ)) (a : ι → K) :
    IsPseudoCauchySeq v a = (∀ α β γ, α < β → β < γ → v (a β - a α) < v (a γ - a β)) := by
  unfold IsPseudoCauchySeq; rfl

/-- Characterization of `IsPseudoCauchySeq`. -/
theorem isPseudoCauchySeq_iff (v : AddValuation K (WithTop Γ)) (a : ι → K) :
    IsPseudoCauchySeq v a ↔ ∀ α β γ, α < β → β < γ → v (a β - a α) < v (a γ - a β) := by
  rw [isPseudoCauchySeq_def]

/-- A pseudo-limit `x : K` of `a : ι → K`. -/
def IsPseudoLimit (v : AddValuation K (WithTop Γ)) (a : ι → K) (x : K) : Prop :=
  ∀ α β, α < β → v (x - a α) < v (x - a β)

/-- Defining equality for `IsPseudoLimit`. -/
theorem isPseudoLimit_def (v : AddValuation K (WithTop Γ)) (a : ι → K) (x : K) :
    IsPseudoLimit v a x = (∀ α β, α < β → v (x - a α) < v (x - a β)) := by
  unfold IsPseudoLimit; rfl

/-- Characterization of `IsPseudoLimit`. -/
theorem isPseudoLimit_iff (v : AddValuation K (WithTop Γ)) (a : ι → K) (x : K) :
    IsPseudoLimit v a x ↔ ∀ α β, α < β → v (x - a α) < v (x - a β) := by
  rw [isPseudoLimit_def]

/-- `v (f (a α))` is eventually constant along `a`. -/
def EventuallyValuationFixed (v : AddValuation K (WithTop Γ)) (a : ι → K) (f : K[X]) : Prop :=
  ∃ α₀, ∀ α, α₀ ≤ α → v (f.eval (a α)) = v (f.eval (a α₀))

/-- Defining equality for `EventuallyValuationFixed`. -/
theorem eventuallyValuationFixed_def (v : AddValuation K (WithTop Γ)) (a : ι → K) (f : K[X]) :
    EventuallyValuationFixed v a f =
      (∃ α₀, ∀ α, α₀ ≤ α → v (f.eval (a α)) = v (f.eval (a α₀))) := by
  unfold EventuallyValuationFixed; rfl

/-- Characterization of `EventuallyValuationFixed`. -/
theorem eventuallyValuationFixed_iff (v : AddValuation K (WithTop Γ)) (a : ι → K) (f : K[X]) :
    EventuallyValuationFixed v a f ↔
      ∃ α₀, ∀ α, α₀ ≤ α → v (f.eval (a α)) = v (f.eval (a α₀)) := by
  rw [eventuallyValuationFixed_def]

/-- `v (f (a α))` is eventually strictly increasing along `a`. -/
def EventuallyValuationIncreasing (v : AddValuation K (WithTop Γ)) (a : ι → K) (f : K[X]) :
    Prop :=
  ∃ α₀, ∀ α β, α₀ ≤ α → α < β → v (f.eval (a α)) < v (f.eval (a β))

/-- Defining equality for `EventuallyValuationIncreasing`. -/
theorem eventuallyValuationIncreasing_def (v : AddValuation K (WithTop Γ)) (a : ι → K)
    (f : K[X]) :
    EventuallyValuationIncreasing v a f =
      (∃ α₀, ∀ α β, α₀ ≤ α → α < β → v (f.eval (a α)) < v (f.eval (a β))) := by
  unfold EventuallyValuationIncreasing; rfl

/-- Characterization of `EventuallyValuationIncreasing`. -/
theorem eventuallyValuationIncreasing_iff (v : AddValuation K (WithTop Γ)) (a : ι → K)
    (f : K[X]) :
    EventuallyValuationIncreasing v a f ↔
      ∃ α₀, ∀ α β, α₀ ≤ α → α < β → v (f.eval (a α)) < v (f.eval (a β)) := by
  rw [eventuallyValuationIncreasing_def]

/-- A pseudo-Cauchy sequence of transcendental type. -/
def IsTranscendentalPseudoCauchy (v : AddValuation K (WithTop Γ)) (a : ι → K) : Prop :=
  ∀ f : K[X], f ≠ 0 → EventuallyValuationFixed v a f

/-- Defining equality for `IsTranscendentalPseudoCauchy`. -/
theorem isTranscendentalPseudoCauchy_def (v : AddValuation K (WithTop Γ)) (a : ι → K) :
    IsTranscendentalPseudoCauchy v a =
      (∀ f : K[X], f ≠ 0 → EventuallyValuationFixed v a f) := by
  unfold IsTranscendentalPseudoCauchy; rfl

/-- Characterization of `IsTranscendentalPseudoCauchy`. -/
theorem isTranscendentalPseudoCauchy_iff (v : AddValuation K (WithTop Γ)) (a : ι → K) :
    IsTranscendentalPseudoCauchy v a ↔
      ∀ f : K[X], f ≠ 0 → EventuallyValuationFixed v a f := by
  rw [isTranscendentalPseudoCauchy_def]

/-- A pseudo-Cauchy sequence of algebraic type. -/
def IsAlgebraicPseudoCauchy (v : AddValuation K (WithTop Γ)) (a : ι → K) : Prop :=
  ∃ f : K[X], f ≠ 0 ∧ EventuallyValuationIncreasing v a f

/-- Defining equality for `IsAlgebraicPseudoCauchy`. -/
theorem isAlgebraicPseudoCauchy_def (v : AddValuation K (WithTop Γ)) (a : ι → K) :
    IsAlgebraicPseudoCauchy v a =
      (∃ f : K[X], f ≠ 0 ∧ EventuallyValuationIncreasing v a f) := by
  unfold IsAlgebraicPseudoCauchy; rfl

/-- Characterization of `IsAlgebraicPseudoCauchy`. -/
theorem isAlgebraicPseudoCauchy_iff (v : AddValuation K (WithTop Γ)) (a : ι → K) :
    IsAlgebraicPseudoCauchy v a ↔
      ∃ f : K[X], f ≠ 0 ∧ EventuallyValuationIncreasing v a f := by
  rw [isAlgebraicPseudoCauchy_def]

private theorem addVal_ne_top {L Λ : Type*} [Field L] [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] (v : AddValuation L (WithTop Λ)) {x : L} (hx : x ≠ 0) : v x ≠ ⊤ :=
  (AddValuation.isKrull_iff_forall_ne_top v).mp (AddValuation.isKrull_of_field v) x hx

private theorem addVal_add_eq_of_lt {L Λ : Type*} [Field L] [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] (v : AddValuation L (WithTop Λ)) {x y : L} (h : v x < v y) :
    v (x + y) = v x :=
  (v.map_add_of_distinct_val h.ne).trans (min_eq_left h.le)

private theorem addVal_div_add {L Λ : Type*} [Field L] [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] (v : AddValuation L (WithTop Λ)) (x : L) {y : L} (hy : y ≠ 0) :
    v (x / y) + v y = v x := by
  rw [← v.map_mul, div_mul_cancel₀ _ hy]

private theorem addVal_zero_lt_div_iff {L Λ : Type*} [Field L] [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] (v : AddValuation L (WithTop Λ)) (x : L) {y : L} (hy : y ≠ 0) :
    0 < v (x / y) ↔ v y < v x := by
  have hsum := addVal_div_add v x hy
  cases hv : v y with
  | top => exact absurd hv (addVal_ne_top v hy)
  | coe gy =>
    cases hq : v (x / y) with
    | top => rw [hv, hq, top_add] at hsum; rw [← hsum]; simp
    | coe gq =>
      rw [hv, hq, ← WithTop.coe_add] at hsum; rw [← hsum]
      simp only [← WithTop.coe_zero, WithTop.coe_lt_coe, lt_add_iff_pos_left]

private theorem addVal_zero_le_div_iff {L Λ : Type*} [Field L] [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] (v : AddValuation L (WithTop Λ)) (x : L) {y : L} (hy : y ≠ 0) :
    0 ≤ v (x / y) ↔ v y ≤ v x := by
  have hsum := addVal_div_add v x hy
  cases hv : v y with
  | top => exact absurd hv (addVal_ne_top v hy)
  | coe gy =>
    cases hq : v (x / y) with
    | top => rw [hv, hq, top_add] at hsum; rw [← hsum]; simp
    | coe gq =>
      rw [hv, hq, ← WithTop.coe_add] at hsum; rw [← hsum]
      simp only [← WithTop.coe_zero, WithTop.coe_le_coe, le_add_iff_nonneg_left]

private theorem addVal_prod_multiset {L Λ : Type*} [Field L] [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] (w : AddValuation L (WithTop Λ)) (s : Multiset L) :
    w s.prod = (s.map w).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [w.map_one]
  | cons a s ih => simp [w.map_mul, ih]

/-- The canonical breadth gauge `γ_α = v (a β - a α)` for any `β > α`. -/
noncomputable def kaplanskyBreadth [NoMaxOrder ι] (v : AddValuation K (WithTop Γ))
    (a : ι → K) (α : ι) : WithTop Γ :=
  v (a (exists_gt α).choose - a α)

/-- Defining formula for `kaplanskyBreadth`. -/
theorem kaplanskyBreadth_def [NoMaxOrder ι] (v : AddValuation K (WithTop Γ))
    (a : ι → K) (α : ι) :
    kaplanskyBreadth v a α = v (a (exists_gt α).choose - a α) := by
  unfold kaplanskyBreadth; rfl

/-- Breadth stability: for a pseudo-Cauchy sequence `a` and `α < β`, `v (a β - a α) = γ_α`. -/
theorem kaplanskyBreadth_eq_of_lt [NoMaxOrder ι] {v : AddValuation K (WithTop Γ)} {a : ι → K}
    (ha : IsPseudoCauchySeq v a) {α β : ι} (hαβ : α < β) :
    v (a β - a α) = kaplanskyBreadth v a α := by
  rw [kaplanskyBreadth_def]
  set β₀ := (exists_gt α).choose; obtain ⟨γ, hγ⟩ := exists_gt (max β β₀)
  have h1 : v (a γ - a α) = v (a β - a α) := by
    rw [show a γ - a α = (a β - a α) + (a γ - a β) by ring]
    exact addVal_add_eq_of_lt v (ha α β γ hαβ (lt_of_le_of_lt (le_max_left _ _) hγ))
  have h2 : v (a γ - a α) = v (a β₀ - a α) := by
    rw [show a γ - a α = (a β₀ - a α) + (a γ - a β₀) by ring]
    exact addVal_add_eq_of_lt v
      (ha α β₀ γ (exists_gt α).choose_spec (lt_of_le_of_lt (le_max_right _ _) hγ))
  exact h1.symm.trans h2

/-- Strict monotonicity of the breadth sequence `α ↦ γ_α`. -/
theorem kaplanskyBreadth_strictMono [NoMaxOrder ι] {v : AddValuation K (WithTop Γ)} {a : ι → K}
    (ha : IsPseudoCauchySeq v a) : StrictMono (kaplanskyBreadth v a) := fun α β hαβ ↦ by
  obtain ⟨γ, hβγ⟩ := exists_gt β
  rw [← kaplanskyBreadth_eq_of_lt ha hαβ, ← kaplanskyBreadth_eq_of_lt ha hβγ]
  exact ha α β γ hαβ hβγ

/-- Breadth values of a pseudo-Cauchy sequence never equal `⊤`. -/
theorem kaplanskyBreadth_ne_top [NoMaxOrder ι] {v : AddValuation K (WithTop Γ)} {a : ι → K}
    (ha : IsPseudoCauchySeq v a) (α : ι) : kaplanskyBreadth v a α ≠ ⊤ := by
  obtain ⟨β, hαβ⟩ := exists_gt α
  exact ne_top_of_lt ((kaplanskyBreadth_strictMono ha hαβ).trans_le le_top)

/-- Pseudo-limit characterization: `x` is a pseudo-limit iff `v (x - a α) = γ_α` for all `α`. -/
theorem kaplansky_isPseudoLimit_iff [NoMaxOrder ι] {v : AddValuation K (WithTop Γ)} {a : ι → K}
    (ha : IsPseudoCauchySeq v a) {x : K} :
    IsPseudoLimit v a x ↔ ∀ α, v (x - a α) = kaplanskyBreadth v a α := by
  refine ⟨fun hx α ↦ ?_,
    fun hx α β hαβ ↦ by rw [hx α, hx β]; exact kaplanskyBreadth_strictMono ha hαβ⟩
  obtain ⟨β, hαβ⟩ := exists_gt α
  rw [← kaplanskyBreadth_eq_of_lt ha hαβ, show a β - a α = (x - a α) + -(x - a β) by ring]
  exact (addVal_add_eq_of_lt v (by rw [v.map_neg]; exact hx α β hαβ)).symm

private theorem withTop_divHull_lt_iff {x y : WithTop Γ} :
    WithTop.map ((↑) : Γ → DivisibleHull Γ) x < WithTop.map ((↑) : Γ → DivisibleHull Γ) y ↔
      x < y := by
  cases x with
  | top => simp
  | coe a =>
    cases y with
    | top => simp
    | coe b =>
      simp only [WithTop.map_coe, WithTop.coe_lt_coe]
      simpa [DivisibleHull.mk] using (DivisibleHull.mk_lt_mk (m := a) (m' := b) (s := 1) (s' := 1))

private theorem withTop_divHull_eq_iff {x y : WithTop Γ} :
    WithTop.map ((↑) : Γ → DivisibleHull Γ) x = WithTop.map ((↑) : Γ → DivisibleHull Γ) y ↔
      x = y :=
  ⟨fun h ↦ le_antisymm (le_of_not_gt fun g ↦ ne_of_gt (withTop_divHull_lt_iff.mpr g) h)
      (le_of_not_gt fun g ↦ ne_of_lt (withTop_divHull_lt_iff.mpr g) h), fun h ↦ by rw [h]⟩

private theorem kaplansky_root_dichotomy {L Λ : Type*} [Field L] [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] [NoMaxOrder ι] {w : AddValuation L (WithTop Λ)} {b : ι → L}
    (hb : IsPseudoCauchySeq w b) (r : L) :
    (∃ α₀, w (b α₀ - r) < kaplanskyBreadth w b α₀ ∧
      ∀ α, α₀ ≤ α → w (b α - r) = w (b α₀ - r)) ∨
    (∀ α, w (b α - r) = kaplanskyBreadth w b α) := by
  by_cases h : ∃ α₀, w (b α₀ - r) < kaplanskyBreadth w b α₀
  · left; obtain ⟨α₀, hlt⟩ := h; refine ⟨α₀, hlt, fun α hα ↦ ?_⟩
    rcases eq_or_lt_of_le hα with rfl | hα_gt; · rfl
    rw [show b α - r = (b α₀ - r) + (b α - b α₀) by ring]
    exact addVal_add_eq_of_lt w (by rwa [kaplanskyBreadth_eq_of_lt hb hα_gt])
  · right; push Not at h; intro α; apply le_antisymm _ (h α)
    obtain ⟨β, hαβ⟩ := exists_gt α
    have hltβ := lt_of_lt_of_le (kaplanskyBreadth_strictMono hb hαβ) (h β)
    by_contra hgt; push Not at hgt; have hmin := w.map_sub (b β - r) (b α - r)
    rw [show (b β - r) - (b α - r) = b β - b α by ring, kaplanskyBreadth_eq_of_lt hb hαβ] at hmin
    exact not_lt_of_ge hmin (lt_min hltβ hgt)

private theorem kaplansky_roots_all_fixed {L Λ : Type*} [Field L] [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] [NoMaxOrder ι] [Nonempty ι] {w : AddValuation L (WithTop Λ)}
    {b : ι → L} (hb : IsPseudoCauchySeq w b) (s : Multiset L)
    (hno : ∀ r ∈ s, ¬ ∀ α, w (b α - r) = kaplanskyBreadth w b α) :
    ∃ α₁, ∀ r ∈ s, ∀ α, α₁ ≤ α →
      w (b α - r) = w (b α₁ - r) ∧ w (b α - r) < kaplanskyBreadth w b α := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨Classical.arbitrary ι, fun _ hr ↦ by simp at hr⟩
  | cons r s ih =>
    obtain ⟨αr, hltr, hfixr⟩ := (kaplansky_root_dichotomy hb r).resolve_right
      (hno r (Multiset.mem_cons_self r s))
    obtain ⟨α₂, h₂⟩ := ih fun x hx ↦ hno x (Multiset.mem_cons_of_mem hx)
    refine ⟨max αr α₂, fun x hx α hα ↦ ?_⟩
    rcases Multiset.mem_cons.mp hx with rfl | hxs
    · have h1 := hfixr α (le_trans (le_max_left _ _) hα)
      exact ⟨h1.trans (hfixr (max αr α₂) (le_max_left _ _)).symm,
        by rw [h1]; exact lt_of_lt_of_le hltr
             ((kaplanskyBreadth_strictMono hb).monotone (le_trans (le_max_left _ _) hα))⟩
    · have ha := h₂ x hxs α (le_trans (le_max_right _ _) hα)
      exact ⟨ha.1.trans (h₂ x hxs (max αr α₂) (le_max_right _ _)).1.symm, ha.2⟩

private theorem kaplansky_multiset_sum_lt {L Λ : Type*} [Field L] [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] [NoMaxOrder ι] [Nonempty ι] {w : AddValuation L (WithTop Λ)}
    {b : ι → L} (hb : IsPseudoCauchySeq w b) (s : Multiset L)
    (hex : ∃ r ∈ s, ∀ α, w (b α - r) = kaplanskyBreadth w b α) :
    ∃ α₀, ∀ α β, α₀ ≤ α → α < β →
      (s.map fun r ↦ w (b α - r)).sum < (s.map fun r ↦ w (b β - r)).sum := by
  have hmono : ∀ t : Multiset L, ∃ α₁, ∀ α β, α₁ ≤ α → α < β →
      (t.map fun x ↦ w (b α - x)).sum ≤ (t.map fun x ↦ w (b β - x)).sum ∧
      (t.map fun x ↦ w (b α - x)).sum ≠ ⊤ := fun t ↦ by
    induction t using Multiset.induction_on with
    | empty => exact ⟨Classical.arbitrary ι, fun _ _ _ _ ↦ by simp⟩
    | cons x t iht =>
      obtain ⟨α₂, h₂⟩ := iht
      rcases kaplansky_root_dichotomy hb x with ⟨α₁, hlt1, hfix1⟩ | hinc1
      · refine ⟨max α₁ α₂, fun α β hα hαβ ↦ ?_⟩
        obtain ⟨hle2, hnt2⟩ := h₂ α β (le_trans (le_max_right _ _) hα) hαβ
        simp only [Multiset.map_cons, Multiset.sum_cons, hfix1 α (le_trans (le_max_left _ _) hα),
          hfix1 β (le_trans (le_max_left _ _) (le_trans hα hαβ.le)), ne_eq, WithTop.add_eq_top,
          not_or]
        exact ⟨add_le_add_right hle2 _, ne_top_of_lt hlt1, hnt2⟩
      · refine ⟨α₂, fun α β hα hαβ ↦ ?_⟩
        obtain ⟨hle2, hnt2⟩ := h₂ α β hα hαβ
        simp only [Multiset.map_cons, Multiset.sum_cons, hinc1 α, hinc1 β, ne_eq,
          WithTop.add_eq_top, not_or]
        exact ⟨add_le_add (kaplanskyBreadth_strictMono hb hαβ).le hle2,
          kaplanskyBreadth_ne_top hb α, hnt2⟩
  obtain ⟨r, hr, hrinc⟩ := hex; obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hr
  obtain ⟨α₂, h₂⟩ := hmono t; refine ⟨α₂, fun α β hα hαβ ↦ ?_⟩
  obtain ⟨hle2, hnt2⟩ := h₂ α β hα hαβ
  simp only [Multiset.map_cons, Multiset.sum_cons, hrinc α, hrinc β]
  rw [add_comm (kaplanskyBreadth w b α), add_comm (kaplanskyBreadth w b β)]
  exact WithTop.add_lt_add_of_le_of_lt hnt2 hle2 (kaplanskyBreadth_strictMono hb hαβ)

/-- Mutual exclusivity of eventually fixed vs. eventually strictly increasing valuations. -/
theorem kaplansky_not_fixed_and_increasing [NoMaxOrder ι] {v : AddValuation K (WithTop Γ)}
    {a : ι → K} {f : K[X]} :
    ¬ (EventuallyValuationFixed v a f ∧ EventuallyValuationIncreasing v a f) := by
  rintro ⟨⟨α₁, h₁⟩, ⟨α₂, h₂⟩⟩; obtain ⟨β, hαβ⟩ := exists_gt (max α₁ α₂)
  exact ne_of_lt (h₂ (max α₁ α₂) β (le_max_right _ _) hαβ)
    ((h₁ (max α₁ α₂) (le_max_left _ _)).trans (h₁ β (le_trans (le_max_left _ _) hαβ.le)).symm)

private theorem kaplansky_algClosure_eval
    {v : AddValuation K (WithTop Γ)} {a : ι → K} (ha : IsPseudoCauchySeq v a) :
    ∃ (w : AddValuation (AlgebraicClosure K) (WithTop (DivisibleHull Γ))),
      (∀ c : K, w (algebraMap K (AlgebraicClosure K) c) =
        WithTop.map ((↑) : Γ → DivisibleHull Γ) (v c)) ∧
      IsPseudoCauchySeq w (fun α ↦ algebraMap K (AlgebraicClosure K) (a α)) := by
  obtain ⟨B, hB⟩ := ValuationSubring.exists_comap_eq (L := AlgebraicClosure K) v.valuationSubring
  refine ⟨v.ofValuationSubringExtensionToDivisibleHull B hB,
    v.ofValuationSubringExtensionToDivisibleHull_algebraMap B hB, fun α β γ hαβ hβγ ↦ ?_⟩
  rw [← map_sub, ← map_sub, v.ofValuationSubringExtensionToDivisibleHull_algebraMap,
    v.ofValuationSubringExtensionToDivisibleHull_algebraMap, withTop_divHull_lt_iff]
  exact ha α β γ hαβ hβγ

/-- **Kaplansky's Lemma 5 (all-characteristic polynomial dichotomy)**: for any nonzero polynomial
`f : K[X]` and pseudo-Cauchy sequence `a` in `(K, v)`, `v (f (a α))` is either eventually constant
or eventually strictly increasing, and never both. -/
theorem kaplansky_polynomial_dichotomy [NoMaxOrder ι] [Nonempty ι]
    {v : AddValuation K (WithTop Γ)} {a : ι → K} (ha : IsPseudoCauchySeq v a)
    {f : K[X]} (hf : f ≠ 0) :
    (EventuallyValuationFixed v a f ∨ EventuallyValuationIncreasing v a f) ∧
      ¬ (EventuallyValuationFixed v a f ∧ EventuallyValuationIncreasing v a f) := by
  refine ⟨?_, kaplansky_not_fixed_and_increasing⟩
  obtain ⟨w, hw_map, hb⟩ := kaplansky_algClosure_eval ha
  let ιK := algebraMap K (AlgebraicClosure K)
  let b : ι → AlgebraicClosure K := fun α ↦ ιK (a α)
  let fL := f.map ιK; have hfL_ne : fL ≠ 0 := Polynomial.map_ne_zero hf
  have hw_eval : ∀ α, w (ιK (f.eval (a α))) =
      w fL.leadingCoeff + (fL.roots.map fun r ↦ w (b α - r)).sum := fun α ↦ by
    rw [← Polynomial.eval_map_apply ιK (a α), (IsAlgClosed.splits fL).eval_eq_prod_roots,
      w.map_mul, addVal_prod_multiset, Multiset.map_map]; rfl
  by_cases hex : ∃ r ∈ fL.roots, ∀ α, w (b α - r) = kaplanskyBreadth w b α
  · right; obtain ⟨α₀, hinc⟩ := kaplansky_multiset_sum_lt hb fL.roots hex
    exact ⟨α₀, fun α β hα hαβ ↦ by
      rw [← withTop_divHull_lt_iff, ← hw_map, ← hw_map, hw_eval α, hw_eval β]
      exact WithTop.add_lt_add_of_le_of_lt
        (addVal_ne_top w (Polynomial.leadingCoeff_ne_zero.mpr hfL_ne)) le_rfl (hinc α β hα hαβ)⟩
  · left
    obtain ⟨α₀, hfix⟩ := kaplansky_roots_all_fixed hb fL.roots fun r hr h ↦ hex ⟨r, hr, h⟩
    refine ⟨α₀, fun α hα ↦ ?_⟩
    rw [← withTop_divHull_eq_iff, ← hw_map, ← hw_map, hw_eval α, hw_eval α₀]
    congr 2; exact Multiset.map_congr rfl fun r hr ↦ (hfix r hr α hα).1

private noncomputable def kaplanskyPolyValFun
    (v : AddValuation K (WithTop Γ)) (a : ι → K)
    (htr : IsTranscendentalPseudoCauchy v a) (f : K[X]) : WithTop Γ := by
  classical exact if hf : f = 0 then ⊤ else v (f.eval (a (htr f hf).choose))

private theorem kaplanskyPolyValFun_eq
    {v : AddValuation K (WithTop Γ)} {a : ι → K} (htr : IsTranscendentalPseudoCauchy v a)
    {f : K[X]} (hf : f ≠ 0) {α₀ : ι} (hα₀ : ∀ α, α₀ ≤ α → v (f.eval (a α)) = v (f.eval (a α₀))) :
    kaplanskyPolyValFun v a htr f = v (f.eval (a α₀)) := by
  classical unfold kaplanskyPolyValFun; split_ifs with h
  · exact absurd h hf
  · exact ((htr f hf).choose_spec (max (htr f hf).choose α₀) (le_max_left _ _)).symm.trans
      (hα₀ (max (htr f hf).choose α₀) (le_max_right _ _))

private theorem kaplanskyPolyValFun_ne_top [NoMaxOrder ι]
    {v : AddValuation K (WithTop Γ)} {a : ι → K}
    (ha : IsPseudoCauchySeq v a) (htr : IsTranscendentalPseudoCauchy v a)
    {f : K[X]} (hf : f ≠ 0) : kaplanskyPolyValFun v a htr f ≠ ⊤ := by
  classical
  have hinj : Function.Injective a := fun α β hab ↦ by
    rcases lt_trichotomy α β with h | rfl | h
    · exfalso; have hne := kaplanskyBreadth_ne_top ha α
      rw [← kaplanskyBreadth_eq_of_lt ha h, hab, sub_self, v.map_zero] at hne; exact hne rfl
    · rfl
    · exfalso; have hne := kaplanskyBreadth_ne_top ha β
      rw [← kaplanskyBreadth_eq_of_lt ha h, hab, sub_self, v.map_zero] at hne; exact hne rfl
  obtain ⟨α, hα_ge, hα_not⟩ := ((Set.Ici_infinite (htr f hf).choose).sdiff
    (f.roots.toFinset.finite_toSet.preimage hinj.injOn)).nonempty
  have heval_ne : f.eval (a α) ≠ 0 := fun h0 ↦
    hα_not (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr h0))
  rw [kaplanskyPolyValFun_eq htr hf (htr f hf).choose_spec, ← (htr f hf).choose_spec α hα_ge]
  exact addVal_ne_top v heval_ne

/-- Eventual polynomial valuation on `K[X]` attached to a transcendental pseudo-Cauchy sequence. -/
noncomputable def kaplanskyTranscendentalPolyVal [Nonempty ι]
    (v : AddValuation K (WithTop Γ)) (a : ι → K)
    (htr : IsTranscendentalPseudoCauchy v a) : AddValuation K[X] (WithTop Γ) :=
  AddValuation.of (kaplanskyPolyValFun v a htr) (by classical simp [kaplanskyPolyValFun])
    (by rw [kaplanskyPolyValFun_eq htr one_ne_zero (α₀ := Classical.arbitrary ι)
          (fun _ _ ↦ by simp)]; simp [v.map_one])
    (fun f g ↦ by
      by_cases hf : f = 0; · subst hf; classical simp [kaplanskyPolyValFun]
      by_cases hg : g = 0; · subst hg; classical simp [kaplanskyPolyValFun]
      by_cases hfg : f + g = 0; · rw [hfg]; classical simp [kaplanskyPolyValFun]
      let α := max (htr f hf).choose (max (htr g hg).choose (htr (f + g) hfg).choose)
      rw [kaplanskyPolyValFun_eq htr hf (htr f hf).choose_spec,
        kaplanskyPolyValFun_eq htr hg (htr g hg).choose_spec,
        kaplanskyPolyValFun_eq htr hfg (htr (f + g) hfg).choose_spec,
        ← (htr f hf).choose_spec α (le_max_left _ _),
        ← (htr g hg).choose_spec α (le_trans (le_max_left _ _) (le_max_right _ _)),
        ← (htr (f + g) hfg).choose_spec α (le_trans (le_max_right _ _) (le_max_right _ _)),
        Polynomial.eval_add]; exact v.map_add _ _)
    (fun f g ↦ by
      by_cases hf : f = 0; · subst hf; classical simp [kaplanskyPolyValFun]
      by_cases hg : g = 0; · subst hg; classical simp [kaplanskyPolyValFun]
      have hfg := mul_ne_zero hf hg
      let α := max (htr f hf).choose (max (htr g hg).choose (htr (f * g) hfg).choose)
      rw [kaplanskyPolyValFun_eq htr hf (htr f hf).choose_spec,
        kaplanskyPolyValFun_eq htr hg (htr g hg).choose_spec,
        kaplanskyPolyValFun_eq htr hfg (htr (f * g) hfg).choose_spec,
        ← (htr f hf).choose_spec α (le_max_left _ _),
        ← (htr g hg).choose_spec α (le_trans (le_max_left _ _) (le_max_right _ _)),
        ← (htr (f * g) hfg).choose_spec α (le_trans (le_max_right _ _) (le_max_right _ _)),
        Polynomial.eval_mul]; exact v.map_mul _ _)

/-- The immediate transcendental Krull valuation on `RatFunc K` determined by `a : ι → K`. -/
noncomputable def kaplanskyTranscendentalRatFuncVal [NoMaxOrder ι] [Nonempty ι]
    (v : AddValuation K (WithTop Γ)) (a : ι → K)
    (ha : IsPseudoCauchySeq v a) (htr : IsTranscendentalPseudoCauchy v a) :
    AddValuation (RatFunc K) (WithTop Γ) :=
  (kaplanskyTranscendentalPolyVal v a htr).extendToFractionRing
    ((AddValuation.isKrull_iff _).mp ((AddValuation.isKrull_iff_forall_ne_top _).mpr
      fun _ hf ↦ kaplanskyPolyValFun_ne_top ha htr hf)) (RatFunc K)

/-- Value of `kaplanskyTranscendentalPolyVal` on a scalar polynomial `Polynomial.C c`. -/
@[simp] theorem kaplanskyTranscendentalPolyVal_C [Nonempty ι]
    {v : AddValuation K (WithTop Γ)} {a : ι → K}
    (htr : IsTranscendentalPseudoCauchy v a) (c : K) :
    kaplanskyTranscendentalPolyVal v a htr (Polynomial.C c) = v c := by
  change kaplanskyPolyValFun v a htr (Polynomial.C c) = v c
  by_cases hc0 : c = 0; · subst hc0; classical simp [kaplanskyPolyValFun, v.map_zero]
  rw [kaplanskyPolyValFun_eq htr (Polynomial.C_ne_zero.mpr hc0)
    (α₀ := Classical.arbitrary ι) (fun _ _ ↦ by simp)]; simp

/-- Value of `kaplanskyTranscendentalRatFuncVal` on polynomial elements of `RatFunc K`. -/
@[simp] theorem kaplanskyTranscendentalRatFuncVal_algebraMap [NoMaxOrder ι] [Nonempty ι]
    {v : AddValuation K (WithTop Γ)} {a : ι → K}
    (ha : IsPseudoCauchySeq v a) (htr : IsTranscendentalPseudoCauchy v a) (f : K[X]) :
    kaplanskyTranscendentalRatFuncVal v a ha htr (algebraMap K[X] (RatFunc K) f) =
      kaplanskyTranscendentalPolyVal v a htr f := by
  unfold kaplanskyTranscendentalRatFuncVal
  exact AddValuation.extendToFractionRing_algebraMap _ _ _ f

/-- Restriction of `kaplanskyTranscendentalRatFuncVal` to constant scalars `RatFunc.C c`. -/
@[simp] theorem kaplanskyTranscendentalRatFuncVal_C [NoMaxOrder ι] [Nonempty ι]
    {v : AddValuation K (WithTop Γ)} {a : ι → K}
    (ha : IsPseudoCauchySeq v a) (htr : IsTranscendentalPseudoCauchy v a) (c : K) :
    kaplanskyTranscendentalRatFuncVal v a ha htr (RatFunc.C c) = v c := by
  rw [← RatFunc.algebraMap_C, kaplanskyTranscendentalRatFuncVal_algebraMap,
    kaplanskyTranscendentalPolyVal_C]

/-- Restriction of `kaplanskyTranscendentalRatFuncVal` along `algebraMap K (RatFunc K)`. -/
theorem kaplanskyTranscendentalRatFuncVal_algebraMap_C [NoMaxOrder ι] [Nonempty ι]
    {v : AddValuation K (WithTop Γ)} {a : ι → K}
    (ha : IsPseudoCauchySeq v a) (htr : IsTranscendentalPseudoCauchy v a) (c : K) :
    kaplanskyTranscendentalRatFuncVal v a ha htr (algebraMap K (RatFunc K) c) = v c := by
  rw [RatFunc.algebraMap_eq_C, kaplanskyTranscendentalRatFuncVal_C]

private theorem kaplansky_poly_ratio_close_one [NoMaxOrder ι] [Nonempty ι]
    {v : AddValuation K (WithTop Γ)} {a : ι → K}
    (ha : IsPseudoCauchySeq v a) (htr : IsTranscendentalPseudoCauchy v a) {f : K[X]}
    (hf : f ≠ 0) :
    ∃ α₁, ∀ α₀ α, α₁ ≤ α₀ → α₀ < α →
      f.eval (a α₀) ≠ 0 ∧ 0 < v (f.eval (a α) / f.eval (a α₀) - 1) := by
  obtain ⟨w, hw_map, hb⟩ := kaplansky_algClosure_eval ha
  let ιK := algebraMap K (AlgebraicClosure K)
  let b : ι → AlgebraicClosure K := fun α ↦ ιK (a α)
  let fL := f.map ιK; have hfL_ne : fL ≠ 0 := Polynomial.map_ne_zero hf
  have hev_L : ∀ γ, ιK (f.eval (a γ)) = fL.leadingCoeff * (fL.roots.map fun r ↦ b γ - r).prod :=
    fun γ ↦ by rw [← Polynomial.eval_map_apply ιK (a γ), (IsAlgClosed.splits fL).eval_eq_prod_roots]
  obtain ⟨α₁, hα₁⟩ := kaplansky_roots_all_fixed hb fL.roots fun r hr hinc ↦ by
    obtain ⟨α₀, hsum_inc⟩ := kaplansky_multiset_sum_lt hb fL.roots ⟨r, hr, hinc⟩
    exact kaplansky_not_fixed_and_increasing ⟨htr f hf, ⟨α₀, fun α β hα hαβ ↦ by
      rw [← withTop_divHull_lt_iff, ← hw_map, ← hw_map, hev_L α, hev_L β, w.map_mul, w.map_mul,
        addVal_prod_multiset, addVal_prod_multiset, Multiset.map_map, Multiset.map_map]
      exact WithTop.add_lt_add_of_le_of_lt
        (addVal_ne_top w (Polynomial.leadingCoeff_ne_zero.mpr hfL_ne)) le_rfl
        (hsum_inc α β hα hαβ)⟩⟩
  refine ⟨α₁, fun α₀ α hle hα ↦ ?_⟩
  have hne_root : ∀ r ∈ fL.roots, b α₀ - r ≠ 0 := fun r hr h0 ↦ by
    have := (hα₁ r hr α₀ hle).2; rw [h0, w.map_zero] at this; exact not_top_lt this
  have hfe0 : f.eval (a α₀) ≠ 0 := fun h0 ↦ by
    have hL0 := hev_L α₀; rw [h0, map_zero] at hL0
    rcases mul_eq_zero.mp hL0.symm with hlc | hprod
    · exact Polynomial.leadingCoeff_ne_zero.mpr hfL_ne hlc
    · obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod)
      exact hne_root r hr hr0
  refine ⟨hfe0, ?_⟩
  rw [← withTop_divHull_lt_iff, ← v.map_one, ← hw_map, ← hw_map, map_one, w.map_one,
    map_sub, map_div₀, map_one]
  have hratio : ιK (f.eval (a α)) / ιK (f.eval (a α₀)) =
      (fL.roots.map fun r ↦ (b α - r) / (b α₀ - r)).prod := by
    rw [hev_L α, hev_L α₀, mul_div_mul_left _ _ (Polynomial.leadingCoeff_ne_zero.mpr hfL_ne)]
    induction fL.roots using Multiset.induction_on with
    | empty => simp
    | cons r s ih => simp only [Multiset.map_cons, Multiset.prod_cons, mul_div_mul_comm, ih]
  rw [hratio]
  have hprod_close : ∀ s : Multiset (AlgebraicClosure K),
      (∀ r ∈ s, 0 < w ((b α - r) / (b α₀ - r) - 1)) →
      0 < w ((s.map fun r ↦ (b α - r) / (b α₀ - r)).prod - 1) := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => intro _; simp [w.map_zero]
    | cons r s ih =>
      intro hs; have hr0 := hs r (Multiset.mem_cons_self r s)
      have hs0 := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
      set u := (b α - r) / (b α₀ - r); set v' := (s.map fun x ↦ (b α - x) / (b α₀ - x)).prod
      have hu_ge : 0 ≤ w u := by
        rw [show u = (u - 1) + 1 by ring]
        exact le_trans (le_min hr0.le (by simp [w.map_one])) (w.map_add _ _)
      simp only [Multiset.map_cons, Multiset.prod_cons]; change 0 < w (u * v' - 1)
      rw [show u * v' - 1 = u * (v' - 1) + (u - 1) by ring]
      refine lt_of_lt_of_le (lt_min ?_ hr0) (w.map_add _ _)
      rw [w.map_mul]; simpa using WithTop.add_lt_add_of_le_of_lt (by simp) hu_ge hs0
  refine hprod_close fL.roots fun r hr ↦ ?_
  have hrne := hne_root r hr
  rw [show (b α - r) / (b α₀ - r) - 1 = (b α - b α₀) / (b α₀ - r) by field_simp [hrne]; ring,
    addVal_zero_lt_div_iff w _ hrne, kaplanskyBreadth_eq_of_lt hb hα]
  exact (hα₁ r hr α₀ hle).2

private theorem kaplansky_algebraic_min_poly [NoMaxOrder ι] [Nonempty ι]
    {v : AddValuation K (WithTop Γ)} {a : ι → K} (ha : IsPseudoCauchySeq v a)
    (halg : IsAlgebraicPseudoCauchy v a) :
    ∃ p : K[X], p.Monic ∧ Irreducible p ∧ EventuallyValuationIncreasing v a p ∧
      ∀ q : K[X], q ≠ 0 → EventuallyValuationIncreasing v a q → p.natDegree ≤ q.natDegree := by
  classical
  obtain ⟨f₀, hf₀, hinc₀⟩ := halg
  have hex_deg : ∃ d, ∃ f : K[X], f ≠ 0 ∧ f.natDegree = d ∧
      EventuallyValuationIncreasing v a f := ⟨f₀.natDegree, f₀, hf₀, rfl, hinc₀⟩
  obtain ⟨f, hf, hfd, hf_inc⟩ := Nat.find_spec hex_deg
  have hmin : ∀ q : K[X], q ≠ 0 → EventuallyValuationIncreasing v a q →
      Nat.find hex_deg ≤ q.natDegree := fun q hq hqinc ↦ Nat.find_min' hex_deg ⟨q, hq, rfl, hqinc⟩
  let p : K[X] := Polynomial.C f.leadingCoeff⁻¹ * f
  have hlc := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hp_mon : p.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  have hp_deg : p.natDegree = Nat.find hex_deg := by
    rw [← hfd, Polynomial.natDegree_C_mul (inv_ne_zero hlc)]
  have hp_inc : EventuallyValuationIncreasing v a p := by
    obtain ⟨α₀, hα₀⟩ := hf_inc
    exact ⟨α₀, fun α β hα hαβ ↦ by
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, v.map_mul]
      exact WithTop.add_lt_add_of_le_of_lt (addVal_ne_top v (inv_ne_zero hlc)) le_rfl
        (hα₀ α β hα hαβ)⟩
  have hp_pos : 1 ≤ p.natDegree := by
    by_contra h0; have hd0 : p.natDegree = 0 := by omega
    exact kaplansky_not_fixed_and_increasing ⟨⟨Classical.arbitrary ι, fun α _ ↦ by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]; simp⟩, hp_inc⟩
  have hunit0 : ∀ {q : K[X]}, q ≠ 0 → q.natDegree = 0 → IsUnit q := fun {q} hq0 hd0 ↦ by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc0 ↦
      hq0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc0, map_zero]))
  refine ⟨p, hp_mon, ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
    fun q r hqr ↦ ?_⟩, hp_inc, fun q hq hqinc ↦ by rw [hp_deg]; exact hmin q hq hqinc⟩
  have hq0 : q ≠ 0 := fun h ↦ hp_mon.ne_zero (by rw [hqr, h, zero_mul])
  have hr0 : r ≠ 0 := fun h ↦ hp_mon.ne_zero (by rw [hqr, h, mul_zero])
  have hdeg_add : p.natDegree = q.natDegree + r.natDegree := by
    rw [hqr, Polynomial.natDegree_mul hq0 hr0]
  rcases (kaplansky_polynomial_dichotomy ha hq0).1 with ⟨αq, hq⟩ | hqinc
  · rcases (kaplansky_polynomial_dichotomy ha hr0).1 with ⟨αr, hr⟩ | hrinc
    · exfalso; exact kaplansky_not_fixed_and_increasing ⟨⟨max αq αr, fun α hα ↦ by
        rw [hqr, Polynomial.eval_mul, Polynomial.eval_mul, v.map_mul, v.map_mul,
          hq α (le_trans (le_max_left _ _) hα), hq (max αq αr) (le_max_left _ _),
          hr α (le_trans (le_max_right _ _) hα), hr (max αq αr) (le_max_right _ _)]⟩, hp_inc⟩
    · left; have := hmin r hr0 hrinc; exact hunit0 hq0 (by omega)
  · right; have := hmin q hq0 hqinc; exact hunit0 hr0 (by omega)

private theorem kaplansky_transcendental_ratFunc_eval_eq [NoMaxOrder ι] [Nonempty ι]
    {v : AddValuation K (WithTop Γ)} {a : ι → K}
    (ha : IsPseudoCauchySeq v a) (htr : IsTranscendentalPseudoCauchy v a)
    (z : RatFunc K) (α : ι)
    (hpn : kaplanskyTranscendentalPolyVal v a htr z.num = v (z.num.eval (a α)))
    (hpd : kaplanskyTranscendentalPolyVal v a htr z.denom = v (z.denom.eval (a α))) :
    kaplanskyTranscendentalRatFuncVal v a ha htr z =
      v (z.num.eval (a α) / z.denom.eval (a α)) := by
  let w := kaplanskyTranscendentalRatFuncVal v a ha htr
  have hd0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  have hnd0 : z.denom.eval (a α) ≠ 0 := fun h0 ↦
    kaplanskyPolyValFun_ne_top ha htr z.denom_ne_zero
      (show kaplanskyTranscendentalPolyVal v a htr z.denom = ⊤ by rw [hpd, h0, v.map_zero])
  have h1 : w z + w (algebraMap K[X] (RatFunc K) z.denom) =
      w (algebraMap K[X] (RatFunc K) z.num) := by
    set p := z.num; set q := z.denom
    rw [show z = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q from
      (RatFunc.num_div_denom z).symm]; exact addVal_div_add w _ hd0
  rw [kaplanskyTranscendentalRatFuncVal_algebraMap, kaplanskyTranscendentalRatFuncVal_algebraMap,
    hpn, hpd] at h1
  exact WithTop.add_right_cancel (addVal_ne_top v hnd0)
    (h1.trans (addVal_div_add v (z.num.eval (a α)) hnd0).symm)

private theorem kaplansky_transcendental_extension_props [NoMaxOrder ι] [Nonempty ι]
    {v : AddValuation K (WithTop Γ)} {a : ι → K}
    (ha : IsPseudoCauchySeq v a) (htr : IsTranscendentalPseudoCauchy v a) :
    let w := kaplanskyTranscendentalRatFuncVal v a ha htr
    AddValuation.IsExtensionOf (algebraMap K (RatFunc K)) v w ∧
    w.valueGroup = v.valueGroup ∧
    IsPseudoLimit w (fun α ↦ algebraMap K (RatFunc K) (a α)) RatFunc.X ∧
    ∀ z : w.valuationSubring, ∃ c : v.valuationSubring,
      IsLocalRing.residue w.valuationSubring z =
        IsLocalRing.residue w.valuationSubring
          ⟨algebraMap K (RatFunc K) (c : K), by
            change 0 ≤ w (algebraMap K (RatFunc K) (c : K))
            rw [kaplanskyTranscendentalRatFuncVal_algebraMap_C ha htr]; exact c.2⟩ := by
  classical
  let wp := kaplanskyTranscendentalPolyVal v a htr
  let w := kaplanskyTranscendentalRatFuncVal v a ha htr
  have hw_poly := kaplanskyTranscendentalRatFuncVal_algebraMap ha htr
  have hw_C := kaplanskyTranscendentalRatFuncVal_algebraMap_C ha htr
  have hext : AddValuation.IsExtensionOf (algebraMap K (RatFunc K)) v w :=
    (AddValuation.isExtensionOf_iff _ _ _).mpr hw_C
  -- Step 1: Value group coincides with `v.valueGroup`.
  have hvg : w.valueGroup = v.valueGroup := by
    apply le_antisymm _ (AddValuation.valueGroup_le_of_isExtensionOf hext)
    intro γ hγ; rw [AddValuation.mem_valueGroup_field_iff] at hγ ⊢
    obtain ⟨z, hz0, hz⟩ := hγ
    have hnum0 : z.num ≠ 0 := fun h0 ↦
      hz0 (by rw [← RatFunc.num_div_denom z, h0, map_zero, zero_div])
    let α := max (htr z.num hnum0).choose (htr z.denom z.denom_ne_zero).choose
    have hq : v (z.num.eval (a α) / z.denom.eval (a α)) = ↑γ :=
      (kaplansky_transcendental_ratFunc_eval_eq ha htr z α
        ((kaplanskyPolyValFun_eq htr hnum0 (htr _ hnum0).choose_spec).trans
          ((htr _ hnum0).choose_spec α (le_max_left _ _)).symm)
        ((kaplanskyPolyValFun_eq htr z.denom_ne_zero (htr _ z.denom_ne_zero).choose_spec).trans
          ((htr _ z.denom_ne_zero).choose_spec α (le_max_right _ _)).symm)).symm.trans hz
    exact ⟨z.num.eval (a α) / z.denom.eval (a α),
      fun h0 ↦ by rw [h0, v.map_zero] at hq; exact WithTop.coe_ne_top hq.symm, hq⟩
  -- Step 2: `RatFunc.X` is a pseudo-limit of `(a α)` in `RatFunc K`.
  have hlim : IsPseudoLimit w (fun α ↦ algebraMap K (RatFunc K) (a α)) RatFunc.X := by
    have ha_w : IsPseudoCauchySeq w (fun α ↦ algebraMap K (RatFunc K) (a α)) :=
      fun α β γ hαβ hβγ ↦ by rw [← map_sub, ← map_sub, hw_C, hw_C]; exact ha α β γ hαβ hβγ
    rw [kaplansky_isPseudoLimit_iff ha_w]; intro α; obtain ⟨β, hαβ⟩ := exists_gt α
    have hX : RatFunc.X - algebraMap K (RatFunc K) (a α) =
        algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C (a α)) := by
      simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    rw [hX, hw_poly]
    have hfix : ∀ γ, β ≤ γ →
        v ((Polynomial.X - Polynomial.C (a α)).eval (a γ)) = kaplanskyBreadth v a α :=
      fun γ hγ ↦ by simpa using kaplanskyBreadth_eq_of_lt ha (lt_of_lt_of_le hαβ hγ)
    change kaplanskyPolyValFun v a htr (Polynomial.X - Polynomial.C (a α)) = _
    rw [kaplanskyPolyValFun_eq htr (Polynomial.X_sub_C_ne_zero (a α))
      (α₀ := β) (fun γ hγ ↦ (hfix γ hγ).trans (hfix β le_rfl).symm), hfix β le_rfl,
      ← kaplanskyBreadth_eq_of_lt ha_w hαβ, ← map_sub, hw_C, kaplanskyBreadth_eq_of_lt ha hαβ]
  -- Step 3: Every element of `w.valuationSubring` has residue represented in `v.valuationSubring`.
  refine ⟨hext, hvg, hlim, fun z ↦ ?_⟩
  by_cases hz0 : (z : RatFunc K) = 0
  · exact ⟨0, by rw [AddValuation.residue_eq_iff]; simp [hz0]⟩
  have hnum0 : (z : RatFunc K).num ≠ 0 := fun h0 ↦
    hz0 (by rw [← RatFunc.num_div_denom (z : RatFunc K), h0, map_zero, zero_div])
  have hden0 := (z : RatFunc K).denom_ne_zero
  obtain ⟨α₁, hn_close⟩ := kaplansky_poly_ratio_close_one ha htr hnum0
  obtain ⟨α₂, hd_close⟩ := kaplansky_poly_ratio_close_one ha htr hden0
  let α₀ := max (max α₁ α₂) (max (htr _ hnum0).choose (htr _ hden0).choose)
  have hpn_val : wp (z : RatFunc K).num = v ((z : RatFunc K).num.eval (a α₀)) :=
    (kaplanskyPolyValFun_eq htr hnum0 (htr _ hnum0).choose_spec).trans
      ((htr _ hnum0).choose_spec α₀ (le_trans (le_max_left _ _) (le_max_right _ _))).symm
  have hpd_val : wp (z : RatFunc K).denom = v ((z : RatFunc K).denom.eval (a α₀)) :=
    (kaplanskyPolyValFun_eq htr hden0 (htr _ hden0).choose_spec).trans
      ((htr _ hden0).choose_spec α₀ (le_trans (le_max_right _ _) (le_max_right _ _))).symm
  have hnd_ne0 : (z : RatFunc K).denom.eval (a α₀) ≠ 0 := fun h0 ↦
    kaplanskyPolyValFun_ne_top ha htr hden0 (show wp _ = ⊤ by rw [hpd_val, h0, v.map_zero])
  have hnn_ne0 : (z : RatFunc K).num.eval (a α₀) ≠ 0 := fun h0 ↦
    kaplanskyPolyValFun_ne_top ha htr hnum0 (show wp _ = ⊤ by rw [hpn_val, h0, v.map_zero])
  let cK : K := (z : RatFunc K).num.eval (a α₀) / (z : RatFunc K).denom.eval (a α₀)
  have hc_mem : cK ∈ v.valuationSubring := by
    change 0 ≤ v cK
    rw [← kaplansky_transcendental_ratFunc_eval_eq ha htr (z : RatFunc K) α₀ hpn_val hpd_val]
    exact z.2
  refine ⟨⟨cK, hc_mem⟩, ?_⟩
  rw [AddValuation.residue_eq_iff]
  change 0 < w ((z : RatFunc K) - algebraMap K (RatFunc K) cK)
  let rPoly : K[X] := (z : RatFunc K).num - Polynomial.C cK * (z : RatFunc K).denom
  have hdK0 := RatFunc.algebraMap_ne_zero hden0
  rw [show (z : RatFunc K) - algebraMap K (RatFunc K) cK =
      algebraMap K[X] (RatFunc K) rPoly / algebraMap K[X] (RatFunc K) (z : RatFunc K).denom by
        simp only [rPoly, map_sub, map_mul, RatFunc.algebraMap_C, sub_div,
          mul_div_cancel_right₀ _ hdK0, RatFunc.num_div_denom, RatFunc.algebraMap_eq_C],
    addVal_zero_lt_div_iff w _ hdK0, hw_poly, hw_poly]
  by_cases hr0 : rPoly = 0
  · rw [hr0, wp.map_zero]; exact lt_top_iff_ne_top.mpr (kaplanskyPolyValFun_ne_top ha htr hden0)
  obtain ⟨αr, hαr⟩ := htr rPoly hr0; obtain ⟨α, hα⟩ := exists_gt (max α₀ αr)
  have hα₀_lt : α₀ < α := lt_of_le_of_lt (le_max_left _ _) hα
  have hwp_r : wp rPoly = v (rPoly.eval (a α)) :=
    (kaplanskyPolyValFun_eq htr hr0 hαr).trans
      (hαr α (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hα))).symm
  have hclose_n := (hn_close α₀ α (le_trans (le_max_left _ _) (le_max_left _ _)) hα₀_lt).2
  have hclose_d := (hd_close α₀ α (le_trans (le_max_right _ _) (le_max_left _ _)) hα₀_lt).2
  have hr_eval : rPoly.eval (a α) = (z : RatFunc K).num.eval (a α₀) *
      (((z : RatFunc K).num.eval (a α) / (z : RatFunc K).num.eval (a α₀) - 1) -
        ((z : RatFunc K).denom.eval (a α) / (z : RatFunc K).denom.eval (a α₀) - 1)) := by
    simp only [rPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, cK]
    field_simp [hnn_ne0, hnd_ne0]; ring
  rw [hpd_val, hwp_r, hr_eval, v.map_mul]
  simpa using WithTop.add_lt_add_of_le_of_lt (addVal_ne_top v hnd_ne0)
    ((addVal_zero_le_div_iff v _ hnd_ne0).mp hc_mem)
    (lt_of_lt_of_le (lt_min hclose_n hclose_d) (v.map_sub _ _))

/-- **Ostrowski–Kaplansky Theorem**: establishes the all-characteristic polynomial dichotomy, the
partition into algebraic and transcendental pseudo-Cauchy sequences, existence of a minimal-degree
monic irreducible polynomial in the algebraic case, and the immediate transcendental extension
`kaplanskyTranscendentalRatFuncVal` on `RatFunc K` in the transcendental case. -/
theorem kaplansky_pseudoCauchy_algebraicOscillate [NoMaxOrder ι] [Nonempty ι]
    (v : AddValuation K (WithTop Γ)) (a : ι → K) (ha : IsPseudoCauchySeq v a) :
    (∀ f : K[X], f ≠ 0 →
      (EventuallyValuationFixed v a f ∨ EventuallyValuationIncreasing v a f) ∧
        ¬ (EventuallyValuationFixed v a f ∧ EventuallyValuationIncreasing v a f)) ∧
    (IsTranscendentalPseudoCauchy v a ↔ ¬ IsAlgebraicPseudoCauchy v a) ∧
    (IsAlgebraicPseudoCauchy v a →
      ∃ p : K[X], p.Monic ∧ Irreducible p ∧ EventuallyValuationIncreasing v a p ∧
        ∀ q : K[X], q ≠ 0 → EventuallyValuationIncreasing v a q → p.natDegree ≤ q.natDegree) ∧
    (∀ htr : IsTranscendentalPseudoCauchy v a,
      let w := kaplanskyTranscendentalRatFuncVal v a ha htr
      AddValuation.IsExtensionOf (algebraMap K (RatFunc K)) v w ∧
      w.valueGroup = v.valueGroup ∧
      IsPseudoLimit w (fun α ↦ algebraMap K (RatFunc K) (a α)) RatFunc.X ∧
      ∀ z : w.valuationSubring, ∃ c : v.valuationSubring,
        IsLocalRing.residue w.valuationSubring z =
          IsLocalRing.residue w.valuationSubring
            ⟨algebraMap K (RatFunc K) (c : K), by
              change 0 ≤ w (algebraMap K (RatFunc K) (c : K))
              rw [kaplanskyTranscendentalRatFuncVal_algebraMap_C ha htr]; exact c.2⟩) :=
  ⟨fun _ hf ↦ kaplansky_polynomial_dichotomy ha hf,
    ⟨fun htr ⟨f, hf, hinc⟩ ↦ kaplansky_not_fixed_and_increasing ⟨htr f hf, hinc⟩,
      fun hnalg f hf ↦ (kaplansky_polynomial_dichotomy ha hf).1.resolve_right
        fun hinc ↦ hnalg ⟨f, hf, hinc⟩⟩,
    fun halg ↦ kaplansky_algebraic_min_poly ha halg,
    fun htr ↦ kaplansky_transcendental_extension_props ha htr⟩

section Witnesses

open scoped LaurentSeries PowerSeries

private noncomputable def laurentAddVal : AddValuation ℚ⸨X⸩ (WithTop ℤ) :=
  AddValuation.of
    (fun x : ℚ⸨X⸩ ↦ if Valued.v x = 0 then (⊤ : WithTop ℤ) else ↑(-WithZero.log (Valued.v x)))
    (by simp)
    (by simp)
    (fun x y ↦ by
      by_cases hxy : Valued.v (x + y) = 0; · simp [hxy]
      by_cases hx : Valued.v x = 0
      · have hx0 : x = 0 := Valued.v.zero_iff.mp hx
        subst hx0; simp only [zero_add, map_zero, ↓reduceIte, min_le_right]
      by_cases hy : Valued.v y = 0
      · have hy0 : y = 0 := Valued.v.zero_iff.mp hy
        subst hy0; simp only [add_zero, map_zero, ↓reduceIte, min_le_left]
      simp only [hxy, hx, hy, ↓reduceIte, ← WithTop.coe_min, WithTop.coe_le_coe, min_le_iff,
        neg_le_neg_iff]
      rcases le_total (Valued.v x) (Valued.v y) with hle | hle
      · have hle' := (Valued.v.map_add x y).trans (max_eq_right hle).le
        exact Or.inr ((WithZero.log_le_log hxy hy).mpr hle')
      · have hle' := (Valued.v.map_add x y).trans (max_eq_left hle).le
        exact Or.inl ((WithZero.log_le_log hxy hx).mpr hle'))
    (fun x y ↦ by
      by_cases hx : Valued.v x = 0
      · have hx0 : x = 0 := Valued.v.zero_iff.mp hx; subst hx0; simp
      by_cases hy : Valued.v y = 0
      · have hy0 : y = 0 := Valued.v.zero_iff.mp hy; subst hy0; simp
      simp only [hx, hy, ↓reduceIte, map_mul, mul_eq_zero, or_self, WithZero.log_mul hx hy,
        neg_add, WithTop.coe_add])

private theorem kaplansky_laurentSeries_witness :
    ∃ (v : AddValuation ℚ⸨X⸩ (WithTop ℤ)) (a : ℕ → ℚ⸨X⸩) (x : ℚ⸨X⸩),
      IsPseudoCauchySeq v a ∧ IsPseudoLimit v a x ∧ IsAlgebraicPseudoCauchy v a := by
  let T : ℚ⸨X⸩ := ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩)
  let a : ℕ → ℚ⸨X⸩ := fun n ↦ ∑ k ∈ Finset.range n, T ^ k
  let x : ℚ⸨X⸩ := (1 - T)⁻¹
  have hvT_pow : ∀ n : ℕ, laurentAddVal (T ^ n) = (n : WithTop ℤ) := fun n ↦ by
    have hv : Valued.v (T ^ n) = WithZero.exp (-(n : ℤ)) := by
      simpa [T] using LaurentSeries.valuation_X_pow (K := ℚ) n
    have hne : Valued.v (T ^ n) ≠ 0 := by rw [hv]; exact WithZero.coe_ne_zero
    change (if Valued.v (T ^ n) = 0 then (⊤ : WithTop ℤ) else _) = _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hv, WithZero.log_exp, neg_neg]; rfl
  have hv1T : laurentAddVal (1 - T) = 0 := by
    have hlt : laurentAddVal (1 : ℚ⸨X⸩) < laurentAddVal (-T) := by
      rw [laurentAddVal.map_one, laurentAddVal.map_neg, ← pow_one T, hvT_pow 1]
      exact WithTop.coe_lt_coe.mpr (by omega)
    rw [sub_eq_add_neg, addVal_add_eq_of_lt laurentAddVal hlt, laurentAddVal.map_one]
  have h1T_ne : (1 - T : ℚ⸨X⸩) ≠ 0 := fun h0 ↦ by
    rw [h0, laurentAddVal.map_zero] at hv1T; exact WithTop.top_ne_zero hv1T
  have hdiff : ∀ n : ℕ, laurentAddVal (x - a n) = (n : WithTop ℤ) := fun n ↦ by
    have heq : x - a n = T ^ n / (1 - T) := by
      apply eq_div_of_mul_eq h1T_ne
      rw [sub_mul, inv_mul_cancel₀ h1T_ne, show a n * (1 - T) = 1 - T ^ n from
        geom_sum_mul_neg T n]
      ring
    rw [heq]
    have hsum := addVal_div_add laurentAddVal (T ^ n) h1T_ne
    rw [hv1T, add_zero, hvT_pow n] at hsum; exact hsum
  have hlim : IsPseudoLimit laurentAddVal a x := fun α β hαβ ↦ by
    rw [hdiff α, hdiff β]; exact WithTop.coe_lt_coe.mpr (Int.ofNat_lt.mpr hαβ)
  have hpc : IsPseudoCauchySeq laurentAddVal a := fun α β γ hαβ _ ↦ by
    have hstep : ∀ u v : ℕ, u < v → laurentAddVal (a v - a u) = (u : WithTop ℤ) := fun u v huv ↦ by
      rw [show a v - a u = (x - a u) + -(x - a v) by ring]
      rw [addVal_add_eq_of_lt laurentAddVal (by rw [laurentAddVal.map_neg]; exact hlim u v huv),
        hdiff u]
    rw [hstep α β hαβ, hstep β γ (by omega)]; exact WithTop.coe_lt_coe.mpr (Int.ofNat_lt.mpr hαβ)
  refine ⟨laurentAddVal, a, x, hpc, hlim, Polynomial.X - Polynomial.C x,
    Polynomial.X_sub_C_ne_zero x, ⟨0, fun α β _ hαβ ↦ ?_⟩⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [show a α - x = -(x - a α) by ring, show a β - x = -(x - a β) by ring,
    laurentAddVal.map_neg, laurentAddVal.map_neg]
  exact hlim α β hαβ

private theorem laurentAddVal_ofPowerSeries_ge {f : ℚ⟦X⟧} {d : ℕ}
    (h : ∀ i < d, PowerSeries.coeff i f = 0) :
    (d : WithTop ℤ) ≤ laurentAddVal ((HahnSeries.ofPowerSeries ℤ ℚ) f) := by
  by_cases hf : ((HahnSeries.ofPowerSeries ℤ ℚ) f) = 0
  · rw [hf, laurentAddVal.map_zero]; exact le_top
  · have hv0 : Valued.v ((HahnSeries.ofPowerSeries ℤ ℚ) f) ≠ 0 :=
      fun hz ↦ hf (Valued.v.zero_iff.mp hz)
    have hle : Valued.v ((HahnSeries.ofPowerSeries ℤ ℚ) f) ≤ WithZero.exp (-(d : ℤ)) :=
      (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero ℚ f).mpr h
    have hlog := (WithZero.log_le_log hv0 WithZero.coe_ne_zero).mpr hle
    change (Valued.v ((HahnSeries.ofPowerSeries ℤ ℚ) f)).log ≤ (WithZero.exp (-(d : ℤ))).log at hlog
    rw [WithZero.log_exp] at hlog
    change (d : WithTop ℤ) ≤ if Valued.v ((HahnSeries.ofPowerSeries ℤ ℚ) f) = 0 then ⊤
      else ↑(-WithZero.log (Valued.v ((HahnSeries.ofPowerSeries ℤ ℚ) f)))
    simp only [hv0, ↓reduceIte]; exact WithTop.coe_le_coe.mpr (by omega)

private theorem laurentAddVal_ofPowerSeries_eq {f : ℚ⟦X⟧} {d : ℕ}
    (h0 : ∀ i < d, PowerSeries.coeff i f = 0) (hd : PowerSeries.coeff d f ≠ 0) :
    laurentAddVal ((HahnSeries.ofPowerSeries ℤ ℚ) f) = (d : WithTop ℤ) := by
  have hf_ne : f ≠ 0 := fun h ↦ hd (by simp [h])
  have hof_ne : (HahnSeries.ofPowerSeries ℤ ℚ) f ≠ 0 :=
    fun h ↦ hf_ne (HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm))
  have hv0 : Valued.v ((HahnSeries.ofPowerSeries ℤ ℚ) f) ≠ 0 :=
    fun hz ↦ hof_ne (Valued.v.zero_iff.mp hz)
  have hge := laurentAddVal_ofPowerSeries_ge h0
  have hnot : ¬ Valued.v ((HahnSeries.ofPowerSeries ℤ ℚ) f) ≤ WithZero.exp (-((d + 1 : ℕ) : ℤ)) :=
    fun hle ↦
      hd ((LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero ℚ f).mp hle d (Nat.lt_succ_self d))
  have hlt : WithZero.exp (-((d + 1 : ℕ) : ℤ)) < Valued.v ((HahnSeries.ofPowerSeries ℤ ℚ) f) :=
    lt_of_not_ge hnot
  have hlog := (WithZero.log_lt_log (x := WithZero.exp (-((d + 1 : ℕ) : ℤ)))
    WithZero.coe_ne_zero hv0).mpr hlt
  change (WithZero.exp (-((d + 1 : ℕ) : ℤ))).log < _ at hlog
  rw [WithZero.log_exp] at hlog
  change (if Valued.v ((HahnSeries.ofPowerSeries ℤ ℚ) f) = 0 then (⊤ : WithTop ℤ)
    else ↑(-WithZero.log (Valued.v ((HahnSeries.ofPowerSeries ℤ ℚ) f)))) = (d : WithTop ℤ)
  simp only [hv0, ↓reduceIte]
  change (d : WithTop ℤ) ≤ if Valued.v ((HahnSeries.ofPowerSeries ℤ ℚ) f) = 0 then ⊤
    else ↑(-WithZero.log (Valued.v ((HahnSeries.ofPowerSeries ℤ ℚ) f))) at hge
  simp only [hv0, ↓reduceIte] at hge
  have hle' := WithTop.coe_le_coe.mp hge
  exact WithTop.coe_eq_coe.mpr (by omega)

private theorem factorial_succ_lt_succ (n : ℕ) : (n + 1).factorial < (n + 2).factorial := by
  rw [Nat.factorial_succ (n + 1)]
  exact lt_mul_of_one_lt_left (Nat.factorial_pos (n + 1)) (by omega)

private theorem factorial_succ_strictMono : StrictMono (fun k : ℕ ↦ (k + 1).factorial) :=
  strictMono_nat_of_lt_succ factorial_succ_lt_succ

private theorem lt_factorial_succ_self (n : ℕ) : n < (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.factorial_succ (k + 1)]; nlinarith

private noncomputable def liouvillePartialPoly (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range n, Polynomial.X ^ (k + 1).factorial

private noncomputable def liouvillePowerSeries : ℚ⟦X⟧ := by
  classical
  exact PowerSeries.mk fun m ↦ if ∃ k : ℕ, (k + 1).factorial = m then (1 : ℚ) else 0

private theorem liouvillePartialPoly_coeff (n m : ℕ) :
    (liouvillePartialPoly n).coeff m = if ∃ k < n, (k + 1).factorial = m then (1 : ℚ) else 0 := by
  have hsum : (liouvillePartialPoly n).coeff m =
      ∑ k ∈ Finset.range n, (Polynomial.X ^ (k + 1).factorial : ℚ[X]).coeff m := by
    simpa only [liouvillePartialPoly, Polynomial.lcoeff_apply] using
      map_sum (Polynomial.lcoeff ℚ m) (fun k ↦ (Polynomial.X ^ (k + 1).factorial : ℚ[X]))
        (Finset.range n)
  rw [hsum]
  split_ifs with hex
  · obtain ⟨k₀, hk₀n, rfl⟩ := hex
    rw [Finset.sum_eq_single k₀]
    · simp [Polynomial.coeff_X_pow]
    · intro k _ hkne
      rw [Polynomial.coeff_X_pow]; split_ifs with heq
      · exact absurd (factorial_succ_strictMono.injective heq.symm) hkne
      · rfl
    · intro hk0; exact False.elim (hk0 (Finset.mem_range.mpr hk₀n))
  · rw [Finset.sum_eq_zero]
    intro k hk
    rw [Polynomial.coeff_X_pow]; split_ifs with heq
    · exact False.elim (hex ⟨k, Finset.mem_range.mp hk, heq.symm⟩)
    · rfl

private theorem liouville_diff_coeff_lt (n m : ℕ) (hm : m < (n + 1).factorial) :
    PowerSeries.coeff m (liouvillePowerSeries - (liouvillePartialPoly n : ℚ⟦X⟧)) = 0 := by
  classical
  rw [map_sub, liouvillePowerSeries, PowerSeries.coeff_mk, Polynomial.coeff_coe,
    liouvillePartialPoly_coeff]
  by_cases h1 : ∃ k : ℕ, (k + 1).factorial = m
  · obtain ⟨k, rfl⟩ := h1
    have hkn : k < n := not_le.mp fun hge ↦
      not_le_of_gt hm (factorial_succ_strictMono.monotone hge)
    have h1' : ∃ j : ℕ, (j + 1).factorial = (k + 1).factorial := ⟨k, rfl⟩
    have h2 : ∃ k' < n, (k' + 1).factorial = (k + 1).factorial := ⟨k, hkn, rfl⟩
    simp only [h1', h2, ↓reduceIte, sub_self]
  · have h2 : ¬ ∃ k < n, (k + 1).factorial = m := fun ⟨k, _, hk⟩ ↦ h1 ⟨k, hk⟩
    simp only [h1, h2, ↓reduceIte, sub_self]

private theorem liouville_eval_dvd {F₀ : ℚ[X][X]} (n : ℕ) :
    PowerSeries.X ^ (n + 1).factorial ∣
      (F₀.map Polynomial.coeToPowerSeries.ringHom).eval liouvillePowerSeries -
        ((F₀.eval (liouvillePartialPoly n) : ℚ[X]) : ℚ⟦X⟧) := by
  have h1 : PowerSeries.X ^ (n + 1).factorial ∣
      liouvillePowerSeries - (liouvillePartialPoly n : ℚ⟦X⟧) :=
    PowerSeries.X_pow_dvd_iff.mpr (liouville_diff_coeff_lt n)
  have h2 := Polynomial.sub_dvd_eval_sub liouvillePowerSeries (liouvillePartialPoly n : ℚ⟦X⟧)
    (F₀.map Polynomial.coeToPowerSeries.ringHom)
  have h3 : (F₀.map Polynomial.coeToPowerSeries.ringHom).eval (liouvillePartialPoly n : ℚ⟦X⟧) =
      ((F₀.eval (liouvillePartialPoly n) : ℚ[X]) : ℚ⟦X⟧) := by
    have h := Polynomial.eval_map_apply (Polynomial.coeToPowerSeries.ringHom (R := ℚ))
      (liouvillePartialPoly n) (p := F₀)
    simpa only [Polynomial.coeToPowerSeries.ringHom_apply] using h
  exact h3 ▸ dvd_trans h1 h2

private theorem liouville_powerSeries_eval_ne_zero {F₀ : ℚ[X][X]} (hF₀_ne : F₀ ≠ 0) :
    (F₀.map Polynomial.coeToPowerSeries.ringHom).eval liouvillePowerSeries ≠ 0 := by
  intro hg0
  let C₀ : ℕ := F₀.support.sup fun i ↦ (F₀.coeff i).natDegree
  have hdeg_A : ∀ n : ℕ, (liouvillePartialPoly n).natDegree ≤ n.factorial := fun n ↦ by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    dsimp only [Function.comp_def]
    rw [Polynomial.natDegree_X_pow]
    exact Nat.factorial_le (Finset.mem_range.mp hk)
  have hdeg_eval : ∀ n : ℕ,
      (F₀.eval (liouvillePartialPoly n)).natDegree ≤ C₀ + F₀.natDegree * n.factorial := by
    intro n
    rw [Polynomial.eval_eq_sum_range]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ ↦ ?_⟩
    dsimp only [Function.comp_def]
    by_cases hic : F₀.coeff i = 0
    · simp [hic]
    have hi_le : i ≤ F₀.natDegree := Polynomial.le_natDegree_of_ne_zero hic
    have hc_le : (F₀.coeff i).natDegree ≤ C₀ :=
      Finset.le_sup (f := fun j ↦ (F₀.coeff j).natDegree) (Polynomial.mem_support_iff.mpr hic)
    exact Polynomial.natDegree_mul_le.trans
      (add_le_add hc_le (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul hi_le (hdeg_A n))))
  have hroot : ∀ n : ℕ, max 1 (C₀ + F₀.natDegree + 1) ≤ n →
      F₀.eval (liouvillePartialPoly n) = 0 := fun n hn ↦ by
    have hdvd : PowerSeries.X ^ (n + 1).factorial ∣
        ((F₀.eval (liouvillePartialPoly n) : ℚ[X]) : ℚ⟦X⟧) := by
      have h := liouville_eval_dvd (F₀ := F₀) n
      rw [hg0, zero_sub, dvd_neg] at h
      exact h
    have hcoeff_lt : ∀ m < (n + 1).factorial,
        (F₀.eval (liouvillePartialPoly n)).coeff m = 0 := fun m hm ↦ by
      have hm' := PowerSeries.X_pow_dvd_iff.mp hdvd m hm
      rwa [Polynomial.coeff_coe] at hm'
    have hlt_fac : C₀ + F₀.natDegree * n.factorial < (n + 1).factorial := by
      have hfp := Nat.factorial_pos n
      have h1 : C₀ ≤ C₀ * n.factorial := Nat.le_mul_of_pos_right C₀ hfp
      have h2 : C₀ + F₀.natDegree * n.factorial ≤ (C₀ + F₀.natDegree) * n.factorial := by nlinarith
      have h4 : (C₀ + F₀.natDegree) * n.factorial < (n + 1) * n.factorial :=
        Nat.mul_lt_mul_of_pos_right (by omega) hfp
      rw [Nat.factorial_succ n]; exact lt_of_le_of_lt h2 h4
    refine AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext fun m ↦ ?_)
    rw [Polynomial.coeff_zero]
    by_cases hm : m < (n + 1).factorial
    · exact hcoeff_lt m hm
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le (lt_of_le_of_lt (hdeg_eval n) hlt_fac) (not_lt.mp hm))
  let N := max 1 (C₀ + F₀.natDegree + 1)
  let rts : Finset ℚ[X] := Finset.image liouvillePartialPoly (Finset.Ico N (N + F₀.natDegree + 1))
  have hA_inj : Function.Injective liouvillePartialPoly := fun u w huw ↦ by
    rcases lt_trichotomy u w with huw' | rfl | hwu
    · have hcf := congrArg (fun p : ℚ[X] ↦ p.coeff (u + 1).factorial) huw
      have hL : ¬ ∃ k < u, (k + 1).factorial = (u + 1).factorial := fun ⟨k, hk, heq⟩ ↦
        ne_of_lt hk (factorial_succ_strictMono.injective heq)
      have hR : ∃ k < w, (k + 1).factorial = (u + 1).factorial := ⟨u, huw', rfl⟩
      rw [liouvillePartialPoly_coeff, liouvillePartialPoly_coeff] at hcf
      simp only [hL, hR, ↓reduceIte] at hcf
      norm_num at hcf
    · rfl
    · have hcf := congrArg (fun p : ℚ[X] ↦ p.coeff (w + 1).factorial) huw
      have hL : ∃ k < u, (k + 1).factorial = (w + 1).factorial := ⟨w, hwu, rfl⟩
      have hR : ¬ ∃ k < w, (k + 1).factorial = (w + 1).factorial := fun ⟨k, hk, heq⟩ ↦
        ne_of_lt hk (factorial_succ_strictMono.injective heq)
      rw [liouvillePartialPoly_coeff, liouvillePartialPoly_coeff] at hcf
      simp only [hL, hR, ↓reduceIte] at hcf
      norm_num at hcf
  have hcard_rts : F₀.natDegree + 1 ≤ rts.card := by
    rw [Finset.card_image_of_injective _ hA_inj, Nat.card_Ico]; omega
  have hsub_rts : ∀ p ∈ rts, p ∈ F₀.roots := fun p hp ↦ by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    exact (Polynomial.mem_roots hF₀_ne).mpr (hroot n (Finset.mem_Ico.mp hn).1)
  have hcard_le : rts.card ≤ F₀.roots.toFinset.card :=
    Finset.card_le_card fun p hp ↦ Multiset.mem_toFinset.mpr (hsub_rts p hp)
  have hle_deg := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' F₀)
  omega

private theorem kaplansky_ratFunc_transcendental_witness :
    ∃ (v : AddValuation (RatFunc ℚ) (WithTop ℤ)) (a : ℕ → RatFunc ℚ),
      IsPseudoCauchySeq v a ∧ IsTranscendentalPseudoCauchy v a := by
  classical
  -- Step 1: Embed `RatFunc ℚ` into `ℚ⸨X⸩` and pull back `laurentAddVal`.
  let embQPoly : ℚ[X] →+* ℚ⸨X⸩ :=
    (HahnSeries.ofPowerSeries ℤ ℚ).comp Polynomial.coeToPowerSeries.ringHom
  have hemb_inj : Function.Injective embQPoly :=
    HahnSeries.ofPowerSeries_injective.comp fun _ _ h ↦
      Polynomial.coe_inj.mp (by simpa [Polynomial.coeToPowerSeries.ringHom_apply] using h)
  let embRat : RatFunc ℚ →+* ℚ⸨X⸩ := IsFractionRing.lift hemb_inj
  have hemb_alg : ∀ P : ℚ[X],
      embRat (algebraMap ℚ[X] (RatFunc ℚ) P) =
        (HahnSeries.ofPowerSeries ℤ ℚ) (P : ℚ⟦X⟧) := fun P ↦ by
    simp [embRat, embQPoly, Polynomial.coeToPowerSeries.ringHom_apply]
  let v : AddValuation (RatFunc ℚ) (WithTop ℤ) :=
    AddValuation.of (fun z ↦ laurentAddVal (embRat z))
      (by rw [map_zero, laurentAddVal.map_zero])
      (by rw [map_one, laurentAddVal.map_one])
      (fun x y ↦ by rw [map_add]; exact laurentAddVal.map_add _ _)
      (fun x y ↦ by rw [map_mul]; exact laurentAddVal.map_mul _ _)
  let a : ℕ → RatFunc ℚ := fun n ↦ algebraMap ℚ[X] (RatFunc ℚ) (liouvillePartialPoly n)
  -- Step 2: Verify the Liouville partial sums are pseudo-Cauchy with limit `liouvillePowerSeries`.
  have hdiff_exact : ∀ n : ℕ,
      PowerSeries.coeff ((n + 1).factorial)
        (liouvillePowerSeries - (liouvillePartialPoly n : ℚ⟦X⟧)) = 1 := fun n ↦ by
    have h1 : ∃ k : ℕ, (k + 1).factorial = (n + 1).factorial := ⟨n, rfl⟩
    have h2 : ¬ ∃ k < n, (k + 1).factorial = (n + 1).factorial := fun ⟨k, hkn, heq⟩ ↦
      ne_of_lt hkn (factorial_succ_strictMono.injective heq)
    rw [map_sub, liouvillePowerSeries, PowerSeries.coeff_mk, Polynomial.coeff_coe,
      liouvillePartialPoly_coeff]
    simp only [h1, h2, ↓reduceIte, sub_zero]
  have hval_diff : ∀ n : ℕ,
      laurentAddVal ((HahnSeries.ofPowerSeries ℤ ℚ) liouvillePowerSeries - embRat (a n)) =
        ((n + 1).factorial : WithTop ℤ) := fun n ↦ by
    rw [show embRat (a n) = (HahnSeries.ofPowerSeries ℤ ℚ) (liouvillePartialPoly n : ℚ⟦X⟧) from
        hemb_alg (liouvillePartialPoly n),
      ← map_sub]
    exact laurentAddVal_ofPowerSeries_eq (liouville_diff_coeff_lt n)
      (by rw [hdiff_exact n]; norm_num)
  have hpc : IsPseudoCauchySeq v a := fun α β γ hαβ hβγ ↦ by
    have hstep : ∀ u w : ℕ, u < w →
        v (a w - a u) = ((u + 1).factorial : WithTop ℤ) := fun u w huw ↦ by
      change laurentAddVal (embRat (a w - a u)) = _
      rw [map_sub, show embRat (a w) - embRat (a u) =
          ((HahnSeries.ofPowerSeries ℤ ℚ) liouvillePowerSeries - embRat (a u)) +
            -((HahnSeries.ofPowerSeries ℤ ℚ) liouvillePowerSeries - embRat (a w)) by ring]
      rw [addVal_add_eq_of_lt laurentAddVal (by
        rw [laurentAddVal.map_neg, hval_diff u, hval_diff w]
        exact WithTop.coe_lt_coe.mpr (Int.ofNat_lt.mpr (factorial_succ_strictMono huw)))]
      exact hval_diff u
    rw [hstep α β hαβ, hstep β γ hβγ]
    exact WithTop.coe_lt_coe.mpr (Int.ofNat_lt.mpr (factorial_succ_strictMono hαβ))
  -- Step 3: Clear denominators of any nonzero `f : (RatFunc ℚ)[X]` and stabilize valuation.
  refine ⟨v, a, hpc, fun f hf ↦ ?_⟩
  let D : ℚ[X] := ∏ i ∈ f.support, (f.coeff i).denom
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (f.coeff i).denom_ne_zero
  let F₀ : ℚ[X][X] := ∑ i ∈ f.support,
    Polynomial.C ((f.coeff i).num * ∏ j ∈ f.support.erase i, (f.coeff j).denom) *
      Polynomial.X ^ i
  have hF₀_map : F₀.map (algebraMap ℚ[X] (RatFunc ℚ)) =
      Polynomial.C (algebraMap ℚ[X] (RatFunc ℚ) D) * f := by
    refine AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext fun m ↦ ?_)
    have hsumL : (F₀.map (algebraMap ℚ[X] (RatFunc ℚ))).coeff m =
        ∑ i ∈ f.support, (algebraMap ℚ[X] (RatFunc ℚ)
          ((f.coeff i).num * ∏ j ∈ f.support.erase i, (f.coeff j).denom) *
            (Polynomial.X ^ i : (RatFunc ℚ)[X]).coeff m) := by
      have h1 := map_sum (Polynomial.lcoeff (RatFunc ℚ) m)
        (fun i ↦ Polynomial.C (algebraMap ℚ[X] (RatFunc ℚ)
          ((f.coeff i).num * ∏ j ∈ f.support.erase i, (f.coeff j).denom)) *
            (Polynomial.X ^ i : (RatFunc ℚ)[X])) f.support
      simpa only [F₀, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.lcoeff_apply,
        Polynomial.coeff_C_mul] using h1
    rw [hsumL, Polynomial.coeff_C_mul]
    by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · simp only [Polynomial.coeff_X_pow_self, mul_one, map_mul, map_prod]
        have hmul_D : algebraMap ℚ[X] (RatFunc ℚ) D =
            algebraMap ℚ[X] (RatFunc ℚ) (f.coeff m).denom *
              ∏ j ∈ f.support.erase m, algebraMap ℚ[X] (RatFunc ℚ) (f.coeff j).denom := by
          simp only [D, map_prod]; rw [← Finset.mul_prod_erase f.support _ hm]
        have hnum_den : algebraMap ℚ[X] (RatFunc ℚ) (f.coeff m).num =
            f.coeff m * algebraMap ℚ[X] (RatFunc ℚ) (f.coeff m).denom := by
          have hd0 := RatFunc.algebraMap_ne_zero (f.coeff m).denom_ne_zero
          rw [← div_eq_iff hd0, RatFunc.num_div_denom]
        rw [hmul_D, hnum_den]; ring
      · intro i _ him
        rw [Polynomial.coeff_X_pow]; split_ifs with h
        · exact absurd h.symm him
        · simp
      · intro hm'; exact False.elim (hm' hm)
    · have hfm : f.coeff m = 0 := Polynomial.notMem_support_iff.mp hm
      rw [hfm, mul_zero, Finset.sum_eq_zero]
      intro i hi
      have him : i ≠ m := fun h ↦ hm (h ▸ hi)
      rw [Polynomial.coeff_X_pow]; split_ifs with h
      · exact absurd h.symm him
      · simp
  have hF₀_ne : F₀ ≠ 0 := by
    intro h0
    have hC0 : Polynomial.C (algebraMap ℚ[X] (RatFunc ℚ) D) * f = 0 := by
      rw [← hF₀_map, h0, Polynomial.map_zero]
    rcases mul_eq_zero.mp hC0 with hCD | hf0
    · exact RatFunc.algebraMap_ne_zero hD_ne (Polynomial.C_eq_zero.mp hCD)
    · exact hf hf0
  let Fps : (ℚ⟦X⟧)[X] := F₀.map Polynomial.coeToPowerSeries.ringHom
  have hFg_ne : Fps.eval liouvillePowerSeries ≠ 0 := liouville_powerSeries_eval_ne_zero hF₀_ne
  have hex_m₀ : ∃ m : ℕ, PowerSeries.coeff m (Fps.eval liouvillePowerSeries) ≠ 0 := by
    by_contra hno; push Not at hno; exact hFg_ne (PowerSeries.ext_iff.mpr hno)
  let m₀ := Nat.find hex_m₀
  have hm₀_lt : ∀ i < m₀, PowerSeries.coeff i (Fps.eval liouvillePowerSeries) = 0 := fun i hi ↦ by
    by_contra hc; exact Nat.find_min hex_m₀ hi hc
  have hm₀_ne : PowerSeries.coeff m₀ (Fps.eval liouvillePowerSeries) ≠ 0 := Nat.find_spec hex_m₀
  have hval_Fg :
      laurentAddVal ((HahnSeries.ofPowerSeries ℤ ℚ) (Fps.eval liouvillePowerSeries)) =
        (m₀ : WithTop ℤ) :=
    laurentAddVal_ofPowerSeries_eq hm₀_lt hm₀_ne
  refine ⟨m₀, fun n hn ↦ ?_⟩
  have hval_Fn : ∀ k : ℕ, m₀ ≤ k →
      laurentAddVal
          ((HahnSeries.ofPowerSeries ℤ ℚ) ((F₀.eval (liouvillePartialPoly k) : ℚ[X]) : ℚ⟦X⟧)) =
        (m₀ : WithTop ℤ) := fun k hk ↦ by
    have herr_ge : ((k + 1).factorial : WithTop ℤ) ≤
        laurentAddVal ((HahnSeries.ofPowerSeries ℤ ℚ) (Fps.eval liouvillePowerSeries) -
          (HahnSeries.ofPowerSeries ℤ ℚ) ((F₀.eval (liouvillePartialPoly k) : ℚ[X]) : ℚ⟦X⟧)) := by
      rw [← map_sub]
      exact laurentAddVal_ofPowerSeries_ge
        (PowerSeries.X_pow_dvd_iff.mp (liouville_eval_dvd (F₀ := F₀) k))
    have hm_lt : laurentAddVal ((HahnSeries.ofPowerSeries ℤ ℚ) (Fps.eval liouvillePowerSeries)) <
        laurentAddVal ((HahnSeries.ofPowerSeries ℤ ℚ) (Fps.eval liouvillePowerSeries) -
          (HahnSeries.ofPowerSeries ℤ ℚ) ((F₀.eval (liouvillePartialPoly k) : ℚ[X]) : ℚ⟦X⟧)) := by
      rw [hval_Fg]
      exact lt_of_lt_of_le
        (WithTop.coe_lt_coe.mpr (Int.ofNat_lt.mpr
          (lt_of_le_of_lt hk (lt_factorial_succ_self k)))) herr_ge
    rw [show (HahnSeries.ofPowerSeries ℤ ℚ) ((F₀.eval (liouvillePartialPoly k) : ℚ[X]) : ℚ⟦X⟧) =
        (HahnSeries.ofPowerSeries ℤ ℚ) (Fps.eval liouvillePowerSeries) +
          -((HahnSeries.ofPowerSeries ℤ ℚ) (Fps.eval liouvillePowerSeries) -
            (HahnSeries.ofPowerSeries ℤ ℚ)
              ((F₀.eval (liouvillePartialPoly k) : ℚ[X]) : ℚ⟦X⟧)) by ring]
    rw [addVal_add_eq_of_lt laurentAddVal (by rwa [laurentAddVal.map_neg]), hval_Fg]
  have hv_rel : ∀ k : ℕ,
      v (f.eval (a k)) + v (algebraMap ℚ[X] (RatFunc ℚ) D) =
        laurentAddVal
          ((HahnSeries.ofPowerSeries ℤ ℚ)
            ((F₀.eval (liouvillePartialPoly k) : ℚ[X]) : ℚ⟦X⟧)) := fun k ↦ by
    have hpoly_eq : f.eval (a k) * algebraMap ℚ[X] (RatFunc ℚ) D =
        algebraMap ℚ[X] (RatFunc ℚ) (F₀.eval (liouvillePartialPoly k)) := by
      have h1 := congrArg (Polynomial.eval (a k)) hF₀_map
      simpa only [Polynomial.eval_mul, Polynomial.eval_C, a, mul_comm,
        Polynomial.eval_map_apply, RingHom.map_mul] using h1.symm
    change laurentAddVal (embRat _) + laurentAddVal (embRat _) = _
    rw [← laurentAddVal.map_mul, ← map_mul, hpoly_eq, hemb_alg]
  have hD_fin : v (algebraMap ℚ[X] (RatFunc ℚ) D) ≠ ⊤ := by
    change laurentAddVal (embRat (algebraMap ℚ[X] (RatFunc ℚ) D)) ≠ ⊤
    rw [hemb_alg]
    refine addVal_ne_top laurentAddVal fun h0 ↦ hD_ne (Polynomial.coe_inj.mp
      (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)))
  exact WithTop.add_right_cancel hD_fin
    ((hv_rel n).trans ((hval_Fn n hn).trans ((hval_Fn m₀ le_rfl).symm.trans (hv_rel m₀).symm)))

end Witnesses

end KaplanskyPseudoCauchy

end PaperLib.ModelTheory.ValuedField
