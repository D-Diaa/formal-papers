/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Constructions.CantorMeasure
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import Mathlib.Analysis.PSeries
import PaperLib.Probability.Independence.BorelCantelli

/-!
# Metric Dyadic Approximation on the Middle-Thirds Cantor Set and Velani's Conjectures

This module defines the multiplicative inhomogeneous shrinking-target approximation set
`DiophantineApproximation.mulPowApproxSet t ψ xSeq` on `[0, 1]` (consisting of `x ∈ [0, 1]`
satisfying `‖t^n x - x_n‖ < ψ(n)` for infinitely many `n ≥ 1`), formalizes the canonical open
conjectures in metric dyadic Diophantine approximation on the middle-thirds Cantor set with respect
to the Cantor–Lebesgue probability measure `TauCeti.cantorStieltjesFunction.measure`:

- **Velani's conjecture** (`DiophantineApproximation.VelaniCantorDyadicConjecture`) for
  nonincreasing `ψ : ℕ → [0, ∞)`;
- **Velani's power-law specialization**
  (`DiophantineApproximation.VelaniCantorDyadicPowerConjecture`) for `ψ_τ(n) = n^(-τ)`;
- **Baker's shrinking-target conjecture**
  (`DiophantineApproximation.BakerCantorShrinkingTargetConjecture`) for arbitrary `ψ` and target
  sequences `(x_n)_{n ≥ 1}`.

It also proves the conjecture implication hierarchy, unconditional base cases (`ψ ≡ 0` and
`ψ ≡ 1`), and the convergent Ahlfors-regularity Borel–Cantelli null bound when
`∑_{n=1}^∞ (t^(1 - γ))^n ψ(n)^γ < ∞` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `DiophantineApproximation.mulPowApproxResonantSet`,
  `DiophantineApproximation.mulPowApproxSet`: level-`n` multiplicative target sets and `limsup`
  shrinking-target approximation set `W_t(ψ, x) ⊆ [0, 1]`.
- `DiophantineApproximation.VelaniCantorDyadicConjecture`,
  `DiophantineApproximation.VelaniCantorDyadicPowerConjecture`,
  `DiophantineApproximation.BakerCantorShrinkingTargetConjecture`: open conjectures in metric
  dyadic Diophantine approximation on the middle-thirds Cantor set.

## Main results

- `DiophantineApproximation.mulPowApproxSet_eq_limsup`,
  `DiophantineApproximation.measurableSet_mulPowApproxSet`,
  `DiophantineApproximation.mulPowApproxSet_mono`: `limsup` representation, measurability, and
  monotonicity of `mulPowApproxSet`.
- `DiophantineApproximation.bakerCantorShrinkingTargetConjecture_implies_velani`,
  `DiophantineApproximation.velaniCantorDyadicConjecture_implies_power`: conjecture implication
  hierarchy.
- `DiophantineApproximation.mulPowApproxSet_zero`,
  `DiophantineApproximation.cantorMeasure_mulPowApproxSet_zero`,
  `DiophantineApproximation.mulPowApproxSet_const_one`,
  `DiophantineApproximation.cantorMeasure_mulPowApproxSet_const_one`,
  `DiophantineApproximation.cantorMeasure_mulPowApproxSet_eq_zero_of_summable_rpow_cantorDim`:
  base-case and unconditional convergent Cantor-null results under standard Lean axioms.

## References

- D. Allen, S. Chow, and H. Yu, "Dyadic approximation in the middle-third Cantor set",
  *Selecta Math. (N.S.)* **29** (2023), no. 1, Paper No. 11, `doi:10.1007/s00029-022-00814-x`.
- S. Baker, "Approximating elements of the middle third Cantor set with dyadic rationals",
  *Israel J. Math.* **266** (2025), no. 1, 285–305.
- J. Levesley, C. Salp, and S. Velani, "On a problem of K. Mahler: Diophantine approximation and
  Cantor sets", *Math. Ann.* **338** (2007), no. 1, 97–118, `doi:10.1007/s00208-006-0069-8`.
- D. Kleinbock, E. Lindenstrauss, and B. Weiss, "On fractal measures and diophantine
  approximation", *Selecta Math. (N.S.)* **10** (2004), no. 4, 479–523,
  `doi:10.1007/s00029-004-0378-2`.
- B. Weiss, "Almost no points on a Cantor set are very well approximable",
  *Proc. Roy. Soc. London Ser. A* **457** (2001), no. 2008, 949–952, `doi:10.1098/rspa.2000.0700`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics, Cambridge University Press, 1995, `doi:10.1017/cbo9780511623813`.
- K. Dajani and C. Kraaikamp, *Ergodic Theory of Numbers*, Carus Mathematical Monographs,
  Mathematical Association of America, 2002, `doi:10.5948/upo9781614440277`.

## Tags

Diophantine approximation, middle-thirds Cantor set, shrinking target, Velani conjecture,
Baker conjecture, Borel–Cantelli
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace DiophantineApproximation

/-! ### Multiplicative Shrinking-Target Approximation Sets -/

section ApproxSets

/-- The level-`n` multiplicative shrinking-target set
$\{x \in [0, 1] : \|t^n x - x_n\| < \psi(n)\}$ (`∅` for `n = 0`). -/
@[expose]
noncomputable def mulPowApproxResonantSet (t : ℕ) (ψ : ℕ → ℝ) (xSeq : ℕ → ℝ) (n : ℕ) :
    Set ℝ :=
  {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ n ∧ Real.distInt ((t : ℝ) ^ n * x - xSeq n) < ψ n}

/-- Definitional unfolding of `DiophantineApproximation.mulPowApproxResonantSet`. -/
theorem mulPowApproxResonantSet_def (t : ℕ) (ψ : ℕ → ℝ) (xSeq : ℕ → ℝ) (n : ℕ) :
    mulPowApproxResonantSet t ψ xSeq n =
      {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ n ∧ Real.distInt ((t : ℝ) ^ n * x - xSeq n) < ψ n} :=
  rfl

/-- Membership characterization for `DiophantineApproximation.mulPowApproxResonantSet`. -/
@[simp, grind =]
theorem mem_mulPowApproxResonantSet {t : ℕ} {ψ : ℕ → ℝ} {xSeq : ℕ → ℝ} {n : ℕ} {x : ℝ} :
    x ∈ mulPowApproxResonantSet t ψ xSeq n ↔
      x ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ n ∧ Real.distInt ((t : ℝ) ^ n * x - xSeq n) < ψ n :=
  Iff.rfl

/-- At `n = 0`, `DiophantineApproximation.mulPowApproxResonantSet` is empty. -/
@[simp, grind =]
theorem mulPowApproxResonantSet_zero (t : ℕ) (ψ : ℕ → ℝ) (xSeq : ℕ → ℝ) :
    mulPowApproxResonantSet t ψ xSeq 0 = ∅ := by
  ext x
  simp

/-- Every level set `mulPowApproxResonantSet t ψ xSeq n` is contained in `[0, 1]`. -/
theorem mulPowApproxResonantSet_subset_Icc (t : ℕ) (ψ : ℕ → ℝ) (xSeq : ℕ → ℝ) (n : ℕ) :
    mulPowApproxResonantSet t ψ xSeq n ⊆ Set.Icc (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- Every level set `mulPowApproxResonantSet t ψ xSeq n` is Borel measurable. -/
theorem measurableSet_mulPowApproxResonantSet (t : ℕ) (ψ : ℕ → ℝ) (xSeq : ℕ → ℝ) (n : ℕ) :
    MeasurableSet (mulPowApproxResonantSet t ψ xSeq n) := by
  have hsub : mulPowApproxResonantSet t ψ xSeq n =
      if 1 ≤ n then
        Set.Icc (0 : ℝ) 1 ∩
          (fun x : ℝ ↦ Real.distInt ((t : ℝ) ^ n * x - xSeq n)) ⁻¹' Set.Iio (ψ n)
      else ∅ := by
    ext x
    split_ifs with hn <;> simp [hn, and_assoc]
  rw [hsub]
  split_ifs
  · refine measurableSet_Icc.inter (measurableSet_Iio.preimage ?_)
    exact (Real.continuous_distInt.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).measurable
  · exact MeasurableSet.empty

/-- When `1 / 2 < ψ n` and `1 ≤ n`, `mulPowApproxResonantSet t ψ xSeq n = [0, 1]`. -/
theorem mulPowApproxResonantSet_eq_Icc_of_half_lt (t : ℕ) (ψ : ℕ → ℝ) (xSeq : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (hψ : (1 / 2 : ℝ) < ψ n) :
    mulPowApproxResonantSet t ψ xSeq n = Set.Icc (0 : ℝ) 1 := by
  ext x
  simp only [mem_mulPowApproxResonantSet, hn, true_and, and_iff_left_iff_imp]
  intro _
  exact (Real.distInt_le_half _).trans_lt hψ

/-- When `ψ n ≤ 0`, `mulPowApproxResonantSet t ψ xSeq n` is empty. -/
theorem mulPowApproxResonantSet_eq_empty_of_nonpos (t : ℕ) (ψ : ℕ → ℝ) (xSeq : ℕ → ℝ)
    {n : ℕ} (hψ : ψ n ≤ 0) :
    mulPowApproxResonantSet t ψ xSeq n = ∅ := by
  ext x
  simp only [mem_mulPowApproxResonantSet, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro _ _
  exact hψ.trans (Real.distInt_nonneg _)

/-- The multiplicative shrinking-target approximation set
$W_t(\psi, \mathbf{x}) = \{x \in [0, 1] : \|t^n x - x_n\| < \psi(n)\text{ for i.m. }n \ge 1\}$. -/
@[expose]
noncomputable def mulPowApproxSet (t : ℕ) (ψ : ℕ → ℝ) (xSeq : ℕ → ℝ) : Set ℝ :=
  {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
    {n : ℕ | 1 ≤ n ∧ Real.distInt ((t : ℝ) ^ n * x - xSeq n) < ψ n}.Infinite}

/-- Definitional unfolding of `DiophantineApproximation.mulPowApproxSet`. -/
theorem mulPowApproxSet_def (t : ℕ) (ψ : ℕ → ℝ) (xSeq : ℕ → ℝ) :
    mulPowApproxSet t ψ xSeq =
      {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
        {n : ℕ | 1 ≤ n ∧ Real.distInt ((t : ℝ) ^ n * x - xSeq n) < ψ n}.Infinite} :=
  rfl

/-- Membership characterization for `DiophantineApproximation.mulPowApproxSet`. -/
@[simp, grind =]
theorem mem_mulPowApproxSet {t : ℕ} {ψ : ℕ → ℝ} {xSeq : ℕ → ℝ} {x : ℝ} :
    x ∈ mulPowApproxSet t ψ xSeq ↔
      x ∈ Set.Icc (0 : ℝ) 1 ∧
        {n : ℕ | 1 ≤ n ∧ Real.distInt ((t : ℝ) ^ n * x - xSeq n) < ψ n}.Infinite :=
  Iff.rfl

/-- Filter-frequent membership characterization for `DiophantineApproximation.mulPowApproxSet`. -/
theorem mem_mulPowApproxSet_iff_frequently {t : ℕ} {ψ : ℕ → ℝ} {xSeq : ℕ → ℝ} {x : ℝ} :
    x ∈ mulPowApproxSet t ψ xSeq ↔
      x ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ᶠ n : ℕ in atTop, 1 ≤ n ∧ Real.distInt ((t : ℝ) ^ n * x - xSeq n) < ψ n := by
  rw [mem_mulPowApproxSet, Nat.frequently_atTop_iff_infinite]

/-- The set `mulPowApproxSet t ψ xSeq` equals `Filter.limsup (mulPowApproxResonantSet t ψ xSeq)
atTop`. -/
theorem mulPowApproxSet_eq_limsup (t : ℕ) (ψ : ℕ → ℝ) (xSeq : ℕ → ℝ) :
    mulPowApproxSet t ψ xSeq = Filter.limsup (mulPowApproxResonantSet t ψ xSeq) atTop := by
  ext x
  rw [mem_mulPowApproxSet_iff_frequently, Filter.mem_limsup_iff_frequently_mem]
  simp only [mem_mulPowApproxResonantSet]
  constructor
  · rintro ⟨hx, hfreq⟩
    exact hfreq.mono fun _ hn ↦ ⟨hx, hn⟩
  · intro hfreq
    refine ⟨?_, hfreq.mono fun _ hn ↦ hn.2⟩
    obtain ⟨n, hn⟩ := hfreq.exists
    exact hn.1

/-- `mulPowApproxSet t ψ xSeq` is Borel measurable. -/
theorem measurableSet_mulPowApproxSet (t : ℕ) (ψ : ℕ → ℝ) (xSeq : ℕ → ℝ) :
    MeasurableSet (mulPowApproxSet t ψ xSeq) := by
  rw [mulPowApproxSet_eq_limsup, Filter.limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun k ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_mulPowApproxResonantSet t ψ xSeq k

/-- `mulPowApproxSet t ψ xSeq` is contained in `[0, 1]`. -/
theorem mulPowApproxSet_subset_Icc (t : ℕ) (ψ : ℕ → ℝ) (xSeq : ℕ → ℝ) :
    mulPowApproxSet t ψ xSeq ⊆ Set.Icc (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- Pointwise monotonicity of `DiophantineApproximation.mulPowApproxSet` in `ψ`. -/
theorem mulPowApproxSet_mono {t : ℕ} {ψ₁ ψ₂ : ℕ → ℝ} {xSeq : ℕ → ℝ}
    (hψ : ∀ n : ℕ, 1 ≤ n → ψ₁ n ≤ ψ₂ n) :
    mulPowApproxSet t ψ₁ xSeq ⊆ mulPowApproxSet t ψ₂ xSeq := fun _ hx ↦ by
  rw [mem_mulPowApproxSet_iff_frequently] at hx ⊢
  exact ⟨hx.1, hx.2.mono fun n hn ↦ ⟨hn.1, hn.2.trans_le (hψ n hn.1)⟩⟩

end ApproxSets

/-! ### Velani's and Baker's Dyadic Cantor Approximation Conjectures -/

section Conjectures

/-- **Velani's conjecture** on metric dyadic Diophantine approximation on the middle-thirds Cantor
set (attributed to S. L. Velani in Allen–Chow–Yu 2023): for every nonincreasing
$\psi : \mathbb{N} \to [0, \infty)$ (on $n \ge 1$), the Cantor–Lebesgue measure of
$W_2(\psi) = \{x \in [0, 1] : \|2^n x\| < \psi(n) \text{ for i.m. } n \ge 1\}$ is $0$ if
$\sum_{n = 1}^\infty \psi(n) < \infty$ and $1$ if $\sum_{n = 1}^\infty \psi(n) = \infty$.

References:
* D. Allen, S. Chow, and H. Yu, *Dyadic approximation in the middle-third Cantor set*, Selecta
  Math. (N.S.) 29(1): Paper No. 11, 2023. -/
@[expose]
def VelaniCantorDyadicConjecture : Prop :=
  ∀ ψ : ℕ → ℝ, (∀ n, 1 ≤ n → 0 ≤ ψ n) → AntitoneOn ψ (Set.Ici 1) →
    (Summable (fun n : ℕ ↦ ψ (n + 1)) →
      TauCeti.cantorStieltjesFunction.measure (mulPowApproxSet 2 ψ (fun _ ↦ 0)) = 0) ∧
    (¬ Summable (fun n : ℕ ↦ ψ (n + 1)) →
      TauCeti.cantorStieltjesFunction.measure (mulPowApproxSet 2 ψ (fun _ ↦ 0)) = 1)

/-- Definitional unfolding of `DiophantineApproximation.VelaniCantorDyadicConjecture`. -/
theorem velaniCantorDyadicConjecture_def :
    VelaniCantorDyadicConjecture =
      (∀ ψ : ℕ → ℝ, (∀ n, 1 ≤ n → 0 ≤ ψ n) → AntitoneOn ψ (Set.Ici 1) →
        (Summable (fun n : ℕ ↦ ψ (n + 1)) →
          TauCeti.cantorStieltjesFunction.measure (mulPowApproxSet 2 ψ (fun _ ↦ 0)) = 0) ∧
        (¬ Summable (fun n : ℕ ↦ ψ (n + 1)) →
          TauCeti.cantorStieltjesFunction.measure (mulPowApproxSet 2 ψ (fun _ ↦ 0)) = 1)) := rfl

/-- Characterization of `DiophantineApproximation.VelaniCantorDyadicConjecture`. -/
@[simp, grind =]
theorem velaniCantorDyadicConjecture_iff :
    VelaniCantorDyadicConjecture ↔
      ∀ ψ : ℕ → ℝ, (∀ n, 1 ≤ n → 0 ≤ ψ n) → AntitoneOn ψ (Set.Ici 1) →
        (Summable (fun n : ℕ ↦ ψ (n + 1)) →
          TauCeti.cantorStieltjesFunction.measure (mulPowApproxSet 2 ψ (fun _ ↦ 0)) = 0) ∧
        (¬ Summable (fun n : ℕ ↦ ψ (n + 1)) →
          TauCeti.cantorStieltjesFunction.measure (mulPowApproxSet 2 ψ (fun _ ↦ 0)) = 1) :=
  Iff.rfl

/-- **Velani's power-law conjecture** on dyadic Diophantine approximation on the middle-thirds
Cantor set: for $\psi_\tau(n) = n^{-\tau}$, the Cantor–Lebesgue measure of $W_2(\tau)$ is $0$ for
$\tau > 1$ and $1$ for $0 < \tau \le 1$.

References:
* D. Allen, S. Chow, and H. Yu, *Dyadic approximation in the middle-third Cantor set*, Selecta
  Math. (N.S.) 29(1): Paper No. 11, 2023. -/
@[expose]
def VelaniCantorDyadicPowerConjecture : Prop :=
  ∀ τ : ℝ, 0 < τ →
    (1 < τ → TauCeti.cantorStieltjesFunction.measure
      (mulPowApproxSet 2 (fun n : ℕ ↦ (n : ℝ) ^ (-τ)) (fun _ ↦ 0)) = 0) ∧
    (τ ≤ 1 → TauCeti.cantorStieltjesFunction.measure
      (mulPowApproxSet 2 (fun n : ℕ ↦ (n : ℝ) ^ (-τ)) (fun _ ↦ 0)) = 1)

/-- Definitional unfolding of `DiophantineApproximation.VelaniCantorDyadicPowerConjecture`. -/
theorem velaniCantorDyadicPowerConjecture_def :
    VelaniCantorDyadicPowerConjecture =
      (∀ τ : ℝ, 0 < τ →
        (1 < τ → TauCeti.cantorStieltjesFunction.measure
          (mulPowApproxSet 2 (fun n : ℕ ↦ (n : ℝ) ^ (-τ)) (fun _ ↦ 0)) = 0) ∧
        (τ ≤ 1 → TauCeti.cantorStieltjesFunction.measure
          (mulPowApproxSet 2 (fun n : ℕ ↦ (n : ℝ) ^ (-τ)) (fun _ ↦ 0)) = 1)) := rfl

/-- Characterization of `DiophantineApproximation.VelaniCantorDyadicPowerConjecture`. -/
@[simp, grind =]
theorem velaniCantorDyadicPowerConjecture_iff :
    VelaniCantorDyadicPowerConjecture ↔
      ∀ τ : ℝ, 0 < τ →
        (1 < τ → TauCeti.cantorStieltjesFunction.measure
          (mulPowApproxSet 2 (fun n : ℕ ↦ (n : ℝ) ^ (-τ)) (fun _ ↦ 0)) = 0) ∧
        (τ ≤ 1 → TauCeti.cantorStieltjesFunction.measure
          (mulPowApproxSet 2 (fun n : ℕ ↦ (n : ℝ) ^ (-τ)) (fun _ ↦ 0)) = 1) :=
  Iff.rfl

/-- **Baker's shrinking-target conjecture** on the middle-thirds Cantor set (Baker 2025): for
every sequence $(x_n)_{n \ge 1}$ in $[0, 1]$ and every $\psi : \mathbb{N} \to [0, \infty)$ (without
monotonicity), the Cantor–Lebesgue measure of $W_2(\psi, \mathbf{x})$ is $0$ if
$\sum_{n = 1}^\infty \psi(n) < \infty$ and $1$ if $\sum_{n = 1}^\infty \psi(n) = \infty$.

References:
* S. Baker, *Approximating elements of the middle third Cantor set with dyadic rationals*, Israel J.
  Math. 266(1):285–305, 2025. -/
@[expose]
def BakerCantorShrinkingTargetConjecture : Prop :=
  ∀ (xSeq : ℕ → ℝ), (∀ n, 1 ≤ n → xSeq n ∈ Set.Icc (0 : ℝ) 1) →
    ∀ ψ : ℕ → ℝ, (∀ n, 1 ≤ n → 0 ≤ ψ n) →
      (Summable (fun n : ℕ ↦ ψ (n + 1)) →
        TauCeti.cantorStieltjesFunction.measure (mulPowApproxSet 2 ψ xSeq) = 0) ∧
      (¬ Summable (fun n : ℕ ↦ ψ (n + 1)) →
        TauCeti.cantorStieltjesFunction.measure (mulPowApproxSet 2 ψ xSeq) = 1)

/-- Definitional unfolding of `DiophantineApproximation.BakerCantorShrinkingTargetConjecture`. -/
theorem bakerCantorShrinkingTargetConjecture_def :
    BakerCantorShrinkingTargetConjecture =
      (∀ (xSeq : ℕ → ℝ), (∀ n, 1 ≤ n → xSeq n ∈ Set.Icc (0 : ℝ) 1) →
        ∀ ψ : ℕ → ℝ, (∀ n, 1 ≤ n → 0 ≤ ψ n) →
          (Summable (fun n : ℕ ↦ ψ (n + 1)) →
            TauCeti.cantorStieltjesFunction.measure (mulPowApproxSet 2 ψ xSeq) = 0) ∧
          (¬ Summable (fun n : ℕ ↦ ψ (n + 1)) →
            TauCeti.cantorStieltjesFunction.measure (mulPowApproxSet 2 ψ xSeq) = 1)) := rfl

/-- Characterization of `DiophantineApproximation.BakerCantorShrinkingTargetConjecture`. -/
@[simp, grind =]
theorem bakerCantorShrinkingTargetConjecture_iff :
    BakerCantorShrinkingTargetConjecture ↔
      ∀ (xSeq : ℕ → ℝ), (∀ n, 1 ≤ n → xSeq n ∈ Set.Icc (0 : ℝ) 1) →
        ∀ ψ : ℕ → ℝ, (∀ n, 1 ≤ n → 0 ≤ ψ n) →
          (Summable (fun n : ℕ ↦ ψ (n + 1)) →
            TauCeti.cantorStieltjesFunction.measure (mulPowApproxSet 2 ψ xSeq) = 0) ∧
          (¬ Summable (fun n : ℕ ↦ ψ (n + 1)) →
            TauCeti.cantorStieltjesFunction.measure (mulPowApproxSet 2 ψ xSeq) = 1) :=
  Iff.rfl

/-- **Implication from Baker's conjecture to Velani's conjecture**: specializing $x_n = 0$ shows
that `DiophantineApproximation.BakerCantorShrinkingTargetConjecture` implies
`DiophantineApproximation.VelaniCantorDyadicConjecture`. -/
theorem bakerCantorShrinkingTargetConjecture_implies_velani
    (h : BakerCantorShrinkingTargetConjecture) : VelaniCantorDyadicConjecture :=
  fun ψ hψ _ ↦ h (fun _ ↦ 0) (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩) ψ hψ

/-- **Implication from Velani's conjecture to its power-law specialization**: taking
$\psi(n) = n^{-\tau}$ ($\tau > 0$) shows that
`DiophantineApproximation.VelaniCantorDyadicConjecture` implies
`DiophantineApproximation.VelaniCantorDyadicPowerConjecture`. -/
theorem velaniCantorDyadicConjecture_implies_power
    (h : VelaniCantorDyadicConjecture) : VelaniCantorDyadicPowerConjecture := by
  intro τ hτ
  have hnonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ (n : ℝ) ^ (-τ) := fun n _ ↦ by positivity
  have hanti : AntitoneOn (fun n : ℕ ↦ (n : ℝ) ^ (-τ)) (Set.Ici 1) := by
    intro a ha b _ hab
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ha)
    dsimp only
    rw [Real.rpow_neg ha_pos.le, Real.rpow_neg (by positivity)]
    have hpow : (a : ℝ) ^ τ ≤ (b : ℝ) ^ τ :=
      Real.rpow_le_rpow ha_pos.le (by exact_mod_cast hab) hτ.le
    exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos τ) hpow
  obtain ⟨hconv, hdiv⟩ := h (fun n : ℕ ↦ (n : ℝ) ^ (-τ)) hnonneg hanti
  have hs_iff : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-τ)) ↔ 1 < τ := by
    have hshift := (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-τ)) 1).symm
    have hfun : (fun n : ℕ ↦ (n : ℝ) ^ (-τ)) = fun n : ℕ ↦ ((n : ℝ) ^ τ)⁻¹ := by
      ext n
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
    rw [hfun, Real.summable_nat_rpow_inv] at hshift
    exact hshift.symm
  exact ⟨fun hτ1 ↦ hconv (hs_iff.mpr hτ1), fun hτ1 ↦ hdiv (mt hs_iff.mp (not_lt.mpr hτ1))⟩

end Conjectures

/-! ### Unconditional Base Cases and Elementary Convergent Cantor-Null Bound -/

section UnconditionalBaseCases

/-- When $\psi \equiv 0$, the multiplicative shrinking-target set
`mulPowApproxSet t (fun _ ↦ 0) xSeq` is empty. -/
theorem mulPowApproxSet_zero (t : ℕ) (xSeq : ℕ → ℝ) :
    mulPowApproxSet t (fun _ ↦ 0) xSeq = ∅ := by
  rw [mulPowApproxSet_eq_limsup]
  have hbot : (mulPowApproxResonantSet t (fun _ ↦ 0) xSeq) = fun _ ↦ (∅ : Set ℝ) := by
    ext n x
    simp [mulPowApproxResonantSet_eq_empty_of_nonpos t (fun _ ↦ 0) xSeq le_rfl]
  rw [hbot]
  exact Filter.limsup_const (∅ : Set ℝ)

/-- Base case under standard Lean axioms: for $\psi \equiv 0$, `mulPowApproxSet` has Cantor measure
$0$. -/
theorem cantorMeasure_mulPowApproxSet_zero (t : ℕ) (xSeq : ℕ → ℝ) :
    TauCeti.cantorStieltjesFunction.measure (mulPowApproxSet t (fun _ ↦ 0) xSeq) = 0 := by
  rw [mulPowApproxSet_zero, measure_empty]

/-- When $\psi \equiv 1$, every point of $[0, 1]$ belongs to `mulPowApproxSet t (fun _ ↦ 1) xSeq`.
-/
theorem mulPowApproxSet_const_one (t : ℕ) (xSeq : ℕ → ℝ) :
    mulPowApproxSet t (fun _ ↦ 1) xSeq = Set.Icc (0 : ℝ) 1 := by
  ext x
  rw [mem_mulPowApproxSet_iff_frequently]
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
  refine (Filter.eventually_ge_atTop 1).frequently.mono fun n hn ↦ ⟨hn, ?_⟩
  exact (Real.distInt_le_half _).trans_lt (by norm_num)

/-- Base case under standard Lean axioms: for $\psi \equiv 1$, `mulPowApproxSet` has Cantor
measure $1$. -/
theorem cantorMeasure_mulPowApproxSet_const_one (t : ℕ) (xSeq : ℕ → ℝ) :
    TauCeti.cantorStieltjesFunction.measure (mulPowApproxSet t (fun _ ↦ 1) xSeq) = 1 := by
  rw [mulPowApproxSet_const_one]
  exact le_antisymm prob_le_one
    (cantorMeasure_cantorSet ▸ measure_mono cantorSet_subset_unitInterval)

private lemma mulPowApproxResonantSet_inter_cantorSet_subset_iUnion {t n : ℕ} (ht : 1 ≤ t)
    {ψ : ℕ → ℝ} (xSeq : ℕ → ℝ) :
    cantorSet ∩ mulPowApproxResonantSet t ψ xSeq n ⊆
      ⋃ p ∈ Finset.Icc (⌈-xSeq n - ψ n⌉) (⌊(t : ℝ) ^ n - xSeq n + ψ n⌋),
        cantorSet ∩
          Metric.closedBall (((p : ℝ) + xSeq n) / (t : ℝ) ^ n) (ψ n / (t : ℝ) ^ n) := by
  intro x ⟨hxC, hxres⟩
  have hxI : x ∈ Set.Icc (0 : ℝ) 1 := cantorSet_subset_unitInterval hxC
  have hdist : Real.distInt ((t : ℝ) ^ n * x - xSeq n) < ψ n := hxres.2.2
  set y : ℝ := (t : ℝ) ^ n * x - xSeq n
  set p : ℤ := round y
  have htn_pos : (0 : ℝ) < (t : ℝ) ^ n := pow_pos (by exact_mod_cast ht) n
  have hyp : |y - p| < ψ n := by simpa only [Real.distInt_def, p] using hdist
  have hyp_pair := abs_lt.mp hyp
  have hy_lo : (p : ℝ) < y + ψ n := by linarith [hyp_pair.1]
  have hy_hi : y - ψ n < (p : ℝ) := by linarith [hyp_pair.2]
  have hx0 : 0 ≤ (t : ℝ) ^ n * x := mul_nonneg htn_pos.le hxI.1
  have hx1 : (t : ℝ) ^ n * x ≤ (t : ℝ) ^ n := mul_le_of_le_one_right htn_pos.le hxI.2
  have hy_eq : y + xSeq n = (t : ℝ) ^ n * x := by simp only [y]; ring
  have hp_lo : ⌈-xSeq n - ψ n⌉ ≤ p := Int.ceil_le.mpr (by linarith [hy_hi, hy_eq, hx0])
  have hp_hi : p ≤ ⌊(t : ℝ) ^ n - xSeq n + ψ n⌋ :=
    Int.le_floor.mpr (by linarith [hy_lo, hy_eq, hx1])
  refine Set.mem_iUnion₂.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp_lo, hp_hi⟩, hxC, ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq]
  have hdiff : x - ((p : ℝ) + xSeq n) / (t : ℝ) ^ n = (y - p) / (t : ℝ) ^ n := by
    field_simp [htn_pos.ne']
    simp only [y]
    ring
  rw [hdiff, abs_div, abs_of_pos htn_pos]
  exact div_le_div_of_nonneg_right hyp.le htn_pos.le

private lemma cantorMeasureReal_inter_ball_le_any {r : ℝ} (hr : 0 < r) (z : ℝ) :
    TauCeti.cantorStieltjesFunction.measure.real (cantorSet ∩ Metric.closedBall z r) ≤
      (4 : ℝ) * r ^ cantorDim := by
  by_cases hne : (cantorSet ∩ Metric.closedBall z r).Nonempty
  · obtain ⟨c, hcC, hcB⟩ := hne
    have hsub : cantorSet ∩ Metric.closedBall z r ⊆ Metric.closedBall c (2 * r) :=
        fun w ⟨_, hwB⟩ ↦ by
      rw [Metric.mem_closedBall] at hcB hwB ⊢
      calc dist w c ≤ dist w z + dist z c := dist_triangle w z c
        _ = dist w z + dist c z := by rw [dist_comm z c]
        _ ≤ r + r := add_le_add hwB hcB
        _ = 2 * r := by ring
    calc TauCeti.cantorStieltjesFunction.measure.real (cantorSet ∩ Metric.closedBall z r)
        ≤ TauCeti.cantorStieltjesFunction.measure.real (Metric.closedBall c (2 * r)) :=
          measureReal_mono hsub
      _ ≤ 2 * (2 * r) ^ cantorDim := cantorMeasureReal_closedBall_upper_bound hcC (by positivity)
      _ ≤ 2 * (2 * r ^ cantorDim) := by
          gcongr
          rw [Real.mul_rpow (by positivity) hr.le]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
          exact (Real.rpow_le_rpow_of_exponent_le one_le_two cantorDim_lt_one.le).trans_eq
            (Real.rpow_one 2)
      _ = 4 * r ^ cantorDim := by ring
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, measureReal_empty]
    positivity

private lemma cantorMeasureReal_mulPowApproxResonantSet_le {t n : ℕ} (ht : 1 ≤ t)
    {ψ : ℕ → ℝ} (hψ0 : 0 ≤ ψ n) (hψ1 : ψ n ≤ 1) (xSeq : ℕ → ℝ) :
    TauCeti.cantorStieltjesFunction.measure.real (mulPowApproxResonantSet t ψ xSeq n) ≤
      (16 : ℝ) * ((t : ℝ) ^ (1 - cantorDim)) ^ n * (ψ n) ^ cantorDim := by
  by_cases hzero : ψ n = 0
  · rw [mulPowApproxResonantSet_eq_empty_of_nonpos t ψ xSeq hzero.le, measureReal_empty, hzero,
      Real.zero_rpow cantorDim_pos.ne', mul_zero]
  have hψ_pos : 0 < ψ n := lt_of_le_of_ne hψ0 (Ne.symm hzero)
  have htn_pos : (0 : ℝ) < (t : ℝ) ^ n := pow_pos (by exact_mod_cast ht) n
  have hr_pos : 0 < ψ n / (t : ℝ) ^ n := div_pos hψ_pos htn_pos
  -- Step 1: Bound the number of active integer centers `p`.
  have hcard :
      ((Finset.Icc (⌈-xSeq n - ψ n⌉) (⌊(t : ℝ) ^ n - xSeq n + ψ n⌋)).card : ℝ) ≤
        (t : ℝ) ^ n + 2 * ψ n + 1 := by
    rw [Int.card_Icc]
    set M : ℤ := ⌊(t : ℝ) ^ n - xSeq n + ψ n⌋ + 1 - ⌈-xSeq n - ψ n⌉
    have hM_le : (M : ℝ) ≤ (t : ℝ) ^ n + 2 * ψ n + 1 := by
      dsimp only [M]
      push_cast
      linarith [Int.le_ceil (-xSeq n - ψ n), Int.floor_le ((t : ℝ) ^ n - xSeq n + ψ n)]
    have htoNat : (M.toNat : ℝ) ≤ max (M : ℝ) 0 := by
      rcases le_or_gt 0 M with hm | hm
      · have hm' : ((M.toNat : ℤ) : ℝ) = (M : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm
        rw [show (M.toNat : ℝ) = ((M.toNat : ℤ) : ℝ) by norm_cast, hm']
        exact le_max_left _ _
      · rw [Int.toNat_of_nonpos hm.le, Nat.cast_zero]
        exact le_max_right _ _
    exact htoNat.trans (max_le hM_le (by linarith))
  have hcard' :
      ((Finset.Icc (⌈-xSeq n - ψ n⌉) (⌊(t : ℝ) ^ n - xSeq n + ψ n⌋)).card : ℝ) ≤
        4 * (t : ℝ) ^ n := by
    have h1 : (1 : ℝ) ≤ (t : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast ht)
    linarith
  -- Step 2: Sum the Ahlfors ball bound over the covering cylinders.
  have hfin : (Finset.Icc (⌈-xSeq n - ψ n⌉) (⌊(t : ℝ) ^ n - xSeq n + ψ n⌋)).sum
      (fun p ↦ TauCeti.cantorStieltjesFunction.measure.real
        (cantorSet ∩
          Metric.closedBall (((p : ℝ) + xSeq n) / (t : ℝ) ^ n) (ψ n / (t : ℝ) ^ n))) ≤
      4 * (t : ℝ) ^ n * (4 * (ψ n / (t : ℝ) ^ n) ^ cantorDim) := by
    calc _ ≤ (Finset.Icc (⌈-xSeq n - ψ n⌉) (⌊(t : ℝ) ^ n - xSeq n + ψ n⌋)).sum
          (fun _ ↦ 4 * (ψ n / (t : ℝ) ^ n) ^ cantorDim) :=
          Finset.sum_le_sum fun p _ ↦ cantorMeasureReal_inter_ball_le_any hr_pos _
      _ = ((Finset.Icc (⌈-xSeq n - ψ n⌉) (⌊(t : ℝ) ^ n - xSeq n + ψ n⌋)).card : ℝ) *
            (4 * (ψ n / (t : ℝ) ^ n) ^ cantorDim) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (t : ℝ) ^ n) * (4 * (ψ n / (t : ℝ) ^ n) ^ cantorDim) := by gcongr
  have hmeas_sum : TauCeti.cantorStieltjesFunction.measure.real
      (cantorSet ∩ mulPowApproxResonantSet t ψ xSeq n) ≤
      (Finset.Icc (⌈-xSeq n - ψ n⌉) (⌊(t : ℝ) ^ n - xSeq n + ψ n⌋)).sum
        (fun p ↦ TauCeti.cantorStieltjesFunction.measure.real
          (cantorSet ∩
            Metric.closedBall (((p : ℝ) + xSeq n) / (t : ℝ) ^ n) (ψ n / (t : ℝ) ^ n))) := by
    have hmono := measureReal_mono (μ := TauCeti.cantorStieltjesFunction.measure)
      (mulPowApproxResonantSet_inter_cantorSet_subset_iUnion (n := n) (ψ := ψ) ht xSeq)
      (measure_ne_top _ _)
    have hle := measure_biUnion_finset_le
      (Finset.Icc (⌈-xSeq n - ψ n⌉) (⌊(t : ℝ) ^ n - xSeq n + ψ n⌋))
      (fun p ↦ cantorSet ∩
        Metric.closedBall (((p : ℝ) + xSeq n) / (t : ℝ) ^ n) (ψ n / (t : ℝ) ^ n))
      (μ := TauCeti.cantorStieltjesFunction.measure)
    have hsum_top : ∑ p ∈ Finset.Icc (⌈-xSeq n - ψ n⌉) (⌊(t : ℝ) ^ n - xSeq n + ψ n⌋),
        TauCeti.cantorStieltjesFunction.measure
          (cantorSet ∩
            Metric.closedBall (((p : ℝ) + xSeq n) / (t : ℝ) ^ n) (ψ n / (t : ℝ) ^ n)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
    have htoReal := ENNReal.toReal_mono hsum_top hle
    exact hmono.trans <| by
      simpa only [measureReal_def, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] using htoReal
  -- Step 3: Factor out `(t ^ (1 - cantorDim)) ^ n * (ψ n) ^ cantorDim`.
  have hpow_eq : (t : ℝ) ^ n * ((t : ℝ) ^ n) ^ (-cantorDim) =
      ((t : ℝ) ^ (1 - cantorDim)) ^ n := by
    rw [← Real.rpow_natCast (t : ℝ) n, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity), ← Real.rpow_natCast ((t : ℝ) ^ (1 - cantorDim)) n,
      ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hr_rpow : (ψ n / (t : ℝ) ^ n) ^ cantorDim =
      (ψ n) ^ cantorDim * ((t : ℝ) ^ n) ^ (-cantorDim) := by
    rw [Real.div_rpow hψ0 htn_pos.le, div_eq_mul_inv, Real.rpow_neg htn_pos.le]
  have h_inter : TauCeti.cantorStieltjesFunction.measure.real
      (cantorSet ∩ mulPowApproxResonantSet t ψ xSeq n) =
      TauCeti.cantorStieltjesFunction.measure.real (mulPowApproxResonantSet t ψ xSeq n) := by
    rw [measureReal_def, cantorMeasure_inter_cantorSet, ← measureReal_def]
  calc TauCeti.cantorStieltjesFunction.measure.real (mulPowApproxResonantSet t ψ xSeq n)
      = TauCeti.cantorStieltjesFunction.measure.real
          (cantorSet ∩ mulPowApproxResonantSet t ψ xSeq n) := h_inter.symm
    _ ≤ 4 * (t : ℝ) ^ n * (4 * (ψ n / (t : ℝ) ^ n) ^ cantorDim) := hmeas_sum.trans hfin
    _ = 16 * ((t : ℝ) ^ n * ((t : ℝ) ^ n) ^ (-cantorDim)) * (ψ n) ^ cantorDim := by
        rw [hr_rpow]; ring
    _ = 16 * ((t : ℝ) ^ (1 - cantorDim)) ^ n * (ψ n) ^ cantorDim := by rw [hpow_eq]

/-- **Elementary convergent Cantor-null theorem (Ahlfors-regularity Borel–Cantelli)** under
standard Lean axioms: if $t \ge 1$, $0 \le \psi(n)$ for $n \ge 1$, and
$\sum_{n = 1}^\infty (t^{1 - \gamma})^n \psi(n)^\gamma < \infty$, then $W_t(\psi, \mathbf{x})$
has Cantor measure zero. For $t = 1$, $t^{1 - \gamma} = 1$, so this covers $\psi(n) = n^{-\tau}$
whenever $\tau > 1/\gamma$; for $t \ge 2$, since $\gamma = \log 2 / \log 3 < 1$ implies
$t^{1 - \gamma} > 1$, convergence requires exponential decay of $\psi(n)$ (e.g., $\psi(n) = 2^{-n}$
when $t = 2$, since $2^{1 - \gamma} 2^{-\gamma} = 2 / 4^\gamma < 1$). -/
theorem cantorMeasure_mulPowApproxSet_eq_zero_of_summable_rpow_cantorDim {t : ℕ} (ht : 1 ≤ t)
    {ψ : ℕ → ℝ} (xSeq : ℕ → ℝ) (hψ0 : ∀ n, 1 ≤ n → 0 ≤ ψ n)
    (hsum : Summable fun n : ℕ ↦ ((t : ℝ) ^ (1 - cantorDim)) ^ (n + 1) * (ψ (n + 1)) ^ cantorDim) :
    TauCeti.cantorStieltjesFunction.measure (mulPowApproxSet t ψ xSeq) = 0 := by
  -- Step 1: Deduce `ψ n ≤ 1` eventually from convergence of the series.
  have hpow_ge : ∀ k : ℕ, (1 : ℝ) ≤ ((t : ℝ) ^ (1 - cantorDim)) ^ k := fun k ↦
    one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast ht) (sub_nonneg.mpr cantorDim_lt_one.le))
  have h_le_one : ∀ᶠ n : ℕ in atTop, ψ n ≤ 1 := by
    have hlim := hsum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim 1 zero_lt_one
    rw [Filter.eventually_atTop]
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
    have hterm : ((t : ℝ) ^ (1 - cantorDim)) ^ (k + 1) * (ψ (k + 1)) ^ cantorDim < 1 := by
      have hk := hN k (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg (hψ0 _ (Nat.succ_pos k)) _))] at hk
      exact hk
    have hψk_lt : (ψ (k + 1)) ^ cantorDim < 1 := by
      have hk1 : (1 : ℝ) ≤ ((t : ℝ) ^ (1 - cantorDim)) ^ (k + 1) := hpow_ge (k + 1)
      have hnn : 0 ≤ (ψ (k + 1)) ^ cantorDim := Real.rpow_nonneg (hψ0 _ (Nat.succ_pos k)) _
      nlinarith
    by_contra! hgt
    have hge1 : (1 : ℝ) ≤ (ψ (k + 1)) ^ cantorDim := Real.one_le_rpow hgt.le cantorDim_nonneg
    linarith
  -- Step 2: Apply the first Borel–Cantelli lemma using the levelwise measure bound.
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h_le_one
  have hsum_meas : Summable fun n : ℕ ↦
      TauCeti.cantorStieltjesFunction.measure.real (mulPowApproxResonantSet t ψ xSeq n) := by
    rw [← summable_nat_add_iff (max N₀ 1)]
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
      (((summable_nat_add_iff (max N₀ 1 - 1)).mpr hsum).mul_left (16 : ℝ))
    have hk_ge_N₀ : N₀ ≤ k + max N₀ 1 := le_trans (le_max_left _ _) (Nat.le_add_left _ _)
    have hk_ge_1 : 1 ≤ k + max N₀ 1 := le_trans (le_max_right _ _) (Nat.le_add_left _ _)
    have hidx : k + max N₀ 1 = k + (max N₀ 1 - 1) + 1 := by
      have : 1 ≤ max N₀ 1 := le_max_right _ _
      omega
    rw [hidx]
    exact (cantorMeasureReal_mulPowApproxResonantSet_le ht
      (hψ0 _ (hidx ▸ hk_ge_1)) (hN₀ _ (hidx ▸ hk_ge_N₀)) xSeq).trans_eq (mul_assoc _ _ _)
  rw [mulPowApproxSet_eq_limsup]
  exact ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal hsum_meas

end UnconditionalBaseCases

end DiophantineApproximation
