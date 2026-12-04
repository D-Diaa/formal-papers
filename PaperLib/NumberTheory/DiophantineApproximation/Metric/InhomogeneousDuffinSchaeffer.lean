module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.MeasureTheory.Covering.LiminfLimsup
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.NumberTheory.DiophantineApproximation.Kronecker

/-!
# Weak Inhomogeneous Duffin–Schaeffer Conjecture and Metric Estimates

This module develops the one-dimensional inhomogeneous $\Psi$-approximable set
$\mathcal{W}_{\mathrm{inhom}}(\gamma, \Psi) \subseteq \mathbb{R}$ consisting of real numbers
$\alpha$ for which $\|n\alpha - \gamma\| < \Psi(n)$ holds for infinitely many $n \ge 1$, together
with the canonical Layer 3 `Prop` formulation of the weak inhomogeneous Duffin–Schaeffer
conjecture (`TauCeti.WeakInhomogeneousDuffinSchaeffer`) and unconditional results proved under
standard Lean axioms:

- **Inhomogeneous resonant sets and $\limsup$ set** (`TauCeti.inhomResonantSet`,
  `TauCeti.inhomApproximableSet`): membership characterizations, shift/translation symmetries, and
  monotonicity.
- **Canonical open-conjecture predicate** (`TauCeti.WeakInhomogeneousDuffinSchaefferAt`,
  `TauCeti.WeakInhomogeneousDuffinSchaeffer`): if $\Psi(n) \ge 0$ for all $n \ge 1$ and
  $\sum_{n=1}^\infty \frac{\varphi(n)}{n}\Psi(n) = \infty$, then $\alpha \in
  \mathcal{W}_{\mathrm{inhom}}(\gamma, \Psi)$ for Lebesgue almost every $\alpha \in \mathbb{R}$.
- **Unconditional measure-zero and full-measure results**:
  - `TauCeti.volume_inhomApproximableSet_eq_zero_of_summable`: first Borel–Cantelli convergent
    half when $\sum_n \Psi(n) < \infty$.
  - `TauCeti.ae_mem_inhomApproximableSet_const` and
    `TauCeti.weakInhomogeneousDuffinSchaefferAt_const`: unconditional full-measure base case for
    every positive constant $\Psi \equiv c > 0$ via Kronecker's approximation theorem.
  - `TauCeti.inhomApproximableSet_eq_univ_of_half_lt_frequently`: full-space membership when
    $\Psi(n) > 1/2$ infinitely often.
  - Sharpness counterexamples (`TauCeti.inhomApproximableSet_neg_one_eq_empty`,
    `TauCeti.not_summable_totient_mul_const_div`, `TauCeti.zero_notMem_inhomApproximableSet_half`)
    confirming the necessity of nonnegativity and of the almost-everywhere quantifier.

## Main declarations

- `TauCeti.inhomResonantSet`, `TauCeti.inhomApproximableSet`: level-$n$ inhomogeneous resonant set
  and $\limsup$ approximable set on $\mathbb{R}$.
- `TauCeti.WeakInhomogeneousDuffinSchaefferAt`, `TauCeti.WeakInhomogeneousDuffinSchaeffer`:
  canonical `Prop` predicates for the weak inhomogeneous Duffin–Schaeffer conjecture.
- `TauCeti.volume_inhomResonantSet_inter_Ico_le`,
  `TauCeti.volume_inhomApproximableSet_eq_zero_of_summable`: measure bound and convergent
  Borel–Cantelli theorem.
- `TauCeti.ae_mem_inhomApproximableSet_const`, `TauCeti.weakInhomogeneousDuffinSchaefferAt_const`,
  `TauCeti.inhomApproximableSet_eq_univ_of_half_lt_frequently`: unconditional positive results.
- `TauCeti.inhomApproximableSet_neg_one_eq_empty`, `TauCeti.not_summable_totient_mul_const_div`,
  `TauCeti.zero_notMem_inhomApproximableSet_half`: hypothesis-sharpness counterexamples.
-/

@[expose] public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal Topology

namespace TauCeti

/-! ### Inhomogeneous Resonant Sets and Approximable Sets -/

section Definitions

/-- The level-`n` inhomogeneous resonant set $\mathcal{A}_{\mathrm{inhom}}(\gamma, \Psi, n)
\subseteq \mathbb{R}$ consisting of real numbers $\alpha$ satisfying
$\|n\alpha - \gamma\| < \Psi(n)$ (empty at $n = 0$). -/
def inhomResonantSet (γ : ℝ) (Ψ : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  {α : ℝ | 1 ≤ n ∧ Real.distInt ((n : ℝ) * α - γ) < Ψ n}

/-- Explicit set-builder formula for `TauCeti.inhomResonantSet`. -/
theorem inhomResonantSet_def (γ : ℝ) (Ψ : ℕ → ℝ) (n : ℕ) :
    inhomResonantSet γ Ψ n =
      {α : ℝ | 1 ≤ n ∧ Real.distInt ((n : ℝ) * α - γ) < Ψ n} :=
  rfl

/-- Membership characterization for `TauCeti.inhomResonantSet γ Ψ n`. -/
@[simp, grind =]
theorem mem_inhomResonantSet {γ : ℝ} {Ψ : ℕ → ℝ} {n : ℕ} {α : ℝ} :
    α ∈ inhomResonantSet γ Ψ n ↔ 1 ≤ n ∧ Real.distInt ((n : ℝ) * α - γ) < Ψ n :=
  Iff.rfl

/-- At `n = 0`, `TauCeti.inhomResonantSet γ Ψ 0` is empty. -/
@[simp]
theorem inhomResonantSet_zero (γ : ℝ) (Ψ : ℕ → ℝ) : inhomResonantSet γ Ψ 0 = ∅ := by
  ext α
  simp

/-- When $\Psi(n) \le 0$, the level-$n$ inhomogeneous resonant set is empty. -/
theorem inhomResonantSet_eq_empty_of_nonpos {γ : ℝ} {Ψ : ℕ → ℝ} {n : ℕ} (hΨ : Ψ n ≤ 0) :
    inhomResonantSet γ Ψ n = ∅ := by
  ext α
  simp only [mem_inhomResonantSet, mem_empty_iff_false, iff_false, not_and]
  exact fun _ hlt ↦ (Real.distInt_nonneg _).not_gt (hlt.trans_le hΨ)

/-- Integer-translation invariance of `TauCeti.inhomResonantSet`. -/
theorem add_intCast_mem_inhomResonantSet_iff {γ : ℝ} {Ψ : ℕ → ℝ} {n : ℕ} {α : ℝ} (z : ℤ) :
    α + (z : ℝ) ∈ inhomResonantSet γ Ψ n ↔ α ∈ inhomResonantSet γ Ψ n := by
  simp only [mem_inhomResonantSet]
  refine and_congr_right fun _ ↦ ?_
  have hEq : (n : ℝ) * (α + (z : ℝ)) - γ = ((n : ℝ) * α - γ) + (((n : ℤ) * z : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hEq, Real.distInt_add_intCast]

/-- Simultaneous negation symmetry of `TauCeti.inhomResonantSet`. -/
theorem neg_mem_inhomResonantSet_neg_iff {γ : ℝ} {Ψ : ℕ → ℝ} {n : ℕ} {α : ℝ} :
    (-α) ∈ inhomResonantSet (-γ) Ψ n ↔ α ∈ inhomResonantSet γ Ψ n := by
  simp only [mem_inhomResonantSet]
  refine and_congr_right fun _ ↦ ?_
  rw [show (n : ℝ) * (-α) - (-γ) = -((n : ℝ) * α - γ) by ring, Real.distInt_neg]

/-- Shifting the inhomogeneous parameter $\gamma$ by an integer does not change
`TauCeti.inhomResonantSet`. -/
@[simp]
theorem inhomResonantSet_add_intCast_shift (γ : ℝ) (m : ℤ) (Ψ : ℕ → ℝ) (n : ℕ) :
    inhomResonantSet (γ + (m : ℝ)) Ψ n = inhomResonantSet γ Ψ n := by
  ext α
  simp only [mem_inhomResonantSet, sub_add_eq_sub_sub, Real.distInt_sub_intCast]

/-- The one-dimensional inhomogeneous $\Psi$-approximable set
$\mathcal{W}_{\mathrm{inhom}}(\gamma, \Psi) \subseteq \mathbb{R}$, defined as the limit superior
$\limsup_{n \to \infty} \mathcal{A}_{\mathrm{inhom}}(\gamma, \Psi, n)$. -/
def inhomApproximableSet (γ : ℝ) (Ψ : ℕ → ℝ) : Set ℝ :=
  Filter.limsup (inhomResonantSet γ Ψ) Filter.atTop

/-- Explicit `Filter.limsup` formula for `TauCeti.inhomApproximableSet`. -/
theorem inhomApproximableSet_def (γ : ℝ) (Ψ : ℕ → ℝ) :
    inhomApproximableSet γ Ψ = Filter.limsup (inhomResonantSet γ Ψ) Filter.atTop :=
  rfl

/-- Filter-frequent membership characterization of `TauCeti.inhomApproximableSet γ Ψ` along
`Filter.atTop`. -/
@[grind =]
theorem mem_inhomApproximableSet_iff_frequently {γ : ℝ} {Ψ : ℕ → ℝ} {α : ℝ} :
    α ∈ inhomApproximableSet γ Ψ ↔
      ∃ᶠ n : ℕ in Filter.atTop, 1 ≤ n ∧ Real.distInt ((n : ℝ) * α - γ) < Ψ n := by
  simp [inhomApproximableSet, mem_limsup_iff_frequently_mem]

/-- Infinitely-many-solutions characterization of `TauCeti.inhomApproximableSet γ Ψ`. -/
theorem mem_inhomApproximableSet_iff_infinite {γ : ℝ} {Ψ : ℕ → ℝ} {α : ℝ} :
    α ∈ inhomApproximableSet γ Ψ ↔
      {n : ℕ | 1 ≤ n ∧ Real.distInt ((n : ℝ) * α - γ) < Ψ n}.Infinite := by
  rw [mem_inhomApproximableSet_iff_frequently, Nat.frequently_atTop_iff_infinite]

/-- Integer-translation invariance of `TauCeti.inhomApproximableSet`. -/
theorem add_intCast_mem_inhomApproximableSet_iff {γ : ℝ} {Ψ : ℕ → ℝ} {α : ℝ} (z : ℤ) :
    α + (z : ℝ) ∈ inhomApproximableSet γ Ψ ↔ α ∈ inhomApproximableSet γ Ψ := by
  simp only [inhomApproximableSet_def, mem_limsup_iff_frequently_mem,
    add_intCast_mem_inhomResonantSet_iff]

/-- Simultaneous negation symmetry of `TauCeti.inhomApproximableSet`. -/
theorem neg_mem_inhomApproximableSet_neg_iff {γ : ℝ} {Ψ : ℕ → ℝ} {α : ℝ} :
    (-α) ∈ inhomApproximableSet (-γ) Ψ ↔ α ∈ inhomApproximableSet γ Ψ := by
  simp only [inhomApproximableSet_def, mem_limsup_iff_frequently_mem,
    neg_mem_inhomResonantSet_neg_iff]

/-- Shifting $\gamma$ by an integer does not change `TauCeti.inhomApproximableSet`. -/
@[simp]
theorem inhomApproximableSet_add_intCast_shift (γ : ℝ) (m : ℤ) (Ψ : ℕ → ℝ) :
    inhomApproximableSet (γ + (m : ℝ)) Ψ = inhomApproximableSet γ Ψ := by
  rw [inhomApproximableSet_def, inhomApproximableSet_def]
  congr 1
  funext n
  exact inhomResonantSet_add_intCast_shift γ m Ψ n

/-- Eventual pointwise monotonicity of `TauCeti.inhomApproximableSet` in $\Psi$. -/
theorem inhomApproximableSet_mono_eventually {γ : ℝ} {Ψ₁ Ψ₂ : ℕ → ℝ}
    (hΨ : ∀ᶠ n in Filter.atTop, 1 ≤ n → Ψ₁ n ≤ Ψ₂ n) :
    inhomApproximableSet γ Ψ₁ ⊆ inhomApproximableSet γ Ψ₂ := fun _ hα ↦ by
  rw [mem_inhomApproximableSet_iff_frequently] at hα ⊢
  exact (hα.and_eventually hΨ).mono fun _ ⟨⟨hn, hlt⟩, hle⟩ ↦ ⟨hn, hlt.trans_le (hle hn)⟩

/-- Pointwise monotonicity of `TauCeti.inhomApproximableSet` on $n \ge 1$. -/
theorem inhomApproximableSet_mono {γ : ℝ} {Ψ₁ Ψ₂ : ℕ → ℝ}
    (hΨ : ∀ n, 1 ≤ n → Ψ₁ n ≤ Ψ₂ n) :
    inhomApproximableSet γ Ψ₁ ⊆ inhomApproximableSet γ Ψ₂ :=
  inhomApproximableSet_mono_eventually (Eventually.of_forall hΨ)

end Definitions

/-! ### Canonical Weak Inhomogeneous Duffin–Schaeffer Predicates -/

section Conjecture

/-- Object-wise **weak inhomogeneous Duffin–Schaeffer property** at $(\gamma, \Psi)$: if
$\Psi(n) \ge 0$ for all $n \ge 1$ and $\sum_{n=1}^\infty \frac{\varphi(n)}{n} \Psi(n) = \infty$,
then for Lebesgue almost every $\alpha \in \mathbb{R}$ there exist infinitely many $n \ge 1$ with
$\|n\alpha - \gamma\| < \Psi(n)$. -/
def WeakInhomogeneousDuffinSchaefferAt (γ : ℝ) (Ψ : ℕ → ℝ) : Prop :=
  (∀ n, 1 ≤ n → 0 ≤ Ψ n) →
    ¬ Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * Ψ n / (n : ℝ)) →
    ∀ᵐ α : ℝ, α ∈ inhomApproximableSet γ Ψ

/-- Definitional unfolding of `TauCeti.WeakInhomogeneousDuffinSchaefferAt`. -/
theorem weakInhomogeneousDuffinSchaefferAt_def (γ : ℝ) (Ψ : ℕ → ℝ) :
    WeakInhomogeneousDuffinSchaefferAt γ Ψ ↔
      ((∀ n, 1 ≤ n → 0 ≤ Ψ n) →
        ¬ Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * Ψ n / (n : ℝ)) →
        ∀ᵐ α : ℝ, α ∈ inhomApproximableSet γ Ψ) :=
  Iff.rfl

/-- Explicit `Infinite`-solution equivalence for `TauCeti.WeakInhomogeneousDuffinSchaefferAt`. -/
theorem weakInhomogeneousDuffinSchaefferAt_iff (γ : ℝ) (Ψ : ℕ → ℝ) :
    WeakInhomogeneousDuffinSchaefferAt γ Ψ ↔
      ((∀ n, 1 ≤ n → 0 ≤ Ψ n) →
        ¬ Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * Ψ n / (n : ℝ)) →
        ∀ᵐ α : ℝ, {n : ℕ | 1 ≤ n ∧ Real.distInt ((n : ℝ) * α - γ) < Ψ n}.Infinite) := by
  simp only [weakInhomogeneousDuffinSchaefferAt_def, mem_inhomApproximableSet_iff_infinite]

/-- The **Weak Inhomogeneous Duffin–Schaeffer Conjecture** (Chow–Technau 2024; OpenAI 2026+): for
every $\gamma \in \mathbb{R}$ and every $\Psi : \mathbb{N} \to [0, \infty)$ satisfying
$\sum_{n=1}^\infty \frac{\varphi(n)}{n}\Psi(n) = \infty$, almost every $\alpha \in \mathbb{R}$
satisfies $\|n\alpha - \gamma\| < \Psi(n)$ for infinitely many $n \ge 1$. -/
def WeakInhomogeneousDuffinSchaeffer : Prop :=
  ∀ (γ : ℝ) (Ψ : ℕ → ℝ), WeakInhomogeneousDuffinSchaefferAt γ Ψ

/-- Definitional unfolding of `TauCeti.WeakInhomogeneousDuffinSchaeffer`. -/
theorem weakInhomogeneousDuffinSchaeffer_def :
    WeakInhomogeneousDuffinSchaeffer ↔
      ∀ (γ : ℝ) (Ψ : ℕ → ℝ), WeakInhomogeneousDuffinSchaefferAt γ Ψ :=
  Iff.rfl

/-- Explicit quantified equivalence for `TauCeti.WeakInhomogeneousDuffinSchaeffer`. -/
theorem weakInhomogeneousDuffinSchaeffer_iff :
    WeakInhomogeneousDuffinSchaeffer ↔
      ∀ (γ : ℝ) (Ψ : ℕ → ℝ),
        (∀ n, 1 ≤ n → 0 ≤ Ψ n) →
        ¬ Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * Ψ n / (n : ℝ)) →
        ∀ᵐ α : ℝ, {n : ℕ | 1 ≤ n ∧ Real.distInt ((n : ℝ) * α - γ) < Ψ n}.Infinite := by
  simp only [weakInhomogeneousDuffinSchaeffer_def, weakInhomogeneousDuffinSchaefferAt_iff]

/-- Elimination lemma yielding almost-everywhere membership in `TauCeti.inhomApproximableSet γ Ψ`
under `TauCeti.WeakInhomogeneousDuffinSchaeffer`. -/
theorem WeakInhomogeneousDuffinSchaeffer.ae_mem (hDS : WeakInhomogeneousDuffinSchaeffer)
    {γ : ℝ} {Ψ : ℕ → ℝ} (hΨ : ∀ n, 1 ≤ n → 0 ≤ Ψ n)
    (hdiv : ¬ Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * Ψ n / (n : ℝ))) :
    ∀ᵐ α : ℝ, α ∈ inhomApproximableSet γ Ψ :=
  hDS γ Ψ hΨ hdiv

/-- Elimination lemma yielding almost-everywhere infinitude of solutions to
$\|n\alpha - \gamma\| < \Psi(n)$ under `TauCeti.WeakInhomogeneousDuffinSchaeffer`. -/
theorem WeakInhomogeneousDuffinSchaeffer.ae_infinite (hDS : WeakInhomogeneousDuffinSchaeffer)
    {γ : ℝ} {Ψ : ℕ → ℝ} (hΨ : ∀ n, 1 ≤ n → 0 ≤ Ψ n)
    (hdiv : ¬ Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * Ψ n / (n : ℝ))) :
    ∀ᵐ α : ℝ, {n : ℕ | 1 ≤ n ∧ Real.distInt ((n : ℝ) * α - γ) < Ψ n}.Infinite :=
  (weakInhomogeneousDuffinSchaeffer_iff.mp hDS) γ Ψ hΨ hdiv

end Conjecture

/-! ### Unconditional Convergent Theorem, Base Cases, and Sharpness -/

section Unconditional

private lemma univ_eq_iUnion_Ico_translates :
    (univ : Set ℝ) = ⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) ⁻¹' Ico 0 1 := by
  ext x
  simp only [mem_univ, mem_iUnion, mem_preimage, mem_Ico, true_iff]
  refine ⟨-⌊x⌋, ?_, ?_⟩
  · simp only [Int.cast_neg]; linarith [Int.floor_le x]
  · simp only [Int.cast_neg]; linarith [Int.lt_floor_add_one x]

private lemma volume_distInt_sub_lt_inter_Ico_le (γ r : ℝ) :
    volume ({y : ℝ | Real.distInt (y - γ) < r} ∩ Ico 0 1) ≤ ENNReal.ofReal (2 * r) := by
  let I : ℤ → Set ℝ := fun k ↦ Ico (-(k : ℝ)) (1 - (k : ℝ))
  let B : Set ℝ := Metric.ball γ r
  have hsub : {y : ℝ | Real.distInt (y - γ) < r} ∩ Ico 0 1 ⊆
      ⋃ k : ℤ, (fun y : ℝ ↦ y - (k : ℝ)) ⁻¹' (B ∩ I k) := by
    rintro y ⟨hy_dist, hy_ico⟩
    let k : ℤ := round (y - γ)
    refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · change (y - (k : ℝ)) ∈ Metric.ball γ r
      rw [Metric.mem_ball, Real.dist_eq]
      rw [mem_ofPred_eq, Real.distInt_def] at hy_dist
      simpa [k, sub_right_comm] using hy_dist
    · simp only [I, mem_Ico]
      exact ⟨by linarith [hy_ico.1], by linarith [hy_ico.2]⟩
  have hdisj : Pairwise (fun k₁ k₂ : ℤ ↦ Disjoint (B ∩ I k₁) (B ∩ I k₂)) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_iff]
    rintro y ⟨⟨_, hy1⟩, ⟨_, hy2⟩⟩
    rw [Set.mem_Ico] at hy1 hy2
    rcases lt_or_gt_of_ne hne with h | h
    · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h
      linarith [hy1.2, hy2.1]
    · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h
      linarith [hy1.1, hy2.2]
  have hmeas : ∀ k : ℤ, MeasurableSet (B ∩ I k) := fun _ ↦
    measurableSet_ball.inter measurableSet_Ico
  calc volume ({y : ℝ | Real.distInt (y - γ) < r} ∩ Ico 0 1)
      ≤ volume (⋃ k : ℤ, (fun y : ℝ ↦ y - (k : ℝ)) ⁻¹' (B ∩ I k)) := measure_mono hsub
    _ ≤ ∑' k : ℤ, volume ((fun y : ℝ ↦ y - (k : ℝ)) ⁻¹' (B ∩ I k)) := measure_iUnion_le _
    _ = ∑' k : ℤ, volume (B ∩ I k) := by
        congr 1; funext k
        simpa [sub_eq_add_neg] using measure_preimage_add_right volume (-(k : ℝ)) (B ∩ I k)
    _ = volume (⋃ k : ℤ, (B ∩ I k)) := (measure_iUnion hdisj hmeas).symm
    _ ≤ volume B := measure_mono (iUnion_subset fun _ ↦ inter_subset_left)
    _ = ENNReal.ofReal (2 * r) := by rw [Real.volume_ball]

/-- Measure bound on $[0, 1)$ for the level-`n` inhomogeneous resonant set (`n ≥ 1`):
`volume (inhomResonantSet γ Ψ n ∩ Ico 0 1) ≤ ENNReal.ofReal (2 * Ψ n)`. -/
theorem volume_inhomResonantSet_inter_Ico_le (γ : ℝ) (Ψ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    volume (inhomResonantSet γ Ψ n ∩ Ico 0 1) ≤ ENNReal.ofReal (2 * Ψ n) := by
  let S : Set ℝ := {y : ℝ | Real.distInt (y - γ) < Ψ n} ∩ Ico 0 1
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub : inhomResonantSet γ Ψ n ∩ Ico 0 1 ⊆
      ⋃ k ∈ Finset.range n, (fun x : ℝ ↦ (n : ℝ) * x - (k : ℝ)) ⁻¹' S := by
    rintro α ⟨hres, hico⟩
    have hdist := (mem_inhomResonantSet.mp hres).2
    let j : ℤ := ⌊(n : ℝ) * α⌋
    have hj_nn : 0 ≤ j := Int.floor_nonneg.mpr (mul_nonneg hnR.le hico.1)
    have hj_lt : j < n := Int.floor_lt.mpr (by
      exact_mod_cast (mul_lt_of_lt_one_right hnR hico.2))
    let k : ℕ := j.toNat
    have hk_eq : (k : ℤ) = j := Int.toNat_of_nonneg hj_nn
    have hk_mem : k ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    refine mem_iUnion₂.mpr ⟨k, hk_mem, mem_preimage.mpr ⟨?_, ?_, ?_⟩⟩
    · have hsub_eq : ((n : ℝ) * α - (k : ℝ)) - γ = ((n : ℝ) * α - γ) - ((k : ℤ) : ℝ) := by
        push_cast; ring
      rwa [mem_ofPred_eq, hsub_eq, Real.distInt_sub_intCast]
    · simp only [sub_nonneg]
      have : (k : ℝ) = (j : ℝ) := by exact_mod_cast hk_eq
      rw [this]
      exact Int.floor_le _
    · simp only [sub_lt_iff_lt_add']
      have : (k : ℝ) = (j : ℝ) := by exact_mod_cast hk_eq
      rw [this]
      exact Int.lt_floor_add_one _
  have hpiece : ∀ k : ℕ,
      volume ((fun x : ℝ ↦ (n : ℝ) * x - (k : ℝ)) ⁻¹' S) =
        ENNReal.ofReal ((n : ℝ)⁻¹) * volume S := fun k ↦ by
    have hcomp : (fun x : ℝ ↦ (n : ℝ) * x - (k : ℝ)) ⁻¹' S =
        ((n : ℝ) • ·) ⁻¹' ((fun u : ℝ ↦ u - (k : ℝ)) ⁻¹' S) := by
      ext x; simp [smul_eq_mul]
    rw [hcomp, Measure.addHaar_preimage_smul volume hnR.ne', Module.finrank_self, pow_one,
      abs_of_pos (inv_pos.mpr hnR)]
    congr 1
    simp [sub_eq_add_neg]
  calc volume (inhomResonantSet γ Ψ n ∩ Ico 0 1)
      ≤ volume (⋃ k ∈ Finset.range n, (fun x : ℝ ↦ (n : ℝ) * x - (k : ℝ)) ⁻¹' S) :=
        measure_mono hsub
    _ ≤ ∑ k ∈ Finset.range n, volume ((fun x : ℝ ↦ (n : ℝ) * x - (k : ℝ)) ⁻¹' S) :=
        measure_biUnion_finset_le _ _
    _ = (n : ℝ≥0∞) * (ENNReal.ofReal ((n : ℝ)⁻¹) * volume S) := by
        simp [hpiece, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = volume S := by
        rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hnR.le,
          mul_inv_cancel₀ hnR.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (2 * Ψ n) := volume_distInt_sub_lt_inter_Ico_le γ (Ψ n)

/-- **Convergent inhomogeneous Khintchine/Borel–Cantelli theorem** (under standard Lean axioms):
if $\Psi : \mathbb{N} \to \mathbb{R}$ satisfies $\Psi(n) \ge 0$ for all $n \ge 1$ and
$\sum_{n=0}^\infty \Psi(n) < \infty$, then $\mathcal{W}_{\mathrm{inhom}}(\gamma, \Psi)$ has
Lebesgue measure zero for every $\gamma \in \mathbb{R}$. -/
theorem volume_inhomApproximableSet_eq_zero_of_summable (γ : ℝ) {Ψ : ℕ → ℝ}
    (hΨ : ∀ n, 1 ≤ n → 0 ≤ Ψ n) (hsum : Summable Ψ) :
    volume (inhomApproximableSet γ Ψ) = 0 := by
  have hico : volume (inhomApproximableSet γ Ψ ∩ Ico 0 1) = 0 := by
    have hinter : inhomApproximableSet γ Ψ ∩ Ico 0 1 ⊆
        Filter.limsup (fun n : ℕ ↦ inhomResonantSet γ Ψ n ∩ Ico 0 1) Filter.atTop := by
      rintro α ⟨hα, hα_ico⟩
      rw [inhomApproximableSet_def, mem_limsup_iff_frequently_mem] at hα
      exact mem_limsup_iff_frequently_mem.2 (hα.mono fun _ hn ↦ ⟨hn, hα_ico⟩)
    refine measure_mono_null hinter (measure_limsup_atTop_eq_zero ?_)
    have hsum2 : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else 2 * Ψ n) := by
      rw [← summable_nat_add_iff 1]
      simpa using (summable_nat_add_iff 1).mpr (hsum.mul_left 2)
    have hnn2 : ∀ n : ℕ, 0 ≤ if n = 0 then (0 : ℝ) else 2 * Ψ n := fun n ↦ by
      split_ifs with hn
      · exact le_rfl
      · exact mul_nonneg zero_le_two (hΨ n (Nat.pos_of_ne_zero hn))
    have hbound : ∀ n : ℕ, volume (inhomResonantSet γ Ψ n ∩ Ico 0 1) ≤
        ENNReal.ofReal (if n = 0 then (0 : ℝ) else 2 * Ψ n) := by
      rintro (_ | n)
      · simp
      · simpa using volume_inhomResonantSet_inter_Ico_le γ Ψ (Nat.succ_pos n)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn2 hsum2]
    exact ENNReal.ofReal_ne_top
  have hcov : inhomApproximableSet γ Ψ ⊆
      ⋃ z : ℤ, (fun α : ℝ ↦ α + (z : ℝ)) ⁻¹' (inhomApproximableSet γ Ψ ∩ Ico 0 1) :=
    fun α hα ↦ by
      obtain ⟨z, hz⟩ := mem_iUnion.mp (univ_eq_iUnion_Ico_translates ▸ mem_univ α)
      exact mem_iUnion.mpr ⟨z, (add_intCast_mem_inhomApproximableSet_iff z).mpr hα, hz⟩
  refine measure_mono_null hcov (measure_iUnion_null_iff.mpr fun z ↦ ?_)
  rwa [measure_preimage_add_right]

/-- Every irrational $\alpha$ belongs to `TauCeti.inhomApproximableSet γ (fun _ ↦ c)` whenever
`0 < c`, by Kronecker's approximation theorem. -/
theorem mem_inhomApproximableSet_const_of_irrational {α γ c : ℝ} (hα : Irrational α)
    (hc : 0 < c) :
    α ∈ inhomApproximableSet γ (fun _ ↦ c) := by
  have hrel : ∀ x : ℤ × (Fin 1 → ℤ),
      (x.1 : ℝ) + ∑ i : Fin 1, (x.2 i : ℝ) * (fun _ : Fin 1 ↦ α) i = 0 → x = 0 := by
    rintro ⟨a, b⟩ h
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
    have hb0 : b 0 = 0 := by
      by_contra hne
      exact hα.ne_rat (-a / (b 0)) (by
        push_cast
        exact (eq_div_iff (Int.cast_ne_zero.mpr hne)).mpr (by linarith))
    have ha0 : a = 0 := by
      have h' : (a : ℝ) = 0 := by simpa [hb0] using h
      exact_mod_cast h'
    exact Prod.ext ha0 (funext fun i ↦ by fin_cases i; exact hb0)
  have hinf := TauCeti.kronecker_approximation_nat hrel (fun _ ↦ γ) (half_pos hc)
  rw [mem_inhomApproximableSet_iff_frequently, Nat.frequently_atTop_iff_infinite]
  refine (hinf.sdiff (Set.finite_singleton 0)).mono ?_
  rintro n ⟨⟨x, hx⟩, hn0⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by simpa using hn0)
  have hdist : Real.distInt ((n : ℝ) * α - γ) ≤ c / 2 := by
    have h0 := hx 0
    have hle : Real.distInt ((n : ℝ) * α - γ) ≤ |((n : ℝ) * α - γ) - (x 0 : ℝ)| :=
      Real.distInt_le_abs_sub_int _ (x 0)
    refine hle.trans ?_
    simpa [sub_right_comm, mul_comm] using h0
  exact ⟨hn1, hdist.trans_lt (half_lt_self hc)⟩

/-- **Unconditional constant base case** (under standard Lean axioms): for every $\gamma \in
\mathbb{R}$ and every positive constant $c > 0$, almost every $\alpha \in \mathbb{R}$ lies in
`TauCeti.inhomApproximableSet γ (fun _ ↦ c)`. -/
theorem ae_mem_inhomApproximableSet_const (γ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ α : ℝ, α ∈ inhomApproximableSet γ (fun _ ↦ c) := by
  have hrat : ∀ᵐ α : ℝ, α ∉ Set.range ((↑) : ℚ → ℝ) :=
    (Set.countable_range ((↑) : ℚ → ℝ)).ae_notMem volume
  filter_upwards [hrat] with α hα
  exact mem_inhomApproximableSet_const_of_irrational (by simpa [Irrational] using hα) hc

/-- For every $\gamma \in \mathbb{R}$ and every positive constant $c > 0$,
`TauCeti.WeakInhomogeneousDuffinSchaefferAt γ (fun _ ↦ c)` holds unconditionally in Lean with
standard axioms. -/
theorem weakInhomogeneousDuffinSchaefferAt_const (γ : ℝ) {c : ℝ} (hc : 0 < c) :
    WeakInhomogeneousDuffinSchaefferAt γ (fun _ ↦ c) := fun _ _ ↦
  ae_mem_inhomApproximableSet_const γ hc

/-- If $1/2 < \Psi(n)$ for infinitely many $n \ge 1$, then
`TauCeti.inhomApproximableSet γ Ψ = Set.univ`. -/
theorem inhomApproximableSet_eq_univ_of_half_lt_frequently (γ : ℝ) {Ψ : ℕ → ℝ}
    (hΨ : ∃ᶠ n : ℕ in Filter.atTop, 1 ≤ n ∧ 1 / 2 < Ψ n) :
    inhomApproximableSet γ Ψ = Set.univ := by
  ext α
  simp only [mem_inhomApproximableSet_iff_frequently, mem_univ, iff_true]
  exact hΨ.mono fun n ⟨hn, hlt⟩ ↦ ⟨hn, (Real.distInt_le_half _).trans_lt hlt⟩

/-- **Sharpness counterexample (necessity of nonnegativity)**: for $\Psi \equiv -1$,
$\mathcal{W}_{\mathrm{inhom}}(\gamma, -1) = \emptyset$. -/
theorem inhomApproximableSet_neg_one_eq_empty (γ : ℝ) :
    inhomApproximableSet γ (fun _ ↦ -1) = ∅ := by
  ext α
  simp only [mem_inhomApproximableSet_iff_frequently, mem_empty_iff_false, iff_false]
  intro hα
  obtain ⟨n, -, hn⟩ := hα.exists
  linarith [Real.distInt_nonneg ((n : ℝ) * α - γ)]

/-- For any nonzero constant $c \ne 0$, the totient-weighted series
$\sum_{n=1}^\infty \frac{\varphi(n)}{n} c$ diverges (showing nonnegativity is essential for
`c = -1`, and giving divergence for positive constants). -/
theorem not_summable_totient_mul_const_div {c : ℝ} (hc : c ≠ 0) :
    ¬ Summable (fun n : ℕ ↦ (Nat.totient n : ℝ) * c / (n : ℝ)) := fun hsum ↦ by
  have ht0 := hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ht0.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < |c| / 4)))
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 2)
  have hp_mem := hN p ((le_max_left N 2).trans hpN)
  rw [dist_zero_right, Real.norm_eq_abs] at hp_mem
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (le_max_right N 2).trans hpN
  have hp_pos : (0 : ℝ) < p := by linarith
  have htot : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [htot, abs_div, abs_mul, abs_of_pos hp_pos, abs_of_nonneg (by linarith : 0 ≤ (p : ℝ) - 1)]
    at hp_mem
  have hge : (1 / 2 : ℝ) ≤ ((p : ℝ) - 1) / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]; linarith
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hmul : |c| / 2 ≤ ((p : ℝ) - 1) * |c| / (p : ℝ) := by
    calc |c| / 2 = (1 / 2 : ℝ) * |c| := by ring
      _ ≤ (((p : ℝ) - 1) / (p : ℝ)) * |c| := mul_le_mul_of_nonneg_right hge hc_pos.le
      _ = ((p : ℝ) - 1) * |c| / (p : ℝ) := by ring
  linarith

/-- **Sharpness counterexample (necessity of almost-everywhere vs. everywhere)**: at $\gamma = 1/2$
and $\Psi \equiv 1/4$, the totient-weighted series diverges and almost every $\alpha$ belongs to
$\mathcal{W}_{\mathrm{inhom}}(1/2, 1/4)$, yet $\alpha = 0$ is excluded. -/
theorem zero_notMem_inhomApproximableSet_half :
    (0 : ℝ) ∉ inhomApproximableSet (1 / 2 : ℝ) (fun _ ↦ 1 / 4) := by
  rw [mem_inhomApproximableSet_iff_frequently]
  intro h0
  obtain ⟨n, -, hn⟩ := h0.exists
  have hdist : Real.distInt ((n : ℝ) * 0 - (1 / 2 : ℝ)) = 1 / 2 := by
    rw [mul_zero, zero_sub, Real.distInt_neg]
    calc Real.distInt (1 / 2 : ℝ) = |(1 / 2 : ℝ) - round (1 / 2 : ℝ)| := Real.distInt_def _
      _ = |(1 / 2 : ℝ) - 1| := by
        have hr : round (1 / 2 : ℝ) = 1 := by simp
        rw [hr]
        norm_num
      _ = 1 / 2 := by norm_num
  rw [hdist] at hn
  norm_num at hn

end Unconditional

end TauCeti
