/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Probability.ProductMeasure

import PaperLib.MeasureTheory.PiSystem.MonotoneClass.DynkinMonotoneClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Functional Monotone Classes and Uniqueness on Product Spaces

This module develops functional monotone class systems (in the sense of Dellacherie–Meyer and
Sharpe) and derives sharp uniqueness criteria from generating `π`-systems for signed measures,
complex measures, Markov and finite transition kernels, conditional expectations, and arbitrary
or countable infinite product probability measures under `PaperLib.MeasureTheory.PiSystem`.
Internal non-vacuity checks accompany the main theorems, together with a four-point sharpness
counterexample showing that the `π`-system hypothesis cannot be dropped.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MeasureTheory.PiSystem.IsFunctionalMonotoneClass`: real vector space of functions
  `α → ℝ` containing the constant function `1` and closed under uniformly bounded monotone
  increasing pointwise limits of nonnegative sequences.
* `PaperLib.MeasureTheory.PiSystem.piSystemRectangles`: the generating `π`-system of finite
  measurable rectangles `Set.pi (S : Set ι) A` built from coordinate `π`-systems `C i`.

## Main results

* `PaperLib.MeasureTheory.PiSystem.functionalMonotoneClass_of_piSystem`: indicator `π`-system form
  of the functional monotone class theorem.
* `PaperLib.MeasureTheory.PiSystem.functionalMonotoneClass_boundedMeasurable`: multiplicative
  (Dellacherie–Meyer / Sharpe) functional monotone class theorem for bounded measurable functions.
* `PaperLib.MeasureTheory.PiSystem.functionalMonotoneClass_nonneg_measurable`: monotone cone
  version for arbitrary (possibly unbounded) nonnegative measurable functions.
* `PaperLib.MeasureTheory.PiSystem.functionalMonotoneClass_complex_of_piSystem` and
  `PaperLib.MeasureTheory.PiSystem.functionalMonotoneClass_complex_boundedMeasurable`:
  complex-valued functional monotone class theorems via real and imaginary parts.
* `PaperLib.MeasureTheory.PiSystem.signedMeasure_eq_of_piSystem_eq` and
  `PaperLib.MeasureTheory.PiSystem.complexMeasure_eq_of_piSystem_eq`: uniqueness of signed and
  complex measures agreeing on a generating `π`-system and on `Set.univ`.
* `PaperLib.MeasureTheory.PiSystem.markovKernel_eq_of_piSystem_eq`,
  `PaperLib.MeasureTheory.PiSystem.finiteKernel_eq_of_piSystem_eq`, and
  `PaperLib.MeasureTheory.PiSystem.kernel_eq_of_piSystem_exhaustion`: uniqueness of Markov, finite,
  and `σ`-finite transition kernels.
* `PaperLib.MeasureTheory.PiSystem.condExp_ae_eq_of_piSystem_setIntegral_eq` and
  `PaperLib.MeasureTheory.PiSystem.condExp_eq_of_piSystem_setIntegral_eq`: uniqueness of
  conditional expectations from set integrals over a generating `π`-system.
* `PaperLib.MeasureTheory.PiSystem.isPiSystem_piSystemRectangles`,
  `PaperLib.MeasureTheory.PiSystem.generateFrom_piSystemRectangles_eq_pi`,
  `PaperLib.MeasureTheory.PiSystem.probMeasure_infinitePi_eq_of_piSystem_eq`, and
  `PaperLib.MeasureTheory.PiSystem.probMeasure_infinitePiNat_eq_of_piSystem_eq`: uniqueness of
  arbitrary and countable infinite product probability measures.
* `PaperLib.MeasureTheory.PiSystem.exists_two_probMeasures_eq_on_nonPiSystem_generating`:
  sharpness counterexample on `Fin 4` showing failure of uniqueness without the `π`-system
  assumption.

## References

* [O. Kallenberg, *Foundations of modern probability*][kallenberg2021] (3rd ed., 2021),
  Probability Theory and Stochastic Modelling 99, Springer Nature Switzerland,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential* (1978), North-Holland,
  doi:10.1016/s0304-0208(08)x7141-5.
* [V. I. Bogachev, *Measure Theory*][bogachev2007] (2007), Springer-Verlag, Berlin,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* E. B. Dynkin, *Theory of Markov Processes* (1960), Pergamon Press,
  doi:10.1016/c2013-0-08192-3.

## Tags

functional monotone class, pi-system, Dynkin system, signed measure, complex measure, Markov kernel,
conditional expectation, infinite product measure
-/

public section

noncomputable section

open scoped MeasureTheory ENNReal Topology
open Filter MeasureTheory

namespace PaperLib.MeasureTheory.PiSystem

/-! ### Functional Monotone Class Systems -/

/-- A predicate `H : (α → ℝ) → Prop` is a **functional monotone class** (monotone vector space)
if it contains the constant function `1`, is closed under pointwise addition and real scalar
multiplication, and is closed under pointwise limits of uniformly bounded monotone increasing
sequences of nonnegative functions. -/
def IsFunctionalMonotoneClass {α : Type*} (H : (α → ℝ) → Prop) : Prop :=
  H (fun _ ↦ 1) ∧
  (∀ f g, H f → H g → H (fun x ↦ f x + g x)) ∧
  (∀ (c : ℝ) f, H f → H (fun x ↦ c * f x)) ∧
  (∀ (f : ℕ → α → ℝ) (g : α → ℝ), (∀ n, H (f n)) →
    (∀ n x, 0 ≤ f n x) → (∀ x, Monotone (fun n ↦ f n x)) →
    (∃ B, ∀ n x, f n x ≤ B) →
    (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) → H g)

/-- Characterization of `IsFunctionalMonotoneClass` via its four closure axioms. -/
theorem isFunctionalMonotoneClass_iff {α : Type*} (H : (α → ℝ) → Prop) :
    IsFunctionalMonotoneClass H ↔
      H (fun _ ↦ 1) ∧
      (∀ f g, H f → H g → H (fun x ↦ f x + g x)) ∧
      (∀ (c : ℝ) f, H f → H (fun x ↦ c * f x)) ∧
      (∀ (f : ℕ → α → ℝ) (g : α → ℝ), (∀ n, H (f n)) →
        (∀ n x, 0 ≤ f n x) → (∀ x, Monotone (fun n ↦ f n x)) →
        (∃ B, ∀ n x, f n x ≤ B) →
        (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) → H g) := by
  rfl

namespace IsFunctionalMonotoneClass

variable {α : Type*} {H : (α → ℝ) → Prop}

/-- A functional monotone class contains the constant function `1`. -/
theorem one_mem (hH : IsFunctionalMonotoneClass H) : H (fun _ ↦ 1) :=
  hH.1

/-- A functional monotone class is closed under pointwise addition. -/
theorem add_mem (hH : IsFunctionalMonotoneClass H) {f g : α → ℝ} (hf : H f) (hg : H g) :
    H (fun x ↦ f x + g x) :=
  hH.2.1 f g hf hg

/-- A functional monotone class is closed under real scalar multiplication. -/
theorem smul_mem (hH : IsFunctionalMonotoneClass H) (c : ℝ) {f : α → ℝ} (hf : H f) :
    H (fun x ↦ c * f x) :=
  hH.2.2.1 c f hf

/-- A functional monotone class is closed under bounded monotone increasing nonnegative limits. -/
theorem mono_lim_mem (hH : IsFunctionalMonotoneClass H) {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, H (f n)) (hnn : ∀ n x, 0 ≤ f n x) (hmono : ∀ x, Monotone (fun n ↦ f n x))
    (hbdd : ∃ B, ∀ n x, f n x ≤ B)
    (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    H g :=
  hH.2.2.2 f g hf hnn hmono hbdd hlim

/-- A functional monotone class contains every constant function. -/
theorem const_mem (hH : IsFunctionalMonotoneClass H) (c : ℝ) : H (fun _ ↦ c) := by
  simpa using hH.smul_mem c hH.one_mem

/-- A functional monotone class contains the zero function. -/
theorem zero_mem (hH : IsFunctionalMonotoneClass H) : H (fun _ ↦ 0) :=
  hH.const_mem 0

/-- A functional monotone class is closed under pointwise negation. -/
theorem neg_mem (hH : IsFunctionalMonotoneClass H) {f : α → ℝ} (hf : H f) :
    H (fun x ↦ -f x) := by
  simpa using hH.smul_mem (-1) hf

/-- A functional monotone class is closed under pointwise subtraction. -/
theorem sub_mem (hH : IsFunctionalMonotoneClass H) {f g : α → ℝ} (hf : H f) (hg : H g) :
    H (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hH.add_mem hf (hH.neg_mem hg)

/-- A functional monotone class is closed under finite sums. -/
theorem finset_sum_mem (hH : IsFunctionalMonotoneClass H) {ι : Type*} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, H (f i)) :
    H (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hH.zero_mem
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact hH.add_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- A functional monotone class is closed under uniformly bounded monotone increasing limits,
without requiring nonnegativity of the terms. -/
theorem mem_of_monotone_bounded (hH : IsFunctionalMonotoneClass H) {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, H (f n)) (hmono : ∀ x, Monotone (fun n ↦ f n x))
    (hbdd : ∃ B, ∀ n x, |f n x| ≤ B)
    (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    H g := by
  obtain ⟨B, hB⟩ := hbdd
  have hshift : H (fun x ↦ g x + B) := by
    refine hH.mono_lim_mem (f := fun n x ↦ f n x + B) (fun n ↦ hH.add_mem (hf n) (hH.const_mem B))
      (fun n x ↦ ?_) (fun x a b hab ↦ add_le_add_left (hmono x hab) B)
      ⟨2 * B, fun n x ↦ ?_⟩ (fun x ↦ (hlim x).add_const B)
    · linarith [(abs_le.mp (hB n x)).1]
    · linarith [(abs_le.mp (hB n x)).2]
  have hsub : g = fun x ↦ (g x + B) - B := by ext x; ring
  rw [hsub]
  exact hH.sub_mem hshift (hH.const_mem B)

/-- A functional monotone class is closed under uniform limits of sequences converging to a
bounded function. -/
theorem mem_of_uniform_limit (hH : IsFunctionalMonotoneClass H) {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, H (f n)) (hg_bdd : ∃ M, ∀ x, |g x| ≤ M)
    (hunif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x, |f n x - g x| ≤ ε) :
    H g := by
  obtain ⟨M₀, hM₀⟩ := hg_bdd
  let M : ℝ := max M₀ 0
  have hgM : ∀ x, |g x| ≤ M := fun x ↦ (hM₀ x).trans (le_max_left M₀ 0)
  have hN : ∀ k : ℕ, ∃ N, ∀ x, |f N x - g x| ≤ (1 / 2 : ℝ) ^ (k + 2) := by
    intro k
    obtain ⟨N, hN⟩ := hunif ((1 / 2 : ℝ) ^ (k + 2)) (by positivity)
    exact ⟨N, hN N le_rfl⟩
  choose N hN using hN
  let u : ℕ → α → ℝ := fun k x ↦ f (N k) x - (1 / 2 : ℝ) ^ k + (M + 2)
  have hu_mem : ∀ k, H (u k) := fun k ↦
    hH.add_mem (hH.sub_mem (hf (N k)) (hH.const_mem _)) (hH.const_mem _)
  have hpow_le_one : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ 1 := fun k ↦
    pow_le_one₀ (by positivity) (by norm_num)
  have hu_nonneg : ∀ k x, 0 ≤ u k x := by
    intro k x
    have h1 := (abs_le.mp (hN k x)).1
    have h2 := (abs_le.mp (hgM x)).1
    have h3 : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 := hpow_le_one (k + 2)
    have h4 : (1 / 2 : ℝ) ^ k ≤ 1 := hpow_le_one k
    dsimp only [u]
    linarith
  have hu_mono : ∀ x, Monotone (fun k ↦ u k x) := by
    intro x
    refine monotone_nat_of_le_succ fun k ↦ ?_
    have h1 := (abs_le.mp (hN k x)).2
    have h2 := (abs_le.mp (hN (k + 1) x)).1
    have hpow : (1 / 2 : ℝ) ^ (k + 3) + (1 / 2 : ℝ) ^ (k + 2) ≤
        (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) := by
      have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      have : (1 / 2 : ℝ) ^ (k + 3) = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
      have : (1 / 2 : ℝ) ^ (k + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
      have : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
      linarith
    dsimp only [u]
    linarith
  have hu_bdd : ∃ B, ∀ k x, u k x ≤ B := by
    refine ⟨2 * M + 3, fun k x ↦ ?_⟩
    have h1 := (abs_le.mp (hN k x)).2
    have h2 := (abs_le.mp (hgM x)).2
    have h3 : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 := hpow_le_one (k + 2)
    have h4 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    dsimp only [u]
    linarith
  have hu_lim : ∀ x, Tendsto (fun k ↦ u k x) atTop (𝓝 (g x + (M + 2))) := by
    intro x
    have hlow : ∀ k, g x + (M + 2) - 2 * (1 / 2 : ℝ) ^ k ≤ u k x := by
      intro k
      have h1 := (abs_le.mp (hN k x)).1
      have h2 : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ k := by
        have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
        have : (1 / 2 : ℝ) ^ (k + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
        linarith
      dsimp only [u]
      linarith
    have hhigh : ∀ k, u k x ≤ g x + (M + 2) + (1 / 2 : ℝ) ^ k := by
      intro k
      have h1 := (abs_le.mp (hN k x)).2
      have h2 : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ k := by
        have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
        have : (1 / 2 : ℝ) ^ (k + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
        linarith
      have h3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      dsimp only [u]
      linarith
    have hzero : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have ht_low : Tendsto (fun k : ℕ ↦ g x + (M + 2) - 2 * (1 / 2 : ℝ) ^ k)
        atTop (𝓝 (g x + (M + 2))) := by
      simpa using tendsto_const_nhds.sub (hzero.const_mul 2)
    have ht_high : Tendsto (fun k : ℕ ↦ g x + (M + 2) + (1 / 2 : ℝ) ^ k)
        atTop (𝓝 (g x + (M + 2))) := by
      simpa using tendsto_const_nhds.add hzero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_low ht_high hlow hhigh
  have hshift : H (fun x ↦ g x + (M + 2)) :=
    hH.mono_lim_mem hu_mem hu_nonneg hu_mono hu_bdd hu_lim
  have hsub : g = fun x ↦ (g x + (M + 2)) - (M + 2) := by ext x; ring
  rw [hsub]
  exact hH.sub_mem hshift (hH.const_mem (M + 2))

end IsFunctionalMonotoneClass

/-- **Functional monotone class theorem (`π`-system indicator form)**: every functional monotone
class `H` containing the indicators of a generating `π`-system `C` contains every bounded
`m`-measurable function. -/
theorem functionalMonotoneClass_of_piSystem {α : Type*} {m : MeasurableSpace α}
    {C : Set (Set α)} (hgen : m = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    {H : (α → ℝ) → Prop} (hH : IsFunctionalMonotoneClass H)
    (h_ind : ∀ s ∈ C, H (s.indicator (fun _ ↦ 1)))
    {f : α → ℝ} (hf_meas : Measurable[m] f) (hf_bdd : ∃ M, ∀ x, |f x| ≤ M) :
    H f :=
  DynkinKakutani.functionalMonotoneClass_bounded hgen hpi hH.1 hH.2.1 hH.2.2.1
    h_ind hH.2.2.2 hf_meas hf_bdd

/-- **Multiplicative functional monotone class theorem (Dellacherie–Meyer / Sharpe)**: every
functional monotone class `H : (α → ℝ) → Prop` containing a multiplicatively closed family `C`
of bounded real-valued functions contains every bounded
`(⨆ f ∈ C, MeasurableSpace.comap f inferInstance)`-measurable function. -/
theorem functionalMonotoneClass_boundedMeasurable {α : Type*}
    {C : Set (α → ℝ)}
    (hC_bdd : ∀ f ∈ C, ∃ M, ∀ x, |f x| ≤ M)
    (hC_mul : ∀ f ∈ C, ∀ g ∈ C, (fun x ↦ f x * g x) ∈ C)
    {H : (α → ℝ) → Prop} (hH : IsFunctionalMonotoneClass H)
    (hC_sub : ∀ f ∈ C, H f)
    {f : α → ℝ}
    (hf_meas : Measurable[⨆ g ∈ C, MeasurableSpace.comap g inferInstance] f)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M) :
    H f :=
  DynkinKakutani.functionalMonotoneClass_multiplicative rfl hC_bdd hC_mul
    hH.1 hH.2.1 hH.2.2.1 hC_sub hH.2.2.2 hf_meas hf_bdd

/-! ### Nonnegative Cone Functional Monotone Class Theorem -/

private lemma dyadicTrunc_eval {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    (∑ k ∈ Finset.range (n * 2 ^ n),
      ((1 : ℝ) / (2 : ℝ) ^ n) *
        ({z : ℝ | ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ z}.indicator (fun _ ↦ (1 : ℝ)) y)) =
      ((min (n * 2 ^ n) ⌊y * (2 : ℝ) ^ n⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsum :
      (∑ k ∈ Finset.range (n * 2 ^ n),
        ((1 : ℝ) / (2 : ℝ) ^ n) *
          ({z : ℝ | ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ z}.indicator (fun _ ↦ (1 : ℝ)) y)) =
      ((1 : ℝ) / (2 : ℝ) ^ n) *
        ∑ k ∈ Finset.range (n * 2 ^ n),
          ({z : ℝ | ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ z}.indicator (fun _ ↦ (1 : ℝ)) y) := by
    rw [Finset.mul_sum]
  rw [hsum]
  have hcount :
      (∑ k ∈ Finset.range (n * 2 ^ n),
        ({z : ℝ | ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ z}.indicator (fun _ ↦ (1 : ℝ)) y)) =
      ((min (n * 2 ^ n) ⌊y * (2 : ℝ) ^ n⌋₊ : ℕ) : ℝ) := by
    have hfilt :
        ((Finset.range (n * 2 ^ n)).filter
          fun k ↦ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ y) =
        Finset.range (min (n * 2 ^ n) ⌊y * (2 : ℝ) ^ n⌋₊) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff, div_le_iff₀ h2pos]
      constructor
      · rintro ⟨hk, hle⟩
        refine ⟨hk, ?_⟩
        exact Nat.lt_of_succ_le (Nat.le_floor (by exact_mod_cast hle))
      · rintro ⟨hk, hlt⟩
        refine ⟨hk, ?_⟩
        have hsucc : k + 1 ≤ ⌊y * (2 : ℝ) ^ n⌋₊ := Nat.succ_le_of_lt hlt
        exact (Nat.le_floor_iff (mul_nonneg hy h2pos.le)).mp hsucc
    have hchar :
        (∑ k ∈ Finset.range (n * 2 ^ n),
          ({z : ℝ | ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ z}.indicator (fun _ ↦ (1 : ℝ)) y)) =
        (((Finset.range (n * 2 ^ n)).filter
          fun k ↦ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ y).card : ℝ) := by
      classical
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Set.indicator, Set.mem_ofPred_eq, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hchar, hfilt, Finset.card_range]
  rw [hcount]
  ring

private lemma dyadicTrunc_mono {y : ℝ} (hy : 0 ≤ y) :
    Monotone (fun n : ℕ ↦ ((min (n * 2 ^ n) ⌊y * (2 : ℝ) ^ n⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2succ : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
  rw [h2succ, div_le_div_iff₀ h2pos (by positivity)]
  have hmul : 2 * min (n * 2 ^ n) ⌊y * (2 : ℝ) ^ n⌋₊ ≤
      min ((n + 1) * 2 ^ (n + 1)) ⌊y * (2 : ℝ) ^ (n + 1)⌋₊ := by
    rw [le_min_iff]
    constructor
    · calc
        2 * min (n * 2 ^ n) ⌊y * (2 : ℝ) ^ n⌋₊ ≤ 2 * (n * 2 ^ n) :=
          Nat.mul_le_mul_left 2 (min_le_left _ _)
        _ = n * 2 ^ (n + 1) := by ring
        _ ≤ (n + 1) * 2 ^ (n + 1) := Nat.mul_le_mul_right _ (Nat.le_succ n)
    · have h1 : ((2 * min (n * 2 ^ n) ⌊y * (2 : ℝ) ^ n⌋₊ : ℕ) : ℝ) ≤ y * (2 : ℝ) ^ (n + 1) := by
        have hfl : (⌊y * (2 : ℝ) ^ n⌋₊ : ℝ) ≤ y * (2 : ℝ) ^ n :=
          Nat.floor_le (mul_nonneg hy h2pos.le)
        have hmin : ((min (n * 2 ^ n) ⌊y * (2 : ℝ) ^ n⌋₊ : ℕ) : ℝ) ≤
            (⌊y * (2 : ℝ) ^ n⌋₊ : ℝ) := by
          exact_mod_cast min_le_right (n * 2 ^ n) ⌊y * (2 : ℝ) ^ n⌋₊
        rw [Nat.cast_mul, Nat.cast_ofNat, h2succ]
        linarith
      exact Nat.le_floor h1
  have hmulR : (2 : ℝ) * ((min (n * 2 ^ n) ⌊y * (2 : ℝ) ^ n⌋₊ : ℕ) : ℝ) ≤
      ((min ((n + 1) * 2 ^ (n + 1)) ⌊y * (2 : ℝ) ^ (n + 1)⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast hmul
  rw [h2succ] at hmulR
  nlinarith

private lemma dyadicTrunc_tendsto {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ ↦ ((min (n * 2 ^ n) ⌊y * (2 : ℝ) ^ n⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ n)
      atTop (𝓝 y) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      ((min (n * 2 ^ n) ⌊y * (2 : ℝ) ^ n⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ n =
        (⌊y * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n := by
    refine Filter.eventually_atTop.mpr ⟨⌈y⌉₊, fun n hn ↦ ?_⟩
    have hyn : y ≤ (n : ℝ) := (Nat.le_ceil y).trans (by exact_mod_cast hn)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hle : ⌊y * (2 : ℝ) ^ n⌋₊ ≤ n * 2 ^ n := by
      by_contra hlt
      have hge : n * 2 ^ n + 1 ≤ ⌊y * (2 : ℝ) ^ n⌋₊ := Nat.lt_of_not_ge hlt
      have hle' : ((n * 2 ^ n + 1 : ℕ) : ℝ) ≤ y * (2 : ℝ) ^ n :=
        (Nat.le_floor_iff (mul_nonneg hy h2pos.le)).mp hge
      have hmul : y * (2 : ℝ) ^ n ≤ (n : ℝ) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hyn h2pos.le
      push_cast at hle'
      linarith
    rw [min_eq_right hle]
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hlow : ∀ n : ℕ, y - (1 / 2 : ℝ) ^ n ≤ (⌊y * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n := by
    intro n
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [le_div_iff₀ h2pos]
    have hlt := Nat.lt_floor_add_one (y * (2 : ℝ) ^ n)
    have hmul : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    nlinarith
  have hhigh : ∀ n : ℕ, (⌊y * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n ≤ y := by
    intro n
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_iff₀ h2pos]
    exact Nat.floor_le (mul_nonneg hy h2pos.le)
  have hlim_low : Tendsto (fun n : ℕ ↦ y - (1 / 2 : ℝ) ^ n) atTop (𝓝 y) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low tendsto_const_nhds hlow hhigh

/-- **Nonnegative monotone cone functional monotone class theorem**: if `H : (α → ℝ) → Prop`
contains `1` and indicators of a generating `π`-system `C`, is closed under nonnegative linear
combinations, proper differences `g - f` for `f ≤ g`, and pointwise limits of arbitrary monotone
increasing sequences of nonnegative functions, then `H` contains every nonnegative `m`-measurable
function `α → ℝ` (without boundedness assumptions). -/
theorem functionalMonotoneClass_nonneg_measurable {α : Type*} {m : MeasurableSpace α}
    {C : Set (Set α)} (hgen : m = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    {H : (α → ℝ) → Prop}
    (h_one : H (fun _ ↦ 1))
    (h_add : ∀ f g, H f → H g → H (fun x ↦ f x + g x))
    (h_smul : ∀ (c : ℝ) f, 0 ≤ c → H f → H (fun x ↦ c * f x))
    (h_sub : ∀ f g, H f → H g → (∀ x, f x ≤ g x) → H (fun x ↦ g x - f x))
    (h_ind : ∀ s ∈ C, H (s.indicator (fun _ ↦ 1)))
    (h_mono : ∀ (f : ℕ → α → ℝ) (g : α → ℝ), (∀ n, H (f n)) →
      (∀ n x, 0 ≤ f n x) → (∀ x, Monotone (fun n ↦ f n x)) →
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) → H g)
    {f : α → ℝ} (hf_meas : Measurable[m] f) (hf_nonneg : ∀ x, 0 ≤ f x) :
    H f := by
  have h_zero : H (fun _ ↦ 0) := by
    simpa using h_smul 0 (fun _ ↦ 1) le_rfl h_one
  have h_sum : ∀ (s : Finset ℕ) (u : ℕ → α → ℝ),
      (∀ i ∈ s, H (u i)) → H (fun x ↦ ∑ i ∈ s, u i x) := by
    intro s u hu
    induction s using Finset.induction with
    | empty => simpa using h_zero
    | @insert a s ha ih =>
      have hsplit : (fun x ↦ ∑ i ∈ insert a s, u i x) =
          fun x ↦ u a x + ∑ i ∈ s, u i x := by
        ext x; exact Finset.sum_insert ha
      rw [hsplit]
      exact h_add _ _ (hu a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
  let d : MeasurableSpace.DynkinSystem α :=
    { Has := fun s ↦ H (s.indicator (fun _ ↦ 1))
      has_empty := by simpa using h_zero
      has_compl := by
        intro s hs
        have hcompl : sᶜ.indicator (fun _ ↦ (1 : ℝ)) =
            fun x ↦ 1 - s.indicator (fun _ ↦ 1) x := by
          ext x; by_cases hx : x ∈ s <;> simp [hx]
        rw [hcompl]
        refine h_sub _ _ hs h_one fun x ↦ ?_
        by_cases hx : x ∈ s <;> simp [hx]
      has_iUnion_nat := by
        intro s hdisj hs
        let u : ℕ → α → ℝ := fun n x ↦ ∑ k ∈ Finset.range n, (s k).indicator (fun _ ↦ 1) x
        have hu_mem : ∀ n, H (u n) := fun n ↦
          h_sum (Finset.range n) (fun k ↦ (s k).indicator (fun _ ↦ 1)) (fun k _ ↦ hs k)
        have hu_nn : ∀ n x, 0 ≤ u n x := fun n x ↦
          Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
        have hu_mono : ∀ x, Monotone (fun n ↦ u n x) := fun x ↦
          monotone_nat_of_le_succ fun n ↦ by
            simp only [u, Finset.sum_range_succ, le_add_iff_nonneg_right]
            exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
        have hu_lim : ∀ x, Tendsto (fun n ↦ u n x) atTop
            (𝓝 ((⋃ k, s k).indicator (fun _ ↦ (1 : ℝ)) x)) := by
          intro x
          by_cases hx : x ∈ ⋃ k, s k
          · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hx
            have hev : ∀ᶠ n in atTop, u n x = 1 := by
              refine Filter.eventually_atTop.mpr ⟨k₀ + 1, fun n hn ↦ ?_⟩
              have hk₀_mem : k₀ ∈ Finset.range n := Finset.mem_range.mpr (by omega)
              dsimp only [u]
              rw [Finset.sum_eq_single k₀]
              · simp [hk₀]
              · intro k _ hkne
                have hnot : x ∉ s k := Set.disjoint_left.mp (hdisj hkne.symm) hk₀
                simp [hnot]
              · intro hnot; exact (hnot hk₀_mem).elim
            rw [Set.indicator_of_mem hx]
            exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
          · have hzero_ev : ∀ n, u n x = 0 := by
              intro n
              dsimp only [u]
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              have hnot : x ∉ s k := fun hxk ↦ hx (Set.mem_iUnion.mpr ⟨k, hxk⟩)
              simp [hnot]
            rw [Set.indicator_of_notMem hx]
            simp_rw [hzero_ev]
            exact tendsto_const_nhds
        exact h_mono u _ hu_mem hu_nn hu_mono hu_lim }
  have h_all_ind : ∀ s, MeasurableSet[m] s → H (s.indicator (fun _ ↦ 1)) := fun s hs ↦
    DynkinKakutani.dynkin_pi_lambda hpi d h_ind s (hgen ▸ hs)
  let u : ℕ → α → ℝ := fun n x ↦
    ∑ k ∈ Finset.range (n * 2 ^ n),
      ((1 : ℝ) / (2 : ℝ) ^ n) *
        ({y : α | ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ f y}.indicator (fun _ ↦ 1) x)
  have hu_eq : ∀ n x, u n x =
      ((min (n * 2 ^ n) ⌊f x * (2 : ℝ) ^ n⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    intro n x
    have hpre : ∀ k : ℕ,
        ({y : α | ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ f y}.indicator (fun _ ↦ (1 : ℝ)) x) =
        ({z : ℝ | ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ z}.indicator (fun _ ↦ (1 : ℝ)) (f x)) := by
      intro k
      simp only [Set.indicator, Set.mem_ofPred_eq]
    dsimp only [u]
    simp_rw [hpre]
    exact dyadicTrunc_eval (hf_nonneg x) n
  have hu_mem : ∀ n, H (u n) := by
    intro n
    refine h_sum (Finset.range (n * 2 ^ n))
      (fun k x ↦ ((1 : ℝ) / (2 : ℝ) ^ n) *
        ({y : α | ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ f y}.indicator (fun _ ↦ 1) x))
      fun k _ ↦ ?_
    refine h_smul ((1 : ℝ) / (2 : ℝ) ^ n) _ (by positivity) ?_
    exact h_all_ind _ (hf_meas measurableSet_Ici)
  have hu_nn : ∀ n x, 0 ≤ u n x := fun n x ↦ by
    rw [hu_eq n x]; positivity
  have hu_mono : ∀ x, Monotone (fun n ↦ u n x) := fun x ↦ by
    have hfun : (fun n : ℕ ↦ u n x) =
        fun n ↦ ((min (n * 2 ^ n) ⌊f x * (2 : ℝ) ^ n⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ n :=
      funext fun n ↦ hu_eq n x
    rw [hfun]
    exact dyadicTrunc_mono (hf_nonneg x)
  have hu_lim : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x)) := fun x ↦ by
    have hfun : (fun n : ℕ ↦ u n x) =
        fun n ↦ ((min (n * 2 ^ n) ⌊f x * (2 : ℝ) ^ n⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ n :=
      funext fun n ↦ hu_eq n x
    rw [hfun]
    exact dyadicTrunc_tendsto (hf_nonneg x)
  exact h_mono u f hu_mem hu_nn hu_mono hu_lim

/-! ### Complex-Valued Functional Monotone Class Theorems -/

private lemma isFunctionalMonotoneClass_ofReal {α : Type*} {H : (α → ℂ) → Prop}
    (h_one : H (fun _ ↦ 1))
    (h_add : ∀ f g, H f → H g → H (fun x ↦ f x + g x))
    (h_smul : ∀ (c : ℂ) f, H f → H (fun x ↦ c * f x))
    (h_mono : ∀ (f : ℕ → α → ℝ) (g : α → ℝ),
      (∀ n, H (fun x ↦ (f n x : ℂ))) →
      (∀ n x, 0 ≤ f n x) → (∀ x, Monotone (fun n ↦ f n x)) →
      (∃ B, ∀ n x, f n x ≤ B) →
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) →
      H (fun x ↦ (g x : ℂ))) :
    IsFunctionalMonotoneClass (fun u : α → ℝ ↦ H (fun x ↦ (u x : ℂ))) := by
  refine ⟨?_, ?_, ?_, h_mono⟩
  · simpa using h_one
  · intro u v hu hv
    have hfun : (fun x ↦ ((u x + v x : ℝ) : ℂ)) = fun x ↦ (u x : ℂ) + (v x : ℂ) := by
      ext x; push_cast; rfl
    rw [hfun]
    exact h_add _ _ hu hv
  · intro c u hu
    have hfun : (fun x ↦ ((c * u x : ℝ) : ℂ)) = fun x ↦ (c : ℂ) * (u x : ℂ) := by
      ext x; push_cast; rfl
    rw [hfun]
    exact h_smul (c : ℂ) _ hu

private lemma mem_complex_of_re_im {α : Type*} {H : (α → ℂ) → Prop}
    (h_add : ∀ f g, H f → H g → H (fun x ↦ f x + g x))
    (h_smul : ∀ (c : ℂ) f, H f → H (fun x ↦ c * f x))
    {f : α → ℂ} (hre : H (fun x ↦ ((f x).re : ℂ))) (him : H (fun x ↦ ((f x).im : ℂ))) :
    H f := by
  have hdecomp : f = fun x ↦ ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ) := by
    ext x; exact (Complex.re_add_im (f x)).symm.trans (by ring)
  rw [hdecomp]
  exact h_add _ _ hre (h_smul Complex.I _ him)

/-- **Complex functional monotone class theorem (`π`-system indicator form)**: every `ℂ`-vector
space `H : (α → ℂ) → Prop` containing `1`, indicators of a generating `π`-system `C`, and closed
under bounded monotone increasing real-valued limits contains every bounded `ℂ`-valued
`m`-measurable function. -/
theorem functionalMonotoneClass_complex_of_piSystem {α : Type*} {m : MeasurableSpace α}
    {C : Set (Set α)} (hgen : m = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    {H : (α → ℂ) → Prop}
    (h_one : H (fun _ ↦ 1))
    (h_add : ∀ f g, H f → H g → H (fun x ↦ f x + g x))
    (h_smul : ∀ (c : ℂ) f, H f → H (fun x ↦ c * f x))
    (h_ind : ∀ s ∈ C, H (s.indicator (fun _ ↦ 1)))
    (h_mono : ∀ (f : ℕ → α → ℝ) (g : α → ℝ),
      (∀ n, H (fun x ↦ (f n x : ℂ))) →
      (∀ n x, 0 ≤ f n x) → (∀ x, Monotone (fun n ↦ f n x)) →
      (∃ B, ∀ n x, f n x ≤ B) →
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) →
      H (fun x ↦ (g x : ℂ)))
    {f : α → ℂ} (hf_meas : Measurable[m] f) (hf_bdd : ∃ M, ∀ x, ‖f x‖ ≤ M) :
    H f := by
  have hHℝ := isFunctionalMonotoneClass_ofReal h_one h_add h_smul h_mono
  have h_indℝ : ∀ s ∈ C, H (fun x ↦ Complex.ofReal (s.indicator (fun _ ↦ (1 : ℝ)) x)) := by
    intro s hs
    have hfun : (fun x ↦ Complex.ofReal (s.indicator (fun _ ↦ (1 : ℝ)) x)) =
        s.indicator (fun _ ↦ (1 : ℂ)) := by
      ext x; by_cases hx : x ∈ s <;> simp [hx]
    rw [hfun]
    exact h_ind s hs
  obtain ⟨M, hM⟩ := hf_bdd
  exact mem_complex_of_re_im h_add h_smul
    (functionalMonotoneClass_of_piSystem hgen hpi hHℝ h_indℝ
      (Complex.continuous_re.measurable.comp hf_meas)
      ⟨M, fun x ↦ (Complex.abs_re_le_norm (f x)).trans (hM x)⟩)
    (functionalMonotoneClass_of_piSystem hgen hpi hHℝ h_indℝ
      (Complex.continuous_im.measurable.comp hf_meas)
      ⟨M, fun x ↦ (Complex.abs_im_le_norm (f x)).trans (hM x)⟩)

/-- **Complex multiplicative functional monotone class theorem**: every `ℂ`-vector space
`H : (α → ℂ) → Prop` containing `1`, containing `{fun x ↦ (g x : ℂ) | g ∈ C}` for a
multiplicatively closed family `C` of bounded real-valued functions, and closed under bounded
monotone increasing real-valued limits contains every bounded
`(⨆ g ∈ C, MeasurableSpace.comap g inferInstance)`-measurable function `α → ℂ`. -/
theorem functionalMonotoneClass_complex_boundedMeasurable {α : Type*}
    {C : Set (α → ℝ)}
    (hC_bdd : ∀ g ∈ C, ∃ M, ∀ x, |g x| ≤ M)
    (hC_mul : ∀ g ∈ C, ∀ h ∈ C, (fun x ↦ g x * h x) ∈ C)
    {H : (α → ℂ) → Prop}
    (h_one : H (fun _ ↦ 1))
    (h_add : ∀ f g, H f → H g → H (fun x ↦ f x + g x))
    (h_smul : ∀ (c : ℂ) f, H f → H (fun x ↦ c * f x))
    (hC_sub : ∀ g ∈ C, H (fun x ↦ (g x : ℂ)))
    (h_mono : ∀ (f : ℕ → α → ℝ) (g : α → ℝ),
      (∀ n, H (fun x ↦ (f n x : ℂ))) →
      (∀ n x, 0 ≤ f n x) → (∀ x, Monotone (fun n ↦ f n x)) →
      (∃ B, ∀ n x, f n x ≤ B) →
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) →
      H (fun x ↦ (g x : ℂ)))
    {f : α → ℂ}
    (hf_meas : Measurable[⨆ g ∈ C, MeasurableSpace.comap g inferInstance] f)
    (hf_bdd : ∃ M, ∀ x, ‖f x‖ ≤ M) :
    H f := by
  have hHℝ := isFunctionalMonotoneClass_ofReal h_one h_add h_smul h_mono
  obtain ⟨M, hM⟩ := hf_bdd
  exact mem_complex_of_re_im h_add h_smul
    (functionalMonotoneClass_boundedMeasurable hC_bdd hC_mul hHℝ hC_sub
      (Complex.continuous_re.measurable.comp hf_meas)
      ⟨M, fun x ↦ (Complex.abs_re_le_norm (f x)).trans (hM x)⟩)
    (functionalMonotoneClass_boundedMeasurable hC_bdd hC_mul hHℝ hC_sub
      (Complex.continuous_im.measurable.comp hf_meas)
      ⟨M, fun x ↦ (Complex.abs_im_le_norm (f x)).trans (hM x)⟩)

/-! ### Sharp Uniqueness Criteria from Generating `π`-Systems -/

/-- Two signed measures agreeing on a generating `π`-system `C` and on `Set.univ` are equal. -/
theorem signedMeasure_eq_of_piSystem_eq {α : Type*} {m : MeasurableSpace α}
    {C : Set (Set α)} (hgen : m = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    {s₁ s₂ : MeasureTheory.SignedMeasure α}
    (h_eq : ∀ A ∈ C, s₁ A = s₂ A) (h_univ : s₁ Set.univ = s₂ Set.univ) :
    s₁ = s₂ := by
  let d : MeasurableSpace.DynkinSystem α :=
    { Has := fun A ↦ MeasurableSet[m] A ∧ s₁ A = s₂ A
      has_empty := ⟨@MeasurableSet.empty α m, by rw [s₁.empty, s₂.empty]⟩
      has_compl := by
        rintro A ⟨hA, hAeq⟩
        refine ⟨MeasurableSet.compl (m := m) hA, ?_⟩
        have h1 : s₁ A + s₁ Aᶜ = s₁ Set.univ := by
          rw [← s₁.of_union disjoint_compl_right hA hA.compl, Set.union_compl_self]
        have h2 : s₂ A + s₂ Aᶜ = s₂ Set.univ := by
          rw [← s₂.of_union disjoint_compl_right hA hA.compl, Set.union_compl_self]
        linarith
      has_iUnion_nat := by
        intro f hdisj hf
        have hfm : ∀ i, MeasurableSet[m] (f i) := fun i ↦ (hf i).1
        refine ⟨@MeasurableSet.iUnion α ℕ m _ _ hfm, ?_⟩
        have h1 : HasSum (fun i ↦ s₁ (f i)) (s₁ (⋃ i, f i)) := s₁.m_iUnion hfm hdisj
        have h2 : HasSum (fun i ↦ s₂ (f i)) (s₂ (⋃ i, f i)) := s₂.m_iUnion hfm hdisj
        have hfun : (fun i ↦ s₁ (f i)) = fun i ↦ s₂ (f i) := funext fun i ↦ (hf i).2
        rw [hfun] at h1
        exact h1.unique h2 }
  have hsub : ∀ A ∈ C, d.Has A := fun A hA ↦
    ⟨hgen ▸ MeasurableSpace.measurableSet_generateFrom hA, h_eq A hA⟩
  exact VectorMeasure.ext fun A hA ↦
    (DynkinKakutani.dynkin_pi_lambda hpi d hsub A (hgen ▸ hA)).2

/-- Two complex measures agreeing on a generating `π`-system `C` and on `Set.univ` are equal. -/
theorem complexMeasure_eq_of_piSystem_eq {α : Type*} {m : MeasurableSpace α}
    {C : Set (Set α)} (hgen : m = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    {c₁ c₂ : MeasureTheory.ComplexMeasure α}
    (h_eq : ∀ A ∈ C, c₁ A = c₂ A) (h_univ : c₁ Set.univ = c₂ Set.univ) :
    c₁ = c₂ := by
  apply ComplexMeasure.equivSignedMeasure.injective
  refine Prod.ext ?_ ?_
  · exact signedMeasure_eq_of_piSystem_eq hgen hpi
      (fun A hA ↦ congrArg Complex.re (h_eq A hA))
      (congrArg Complex.re h_univ)
  · exact signedMeasure_eq_of_piSystem_eq hgen hpi
      (fun A hA ↦ congrArg Complex.im (h_eq A hA))
      (congrArg Complex.im h_univ)

/-- Two Markov kernels agreeing on a generating `π`-system `C` of the codomain are equal. -/
theorem markovKernel_eq_of_piSystem_eq {α β : Type*} [MeasurableSpace α]
    {mβ : MeasurableSpace β} {C : Set (Set β)}
    (hgen : mβ = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    {κ η : ProbabilityTheory.Kernel α β}
    [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.IsMarkovKernel η]
    (h_eq : ∀ a, ∀ s ∈ C, κ a s = η a s) :
    κ = η :=
  ProbabilityTheory.Kernel.ext fun a ↦
    DynkinKakutani.probMeasure_ext_of_piSystem hgen hpi (h_eq a)

/-- Two finite kernels agreeing on a generating `π`-system `C` and on `Set.univ` are equal. -/
theorem finiteKernel_eq_of_piSystem_eq {α β : Type*} [MeasurableSpace α]
    {mβ : MeasurableSpace β} {C : Set (Set β)}
    (hgen : mβ = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    {κ η : ProbabilityTheory.Kernel α β}
    [ProbabilityTheory.IsFiniteKernel κ]
    (h_eq : ∀ a, ∀ s ∈ C, κ a s = η a s)
    (h_univ : ∀ a, κ a Set.univ = η a Set.univ) :
    κ = η :=
  ProbabilityTheory.Kernel.ext fun a ↦
    DynkinKakutani.finiteMeasure_ext_of_piSystem hgen hpi (h_eq a) (h_univ a)

/-- Two kernels agreeing on a generating `π`-system `C` admitting an exhausting sequence
`E : ℕ → Set β` in `C` with `κ a (E n) ≠ ⊤` for all `a` and `n` are equal. -/
theorem kernel_eq_of_piSystem_exhaustion {α β : Type*} [MeasurableSpace α]
    {mβ : MeasurableSpace β} {C : Set (Set β)}
    (hgen : mβ = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    {κ η : ProbabilityTheory.Kernel α β}
    (E : ℕ → Set β) (hE_mem : ∀ n, E n ∈ C) (hE_cover : ⋃ n, E n = Set.univ)
    (hE_fin : ∀ a n, κ a (E n) ≠ ⊤)
    (h_eq : ∀ a, ∀ s ∈ C, κ a s = η a s) :
    κ = η :=
  ProbabilityTheory.Kernel.ext fun a ↦
    DynkinKakutani.finiteMeasure_ext_of_piSystem_sigmaFinite hgen hpi E hE_mem hE_cover
      (hE_fin a) (h_eq a)

/-- Uniqueness of conditional expectation from equality of set integrals over a generating
`π`-system `C` and `Set.univ`: `μ[f | m] =ᵐ[μ] g`. -/
theorem condExp_ae_eq_of_piSystem_setIntegral_eq {α E : Type*} {m m₀ : MeasurableSpace α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure[m₀] α} (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {C : Set (Set α)} (hgen : m = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    {f g : α → E} (hf : Integrable f μ) (hg : Integrable g μ)
    (hg_meas : AEStronglyMeasurable[m] g μ)
    (h_eq : ∀ s ∈ C, ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ)
    (h_univ : ∫ x, f x ∂μ = ∫ x, g x ∂μ) :
    μ[f | m] =ᵐ[μ] g :=
  (DynkinKakutani.ae_eq_condExp_of_piSystem hm hgen hpi hf hg hg_meas
    (fun s hs ↦ (h_eq s hs).symm) h_univ.symm).symm

/-- Two integrable functions whose set integrals agree on a `π`-system `C` generating `m ≤ m₀`
and whose total integrals agree have almost everywhere equal conditional expectations
`μ[f | m] =ᵐ[μ] μ[g | m]`. -/
theorem condExp_eq_of_piSystem_setIntegral_eq {α E : Type*} {m m₀ : MeasurableSpace α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure[m₀] α} (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {C : Set (Set α)} (hgen : m = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    {f g : α → E} (hf : Integrable f μ) (hg : Integrable g μ)
    (h_eq : ∀ s ∈ C, ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ)
    (h_univ : ∫ x, f x ∂μ = ∫ x, g x ∂μ) :
    μ[f | m] =ᵐ[μ] μ[g | m] := by
  refine condExp_ae_eq_of_piSystem_setIntegral_eq hm hgen hpi hf integrable_condExp
    stronglyMeasurable_condExp.aestronglyMeasurable ?_ ?_
  · intro s hs
    have hms : MeasurableSet[m] s := hgen ▸ MeasurableSpace.measurableSet_generateFrom hs
    rw [setIntegral_condExp hm hg hms]
    exact h_eq s hs
  · rw [integral_condExp hm]
    exact h_univ

/-! ### Countable and Arbitrary Infinite-Product Probability Measures -/

/-- The family of finite cylinder rectangles `Set.pi (S : Set ι) A` formed from coordinate
families `C i` over finite subsets `S : Finset ι`. -/
def piSystemRectangles {ι : Type*} {X : ι → Type*}
    (C : ∀ i : ι, Set (Set (X i))) : Set (Set (Π i, X i)) :=
  { B | ∃ (S : Finset ι) (A : ∀ i, Set (X i)),
    (∀ i ∈ S, A i ∈ C i) ∧ B = Set.pi (S : Set ι) A }

/-- Membership characterization for `piSystemRectangles`. -/
theorem mem_piSystemRectangles_iff {ι : Type*} {X : ι → Type*}
    (C : ∀ i : ι, Set (Set (X i))) (B : Set (Π i, X i)) :
    B ∈ piSystemRectangles C ↔
      ∃ (S : Finset ι) (A : ∀ i, Set (X i)),
        (∀ i ∈ S, A i ∈ C i) ∧ B = Set.pi (S : Set ι) A := by
  rfl

/-- Any finite cylinder rectangle with sides in `C i` for `i ∈ S` belongs to
`piSystemRectangles C`. -/
theorem pi_mem_piSystemRectangles {ι : Type*} {X : ι → Type*}
    {C : ∀ i : ι, Set (Set (X i))} {S : Finset ι} {A : ∀ i, Set (X i)}
    (hA : ∀ i ∈ S, A i ∈ C i) :
    Set.pi (S : Set ι) A ∈ piSystemRectangles C :=
  ⟨S, A, hA, rfl⟩

/-- If each coordinate family `C i` is a `π`-system, then `piSystemRectangles C` is a
`π`-system on `Π i, X i`. -/
theorem isPiSystem_piSystemRectangles {ι : Type*} {X : ι → Type*}
    {C : ∀ i : ι, Set (Set (X i))} (hpi : ∀ i, IsPiSystem (C i)) :
    IsPiSystem (piSystemRectangles C) := by
  classical
  rintro _ ⟨S₁, A₁, hA₁, rfl⟩ _ ⟨S₂, A₂, hA₂, rfl⟩ ⟨x₀, hx₀₁, hx₀₂⟩
  refine ⟨S₁ ∪ S₂, fun i ↦
    if i ∈ S₁ then (if i ∈ S₂ then A₁ i ∩ A₂ i else A₁ i) else A₂ i, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi₁ | hi₂
    · by_cases hi₂ : i ∈ S₂
      · simp only [hi₁, hi₂, ↓reduceIte]
        exact hpi i _ (hA₁ i hi₁) _ (hA₂ i hi₂) ⟨x₀ i, hx₀₁ i hi₁, hx₀₂ i hi₂⟩
      · simp [hi₁, hi₂, hA₁ i hi₁]
    · by_cases hi₁ : i ∈ S₁
      · simp only [hi₁, hi₂, ↓reduceIte]
        exact hpi i _ (hA₁ i hi₁) _ (hA₂ i hi₂) ⟨x₀ i, hx₀₁ i hi₁, hx₀₂ i hi₂⟩
      · simp [hi₁, hA₂ i hi₂]
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨hx₁, hx₂⟩ i (hi₁ | hi₂)
      · by_cases hi₂ : i ∈ S₂
        · simp [hi₁, hi₂, hx₁ i hi₁, hx₂ i hi₂]
        · simp [hi₁, hi₂, hx₁ i hi₁]
      · by_cases hi₁ : i ∈ S₁
        · simp [hi₁, hi₂, hx₁ i hi₁, hx₂ i hi₂]
        · simp [hi₁, hx₂ i hi₂]
    · intro hx
      refine ⟨fun i hi₁ ↦ ?_, fun i hi₂ ↦ ?_⟩
      · have h := hx i (Or.inl hi₁)
        by_cases hi₂ : i ∈ S₂
        · simp only [hi₁, hi₂, ↓reduceIte, Set.mem_inter_iff] at h
          exact h.1
        · simpa [hi₁, hi₂] using h
      · have h := hx i (Or.inr hi₂)
        by_cases hi₁ : i ∈ S₁
        · simp only [hi₁, hi₂, ↓reduceIte, Set.mem_inter_iff] at h
          exact h.2
        · simpa [hi₁, hi₂] using h

/-- If each `C i` generates `mX i`, then `piSystemRectangles C` generates the product
`σ`-algebra `MeasurableSpace.pi` on `Π i, X i`. -/
theorem generateFrom_piSystemRectangles_eq_pi {ι : Type*} {X : ι → Type*}
    {mX : ∀ i, MeasurableSpace (X i)} {C : ∀ i, Set (Set (X i))}
    (hgen : ∀ i, mX i = MeasurableSpace.generateFrom (C i)) :
    MeasurableSpace.generateFrom (piSystemRectangles C) = MeasurableSpace.pi := by
  classical
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨S, A, hA, rfl⟩
    exact MeasurableSet.pi S.countable_toSet fun i hi ↦
      hgen i ▸ MeasurableSpace.measurableSet_generateFrom (hA i hi)
  · refine iSup_le fun i ↦ ?_
    rw [hgen i, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨U, hU, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ?_
    refine ⟨{i}, fun j ↦ if h : j = i then h ▸ U else Set.univ, ?_, ?_⟩
    · intro j hj
      obtain rfl : j = i := Finset.mem_singleton.mp hj
      simpa using hU
    · ext x
      simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_singleton, Set.mem_singleton_iff]
      constructor
      · rintro hx j rfl
        simpa using hx
      · intro hx
        simpa using hx i rfl

/-- **Uniqueness of arbitrary infinite product probability measures**: a probability measure `ν`
on `Π i : ι, X i` whose values on finite rectangles built from generating coordinate `π`-systems
`C i` factor as `∏ i ∈ S, P i (A i)` equals `Measure.infinitePi P`. -/
theorem probMeasure_infinitePi_eq_of_piSystem_eq {ι : Type*} {X : ι → Type*}
    {mX : ∀ i, MeasurableSpace (X i)} {C : ∀ i, Set (Set (X i))}
    (hgen : ∀ i, mX i = MeasurableSpace.generateFrom (C i))
    (hpi : ∀ i, IsPiSystem (C i))
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {ν : Measure (Π i, X i)} [IsProbabilityMeasure ν]
    (h_eq : ∀ (S : Finset ι) (A : ∀ i, Set (X i)), (∀ i ∈ S, A i ∈ C i) →
      ν (Set.pi (S : Set ι) A) = ∏ i ∈ S, P i (A i)) :
    ν = Measure.infinitePi P := by
  refine DynkinKakutani.probMeasure_ext_of_piSystem
    (generateFrom_piSystemRectangles_eq_pi hgen).symm
    (isPiSystem_piSystemRectangles hpi) ?_
  rintro _ ⟨S, A, hA, rfl⟩
  rw [h_eq S A hA, Measure.infinitePi_pi P
    fun i hi ↦ hgen i ▸ MeasurableSpace.measurableSet_generateFrom (hA i hi)]

/-- **Uniqueness of countable infinite product probability measures**: specialization of
`probMeasure_infinitePi_eq_of_piSystem_eq` to sequences `Π n : ℕ, X n`. -/
theorem probMeasure_infinitePiNat_eq_of_piSystem_eq {X : ℕ → Type*}
    {mX : ∀ n, MeasurableSpace (X n)} {C : ∀ n, Set (Set (X n))}
    (hgen : ∀ n, mX n = MeasurableSpace.generateFrom (C n))
    (hpi : ∀ n, IsPiSystem (C n))
    {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {ν : Measure (Π n, X n)} [IsProbabilityMeasure ν]
    (h_eq : ∀ (S : Finset ℕ) (A : ∀ n, Set (X n)), (∀ n ∈ S, A n ∈ C n) →
      ν (Set.pi (S : Set ℕ) A) = ∏ n ∈ S, P n (A n)) :
    ν = Measure.infinitePi P :=
  probMeasure_infinitePi_eq_of_piSystem_eq hgen hpi h_eq

/-! ### Non-Vacuity Witnesses and Sharpness Counterexample -/

private lemma generateFrom_singleton_true_eq_bool :
    (inferInstance : MeasurableSpace Bool) =
      MeasurableSpace.generateFrom ({{true}} : Set (Set Bool)) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ _ ↦ trivial)
  intro s _
  have htrue : MeasurableSet[MeasurableSpace.generateFrom ({{true}} : Set (Set Bool))] {true} :=
    MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)
  have hfalse :
      MeasurableSet[MeasurableSpace.generateFrom ({{true}} : Set (Set Bool))] {false} := by
    have hcompl : ({false} : Set Bool) = {true}ᶜ := by
      ext b; cases b <;> simp
    rw [hcompl]
    exact htrue.compl
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have hs : s = Set.univ := by ext b; cases b <;> simp [ht, hf]
    rw [hs]
    exact @MeasurableSet.univ Bool (MeasurableSpace.generateFrom ({{true}} : Set (Set Bool)))
  · have hs : s = {true} := by ext b; cases b <;> simp [ht, hf]
    rw [hs]; exact htrue
  · have hs : s = {false} := by ext b; cases b <;> simp [ht, hf]
    rw [hs]; exact hfalse
  · have hs : s = ∅ := by ext b; cases b <;> simp [ht, hf]
    rw [hs]
    exact @MeasurableSet.empty Bool (MeasurableSpace.generateFrom ({{true}} : Set (Set Bool)))

private lemma isPiSystem_singleton_true_bool :
    IsPiSystem ({{true}} : Set (Set Bool)) := by
  rintro _ rfl _ rfl _
  simp

private lemma isProbabilityMeasure_half_dirac_add {α : Type*} [MeasurableSpace α] (a b : α) :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) := by
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [one_div, ENNReal.inv_two_add_inv_two]

/-- Non-vacuity witness for `IsFunctionalMonotoneClass` and
`functionalMonotoneClass_of_piSystem` on `ℝ`. -/
private theorem exists_nonvacuous_functionalMonotoneClass_witness :
    ∃ (H : (ℝ → ℝ) → Prop) (C : Set (Set ℝ)) (f : ℝ → ℝ),
      IsFunctionalMonotoneClass H ∧
      (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom C ∧
      IsPiSystem C ∧
      (∀ s ∈ C, H (s.indicator (fun _ ↦ 1))) ∧
      H f ∧ f 1 ≠ f (-1) := by
  let H : (ℝ → ℝ) → Prop := fun g ↦ Measurable g ∧ ∃ M, ∀ x, |g x| ≤ M
  let C : Set (Set ℝ) := { s | ∃ t : ℝ, s = Set.Iic t }
  let f : ℝ → ℝ := fun x ↦ if 0 ≤ x then 1 else 0
  have hH : IsFunctionalMonotoneClass H := by
    refine ⟨⟨measurable_const, ⟨1, fun _ ↦ by norm_num⟩⟩, ?_, ?_, ?_⟩
    · rintro u v ⟨hum, M₁, hM₁⟩ ⟨hvm, M₂, hM₂⟩
      exact ⟨hum.add hvm, ⟨M₁ + M₂, fun x ↦
        (abs_add_le _ _).trans (add_le_add (hM₁ x) (hM₂ x))⟩⟩
    · rintro c u ⟨hum, M, hM⟩
      exact ⟨measurable_const.mul hum, ⟨|c| * M, fun x ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg c)⟩⟩
    · rintro u g hu hnn _ ⟨B, hB⟩ hlim
      refine ⟨measurable_of_tendsto_metrizable (fun n ↦ (hu n).1) (tendsto_pi_nhds.mpr hlim),
        ⟨max B 0, fun x ↦ ?_⟩⟩
      have hgx_nn : 0 ≤ g x :=
        ge_of_tendsto (hlim x) (Filter.Eventually.of_forall fun n ↦ hnn n x)
      have hgx_le : g x ≤ B :=
        le_of_tendsto (hlim x) (Filter.Eventually.of_forall fun n ↦ hB n x)
      rw [abs_of_nonneg hgx_nn]
      exact hgx_le.trans (le_max_left B 0)
  have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom C := by
    have hborel : (inferInstance : MeasurableSpace ℝ) = borel ℝ := BorelSpace.measurable_eq
    rw [hborel, Real.borel_eq_generateFrom_Iic_rat]
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_mono ?_
      intro s hs
      simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs
      obtain ⟨q, rfl⟩ := hs
      exact ⟨(q : ℝ), rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨t, rfl⟩
      rw [← Real.borel_eq_generateFrom_Iic_rat, ← hborel]
      exact measurableSet_Iic
  have hpi : IsPiSystem C := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact ⟨min a b, Set.Iic_inter_Iic⟩
  have hind : ∀ s ∈ C, H (s.indicator (fun _ ↦ 1)) := by
    rintro _ ⟨t, rfl⟩
    refine ⟨measurable_const.indicator measurableSet_Iic, ⟨1, fun x ↦ ?_⟩⟩
    by_cases hx : x ∈ Set.Iic t <;> simp [hx]
  have hf_meas : Measurable f :=
    measurable_const.ite measurableSet_Ici measurable_const
  have hf_bdd : ∃ M, ∀ x, |f x| ≤ M := ⟨1, fun x ↦ by dsimp only [f]; split_ifs <;> norm_num⟩
  refine ⟨H, C, f, hH, hgen, hpi, hind,
    functionalMonotoneClass_of_piSystem hgen hpi hH hind hf_meas hf_bdd, ?_⟩
  norm_num [f]

/-- Non-vacuity witness for `signedMeasure_eq_of_piSystem_eq` on `Bool`. -/
private theorem exists_nonvacuous_signedMeasure_piSystem_witness :
    ∃ (C : Set (Set Bool)) (s₁ s₂ : MeasureTheory.SignedMeasure Bool),
      (inferInstance : MeasurableSpace Bool) = MeasurableSpace.generateFrom C ∧
      IsPiSystem C ∧
      (∀ A ∈ C, s₁ A = s₂ A) ∧ s₁ Set.univ = s₂ Set.univ ∧
      s₁ = s₂ ∧ s₁ {true} = 1 ∧ s₁ {false} = -1 := by
  let s : MeasureTheory.SignedMeasure Bool :=
    (Measure.dirac true).toSignedMeasure - (Measure.dirac false).toSignedMeasure
  have hs_true : s {true} = 1 := by
    simp [s, Measure.toSignedMeasure_apply]
  have hs_false : s {false} = -1 := by
    simp [s, Measure.toSignedMeasure_apply]
  refine ⟨{{true}}, s, s, generateFrom_singleton_true_eq_bool, isPiSystem_singleton_true_bool,
    fun _ _ ↦ rfl, rfl,
    signedMeasure_eq_of_piSystem_eq generateFrom_singleton_true_eq_bool
      isPiSystem_singleton_true_bool (fun _ _ ↦ rfl) rfl,
    hs_true, hs_false⟩

/-- Non-vacuity witness for `markovKernel_eq_of_piSystem_eq` on `Bool`. -/
private theorem exists_nonvacuous_markovKernel_piSystem_witness :
    ∃ (C : Set (Set Bool)) (κ η : ProbabilityTheory.Kernel Bool Bool),
      (inferInstance : MeasurableSpace Bool) = MeasurableSpace.generateFrom C ∧
      IsPiSystem C ∧
      ProbabilityTheory.IsMarkovKernel κ ∧ ProbabilityTheory.IsMarkovKernel η ∧
      (∀ a, ∀ s ∈ C, κ a s = η a s) ∧
      κ = η ∧ κ true {true} ≠ κ false {true} := by
  refine ⟨{{true}}, ProbabilityTheory.Kernel.id, ProbabilityTheory.Kernel.id,
    generateFrom_singleton_true_eq_bool, isPiSystem_singleton_true_bool,
    inferInstance, inferInstance, fun _ _ _ ↦ rfl,
    markovKernel_eq_of_piSystem_eq generateFrom_singleton_true_eq_bool
      isPiSystem_singleton_true_bool (fun _ _ _ ↦ rfl), ?_⟩
  simp [ProbabilityTheory.Kernel.id_apply]

/-- Non-vacuity witness for `probMeasure_infinitePiNat_eq_of_piSystem_eq` on fair coin tosses
`ℕ → Bool`. -/
private theorem exists_nonvacuous_infinitePiNat_piSystem_witness :
    ∃ (C : ℕ → Set (Set Bool)) (P : ℕ → Measure Bool) (ν : Measure (ℕ → Bool)),
      (∀ n, (inferInstance : MeasurableSpace Bool) = MeasurableSpace.generateFrom (C n)) ∧
      (∀ n, IsPiSystem (C n)) ∧
      (∀ n, IsProbabilityMeasure (P n)) ∧
      IsProbabilityMeasure ν ∧
      ν = Measure.infinitePi P ∧
      ν (Set.pi ({0, 1} : Finset ℕ) (fun _ ↦ {true})) = 1 / 4 := by
  let coin : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hcoin : IsProbabilityMeasure coin := isProbabilityMeasure_half_dirac_add true false
  let P : ℕ → Measure Bool := fun _ ↦ coin
  have hP : ∀ n, IsProbabilityMeasure (P n) := fun _ ↦ hcoin
  let C : ℕ → Set (Set Bool) := fun _ ↦ {{true}}
  have hgen : ∀ n, (inferInstance : MeasurableSpace Bool) = MeasurableSpace.generateFrom (C n) :=
    fun _ ↦ generateFrom_singleton_true_eq_bool
  have hpi : ∀ n, IsPiSystem (C n) := fun _ ↦ isPiSystem_singleton_true_bool
  let ν : Measure (ℕ → Bool) := Measure.infinitePi P
  have hν_eq : ν = Measure.infinitePi P :=
    probMeasure_infinitePiNat_eq_of_piSystem_eq hgen hpi fun S A _ ↦
      Measure.infinitePi_pi P fun _ _ ↦ MeasurableSet.of_discrete
  have hcoin_true : coin {true} = 1 / 2 := by
    simp [coin]
  have hcyl : ν (Set.pi ({0, 1} : Finset ℕ) (fun _ ↦ {true})) = 1 / 4 := by
    dsimp only [ν]
    rw [Measure.infinitePi_pi P (fun _ _ ↦ measurableSet_singleton true)]
    rw [Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
    change coin {true} * coin {true} = 1 / 4
    rw [hcoin_true, one_div, one_div,
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  exact ⟨C, P, ν, hgen, hpi, hP, inferInstance, hν_eq, hcyl⟩

/-- **Sharpness counterexample (failure of uniqueness without the `π`-system hypothesis)**: on
`Fin 4`, the family `C = {{0, 1}, {1, 2}, {2, 3}}` generates the discrete `σ`-algebra, fails to
be a `π`-system, and admits two distinct probability measures agreeing on every set in `C`. -/
theorem exists_two_probMeasures_eq_on_nonPiSystem_generating :
    ∃ (C : Set (Set (Fin 4))) (μ ν : Measure (Fin 4)),
      (inferInstance : MeasurableSpace (Fin 4)) = MeasurableSpace.generateFrom C ∧
      ¬ IsPiSystem C ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ s ∈ C, μ s = ν s) ∧ μ ≠ ν := by
  let s₀₁ : Set (Fin 4) := {0, 1}
  let s₁₂ : Set (Fin 4) := {1, 2}
  let s₂₃ : Set (Fin 4) := {2, 3}
  let C : Set (Set (Fin 4)) := {s₀₁, s₁₂, s₂₃}
  have hgen : (inferInstance : MeasurableSpace (Fin 4)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ _ ↦ trivial)
    have h01 : MeasurableSet[MeasurableSpace.generateFrom C] s₀₁ :=
      MeasurableSpace.measurableSet_generateFrom (by simp [C])
    have h12 : MeasurableSet[MeasurableSpace.generateFrom C] s₁₂ :=
      MeasurableSpace.measurableSet_generateFrom (by simp [C])
    have h23 : MeasurableSet[MeasurableSpace.generateFrom C] s₂₃ :=
      MeasurableSpace.measurableSet_generateFrom (by simp [C])
    have h1 : MeasurableSet[MeasurableSpace.generateFrom C] ({1} : Set (Fin 4)) := by
      have : ({1} : Set (Fin 4)) = s₀₁ ∩ s₁₂ := by ext x; fin_cases x <;> simp [s₀₁, s₁₂]
      rw [this]; exact h01.inter h12
    have h2 : MeasurableSet[MeasurableSpace.generateFrom C] ({2} : Set (Fin 4)) := by
      have : ({2} : Set (Fin 4)) = s₁₂ ∩ s₂₃ := by ext x; fin_cases x <;> simp [s₁₂, s₂₃]
      rw [this]; exact h12.inter h23
    have h0 : MeasurableSet[MeasurableSpace.generateFrom C] ({0} : Set (Fin 4)) := by
      have : ({0} : Set (Fin 4)) = s₀₁ \ {1} := by ext x; fin_cases x <;> simp [s₀₁]
      rw [this]; exact h01.diff h1
    have h3 : MeasurableSet[MeasurableSpace.generateFrom C] ({3} : Set (Fin 4)) := by
      have : ({3} : Set (Fin 4)) = s₂₃ \ {2} := by ext x; fin_cases x <;> simp [s₂₃]
      rw [this]; exact h23.diff h2
    have hsing :
        ∀ a : Fin 4, MeasurableSet[MeasurableSpace.generateFrom C] ({a} : Set (Fin 4)) := by
      intro a; fin_cases a
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    intro s _
    have hs : s = ⋃ a ∈ s, ({a} : Set (Fin 4)) := by ext x; simp
    rw [hs]
    exact MeasurableSet.biUnion s.to_countable fun a _ ↦ hsing a
  have hnotpi : ¬ IsPiSystem C := by
    intro hpi
    have hmem : s₀₁ ∩ s₁₂ ∈ C :=
      hpi s₀₁ (by simp [C]) s₁₂ (by simp [C]) ⟨1, by simp [s₀₁, s₁₂]⟩
    have hzero_not : (0 : Fin 4) ∉ s₀₁ ∩ s₁₂ := by simp [s₀₁, s₁₂]
    have htwo_not : (2 : Fin 4) ∉ s₀₁ ∩ s₁₂ := by simp [s₀₁, s₁₂]
    rcases hmem with h | h | h
    · exact hzero_not (h.symm ▸ (by simp [s₀₁] : (0 : Fin 4) ∈ s₀₁))
    · exact htwo_not (h.symm ▸ (by simp [s₁₂] : (2 : Fin 4) ∈ s₁₂))
    · exact htwo_not (h.symm ▸ (by simp [s₂₃] : (2 : Fin 4) ∈ s₂₃))
  let μ : Measure (Fin 4) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 3
  let ν : Measure (Fin 4) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_half_dirac_add (1 : Fin 4) 3
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_half_dirac_add (0 : Fin 4) 2
  have heq : ∀ s ∈ C, μ s = ν s := by
    intro s hs
    rcases hs with rfl | rfl | rfl
    · simp [μ, ν, s₀₁]
    · simp [μ, ν, s₁₂]
    · simp [μ, ν, s₂₃]
  have hne : μ ≠ ν := by
    intro h
    have hμ0 : μ {0} = 0 := by simp [μ]
    have hν0 : ν {0} = 2⁻¹ := by simp [ν]
    have h0 : (0 : ℝ≥0∞) = 2⁻¹ := by rw [← hμ0, ← hν0, h]
    exact ENNReal.inv_ne_zero.mpr (by norm_num) h0.symm
  exact ⟨C, μ, ν, hgen, hnotpi, hμ, hν, heq, hne⟩

end PaperLib.MeasureTheory.PiSystem
