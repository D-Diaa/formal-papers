/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AlmostPeriodic.Bohr
public import PaperLib.Analysis.AlmostPeriodic.ImpulsiveSequence
public import PaperLib.Analysis.AlmostPeriodic.PiecewiseLeftCont

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Impulsive Cauchy Matrices and Transition Product Estimates

This module develops the impulsive transition product `ODE.impulseProd`, its uniform infimum and
supremum bounds `ODE.impulseProdInf` and `ODE.impulseProdSup`, the impulsive Cauchy matrix
`ODE.impulsiveCauchy`, and the right-limit impulse kernel `ODE.impulsiveCauchyRight` associated
with the scalar linear impulsive differential equation `y'(t) = -a(t) y(t)` (`t ≠ t_k`),
`Δy(t_k) = γ_k y(t_k⁻)` under standard Lean axioms.

## Main declarations

* Transition products: `ODE.impulseProd` (`_def`, `impulseProd_self`, `impulseProd_of_lt`,
  `impulseProd_succ_right`, `impulseProd_succ_left`, `impulseProd_mul_impulseProd`,
  `impulseProd_pos`, `impulseProd_nonneg`, `impulseProd_shift`), `ODE.impulseProdInf` (`_def`),
  `ODE.impulseProdSup` (`_def`), `ODE.IsBoundedImpulseProd` (`_def`, `_iff`,
  `.neg_one_lt_sInf`, `.bddBelow`, `.impulseProdInf_pos`, `.bddAbove_prod`, `.neg_one_lt`,
  `.sInf_le`, `.one_add_sInf_pos`, `.bddBelow_prod`, `.impulseProdInf_le`, `.le_impulseProdSup`,
  `.impulseProdSup_pos`, `.min_impulseProdInf_le`, `.le_max_impulseProdSup`), and
  `ODE.impulseProd_shift_sub_le`.
* Impulsive Cauchy matrix and right-limit kernel: `ODE.impulsiveCauchy` (`_def`,
  `impulsiveCauchy_nonneg`, `impulsiveCauchy_pos`, `impulsiveCauchy_self`,
  `impulsiveCauchy_of_lt`, `impulsiveCauchy_of_Ioc`, `impulsiveCauchy_of_crossed`,
  `impulsiveCauchy_comp`, `impulsiveCauchy_at_impulse_left`, `tendsto_impulsiveCauchy_right`,
  `tendsto_impulsiveCauchy_at_impulse_right`, `hasDerivAt_impulsiveCauchy`),
  `ODE.impulsiveCauchyRight` (`_def`, `impulsiveCauchyRight_nonneg`, `impulsiveCauchyRight_pos`,
  `impulsiveCauchyRight_of_le`, `tendsto_impulsiveCauchyRight_jump`,
  `tendsto_impulsiveCauchyRight_self`, `hasDerivAt_impulsiveCauchyRight`).
* Exponential sandwich, almost-periodicity shift estimate, and integral comparison:
  `ODE.impulsiveCauchy_sandwich`, `ODE.impulsiveCauchyRight_sandwich`,
  `ODE.impulsiveCauchy_shift_sub_le`, `ODE.summable_impulsiveCauchyRight`,
  `ODE.integrableOn_impulsiveCauchy_Iic`, `ODE.integral_impulsiveCauchy_le_tsum_right`.
* Concrete witness: `ODE.altGammaSeq` (`_def`, `altGammaSeq_two_mul`,
  `altGammaSeq_two_mul_add_one`), `ODE.isAlmostPeriodicSeq_altGammaSeq`,
  `ODE.impulseProdInf_altGammaSeq`, `ODE.impulseProdSup_altGammaSeq`,
  `ODE.isBoundedImpulseProd_altGammaSeq`.
-/

public section

open Filter MeasureTheory Set Topology

namespace ODE

/-! ### Impulsive Transition Products -/

section ImpulseProd

/-- Transition product `∏ i ∈ Finset.Icc q p, (1 + γ i)` across impulse indices `q ≤ i ≤ p`
(equal to `1` when `p < q`). -/
@[expose] def impulseProd (γ : ℤ → ℝ) (q p : ℤ) : ℝ :=
  ∏ i ∈ Finset.Icc q p, (1 + γ i)

/-- Definitional unfolding of `ODE.impulseProd`. -/
theorem impulseProd_def (γ : ℤ → ℝ) (q p : ℤ) :
    impulseProd γ q p = ∏ i ∈ Finset.Icc q p, (1 + γ i) :=
  rfl

/-- Single-index transition product `Γ(q, q) = 1 + γ q`. -/
@[simp] theorem impulseProd_self (γ : ℤ → ℝ) (q : ℤ) :
    impulseProd γ q q = 1 + γ q := by
  simp [impulseProd_def]

/-- Empty transition product `Γ(q, p) = 1` when `p < q`. -/
@[simp] theorem impulseProd_of_lt (γ : ℤ → ℝ) {q p : ℤ} (h : p < q) :
    impulseProd γ q p = 1 := by
  have hempty : Finset.Icc q p = ∅ := Finset.Icc_eq_empty (not_le_of_gt h)
  simp [impulseProd_def, hempty]

/-- Right-endpoint recurrence `Γ(q, p + 1) = Γ(q, p) * (1 + γ (p + 1))` for `q ≤ p + 1`. -/
@[simp] theorem impulseProd_succ_right (γ : ℤ → ℝ) {q p : ℤ} (h : q ≤ p + 1) :
    impulseProd γ q (p + 1) = impulseProd γ q p * (1 + γ (p + 1)) := by
  have hins : Finset.Icc q (p + 1) = insert (p + 1) (Finset.Icc q p) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : p + 1 ∉ Finset.Icc q p := by
    simp only [Finset.mem_Icc]
    omega
  rw [impulseProd_def, impulseProd_def, hins, Finset.prod_insert hnot, mul_comm]

/-- Left-endpoint recurrence `Γ(q, p) = (1 + γ q) * Γ(q + 1, p)` for `q ≤ p`. -/
theorem impulseProd_succ_left (γ : ℤ → ℝ) {q p : ℤ} (h : q ≤ p) :
    impulseProd γ q p = (1 + γ q) * impulseProd γ (q + 1) p := by
  have hins : Finset.Icc q p = insert q (Finset.Icc (q + 1) p) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : q ∉ Finset.Icc (q + 1) p := by
    simp only [Finset.mem_Icc]
    omega
  rw [impulseProd_def, impulseProd_def, hins, Finset.prod_insert hnot]

/-- Multiplicative splitting `Γ(q, m) * Γ(m + 1, p) = Γ(q, p)` for `q ≤ m ≤ p`. -/
@[simp] theorem impulseProd_mul_impulseProd (γ : ℤ → ℝ) {q m p : ℤ}
    (hqm : q ≤ m) (hmp : m ≤ p) :
    impulseProd γ q m * impulseProd γ (m + 1) p = impulseProd γ q p := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, p = m + (d : ℤ) := ⟨(p - m).toNat, by omega⟩
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hd : m ≤ m + (d : ℤ) := by omega
    have hq1 : q ≤ m + (d : ℤ) + 1 := by omega
    have hm1 : m + 1 ≤ m + (d : ℤ) + 1 := by omega
    have hcast : m + ((d + 1 : ℕ) : ℤ) = m + (d : ℤ) + 1 := by omega
    rw [hcast, impulseProd_succ_right γ hm1, impulseProd_succ_right γ hq1, ← mul_assoc, ih hd]

private lemma impulseProd_split (γ : ℤ → ℝ) {q m p : ℤ} (hqm : q ≤ m + 1) (hmp : m ≤ p) :
    impulseProd γ q m * impulseProd γ (m + 1) p = impulseProd γ q p := by
  rcases eq_or_lt_of_le hqm with rfl | hlt
  · rw [impulseProd_of_lt γ (by omega), one_mul]
  · exact impulseProd_mul_impulseProd γ (by omega) hmp

/-- Strict positivity of `impulseProd γ q p` whenever `-1 < γ i` for all `i : ℤ`. -/
@[simp] theorem impulseProd_pos {γ : ℤ → ℝ} (hγ : ∀ i : ℤ, -1 < γ i) (q p : ℤ) :
    0 < impulseProd γ q p := by
  rw [impulseProd_def]
  exact Finset.prod_pos fun i _ ↦ by linarith [hγ i]

/-- Nonnegativity of `impulseProd γ q p` whenever `-1 ≤ γ i` for all `i : ℤ`. -/
theorem impulseProd_nonneg {γ : ℤ → ℝ} (hγ : ∀ i : ℤ, -1 ≤ γ i) (q p : ℤ) :
    0 ≤ impulseProd γ q p := by
  rw [impulseProd_def]
  exact Finset.prod_nonneg fun i _ ↦ by linarith [hγ i]

/-- Index-shift identity `Γ(q + r, p + r) = ∏_{i=q}^p (1 + γ(i + r))`. -/
theorem impulseProd_shift (γ : ℤ → ℝ) (q p r : ℤ) :
    impulseProd γ (q + r) (p + r) = impulseProd (fun i ↦ γ (i + r)) q p := by
  rw [impulseProd_def, impulseProd_def]
  refine Finset.prod_bij (fun i _ ↦ i - r) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro i₁ _ i₂ _ h
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    refine ⟨j + r, ?_, by omega⟩
    simp only [Finset.mem_Icc]
    omega
  · intro i _
    have : i - r + r = i := by omega
    rw [this]

/-- Infimum of the transition products `impulseProd γ q p` over all `q ≤ p`. -/
@[expose] noncomputable def impulseProdInf (γ : ℤ → ℝ) : ℝ :=
  sInf {x : ℝ | ∃ q p : ℤ, q ≤ p ∧ x = impulseProd γ q p}

/-- Definitional unfolding of `ODE.impulseProdInf`. -/
theorem impulseProdInf_def (γ : ℤ → ℝ) :
    impulseProdInf γ = sInf {x : ℝ | ∃ q p : ℤ, q ≤ p ∧ x = impulseProd γ q p} :=
  rfl

/-- Supremum of the transition products `impulseProd γ q p` over all `q ≤ p`. -/
@[expose] noncomputable def impulseProdSup (γ : ℤ → ℝ) : ℝ :=
  sSup {x : ℝ | ∃ q p : ℤ, q ≤ p ∧ x = impulseProd γ q p}

/-- Definitional unfolding of `ODE.impulseProdSup`. -/
theorem impulseProdSup_def (γ : ℤ → ℝ) :
    impulseProdSup γ = sSup {x : ℝ | ∃ q p : ℤ, q ≤ p ∧ x = impulseProd γ q p} :=
  rfl

/-- An impulse jump sequence `γ : ℤ → ℝ` has bounded positive transition products if
`inf_{i ∈ ℤ} γ i > -1`, `γ` is bounded below, `inf_{q ≤ p} Γ(q, p) > 0`, and
`{Γ(q, p) | q ≤ p}` is bounded above. -/
@[expose] def IsBoundedImpulseProd (γ : ℤ → ℝ) : Prop :=
  -1 < sInf (Set.range γ) ∧ BddBelow (Set.range γ) ∧
    0 < impulseProdInf γ ∧ BddAbove {x : ℝ | ∃ q p : ℤ, q ≤ p ∧ x = impulseProd γ q p}

/-- Definitional unfolding of `ODE.IsBoundedImpulseProd`. -/
theorem isBoundedImpulseProd_def (γ : ℤ → ℝ) :
    IsBoundedImpulseProd γ =
      (-1 < sInf (Set.range γ) ∧ BddBelow (Set.range γ) ∧
        0 < impulseProdInf γ ∧ BddAbove {x : ℝ | ∃ q p : ℤ, q ≤ p ∧ x = impulseProd γ q p}) :=
  rfl

/-- Characterization of `ODE.IsBoundedImpulseProd`. -/
@[grind =] theorem isBoundedImpulseProd_iff {γ : ℤ → ℝ} :
    IsBoundedImpulseProd γ ↔
      -1 < sInf (Set.range γ) ∧ BddBelow (Set.range γ) ∧
        0 < impulseProdInf γ ∧ BddAbove {x : ℝ | ∃ q p : ℤ, q ≤ p ∧ x = impulseProd γ q p} :=
  Iff.rfl

/-- Strict lower bound `-1 < sInf (Set.range γ)` for bounded positive transition products. -/
theorem IsBoundedImpulseProd.neg_one_lt_sInf {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ) :
    -1 < sInf (Set.range γ) :=
  hγ.1

/-- Lower boundedness of `Set.range γ` for bounded positive transition products. -/
theorem IsBoundedImpulseProd.bddBelow {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ) :
    BddBelow (Set.range γ) :=
  hγ.2.1

/-- Strict positivity of `impulseProdInf γ` for bounded positive transition products. -/
theorem IsBoundedImpulseProd.impulseProdInf_pos {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ) :
    0 < impulseProdInf γ :=
  hγ.2.2.1

/-- Upper boundedness of the set of transition products `{Γ(q, p) | q ≤ p}`. -/
theorem IsBoundedImpulseProd.bddAbove_prod {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ) :
    BddAbove {x : ℝ | ∃ q p : ℤ, q ≤ p ∧ x = impulseProd γ q p} :=
  hγ.2.2.2

/-- Every jump coefficient satisfies `sInf (Set.range γ) ≤ γ i`. -/
theorem IsBoundedImpulseProd.sInf_le {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ) (i : ℤ) :
    sInf (Set.range γ) ≤ γ i :=
  csInf_le hγ.bddBelow ⟨i, rfl⟩

/-- Every jump coefficient satisfies `-1 < γ i`. -/
theorem IsBoundedImpulseProd.neg_one_lt {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ) (i : ℤ) :
    -1 < γ i :=
  lt_of_lt_of_le hγ.neg_one_lt_sInf (hγ.sInf_le i)

/-- Strict positivity of `1 + sInf (Set.range γ)`. -/
theorem IsBoundedImpulseProd.one_add_sInf_pos {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ) :
    0 < 1 + sInf (Set.range γ) := by
  linarith [hγ.neg_one_lt_sInf]

/-- The set of transition products `{Γ(q, p) | q ≤ p}` is bounded below by `0`. -/
theorem IsBoundedImpulseProd.bddBelow_prod {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ) :
    BddBelow {x : ℝ | ∃ q p : ℤ, q ≤ p ∧ x = impulseProd γ q p} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, p, _, rfl⟩
  exact le_of_lt (impulseProd_pos hγ.neg_one_lt q p)

/-- Lower bound `impulseProdInf γ ≤ impulseProd γ q p` for `q ≤ p`. -/
theorem IsBoundedImpulseProd.impulseProdInf_le {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ)
    {q p : ℤ} (hqp : q ≤ p) :
    impulseProdInf γ ≤ impulseProd γ q p :=
  csInf_le hγ.bddBelow_prod ⟨q, p, hqp, rfl⟩

/-- Upper bound `impulseProd γ q p ≤ impulseProdSup γ` for `q ≤ p`. -/
theorem IsBoundedImpulseProd.le_impulseProdSup {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ)
    {q p : ℤ} (hqp : q ≤ p) :
    impulseProd γ q p ≤ impulseProdSup γ :=
  le_csSup hγ.bddAbove_prod ⟨q, p, hqp, rfl⟩

/-- Strict positivity of `impulseProdSup γ`. -/
theorem IsBoundedImpulseProd.impulseProdSup_pos {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ) :
    0 < impulseProdSup γ :=
  lt_of_lt_of_le hγ.impulseProdInf_pos
    (le_trans (hγ.impulseProdInf_le (le_refl 0)) (hγ.le_impulseProdSup (le_refl 0)))

/-- Uniform lower bound `min (impulseProdInf γ) 1 ≤ impulseProd γ q p` for all `q, p : ℤ`. -/
theorem IsBoundedImpulseProd.min_impulseProdInf_le {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ)
    (q p : ℤ) :
    min (impulseProdInf γ) 1 ≤ impulseProd γ q p := by
  rcases le_or_gt q p with hqp | hpq
  · exact le_trans (min_le_left _ _) (hγ.impulseProdInf_le hqp)
  · rw [impulseProd_of_lt γ hpq]
    exact min_le_right _ _

/-- Uniform upper bound `impulseProd γ q p ≤ max (impulseProdSup γ) 1` for all `q, p : ℤ`. -/
theorem IsBoundedImpulseProd.le_max_impulseProdSup {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ)
    (q p : ℤ) :
    impulseProd γ q p ≤ max (impulseProdSup γ) 1 := by
  rcases le_or_gt q p with hqp | hpq
  · exact le_trans (hγ.le_impulseProdSup hqp) (le_max_left _ _)
  · rw [impulseProd_of_lt γ hpq]
    exact le_max_right _ _

private lemma abs_exp_sub_exp_le_of_le {M x y : ℝ} (hM : 0 < M)
    (hx : x ≤ Real.log M) (hy : y ≤ Real.log M) :
    |Real.exp x - Real.exp y| ≤ M * |x - y| := by
  have hconv : Convex ℝ (Set.Iic (Real.log M)) := convex_Iic (Real.log M)
  have hderiv : ∀ z ∈ Set.Iic (Real.log M), HasDerivWithinAt Real.exp (Real.exp z)
      (Set.Iic (Real.log M)) z := fun z _ ↦ (Real.hasDerivAt_exp z).hasDerivWithinAt
  have hbound : ∀ z ∈ Set.Iic (Real.log M), ‖Real.exp z‖ ≤ M := fun z hz ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
    exact (Real.exp_le_exp.mpr hz).trans_eq (Real.exp_log hM)
  simpa only [Real.norm_eq_abs] using
    hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hy hx

private lemma abs_log_sub_log_le_of_ge {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ (1 / c) * |x - y| := by
  have hconv : Convex ℝ (Set.Ici c) := convex_Ici c
  have hderiv : ∀ z ∈ Set.Ici c, HasDerivWithinAt Real.log z⁻¹ (Set.Ici c) z := fun z hz ↦
    (Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le hc hz))).hasDerivWithinAt
  have hbound : ∀ z ∈ Set.Ici c, ‖z⁻¹‖ ≤ 1 / c := fun z hz ↦ by
    have hz_pos : 0 < z := lt_of_lt_of_le hc hz
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz_pos), one_div]
    exact inv_anti₀ hc hz
  simpa only [Real.norm_eq_abs] using
    hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hy hx

/-- **Transition product perturbation bound**: if `|γ (i + p) - γ i| ≤ ε` for all `i : ℤ`, then
`|Γ(n + p, k + p) - Γ(n, k)| ≤ (Γ_M / (1 + γ_L)) * (k - n + 1) * ε` for all `n ≤ k`. -/
theorem impulseProd_shift_sub_le {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ)
    {p : ℤ} {ε : ℝ} (hstep : ∀ i : ℤ, |γ (i + p) - γ i| ≤ ε)
    {n k : ℤ} (hnk : n ≤ k) :
    |impulseProd γ (n + p) (k + p) - impulseProd γ n k| ≤
      (impulseProdSup γ / (1 + sInf (Set.range γ))) * ((k - n + 1 : ℤ) : ℝ) * ε := by
  set M : ℝ := impulseProdSup γ
  set c : ℝ := 1 + sInf (Set.range γ)
  have hM : 0 < M := hγ.impulseProdSup_pos
  have hc : 0 < c := hγ.one_add_sInf_pos
  set S₁ : ℝ := ∑ i ∈ Finset.Icc n k, Real.log (1 + γ (i + p))
  set S₂ : ℝ := ∑ i ∈ Finset.Icc n k, Real.log (1 + γ i)
  have hexp1 : Real.exp S₁ = impulseProd γ (n + p) (k + p) := by
    rw [impulseProd_shift, impulseProd_def,
      Real.exp_sum (Finset.Icc n k) (fun i ↦ Real.log (1 + γ (i + p)))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Real.exp_log (by linarith [hγ.neg_one_lt (i + p)])
  have hexp2 : Real.exp S₂ = impulseProd γ n k := by
    rw [impulseProd_def, Real.exp_sum (Finset.Icc n k) (fun i ↦ Real.log (1 + γ i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Real.exp_log (by linarith [hγ.neg_one_lt i])
  have hS₁_le : S₁ ≤ Real.log M :=
    (Real.le_log_iff_exp_le hM).mpr (hexp1.symm ▸ hγ.le_impulseProdSup (by omega))
  have hS₂_le : S₂ ≤ Real.log M :=
    (Real.le_log_iff_exp_le hM).mpr (hexp2.symm ▸ hγ.le_impulseProdSup hnk)
  have hS_diff : |S₁ - S₂| ≤ ((k - n + 1 : ℤ) : ℝ) * ((1 / c) * ε) := by
    have hrew : S₁ - S₂ =
        ∑ i ∈ Finset.Icc n k, (Real.log (1 + γ (i + p)) - Real.log (1 + γ i)) := by
      rw [← Finset.sum_sub_distrib]
    rw [hrew]
    calc
      |∑ i ∈ Finset.Icc n k, (Real.log (1 + γ (i + p)) - Real.log (1 + γ i))|
          ≤ ∑ i ∈ Finset.Icc n k, |Real.log (1 + γ (i + p)) - Real.log (1 + γ i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.Icc n k, (1 / c) * ε := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : c ≤ 1 + γ (i + p) := by linarith [hγ.sInf_le (i + p)]
        have h2 : c ≤ 1 + γ i := by linarith [hγ.sInf_le i]
        have hlog := abs_log_sub_log_le_of_ge hc h1 h2
        have hsub : |(1 + γ (i + p)) - (1 + γ i)| = |γ (i + p) - γ i| := by ring_nf
        rw [hsub] at hlog
        exact hlog.trans (mul_le_mul_of_nonneg_left (hstep i) (by positivity))
      _ = ((Finset.Icc n k).card : ℝ) * ((1 / c) * ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((k - n + 1 : ℤ) : ℝ) * ((1 / c) * ε) := by
        congr 1
        rw [Int.card_Icc]
        have hnn : 0 ≤ k + 1 - n := by omega
        have hcast : ((k + 1 - n).toNat : ℤ) = k + 1 - n := Int.toNat_of_nonneg hnn
        have hcast' : ((k + 1 - n).toNat : ℤ) = k - n + 1 := by omega
        exact_mod_cast hcast'
  rw [← hexp1, ← hexp2]
  calc
    |Real.exp S₁ - Real.exp S₂| ≤ M * |S₁ - S₂| :=
      abs_exp_sub_exp_le_of_le hM hS₁_le hS₂_le
    _ ≤ M * (((k - n + 1 : ℤ) : ℝ) * ((1 / c) * ε)) :=
      mul_le_mul_of_nonneg_left hS_diff hM.le
    _ = (M / c) * ((k - n + 1 : ℤ) : ℝ) * ε := by ring

end ImpulseProd

/-! ### Impulsive Cauchy Matrix and Right-Limit Kernel -/

section ImpulsiveCauchy

/-- Impulsive Cauchy evolution kernel `H(u, s)` for `y'(t) = -a(t) y(t)` (`t ≠ t_k`),
`Δy(t_k) = γ_k y(t_k⁻)` for `s ≤ u` (and `0` for `u < s`). With `n = impulseIndex t s` and
`k = impulseIndex t u`, `H(u, s) = exp(-∫ r in s..u, a r)` if `n = k`, and
`impulseProd γ (n + 1) k * exp(-∫ r in s..u, a r)` otherwise. -/
@[expose] noncomputable def impulsiveCauchy
    (t : ℤ → ℝ) (a : ℝ → ℝ) (γ : ℤ → ℝ) (u s : ℝ) : ℝ :=
  if s ≤ u then
    let n := impulseIndex t s
    let k := impulseIndex t u
    (if n = k then 1 else impulseProd γ (n + 1) k) * Real.exp (-∫ r in s..u, a r)
  else
    0

/-- Definitional unfolding of `ODE.impulsiveCauchy`. -/
theorem impulsiveCauchy_def (t : ℤ → ℝ) (a : ℝ → ℝ) (γ : ℤ → ℝ) (u s : ℝ) :
    impulsiveCauchy t a γ u s =
      if s ≤ u then
        let n := impulseIndex t s
        let k := impulseIndex t u
        (if n = k then 1 else impulseProd γ (n + 1) k) * Real.exp (-∫ r in s..u, a r)
      else
        0 :=
  rfl

/-- Right-limit impulsive Cauchy kernel `H_+(u, t_m) = lim_{s → t_m⁺} H(u, s)` for `t m < u`
(and `0` otherwise). With `k = impulseIndex t u`, `H_+(u, t_m) = exp(-∫ r in t m..u, a r)` if
`m = k`, and `impulseProd γ (m + 1) k * exp(-∫ r in t m..u, a r)` otherwise. -/
@[expose] noncomputable def impulsiveCauchyRight
    (t : ℤ → ℝ) (a : ℝ → ℝ) (γ : ℤ → ℝ) (u : ℝ) (m : ℤ) : ℝ :=
  if t m < u then
    let k := impulseIndex t u
    (if m = k then 1 else impulseProd γ (m + 1) k) * Real.exp (-∫ r in t m..u, a r)
  else
    0

/-- Definitional unfolding of `ODE.impulsiveCauchyRight`. -/
theorem impulsiveCauchyRight_def (t : ℤ → ℝ) (a : ℝ → ℝ) (γ : ℤ → ℝ) (u : ℝ) (m : ℤ) :
    impulsiveCauchyRight t a γ u m =
      if t m < u then
        let k := impulseIndex t u
        (if m = k then 1 else impulseProd γ (m + 1) k) * Real.exp (-∫ r in t m..u, a r)
      else
        0 :=
  rfl

private lemma impulsiveCauchy_eq_impulseProd_mul {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    (a : ℝ → ℝ) (γ : ℤ → ℝ) {s u : ℝ} (hsu : s ≤ u) :
    impulsiveCauchy t a γ u s =
      impulseProd γ (impulseIndex t s + 1) (impulseIndex t u) * Real.exp (-∫ r in s..u, a r) := by
  rw [impulsiveCauchy_def, ite_eq_left_iff.mpr fun h ↦ (h hsu).elim]
  dsimp only
  have hle : impulseIndex t s ≤ impulseIndex t u := impulseIndex_mono ht hsu
  split_ifs with heq
  · rw [heq, impulseProd_of_lt γ (by omega), one_mul]
  · rfl

private lemma impulsiveCauchyRight_eq_impulseProd_mul {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    (a : ℝ → ℝ) (γ : ℤ → ℝ) {u : ℝ} {m : ℤ} (hmu : t m < u) :
    impulsiveCauchyRight t a γ u m =
      impulseProd γ (m + 1) (impulseIndex t u) * Real.exp (-∫ r in t m..u, a r) := by
  rw [impulsiveCauchyRight_def, ite_eq_left_iff.mpr fun h ↦ (h hmu).elim]
  dsimp only
  have hmk : m ≤ impulseIndex t u := by
    have hlt : t m < t (impulseIndex t u + 1) := lt_of_lt_of_le hmu (le_t_impulseIndex_succ ht u)
    have hlt' : m < impulseIndex t u + 1 := ht.strictMono.lt_iff_lt.mp hlt
    omega
  split_ifs with heq
  · rw [heq, impulseProd_of_lt γ (by omega), one_mul]
  · rfl

/-- Nonnegativity of `impulsiveCauchy t a γ u s` whenever `-1 ≤ γ i` for all `i : ℤ`. -/
theorem impulsiveCauchy_nonneg (t : ℤ → ℝ) (a : ℝ → ℝ) {γ : ℤ → ℝ}
    (hγ : ∀ i : ℤ, -1 ≤ γ i) (u s : ℝ) :
    0 ≤ impulsiveCauchy t a γ u s := by
  rw [impulsiveCauchy_def]
  split_ifs
  · exact mul_nonneg (by split_ifs <;> [exact zero_le_one; exact impulseProd_nonneg hγ _ _])
      (Real.exp_nonneg _)
  · exact le_rfl

/-- Strict positivity of `impulsiveCauchy t a γ u s` for `s ≤ u` when `-1 < γ i` for all `i`. -/
theorem impulsiveCauchy_pos (t : ℤ → ℝ) (a : ℝ → ℝ) {γ : ℤ → ℝ}
    (hγ : ∀ i : ℤ, -1 < γ i) {s u : ℝ} (hsu : s ≤ u) :
    0 < impulsiveCauchy t a γ u s := by
  rw [impulsiveCauchy_def, ite_eq_left_iff.mpr fun h ↦ (h hsu).elim]
  dsimp only
  exact mul_pos (by split_ifs <;> [exact zero_lt_one; exact impulseProd_pos hγ _ _])
    (Real.exp_pos _)

/-- Nonnegativity of `impulsiveCauchyRight t a γ u m` whenever `-1 ≤ γ i` for all `i : ℤ`. -/
theorem impulsiveCauchyRight_nonneg (t : ℤ → ℝ) (a : ℝ → ℝ) {γ : ℤ → ℝ}
    (hγ : ∀ i : ℤ, -1 ≤ γ i) (u : ℝ) (m : ℤ) :
    0 ≤ impulsiveCauchyRight t a γ u m := by
  rw [impulsiveCauchyRight_def]
  split_ifs
  · exact mul_nonneg (by split_ifs <;> [exact zero_le_one; exact impulseProd_nonneg hγ _ _])
      (Real.exp_nonneg _)
  · exact le_rfl

/-- Strict positivity of `impulsiveCauchyRight t a γ u m` for `t m < u` when `-1 < γ i`. -/
theorem impulsiveCauchyRight_pos (t : ℤ → ℝ) (a : ℝ → ℝ) {γ : ℤ → ℝ}
    (hγ : ∀ i : ℤ, -1 < γ i) {u : ℝ} {m : ℤ} (hmu : t m < u) :
    0 < impulsiveCauchyRight t a γ u m := by
  rw [impulsiveCauchyRight_def, ite_eq_left_iff.mpr fun h ↦ (h hmu).elim]
  dsimp only
  exact mul_pos (by split_ifs <;> [exact zero_lt_one; exact impulseProd_pos hγ _ _])
    (Real.exp_pos _)

/-- Diagonal normalization `H(u, u) = 1`. -/
@[simp] theorem impulsiveCauchy_self (t : ℤ → ℝ) (a : ℝ → ℝ) (γ : ℤ → ℝ) (u : ℝ) :
    impulsiveCauchy t a γ u u = 1 := by
  simp [impulsiveCauchy_def]

/-- Causality `H(u, s) = 0` for `u < s`. -/
@[simp] theorem impulsiveCauchy_of_lt (t : ℤ → ℝ) (a : ℝ → ℝ) (γ : ℤ → ℝ)
    {u s : ℝ} (h : u < s) :
    impulsiveCauchy t a γ u s = 0 := by
  rw [impulsiveCauchy_def, ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt h hle).elim]

/-- Causality `H_+(u, t_m) = 0` for `u ≤ t_m`. -/
@[simp] theorem impulsiveCauchyRight_of_le (t : ℤ → ℝ) (a : ℝ → ℝ) (γ : ℤ → ℝ)
    {u : ℝ} {m : ℤ} (h : u ≤ t m) :
    impulsiveCauchyRight t a γ u m = 0 := by
  rw [impulsiveCauchyRight_def, ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge h hlt).elim]

/-- Within a single impulse-free interval `(t n, t (n + 1)]`, `H(u, s) = exp(-∫_s^u a)`. -/
theorem impulsiveCauchy_of_Ioc {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    (a : ℝ → ℝ) (γ : ℤ → ℝ) {n : ℤ} {s u : ℝ}
    (hs : t n < s) (hsu : s ≤ u) (hu : u ≤ t (n + 1)) :
    impulsiveCauchy t a γ u s = Real.exp (-∫ r in s..u, a r) := by
  have his : impulseIndex t s = n := impulseIndex_of_Ioc ht ⟨hs, hsu.trans hu⟩
  have hiu : impulseIndex t u = n := impulseIndex_of_Ioc ht ⟨hs.trans_le hsu, hu⟩
  rw [impulsiveCauchy_def, ite_eq_left_iff.mpr fun h ↦ (h hsu).elim]
  simp [his, hiu]

/-- Crossed-impulse formula: when `t (n' - 1) < s ≤ t n' ≤ t k' < u ≤ t (k' + 1)`,
`H(u, s) = Γ(n', k') * exp(-∫_s^u a)`. -/
theorem impulsiveCauchy_of_crossed {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    (a : ℝ → ℝ) (γ : ℤ → ℝ) {n' k' : ℤ} {s u : ℝ}
    (hs1 : t (n' - 1) < s) (hs2 : s ≤ t n') (hnk : n' ≤ k')
    (hu1 : t k' < u) (hu2 : u ≤ t (k' + 1)) :
    impulsiveCauchy t a γ u s = impulseProd γ n' k' * Real.exp (-∫ r in s..u, a r) := by
  have hsu : s ≤ u := le_trans hs2 (le_trans (ht.strictMono.monotone hnk) hu1.le)
  have his : impulseIndex t s = n' - 1 := by
    refine impulseIndex_of_Ioc ht ⟨hs1, ?_⟩
    have : n' - 1 + 1 = n' := by omega
    rwa [this]
  have hiu : impulseIndex t u = k' := impulseIndex_of_Ioc ht ⟨hu1, hu2⟩
  rw [impulsiveCauchy_eq_impulseProd_mul ht a γ hsu, his, hiu]
  have : n' - 1 + 1 = n' := by omega
  rw [this]

/-- Semigroup / cocycle identity `H(u, r) * H(r, s) = H(u, s)` for `s ≤ r ≤ u`. -/
theorem impulsiveCauchy_comp {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {a : ℝ → ℝ} (ha : Continuous a) (γ : ℤ → ℝ) {s r u : ℝ}
    (hsr : s ≤ r) (hru : r ≤ u) :
    impulsiveCauchy t a γ u r * impulsiveCauchy t a γ r s = impulsiveCauchy t a γ u s := by
  have hsu : s ≤ u := le_trans hsr hru
  rw [impulsiveCauchy_eq_impulseProd_mul ht a γ hru,
    impulsiveCauchy_eq_impulseProd_mul ht a γ hsr,
    impulsiveCauchy_eq_impulseProd_mul ht a γ hsu]
  have hq : impulseIndex t s + 1 ≤ impulseIndex t r + 1 := by
    have := impulseIndex_mono ht hsr
    omega
  have hp : impulseIndex t r ≤ impulseIndex t u := impulseIndex_mono ht hru
  have hint :
      (∫ r' in r..u, a r') + (∫ r' in s..r, a r') = ∫ r' in s..u, a r' := by
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (ha.intervalIntegrable s r) (ha.intervalIntegrable r u)
  calc
    (impulseProd γ (impulseIndex t r + 1) (impulseIndex t u) * Real.exp (-∫ r' in r..u, a r')) *
        (impulseProd γ (impulseIndex t s + 1) (impulseIndex t r) *
          Real.exp (-∫ r' in s..r, a r'))
        = (impulseProd γ (impulseIndex t s + 1) (impulseIndex t r) *
            impulseProd γ (impulseIndex t r + 1) (impulseIndex t u)) *
          (Real.exp (-∫ r' in r..u, a r') * Real.exp (-∫ r' in s..r, a r')) := by ring
    _ = impulseProd γ (impulseIndex t s + 1) (impulseIndex t u) *
          Real.exp (-∫ r' in s..u, a r') := by
        rw [impulseProd_split γ hq hp, ← Real.exp_add, ← neg_add, hint]

/-- Left-endpoint jump identity at an impulse point: `H(u, t_m) = (1 + γ_m) H_+(u, t_m)` for
`t_m < u`. -/
theorem impulsiveCauchy_at_impulse_left {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    (a : ℝ → ℝ) (γ : ℤ → ℝ) {u : ℝ} {m : ℤ} (hmu : t m < u) :
    impulsiveCauchy t a γ u (t m) = (1 + γ m) * impulsiveCauchyRight t a γ u m := by
  rw [impulsiveCauchy_eq_impulseProd_mul ht a γ hmu.le,
    impulsiveCauchyRight_eq_impulseProd_mul ht a γ hmu,
    impulseIndex_t_eq ht m]
  have hm1 : m - 1 + 1 = m := by omega
  have hmk : m ≤ impulseIndex t u := by
    have hlt : t m < t (impulseIndex t u + 1) :=
      lt_of_lt_of_le hmu (le_t_impulseIndex_succ ht u)
    have hlt' : m < impulseIndex t u + 1 := ht.strictMono.lt_iff_lt.mp hlt
    omega
  rw [hm1, impulseProd_succ_left γ hmk, mul_assoc]

private lemma continuousAt_integral_left {a : ℝ → ℝ} (ha : Continuous a) (u c : ℝ) :
    ContinuousAt (fun s ↦ ∫ r in s..u, a r) c := by
  have hderiv := intervalIntegral.integral_hasDerivAt_right
    (ha.intervalIntegrable c c) (ha.stronglyMeasurableAtFilter volume (𝓝 c)) ha.continuousAt
  have hcont : ContinuousAt (fun s ↦ (∫ r in c..u, a r) - ∫ r in c..s, a r) c :=
    continuousAt_const.sub hderiv.continuousAt
  refine hcont.congr (Filter.Eventually.of_forall fun s ↦ ?_)
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (ha.intervalIntegrable c s) (ha.intervalIntegrable s u)
  linarith

private lemma continuousAt_integral_right {a : ℝ → ℝ} (ha : Continuous a) (c u : ℝ) :
    ContinuousAt (fun v ↦ ∫ r in c..v, a r) u :=
  (intervalIntegral.integral_hasDerivAt_right
    (ha.intervalIntegrable c u) (ha.stronglyMeasurableAtFilter volume (𝓝 u))
    ha.continuousAt).continuousAt

/-- Right-limit characterization `lim_{s → t_m⁺} H(u, s) = H_+(u, t_m)`. -/
theorem tendsto_impulsiveCauchy_right {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {a : ℝ → ℝ} (ha : Continuous a) (γ : ℤ → ℝ) (u : ℝ) (m : ℤ) :
    Tendsto (fun s ↦ impulsiveCauchy t a γ u s) (𝓝[>] (t m))
      (𝓝 (impulsiveCauchyRight t a γ u m)) := by
  rcases le_or_gt u (t m) with hle | hlt
  · rw [impulsiveCauchyRight_of_le t a γ hle]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (impulsiveCauchy_of_lt t a γ (lt_of_le_of_lt hle hs)).symm
  · have hb : t m < min u (t (m + 1)) := lt_min hlt (ht.strictMono (by omega))
    have hlim : Tendsto
        (fun s ↦ impulseProd γ (m + 1) (impulseIndex t u) * Real.exp (-∫ r in s..u, a r))
        (𝓝[>] (t m))
        (𝓝 (impulseProd γ (m + 1) (impulseIndex t u) * Real.exp (-∫ r in t m..u, a r))) := by
      have hc : ContinuousAt
          (fun s ↦ impulseProd γ (m + 1) (impulseIndex t u) * Real.exp (-∫ r in s..u, a r))
          (t m) :=
        continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
          (continuousAt_integral_left ha u (t m)).neg)
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [impulsiveCauchyRight_eq_impulseProd_mul ht a γ hlt]
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb] with s hs
    have hsu : s ≤ u := le_of_lt (lt_of_lt_of_le hs.2 (min_le_left _ _))
    have hidx : impulseIndex t s = m :=
      impulseIndex_of_Ioc ht ⟨hs.1, le_of_lt (lt_of_lt_of_le hs.2 (min_le_right _ _))⟩
    rw [impulsiveCauchy_eq_impulseProd_mul ht a γ hsu, hidx]

/-- Forward impulse jump for `H_+(·, t_m)` across `t_k` when `m < k`:
`lim_{u → t_k⁺} H_+(u, t_m) = (1 + γ_k) H_+(t_k, t_m)`. -/
theorem tendsto_impulsiveCauchyRight_jump {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {a : ℝ → ℝ} (ha : Continuous a) (γ : ℤ → ℝ) {m k : ℤ} (hmk : m < k) :
    Tendsto (fun u ↦ impulsiveCauchyRight t a γ u m) (𝓝[>] (t k))
      (𝓝 ((1 + γ k) * impulsiveCauchyRight t a γ (t k) m)) := by
  have htk : t m < t k := ht.strictMono hmk
  have hlim : Tendsto
      (fun u ↦ impulseProd γ (m + 1) k * Real.exp (-∫ r in t m..u, a r))
      (𝓝[>] (t k))
      (𝓝 (impulseProd γ (m + 1) k * Real.exp (-∫ r in t m..t k, a r))) := by
    have hc : ContinuousAt
        (fun u ↦ impulseProd γ (m + 1) k * Real.exp (-∫ r in t m..u, a r)) (t k) :=
      continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
        (continuousAt_integral_right ha (t m) (t k)).neg)
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have heq_target : (1 + γ k) * impulsiveCauchyRight t a γ (t k) m =
      impulseProd γ (m + 1) k * Real.exp (-∫ r in t m..t k, a r) := by
    rw [impulsiveCauchyRight_eq_impulseProd_mul ht a γ htk, impulseIndex_t_eq ht k]
    have hsplit : impulseProd γ (m + 1) k = impulseProd γ (m + 1) (k - 1) * (1 + γ k) := by
      have h1 : m + 1 ≤ k - 1 + 1 := by omega
      have h2 : k - 1 + 1 = k := by omega
      have h := impulseProd_succ_right γ h1
      rwa [h2] at h
    rw [hsplit]
    ring
  rw [heq_target]
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (ht.strictMono (by omega : k < k + 1))] with u hu
  have hmu : t m < u := lt_trans htk hu.1
  have hidx : impulseIndex t u = k := impulseIndex_of_Ioc ht ⟨hu.1, hu.2.le⟩
  rw [impulsiveCauchyRight_eq_impulseProd_mul ht a γ hmu, hidx]

/-- Right limit of `H_+(u, t_k)` as `u → t_k⁺` equals `1`. -/
theorem tendsto_impulsiveCauchyRight_self {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {a : ℝ → ℝ} (ha : Continuous a) (γ : ℤ → ℝ) (k : ℤ) :
    Tendsto (fun u ↦ impulsiveCauchyRight t a γ u k) (𝓝[>] (t k)) (𝓝 1) := by
  have hlim : Tendsto (fun u ↦ Real.exp (-∫ r in t k..u, a r)) (𝓝[>] (t k))
      (𝓝 (Real.exp (-∫ r in t k..t k, a r))) := by
    have hc : ContinuousAt (fun u ↦ Real.exp (-∫ r in t k..u, a r)) (t k) :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_integral_right ha (t k) (t k)).neg
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (ht.strictMono (by omega : k < k + 1))] with u hu
  have hidx : impulseIndex t u = k := impulseIndex_of_Ioc ht ⟨hu.1, hu.2.le⟩
  rw [impulsiveCauchyRight_eq_impulseProd_mul ht a γ hu.1, hidx,
    impulseProd_of_lt γ (by omega), one_mul]

/-- Right limit of `H(u, t_k)` as `u → t_k⁺` equals `1 + γ_k`. -/
theorem tendsto_impulsiveCauchy_at_impulse_right {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {a : ℝ → ℝ} (ha : Continuous a) (γ : ℤ → ℝ) (k : ℤ) :
    Tendsto (fun u ↦ impulsiveCauchy t a γ u (t k)) (𝓝[>] (t k)) (𝓝 (1 + γ k)) := by
  have hlim := (tendsto_impulsiveCauchyRight_self ht ha γ k).const_mul (1 + γ k)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (impulsiveCauchy_at_impulse_left ht a γ hu).symm

/-- Differential equation `(d/du) H(u, s) = -a(u) H(u, s)` on `(t k, t (k + 1))` for `s < u`. -/
theorem hasDerivAt_impulsiveCauchy {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {a : ℝ → ℝ} (ha : Continuous a) (γ : ℤ → ℝ) {k : ℤ} {s u : ℝ}
    (hsu : s < u) (hu : u ∈ Ioo (t k) (t (k + 1))) :
    HasDerivAt (fun v ↦ impulsiveCauchy t a γ v s) (-a u * impulsiveCauchy t a γ u s) u := by
  set C : ℝ := impulseProd γ (impulseIndex t s + 1) k
  have hbase : HasDerivAt (fun v ↦ C * Real.exp (-∫ r in s..v, a r))
      (C * (Real.exp (-∫ r in s..u, a r) * (-a u))) u := by
    have hint := intervalIntegral.integral_hasDerivAt_right
      (ha.intervalIntegrable s u) (ha.stronglyMeasurableAtFilter volume (𝓝 u)) ha.continuousAt
    exact ((hint.neg).exp).const_mul C
  have heq_deriv : C * (Real.exp (-∫ r in s..u, a r) * (-a u)) =
      -a u * impulsiveCauchy t a γ u s := by
    have hidx : impulseIndex t u = k := impulseIndex_of_Ioc ht ⟨hu.1, hu.2.le⟩
    rw [impulsiveCauchy_eq_impulseProd_mul ht a γ hsu.le, hidx]
    dsimp only [C]
    ring
  rw [heq_deriv] at hbase
  refine hbase.congr_of_eventuallyEq ?_
  have hmem : Ioo (max s (t k)) (t (k + 1)) ∈ 𝓝 u :=
    isOpen_Ioo.mem_nhds ⟨max_lt hsu hu.1, hu.2⟩
  filter_upwards [hmem] with v hv
  have hsv : s < v := lt_of_le_of_lt (le_max_left _ _) hv.1
  have hkv : t k < v := lt_of_le_of_lt (le_max_right _ _) hv.1
  have hidx : impulseIndex t v = k := impulseIndex_of_Ioc ht ⟨hkv, hv.2.le⟩
  rw [impulsiveCauchy_eq_impulseProd_mul ht a γ hsv.le, hidx]

/-- Differential equation `(d/du) H_+(u, t_m) = -a(u) H_+(u, t_m)` on `(t k, t (k + 1))`
for `t_m < u`. -/
theorem hasDerivAt_impulsiveCauchyRight {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {a : ℝ → ℝ} (ha : Continuous a) (γ : ℤ → ℝ) {k m : ℤ} {u : ℝ}
    (hmu : t m < u) (hu : u ∈ Ioo (t k) (t (k + 1))) :
    HasDerivAt (fun v ↦ impulsiveCauchyRight t a γ v m)
      (-a u * impulsiveCauchyRight t a γ u m) u := by
  set C : ℝ := impulseProd γ (m + 1) k
  have hbase : HasDerivAt (fun v ↦ C * Real.exp (-∫ r in t m..v, a r))
      (C * (Real.exp (-∫ r in t m..u, a r) * (-a u))) u := by
    have hint := intervalIntegral.integral_hasDerivAt_right
      (ha.intervalIntegrable (t m) u) (ha.stronglyMeasurableAtFilter volume (𝓝 u))
      ha.continuousAt
    exact ((hint.neg).exp).const_mul C
  have heq_deriv : C * (Real.exp (-∫ r in t m..u, a r) * (-a u)) =
      -a u * impulsiveCauchyRight t a γ u m := by
    have hidx : impulseIndex t u = k := impulseIndex_of_Ioc ht ⟨hu.1, hu.2.le⟩
    rw [impulsiveCauchyRight_eq_impulseProd_mul ht a γ hmu, hidx]
    dsimp only [C]
    ring
  rw [heq_deriv] at hbase
  refine hbase.congr_of_eventuallyEq ?_
  have hmem : Ioo (max (t m) (t k)) (t (k + 1)) ∈ 𝓝 u :=
    isOpen_Ioo.mem_nhds ⟨max_lt hmu hu.1, hu.2⟩
  filter_upwards [hmem] with v hv
  have hmv : t m < v := lt_of_le_of_lt (le_max_left _ _) hv.1
  have hkv : t k < v := lt_of_le_of_lt (le_max_right _ _) hv.1
  have hidx : impulseIndex t v = k := impulseIndex_of_Ioc ht ⟨hkv, hv.2.le⟩
  rw [impulsiveCauchyRight_eq_impulseProd_mul ht a γ hmv, hidx]

end ImpulsiveCauchy

/-! ### Sandwich Bounds, Shift Perturbation, and Integral Comparison -/

section CauchyEstimates

private lemma integral_bounds_of_continuous {a : ℝ → ℝ} (ha : Continuous a)
    (ha_bdd : BddBelow (Set.range a) ∧ BddAbove (Set.range a)) {s u : ℝ} (hsu : s ≤ u) :
    sInf (Set.range a) * (u - s) ≤ (∫ r in s..u, a r) ∧
      (∫ r in s..u, a r) ≤ sSup (Set.range a) * (u - s) := by
  constructor
  · have h := intervalIntegral.integral_mono_on (μ := volume) hsu intervalIntegrable_const
      (ha.intervalIntegrable s u) (fun r _ ↦ csInf_le ha_bdd.1 ⟨r, rfl⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
    exact h
  · have h := intervalIntegral.integral_mono_on (μ := volume) hsu (ha.intervalIntegrable s u)
      intervalIntegrable_const (fun r _ ↦ le_csSup ha_bdd.2 ⟨r, rfl⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
    exact h

/-- **Exponential sandwich bound** for `H(u, s)` (`s ≤ u`):
`min(Γ_L, 1) exp(-a_M (u - s)) ≤ H(u, s) ≤ max(Γ_M, 1) exp(-a_L (u - s))`. -/
theorem impulsiveCauchy_sandwich {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {a : ℝ → ℝ} (ha : Continuous a) (ha_bdd : BddBelow (Set.range a) ∧ BddAbove (Set.range a))
    {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ) {s u : ℝ} (hsu : s ≤ u) :
    min (impulseProdInf γ) 1 * Real.exp (-sSup (Set.range a) * (u - s)) ≤
      impulsiveCauchy t a γ u s ∧
      impulsiveCauchy t a γ u s ≤
        max (impulseProdSup γ) 1 * Real.exp (-sInf (Set.range a) * (u - s)) := by
  rw [impulsiveCauchy_eq_impulseProd_mul ht a γ hsu]
  obtain ⟨hint_lo, hint_hi⟩ := integral_bounds_of_continuous ha ha_bdd hsu
  have hprod_lo := hγ.min_impulseProdInf_le (impulseIndex t s + 1) (impulseIndex t u)
  have hprod_hi := hγ.le_max_impulseProdSup (impulseIndex t s + 1) (impulseIndex t u)
  have hprod_nn : 0 ≤ impulseProd γ (impulseIndex t s + 1) (impulseIndex t u) :=
    impulseProd_nonneg (fun i ↦ le_of_lt (hγ.neg_one_lt i)) _ _
  have hA_nn : 0 ≤ max (impulseProdSup γ) 1 := le_trans zero_le_one (le_max_right _ _)
  have hexp_lo : Real.exp (-sSup (Set.range a) * (u - s)) ≤ Real.exp (-∫ r in s..u, a r) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_hi : Real.exp (-∫ r in s..u, a r) ≤ Real.exp (-sInf (Set.range a) * (u - s)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact ⟨mul_le_mul hprod_lo hexp_lo (Real.exp_nonneg _) hprod_nn,
    mul_le_mul hprod_hi hexp_hi (Real.exp_nonneg _) hA_nn⟩

/-- **Exponential sandwich bound** for `H_+(u, t_m)` (`t_m < u`):
`min(Γ_L, 1) exp(-a_M (u - t_m)) ≤ H_+(u, t_m) ≤ max(Γ_M, 1) exp(-a_L (u - t_m))`. -/
theorem impulsiveCauchyRight_sandwich {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {a : ℝ → ℝ} (ha : Continuous a) (ha_bdd : BddBelow (Set.range a) ∧ BddAbove (Set.range a))
    {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ) {m : ℤ} {u : ℝ} (hmu : t m < u) :
    min (impulseProdInf γ) 1 * Real.exp (-sSup (Set.range a) * (u - t m)) ≤
      impulsiveCauchyRight t a γ u m ∧
      impulsiveCauchyRight t a γ u m ≤
        max (impulseProdSup γ) 1 * Real.exp (-sInf (Set.range a) * (u - t m)) := by
  rw [impulsiveCauchyRight_eq_impulseProd_mul ht a γ hmu]
  obtain ⟨hint_lo, hint_hi⟩ := integral_bounds_of_continuous ha ha_bdd hmu.le
  have hprod_lo := hγ.min_impulseProdInf_le (m + 1) (impulseIndex t u)
  have hprod_hi := hγ.le_max_impulseProdSup (m + 1) (impulseIndex t u)
  have hprod_nn : 0 ≤ impulseProd γ (m + 1) (impulseIndex t u) :=
    impulseProd_nonneg (fun i ↦ le_of_lt (hγ.neg_one_lt i)) _ _
  have hA_nn : 0 ≤ max (impulseProdSup γ) 1 := le_trans zero_le_one (le_max_right _ _)
  have hexp_lo : Real.exp (-sSup (Set.range a) * (u - t m)) ≤ Real.exp (-∫ r in t m..u, a r) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_hi : Real.exp (-∫ r in t m..u, a r) ≤ Real.exp (-sInf (Set.range a) * (u - t m)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact ⟨mul_le_mul hprod_lo hexp_lo (Real.exp_nonneg _) hprod_nn,
    mul_le_mul hprod_hi hexp_hi (Real.exp_nonneg _) hA_nn⟩

private lemma mul_exp_neg_le_one (x : ℝ) :
    x * Real.exp (-x) ≤ 1 := by
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc
    x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = Real.exp (x + -x) := (Real.exp_add x (-x)).symm
    _ = 1 := by simp

private lemma sub_mul_exp_neg_le {α : ℝ} (hα : 0 < α) (d : ℝ) :
    d * Real.exp (-α * d) ≤ (2 / α) * Real.exp (-(1 / 2) * α * d) := by
  set x : ℝ := (1 / 2) * α * d
  have hd_eq : d = (2 / α) * x := by
    dsimp only [x]
    field_simp [hα.ne']
  have hexp_eq : Real.exp (-α * d) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [x]
    ring
  calc
    d * Real.exp (-α * d) = ((2 / α) * x) * (Real.exp (-x) * Real.exp (-x)) := by
      rw [hexp_eq]
      conv_lhs => rw [hd_eq]
    _ = ((2 / α) * (x * Real.exp (-x))) * Real.exp (-x) := by simp only [mul_assoc]
    _ ≤ ((2 / α) * 1) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_exp_neg_le_one x) (by positivity))
        (Real.exp_nonneg _)
    _ = (2 / α) * Real.exp (-(1 / 2) * α * d) := by
      dsimp only [x]
      ring_nf

private lemma impulseIndex_shift_eq {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {ε ε₁ ω v : ℝ} {p : ℤ} (hε : ε₁ < ε)
    (ht_shift : ∀ k : ℤ, |(t (k + p) - t k) - ω| < ε₁)
    (hv_sep : ∀ k : ℤ, ε < |v - t k|) :
    impulseIndex t (v + ω) = impulseIndex t v + p := by
  have hε_pos : 0 < ε := lt_of_le_of_lt (abs_nonneg _) (lt_trans (ht_shift 0) hε)
  set m : ℤ := impulseIndex t v
  have hm_spec : t m < v ∧ v ≤ t (m + 1) := impulseIndex_spec ht v
  have hv_ne : v ≠ t (m + 1) := by
    intro heq
    have hsep := hv_sep (m + 1)
    rw [heq, sub_self, abs_zero] at hsep
    linarith
  have hv_ioo : t ((m + 1) - 1) < v ∧ v < t (m + 1) := by
    have : m + 1 - 1 = m := by omega
    rw [this]
    exact ⟨hm_spec.1, lt_of_le_of_ne hm_spec.2 hv_ne⟩
  have hsh := shift_mem_Ioo_impulse hε (ht_shift (m + 1)) (ht_shift (m + 1 - 1)) hv_sep hv_ioo
  have hidx1 : (m + 1) + p - 1 = m + p := by omega
  have hidx2 : (m + 1) + p = m + p + 1 := by omega
  rw [hidx1, hidx2] at hsh
  exact impulseIndex_of_Ioc ht ⟨hsh.1, hsh.2.le⟩

/-- **Almost-periodicity shift estimate** for the impulsive Cauchy matrix `H(u, s)`: when `(ω, p)`
is an `(ε, ε₁)`-almost period of `(a, γ, t)` with `ε₁ < ε` and `s ≤ u` stay at distance `> ε`
from all impulse points, `|H(u + ω, s + ω) - H(u, s)| ≤ ε * M * exp(-(1/2) a_L (u - s))`. -/
theorem impulsiveCauchy_shift_sub_le {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {a : ℝ → ℝ} (ha : Continuous a) (ha_bdd : BddBelow (Set.range a))
    (ha_pos : 0 < sInf (Set.range a))
    {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ)
    {ε ε₁ ω : ℝ} {p : ℤ} (hε : ε₁ < ε)
    (ha_shift : ∀ r : ℝ, |a (r + ω) - a r| ≤ ε)
    (hγ_shift : ∀ k : ℤ, |γ (k + p) - γ k| ≤ ε)
    (ht_shift : ∀ k : ℤ, |(t (k + p) - t k) - ω| < ε₁)
    {s u : ℝ} (hsu : s ≤ u)
    (hu_sep : ∀ k : ℤ, ε < |u - t k|)
    (hs_sep : ∀ k : ℤ, ε < |s - t k|) :
    |impulsiveCauchy t a γ (u + ω) (s + ω) - impulsiveCauchy t a γ u s| ≤
      ε * max (2 / sInf (Set.range a))
        (impulseProdSup γ * (2 / sInf (Set.range a) +
          (1 / (1 + sInf (Set.range γ))) * (1 + 2 / (sInf (Set.range a) * impulseGapInf t)))) *
        Real.exp (-(1 / 2) * sInf (Set.range a) * (u - s)) := by
  have hε_pos : 0 < ε := lt_of_le_of_lt (abs_nonneg _) (lt_trans (ht_shift 0) hε)
  set a_L : ℝ := sInf (Set.range a)
  set γ_L : ℝ := sInf (Set.range γ)
  set Γ_M : ℝ := impulseProdSup γ
  set η : ℝ := impulseGapInf t
  set M : ℝ := max (2 / a_L)
    (Γ_M * (2 / a_L + (1 / (1 + γ_L)) * (1 + 2 / (a_L * η))))
  have hη : 0 < η := impulseGapInf_pos ht
  have hΓ_M : 0 < Γ_M := hγ.impulseProdSup_pos
  have h1γ_L : 0 < 1 + γ_L := hγ.one_add_sInf_pos
  have hd : 0 ≤ u - s := sub_nonneg.mpr hsu
  have his_shift : impulseIndex t (s + ω) = impulseIndex t s + p :=
    impulseIndex_shift_eq ht hε ht_shift hs_sep
  have hiu_shift : impulseIndex t (u + ω) = impulseIndex t u + p :=
    impulseIndex_shift_eq ht hε ht_shift hu_sep
  set I₁ : ℝ := ∫ r in (s + ω)..(u + ω), a r
  set I₂ : ℝ := ∫ r in s..u, a r
  have hI₁_eq : I₁ = ∫ r in s..u, a (r + ω) := by
    have h := intervalIntegral.integral_comp_add_right a ω (a := s) (b := u)
    simp [I₁, add_comm]
  have hI_diff : |I₁ - I₂| ≤ ε * (u - s) := by
    dsimp only [I₂]
    rw [hI₁_eq, ← intervalIntegral.integral_sub
      (f := fun r ↦ a (r + ω)) (g := a)
      ((ha.comp (continuous_id.add continuous_const)).intervalIntegrable s u)
      (ha.intervalIntegrable s u)]
    have hcont_abs : Continuous (fun r : ℝ ↦ |a (r + ω) - a r|) :=
      ((ha.comp (continuous_id.add continuous_const)).sub ha).abs
    calc
      |∫ r in s..u, (a (r + ω) - a r)| ≤ ∫ r in s..u, |a (r + ω) - a r| :=
        intervalIntegral.abs_integral_le_integral_abs hsu
      _ ≤ ∫ _r in s..u, ε :=
        intervalIntegral.integral_mono_on (μ := volume) hsu (hcont_abs.intervalIntegrable s u)
          intervalIntegrable_const (fun r _ ↦ ha_shift r)
      _ = ε * (u - s) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hI₁_ge : a_L * (u - s) ≤ I₁ := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (a := s + ω) (b := u + ω)
      (by linarith) intervalIntegrable_const (ha.intervalIntegrable (s + ω) (u + ω))
      (fun r _ ↦ csInf_le ha_bdd ⟨r, rfl⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    have hsub : (u + ω) - (s + ω) = u - s := by ring
    rw [hsub, mul_comm] at h
    exact h
  have hI₂_ge : a_L * (u - s) ≤ I₂ := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hsu intervalIntegrable_const
      (ha.intervalIntegrable s u) (fun r _ ↦ csInf_le ha_bdd ⟨r, rfl⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
    exact h
  have hexp_diff :
      |Real.exp (-I₁) - Real.exp (-I₂)| ≤
        ε * (2 / a_L) * Real.exp (-(1 / 2) * a_L * (u - s)) := by
    have hlog_eq : Real.log (Real.exp (-a_L * (u - s))) = -a_L * (u - s) := Real.log_exp _
    have h1 : -I₁ ≤ Real.log (Real.exp (-a_L * (u - s))) := by rw [hlog_eq]; linarith
    have h2 : -I₂ ≤ Real.log (Real.exp (-a_L * (u - s))) := by rw [hlog_eq]; linarith
    have hmvt := abs_exp_sub_exp_le_of_le (Real.exp_pos _) h1 h2
    have hsub : |(-I₁) - (-I₂)| = |I₁ - I₂| := by
      rw [show (-I₁) - (-I₂) = -(I₁ - I₂) by ring, abs_neg]
    rw [hsub] at hmvt
    calc
      |Real.exp (-I₁) - Real.exp (-I₂)|
          ≤ Real.exp (-a_L * (u - s)) * |I₁ - I₂| := hmvt
      _ ≤ Real.exp (-a_L * (u - s)) * (ε * (u - s)) :=
        mul_le_mul_of_nonneg_left hI_diff (Real.exp_nonneg _)
      _ = ε * ((u - s) * Real.exp (-a_L * (u - s))) := by ring
      _ ≤ ε * ((2 / a_L) * Real.exp (-(1 / 2) * a_L * (u - s))) :=
        mul_le_mul_of_nonneg_left (sub_mul_exp_neg_le ha_pos (u - s)) hε_pos.le
      _ = ε * (2 / a_L) * Real.exp (-(1 / 2) * a_L * (u - s)) := by ring
  set n : ℤ := impulseIndex t s
  set k : ℤ := impulseIndex t u
  have hnk : n ≤ k := impulseIndex_mono ht hsu
  rw [impulsiveCauchy_eq_impulseProd_mul ht a γ (by linarith : s + ω ≤ u + ω),
    impulsiveCauchy_eq_impulseProd_mul ht a γ hsu, his_shift, hiu_shift]
  rcases eq_or_lt_of_le hnk with heq | hlt
  · rw [heq, impulseProd_of_lt γ (by omega), impulseProd_of_lt γ (by omega), one_mul, one_mul]
    calc
      |Real.exp (-I₁) - Real.exp (-I₂)|
          ≤ ε * (2 / a_L) * Real.exp (-(1 / 2) * a_L * (u - s)) := hexp_diff
      _ ≤ ε * M * Real.exp (-(1 / 2) * a_L * (u - s)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hε_pos.le) (Real.exp_nonneg _)
  · have hn1_le_k : n + 1 ≤ k := by omega
    have hidx1 : n + p + 1 = (n + 1) + p := by omega
    rw [hidx1]
    set Γ₁ : ℝ := impulseProd γ ((n + 1) + p) (k + p)
    set Γ₂ : ℝ := impulseProd γ (n + 1) k
    have hΓ₁_nn : 0 ≤ Γ₁ := impulseProd_nonneg (fun i ↦ le_of_lt (hγ.neg_one_lt i)) _ _
    have hΓ₁_le : Γ₁ ≤ Γ_M := hγ.le_impulseProdSup (by omega)
    have hΓ_diff : |Γ₁ - Γ₂| ≤ (Γ_M / (1 + γ_L)) * ((k - n : ℤ) : ℝ) * ε := by
      have h := impulseProd_shift_sub_le hγ hγ_shift hn1_le_k
      have hk_cast : ((k - (n + 1) + 1 : ℤ) : ℝ) = ((k - n : ℤ) : ℝ) := by
        congr 1
        omega
      rwa [hk_cast] at h
    have hkn_bound : ((k - n : ℤ) : ℝ) * Real.exp (-I₂) ≤
        (1 + 2 / (a_L * η)) * Real.exp (-(1 / 2) * a_L * (u - s)) := by
      have hgap := mul_impulseGapInf_le_sub ht hn1_le_k
      have ht_le : t k - t (n + 1) ≤ u - s := by
        linarith [(t_impulseIndex_lt ht u), (le_t_impulseIndex_succ ht s)]
      have hkn_le : ((k - n : ℤ) : ℝ) ≤ 1 + (u - s) / η := by
        have hcast : ((k - n : ℤ) : ℝ) = ((k : ℝ) - ((n + 1 : ℤ) : ℝ)) + 1 := by
          push_cast
          ring
        rw [hcast]
        have hdiv : (k : ℝ) - ((n + 1 : ℤ) : ℝ) ≤ (u - s) / η :=
          (le_div_iff₀ hη).mpr (le_trans hgap ht_le)
        linarith
      have hexp_I₂ : Real.exp (-I₂) ≤ Real.exp (-a_L * (u - s)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp_half : Real.exp (-a_L * (u - s)) ≤ Real.exp (-(1 / 2) * a_L * (u - s)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hkn_nn : (0 : ℝ) ≤ ((k - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k - n)
      calc
        ((k - n : ℤ) : ℝ) * Real.exp (-I₂)
            ≤ (1 + (u - s) / η) * Real.exp (-a_L * (u - s)) :=
          mul_le_mul hkn_le hexp_I₂ (Real.exp_nonneg _) (by positivity)
        _ = Real.exp (-a_L * (u - s)) + ((u - s) * Real.exp (-a_L * (u - s))) / η := by ring
        _ ≤ Real.exp (-(1 / 2) * a_L * (u - s)) +
              ((2 / a_L) * Real.exp (-(1 / 2) * a_L * (u - s))) / η :=
          add_le_add hexp_half
            (div_le_div_of_nonneg_right (sub_mul_exp_neg_le ha_pos (u - s)) hη.le)
        _ = (1 + 2 / (a_L * η)) * Real.exp (-(1 / 2) * a_L * (u - s)) := by ring
    have hsplit_eq : Γ₁ * Real.exp (-I₁) - Γ₂ * Real.exp (-I₂) =
        Γ₁ * (Real.exp (-I₁) - Real.exp (-I₂)) + (Γ₁ - Γ₂) * Real.exp (-I₂) := by ring
    rw [hsplit_eq]
    calc
      |Γ₁ * (Real.exp (-I₁) - Real.exp (-I₂)) + (Γ₁ - Γ₂) * Real.exp (-I₂)|
          ≤ |Γ₁ * (Real.exp (-I₁) - Real.exp (-I₂))| + |(Γ₁ - Γ₂) * Real.exp (-I₂)| :=
        abs_add_le _ _
      _ = Γ₁ * |Real.exp (-I₁) - Real.exp (-I₂)| + |Γ₁ - Γ₂| * Real.exp (-I₂) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hΓ₁_nn, abs_of_pos (Real.exp_pos _)]
      _ ≤ Γ_M * (ε * (2 / a_L) * Real.exp (-(1 / 2) * a_L * (u - s))) +
            ((Γ_M / (1 + γ_L)) * ((k - n : ℤ) : ℝ) * ε) * Real.exp (-I₂) :=
        add_le_add
          (mul_le_mul hΓ₁_le hexp_diff (abs_nonneg _) hΓ_M.le)
          (mul_le_mul_of_nonneg_right hΓ_diff (Real.exp_nonneg _))
      _ = ε * (Γ_M * (2 / a_L)) * Real.exp (-(1 / 2) * a_L * (u - s)) +
            ε * (Γ_M / (1 + γ_L)) * (((k - n : ℤ) : ℝ) * Real.exp (-I₂)) := by ring
      _ ≤ ε * (Γ_M * (2 / a_L)) * Real.exp (-(1 / 2) * a_L * (u - s)) +
            ε * (Γ_M / (1 + γ_L)) *
              ((1 + 2 / (a_L * η)) * Real.exp (-(1 / 2) * a_L * (u - s))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hkn_bound (by positivity))
      _ = ε * (Γ_M * (2 / a_L + (1 / (1 + γ_L)) * (1 + 2 / (a_L * η)))) *
            Real.exp (-(1 / 2) * a_L * (u - s)) := by ring
      _ ≤ ε * M * Real.exp (-(1 / 2) * a_L * (u - s)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hε_pos.le) (Real.exp_nonneg _)

/-- Summability of the right-limit impulsive Cauchy kernel `m ↦ H_+(u, t_m)` over `ℤ`. -/
theorem summable_impulsiveCauchyRight {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {a : ℝ → ℝ} (ha : Continuous a) (ha_bdd : BddBelow (Set.range a) ∧ BddAbove (Set.range a))
    (ha_pos : 0 < sInf (Set.range a))
    {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ) (u : ℝ) :
    Summable fun m : ℤ ↦ impulsiveCauchyRight t a γ u m := by
  set A : ℝ := max (impulseProdSup γ) 1
  have hA : 0 ≤ A := le_trans zero_le_one (le_max_right _ _)
  have hdom : Summable fun m : ℤ ↦
      A * (if t m < u then Real.exp (-sInf (Set.range a) * (u - t m)) else 0) :=
    (summable_exp_neg_impulse ht ha_pos u).mul_left A
  refine Summable.of_nonneg_of_le
    (fun m ↦ impulsiveCauchyRight_nonneg t a (fun i ↦ le_of_lt (hγ.neg_one_lt i)) u m)
    (fun m ↦ ?_) hdom
  by_cases hmu : t m < u
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hmu).elim]
    exact (impulsiveCauchyRight_sandwich ht ha ha_bdd hγ hmu).2
  · rw [impulsiveCauchyRight_of_le t a γ (not_lt.mp hmu),
      ite_eq_right_iff.mpr fun h ↦ (hmu h).elim, mul_zero]

/-- Integrability of `s ↦ H(u, s)` on `(-∞, u]`. -/
theorem integrableOn_impulsiveCauchy_Iic {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    {a : ℝ → ℝ} (ha : Continuous a) (ha_bdd : BddBelow (Set.range a) ∧ BddAbove (Set.range a))
    (ha_pos : 0 < sInf (Set.range a))
    {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ) (u : ℝ) :
    IntegrableOn (fun s ↦ impulsiveCauchy t a γ u s) (Set.Iic u) := by
  set A : ℝ := max (impulseProdSup γ) 1
  have hA : 0 ≤ A := le_trans zero_le_one (le_max_right _ _)
  have hint_exp : IntegrableOn (fun s ↦ A * Real.exp (-sInf (Set.range a) * (u - s)))
      (Set.Iic u) := by
    have hbase : IntegrableOn
        (fun s ↦ (A * Real.exp (-sInf (Set.range a) * u)) * Real.exp (sInf (Set.range a) * s))
        (Set.Iic u) :=
      (integrableOn_exp_mul_Iic ha_pos u).const_mul (A * Real.exp (-sInf (Set.range a) * u))
    refine hbase.congr_fun (fun s _ ↦ ?_) measurableSet_Iic
    dsimp only
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hmeas : AEStronglyMeasurable (fun s ↦ impulsiveCauchy t a γ u s)
      (volume.restrict (Set.Iic u)) := by
    have hunion : Set.Iic u = ⋃ m : ℤ, (Set.Ioc (t m) (t (m + 1)) ∩ Set.Iic u) := by
      ext s
      simp only [Set.mem_Iic, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioc]
      exact ⟨fun hsu ↦ ⟨impulseIndex t s, impulseIndex_spec ht s, hsu⟩, fun ⟨_, _, hsu⟩ ↦ hsu⟩
    rw [hunion, aestronglyMeasurable_iUnion_iff]
    intro m
    have hcont : ContinuousOn (fun s ↦ impulsiveCauchy t a γ u s)
        (Set.Ioc (t m) (t (m + 1)) ∩ Set.Iic u) := by
      have hc : Continuous
          (fun s ↦ impulseProd γ (m + 1) (impulseIndex t u) * Real.exp (-∫ r in s..u, a r)) :=
        continuous_const.mul (Real.continuous_exp.comp
          (continuous_iff_continuousAt.mpr fun s ↦ continuousAt_integral_left ha u s).neg)
      refine hc.continuousOn.congr fun s hs ↦ ?_
      rw [impulsiveCauchy_eq_impulseProd_mul ht a γ hs.2, impulseIndex_of_Ioc ht hs.1]
    exact hcont.aestronglyMeasurable (measurableSet_Ioc.inter measurableSet_Iic)
  refine hint_exp.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
  rw [Real.norm_of_nonneg (impulsiveCauchy_nonneg t a (fun i ↦ le_of_lt (hγ.neg_one_lt i)) u s)]
  exact (impulsiveCauchy_sandwich ht ha ha_bdd hγ hs).2

private lemma integral_exp_mul_sub_eq {α c b : ℝ} (hα : α ≠ 0) :
    (∫ s in c..b, Real.exp (α * (s - c))) = (Real.exp (α * (b - c)) - 1) / α := by
  have hderiv : ∀ x ∈ Set.uIcc c b,
      HasDerivAt (fun s ↦ Real.exp (α * (s - c)) / α) (Real.exp (α * (x - c))) x := by
    intro x _
    have hlin : HasDerivAt (fun s : ℝ ↦ α * (s - c)) α x := by
      simpa using ((hasDerivAt_id x).sub_const c).const_mul α
    have hexp : HasDerivAt (fun s ↦ Real.exp (α * (s - c))) (Real.exp (α * (x - c)) * α) x :=
      hlin.exp
    have hdiv := hexp.div_const α
    rwa [mul_div_cancel_right₀ _ hα] at hdiv
  have hint_exp : IntervalIntegrable (fun s ↦ Real.exp (α * (s - c))) volume c b :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable c b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp]
  simp [sub_div]

/-- **Integral-to-impulse comparison bound**:
`∫ s in Iic u, H(u, s) ≤ ((exp(a_M ηBar) - 1) / a_M) * ∑'_{t_m < u} H_+(u, t_m)`. -/
theorem integral_impulsiveCauchy_le_tsum_right {t : ℤ → ℝ} (ht : IsImpulsiveTimeSeq t)
    (ht_bdd : BddAbove (Set.range fun k : ℤ ↦ t (k + 1) - t k))
    {a : ℝ → ℝ} (ha : Continuous a) (ha_bdd : BddBelow (Set.range a) ∧ BddAbove (Set.range a))
    (ha_pos : 0 < sInf (Set.range a))
    {γ : ℤ → ℝ} (hγ : IsBoundedImpulseProd γ) (u : ℝ) :
    (∫ s in Set.Iic u, impulsiveCauchy t a γ u s) ≤
      ((Real.exp (sSup (Set.range a) * impulseGapSup t) - 1) / sSup (Set.range a)) *
        ∑' m : {m : ℤ // t m < u}, impulsiveCauchyRight t a γ u m.1 := by
  set a_M : ℝ := sSup (Set.range a)
  set ηBar : ℝ := impulseGapSup t
  have ha_le : sInf (Set.range a) ≤ a_M := csInf_le ha_bdd.1 ⟨0, rfl⟩ |>.trans
    (le_csSup ha_bdd.2 ⟨0, rfl⟩)
  have ha_M : 0 < a_M := lt_of_lt_of_le ha_pos ha_le
  have hη_le : impulseGapInf t ≤ ηBar :=
    (impulseGapInf_le ht 0).trans (le_impulseGapSup ht_bdd 0)
  have hηBar : 0 < ηBar := lt_of_lt_of_le (impulseGapInf_pos ht) hη_le
  set C : ℝ := (Real.exp (a_M * ηBar) - 1) / a_M
  have hC_nn : 0 ≤ C := by
    have hexp : 1 ≤ Real.exp (a_M * ηBar) := Real.one_le_exp (by positivity)
    exact div_nonneg (sub_nonneg.mpr hexp) ha_M.le
  set S : ℤ → Set ℝ := fun m ↦ Set.Ioc (t m) (min u (t (m + 1)))
  have hS_meas : ∀ m : ℤ, MeasurableSet (S m) := fun _ ↦ measurableSet_Ioc
  have hS_disj : Pairwise fun m₁ m₂ ↦ Disjoint (S m₁) (S m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro s hs₁ hs₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : t (m₁ + 1) ≤ t m₂ := ht.strictMono.monotone (by omega)
      linarith [hs₁.2, min_le_right u (t (m₁ + 1)), hs₂.1]
    · have : t (m₂ + 1) ≤ t m₁ := ht.strictMono.monotone (by omega)
      linarith [hs₂.2, min_le_right u (t (m₂ + 1)), hs₁.1]
  have hS_union : (⋃ m : ℤ, S m) = Set.Iic u := by
    ext s
    simp only [S, Set.mem_iUnion, Set.mem_Ioc, Set.mem_Iic]
    constructor
    · rintro ⟨m, _, hsu⟩
      exact le_trans hsu (min_le_left _ _)
    · intro hsu
      exact ⟨impulseIndex t s, t_impulseIndex_lt ht s,
        le_min hsu (le_t_impulseIndex_succ ht s)⟩
  have hint_on := integrableOn_impulsiveCauchy_Iic ht ha ha_bdd ha_pos hγ u
  rw [← hS_union] at hint_on ⊢
  rw [MeasureTheory.integral_iUnion hS_meas hS_disj hint_on]
  have hterm : ∀ m : ℤ,
      (∫ s in S m, impulsiveCauchy t a γ u s) ≤ C * impulsiveCauchyRight t a γ u m := by
    intro m
    by_cases hmu : t m < u
    · set b : ℝ := min u (t (m + 1))
      have hmb : t m < b := lt_min hmu (ht.strictMono (by omega))
      have hbu : b ≤ u := min_le_left _ _
      have hb_gap : b - t m ≤ ηBar :=
        le_trans (sub_le_sub_right (min_le_right _ _) (t m)) (le_impulseGapSup ht_bdd m)
      have h_eq_on : ∀ s ∈ Set.Ioc (t m) b,
          impulsiveCauchy t a γ u s =
            impulsiveCauchyRight t a γ u m * Real.exp (∫ r in t m..s, a r) := by
        intro s hs
        have hsu : s ≤ u := le_trans hs.2 hbu
        have hidx : impulseIndex t s = m :=
          impulseIndex_of_Ioc ht ⟨hs.1, le_trans hs.2 (min_le_right _ _)⟩
        rw [impulsiveCauchy_eq_impulseProd_mul ht a γ hsu, hidx,
          impulsiveCauchyRight_eq_impulseProd_mul ht a γ hmu]
        have hadj : (∫ r in t m..s, a r) + (∫ r in s..u, a r) = ∫ r in t m..u, a r :=
          intervalIntegral.integral_add_adjacent_intervals
            (ha.intervalIntegrable (t m) s) (ha.intervalIntegrable s u)
        have hexp : Real.exp (-∫ r in s..u, a r) =
            Real.exp (-∫ r in t m..u, a r) * Real.exp (∫ r in t m..s, a r) := by
          rw [← Real.exp_add]
          congr 1
          linarith
        rw [hexp]
        ring
      have h_le_on : ∀ s ∈ Set.Ioc (t m) b,
          impulsiveCauchy t a γ u s ≤
            impulsiveCauchyRight t a γ u m * Real.exp (a_M * (s - t m)) := by
        intro s hs
        rw [h_eq_on s hs]
        have hHr_nn := impulsiveCauchyRight_nonneg t a (fun i ↦ le_of_lt (hγ.neg_one_lt i)) u m
        have hint_le : (∫ r in t m..s, a r) ≤ a_M * (s - t m) :=
          (integral_bounds_of_continuous ha ha_bdd hs.1.le).2
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) hHr_nn
      have hcont_rhs : Continuous
          (fun s ↦ impulsiveCauchyRight t a γ u m * Real.exp (a_M * (s - t m))) :=
        continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))
      have hcont_lhs : Continuous
          (fun s ↦ impulsiveCauchyRight t a γ u m * Real.exp (∫ r in t m..s, a r)) :=
        continuous_const.mul (Real.continuous_exp.comp
          (continuous_iff_continuousAt.mpr fun s ↦ continuousAt_integral_right ha (t m) s))
      have hInt_eq : (∫ s in Set.Ioc (t m) b, impulsiveCauchy t a γ u s) =
          ∫ s in (t m)..b, impulsiveCauchyRight t a γ u m * Real.exp (∫ r in t m..s, a r) := by
        rw [← intervalIntegral.integral_of_le hmb.le]
        exact intervalIntegral.integral_congr_ae
          (Filter.Eventually.of_forall fun s hs ↦ h_eq_on s (Set.uIoc_of_le hmb.le ▸ hs))
      calc
        (∫ s in S m, impulsiveCauchy t a γ u s)
            = ∫ s in (t m)..b,
                impulsiveCauchyRight t a γ u m * Real.exp (∫ r in t m..s, a r) := hInt_eq
        _ ≤ ∫ s in (t m)..b,
              impulsiveCauchyRight t a γ u m * Real.exp (a_M * (s - t m)) :=
          intervalIntegral.integral_mono_on hmb.le
            (hcont_lhs.intervalIntegrable (t m) b) (hcont_rhs.intervalIntegrable (t m) b)
            (fun s hs ↦ by
              rcases eq_or_lt_of_le hs.1 with rfl | hlt
              · simp
              · exact le_of_eq_of_le (h_eq_on s ⟨hlt, hs.2⟩).symm (h_le_on s ⟨hlt, hs.2⟩))
        _ = impulsiveCauchyRight t a γ u m * ∫ s in (t m)..b, Real.exp (a_M * (s - t m)) :=
          intervalIntegral.integral_const_mul _ _
        _ = impulsiveCauchyRight t a γ u m * ((Real.exp (a_M * (b - t m)) - 1) / a_M) := by
          rw [integral_exp_mul_sub_eq ha_M.ne']
        _ ≤ impulsiveCauchyRight t a γ u m * C :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right
              (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb_gap ha_M.le)) 1)
              ha_M.le)
            (impulsiveCauchyRight_nonneg t a (fun i ↦ le_of_lt (hγ.neg_one_lt i)) u m)
        _ = C * impulsiveCauchyRight t a γ u m := mul_comm _ _
    · have hle : u ≤ t m := not_lt.mp hmu
      have hempty : S m = ∅ := Set.Ioc_eq_empty (not_lt.mpr (le_trans (min_le_left _ _) hle))
      simp [hempty, impulsiveCauchyRight_of_le t a γ hle]
  have hsum_rhs := summable_impulsiveCauchyRight ht ha ha_bdd ha_pos hγ u
  have hsum_lhs : Summable fun m : ℤ ↦ ∫ s in S m, impulsiveCauchy t a γ u s :=
    Summable.of_nonneg_of_le
      (fun m ↦ MeasureTheory.setIntegral_nonneg (hS_meas m) fun s _ ↦
        impulsiveCauchy_nonneg t a (fun i ↦ le_of_lt (hγ.neg_one_lt i)) u s)
      hterm (hsum_rhs.mul_left C)
  have htsum_sub : (∑' m : {m : ℤ // t m < u}, impulsiveCauchyRight t a γ u m.1) =
      ∑' m : ℤ, impulsiveCauchyRight t a γ u m := by
    refine (tsum_subtype {m : ℤ | t m < u} (fun m ↦ impulsiveCauchyRight t a γ u m)).trans ?_
    congr 1
    ext m
    by_cases hmu : t m < u
    · simp [Set.indicator, hmu]
    · simp [Set.indicator, hmu, impulsiveCauchyRight_of_le t a γ (not_lt.mp hmu)]
  rw [htsum_sub, ← tsum_mul_left]
  exact hsum_lhs.tsum_le_tsum hterm (hsum_rhs.mul_left C)

end CauchyEstimates

/-! ### Concrete Alternating-Impulse Witness -/

section Witnesses

/-- Alternating jump coefficient sequence `γ (2m) = -1 / 2`, `γ (2m + 1) = 1`. -/
@[expose] noncomputable def altGammaSeq (k : ℤ) : ℝ :=
  if Even k then -(1 / 2 : ℝ) else 1

/-- Definitional unfolding of `ODE.altGammaSeq`. -/
theorem altGammaSeq_def (k : ℤ) :
    altGammaSeq k = if Even k then -(1 / 2 : ℝ) else 1 :=
  rfl

@[simp] theorem altGammaSeq_two_mul (m : ℤ) :
    altGammaSeq (2 * m) = -(1 / 2 : ℝ) := by
  have hev : Even (2 * m) := ⟨m, by ring⟩
  rw [altGammaSeq_def, ite_eq_left_iff.mpr fun h ↦ (h hev).elim]

@[simp] theorem altGammaSeq_two_mul_add_one (m : ℤ) :
    altGammaSeq (2 * m + 1) = 1 := by
  have hodd : ¬ Even (2 * m + 1) := by
    rw [Int.even_add]
    have hev : Even (2 * m) := ⟨m, by ring⟩
    have hn1 : ¬ Even (1 : ℤ) := by decide
    simp [hev, hn1]
  rw [altGammaSeq_def, ite_eq_right_iff.mpr fun h ↦ (hodd h).elim]

private lemma altGammaSeq_add_even {k q : ℤ} (hq : Even q) :
    altGammaSeq (k + q) = altGammaSeq k := by
  have hev : Even (k + q) ↔ Even k := by
    rw [Int.even_add]
    simp [hq]
  simp only [altGammaSeq_def, hev]

/-- `ODE.altGammaSeq` is an almost-periodic sequence (with period `2`). -/
theorem isAlmostPeriodicSeq_altGammaSeq :
    IsAlmostPeriodicSeq altGammaSeq := by
  intro ε hε
  refine ⟨2, by decide, fun a ↦ ?_⟩
  by_cases ha : Even a
  · refine ⟨a, ⟨le_rfl, by omega⟩, fun k ↦ ?_⟩
    rw [altGammaSeq_add_even ha, sub_self, norm_zero]
    exact le_of_lt hε
  · have ha1 : Even (a + 1) := by rw [Int.even_add]; simp [ha]
    refine ⟨a + 1, ⟨by omega, by omega⟩, fun k ↦ ?_⟩
    rw [altGammaSeq_add_even ha1, sub_self, norm_zero]
    exact le_of_lt hε

private lemma one_add_altGammaSeq_mul_succ (i : ℤ) :
    (1 + altGammaSeq i) * (1 + altGammaSeq (i + 1)) = 1 := by
  by_cases hi : Even i
  · have hi1 : ¬ Even (i + 1) := by rw [Int.even_add]; simp [hi]
    rw [altGammaSeq_def, altGammaSeq_def,
      ite_eq_left_iff.mpr fun h ↦ (h hi).elim,
      ite_eq_right_iff.mpr fun h ↦ (hi1 h).elim]
    norm_num
  · have hi1 : Even (i + 1) := by rw [Int.even_add]; simp [hi]
    rw [altGammaSeq_def, altGammaSeq_def,
      ite_eq_right_iff.mpr fun h ↦ (hi h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hi1).elim]
    norm_num

private lemma impulseProd_altGammaSeq_cases {q p : ℤ} (hqp : q ≤ p) :
    impulseProd altGammaSeq q p = 1 / 2 ∨
      impulseProd altGammaSeq q p = 1 ∨
      impulseProd altGammaSeq q p = 2 := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, p = q + (d : ℤ) := ⟨(p - q).toNat, by omega⟩
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | _ | d
    · simp only [Nat.cast_zero, add_zero, impulseProd_self]
      by_cases hq : Even q
      · rw [altGammaSeq_def, ite_eq_left_iff.mpr fun h ↦ (h hq).elim]
        left; norm_num
      · rw [altGammaSeq_def, ite_eq_right_iff.mpr fun h ↦ (hq h).elim]
        right; right; norm_num
    · have h1 : q + ((1 : ℕ) : ℤ) = q + 1 := by omega
      rw [h1, impulseProd_succ_right altGammaSeq (by omega : q ≤ q + 1), impulseProd_self,
        one_add_altGammaSeq_mul_succ q]
      right; left; rfl
    · have hcast : q + ((d + 2 : ℕ) : ℤ) = (q + (d : ℤ) + 1) + 1 := by omega
      rw [hcast,
        impulseProd_succ_right altGammaSeq (by omega : q ≤ (q + (d : ℤ) + 1) + 1),
        impulseProd_succ_right altGammaSeq (by omega : q ≤ q + (d : ℤ) + 1),
        mul_assoc, one_add_altGammaSeq_mul_succ (q + (d : ℤ) + 1), mul_one]
      exact ih d (by omega) (by omega)

/-- Exact infimum `impulseProdInf altGammaSeq = 1 / 2`. -/
theorem impulseProdInf_altGammaSeq :
    impulseProdInf altGammaSeq = 1 / 2 := by
  rw [impulseProdInf_def]
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨0, 0, le_rfl, ?_⟩
    · rintro _ ⟨q, p, hqp, rfl⟩
      rcases impulseProd_altGammaSeq_cases hqp with h | h | h <;> linarith
    · have h0 : altGammaSeq 0 = -(1 / 2 : ℝ) := by simp [altGammaSeq_def]
      rw [impulseProd_self, h0]
      norm_num
  · refine le_csInf ⟨1 / 2, 0, 0, le_rfl, ?_⟩ ?_
    · have h0 : altGammaSeq 0 = -(1 / 2 : ℝ) := by simp [altGammaSeq_def]
      rw [impulseProd_self, h0]
      norm_num
    · rintro _ ⟨q, p, hqp, rfl⟩
      rcases impulseProd_altGammaSeq_cases hqp with h | h | h <;> linarith

/-- Exact supremum `impulseProdSup altGammaSeq = 2`. -/
theorem impulseProdSup_altGammaSeq :
    impulseProdSup altGammaSeq = 2 := by
  rw [impulseProdSup_def]
  apply le_antisymm
  · refine csSup_le ⟨2, 1, 1, le_rfl, ?_⟩ ?_
    · have h1 : altGammaSeq 1 = 1 := by
        have : ¬ Even (1 : ℤ) := by decide
        rw [altGammaSeq_def, ite_eq_right_iff.mpr fun h ↦ (this h).elim]
      rw [impulseProd_self, h1]
      norm_num
    · rintro _ ⟨q, p, hqp, rfl⟩
      rcases impulseProd_altGammaSeq_cases hqp with h | h | h <;> linarith
  · refine le_csSup ⟨2, ?_⟩ ⟨1, 1, le_rfl, ?_⟩
    · rintro _ ⟨q, p, hqp, rfl⟩
      rcases impulseProd_altGammaSeq_cases hqp with h | h | h <;> linarith
    · have h1 : altGammaSeq 1 = 1 := by
        have : ¬ Even (1 : ℤ) := by decide
        rw [altGammaSeq_def, ite_eq_right_iff.mpr fun h ↦ (this h).elim]
      rw [impulseProd_self, h1]
      norm_num

/-- `ODE.altGammaSeq` has bounded positive transition products (`Γ_L = 1 / 2`, `Γ_M = 2`). -/
theorem isBoundedImpulseProd_altGammaSeq :
    IsBoundedImpulseProd altGammaSeq := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hle : -(1 / 2 : ℝ) ≤ sInf (Set.range altGammaSeq) := by
      refine le_csInf ⟨-(1 / 2 : ℝ), 0, by simp [altGammaSeq_def]⟩ ?_
      rintro _ ⟨k, rfl⟩
      by_cases hk : Even k
      · rw [altGammaSeq_def, ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
      · rw [altGammaSeq_def, ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
        norm_num
    linarith
  · refine ⟨-(1 / 2 : ℝ), ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : Even k
    · rw [altGammaSeq_def, ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
    · rw [altGammaSeq_def, ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
      norm_num
  · rw [impulseProdInf_altGammaSeq]
    norm_num
  · refine ⟨2, ?_⟩
    rintro _ ⟨q, p, hqp, rfl⟩
    rcases impulseProd_altGammaSeq_cases hqp with h | h | h <;> linarith

end Witnesses

end ODE
