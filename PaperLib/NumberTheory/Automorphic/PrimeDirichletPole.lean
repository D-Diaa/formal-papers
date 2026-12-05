module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.SumPrimeReciprocals

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Asymptotic Pole-Order Calculus and Cofinite Bad-Place Invariance

Real-analytic asymptotic pole-order calculus as `σ → 1⁺`, joint uniqueness of integer pole orders
and leading coefficients, multiplicative group laws and finite indexed product formulas, cofinite
bad-place Eulerian invariance across arbitrary finite place sets, uniform convergence and explicit
`p`-series majorants for the `k ≥ 2` higher prime-power logarithmic tail on `σ ≥ 3 / 4`, isolation
of the `k = 1` prime sum at `σ = 1⁺`, concrete ground examples including `riemannZeta`, and
sharpness counterexamples via the vanishing dyadic factor `(1 - 2^(1 - σ))⁻¹`.

## Main declarations

- `Automorphic.PrimeDirichletPole.HasPoleOrderAtOne`, `Automorphic.PrimeDirichletPole.HasPoleOrder`,
  `Automorphic.PrimeDirichletPole.HasPoleOrderAtOne.unique`,
  `Automorphic.PrimeDirichletPole.HasPoleOrderAtOne.finset_prod`
- `Automorphic.PrimeDirichletPole.IsRegularNonvanishingAtOne`,
  `Automorphic.PrimeDirichletPole.partialEulerProduct`,
  `Automorphic.PrimeDirichletPole.localEulerFactor`,
  `Automorphic.PrimeDirichletPole.hasPoleOrder_partialEulerProduct_iff`,
  `Automorphic.PrimeDirichletPole.hasPoleOrder_eulerFamily_iff_of_ramified`
- `Automorphic.PrimeDirichletPole.primeSquareSeries`,
  `Automorphic.PrimeDirichletPole.geometricPrimeTail`,
  `Automorphic.PrimeDirichletPole.firstPrimeLogSum`,
  `Automorphic.PrimeDirichletPole.higherPowerLogTail`,
  `Automorphic.PrimeDirichletPole.eulerLogSeries`,
  `Automorphic.PrimeDirichletPole.norm_higherPowerLogTail_le`,
  `Automorphic.PrimeDirichletPole.tendsto_sub_one_mul_higherPowerLogTail`,
  `Automorphic.PrimeDirichletPole.tendsto_sub_one_mul_eulerLogSeries_iff_firstPrimeLogSum`
- `Automorphic.PrimeDirichletPole.hasPoleOrderAtOne_riemannZeta`,
  `Automorphic.PrimeDirichletPole.hasPoleOrderAtOne_partialRiemannZeta`,
  `Automorphic.PrimeDirichletPole.badDyadicFactor`,
  `Automorphic.PrimeDirichletPole.hasPoleOrderAtOne_badDyadicFactor`,
  `Automorphic.PrimeDirichletPole.not_hasPoleOrder_one_partialRiemannZeta_with_badDyadic`
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Automorphic.PrimeDirichletPole

/-! ### Part 1: Asymptotic pole-order calculus on `(1, ∞)` -/

/-- Asymptotic integer pole order `m : ℤ` with nonzero leading coefficient `c : ℂ` as `σ → 1⁺`. -/
def HasPoleOrderAtOne (F : ℝ → ℂ) (m : ℤ) (c : ℂ) : Prop :=
  c ≠ 0 ∧ Filter.Tendsto (fun σ : ℝ ↦ (((σ - 1 : ℝ) ^ m : ℝ) : ℂ) * F σ)
    (nhdsWithin 1 (Set.Ioi 1)) (nhds c)

/-- Unfolding characterization of `HasPoleOrderAtOne`. -/
@[scoped simp] theorem hasPoleOrderAtOne_iff (F : ℝ → ℂ) (m : ℤ) (c : ℂ) :
    HasPoleOrderAtOne F m c ↔ c ≠ 0 ∧
      Filter.Tendsto (fun σ : ℝ ↦ (((σ - 1 : ℝ) ^ m : ℝ) : ℂ) * F σ)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds c) := Iff.rfl

/-- Existential asymptotic integer pole order `m : ℤ` at `σ = 1⁺`. -/
def HasPoleOrder (F : ℝ → ℂ) (m : ℤ) : Prop := ∃ c : ℂ, HasPoleOrderAtOne F m c

/-- Unfolding characterization of `HasPoleOrder`. -/
@[scoped simp] theorem hasPoleOrder_iff (F : ℝ → ℂ) (m : ℤ) :
    HasPoleOrder F m ↔ ∃ c : ℂ, HasPoleOrderAtOne F m c := Iff.rfl

/-- Forgetting the explicit leading coefficient yields `HasPoleOrder`. -/
theorem HasPoleOrderAtOne.hasPoleOrder {F : ℝ → ℂ} {m : ℤ} {c : ℂ}
    (h : HasPoleOrderAtOne F m c) : HasPoleOrder F m := ⟨c, h⟩

private lemma nhdsWithin_one_Ioi_neBot : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Ioi 1)) :=
  nhdsWithin_Ioi_neBot le_rfl

private lemma eventually_sub_one_pos : ∀ᶠ σ : ℝ in nhdsWithin 1 (Set.Ioi 1), 0 < σ - 1 := by
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact sub_pos.mpr hσ

private lemma eventually_sub_one_ne_zero : ∀ᶠ σ : ℝ in nhdsWithin 1 (Set.Ioi 1), σ - 1 ≠ 0 := by
  filter_upwards [eventually_sub_one_pos] with σ hσ
  exact ne_of_gt hσ

private lemma tendsto_sub_one_nhds_zero :
    Filter.Tendsto (fun σ : ℝ ↦ σ - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hcont : Continuous (fun σ : ℝ ↦ σ - 1) := continuous_id.sub continuous_const
  have hlim : Filter.Tendsto (fun σ : ℝ ↦ σ - 1) (nhds 1) (nhds (1 - 1)) := hcont.tendsto 1
  rw [sub_self] at hlim
  exact tendsto_nhdsWithin_of_tendsto_nhds hlim

private lemma tendsto_sub_one_zpow_zero_of_pos {k : ℤ} (hk : 0 < k) :
    Filter.Tendsto (fun σ : ℝ ↦ (((σ - 1 : ℝ) ^ k : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) := Int.eq_ofNat_of_zero_le (le_of_lt hk)
  have hn : n ≠ 0 := by
    intro h0
    rw [h0] at hk
    exact lt_irrefl 0 hk
  have hreal : Filter.Tendsto (fun σ : ℝ ↦ (σ - 1 : ℝ) ^ n)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds ((0 : ℝ) ^ n)) := tendsto_sub_one_nhds_zero.pow n
  rw [zero_pow hn] at hreal
  have hcomp : Filter.Tendsto (fun σ : ℝ ↦ (((σ - 1 : ℝ) ^ n : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp hreal
  rw [Complex.ofReal_zero] at hcomp
  refine hcomp.congr fun σ ↦ ?_
  simp only [zpow_natCast]

private lemma not_lt_of_hasPoleOrderAtOne {F : ℝ → ℂ} {m₁ m₂ : ℤ} {c₁ c₂ : ℂ}
    (h₁ : HasPoleOrderAtOne F m₁ c₁) (h₂ : HasPoleOrderAtOne F m₂ c₂) : ¬ m₁ < m₂ := by
  intro hlt
  have hprod := (tendsto_sub_one_zpow_zero_of_pos (sub_pos.mpr hlt)).mul h₁.2
  rw [zero_mul] at hprod
  have hcongr :
      (fun σ : ℝ ↦
        (((σ - 1 : ℝ) ^ (m₂ - m₁) : ℝ) : ℂ) * ((((σ - 1 : ℝ) ^ m₁ : ℝ) : ℂ) * F σ))
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      (fun σ : ℝ ↦ (((σ - 1 : ℝ) ^ m₂ : ℝ) : ℂ) * F σ) := by
    filter_upwards [eventually_sub_one_ne_zero] with σ hσ
    rw [← mul_assoc, ← Complex.ofReal_mul, ← zpow_add₀ hσ, sub_add_cancel]
  have hne : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Ioi 1)) := nhdsWithin_one_Ioi_neBot
  exact h₂.1 (tendsto_nhds_unique h₂.2 (hprod.congr' hcongr))

/-- Integer pole order at `σ = 1⁺` is uniquely determined whenever it exists. -/
theorem HasPoleOrderAtOne.order_unique {F : ℝ → ℂ} {m₁ m₂ : ℤ} {c₁ c₂ : ℂ}
    (h₁ : HasPoleOrderAtOne F m₁ c₁) (h₂ : HasPoleOrderAtOne F m₂ c₂) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · exact False.elim (not_lt_of_hasPoleOrderAtOne h₁ h₂ hlt)
  · exact heq
  · exact False.elim (not_lt_of_hasPoleOrderAtOne h₂ h₁ hgt)

/-- For a fixed integer pole order `m`, the leading coefficient `c` at `σ = 1⁺` is unique. -/
theorem HasPoleOrderAtOne.coeff_unique {F : ℝ → ℂ} {m : ℤ} {c₁ c₂ : ℂ}
    (h₁ : HasPoleOrderAtOne F m c₁) (h₂ : HasPoleOrderAtOne F m c₂) : c₁ = c₂ := by
  have hne : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Ioi 1)) := nhdsWithin_one_Ioi_neBot
  exact tendsto_nhds_unique h₁.2 h₂.2

/-- Joint uniqueness of both the integer pole order `m` and the leading coefficient `c`. -/
theorem HasPoleOrderAtOne.unique {F : ℝ → ℂ} {m₁ m₂ : ℤ} {c₁ c₂ : ℂ}
    (h₁ : HasPoleOrderAtOne F m₁ c₁) (h₂ : HasPoleOrderAtOne F m₂ c₂) : m₁ = m₂ ∧ c₁ = c₂ := by
  have hm : m₁ = m₂ := h₁.order_unique h₂
  subst hm
  exact ⟨rfl, h₁.coeff_unique h₂⟩

/-- Uniqueness of the existential integer pole order `HasPoleOrder`. -/
theorem HasPoleOrder.unique {F : ℝ → ℂ} {m₁ m₂ : ℤ}
    (h₁ : HasPoleOrder F m₁) (h₂ : HasPoleOrder F m₂) : m₁ = m₂ := by
  rcases h₁ with ⟨_, hc₁⟩
  rcases h₂ with ⟨_, hc₂⟩
  exact hc₁.order_unique hc₂

/-- Any function possessing an integer pole order at `σ = 1⁺` is eventually nonzero near `1⁺`. -/
theorem HasPoleOrderAtOne.eventually_ne_zero {F : ℝ → ℂ} {m : ℤ} {c : ℂ}
    (h : HasPoleOrderAtOne F m c) : ∀ᶠ σ : ℝ in nhdsWithin 1 (Set.Ioi 1), F σ ≠ 0 := by
  filter_upwards [h.2.eventually_ne h.1] with σ hσ hF0
  rw [hF0, mul_zero] at hσ
  exact hσ rfl

/-- `HasPoleOrderAtOne` depends only on the germ of `F` along `nhdsWithin 1 (Set.Ioi 1)`. -/
theorem HasPoleOrderAtOne.congr_eventually {F₁ F₂ : ℝ → ℂ} {m : ℤ} {c : ℂ}
    (hF : F₁ =ᶠ[nhdsWithin 1 (Set.Ioi 1)] F₂) :
    HasPoleOrderAtOne F₁ m c ↔ HasPoleOrderAtOne F₂ m c := by
  have hmul : (fun σ : ℝ ↦ (((σ - 1 : ℝ) ^ m : ℝ) : ℂ) * F₁ σ) =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      (fun σ : ℝ ↦ (((σ - 1 : ℝ) ^ m : ℝ) : ℂ) * F₂ σ) := by
    filter_upwards [hF] with σ hσ
    rw [hσ]
  exact ⟨fun ⟨hc, ht⟩ ↦ ⟨hc, ht.congr' hmul⟩, fun ⟨hc, ht⟩ ↦ ⟨hc, ht.congr' hmul.symm⟩⟩

/-- `HasPoleOrder` depends only on the germ of `F` along `nhdsWithin 1 (Set.Ioi 1)`. -/
theorem HasPoleOrder.congr_eventually {F₁ F₂ : ℝ → ℂ} {m : ℤ}
    (hF : F₁ =ᶠ[nhdsWithin 1 (Set.Ioi 1)] F₂) : HasPoleOrder F₁ m ↔ HasPoleOrder F₂ m :=
  exists_congr fun _ ↦ HasPoleOrderAtOne.congr_eventually hF

/-- A nonzero constant function `c ≠ 0` has pole order `0` with leading coefficient `c`. -/
theorem HasPoleOrderAtOne.const {c : ℂ} (hc : c ≠ 0) : HasPoleOrderAtOne (fun _ : ℝ ↦ c) 0 c := by
  refine ⟨hc, (tendsto_const_nhds (x := c)).congr fun _ ↦ ?_⟩
  simp only [zpow_zero, Complex.ofReal_one, one_mul]

/-- Scaling by a nonzero constant preserves pole order and scales the leading coefficient. -/
theorem HasPoleOrderAtOne.const_mul {a : ℂ} (ha : a ≠ 0) {F : ℝ → ℂ} {m : ℤ} {c : ℂ}
    (h : HasPoleOrderAtOne F m c) : HasPoleOrderAtOne (fun σ : ℝ ↦ a * F σ) m (a * c) :=
  ⟨mul_ne_zero ha h.1, (tendsto_const_nhds.mul h.2).congr fun _ ↦ by ring⟩

/-- Negating a function preserves pole order and negates the leading coefficient. -/
theorem HasPoleOrderAtOne.neg {F : ℝ → ℂ} {m : ℤ} {c : ℂ}
    (h : HasPoleOrderAtOne F m c) : HasPoleOrderAtOne (fun σ : ℝ ↦ -F σ) m (-c) :=
  ⟨neg_ne_zero.mpr h.1, h.2.neg.congr fun _ ↦ by ring⟩

/-- Multiplicativity of `HasPoleOrderAtOne`: pole orders add and leading coefficients multiply. -/
theorem HasPoleOrderAtOne.mul {F₁ F₂ : ℝ → ℂ} {m₁ m₂ : ℤ} {c₁ c₂ : ℂ}
    (h₁ : HasPoleOrderAtOne F₁ m₁ c₁) (h₂ : HasPoleOrderAtOne F₂ m₂ c₂) :
    HasPoleOrderAtOne (fun σ : ℝ ↦ F₁ σ * F₂ σ) (m₁ + m₂) (c₁ * c₂) := by
  refine ⟨mul_ne_zero h₁.1 h₂.1, (h₁.2.mul h₂.2).congr' ?_⟩
  filter_upwards [eventually_sub_one_ne_zero] with σ hσ
  have hzpow : (((σ - 1 : ℝ) ^ (m₁ + m₂) : ℝ) : ℂ) =
      (((σ - 1 : ℝ) ^ m₁ : ℝ) : ℂ) * (((σ - 1 : ℝ) ^ m₂ : ℝ) : ℂ) := by
    rw [zpow_add₀ hσ, Complex.ofReal_mul]
  rw [hzpow]
  ring

/-- Additivity of existential pole orders under pointwise multiplication. -/
theorem HasPoleOrder.mul {F₁ F₂ : ℝ → ℂ} {m₁ m₂ : ℤ}
    (h₁ : HasPoleOrder F₁ m₁) (h₂ : HasPoleOrder F₂ m₂) :
    HasPoleOrder (fun σ : ℝ ↦ F₁ σ * F₂ σ) (m₁ + m₂) := by
  rcases h₁ with ⟨_, hc₁⟩
  rcases h₂ with ⟨_, hc₂⟩
  exact (hc₁.mul hc₂).hasPoleOrder

/-- Natural-number power law for `HasPoleOrderAtOne` (`n • m` and `c ^ n`). -/
theorem HasPoleOrderAtOne.pow {F : ℝ → ℂ} {m : ℤ} {c : ℂ} (h : HasPoleOrderAtOne F m c) (n : ℕ) :
    HasPoleOrderAtOne (fun σ : ℝ ↦ F σ ^ n) (n • m) (c ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, zero_smul] using HasPoleOrderAtOne.const (one_ne_zero (α := ℂ))
  | succ _ ih => simpa only [pow_succ, succ_nsmul] using ih.mul h

/-- Pointwise inversion negates the integer pole order and inverts the leading coefficient. -/
theorem HasPoleOrderAtOne.inv {F : ℝ → ℂ} {m : ℤ} {c : ℂ}
    (h : HasPoleOrderAtOne F m c) : HasPoleOrderAtOne (fun σ : ℝ ↦ (F σ)⁻¹) (-m) c⁻¹ := by
  refine ⟨inv_ne_zero h.1, (h.2.inv₀ h.1).congr' ?_⟩
  filter_upwards [eventually_sub_one_ne_zero] with σ _
  rw [mul_inv, zpow_neg, Complex.ofReal_inv]

/-- Pointwise division subtracts integer pole orders and divides leading coefficients. -/
theorem HasPoleOrderAtOne.div {F₁ F₂ : ℝ → ℂ} {m₁ m₂ : ℤ} {c₁ c₂ : ℂ}
    (h₁ : HasPoleOrderAtOne F₁ m₁ c₁) (h₂ : HasPoleOrderAtOne F₂ m₂ c₂) :
    HasPoleOrderAtOne (fun σ : ℝ ↦ F₁ σ / F₂ σ) (m₁ - m₂) (c₁ / c₂) := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using h₁.mul h₂.inv

/-- Integer-power (`zpow`) law for `HasPoleOrderAtOne`. -/
theorem HasPoleOrderAtOne.zpow {F : ℝ → ℂ} {m : ℤ} {c : ℂ} (h : HasPoleOrderAtOne F m c) (e : ℤ) :
    HasPoleOrderAtOne (fun σ : ℝ ↦ F σ ^ e) (e * m) (c ^ e) := by
  cases e with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast, nsmul_eq_mul] using h.pow n
  | negSucc n =>
    have hp := (h.pow (n + 1)).inv
    simp only [zpow_negSucc]
    rw [Int.negSucc_eq]
    simpa only [nsmul_eq_mul, neg_mul, Nat.cast_add, Nat.cast_one] using hp

/-- Finite indexed product law for `HasPoleOrderAtOne`: `∏ i ∈ I, F_i(σ)^{e_i}` has pole
order `∑ i ∈ I, e_i * m_i` and leading coefficient `∏ i ∈ I, c_i^{e_i}`. -/
theorem HasPoleOrderAtOne.finset_prod {ι : Type*} (I : Finset ι)
    (F : ι → ℝ → ℂ) (m : ι → ℤ) (c : ι → ℂ) (e : ι → ℤ)
    (h : ∀ i ∈ I, HasPoleOrderAtOne (F i) (m i) (c i)) :
    HasPoleOrderAtOne (fun σ : ℝ ↦ ∏ i ∈ I, F i σ ^ e i)
      (∑ i ∈ I, e i * m i) (∏ i ∈ I, c i ^ e i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Finset.sum_empty] using
      HasPoleOrderAtOne.const (one_ne_zero (α := ℂ))
  | @insert a s ha ih =>
    have ha_pole := (h a (Finset.mem_insert_self a s)).zpow (e a)
    have hs_pole := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.prod_insert ha, Finset.sum_insert ha] using ha_pole.mul hs_pole

/-- Unexponentiated finite product law for `HasPoleOrderAtOne`. -/
theorem HasPoleOrderAtOne.finset_prod_one {ι : Type*} (I : Finset ι)
    (F : ι → ℝ → ℂ) (m : ι → ℤ) (c : ι → ℂ)
    (h : ∀ i ∈ I, HasPoleOrderAtOne (F i) (m i) (c i)) :
    HasPoleOrderAtOne (fun σ : ℝ ↦ ∏ i ∈ I, F i σ) (∑ i ∈ I, m i) (∏ i ∈ I, c i) := by
  simpa only [zpow_one, one_mul] using HasPoleOrderAtOne.finset_prod I F m c (fun _ ↦ 1) h

/-- Pole order `0` at `σ = 1⁺` is equivalent to right-hand convergence to a nonzero limit `c`. -/
theorem hasPoleOrderAtOne_zero_iff (F : ℝ → ℂ) (c : ℂ) :
    HasPoleOrderAtOne F 0 c ↔ c ≠ 0 ∧ Filter.Tendsto F (nhdsWithin 1 (Set.Ioi 1)) (nhds c) := by
  simp only [HasPoleOrderAtOne, zpow_zero, Complex.ofReal_one, one_mul]

/-- Negative pole order `m < 0` implies `F(σ) → 0` as `σ → 1⁺`. -/
theorem HasPoleOrderAtOne.tendsto_zero_of_neg {F : ℝ → ℂ} {m : ℤ} {c : ℂ}
    (h : HasPoleOrderAtOne F m c) (hm : m < 0) :
    Filter.Tendsto F (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hmul := (tendsto_sub_one_zpow_zero_of_pos (neg_pos.mpr hm)).mul h.2
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_sub_one_ne_zero] with σ hσ
  rw [← mul_assoc, ← Complex.ofReal_mul, ← zpow_add₀ hσ, neg_add_cancel, zpow_zero,
    Complex.ofReal_one, one_mul]

/-- Positive pole order `0 < m` implies `‖F(σ)‖ → +∞` as `σ → 1⁺`. -/
theorem HasPoleOrderAtOne.tendsto_norm_atTop_of_pos {F : ℝ → ℂ} {m : ℤ} {c : ℂ}
    (h : HasPoleOrderAtOne F m c) (hm : 0 < m) :
    Filter.Tendsto (fun σ : ℝ ↦ ‖F σ‖) (nhdsWithin 1 (Set.Ioi 1)) Filter.atTop := by
  have hnorm_zero : Filter.Tendsto (fun σ : ℝ ↦ ‖F σ‖⁻¹) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    simpa only [norm_inv, norm_zero] using (h.inv.tendsto_zero_of_neg (neg_lt_zero.mpr hm)).norm
  have hpos_norm : ∀ᶠ σ : ℝ in nhdsWithin 1 (Set.Ioi 1), ‖F σ‖⁻¹ ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [h.eventually_ne_zero] with σ hσ
    exact inv_pos.mpr (norm_pos_iff.mpr hσ)
  have hnhds := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnorm_zero hpos_norm
  refine (tendsto_inv_nhdsGT_zero.comp hnhds).congr fun _ ↦ ?_
  simp only [Function.comp_apply, inv_inv]

/-- Adding an asymptotically negligible perturbation `(σ - 1)^m * G(σ) → 0` preserves pole order. -/
theorem HasPoleOrderAtOne.add_of_tendsto_zero {F G : ℝ → ℂ} {m : ℤ} {c : ℂ}
    (hF : HasPoleOrderAtOne F m c)
    (hG : Filter.Tendsto (fun σ : ℝ ↦ (((σ - 1 : ℝ) ^ m : ℝ) : ℂ) * G σ)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0)) :
    HasPoleOrderAtOne (fun σ : ℝ ↦ F σ + G σ) m c := by
  refine ⟨hF.1, ?_⟩
  have hsum := hF.2.add hG
  rw [add_zero] at hsum
  exact hsum.congr fun _ ↦ by ring

/-- Adding `G` of strictly smaller integer pole order `m₂ < m₁` leaves `(m₁, c₁)` unchanged. -/
theorem HasPoleOrderAtOne.add_of_lt {F G : ℝ → ℂ} {m₁ m₂ : ℤ} {c₁ c₂ : ℂ}
    (hF : HasPoleOrderAtOne F m₁ c₁) (hG : HasPoleOrderAtOne G m₂ c₂) (hlt : m₂ < m₁) :
    HasPoleOrderAtOne (fun σ : ℝ ↦ F σ + G σ) m₁ c₁ := by
  refine hF.add_of_tendsto_zero ?_
  have hprod := (tendsto_sub_one_zpow_zero_of_pos (sub_pos.mpr hlt)).mul hG.2
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_sub_one_ne_zero] with σ hσ
  rw [← mul_assoc, ← Complex.ofReal_mul, ← zpow_add₀ hσ, sub_add_cancel]

/-! ### Part 2: Cofinite bad-place Eulerian invariance of integer pole order -/

/-- A local Euler factor `L : ℝ → ℂ` is regular and nonvanishing at `σ = 1⁺` if `L 1 ≠ 0`
and `L(σ) → L(1)` as `σ → 1⁺`. -/
def IsRegularNonvanishingAtOne (L : ℝ → ℂ) : Prop :=
  L 1 ≠ 0 ∧ Filter.Tendsto L (nhdsWithin 1 (Set.Ioi 1)) (nhds (L 1))

/-- Unfolding characterization of `IsRegularNonvanishingAtOne`. -/
@[scoped simp] theorem isRegularNonvanishingAtOne_iff (L : ℝ → ℂ) :
    IsRegularNonvanishingAtOne L ↔
      L 1 ≠ 0 ∧ Filter.Tendsto L (nhdsWithin 1 (Set.Ioi 1)) (nhds (L 1)) := Iff.rfl

/-- `L` is regular and nonvanishing at `σ = 1⁺` iff `HasPoleOrderAtOne L 0 (L 1)`. -/
theorem hasPoleOrderAtOne_zero_self_iff (L : ℝ → ℂ) :
    HasPoleOrderAtOne L 0 (L 1) ↔ IsRegularNonvanishingAtOne L :=
  hasPoleOrderAtOne_zero_iff L (L 1)

/-- Every regular nonvanishing local factor has pole order `0` with leading coefficient `L 1`. -/
theorem IsRegularNonvanishingAtOne.hasPoleOrderAtOne {L : ℝ → ℂ}
    (hL : IsRegularNonvanishingAtOne L) : HasPoleOrderAtOne L 0 (L 1) :=
  (hasPoleOrderAtOne_zero_self_iff L).mpr hL

/-- Regular nonvanishing local factors are closed under pointwise multiplication. -/
theorem IsRegularNonvanishingAtOne.mul {L₁ L₂ : ℝ → ℂ}
    (h₁ : IsRegularNonvanishingAtOne L₁) (h₂ : IsRegularNonvanishingAtOne L₂) :
    IsRegularNonvanishingAtOne (fun σ : ℝ ↦ L₁ σ * L₂ σ) :=
  ⟨mul_ne_zero h₁.1 h₂.1, h₁.2.mul h₂.2⟩

/-- Regular nonvanishing local factors are closed under pointwise inversion. -/
theorem IsRegularNonvanishingAtOne.inv {L : ℝ → ℂ}
    (hL : IsRegularNonvanishingAtOne L) : IsRegularNonvanishingAtOne (fun σ : ℝ ↦ (L σ)⁻¹) :=
  ⟨inv_ne_zero hL.1, hL.2.inv₀ hL.1⟩

/-- Partial Euler product omitting a finite set `S` of local Euler factors `L_loc`. -/
noncomputable def partialEulerProduct {Place : Type*}
    (F : ℝ → ℂ) (L_loc : Place → ℝ → ℂ) (S : Finset Place) (σ : ℝ) : ℂ :=
  F σ * ∏ v ∈ S, (L_loc v σ)⁻¹

/-- Evaluation formula for `partialEulerProduct`. -/
@[scoped simp] theorem partialEulerProduct_apply {Place : Type*}
    (F : ℝ → ℂ) (L_loc : Place → ℝ → ℂ) (S : Finset Place) (σ : ℝ) :
    partialEulerProduct F L_loc S σ = F σ * ∏ v ∈ S, (L_loc v σ)⁻¹ := rfl

/-- Omitting the empty set of places leaves the baseline function `F` unchanged. -/
@[scoped simp] theorem partialEulerProduct_empty {Place : Type*}
    (F : ℝ → ℂ) (L_loc : Place → ℝ → ℂ) (σ : ℝ) :
    partialEulerProduct F L_loc ∅ σ = F σ := by
  simp only [partialEulerProduct, Finset.prod_empty, mul_one]

/-- Multiplicative transition identity for `partialEulerProduct` across `S₁ ⊆ S₂`. -/
theorem partialEulerProduct_subset {Place : Type*} [DecidableEq Place]
    (F : ℝ → ℂ) (L_loc : Place → ℝ → ℂ) {S₁ S₂ : Finset Place} (hS : S₁ ⊆ S₂) (σ : ℝ) :
    partialEulerProduct F L_loc S₂ σ =
      partialEulerProduct F L_loc S₁ σ * ∏ v ∈ S₂ \ S₁, (L_loc v σ)⁻¹ := by
  simp only [partialEulerProduct]
  rw [mul_assoc, ← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hS]

/-- Degree-`1` local Euler factor `(1 - α p^{-σ})⁻¹` at `p : ℕ` with Satake parameter `α : ℂ`. -/
noncomputable def localEulerFactor (p : ℕ) (α : ℂ) (σ : ℝ) : ℂ :=
  (1 - α * (((p : ℝ) ^ (-σ) : ℝ) : ℂ))⁻¹

/-- Evaluation formula for `localEulerFactor`. -/
@[scoped simp] theorem localEulerFactor_apply (p : ℕ) (α : ℂ) (σ : ℝ) :
    localEulerFactor p α σ = (1 - α * (((p : ℝ) ^ (-σ) : ℝ) : ℂ))⁻¹ := rfl

/-- Finite product of regular nonvanishing local factors has pole order `0`. -/
theorem hasPoleOrderAtOne_prod_of_regular {Place : Type*}
    (L_loc : Place → ℝ → ℂ) (T : Finset Place)
    (hreg : ∀ v ∈ T, IsRegularNonvanishingAtOne (L_loc v)) :
    HasPoleOrderAtOne (fun σ : ℝ ↦ ∏ v ∈ T, L_loc v σ) 0 (∏ v ∈ T, L_loc v 1) := by
  simpa only [Finset.sum_const_zero] using
    HasPoleOrderAtOne.finset_prod_one T L_loc (fun _ ↦ 0) (fun v ↦ L_loc v 1)
      (fun v hv ↦ (hreg v hv).hasPoleOrderAtOne)

/-- Finite product of inverse regular nonvanishing local factors has pole order `0`. -/
theorem hasPoleOrderAtOne_prod_inv_of_regular {Place : Type*}
    (L_loc : Place → ℝ → ℂ) (T : Finset Place)
    (hreg : ∀ v ∈ T, IsRegularNonvanishingAtOne (L_loc v)) :
    HasPoleOrderAtOne (fun σ : ℝ ↦ ∏ v ∈ T, (L_loc v σ)⁻¹) 0 (∏ v ∈ T, (L_loc v 1)⁻¹) := by
  simpa only [Finset.sum_const_zero] using
    HasPoleOrderAtOne.finset_prod_one T
      (fun v σ ↦ (L_loc v σ)⁻¹) (fun _ ↦ 0) (fun v ↦ (L_loc v 1)⁻¹)
      (fun v hv ↦ (hreg v hv).inv.hasPoleOrderAtOne)

/-- Removing transitional bad places `S₂ \ S₁` with regular nonvanishing local factors at `1⁺`
preserves pole order `m` and multiplies `c` by `∏ v ∈ S₂ \ S₁, (L_loc v 1)⁻¹`. -/
theorem HasPoleOrderAtOne.remove_places {Place : Type*} [DecidableEq Place]
    {F₁ F₂ : ℝ → ℂ} {L_loc : Place → ℝ → ℂ} {S₁ S₂ : Finset Place} {m : ℤ} {c : ℂ}
    (hF₁ : HasPoleOrderAtOne F₁ m c)
    (htrans : ∀ σ ∈ Set.Ioi (1 : ℝ), F₂ σ = F₁ σ * ∏ v ∈ S₂ \ S₁, (L_loc v σ)⁻¹)
    (hreg : ∀ v ∈ S₂ \ S₁, IsRegularNonvanishingAtOne (L_loc v)) :
    HasPoleOrderAtOne F₂ m (c * ∏ v ∈ S₂ \ S₁, (L_loc v 1)⁻¹) := by
  have hmul := hF₁.mul (hasPoleOrderAtOne_prod_inv_of_regular L_loc (S₂ \ S₁) hreg)
  rw [add_zero] at hmul
  have hev : (fun σ : ℝ ↦ F₁ σ * ∏ v ∈ S₂ \ S₁, (L_loc v σ)⁻¹) =ᶠ[nhdsWithin 1 (Set.Ioi 1)] F₂ := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (htrans σ hσ).symm
  exact (HasPoleOrderAtOne.congr_eventually hev).mp hmul

/-- Restoring transitional bad places `S₂ \ S₁` with regular nonvanishing local factors at `1⁺`
preserves pole order `m` and multiplies `c` by `∏ v ∈ S₂ \ S₁, L_loc v 1`. -/
theorem HasPoleOrderAtOne.restore_places {Place : Type*} [DecidableEq Place]
    {F₁ F₂ : ℝ → ℂ} {L_loc : Place → ℝ → ℂ} {S₁ S₂ : Finset Place} {m : ℤ} {c : ℂ}
    (hF₂ : HasPoleOrderAtOne F₂ m c)
    (htrans : ∀ σ ∈ Set.Ioi (1 : ℝ), F₂ σ = F₁ σ * ∏ v ∈ S₂ \ S₁, (L_loc v σ)⁻¹)
    (hreg : ∀ v ∈ S₂ \ S₁, IsRegularNonvanishingAtOne (L_loc v)) :
    HasPoleOrderAtOne F₁ m (c * ∏ v ∈ S₂ \ S₁, L_loc v 1) := by
  have hfactor := hasPoleOrderAtOne_prod_of_regular L_loc (S₂ \ S₁) hreg
  have hmul := hF₂.mul hfactor
  rw [add_zero] at hmul
  have hev : (fun σ : ℝ ↦ F₂ σ * ∏ v ∈ S₂ \ S₁, L_loc v σ) =ᶠ[nhdsWithin 1 (Set.Ioi 1)] F₁ := by
    filter_upwards [self_mem_nhdsWithin, hfactor.eventually_ne_zero] with σ hσ hne
    rw [htrans σ hσ, mul_assoc, Finset.prod_inv_distrib, inv_mul_cancel₀ hne, mul_one]
  exact (HasPoleOrderAtOne.congr_eventually hev).mp hmul

/-- Equivalence of existential pole order `m` across a finite Eulerian transition on `S₂ \ S₁`. -/
theorem hasPoleOrder_iff_of_sdiff_transition {Place : Type*} [DecidableEq Place]
    {F₁ F₂ : ℝ → ℂ} {L_loc : Place → ℝ → ℂ} {S₁ S₂ : Finset Place} {m : ℤ}
    (htrans : ∀ σ ∈ Set.Ioi (1 : ℝ), F₂ σ = F₁ σ * ∏ v ∈ S₂ \ S₁, (L_loc v σ)⁻¹)
    (hreg : ∀ v ∈ S₂ \ S₁, IsRegularNonvanishingAtOne (L_loc v)) :
    HasPoleOrder F₁ m ↔ HasPoleOrder F₂ m :=
  ⟨fun ⟨_, hc⟩ ↦ (hc.remove_places htrans hreg).hasPoleOrder,
    fun ⟨_, hc⟩ ↦ (hc.restore_places htrans hreg).hasPoleOrder⟩

/-- Forward leading-coefficient transition for `partialEulerProduct` across `S₁ ⊆ S₂`. -/
theorem hasPoleOrderAtOne_partialEulerProduct_subset {Place : Type*} [DecidableEq Place]
    {F : ℝ → ℂ} {L_loc : Place → ℝ → ℂ} {S₁ S₂ : Finset Place} {m : ℤ} {c : ℂ}
    (hS : S₁ ⊆ S₂) (hreg : ∀ v ∈ S₂ \ S₁, IsRegularNonvanishingAtOne (L_loc v))
    (hpole : HasPoleOrderAtOne (partialEulerProduct F L_loc S₁) m c) :
    HasPoleOrderAtOne (partialEulerProduct F L_loc S₂) m (c * ∏ v ∈ S₂ \ S₁, (L_loc v 1)⁻¹) :=
  hpole.remove_places (fun σ _ ↦ partialEulerProduct_subset F L_loc hS σ) hreg

/-- Converse leading-coefficient restoration for `partialEulerProduct` across `S₁ ⊆ S₂`. -/
theorem hasPoleOrderAtOne_of_partialEulerProduct_subset {Place : Type*} [DecidableEq Place]
    {F : ℝ → ℂ} {L_loc : Place → ℝ → ℂ} {S₁ S₂ : Finset Place} {m : ℤ} {c : ℂ}
    (hS : S₁ ⊆ S₂) (hreg : ∀ v ∈ S₂ \ S₁, IsRegularNonvanishingAtOne (L_loc v))
    (hpole : HasPoleOrderAtOne (partialEulerProduct F L_loc S₂) m c) :
    HasPoleOrderAtOne (partialEulerProduct F L_loc S₁) m (c * ∏ v ∈ S₂ \ S₁, L_loc v 1) :=
  hpole.restore_places (fun σ _ ↦ partialEulerProduct_subset F L_loc hS σ) hreg

/-- Cofinite bad-place invariance of integer pole order `m` across nested sets `S₁ ⊆ S₂`. -/
theorem hasPoleOrder_partialEulerProduct_iff_of_subset {Place : Type*} [DecidableEq Place]
    {F : ℝ → ℂ} {L_loc : Place → ℝ → ℂ} {S₁ S₂ : Finset Place} {m : ℤ}
    (hS : S₁ ⊆ S₂) (hreg : ∀ v ∈ S₂ \ S₁, IsRegularNonvanishingAtOne (L_loc v)) :
    HasPoleOrder (partialEulerProduct F L_loc S₁) m ↔
      HasPoleOrder (partialEulerProduct F L_loc S₂) m :=
  hasPoleOrder_iff_of_sdiff_transition (fun σ _ ↦ partialEulerProduct_subset F L_loc hS σ) hreg

/-- Symmetric cofinite bad-place invariance for arbitrary finite sets `S₁, S₂ : Finset Place`
via common refinement `S₁ ∪ S₂`. -/
theorem hasPoleOrder_partialEulerProduct_iff {Place : Type*} [DecidableEq Place]
    {F : ℝ → ℂ} {L_loc : Place → ℝ → ℂ} (S₁ S₂ : Finset Place) (m : ℤ)
    (hreg : ∀ v : Place, v ∉ S₁ ∩ S₂ → IsRegularNonvanishingAtOne (L_loc v)) :
    HasPoleOrder (partialEulerProduct F L_loc S₁) m ↔
      HasPoleOrder (partialEulerProduct F L_loc S₂) m := by
  have h₁ := hasPoleOrder_partialEulerProduct_iff_of_subset (F := F) (L_loc := L_loc) (m := m)
    (S₂ := S₁ ∪ S₂) Finset.subset_union_left fun v hv ↦
      hreg v fun hm ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp hm).1
  have h₂ := hasPoleOrder_partialEulerProduct_iff_of_subset (F := F) (L_loc := L_loc) (m := m)
    (S₂ := S₁ ∪ S₂) Finset.subset_union_right fun v hv ↦
      hreg v fun hm ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp hm).2
  exact h₁.trans h₂.symm

/-- Cofinite bad-place invariance for any Eulerian family `F_fam : Finset Place → ℝ → ℂ`
defined above a ramified bad-place set `S₀ ⊆ S₁ ∩ S₂`, proved via `S₁ ∪ S₂`. -/
theorem hasPoleOrder_eulerFamily_iff_of_ramified {Place : Type*} [DecidableEq Place]
    (F_fam : Finset Place → ℝ → ℂ) (L_loc : Place → ℝ → ℂ)
    {S₀ S₁ S₂ : Finset Place} (m : ℤ) (hS₀ : S₀ ⊆ S₁ ∩ S₂)
    (htrans : ∀ A B : Finset Place, S₀ ⊆ A → A ⊆ B →
      ∀ σ ∈ Set.Ioi (1 : ℝ), F_fam B σ = F_fam A σ * ∏ v ∈ B \ A, (L_loc v σ)⁻¹)
    (hreg : ∀ v : Place, v ∉ S₀ → IsRegularNonvanishingAtOne (L_loc v)) :
    HasPoleOrder (F_fam S₁) m ↔ HasPoleOrder (F_fam S₂) m := by
  have hS₀₁ : S₀ ⊆ S₁ := fun v hv ↦ (Finset.mem_inter.mp (hS₀ hv)).1
  have hS₀₂ : S₀ ⊆ S₂ := fun v hv ↦ (Finset.mem_inter.mp (hS₀ hv)).2
  have h₁ : HasPoleOrder (F_fam S₁) m ↔ HasPoleOrder (F_fam (S₁ ∪ S₂)) m :=
    hasPoleOrder_iff_of_sdiff_transition (htrans S₁ (S₁ ∪ S₂) hS₀₁ Finset.subset_union_left)
      fun v hv ↦ hreg v fun hv₀ ↦ (Finset.mem_sdiff.mp hv).2 (hS₀₁ hv₀)
  have h₂ : HasPoleOrder (F_fam S₂) m ↔ HasPoleOrder (F_fam (S₁ ∪ S₂)) m :=
    hasPoleOrder_iff_of_sdiff_transition (htrans S₂ (S₁ ∪ S₂) hS₀₂ Finset.subset_union_right)
      fun v hv ↦ hreg v fun hv₀ ↦ (Finset.mem_sdiff.mp hv).2 (hS₀₂ hv₀)
  exact h₁.trans h₂.symm

/-! ### Part 3: Uniform convergence of the `k ≥ 2` prime-power logarithmic tail on `σ ≥ 3 / 4` -/

/-- Weighted prime-square Dirichlet series `∑' p, w(p) p^{-2σ}`. -/
noncomputable def primeSquareSeries (w : Nat.Primes → ℂ) (σ : ℝ) : ℂ :=
  ∑' p : Nat.Primes, w p * ((((p : ℕ) : ℝ) ^ (-2 * σ) : ℝ) : ℂ)

/-- Evaluation formula for `primeSquareSeries`. -/
@[scoped simp] theorem primeSquareSeries_apply (w : Nat.Primes → ℂ) (σ : ℝ) :
    primeSquareSeries w σ = ∑' p : Nat.Primes, w p * ((((p : ℕ) : ℝ) ^ (-2 * σ) : ℝ) : ℂ) := rfl

/-- Weighted full geometric prime-power tail `∑' p, w(p) p^{-2σ} / (1 - p^{-σ})`. -/
noncomputable def geometricPrimeTail (w : Nat.Primes → ℂ) (σ : ℝ) : ℂ :=
  ∑' p : Nat.Primes, w p * (((((p : ℕ) : ℝ) ^ (-2 * σ)) / (1 - ((p : ℕ) : ℝ) ^ (-σ)) : ℝ) : ℂ)

/-- Evaluation formula for `geometricPrimeTail`. -/
@[scoped simp] theorem geometricPrimeTail_apply (w : Nat.Primes → ℂ) (σ : ℝ) :
    geometricPrimeTail w σ = ∑' p : Nat.Primes,
      w p * (((((p : ℕ) : ℝ) ^ (-2 * σ)) / (1 - ((p : ℕ) : ℝ) ^ (-σ)) : ℝ) : ℂ) := rfl

/-- Degree-`1` prime logarithmic sum `∑'_{p ∉ S} w₁(p) p^{-σ}` omitting a finite prime set `S`. -/
noncomputable def firstPrimeLogSum (w₁ : Nat.Primes → ℂ) (S : Finset Nat.Primes) (σ : ℝ) : ℂ :=
  ∑' p : Nat.Primes, if p ∈ S then 0 else w₁ p * ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)

/-- Evaluation formula for `firstPrimeLogSum`. -/
@[scoped simp] theorem firstPrimeLogSum_apply
    (w₁ : Nat.Primes → ℂ) (S : Finset Nat.Primes) (σ : ℝ) :
    firstPrimeLogSum w₁ S σ =
      ∑' p : Nat.Primes, if p ∈ S then 0 else w₁ p * ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := rfl

/-- Higher prime-power (`k ≥ 2`) logarithmic Euler tail away from `S`. -/
noncomputable def higherPowerLogTail
    (a : Nat.Primes → ℕ → ℂ) (S : Finset Nat.Primes) (σ : ℝ) : ℂ :=
  ∑' p : Nat.Primes, if p ∈ S then 0 else ∑' k : ℕ,
    (a p (k + 2) / ((k + 2 : ℕ) : ℂ)) * ((((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ) : ℝ) : ℂ)

/-- Evaluation formula for `higherPowerLogTail`. -/
@[scoped simp] theorem higherPowerLogTail_apply
    (a : Nat.Primes → ℕ → ℂ) (S : Finset Nat.Primes) (σ : ℝ) :
    higherPowerLogTail a S σ = ∑' p : Nat.Primes, if p ∈ S then 0 else ∑' k : ℕ,
      (a p (k + 2) / ((k + 2 : ℕ) : ℂ)) *
        ((((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ) : ℝ) : ℂ) := rfl

/-- Complete partial Euler logarithmic series `firstPrimeLogSum + higherPowerLogTail`. -/
noncomputable def eulerLogSeries (a : Nat.Primes → ℕ → ℂ) (S : Finset Nat.Primes) (σ : ℝ) : ℂ :=
  firstPrimeLogSum (fun p ↦ a p 1) S σ + higherPowerLogTail a S σ

/-- Evaluation formula for `eulerLogSeries`. -/
@[scoped simp] theorem eulerLogSeries_apply
    (a : Nat.Primes → ℕ → ℂ) (S : Finset Nat.Primes) (σ : ℝ) :
    eulerLogSeries a S σ = firstPrimeLogSum (fun p ↦ a p 1) S σ + higherPowerLogTail a S σ := rfl

private lemma continuous_pos_rpow {X : Type*} [TopologicalSpace X] {a : ℝ} (ha : 0 < a)
    {f : X → ℝ} (hf : Continuous f) : Continuous (fun x ↦ a ^ f x) := by
  have hexp : Continuous (fun x ↦ Real.exp (Real.log a * f x)) :=
    Real.continuous_exp.comp (continuous_const.mul hf)
  exact hexp.congr fun x ↦ (Real.rpow_def_of_pos ha (f x)).symm

private lemma continuous_finset_sum_c {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ S, Continuous (f i)) : Continuous (fun σ : ℝ ↦ ∑ i ∈ S, f i σ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℂ))
  | @insert a s ha ih =>
    have hadd : Continuous (fun σ : ℝ ↦ f a σ + ∑ i ∈ s, f i σ) :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine hadd.congr fun σ ↦ ?_
    rw [Finset.sum_insert ha]

private lemma tendsto_finset_sum_prime_rpow_one (c : Nat.Primes → ℂ) (S : Finset Nat.Primes) :
    Filter.Tendsto (fun σ : ℝ ↦ ∑ p ∈ S, c p * ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (∑ p ∈ S, c p * (((p : ℕ) : ℂ)⁻¹))) := by
  have hcont : Continuous (fun σ : ℝ ↦ ∑ p ∈ S, c p * ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)) := by
    refine continuous_finset_sum_c S fun p _ ↦ ?_
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_pos_rpow hp_pos continuous_id.neg))
  have ht : Filter.Tendsto (fun σ : ℝ ↦ ∑ p ∈ S, c p * ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1))
      (nhds (∑ p ∈ S, c p * ((((p : ℕ) : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 1)
  have hval : (∑ p ∈ S, c p * ((((p : ℕ) : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ)) =
      ∑ p ∈ S, c p * (((p : ℕ) : ℂ)⁻¹) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Real.rpow_neg_one, Complex.ofReal_inv, Complex.ofReal_natCast]
  rwa [hval] at ht

/-- Summability of the reference `3 / 2`-power `p`-series `∑' n : ℕ, (n + 1)^{-3/2}`. -/
theorem summable_nat_add_one_rpow_neg_three_halves :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) := by
  have hbase : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine (hbase.comp_injective (add_left_injective 1)).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]

private def primeIndex (p : Nat.Primes) : ℕ := if (p : ℕ) = 2 then 0 else (p : ℕ) - 1

private lemma primeIndex_injective : Function.Injective primeIndex := by
  intro p q hpq
  have hp2 : 2 ≤ (p : ℕ) := p.prop.two_le
  have hq2 : 2 ≤ (q : ℕ) := q.prop.two_le
  dsimp only [primeIndex] at hpq
  split_ifs at hpq with hp hq hq
  · exact Subtype.ext (hp.trans hq.symm)
  · omega
  · omega
  · exact Subtype.ext (by omega)

private lemma rpow_neg_three_quarters_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h4 : b ^ (4 : ℕ) ≤ a ^ (3 : ℕ)) : a ^ (-(3 / 4 : ℝ)) ≤ b⁻¹ := by
  have hpow4 : b ^ (4 : ℕ) ≤ (a ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast (a ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul ha.le,
      show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    exact h4
  have hle := (pow_le_pow_iff_left₀ hb.le (by positivity) (by decide : 4 ≠ 0)).mp hpow4
  rw [Real.rpow_neg ha.le]
  exact inv_anti₀ hb hle

private lemma two_rpow_neg_three_quarters_le : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / 3 := by
  have h := rpow_neg_three_quarters_le (a := 2) (b := 3 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h ⊢
  exact h

private lemma three_rpow_neg_three_quarters_le : (3 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
  have h := rpow_neg_three_quarters_le (a := 3) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

private lemma prime_rpow_neg_le_two_thirds (p : Nat.Primes) {σ : ℝ} (hσ : 3 / 4 ≤ σ) :
    ((p : ℕ) : ℝ) ^ (-σ) ≤ 2 / 3 := by
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
  have hstep1 : ((p : ℕ) : ℝ) ^ (-σ) ≤ ((p : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hbase : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ ((p : ℕ) : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hp2 (by norm_num)
  have hstep2 : ((p : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two _) hbase
  exact (hstep1.trans hstep2).trans two_rpow_neg_three_quarters_le

private lemma one_sub_prime_rpow_pos (p : Nat.Primes) {σ : ℝ} (hσ : 3 / 4 ≤ σ) :
    0 < 1 - ((p : ℕ) : ℝ) ^ (-σ) := by linarith [prime_rpow_neg_le_two_thirds p hσ]

private lemma geometric_prime_term_le_majorant (p : Nat.Primes) {σ : ℝ} (hσ : 3 / 4 ≤ σ) :
    (((p : ℕ) : ℝ) ^ (-2 * σ)) / (1 - ((p : ℕ) : ℝ) ^ (-σ)) ≤
      2 * (((primeIndex p : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
  have hp2_nat : 2 ≤ (p : ℕ) := p.prop.two_le
  by_cases hp : (p : ℕ) = 2
  · simp only [primeIndex, hp, ↓reduceIte, Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
    push_cast
    have hnum : (2 : ℝ) ^ (-2 * σ) ≤ 1 / 2 := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
        (by linarith : -2 * σ ≤ -1)
      have h2 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
        rw [Real.rpow_neg_one]
        norm_num
      exact h1.trans_eq h2
    have hden : 1 / 3 ≤ 1 - (2 : ℝ) ^ (-σ) := by
      have hle := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num)
        (by linarith : -σ ≤ -(3 / 4 : ℝ))
      linarith [two_rpow_neg_three_quarters_le]
    linarith [div_le_div₀ (by positivity) hnum (by norm_num) hden]
  · have hp3 : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ (p : ℕ))
    have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by linarith
    simp only [primeIndex, hp, ↓reduceIte]
    have hcast : (((p : ℕ) - 1 : ℕ) : ℝ) + 1 = ((p : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ((p : ℕ) - 1) + 1 = (p : ℕ))
    rw [hcast]
    have hnum := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith : -2 * σ ≤ -(3 / 2 : ℝ))
    have hbase3 := Real.rpow_le_rpow (by positivity) hp3 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have hp_quarter : ((p : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
      have hinv : ((p : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (3 : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hbase3
      exact hinv.trans three_rpow_neg_three_quarters_le
    have hden : 1 / 2 ≤ 1 - ((p : ℕ) : ℝ) ^ (-σ) := by
      linarith [Real.rpow_le_rpow_of_exponent_le hp1 (by linarith : -σ ≤ -(3 / 4 : ℝ))]
    linarith [div_le_div₀ (by positivity) hnum (by norm_num) hden]

private lemma prime_sq_le_geometric_term (p : Nat.Primes) {σ : ℝ} (hσ : 3 / 4 ≤ σ) :
    ((p : ℕ) : ℝ) ^ (-2 * σ) ≤ (((p : ℕ) : ℝ) ^ (-2 * σ)) / (1 - ((p : ℕ) : ℝ) ^ (-σ)) := by
  have hrpos : 0 ≤ ((p : ℕ) : ℝ) ^ (-σ) := by positivity
  exact le_div_self (by positivity) (one_sub_prime_rpow_pos p hσ) (by linarith)

private noncomputable def primeMajorant (p : Nat.Primes) : ℝ :=
  2 * (((primeIndex p : ℝ) + 1) ^ (-(3 / 2 : ℝ)))

private lemma summable_primeMajorant : Summable primeMajorant :=
  (summable_nat_add_one_rpow_neg_three_halves.mul_left 2).comp_injective primeIndex_injective

private lemma tsum_primeMajorant_le :
    (∑' p : Nat.Primes, primeMajorant p) ≤ 2 * ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hcomp : Summable (fun p : Nat.Primes ↦ ((primeIndex p : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
    summable_nat_add_one_rpow_neg_three_halves.comp_injective primeIndex_injective
  have hinj := Summable.tsum_le_tsum_of_inj primeIndex primeIndex_injective
    (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hcomp summable_nat_add_one_rpow_neg_three_halves
  unfold primeMajorant
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hinj (by positivity)

private lemma summable_and_norm_tsum_le_of_majorant {f : Nat.Primes → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ p : Nat.Primes, ‖f p‖ ≤ M * primeMajorant p) :
    Summable f ∧ ‖∑' p : Nat.Primes, f p‖ ≤
      2 * M * ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hdom : Summable (fun p : Nat.Primes ↦ M * primeMajorant p) :=
    summable_primeMajorant.mul_left M
  have hsum : Summable f := Summable.of_norm_bounded hdom hf
  refine ⟨hsum, ?_⟩
  calc
    ‖∑' p : Nat.Primes, f p‖ ≤ ∑' p : Nat.Primes, ‖f p‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' p : Nat.Primes, M * primeMajorant p := hsum.norm.tsum_le_tsum hf hdom
    _ = M * ∑' p : Nat.Primes, primeMajorant p := tsum_mul_left
    _ ≤ M * (2 * ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left tsum_primeMajorant_le hM
    _ = 2 * M * ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by ring

private lemma norm_primeSquare_term_le {w : Nat.Primes → ℂ} {M σ : ℝ}
    (hM : 0 ≤ M) (hw : ∀ p : Nat.Primes, ‖w p‖ ≤ M) (hσ : 3 / 4 ≤ σ) (p : Nat.Primes) :
    ‖w p * ((((p : ℕ) : ℝ) ^ (-2 * σ) : ℝ) : ℂ)‖ ≤ M * primeMajorant p := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (hw p)
    ((prime_sq_le_geometric_term p hσ).trans (geometric_prime_term_le_majorant p hσ))
    (by positivity) hM

/-- Summability of `∑' p, w(p) p^{-2σ}` for every `σ ≥ 3 / 4` under `‖w(p)‖ ≤ M`. -/
theorem summable_primeSquare_term {w : Nat.Primes → ℂ} {M σ : ℝ}
    (hM : 0 ≤ M) (hw : ∀ p : Nat.Primes, ‖w p‖ ≤ M) (hσ : 3 / 4 ≤ σ) :
    Summable (fun p : Nat.Primes ↦ w p * ((((p : ℕ) : ℝ) ^ (-2 * σ) : ℝ) : ℂ)) :=
  (summable_and_norm_tsum_le_of_majorant hM (norm_primeSquare_term_le hM hw hσ)).1

/-- Uniform `p`-series bound on `primeSquareSeries w σ` across all `σ ≥ 3 / 4`. -/
theorem norm_primeSquareSeries_le {w : Nat.Primes → ℂ} {M σ : ℝ}
    (hM : 0 ≤ M) (hw : ∀ p : Nat.Primes, ‖w p‖ ≤ M) (hσ : 3 / 4 ≤ σ) :
    ‖primeSquareSeries w σ‖ ≤ 2 * M * ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
  (summable_and_norm_tsum_le_of_majorant hM (norm_primeSquare_term_le hM hw hσ)).2

private lemma norm_geometricPrimeTail_term_le {w : Nat.Primes → ℂ} {M σ : ℝ}
    (hM : 0 ≤ M) (hw : ∀ p : Nat.Primes, ‖w p‖ ≤ M) (hσ : 3 / 4 ≤ σ) (p : Nat.Primes) :
    ‖w p * (((((p : ℕ) : ℝ) ^ (-2 * σ)) / (1 - ((p : ℕ) : ℝ) ^ (-σ)) : ℝ) : ℂ)‖ ≤
      M * primeMajorant p := by
  have hden := one_sub_prime_rpow_pos p hσ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by positivity) hden.le)]
  exact mul_le_mul (hw p) (geometric_prime_term_le_majorant p hσ)
    (div_nonneg (by positivity) hden.le) hM

/-- Summability of `∑' p, w(p) p^{-2σ} / (1 - p^{-σ})` for `σ ≥ 3 / 4` under `‖w(p)‖ ≤ M`. -/
theorem summable_geometricPrimeTail_term {w : Nat.Primes → ℂ} {M σ : ℝ}
    (hM : 0 ≤ M) (hw : ∀ p : Nat.Primes, ‖w p‖ ≤ M) (hσ : 3 / 4 ≤ σ) :
    Summable (fun p : Nat.Primes ↦
      w p * (((((p : ℕ) : ℝ) ^ (-2 * σ)) / (1 - ((p : ℕ) : ℝ) ^ (-σ)) : ℝ) : ℂ)) :=
  (summable_and_norm_tsum_le_of_majorant hM (norm_geometricPrimeTail_term_le hM hw hσ)).1

/-- Uniform `p`-series bound on `geometricPrimeTail w σ` across all `σ ≥ 3 / 4`. -/
theorem norm_geometricPrimeTail_le {w : Nat.Primes → ℂ} {M σ : ℝ}
    (hM : 0 ≤ M) (hw : ∀ p : Nat.Primes, ‖w p‖ ≤ M) (hσ : 3 / 4 ≤ σ) :
    ‖geometricPrimeTail w σ‖ ≤ 2 * M * ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
  (summable_and_norm_tsum_le_of_majorant hM (norm_geometricPrimeTail_term_le hM hw hσ)).2

private lemma prime_k_plus_two_rpow_eq (p : Nat.Primes) (k : ℕ) (σ : ℝ) :
    ((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ) =
      (((p : ℕ) : ℝ) ^ (-2 * σ)) * (((p : ℕ) : ℝ) ^ (-σ)) ^ k := by
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
  have hexp : -((k + 2 : ℕ) : ℝ) * σ = -2 * σ + (-σ) * (k : ℝ) := by
    push_cast
    ring
  have hpow : ((p : ℕ) : ℝ) ^ ((-σ) * (k : ℝ)) = (((p : ℕ) : ℝ) ^ (-σ)) ^ k := by
    rw [Real.rpow_mul (le_of_lt hp_pos), Real.rpow_natCast]
  rw [hexp, Real.rpow_add hp_pos, hpow]

private lemma inner_log_term_norm_le {a : Nat.Primes → ℕ → ℂ} {M : ℝ}
    (ha : ∀ p k, ‖a p (k + 2)‖ ≤ M) (p : Nat.Primes) (k : ℕ) (σ : ℝ) :
    ‖(a p (k + 2) / ((k + 2 : ℕ) : ℂ)) *
        ((((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ) : ℝ) : ℂ)‖ ≤
      M * (((p : ℕ) : ℝ) ^ (-2 * σ)) * (((p : ℕ) : ℝ) ^ (-σ)) ^ k := by
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), prime_k_plus_two_rpow_eq]
  have hk1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
  have hcoeff : ‖a p (k + 2)‖ / ((k + 2 : ℕ) : ℝ) ≤ M :=
    (div_le_self (norm_nonneg _) hk1).trans (ha p k)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoeff (by positivity)

/-- Inner `k ≥ 2` logarithmic series at each prime `p` is summable for every `σ ≥ 3 / 4`. -/
theorem summable_higherPowerLogTail_inner {a : Nat.Primes → ℕ → ℂ} {M σ : ℝ}
    (ha : ∀ p k, ‖a p (k + 2)‖ ≤ M) (hσ : 3 / 4 ≤ σ) (p : Nat.Primes) :
    Summable (fun k : ℕ ↦ (a p (k + 2) / ((k + 2 : ℕ) : ℂ)) *
      ((((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ) : ℝ) : ℂ)) := by
  have hr_lt : ((p : ℕ) : ℝ) ^ (-σ) < 1 := by linarith [prime_rpow_neg_le_two_thirds p hσ]
  have hgeom := summable_geometric_of_lt_one (by positivity) hr_lt
  exact Summable.of_norm_bounded (hgeom.mul_left (M * (((p : ℕ) : ℝ) ^ (-2 * σ))))
    (fun k ↦ inner_log_term_norm_le ha p k σ)

private lemma norm_higherPowerLogTail_inner_le {a : Nat.Primes → ℕ → ℂ} {M σ : ℝ}
    (ha : ∀ p k, ‖a p (k + 2)‖ ≤ M) (hσ : 3 / 4 ≤ σ) (p : Nat.Primes) :
    ‖∑' k : ℕ, (a p (k + 2) / ((k + 2 : ℕ) : ℂ)) *
        ((((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ) : ℝ) : ℂ)‖ ≤
      M * ((((p : ℕ) : ℝ) ^ (-2 * σ)) / (1 - ((p : ℕ) : ℝ) ^ (-σ))) := by
  have hr_lt : ((p : ℕ) : ℝ) ^ (-σ) < 1 := by linarith [prime_rpow_neg_le_two_thirds p hσ]
  have hgeom_has := hasSum_geometric_of_lt_one (by positivity) hr_lt
  have hdom := hgeom_has.summable.mul_left (M * (((p : ℕ) : ℝ) ^ (-2 * σ)))
  have hnorm := (summable_higherPowerLogTail_inner ha hσ p).norm
  calc
    ‖∑' k : ℕ, (a p (k + 2) / ((k + 2 : ℕ) : ℂ)) *
        ((((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ) : ℝ) : ℂ)‖
      ≤ ∑' k : ℕ, ‖(a p (k + 2) / ((k + 2 : ℕ) : ℂ)) *
          ((((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ) : ℝ) : ℂ)‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, (M * (((p : ℕ) : ℝ) ^ (-2 * σ))) * (((p : ℕ) : ℝ) ^ (-σ)) ^ k :=
        hnorm.tsum_le_tsum (fun k ↦ inner_log_term_norm_le ha p k σ) hdom
    _ = (M * (((p : ℕ) : ℝ) ^ (-2 * σ))) * ∑' k : ℕ, (((p : ℕ) : ℝ) ^ (-σ)) ^ k := tsum_mul_left
    _ = M * ((((p : ℕ) : ℝ) ^ (-2 * σ)) / (1 - ((p : ℕ) : ℝ) ^ (-σ))) := by
        rw [hgeom_has.tsum_eq, div_eq_mul_inv, mul_assoc]

private lemma norm_higherPowerLogTail_outer_term_le {a : Nat.Primes → ℕ → ℂ} {M σ : ℝ}
    (hM : 0 ≤ M) (ha : ∀ p k, ‖a p (k + 2)‖ ≤ M) (S : Finset Nat.Primes) (hσ : 3 / 4 ≤ σ)
    (p : Nat.Primes) :
    ‖if p ∈ S then (0 : ℂ) else ∑' k : ℕ, (a p (k + 2) / ((k + 2 : ℕ) : ℂ)) *
        ((((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ) : ℝ) : ℂ)‖ ≤ M * primeMajorant p := by
  by_cases hpS : p ∈ S
  · simp only [hpS, ↓reduceIte, norm_zero]
    have hmaj_nn : 0 ≤ primeMajorant p := by
      unfold primeMajorant
      positivity
    exact mul_nonneg hM hmaj_nn
  · simp only [hpS, ↓reduceIte]
    exact (norm_higherPowerLogTail_inner_le ha hσ p).trans
      (mul_le_mul_of_nonneg_left (geometric_prime_term_le_majorant p hσ) hM)

/-- Outer prime series of `higherPowerLogTail a S σ` is summable for every `σ ≥ 3 / 4`. -/
theorem summable_higherPowerLogTail_outer {a : Nat.Primes → ℕ → ℂ} {M σ : ℝ}
    (hM : 0 ≤ M) (ha : ∀ p k, ‖a p (k + 2)‖ ≤ M) (S : Finset Nat.Primes) (hσ : 3 / 4 ≤ σ) :
    Summable (fun p : Nat.Primes ↦ if p ∈ S then (0 : ℂ) else ∑' k : ℕ,
      (a p (k + 2) / ((k + 2 : ℕ) : ℂ)) *
        ((((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ) : ℝ) : ℂ)) :=
  (summable_and_norm_tsum_le_of_majorant hM
    (norm_higherPowerLogTail_outer_term_le hM ha S hσ)).1

/-- Uniform `p`-series bound on `higherPowerLogTail a S σ` across all `σ ≥ 3 / 4`. -/
theorem norm_higherPowerLogTail_le {a : Nat.Primes → ℕ → ℂ} {M σ : ℝ}
    (hM : 0 ≤ M) (ha : ∀ p k, ‖a p (k + 2)‖ ≤ M) (S : Finset Nat.Primes) (hσ : 3 / 4 ≤ σ) :
    ‖higherPowerLogTail a S σ‖ ≤ 2 * M * ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
  (summable_and_norm_tsum_le_of_majorant hM
    (norm_higherPowerLogTail_outer_term_le hM ha S hσ)).2

/-- Continuity of `higherPowerLogTail a S` on `[3 / 4, ∞)`. -/
theorem continuousOn_higherPowerLogTail {a : Nat.Primes → ℕ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (ha : ∀ p k, ‖a p (k + 2)‖ ≤ M) (S : Finset Nat.Primes) :
    ContinuousOn (higherPowerLogTail a S) (Set.Ici (3 / 4)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun σ₀ ↦ ?_
  rw [ContinuousAt]
  refine tendsto_tsum_of_dominated_convergence
    (summable_primeMajorant.mul_left M) (fun p ↦ ?_) ?_
  · by_cases hpS : p ∈ S
    · simp only [hpS, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [hpS, ↓reduceIte]
      have hr_lt : ((p : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) < 1 := by
        linarith [prime_rpow_neg_le_two_thirds p (le_refl (3 / 4 : ℝ))]
      have hgeom := (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left
        (M * (((p : ℕ) : ℝ) ^ (-2 * (3 / 4 : ℝ))))
      refine tendsto_tsum_of_dominated_convergence hgeom (fun k ↦ ?_) ?_
      · have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
        have hrpow := continuous_pos_rpow hp_pos
          ((continuous_const : Continuous fun _ : Set.Ici (3 / 4 : ℝ) ↦ -((k + 2 : ℕ) : ℝ)).mul
            continuous_subtype_val)
        exact (continuous_const.mul (Complex.continuous_ofReal.comp hrpow)).tendsto σ₀
      · refine Filter.Eventually.of_forall fun σ k ↦ ?_
        have hσ_le : (3 / 4 : ℝ) ≤ (σ : ℝ) := σ.2
        have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
        have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by linarith
        have h1 := Real.rpow_le_rpow_of_exponent_le hp1
          (by linarith : -2 * (σ : ℝ) ≤ -2 * (3 / 4 : ℝ))
        have h2 := pow_le_pow_left₀ (by positivity)
          (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith : -(σ : ℝ) ≤ -(3 / 4 : ℝ))) k
        refine (inner_log_term_norm_le ha p k (σ : ℝ)).trans ?_
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity)) hM
  · exact Filter.Eventually.of_forall fun σ p ↦
      norm_higherPowerLogTail_outer_term_le hM ha S σ.2 p

private lemma tendsto_sub_one_mul_zero_of_bounded_on_Ioi {G : ℝ → ℂ} {B : ℝ}
    (hG : ∀ σ : ℝ, 1 < σ → ‖G σ‖ ≤ B) :
    Filter.Tendsto (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ) * G σ)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  refine squeeze_zero_norm' (a := fun σ : ℝ ↦ (σ - 1) * B) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hpos : 0 < σ - 1 := sub_pos.mpr hσ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact mul_le_mul_of_nonneg_left (hG σ hσ) hpos.le
  · simpa only [zero_mul] using tendsto_sub_one_nhds_zero.mul (tendsto_const_nhds (x := B))

/-- `(σ - 1) * primeSquareSeries w σ → 0` as `σ → 1⁺` whenever `‖w(p)‖ ≤ M`. -/
theorem tendsto_sub_one_mul_primeSquareSeries {w : Nat.Primes → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hw : ∀ p : Nat.Primes, ‖w p‖ ≤ M) :
    Filter.Tendsto (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ) * primeSquareSeries w σ)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) :=
  tendsto_sub_one_mul_zero_of_bounded_on_Ioi fun _ hσ ↦
    norm_primeSquareSeries_le hM hw (by linarith)

/-- `(σ - 1) * geometricPrimeTail w σ → 0` as `σ → 1⁺` whenever `‖w(p)‖ ≤ M`. -/
theorem tendsto_sub_one_mul_geometricPrimeTail {w : Nat.Primes → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hw : ∀ p : Nat.Primes, ‖w p‖ ≤ M) :
    Filter.Tendsto (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ) * geometricPrimeTail w σ)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) :=
  tendsto_sub_one_mul_zero_of_bounded_on_Ioi fun _ hσ ↦
    norm_geometricPrimeTail_le hM hw (by linarith)

/-- `(σ - 1) * higherPowerLogTail a S σ → 0` as `σ → 1⁺` whenever `‖a(p, k + 2)‖ ≤ M`. -/
theorem tendsto_sub_one_mul_higherPowerLogTail {a : Nat.Primes → ℕ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (ha : ∀ p k, ‖a p (k + 2)‖ ≤ M) (S : Finset Nat.Primes) :
    Filter.Tendsto (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ) * higherPowerLogTail a S σ)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) :=
  tendsto_sub_one_mul_zero_of_bounded_on_Ioi fun _ hσ ↦
    norm_higherPowerLogTail_le hM ha S (by linarith)

private lemma summable_firstPrimeLogSum_term {w₁ : Nat.Primes → ℂ} {M σ : ℝ}
    (hw₁ : ∀ p : Nat.Primes, ‖w₁ p‖ ≤ M) (S : Finset Nat.Primes) (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes ↦
      if p ∈ S then (0 : ℂ) else w₁ p * ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)) := by
  have hprime : Summable (fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-σ)) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  refine Summable.of_norm_bounded (hprime.mul_left M) fun p ↦ ?_
  by_cases hpS : p ∈ S
  · simp only [hpS, ↓reduceIte, norm_zero]
    exact mul_nonneg ((norm_nonneg (w₁ p)).trans (hw₁ p)) (by positivity)
  · simp only [hpS, ↓reduceIte, norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hw₁ p) (by positivity)

/-- Discarding a finite set `S` of primes from `firstPrimeLogSum w₁ ∅ σ` on `σ > 1` subtracts
the finite sum `∑ p ∈ S, w₁(p) p^{-σ}`. -/
theorem firstPrimeLogSum_empty_sub_eq_sum {w₁ : Nat.Primes → ℂ} {M σ : ℝ}
    (hw₁ : ∀ p : Nat.Primes, ‖w₁ p‖ ≤ M) (S : Finset Nat.Primes) (hσ : 1 < σ) :
    firstPrimeLogSum w₁ ∅ σ - firstPrimeLogSum w₁ S σ =
      ∑ p ∈ S, w₁ p * ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  have hsum_empty := summable_firstPrimeLogSum_term hw₁ ∅ hσ
  have hsum_S := summable_firstPrimeLogSum_term hw₁ S hσ
  rw [firstPrimeLogSum, firstPrimeLogSum, ← hsum_empty.tsum_sub hsum_S]
  have hcongr :
      (fun p : Nat.Primes ↦
        (if p ∈ (∅ : Finset Nat.Primes) then (0 : ℂ)
          else w₁ p * ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)) -
        (if p ∈ S then (0 : ℂ) else w₁ p * ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ))) =
      (fun p : Nat.Primes ↦
        if p ∈ S then w₁ p * ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) else 0) := by
    ext p
    by_cases hpS : p ∈ S
    · simp only [Finset.notMem_empty, hpS, ↓reduceIte, sub_zero]
    · simp only [Finset.notMem_empty, hpS, ↓reduceIte, sub_self]
  rw [hcongr, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [hp, ↓reduceIte]
  · intro p hp
    simp only [hp, ↓reduceIte]

/-- Asymptotic logarithmic singularity `(σ - 1) * eulerLogSeries a S σ` differs from
`(σ - 1) * firstPrimeLogSum (fun p ↦ a p 1) ∅ σ` by `o(1)` as `σ → 1⁺`. -/
theorem tendsto_sub_one_mul_eulerLogSeries_sub_firstPrimeLogSum {a : Nat.Primes → ℕ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (ha₁ : ∀ p, ‖a p 1‖ ≤ M) (ha₂ : ∀ p k, ‖a p (k + 2)‖ ≤ M)
    (S : Finset Nat.Primes) :
    Filter.Tendsto
      (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ) * eulerLogSeries a S σ -
        ((σ - 1 : ℝ) : ℂ) * firstPrimeLogSum (fun p ↦ a p 1) ∅ σ)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have htail := tendsto_sub_one_mul_higherPowerLogTail hM ha₂ S
  have hsub_c : Filter.Tendsto (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have hc := (Complex.continuous_ofReal.tendsto 0).comp tendsto_sub_one_nhds_zero
    rw [Complex.ofReal_zero] at hc
    exact hc.congr fun _ ↦ rfl
  have hfin_zero : Filter.Tendsto
      (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ) * ∑ p ∈ S, a p 1 * ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    simpa only [zero_mul] using hsub_c.mul (tendsto_finset_sum_prime_rpow_one (fun p ↦ a p 1) S)
  have hdiff := htail.sub hfin_zero
  rw [sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hsplit := firstPrimeLogSum_empty_sub_eq_sum ha₁ S hσ
  have hS_eq : firstPrimeLogSum (fun p ↦ a p 1) S σ = firstPrimeLogSum (fun p ↦ a p 1) ∅ σ -
      ∑ p ∈ S, a p 1 * ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← hsplit]
    ring
  rw [eulerLogSeries_apply, hS_eq]
  ring

/-- `(σ - 1) * eulerLogSeries a S σ → c` iff `(σ - 1) * firstPrimeLogSum (fun p ↦ a p 1) ∅ σ → c`
as `σ → 1⁺`. -/
theorem tendsto_sub_one_mul_eulerLogSeries_iff_firstPrimeLogSum {a : Nat.Primes → ℕ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (ha₁ : ∀ p, ‖a p 1‖ ≤ M) (ha₂ : ∀ p k, ‖a p (k + 2)‖ ≤ M)
    (S : Finset Nat.Primes) (c : ℂ) :
    Filter.Tendsto (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ) * eulerLogSeries a S σ)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds c) ↔
      Filter.Tendsto (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ) * firstPrimeLogSum (fun p ↦ a p 1) ∅ σ)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds c) := by
  have hdiff := tendsto_sub_one_mul_eulerLogSeries_sub_firstPrimeLogSum hM ha₁ ha₂ S
  refine ⟨fun hS ↦ ?_, fun h0 ↦ ?_⟩
  · have h := hS.sub hdiff
    rw [sub_zero] at h
    exact h.congr fun _ ↦ by ring
  · have h := h0.add hdiff
    rw [add_zero] at h
    exact h.congr fun _ ↦ by ring

/-- Invariance of `(σ - 1) * eulerLogSeries a S σ → c` across any two finite sets `S₁, S₂`. -/
theorem tendsto_sub_one_mul_eulerLogSeries_iff_of_finset {a : Nat.Primes → ℕ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (ha₁ : ∀ p, ‖a p 1‖ ≤ M) (ha₂ : ∀ p k, ‖a p (k + 2)‖ ≤ M)
    (S₁ S₂ : Finset Nat.Primes) (c : ℂ) :
    Filter.Tendsto (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ) * eulerLogSeries a S₁ σ)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds c) ↔
      Filter.Tendsto (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ) * eulerLogSeries a S₂ σ)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds c) :=
  (tendsto_sub_one_mul_eulerLogSeries_iff_firstPrimeLogSum hM ha₁ ha₂ S₁ c).trans
    (tendsto_sub_one_mul_eulerLogSeries_iff_firstPrimeLogSum hM ha₁ ha₂ S₂ c).symm

/-- Power-series decomposition of `-log(1 - α p^{-σ})` for `‖α‖ ≤ 1` and `σ ≥ 3 / 4`. -/
theorem neg_log_inv_localEulerFactor_eq (p : Nat.Primes) {α : ℂ} (hα : ‖α‖ ≤ 1)
    {σ : ℝ} (hσ : 3 / 4 ≤ σ) :
    -Complex.log (1 - α * ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)) =
      α * ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) + ∑' k : ℕ,
        (α ^ (k + 2) / ((k + 2 : ℕ) : ℂ)) *
          ((((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ) : ℝ) : ℂ) := by
  set z : ℂ := α * ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)
  have hz : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [mul_le_mul hα (prime_rpow_neg_le_two_thirds p hσ) (by positivity) zero_le_one]
  have hhas := Complex.hasSum_taylorSeries_neg_log' hz
  rw [← hhas.tsum_eq, hhas.summable.tsum_eq_zero_add]
  have hhead : z ^ (0 + 1) / (((0 : ℕ) + 1 : ℂ)) = z := by norm_num
  rw [hhead]
  congr 1
  congr 1
  ext k
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
  have hrpow : ((((p : ℕ) : ℝ) ^ (-((k + 2 : ℕ) : ℝ) * σ) : ℝ) : ℂ) =
      ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) ^ (k + 2) := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
    congr 2
    ring
  rw [show k + 1 + 1 = k + 2 from rfl, mul_pow, hrpow]
  push_cast
  ring

/-- Exponentiating `eulerLogSeries a S` yields `HasPoleOrderAtOne · m` whenever
`firstPrimeLogSum (fun p ↦ a p 1) ∅ σ + m * log(σ - 1) → γ` as `σ → 1⁺`. -/
theorem hasPoleOrderAtOne_exp_eulerLogSeries_of_firstPrimeLogSum {a : Nat.Primes → ℕ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (ha₁ : ∀ p, ‖a p 1‖ ≤ M) (ha₂ : ∀ p k, ‖a p (k + 2)‖ ≤ M)
    (S : Finset Nat.Primes) (m : ℤ) (γ : ℂ)
    (hfirst : Filter.Tendsto
      (fun σ : ℝ ↦
        firstPrimeLogSum (fun p ↦ a p 1) ∅ σ + (m : ℂ) * ((Real.log (σ - 1) : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds γ)) :
    HasPoleOrderAtOne (fun σ : ℝ ↦ Complex.exp (eulerLogSeries a S σ)) m
      (Complex.exp (γ - (∑ p ∈ S, a p 1 * (((p : ℕ) : ℂ)⁻¹)) + higherPowerLogTail a S 1)) := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  have htail_lim : Filter.Tendsto (higherPowerLogTail a S)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (higherPowerLogTail a S 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (((continuousOn_higherPowerLogTail hM ha₂ S).continuousAt
        (Ici_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))).tendsto)
  have ht := tendsto_finset_sum_prime_rpow_one (fun p ↦ a p 1) S
  have hexp_lim := (Complex.continuous_exp.tendsto _).comp ((hfirst.sub ht).add htail_lim)
  refine hexp_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hsplit := firstPrimeLogSum_empty_sub_eq_sum ha₁ S hσ
  have hS_eq : firstPrimeLogSum (fun p ↦ a p 1) S σ = firstPrimeLogSum (fun p ↦ a p 1) ∅ σ -
      ∑ p ∈ S, a p 1 * ((((p : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← hsplit]
    ring
  have hzpow_exp : (((σ - 1 : ℝ) ^ m : ℝ) : ℂ) =
      Complex.exp ((m : ℂ) * ((Real.log (σ - 1) : ℝ) : ℂ)) := by
    have hreal : (σ - 1 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log (σ - 1)) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos (sub_pos.mpr hσ), mul_comm]
    rw [hreal, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_intCast]
  simp only [Function.comp_apply]
  rw [hzpow_exp, ← Complex.exp_add]
  congr 1
  rw [eulerLogSeries_apply, hS_eq]
  ring

/-! ### Part 4: Concrete `0`-axiom ground producers and sharpness counterexamples -/

/-- `(σ - 1)⁻¹` has simple pole order `1` with residue `1` at `σ = 1⁺`. -/
theorem hasPoleOrderAtOne_sub_one_inv :
    HasPoleOrderAtOne (fun σ : ℝ ↦ (((σ - 1 : ℝ) : ℂ))⁻¹) 1 1 := by
  refine ⟨one_ne_zero, (tendsto_const_nhds (x := (1 : ℂ))).congr' ?_⟩
  filter_upwards [eventually_sub_one_ne_zero] with σ hσ
  rw [zpow_one, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hσ)]

/-- Existential pole order `1` for `(σ - 1)⁻¹`. -/
theorem hasPoleOrder_sub_one_inv : HasPoleOrder (fun σ : ℝ ↦ (((σ - 1 : ℝ) : ℂ))⁻¹) 1 :=
  hasPoleOrderAtOne_sub_one_inv.hasPoleOrder

/-- For every integer `k : ℤ`, `(σ - 1)^{-k}` has pole order `k` with leading coefficient `1`. -/
theorem hasPoleOrderAtOne_sub_one_zpow (k : ℤ) :
    HasPoleOrderAtOne (fun σ : ℝ ↦ (((σ - 1 : ℝ) ^ (-k) : ℝ) : ℂ)) k 1 := by
  refine ⟨one_ne_zero, (tendsto_const_nhds (x := (1 : ℂ))).congr' ?_⟩
  filter_upwards [eventually_sub_one_ne_zero] with σ hσ
  rw [← Complex.ofReal_mul, ← zpow_add₀ hσ, add_neg_cancel, zpow_zero, Complex.ofReal_one]

/-- Existential pole order `k` for `(σ - 1)^{-k}`. -/
theorem hasPoleOrder_sub_one_zpow (k : ℤ) :
    HasPoleOrder (fun σ : ℝ ↦ (((σ - 1 : ℝ) ^ (-k) : ℝ) : ℂ)) k :=
  (hasPoleOrderAtOne_sub_one_zpow k).hasPoleOrder

/-- `(σ - 1)^2` has pole order `-2` with leading coefficient `1` at `σ = 1⁺`. -/
theorem hasPoleOrderAtOne_sub_one_sq :
    HasPoleOrderAtOne (fun σ : ℝ ↦ (((σ - 1 : ℝ) : ℂ)) ^ 2) (-2) 1 := by
  have hp := hasPoleOrderAtOne_sub_one_zpow (-2)
  have hcongr : (fun σ : ℝ ↦ (((σ - 1 : ℝ) ^ (-(-2 : ℤ)) : ℝ) : ℂ)) =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      (fun σ : ℝ ↦ (((σ - 1 : ℝ) : ℂ)) ^ 2) := by
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    dsimp only
    rw [neg_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.ofReal_pow]
  exact (HasPoleOrderAtOne.congr_eventually hcongr).mp hp

/-- Existential pole order `-2` for `(σ - 1)^2`. -/
theorem hasPoleOrder_sub_one_sq : HasPoleOrder (fun σ : ℝ ↦ (((σ - 1 : ℝ) : ℂ)) ^ 2) (-2) :=
  hasPoleOrderAtOne_sub_one_sq.hasPoleOrder

/-- Every nonzero constant function satisfies `IsRegularNonvanishingAtOne`. -/
theorem isRegularNonvanishingAtOne_const {c : ℂ} (hc : c ≠ 0) :
    IsRegularNonvanishingAtOne (fun _ : ℝ ↦ c) := ⟨hc, tendsto_const_nhds⟩

/-- Real-to-complex inclusion `σ ↦ (σ : ℂ)` satisfies `IsRegularNonvanishingAtOne`. -/
theorem isRegularNonvanishingAtOne_ofReal_id :
    IsRegularNonvanishingAtOne (fun σ : ℝ ↦ (σ : ℂ)) :=
  ⟨Complex.ofReal_ne_zero.mpr one_ne_zero,
    tendsto_nhdsWithin_of_tendsto_nhds (Complex.continuous_ofReal.tendsto 1)⟩

/-- Every degree-`1` local Euler factor `(1 - α p^{-σ})⁻¹` with `p ≥ 1` and `α ≠ p` satisfies
`IsRegularNonvanishingAtOne`. -/
theorem isRegularNonvanishingAtOne_localEulerFactor {p : ℕ} (hp : 1 ≤ p) {α : ℂ}
    (hα : α ≠ (p : ℂ)) : IsRegularNonvanishingAtOne (localEulerFactor p α) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp0_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : 1 - α * (((p : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    rw [Real.rpow_neg_one, Complex.ofReal_inv, Complex.ofReal_natCast]
    intro hzero
    have hmul := congr_arg (· * (p : ℂ)) (sub_eq_zero.mp hzero).symm
    simp only [mul_assoc, inv_mul_cancel₀ hp0_c, mul_one, one_mul] at hmul
    exact hα hmul
  have hcont_den : Continuous (fun σ : ℝ ↦ 1 - α * (((p : ℝ) ^ (-σ) : ℝ) : ℂ)) :=
    continuous_const.sub (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_pos_rpow hp_pos continuous_id.neg)))
  exact ⟨inv_ne_zero hden_ne,
    (tendsto_nhdsWithin_of_tendsto_nhds (hcont_den.tendsto 1)).inv₀ hden_ne⟩

/-- Every degree-`1` local Euler factor `(1 - α p^{-σ})⁻¹` with `p ≥ 1` and `‖α‖ < p` satisfies
`IsRegularNonvanishingAtOne`. -/
theorem isRegularNonvanishingAtOne_localEulerFactor_of_norm_lt {p : ℕ} (hp : 1 ≤ p) {α : ℂ}
    (hα : ‖α‖ < (p : ℝ)) : IsRegularNonvanishingAtOne (localEulerFactor p α) := by
  refine isRegularNonvanishingAtOne_localEulerFactor hp fun heq ↦ ?_
  rw [heq, Complex.norm_natCast] at hα
  exact lt_irrefl (p : ℝ) hα

/-- Riemann's zeta function restricted to `(1, ∞)` has integer pole order `1` with residue `1`. -/
theorem hasPoleOrderAtOne_riemannZeta :
    HasPoleOrderAtOne (fun σ : ℝ ↦ riemannZeta (σ : ℂ)) 1 1 := by
  refine ⟨one_ne_zero, ?_⟩
  have hmap : Filter.Tendsto (fun σ : ℝ ↦ (σ : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 1 ({1}ᶜ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [Complex.ofReal_one] using
        tendsto_nhdsWithin_of_tendsto_nhds (Complex.continuous_ofReal.tendsto 1)
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact fun heq ↦ ne_of_gt hσ (Complex.ofReal_inj.mp (heq.trans Complex.ofReal_one.symm))
  refine (riemannZeta_residue_one.comp hmap).congr fun σ ↦ ?_
  simp only [Function.comp_apply, zpow_one, Complex.ofReal_sub, Complex.ofReal_one]

/-- Existential pole order `1` for `riemannZeta` on `(1, ∞)`. -/
theorem hasPoleOrder_riemannZeta : HasPoleOrder (fun σ : ℝ ↦ riemannZeta (σ : ℂ)) 1 :=
  hasPoleOrderAtOne_riemannZeta.hasPoleOrder

/-- `riemannZeta` on `(1, ∞)` has no integer pole order other than `1`. -/
theorem not_hasPoleOrder_riemannZeta_of_ne_one {m : ℤ} (hm : m ≠ 1) :
    ¬ HasPoleOrder (fun σ : ℝ ↦ riemannZeta (σ : ℂ)) m :=
  fun h ↦ hm (h.unique hasPoleOrder_riemannZeta)

/-- Omitting any finite set `S` of primes from `riemannZeta` preserves pole order `1` and
multiplies the residue by `∏ p ∈ S, (1 - p⁻¹)`. -/
theorem hasPoleOrderAtOne_partialRiemannZeta (S : Finset Nat.Primes) :
    HasPoleOrderAtOne
      (partialEulerProduct (fun σ : ℝ ↦ riemannZeta (σ : ℂ))
        (fun p : Nat.Primes ↦ localEulerFactor p 1) S)
      1 (∏ p ∈ S, (1 - ((p : ℕ) : ℂ)⁻¹)) := by
  have hev :
      partialEulerProduct (fun σ : ℝ ↦ riemannZeta (σ : ℂ))
        (fun p : Nat.Primes ↦ localEulerFactor p 1) ∅
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)] (fun σ : ℝ ↦ riemannZeta (σ : ℂ)) :=
    Filter.Eventually.of_forall fun σ ↦ partialEulerProduct_empty _ _ σ
  have hbase := (HasPoleOrderAtOne.congr_eventually hev).mpr hasPoleOrderAtOne_riemannZeta
  have hstep := hasPoleOrderAtOne_partialEulerProduct_subset
    (Finset.empty_subset S) (fun p _ ↦ ?_) hbase
  · have hcoeff : (1 : ℂ) * (∏ p ∈ S \ ∅, (localEulerFactor (p : ℕ) 1 1)⁻¹) =
        ∏ p ∈ S, (1 - ((p : ℕ) : ℂ)⁻¹) := by
      rw [one_mul, Finset.sdiff_empty]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [localEulerFactor_apply, inv_inv, one_mul, Real.rpow_neg_one, Complex.ofReal_inv,
        Complex.ofReal_natCast]
    rwa [hcoeff] at hstep
  · have hp2 : 2 ≤ (p : ℕ) := p.prop.two_le
    refine isRegularNonvanishingAtOne_localEulerFactor_of_norm_lt (by omega) ?_
    rw [norm_one]
    exact_mod_cast p.prop.one_lt

/-- Existential pole order `1` for every partial Riemann zeta function omitting `S`. -/
theorem hasPoleOrder_partialRiemannZeta (S : Finset Nat.Primes) :
    HasPoleOrder
      (partialEulerProduct (fun σ : ℝ ↦ riemannZeta (σ : ℂ))
        (fun p : Nat.Primes ↦ localEulerFactor p 1) S) 1 :=
  (hasPoleOrderAtOne_partialRiemannZeta S).hasPoleOrder

/-- The identically zero function has no `HasPoleOrderAtOne` for any `(m, c)`. -/
theorem not_hasPoleOrderAtOne_zero_fun (m : ℤ) (c : ℂ) :
    ¬ HasPoleOrderAtOne (fun _ : ℝ ↦ (0 : ℂ)) m c := by
  intro ⟨hc, ht⟩
  have h0 : Filter.Tendsto (fun σ : ℝ ↦ (((σ - 1 : ℝ) ^ m : ℝ) : ℂ) * (0 : ℂ))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (0 : ℂ)))
  have hne : Filter.NeBot (nhdsWithin (1 : ℝ) (Set.Ioi 1)) := nhdsWithin_one_Ioi_neBot
  exact hc (tendsto_nhds_unique ht h0)

/-- The identically zero function has no integer pole order `m` at `σ = 1⁺`. -/
theorem not_hasPoleOrder_zero_fun (m : ℤ) : ¬ HasPoleOrder (fun _ : ℝ ↦ (0 : ℂ)) m :=
  fun ⟨c, hc⟩ ↦ not_hasPoleOrderAtOne_zero_fun m c hc

/-- `σ ↦ σ - 1` vanishes at `σ = 1` and therefore fails `IsRegularNonvanishingAtOne`. -/
theorem not_isRegularNonvanishingAtOne_sub_one :
    ¬ IsRegularNonvanishingAtOne (fun σ : ℝ ↦ ((σ - 1 : ℝ) : ℂ)) := by
  intro ⟨h1, _⟩
  dsimp only at h1
  rw [sub_self, Complex.ofReal_zero] at h1
  exact h1 rfl

/-- Bad dyadic Euler factor `L_2^{\mathrm{bad}}(σ) = (1 - 2^{1 - σ})⁻¹` vanishing in the
denominator at `σ = 1`. -/
noncomputable def badDyadicFactor (σ : ℝ) : ℂ := ((1 : ℂ) - (((2 : ℝ) ^ (1 - σ) : ℝ) : ℂ))⁻¹

/-- Evaluation formula for `badDyadicFactor`. -/
@[scoped simp] theorem badDyadicFactor_apply (σ : ℝ) :
    badDyadicFactor σ = ((1 : ℂ) - (((2 : ℝ) ^ (1 - σ) : ℝ) : ℂ))⁻¹ := rfl

/-- `badDyadicFactor` fails `IsRegularNonvanishingAtOne` at `σ = 1`. -/
theorem not_isRegularNonvanishingAtOne_badDyadicFactor :
    ¬ IsRegularNonvanishingAtOne badDyadicFactor := by
  intro ⟨h1, _⟩
  rw [badDyadicFactor_apply, sub_self, Real.rpow_zero, Complex.ofReal_one, sub_self, inv_zero] at h1
  exact h1 rfl

/-- `badDyadicFactor σ = (1 - 2^{1 - σ})⁻¹` has simple pole order `+1` at `σ = 1⁺` with nonzero
residue `(Real.log 2)⁻¹`. -/
theorem hasPoleOrderAtOne_badDyadicFactor :
    HasPoleOrderAtOne badDyadicFactor 1 (((Real.log 2)⁻¹ : ℝ) : ℂ) := by
  have hlog_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  refine ⟨Complex.ofReal_ne_zero.mpr (inv_ne_zero hlog_ne), ?_⟩
  let g : ℝ → ℝ := fun σ ↦ 1 - (2 : ℝ) ^ (1 - σ)
  have hg_eq : g = fun σ : ℝ ↦ 1 - Real.exp (Real.log 2 * (1 - σ)) := by
    ext σ
    simp only [g, Real.rpow_def_of_pos zero_lt_two]
  have hsub : HasDerivAt (fun σ : ℝ ↦ 1 - σ) (0 - 1) 1 :=
    (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))
  have hlin : HasDerivAt (fun σ : ℝ ↦ Real.log 2 * (1 - σ)) (Real.log 2 * (0 - 1)) 1 :=
    hsub.const_mul (Real.log 2)
  have hexp : HasDerivAt (fun σ : ℝ ↦ Real.exp (Real.log 2 * (1 - σ)))
      (Real.exp (Real.log 2 * (1 - 1)) * (Real.log 2 * (0 - 1))) 1 := hlin.exp
  have hd : HasDerivAt (fun σ : ℝ ↦ 1 - Real.exp (Real.log 2 * (1 - σ)))
      (0 - Real.exp (Real.log 2 * (1 - 1)) * (Real.log 2 * (0 - 1))) 1 :=
    (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hexp
  have hderiv_g : HasDerivAt g (Real.log 2) 1 := by
    rw [hg_eq]
    have hval : 0 - Real.exp (Real.log 2 * (1 - 1)) * (Real.log 2 * (0 - 1)) = Real.log 2 := by
      rw [sub_self, mul_zero, Real.exp_zero]
      ring
    rwa [hval] at hd
  have hslope : Filter.Tendsto (slope g 1) (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log 2)) :=
    tendsto_nhdsWithin_mono_left (fun σ (hσ : 1 < σ) ↦ ne_of_gt hσ)
      (hasDerivAt_iff_tendsto_slope.mp hderiv_g)
  have hg1 : g 1 = 0 := by simp only [g, sub_self, Real.rpow_zero]
  have hinv_c := (Complex.continuous_ofReal.tendsto (Real.log 2)⁻¹).comp (hslope.inv₀ hlog_ne)
  refine hinv_c.congr' ?_
  filter_upwards [eventually_sub_one_ne_zero] with σ _
  simp only [Function.comp_apply, slope_def_field, hg1, sub_zero, inv_div, badDyadicFactor_apply,
    g, zpow_one]
  push_cast
  ring

/-- Existential pole order `1` for `badDyadicFactor`. -/
theorem hasPoleOrder_badDyadicFactor : HasPoleOrder badDyadicFactor 1 :=
  hasPoleOrderAtOne_badDyadicFactor.hasPoleOrder

/-- Multiplying any `F` of pole order `m` by `badDyadicFactor` shifts its pole order to `m + 1`. -/
theorem hasPoleOrderAtOne_mul_badDyadicFactor {F : ℝ → ℂ} {m : ℤ} {c : ℂ}
    (hF : HasPoleOrderAtOne F m c) :
    HasPoleOrderAtOne (fun σ : ℝ ↦ F σ * badDyadicFactor σ) (m + 1)
      (c * (((Real.log 2)⁻¹ : ℝ) : ℂ)) :=
  hF.mul hasPoleOrderAtOne_badDyadicFactor

/-- Multiplying any `F` of pole order `m` by `badDyadicFactor` destroys pole order `m`. -/
theorem not_hasPoleOrder_mul_badDyadicFactor_self {F : ℝ → ℂ} {m : ℤ}
    (hF : HasPoleOrder F m) : ¬ HasPoleOrder (fun σ : ℝ ↦ F σ * badDyadicFactor σ) m := by
  intro hbad
  have heq : m = m + 1 := hbad.unique (hF.mul hasPoleOrder_badDyadicFactor)
  omega

/-- Continuous local inverse factor `1 - 2^{1 - σ}` vanishing at `σ = 1`. -/
noncomputable def vanishingDyadicInvFactor (σ : ℝ) : ℂ := (1 : ℂ) - (((2 : ℝ) ^ (1 - σ) : ℝ) : ℂ)

/-- Evaluation formula for `vanishingDyadicInvFactor`. -/
@[scoped simp] theorem vanishingDyadicInvFactor_apply (σ : ℝ) :
    vanishingDyadicInvFactor σ = (1 : ℂ) - (((2 : ℝ) ^ (1 - σ) : ℝ) : ℂ) := rfl

/-- `vanishingDyadicInvFactor` is continuous at `σ = 1⁺`. -/
theorem tendsto_vanishingDyadicInvFactor_one :
    Filter.Tendsto vanishingDyadicInvFactor
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (vanishingDyadicInvFactor 1)) := by
  have hcont : Continuous vanishingDyadicInvFactor :=
    continuous_const.sub (Complex.continuous_ofReal.comp
      (continuous_pos_rpow zero_lt_two (continuous_const.sub continuous_id)))
  exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 1)

/-- `vanishingDyadicInvFactor` vanishes at `σ = 1`, violating only `L_loc v 1 ≠ 0`. -/
theorem vanishingDyadicInvFactor_one_eq_zero : vanishingDyadicInvFactor 1 = 0 := by
  rw [vanishingDyadicInvFactor_apply, sub_self, Real.rpow_zero, Complex.ofReal_one, sub_self]

/-- Removing a bad place carrying `vanishingDyadicInvFactor` shifts `riemannZeta` to order `2`. -/
theorem hasPoleOrderAtOne_partialRiemannZeta_with_badDyadic :
    HasPoleOrderAtOne
      (partialEulerProduct (fun σ : ℝ ↦ riemannZeta (σ : ℂ))
        (fun _ : Fin 1 ↦ vanishingDyadicInvFactor) ({0} : Finset (Fin 1)))
      2 (((Real.log 2)⁻¹ : ℝ) : ℂ) := by
  have hprod := hasPoleOrderAtOne_mul_badDyadicFactor hasPoleOrderAtOne_riemannZeta
  rw [show (1 : ℤ) + 1 = 2 from rfl, one_mul] at hprod
  have hev : (fun σ : ℝ ↦ riemannZeta (σ : ℂ) * badDyadicFactor σ) =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      partialEulerProduct (fun σ : ℝ ↦ riemannZeta (σ : ℂ))
        (fun _ : Fin 1 ↦ vanishingDyadicInvFactor) ({0} : Finset (Fin 1)) := by
    refine Filter.Eventually.of_forall fun σ ↦ ?_
    simp only [partialEulerProduct_apply, Finset.prod_singleton, vanishingDyadicInvFactor_apply,
      badDyadicFactor_apply]
  exact (HasPoleOrderAtOne.congr_eventually hev).mp hprod

/-- Sharpness of `L_loc v 1 ≠ 0`: removing `vanishingDyadicInvFactor` destroys pole order `1`. -/
theorem not_hasPoleOrder_one_partialRiemannZeta_with_badDyadic :
    ¬ HasPoleOrder
      (partialEulerProduct (fun σ : ℝ ↦ riemannZeta (σ : ℂ))
        (fun _ : Fin 1 ↦ vanishingDyadicInvFactor) ({0} : Finset (Fin 1))) 1 := by
  intro h1
  have h2 := hasPoleOrderAtOne_partialRiemannZeta_with_badDyadic.hasPoleOrder
  have heq : (1 : ℤ) = 2 := h1.unique h2
  omega

end Automorphic.PrimeDirichletPole
