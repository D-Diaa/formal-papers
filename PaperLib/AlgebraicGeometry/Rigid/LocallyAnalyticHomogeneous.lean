module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Analysis.Normed.Ring.LogGauge.Basic
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.NumberTheory.Padics.LogGauge
public import TauCeti.NumberTheory.Padics.WeightSpace.Basic
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.TateAlgebra

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.NumberTheory.Padics.CongruenceQuotients
import TauCeti.RingTheory.PowerSeries.Geometric
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann

/-!
# Real Valuation on $\mathbb{C}_p$, Disjoint Ball Covers, and Pilloni's Rigidity Lemma

This module develops the canonical real additive valuation on $\mathbb{C}_p$, disjoint closed-ball
covers of $\mathbb{Z}_p^\times (1 + p^u \mathcal{O}_{\mathbb{C}_p})$, ball-analyticity and
locally analytic $p$-adic weights over `TauCeti`, Pilloni's rigidity lemma, one-dimensionality and
unique analytic continuation of homogeneous ball-analytic sections, and algebraic/cyclotomic
witnesses.

## Main declarations

- `PaperLib.PadicComplex.addVal`, `PaperLib.AlgebraicGeometry.padicUnitsNeighborhood`: real
  additive valuation $v_p(p) = 1$ on $\mathbb{C}_p$ and tubular neighborhoods
  $\mathbb{Z}_p^\times (1 + p^u \mathcal{O}_{\mathbb{C}_p})$.
- `PaperLib.AlgebraicGeometry.IsBallAnalyticAt`,
  `PaperLib.WeightSpace.IsLocallyAnalyticAtLevel`,
  `PaperLib.WeightSpace.IsAnalyticWeight`: closed-ball restricted power-series analyticity and
  locally analytic / analytic $p$-adic weights.
- `PaperLib.WeightSpace.eq_eval_one_mul_of_homogeneous_ballAnalytic`,
  `PaperLib.WeightSpace.eq_eval_one_mul_of_inv_homogeneous_ballAnalytic`: Pilloni's rigidity lemma
  (standard and inverse-action variants).
- `PaperLib.WeightSpace.homogeneousBallAnalyticSubmodule`,
  `PaperLib.WeightSpace.homogeneousBallAnalyticEvalOneEquiv`,
  `PaperLib.WeightSpace.finrank_homogeneousBallAnalyticSubmodule`,
  `PaperLib.WeightSpace.existsUnique_analyticContinuation_of_homogeneousBallAnalytic`:
  one-dimensionality and unique analytic continuation of homogeneous ball-analytic sections.
- `PaperLib.WeightSpace.isLocallyAnalyticAtLevel_inclusion_pow`,
  `PaperLib.WeightSpace.isAnalyticWeight_inclusion_pow`,
  `PaperLib.WeightSpace.exists_locallyAnalytic_gt_depth_not_at_depth`,
  `PaperLib.WeightSpace.exists_not_isAnalyticWeight`: algebraic and cyclotomic level witnesses.
-/

public section

open Filter Topology
open scoped Topology

private lemma norm_inv_sub_inv_of_norm_eq_one {K : Type*} [NormedField K] {x y : K}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖x⁻¹ - y⁻¹‖ = ‖x - y‖ := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact one_ne_zero)
  rw [show x⁻¹ - y⁻¹ = -(x⁻¹ * y⁻¹ * (x - y)) by field_simp [hx0, hy0]; ring, norm_neg, norm_mul,
    norm_mul, norm_inv, norm_inv, hx, hy, inv_one, one_mul, one_mul]

private lemma norm_algebraMap_padicUnit {p : ℕ} [Fact p.Prime] (a : ℤ_[p]ˣ) :
    ‖algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])‖ = 1 := by
  rw [norm_algebraMap', ← PadicInt.norm_def, PadicInt.norm_units a]

private lemma algebraMap_padicUnit_mul {p : ℕ} [Fact p.Prime] (a b : ℤ_[p]ˣ) :
    algebraMap ℚ_[p] ℂ_[p] ((((a * b : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) =
      algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p]) *
        algebraMap ℚ_[p] ℂ_[p] ((b : ℤ_[p]) : ℚ_[p]) := by simp [Units.val_mul]

private lemma algebraMap_padicUnit_inv {p : ℕ} [Fact p.Prime] (a : ℤ_[p]ˣ) :
    algebraMap ℚ_[p] ℂ_[p] (((a⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) =
      (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p]))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← algebraMap_padicUnit_mul, inv_mul_cancel, Units.val_one, PadicInt.coe_one, map_one]

/-! ### 1. Canonical Real Additive Valuation on $\mathbb{C}_p$ -/

namespace PaperLib.PadicComplex

variable (p : ℕ) [Fact p.Prime]

/-- The canonical multiplicative pseudo-uniformizer `p` in `ℂ_[p]`, of norm `p⁻¹`. -/
@[expose] noncomputable def pseudoUniformizer : TauCeti.NormedRing.PseudoUniformizer ℂ_[p] :=
  TauCeti.NormedRing.PseudoUniformizer.ofAlgebraMap (K := ℚ_[p]) (A := ℂ_[p])
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) Padic.norm_p_lt_one

/-- The canonical real-valued additive valuation on `ℂ_[p]` normalized by `addVal p p = 1`. -/
@[expose] noncomputable def addVal : AddValuation ℂ_[p] (WithTop ℝ) :=
  (pseudoUniformizer p).addValuation

/-- Definitional formula for `PaperLib.PadicComplex.addVal`. -/
theorem addVal_def : addVal p = (pseudoUniformizer p).addValuation := rfl

@[simp, grind =]
theorem norm_unit_pseudoUniformizer : ‖((pseudoUniformizer p).unit : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  simp [pseudoUniformizer]

/-- The uniformizer `p` has valuation `1` under `PaperLib.PadicComplex.addVal p`. -/
@[simp, grind =]
theorem addVal_p : addVal p (p : ℂ_[p]) = 1 := by
  simpa [addVal, pseudoUniformizer] using (pseudoUniformizer p).logGauge_unit

variable {p}

/-- On nonzero elements of `ℂ_[p]`, `addVal p x = -Real.logb p ‖x‖`. -/
theorem addVal_apply_of_ne_zero {x : ℂ_[p]} (hx : x ≠ 0) :
    addVal p x = ((-Real.logb (p : ℝ) ‖x‖ : ℝ) : WithTop ℝ) := by
  rw [addVal_def, TauCeti.NormedRing.PseudoUniformizer.addValuation_apply,
    TauCeti.NormedRing.PseudoUniformizer.logGauge_of_norm_ne_zero (norm_ne_zero_iff.mpr hx),
    norm_unit_pseudoUniformizer, WithTop.coe_inj, Real.logb, Real.logb, Real.log_inv, div_neg]

/-- Norm recovery from `PaperLib.PadicComplex.addVal`: `‖x‖ = p ^ (-(addVal p x).untop₀)` for
`x ≠ 0`. -/
theorem norm_eq_rpow_neg_addVal {x : ℂ_[p]} (hx : x ≠ 0) :
    ‖x‖ = (p : ℝ) ^ (-(addVal p x).untop₀) := by
  rw [addVal_apply_of_ne_zero hx, WithTop.untop₀_coe, neg_neg,
    Real.rpow_logb (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
      (by exact_mod_cast (Fact.out : p.Prime).ne_one) (norm_pos_iff.mpr hx)]

@[simp, grind =]
theorem addVal_nonneg_iff_norm_le_one {x : ℂ_[p]} : 0 ≤ addVal p x ↔ ‖x‖ ≤ 1 := by
  rw [addVal_def, TauCeti.NormedRing.PseudoUniformizer.addValuation_apply,
    TauCeti.NormedRing.PseudoUniformizer.logGauge_nonneg_iff]

/-- `(u : WithTop ℝ) ≤ addVal p x` if and only if `‖x‖ ≤ p ^ (-u)`. -/
theorem addVal_ge_iff_norm_le {x : ℂ_[p]} {u : ℝ} :
    (u : WithTop ℝ) ≤ addVal p x ↔ ‖x‖ ≤ (p : ℝ) ^ (-u) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [addVal_def, TauCeti.NormedRing.PseudoUniformizer.addValuation_apply,
    TauCeti.NormedRing.PseudoUniformizer.coe_le_logGauge_iff,
    norm_unit_pseudoUniformizer, Real.inv_rpow hp0, Real.rpow_neg hp0]

/-- `PaperLib.PadicComplex.addVal p` extends `TauCeti.padicRealValuation p` along
`ℚ_[p] → ℂ_[p]`. -/
theorem addVal_algebraMap_padic (x : ℚ_[p]) :
    addVal p (algebraMap ℚ_[p] ℂ_[p] x) = TauCeti.padicRealValuation p x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hax : algebraMap ℚ_[p] ℂ_[p] x ≠ 0 := by simpa only [ne_eq, map_eq_zero] using hx
    rw [addVal_apply_of_ne_zero hax, norm_algebraMap', TauCeti.padicRealValuation_eq_map,
      Padic.addValuation.apply hx, WithTop.map_coe, WithTop.coe_inj,
      Padic.norm_eq_zpow_neg_valuation hx, ← Real.rpow_intCast,
      Real.logb_rpow (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
        (by exact_mod_cast (Fact.out : p.Prime).ne_one), Int.cast_neg, neg_neg]

/-- `PaperLib.PadicComplex.addVal p` on `ℤ_[p]` agrees with `TauCeti.padicRealValuation p` and is
nonnegative. -/
theorem addVal_algebraMap_padicInt (x : ℤ_[p]) :
    addVal p (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) = TauCeti.padicRealValuation p (x : ℚ_[p]) ∧
      0 ≤ addVal p (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) :=
  ⟨addVal_algebraMap_padic (x : ℚ_[p]), by
    rw [addVal_nonneg_iff_norm_le_one, norm_algebraMap']; exact x.norm_le_one⟩

@[simp, grind =]
theorem addVal_algebraMap_padicUnits (a : ℤ_[p]ˣ) :
    addVal p (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) = 0 := by
  have ha : algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_algebraMap_padicUnit]; exact one_ne_zero)
  rw [addVal_apply_of_ne_zero ha, norm_algebraMap_padicUnit, Real.logb_one, neg_zero]; rfl

end PaperLib.PadicComplex

/-! ### 2. Disjoint Ball Covers of $\mathbb{Z}_p^\times (1 + p^u \mathcal{O}_{\mathbb{C}_p})$ -/

namespace PaperLib.AlgebraicGeometry

section UnitsNeighborhood

variable (p : ℕ) [Fact p.Prime]

/-- The $p^{-u}$-neighborhood $\mathbb{Z}_p^\times (1 + p^u \mathcal{O}_{\mathbb{C}_p})$ of
$\mathbb{Z}_p^\times$ inside $\mathbb{C}_p$. -/
@[expose] def padicUnitsNeighborhood (u : ℝ) : Set ℂ_[p] :=
  {z : ℂ_[p] | ∃ a : ℤ_[p]ˣ, ‖z - algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-u)}

variable {p}

theorem mem_padicUnitsNeighborhood_iff {u : ℝ} {z : ℂ_[p]} :
    z ∈ padicUnitsNeighborhood p u ↔
      ∃ a : ℤ_[p]ˣ, ‖z - algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-u) := Iff.rfl

/-- Every `p`-adic unit lies in `padicUnitsNeighborhood p u` for every real `u`. -/
theorem algebraMap_padicUnits_mem_padicUnitsNeighborhood (u : ℝ) (a : ℤ_[p]ˣ) :
    algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p]) ∈ padicUnitsNeighborhood p u :=
  ⟨a, by rw [sub_self, norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg p) _⟩

/-- `1 ∈ padicUnitsNeighborhood p u` for every real `u`. -/
theorem one_mem_padicUnitsNeighborhood (u : ℝ) : (1 : ℂ_[p]) ∈ padicUnitsNeighborhood p u := by
  simpa using algebraMap_padicUnits_mem_padicUnitsNeighborhood (p := p) u 1

/-- `padicUnitsNeighborhood p u` is antitone in `u`. -/
theorem padicUnitsNeighborhood_antitone {u v : ℝ} (h : u ≤ v) :
    padicUnitsNeighborhood p v ⊆ padicUnitsNeighborhood p u := fun _ ⟨a, ha⟩ ↦
  ⟨a, ha.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).one_le)
    (neg_le_neg h))⟩

/-- `padicUnitsNeighborhood p u` is closed under multiplication by `ℤ_[p]ˣ` for every `u : ℝ`. -/
theorem padicUnitsNeighborhood_mul_mem {u : ℝ} (b : ℤ_[p]ˣ) {z : ℂ_[p]}
    (hz : z ∈ padicUnitsNeighborhood p u) :
    algebraMap ℚ_[p] ℂ_[p] ((b : ℤ_[p]) : ℚ_[p]) * z ∈ padicUnitsNeighborhood p u := by
  obtain ⟨a, ha⟩ := hz; refine ⟨b * a, ?_⟩
  rwa [algebraMap_padicUnit_mul, ← mul_sub, norm_mul, norm_algebraMap_padicUnit b, one_mul]

/-- For `u > 0`, every element of `padicUnitsNeighborhood p u` has norm `1`. -/
theorem norm_eq_one_of_mem_padicUnitsNeighborhood {u : ℝ} (hu : 0 < u) {z : ℂ_[p]}
    (hz : z ∈ padicUnitsNeighborhood p u) : ‖z‖ = 1 := by
  obtain ⟨a, ha⟩ := hz
  have hlt : ‖z - algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])‖ <
      ‖algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])‖ := by
    rw [norm_algebraMap_padicUnit a]
    exact ha.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (Fact.out : p.Prime).one_lt) (neg_lt_zero.mpr hu))
  have hadd := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rwa [sub_add_cancel, max_eq_right hlt.le, norm_algebraMap_padicUnit a] at hadd

/-- For `u > 0`, `0 ∉ padicUnitsNeighborhood p u`. -/
theorem zero_notMem_padicUnitsNeighborhood {u : ℝ} (hu : 0 < u) :
    (0 : ℂ_[p]) ∉ padicUnitsNeighborhood p u := fun h0 ↦ (zero_ne_one (α := ℝ)) <| by
  simpa [norm_zero] using norm_eq_one_of_mem_padicUnitsNeighborhood hu h0

/-- For `u > 0`, `padicUnitsNeighborhood p u` is closed under inversion `z ↦ z⁻¹`. -/
theorem inv_mem_padicUnitsNeighborhood {u : ℝ} (hu : 0 < u) {z : ℂ_[p]}
    (hz : z ∈ padicUnitsNeighborhood p u) : z⁻¹ ∈ padicUnitsNeighborhood p u := by
  obtain ⟨a, ha⟩ := hz; refine ⟨a⁻¹, ?_⟩
  rwa [algebraMap_padicUnit_inv, norm_inv_sub_inv_of_norm_eq_one
    (norm_eq_one_of_mem_padicUnitsNeighborhood hu ⟨a, ha⟩) (norm_algebraMap_padicUnit a)]

/-- For `c ≥ 1`, any section `x : (ZMod (p ^ c))ˣ → ℤ_[p]ˣ` of reduction modulo `p ^ c`, and
`u > c - 1`, distinct lifts satisfy `‖x l - x l'‖ > p ^ (-u)`. -/
theorem rpow_neg_lt_norm_sub_of_section {c : ℕ} (hc : 1 ≤ c)
    (x : (ZMod (p ^ c))ˣ → ℤ_[p]ˣ) (hx : ∀ l, PadicInt.unitsToZModPow c (x l) = l)
    {u : ℝ} (hu : (c : ℝ) - 1 < u) {l l' : (ZMod (p ^ c))ˣ} (hne : l ≠ l') :
    (p : ℝ) ^ (-u) <
      ‖algebraMap ℚ_[p] ℂ_[p] ((x l : ℤ_[p]) : ℚ_[p]) -
        algebraMap ℚ_[p] ℂ_[p] ((x l' : ℤ_[p]) : ℚ_[p])‖ := by
  have hnotmem : (x l)⁻¹ * x l' ∉ TauCeti.unitsPrincipal p c := by
    rw [← TauCeti.unitsToZModPow_eq_iff, hx l, hx l']; exact hne
  rw [TauCeti.mem_unitsPrincipal_iff_norm, not_le] at hnotmem
  have hmul : ‖(x l : ℤ_[p]) - (x l' : ℤ_[p])‖ = ‖(((x l)⁻¹ * x l' : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ := by
    rw [show ((((x l)⁻¹ * x l' : ℤ_[p]ˣ) : ℤ_[p]) - 1 : ℤ_[p]) =
        (((x l)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((x l' : ℤ_[p]) - (x l : ℤ_[p])) by
        simp [Units.val_mul, mul_sub], norm_mul, PadicInt.norm_units, one_mul, norm_sub_rev]
  have hdiff_ne : (x l : ℤ_[p]) - (x l' : ℤ_[p]) ≠ 0 := fun h0 ↦
    hne (by rw [← hx l, ← hx l', Units.ext (sub_eq_zero.mp h0)])
  have hnorm_eq := PadicInt.norm_eq_zpow_neg_valuation hdiff_ne
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set v : ℕ := ((x l : ℤ_[p]) - (x l' : ℤ_[p])).valuation
  have hvlt : v < c := by
    have := (zpow_lt_zpow_iff_right₀ hp1).mp
      (show (p : ℝ) ^ (-(c : ℤ)) < (p : ℝ) ^ (-(v : ℤ)) by rwa [← hnorm_eq, hmul]); omega
  have hvle : (v : ℝ) ≤ (c : ℝ) - 1 := by
    have hcast : (v : ℝ) ≤ ((c - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : v ≤ c - 1)
    rwa [Nat.cast_sub hc, Nat.cast_one] at hcast
  rw [← map_sub, norm_algebraMap', ← PadicInt.coe_sub, ← PadicInt.norm_def, hnorm_eq,
    ← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)

/-- **Pairwise disjointness of closed balls around a lift of $(\mathbb{Z}/p^c\mathbb{Z})^\times$.**
For `c ≥ 1`, any section `x : (ZMod (p ^ c))ˣ → ℤ_[p]ˣ` of reduction modulo `p ^ c`, and any
`u > c - 1`, the closed balls $\bar B(x_l, p^{-u})$ in $\mathbb{C}_p$ are pairwise disjoint. -/
theorem pairwise_disjoint_closedBall_padicUnitsSection {c : ℕ} (hc : 1 ≤ c)
    (x : (ZMod (p ^ c))ˣ → ℤ_[p]ˣ) (hx : ∀ l, PadicInt.unitsToZModPow c (x l) = l)
    {u : ℝ} (hu : (c : ℝ) - 1 < u) :
    Pairwise (Function.onFun Disjoint fun l : (ZMod (p ^ c))ˣ ↦
      Metric.closedBall (algebraMap ℚ_[p] ℂ_[p] ((x l : ℤ_[p]) : ℚ_[p])) ((p : ℝ) ^ (-u))) := by
  intro l l' hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
  intro z hzl hzl'; rw [Metric.mem_closedBall] at hzl hzl'
  refine (rpow_neg_lt_norm_sub_of_section hc x hx hu hne).not_ge ?_
  rw [← dist_eq_norm]
  exact (IsUltrametricDist.dist_triangle_max _ z _).trans (max_le (by rwa [dist_comm]) hzl')

/-- The union of closed balls around lifted centers lies inside `padicUnitsNeighborhood p u`. -/
theorem iUnion_closedBall_subset_padicUnitsNeighborhood {c : ℕ}
    (x : (ZMod (p ^ c))ˣ → ℤ_[p]ˣ) (u : ℝ) :
    (⋃ l : (ZMod (p ^ c))ˣ,
      Metric.closedBall (algebraMap ℚ_[p] ℂ_[p] ((x l : ℤ_[p]) : ℚ_[p])) ((p : ℝ) ^ (-u))) ⊆
      padicUnitsNeighborhood p u := fun _ hz ↦ by
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hz
  exact ⟨x l, by rwa [Metric.mem_closedBall, dist_eq_norm] at hl⟩

/-- For any `u ≤ c` and any section `x : (ZMod (p ^ c))ˣ → ℤ_[p]ˣ` of reduction modulo `p ^ c`,
`padicUnitsNeighborhood p u` equals $\bigcup_l \bar B(x_l, p^{-u})$. -/
theorem padicUnitsNeighborhood_eq_iUnion_closedBall {c : ℕ}
    (x : (ZMod (p ^ c))ˣ → ℤ_[p]ˣ) (hx : ∀ l, PadicInt.unitsToZModPow c (x l) = l)
    {u : ℝ} (huc : u ≤ c) :
    padicUnitsNeighborhood p u =
      ⋃ l : (ZMod (p ^ c))ˣ,
        Metric.closedBall (algebraMap ℚ_[p] ℂ_[p] ((x l : ℤ_[p]) : ℚ_[p])) ((p : ℝ) ^ (-u)) := by
  refine Set.Subset.antisymm ?_ (iUnion_closedBall_subset_padicUnitsNeighborhood x u)
  intro z ⟨a, ha⟩; set l : (ZMod (p ^ c))ˣ := PadicInt.unitsToZModPow c a
  refine Set.mem_iUnion.mpr ⟨l, ?_⟩; rw [Metric.mem_closedBall, dist_eq_norm]
  have hmem : ‖(((x l)⁻¹ * a : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(c : ℤ)) :=
    TauCeti.mem_unitsPrincipal_iff_norm.mp (by rw [← TauCeti.unitsToZModPow_eq_iff, hx l])
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hax : ‖algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p]) -
      algebraMap ℚ_[p] ℂ_[p] ((x l : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-u) := by
    rw [← map_sub, norm_algebraMap', ← PadicInt.coe_sub, ← PadicInt.norm_def,
      show (a : ℤ_[p]) - (x l : ℤ_[p]) = (x l : ℤ_[p]) * ((((x l)⁻¹ * a : ℤ_[p]ˣ) : ℤ_[p]) - 1) by
        simp [Units.val_mul, mul_sub], norm_mul, PadicInt.norm_units, one_mul]
    calc ‖(((x l)⁻¹ * a : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(c : ℤ)) := hmem
      _ = (p : ℝ) ^ (-(c : ℝ)) := by rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
      _ ≤ (p : ℝ) ^ (-u) := Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg huc)
  rw [show z - algebraMap ℚ_[p] ℂ_[p] ((x l : ℤ_[p]) : ℚ_[p]) =
    (z - algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) +
      (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p]) -
        algebraMap ℚ_[p] ℂ_[p] ((x l : ℤ_[p]) : ℚ_[p])) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hax)

end UnitsNeighborhood

/-! ### 3. Ball-Analytic Functions and Restricted Power-Series Substitution -/

section BallAnalytic

/-- A function $f \colon R \to R$ is *ball-analytic at $a$ of radius $r$* if it agrees on
$\|z - a\| \le r$ with the evaluation of a power series restricted at $r$. -/
@[expose] def IsBallAnalyticAt {R : Type*} [NormedCommRing R] (f : R → R) (a : R) (r : ℝ) : Prop :=
  ∃ g : PowerSeries R, g.IsRestricted r ∧ ∀ z : R, ‖z - a‖ ≤ r → f z = g.evalAt (z - a)

@[grind =]
theorem isBallAnalyticAt_iff {R : Type*} [NormedCommRing R] {f : R → R} {a : R} {r : ℝ} :
    IsBallAnalyticAt f a r ↔
      ∃ g : PowerSeries R, g.IsRestricted r ∧ ∀ z : R, ‖z - a‖ ≤ r → f z = g.evalAt (z - a) :=
  Iff.rfl

section BallAnalyticBasic

variable {R : Type*} [NormedCommRing R]

/-- Ball-analyticity passes to smaller nonnegative radii. -/
theorem IsBallAnalyticAt.mono {f : R → R} {a : R} {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (hle : r₁ ≤ r₂)
    (hf : IsBallAnalyticAt f a r₂) : IsBallAnalyticAt f a r₁ := by
  obtain ⟨g, hg, hfg⟩ := hf
  refine ⟨g, TauCeti.PowerSeries.isRestricted_of_abs_le hg ?_, fun z hz ↦ hfg z (hz.trans hle)⟩
  rwa [abs_of_nonneg h0, abs_of_nonneg (h0.trans hle)]

/-- Every constant function is ball-analytic at every point and radius. -/
theorem isBallAnalyticAt_const (c a : R) (r : ℝ) : IsBallAnalyticAt (fun _ ↦ c) a r :=
  ⟨PowerSeries.C c, PowerSeries.isRestricted_C r c, fun _ _ ↦ by simp⟩

/-- Every monomial `z ↦ z ^ k` is ball-analytic at every point and radius. -/
theorem isBallAnalyticAt_pow (k : ℕ) (a : R) (r : ℝ) :
    IsBallAnalyticAt (fun z : R ↦ z ^ k) a r := by
  refine ⟨((Polynomial.X + Polynomial.C a) ^ k : Polynomial R),
    TauCeti.PowerSeries.isRestricted_polynomial _, fun z _ ↦ ?_⟩
  rw [PowerSeries.evalAt_coe, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, sub_add_cancel]

/-- Scaling pulls back ball-analyticity from `c * a` of radius `‖c‖ * r` to `a` of radius `r`. -/
theorem IsBallAnalyticAt.comp_mul_left {f : R → R} {c a : R} {r : ℝ}
    (hf : IsBallAnalyticAt f (c * a) (‖c‖ * r)) : IsBallAnalyticAt (fun z ↦ f (c * z)) a r := by
  obtain ⟨g, hg, hfg⟩ := hf
  refine ⟨PowerSeries.rescale c g, hg.rescale, fun z hz ↦ ?_⟩
  have hcz : ‖c * z - c * a‖ ≤ ‖c‖ * r := by
    rw [← mul_sub]
    exact (norm_mul_le c (z - a)).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg c))
  dsimp only; rw [hfg (c * z) hcz, PowerSeries.evalAt_rescale, smul_eq_mul, mul_sub]

variable [IsUltrametricDist R] [CompleteSpace R]

/-- Pointwise sum of ball-analytic functions is ball-analytic. -/
theorem IsBallAnalyticAt.add {f₁ f₂ : R → R} {a : R} {r : ℝ}
    (hf₁ : IsBallAnalyticAt f₁ a r) (hf₂ : IsBallAnalyticAt f₂ a r) :
    IsBallAnalyticAt (fun z ↦ f₁ z + f₂ z) a r := by
  obtain ⟨g₁, hg₁, h₁⟩ := hf₁; obtain ⟨g₂, hg₂, h₂⟩ := hf₂
  exact ⟨g₁ + g₂, hg₁.add hg₂, fun z hz ↦ by simp only [hg₁.evalAt_add hg₂ hz, h₁ z hz, h₂ z hz]⟩

/-- Constant scalar multiple of a ball-analytic function is ball-analytic. -/
theorem IsBallAnalyticAt.const_mul (c : R) {f : R → R} {a : R} {r : ℝ}
    (hf : IsBallAnalyticAt f a r) : IsBallAnalyticAt (fun z ↦ c * f z) a r := by
  obtain ⟨g, hg, hfg⟩ := hf
  refine ⟨c • g, ?_, fun z hz ↦ by dsimp only; rw [hg.evalAt_smul c hz, smul_eq_mul, hfg z hz]⟩
  rw [show c • g = PowerSeries.C c * g by ext n; simp]
  exact (PowerSeries.isRestricted_C r c).mul hg

/-- Pointwise product of ball-analytic functions is ball-analytic. -/
theorem IsBallAnalyticAt.mul {f₁ f₂ : R → R} {a : R} {r : ℝ}
    (hf₁ : IsBallAnalyticAt f₁ a r) (hf₂ : IsBallAnalyticAt f₂ a r) :
    IsBallAnalyticAt (fun z ↦ f₁ z * f₂ z) a r := by
  obtain ⟨g₁, hg₁, h₁⟩ := hf₁; obtain ⟨g₂, hg₂, h₂⟩ := hf₂
  exact ⟨g₁ * g₂, hg₁.mul hg₂, fun z hz ↦ by simp only [hg₁.evalAt_mul hg₂ hz, h₁ z hz, h₂ z hz]⟩

end BallAnalyticBasic

section RestrictedSubst

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private lemma norm_coeff_pow_mul_pow_le {h : PowerSeries K} {r : ℝ} (hr : 0 < r)
    (hh : h.IsRestricted r) (hnorm : ∀ n, ‖h.coeff n‖ * r ^ n ≤ r) (k n : ℕ) :
    ‖(h ^ k).coeff n‖ * r ^ n ≤ r ^ k := by
  have : Fact (0 < r) := ⟨hr⟩
  let h' : PowerSeries.IsRestricted.subring (R := K) r := ⟨h, hh⟩
  have hpow : ‖h' ^ k‖ ≤ r ^ k := by
    cases k with
    | zero => simp
    | succ k =>
      exact (norm_pow_le' h' (Nat.succ_pos k)).trans
        (pow_le_pow_left₀ (norm_nonneg h') (TauCeti.PowerSeries.norm_le_iff.mpr hnorm) (k + 1))
  simpa only [Subring.coe_pow] using
    (TauCeti.PowerSeries.norm_coeff_mul_pow_le (h' ^ k) n).trans hpow

private lemma exists_rect_norm_subst_lt {g h : PowerSeries K} {r : ℝ} (hr : 0 < r)
    (hg : g.IsRestricted r) (hh : h.IsRestricted r) (hnorm : ∀ n, ‖h.coeff n‖ * r ^ n ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ M : ℕ,
      (∀ k ≥ K₀, ∀ n, ‖g.coeff k‖ * (‖(h ^ k).coeff n‖ * r ^ n) < ε) ∧
      (∀ k < K₀, ∀ n ≥ M, ‖g.coeff k‖ * (‖(h ^ k).coeff n‖ * r ^ n) < ε) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (((PowerSeries.isRestricted_iff' r g).mp hg).eventually (gt_mem_nhds hε))
  have hfin : ∀ k : Fin K₀, ∃ N : ℕ, ∀ n ≥ N,
      ‖g.coeff k.1‖ * (‖(h ^ k.1).coeff n‖ * r ^ n) < ε := fun k ↦ by
    have hkres : (h ^ k.1).IsRestricted r :=
      ((⟨h, hh⟩ : PowerSeries.IsRestricted.subring r) ^ k.1).2
    have htend : Tendsto (fun n ↦ ‖g.coeff k.1‖ * (‖(h ^ k.1).coeff n‖ * r ^ n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((PowerSeries.isRestricted_iff' r (h ^ k.1)).mp hkres).const_mul ‖g.coeff k.1‖
    exact eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  choose N hN using hfin
  refine ⟨K₀, Finset.univ.sup N, fun k hk n ↦ ?_, fun k hk n hn ↦
    hN ⟨k, hk⟩ n ((Finset.le_sup (f := N) (Finset.mem_univ ⟨k, hk⟩)).trans hn)⟩
  exact (mul_le_mul_of_nonneg_left (norm_coeff_pow_mul_pow_le hr hh hnorm k n)
    (norm_nonneg _)).trans_lt (hK₀ k hk)

variable [CompleteSpace K]

/-- Substitution of a zero-constant restricted series `h` with Gauss norm `≤ r` into a series `g`
restricted at `r > 0` yields a series restricted at `r` and commutes with evaluation on
`‖x‖ ≤ r`. -/
theorem isRestricted_subst_and_evalAt {g h : PowerSeries K} {r : ℝ} (hr : 0 < r)
    (hg : g.IsRestricted r) (hh : h.IsRestricted r) (hh0 : PowerSeries.constantCoeff h = 0)
    (hnorm : ∀ n, ‖h.coeff n‖ * r ^ n ≤ r) :
    PowerSeries.IsRestricted r (PowerSeries.subst h g : PowerSeries K) ∧
      ∀ x : K, ‖x‖ ≤ r → PowerSeries.evalAt (PowerSeries.subst h g : PowerSeries K) x =
        g.evalAt (h.evalAt x) := by
  have hres : PowerSeries.IsRestricted r (PowerSeries.subst h g : PowerSeries K) := by
    rw [PowerSeries.isRestricted_iff', Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K₀, M, hbig, hsmall⟩ := exists_rect_norm_subst_lt hr hg hh hnorm (half_pos hε)
    refine ⟨M, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity),
      PowerSeries.coeff_subst_eq_sum_range g hh0 n]
    have hpow_pos : 0 < r ^ n := pow_pos hr n
    have hsum_le : ‖∑ k ∈ Finset.range (n + 1), g.coeff k • (h ^ k).coeff n‖ * r ^ n ≤ ε / 2 := by
      rw [← le_div_iff₀ hpow_pos]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ ↦ ?_
      rw [le_div_iff₀ hpow_pos, smul_eq_mul, norm_mul, mul_assoc]
      by_cases hk : k < K₀
      · exact (hsmall k hk n hn).le
      · exact (hbig k (not_lt.mp hk) n).le
    exact hsum_le.trans_lt (half_lt_self hε)
  refine ⟨hres, fun x hx ↦ ?_⟩
  let F : ℕ × ℕ → K := fun p ↦ g.coeff p.1 * (h ^ p.1).coeff p.2 * x ^ p.2
  have hF_tend : Tendsto F cofinite (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K₀, M, hbig, hsmall⟩ := exists_rect_norm_subst_lt hr hg hh hnorm hε
    have hrect : ((Finset.range K₀ ×ˢ Finset.range M : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).Finite :=
      Finset.finite_toSet _
    filter_upwards [hrect.compl_mem_cofinite] with p hp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hFp : ‖F p‖ ≤ ‖g.coeff p.1‖ * (‖(h ^ p.1).coeff p.2‖ * r ^ p.2) := by
      simp only [F, norm_mul, norm_pow, mul_assoc]; gcongr
    by_cases hk : p.1 < K₀
    · exact hFp.trans_lt (hsmall p.1 hk p.2
        (by by_contra hlt; push Not at hlt; exact hp (by simp [hk, hlt])))
    · exact hFp.trans_lt (hbig p.1 (not_lt.mp hk) p.2)
  have hsumF : Summable F := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hF_tend
  have hlhs : PowerSeries.evalAt (PowerSeries.subst h g : PowerSeries K) x =
      ∑' n : ℕ, ∑' k : ℕ, F (k, n) := by
    rw [PowerSeries.evalAt_def]; refine tsum_congr fun n ↦ ?_
    rw [PowerSeries.coeff_subst_eq_sum_range g hh0 n, smul_eq_mul, Finset.sum_mul,
      tsum_eq_sum (s := Finset.range (n + 1))]
    · exact Finset.sum_congr rfl fun k _ ↦ by simp [F]
    · intro k hk
      have hnk : n < k := by rw [Finset.mem_range, not_lt] at hk; omega
      simp [F, PowerSeries.coeff_of_lt_order _
        ((Nat.cast_lt.mpr hnk).trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hh0))]
  have hrhs : g.evalAt (h.evalAt x) = ∑' k : ℕ, ∑' n : ℕ, F (k, n) := by
    rw [PowerSeries.evalAt_def]; refine tsum_congr fun k ↦ ?_
    have heval_pow : (h ^ k).evalAt x = (h.evalAt x) ^ k := by
      simpa [PowerSeries.IsRestricted.evalAtHom_apply] using
        map_pow (PowerSeries.IsRestricted.evalAtHom K hx)
          (⟨h, hh⟩ : PowerSeries.IsRestricted.subring (R := K) r) k
    rw [smul_eq_mul, ← heval_pow, PowerSeries.evalAt_def, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by simp [F, mul_assoc]
  rw [hlhs, hrhs]
  exact hsumF.tsum_comm' (fun b ↦ hsumF.comp_injective (Prod.mk_right_injective b))
    (fun c ↦ hsumF.comp_injective (Prod.mk_left_injective c))

/-- On any closed ball `‖z - a‖ ≤ r` with `0 < r < 1 = ‖a‖` in a complete ultrametric field,
precomposing a ball-analytic function at `a⁻¹` with `z ↦ z⁻¹` is ball-analytic at `a` of radius
`r`. -/
theorem IsBallAnalyticAt.comp_inv {f : K → K} {a : K} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ha : ‖a‖ = 1) (hf : IsBallAnalyticAt f a⁻¹ r) : IsBallAnalyticAt (fun z ↦ f z⁻¹) a r := by
  obtain ⟨g, hg, hfg⟩ := hf
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  let h : PowerSeries K := PowerSeries.mk fun n ↦ if n = 0 then 0 else (-1 : K) ^ n * a⁻¹ ^ (n + 1)
  have hh0 : PowerSeries.constantCoeff h = 0 := by simp [h]
  have hcoeff_norm : ∀ k : ℕ, ‖h.coeff (k + 1)‖ = 1 := fun k ↦ by simp [h, ha]
  have hh_norm : ∀ n : ℕ, ‖h.coeff n‖ * r ^ n ≤ r := fun
    | 0 => by simp [h, hr0.le]
    | k + 1 => by
      rw [hcoeff_norm k, one_mul]
      exact (pow_le_pow_of_le_one hr0.le hr1.le (Nat.succ_pos k)).trans_eq (pow_one r)
  have hh_res : h.IsRestricted r := by
    rw [PowerSeries.isRestricted_iff']
    refine squeeze_zero (fun _ ↦ by positivity) (fun
      | 0 => by simp [h]
      | k + 1 => by rw [hcoeff_norm k, one_mul]) (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
  have hgeom : PowerSeries.C a⁻¹ + h =
      PowerSeries.C a⁻¹ * PowerSeries.mk (fun n : ℕ ↦ (-a⁻¹) ^ n) := by
    ext n; cases n with
    | zero => simp [h]
    | succ k =>
      simp only [map_add, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, zero_add,
        PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, h]
      rw [neg_eq_neg_one_mul, mul_pow, pow_succ']; ring
  have hmul_one : (PowerSeries.C a⁻¹ + h) * (PowerSeries.C a + PowerSeries.X) = 1 := by
    rw [hgeom, show PowerSeries.C a + PowerSeries.X =
        PowerSeries.C a * (1 - PowerSeries.C (-a⁻¹) * PowerSeries.X) by
      rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ ha0, map_neg,
        map_one, neg_mul, one_mul, sub_neg_eq_add],
      mul_comm (PowerSeries.C a), ← mul_assoc, mul_assoc (PowerSeries.C a⁻¹),
      TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (-a⁻¹), mul_one, ← map_mul,
      inv_mul_cancel₀ ha0, map_one]
  have hX_res : (PowerSeries.X : PowerSeries K).IsRestricted r := by
    rw [PowerSeries.X_eq]; exact PowerSeries.isRestricted_monomial r 1 (1 : K)
  have hh_eval : ∀ z : K, ‖z - a‖ ≤ r → h.evalAt (z - a) = z⁻¹ - a⁻¹ := fun z hz ↦ by
    have hev := congrArg (fun s : PowerSeries K ↦ s.evalAt (z - a)) hmul_one
    rw [PowerSeries.IsRestricted.evalAt_mul ((PowerSeries.isRestricted_C r a⁻¹).add hh_res)
        ((PowerSeries.isRestricted_C r a).add hX_res) hz,
      (PowerSeries.isRestricted_C r a⁻¹).evalAt_add hh_res hz,
      (PowerSeries.isRestricted_C r a).evalAt_add hX_res hz,
      PowerSeries.evalAt_C, PowerSeries.evalAt_C, PowerSeries.evalAt_X, PowerSeries.evalAt_one,
      Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply, add_sub_cancel] at hev
    exact eq_sub_of_add_eq' (eq_inv_of_mul_eq_one_left hev)
  obtain ⟨hsub_res, hsub_eval⟩ := isRestricted_subst_and_evalAt hr0 hg hh_res hh0 hh_norm
  refine ⟨(PowerSeries.subst h g : PowerSeries K), hsub_res, fun z hz ↦ ?_⟩
  have hnorm_z : ‖z‖ = 1 := by
    have hlt : ‖z - a‖ < ‖a‖ := by rw [ha]; exact hz.trans_lt hr1
    have hadd := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
    rwa [sub_add_cancel, max_eq_right hlt.le, ha] at hadd
  have hz_inv : ‖z⁻¹ - a⁻¹‖ ≤ r := by rwa [norm_inv_sub_inv_of_norm_eq_one hnorm_z ha]
  dsimp only; rw [hsub_eval (z - a) hz, hh_eval z hz, hfg z⁻¹ hz_inv]

end RestrictedSubst

end BallAnalytic

end PaperLib.AlgebraicGeometry

/-! ### 4. Locally Analytic Weights and Pilloni's Rigidity Theorem -/

namespace PaperLib.WeightSpace

open TauCeti TauCeti.WeightSpace PaperLib.PadicComplex PaperLib.AlgebraicGeometry

variable {p : ℕ} [Fact p.Prime]

/-- A weight $w \in \mathcal{W}(\mathbb{C}_p)$ is *$u$-locally analytic* if it extends to a
function on $\mathbb{C}_p$ ball-analytic of radius $p^{-u}$ at every $a \in \mathbb{Z}_p^\times$.
-/
@[expose] def IsLocallyAnalyticAtLevel (w : WeightSpace p ℂ_[p]) (u : ℝ) : Prop :=
  ∃ W : ℂ_[p] → ℂ_[p],
    (∀ a : ℤ_[p]ˣ, W (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) = (w a : ℂ_[p])) ∧
    (∀ a : ℤ_[p]ˣ,
      IsBallAnalyticAt W (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) ((p : ℝ) ^ (-u)))

@[grind =]
theorem isLocallyAnalyticAtLevel_iff {w : WeightSpace p ℂ_[p]} {u : ℝ} :
    IsLocallyAnalyticAtLevel w u ↔
      ∃ W : ℂ_[p] → ℂ_[p],
        (∀ a : ℤ_[p]ˣ, W (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) = (w a : ℂ_[p])) ∧
        (∀ a : ℤ_[p]ˣ,
          IsBallAnalyticAt W (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) ((p : ℝ) ^ (-u))) :=
  Iff.rfl

/-- An *analytic weight* (level $1$): a weight $w \in \mathcal{W}(\mathbb{C}_p)$ that is
$1$-locally analytic. -/
@[expose] def IsAnalyticWeight (w : WeightSpace p ℂ_[p]) : Prop := IsLocallyAnalyticAtLevel w 1

@[simp, grind =]
theorem isAnalyticWeight_iff {w : WeightSpace p ℂ_[p]} :
    IsAnalyticWeight w ↔ IsLocallyAnalyticAtLevel w 1 := Iff.rfl

/-- A $u$-locally analytic weight is also $u'$-locally analytic for every $u' \ge u$. -/
theorem IsLocallyAnalyticAtLevel.mono {w : WeightSpace p ℂ_[p]} {u u' : ℝ} (hle : u ≤ u')
    (hw : IsLocallyAnalyticAtLevel w u) : IsLocallyAnalyticAtLevel w u' := by
  obtain ⟨W, hW_eq, hW_an⟩ := hw
  have hr0 : (0 : ℝ) ≤ (p : ℝ) ^ (-u') := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hrle : (p : ℝ) ^ (-u') ≤ (p : ℝ) ^ (-u) := Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (Fact.out : p.Prime).one_le) (neg_le_neg hle)
  exact ⟨W, hW_eq, fun a ↦ (hW_an a).mono hr0 hrle⟩

private lemma norm_sub_unitsPrincipal_le {u : ℝ} (a : ℤ_[p]ˣ) {m : ℕ} (hm : u ≤ m)
    (v : TauCeti.unitsPrincipal p m) :
    ‖algebraMap ℚ_[p] ℂ_[p] ((((a * v.1 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) -
      algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-u) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  rw [show algebraMap ℚ_[p] ℂ_[p] ((((a * v.1 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) -
      algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p]) =
      algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p]) *
        (algebraMap ℚ_[p] ℂ_[p] ((v.1 : ℤ_[p]) : ℚ_[p]) - 1) by
      simp only [algebraMap_padicUnit_mul, mul_sub, mul_one],
    norm_mul, norm_algebraMap_padicUnit a, one_mul, ← map_one (algebraMap ℚ_[p] ℂ_[p]), ← map_sub,
    norm_algebraMap', ← PadicInt.coe_one, ← PadicInt.coe_sub, ← PadicInt.norm_def]
  calc ‖(v.1 : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := TauCeti.mem_unitsPrincipal_iff_norm.mp v.2
    _ = (p : ℝ) ^ (-(m : ℝ)) := by rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    _ ≤ (p : ℝ) ^ (-u) := Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg hm)

private lemma eq_zero_of_isRestricted_evalAt_unitsPrincipal {u : ℝ} {g : PowerSeries ℂ_[p]}
    (hg : g.IsRestricted ((p : ℝ) ^ (-u))) (a : ℤ_[p]ˣ) {m : ℕ} (hm : u ≤ m)
    (hzero : ∀ v : TauCeti.unitsPrincipal p m,
      g.evalAt (algebraMap ℚ_[p] ℂ_[p] ((((a * v.1 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) -
        algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) = 0) : g = 0 := by
  let ι : TauCeti.unitsPrincipal p m → ℂ_[p] := fun v ↦
    algebraMap ℚ_[p] ℂ_[p] ((((a * v.1 : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) -
      algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])
  have hι_inj : Function.Injective ι := fun _ _ h ↦ Subtype.ext <| mul_left_cancel <|
    Units.ext <| PadicInt.coe_inj.mp <| (algebraMap ℚ_[p] ℂ_[p]).injective (sub_left_inj.mp h)
  have : Infinite (TauCeti.unitsPrincipal p m) :=
    (TauCeti.infinite_unitsPrincipal (p := p) m).to_subtype
  exact PowerSeries.IsRestricted.eq_zero_of_infinite_of_evalAt_eq_zero hg
    (Set.infinite_range_of_injective hι_inj)
    (by rintro _ ⟨v, rfl⟩; exact norm_sub_unitsPrincipal_le a hm v)
    (by rintro _ ⟨v, rfl⟩; exact hzero v)

/-- **Identity principle on `padicUnitsNeighborhood p u`.**
Two functions ball-analytic of radius $p^{-u}$ at every $a \in \mathbb{Z}_p^\times$ that agree on
$\mathbb{Z}_p^\times$ coincide everywhere on `padicUnitsNeighborhood p u`. -/
theorem eqOn_padicUnitsNeighborhood_of_eq_on_units {u : ℝ} {F₁ F₂ : ℂ_[p] → ℂ_[p]}
    (hF₁ : ∀ a : ℤ_[p]ˣ,
      IsBallAnalyticAt F₁ (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) ((p : ℝ) ^ (-u)))
    (hF₂ : ∀ a : ℤ_[p]ˣ,
      IsBallAnalyticAt F₂ (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) ((p : ℝ) ^ (-u)))
    (heq : ∀ a : ℤ_[p]ˣ,
      F₁ (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) =
        F₂ (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p]))) :
    Set.EqOn F₁ F₂ (padicUnitsNeighborhood p u) := by
  intro y ⟨a, ha⟩
  obtain ⟨g₁, hg₁, h₁⟩ := hF₁ a; obtain ⟨g₂, hg₂, h₂⟩ := hF₂ a
  have hgeq : g₁ = g₂ := sub_eq_zero.mp <| eq_zero_of_isRestricted_evalAt_unitsPrincipal
      (hg₁.sub hg₂) a (Nat.le_ceil u) fun v ↦ by
    have hxn := norm_sub_unitsPrincipal_le a (Nat.le_ceil u) v
    rw [sub_eq_add_neg, hg₁.evalAt_add hg₂.neg hxn, PowerSeries.evalAt_neg, ← sub_eq_add_neg,
      ← h₁ _ hxn, ← h₂ _ hxn, heq (a * v.1), sub_self]
  rw [h₁ y ha, h₂ y ha, hgeq]

/-- Canonical chosen analytic extension of a $u$-locally analytic weight $w$. -/
noncomputable def IsLocallyAnalyticAtLevel.analyticExtension {w : WeightSpace p ℂ_[p]} {u : ℝ}
    (hw : IsLocallyAnalyticAtLevel w u) : ℂ_[p] → ℂ_[p] := Classical.choose hw

@[simp, grind =]
theorem IsLocallyAnalyticAtLevel.analyticExtension_apply_unit {w : WeightSpace p ℂ_[p]} {u : ℝ}
    (hw : IsLocallyAnalyticAtLevel w u) (a : ℤ_[p]ˣ) :
    hw.analyticExtension (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) = (w a : ℂ_[p]) :=
  (Classical.choose_spec hw).1 a

@[simp, grind =]
theorem IsLocallyAnalyticAtLevel.analyticExtension_one {w : WeightSpace p ℂ_[p]} {u : ℝ}
    (hw : IsLocallyAnalyticAtLevel w u) : hw.analyticExtension 1 = 1 := by
  simpa using hw.analyticExtension_apply_unit 1

/-- `hw.analyticExtension` is ball-analytic of radius `p ^ (-u)` at every `a ∈ ℤ_[p]ˣ`. -/
theorem IsLocallyAnalyticAtLevel.isBallAnalyticAt_analyticExtension {w : WeightSpace p ℂ_[p]}
    {u : ℝ} (hw : IsLocallyAnalyticAtLevel w u) (a : ℤ_[p]ˣ) :
    IsBallAnalyticAt hw.analyticExtension
      (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) ((p : ℝ) ^ (-u)) :=
  (Classical.choose_spec hw).2 a

/-- **Uniqueness of the analytic extension** of a $u$-locally analytic weight on
`padicUnitsNeighborhood p u`. -/
theorem IsLocallyAnalyticAtLevel.eqOn_analyticExtension {w : WeightSpace p ℂ_[p]} {u : ℝ}
    (hw : IsLocallyAnalyticAtLevel w u) {W : ℂ_[p] → ℂ_[p]}
    (hW_eq : ∀ a : ℤ_[p]ˣ, W (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) = (w a : ℂ_[p]))
    (hW_an : ∀ a : ℤ_[p]ˣ,
      IsBallAnalyticAt W (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) ((p : ℝ) ^ (-u))) :
    Set.EqOn W hw.analyticExtension (padicUnitsNeighborhood p u) :=
  eqOn_padicUnitsNeighborhood_of_eq_on_units hW_an hw.isBallAnalyticAt_analyticExtension
    fun a ↦ (hW_eq a).trans (hw.analyticExtension_apply_unit a).symm

/-- **Equivariance of the analytic extension**: $W(z \cdot y) = w(z) \cdot W(y)$ on
`padicUnitsNeighborhood p u`. -/
theorem IsLocallyAnalyticAtLevel.analyticExtension_mul {w : WeightSpace p ℂ_[p]} {u : ℝ}
    (hw : IsLocallyAnalyticAtLevel w u) (z : ℤ_[p]ˣ) {y : ℂ_[p]}
    (hy : y ∈ padicUnitsNeighborhood p u) :
    hw.analyticExtension (algebraMap ℚ_[p] ℂ_[p] ((z : ℤ_[p]) : ℚ_[p]) * y) =
      (w z : ℂ_[p]) * hw.analyticExtension y :=
  eqOn_padicUnitsNeighborhood_of_eq_on_units (fun a ↦ by
      apply IsBallAnalyticAt.comp_mul_left
      rw [norm_algebraMap_padicUnit z, one_mul, ← algebraMap_padicUnit_mul]
      exact hw.isBallAnalyticAt_analyticExtension (z * a))
    (fun a ↦ (hw.isBallAnalyticAt_analyticExtension a).const_mul (w z : ℂ_[p])) (fun a ↦ by
      rw [← algebraMap_padicUnit_mul, hw.analyticExtension_apply_unit (z * a),
        hw.analyticExtension_apply_unit a, map_mul, Units.val_mul]) hy

private lemma isBallAnalyticAt_analyticExtension_comp_inv {w : WeightSpace p ℂ_[p]} {u : ℝ}
    (hu : 0 < u) (hw : IsLocallyAnalyticAtLevel w u) (a : ℤ_[p]ˣ) :
    IsBallAnalyticAt (fun t ↦ hw.analyticExtension t⁻¹)
      (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) ((p : ℝ) ^ (-u)) :=
  (by rw [← algebraMap_padicUnit_inv]; exact hw.isBallAnalyticAt_analyticExtension a⁻¹ :
    IsBallAnalyticAt hw.analyticExtension
      (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p]))⁻¹ ((p : ℝ) ^ (-u))).comp_inv
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (Fact.out : p.Prime).one_lt)
      (neg_lt_zero.mpr hu)) (norm_algebraMap_padicUnit a)

private lemma weightSpace_inv_apply (w : WeightSpace p ℂ_[p]) (a : ℤ_[p]ˣ) :
    (w⁻¹ a : ℂ_[p]) = (w a⁻¹ : ℂ_[p]) := by
  change ((w a)⁻¹ : ℂ_[p]ˣ) = (w a⁻¹ : ℂ_[p]); rw [map_inv]

/-- For `u > 0`, if `w` is `u`-locally analytic, then so is `w⁻¹`. -/
theorem IsLocallyAnalyticAtLevel.inv {w : WeightSpace p ℂ_[p]} {u : ℝ} (hu : 0 < u)
    (hw : IsLocallyAnalyticAtLevel w u) : IsLocallyAnalyticAtLevel w⁻¹ u :=
  ⟨fun z ↦ hw.analyticExtension z⁻¹, fun a ↦ by
      change hw.analyticExtension (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p]))⁻¹ = (w⁻¹ a : ℂ_[p])
      rw [← algebraMap_padicUnit_inv, hw.analyticExtension_apply_unit a⁻¹, weightSpace_inv_apply],
    fun a ↦ isBallAnalyticAt_analyticExtension_comp_inv hu hw a⟩

/-- For `u > 0`, `w⁻¹` is `u`-locally analytic if and only if `w` is `u`-locally analytic. -/
theorem isLocallyAnalyticAtLevel_inv_iff {w : WeightSpace p ℂ_[p]} {u : ℝ} (hu : 0 < u) :
    IsLocallyAnalyticAtLevel w⁻¹ u ↔ IsLocallyAnalyticAtLevel w u :=
  ⟨fun h ↦ by simpa only [inv_inv] using h.inv hu, fun h ↦ h.inv hu⟩

/-- For `u > 0`, the analytic extension `W` satisfies `W y * W (y⁻¹) = 1` on
`padicUnitsNeighborhood p u`. -/
theorem IsLocallyAnalyticAtLevel.analyticExtension_mul_inv {w : WeightSpace p ℂ_[p]} {u : ℝ}
    (hu : 0 < u) (hw : IsLocallyAnalyticAtLevel w u) {y : ℂ_[p]}
    (hy : y ∈ padicUnitsNeighborhood p u) :
    hw.analyticExtension y * hw.analyticExtension y⁻¹ = 1 :=
  eqOn_padicUnitsNeighborhood_of_eq_on_units
    (fun a ↦ (hw.isBallAnalyticAt_analyticExtension a).mul
      (isBallAnalyticAt_analyticExtension_comp_inv hu hw a))
    (fun _ ↦ isBallAnalyticAt_const 1 _ _) (fun a ↦ by
      rw [← algebraMap_padicUnit_inv, hw.analyticExtension_apply_unit a,
        hw.analyticExtension_apply_unit a⁻¹, ← Units.val_mul, ← map_mul, mul_inv_cancel,
        map_one, Units.val_one]) hy

/-- **Pilloni's rigidity lemma for locally analytic homogeneous functions.**
If $w$ is $u$-locally analytic with extension $W$, $u \le u'$, and $f$ is ball-analytic of radius
$p^{-u'}$ at every $a \in \mathbb{Z}_p^\times$ and homogeneous of weight $w$ on
`padicUnitsNeighborhood p u'`, then $f(y) = f(1) \cdot W(y)$ on `padicUnitsNeighborhood p u'`. -/
theorem eq_eval_one_mul_of_homogeneous_ballAnalytic {w : WeightSpace p ℂ_[p]} {u u' : ℝ}
    (hu' : u ≤ u') (hw : IsLocallyAnalyticAtLevel w u) {f : ℂ_[p] → ℂ_[p]}
    (hf_an : ∀ a : ℤ_[p]ˣ,
      IsBallAnalyticAt f (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) ((p : ℝ) ^ (-u')))
    (hf_hom : ∀ (z : ℤ_[p]ˣ), ∀ y ∈ padicUnitsNeighborhood p u',
      f (algebraMap ℚ_[p] ℂ_[p] ((z : ℤ_[p]) : ℚ_[p]) * y) = (w z : ℂ_[p]) * f y) :
    ∀ y ∈ padicUnitsNeighborhood p u', f y = f 1 * hw.analyticExtension y := by
  have hr0 : (0 : ℝ) ≤ (p : ℝ) ^ (-u') := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hrle : (p : ℝ) ^ (-u') ≤ (p : ℝ) ^ (-u) := Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (Fact.out : p.Prime).one_le) (neg_le_neg hu')
  refine eqOn_padicUnitsNeighborhood_of_eq_on_units hf_an
    (fun a ↦ ((hw.isBallAnalyticAt_analyticExtension a).mono hr0 hrle).const_mul (f 1)) fun a ↦ ?_
  have h1 := hf_hom a 1 (one_mem_padicUnitsNeighborhood u')
  rw [mul_one] at h1; rw [h1, hw.analyticExtension_apply_unit a, mul_comm]

/-- **Inverse-action variant of Pilloni's rigidity lemma.**
If $w$ is $u$-locally analytic ($u > 0$), $u \le u'$, and $f$ is ball-analytic of radius $p^{-u'}$
at every $a \in \mathbb{Z}_p^\times$ and satisfies $f(z^{-1} y) = w(z) f(y)$ on
`padicUnitsNeighborhood p u'`, then $f(y) = f(1) \cdot W(y^{-1}) = f(1) \cdot (W(y))^{-1}$. -/
theorem eq_eval_one_mul_of_inv_homogeneous_ballAnalytic {w : WeightSpace p ℂ_[p]} {u u' : ℝ}
    (hu : 0 < u) (hu' : u ≤ u') (hw : IsLocallyAnalyticAtLevel w u) {f : ℂ_[p] → ℂ_[p]}
    (hf_an : ∀ a : ℤ_[p]ˣ,
      IsBallAnalyticAt f (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) ((p : ℝ) ^ (-u')))
    (hf_hom : ∀ (z : ℤ_[p]ˣ), ∀ y ∈ padicUnitsNeighborhood p u',
      f (algebraMap ℚ_[p] ℂ_[p] (((z⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * y) = (w z : ℂ_[p]) * f y) :
    ∀ y ∈ padicUnitsNeighborhood p u',
      f y = f 1 * hw.analyticExtension y⁻¹ ∧ f y = f 1 * (hw.analyticExtension y)⁻¹ := by
  have hwinv : IsLocallyAnalyticAtLevel w⁻¹ u := hw.inv hu
  have hmain := eq_eval_one_mul_of_homogeneous_ballAnalytic hu' hwinv hf_an fun z y hy ↦ by
    have h := hf_hom z⁻¹ y hy; rw [inv_inv] at h; rw [h, weightSpace_inv_apply]
  have hW_inv_eq : Set.EqOn (fun t ↦ hw.analyticExtension t⁻¹) hwinv.analyticExtension
      (padicUnitsNeighborhood p u) :=
    hwinv.eqOn_analyticExtension (fun a ↦ by
        rw [← algebraMap_padicUnit_inv, hw.analyticExtension_apply_unit a⁻¹, weightSpace_inv_apply])
      (fun a ↦ isBallAnalyticAt_analyticExtension_comp_inv hu hw a)
  intro y hy
  have hyu : y ∈ padicUnitsNeighborhood p u := padicUnitsNeighborhood_antitone hu' hy
  have heq1 : f y = f 1 * hw.analyticExtension y⁻¹ := by rw [hmain y hy, ← hW_inv_eq hyu]
  exact ⟨heq1, by rw [heq1, eq_inv_of_mul_eq_one_right (hw.analyticExtension_mul_inv hu hyu)]⟩

/-! ### 5. One-Dimensionality and Unique Analytic Continuation -/

/-- The $\mathbb{C}_p$-submodule of functions on `padicUnitsNeighborhood p u` ball-analytic of
radius $p^{-u}$ at every $a \in \mathbb{Z}_p^\times$ and homogeneous of weight $w$. -/
@[expose] def homogeneousBallAnalyticSubmodule (w : WeightSpace p ℂ_[p]) (u : ℝ) :
    Submodule ℂ_[p] (padicUnitsNeighborhood p u → ℂ_[p]) where
  carrier := {f |
    (∃ F : ℂ_[p] → ℂ_[p], (∀ y : padicUnitsNeighborhood p u, F y = f y) ∧
      ∀ a : ℤ_[p]ˣ,
        IsBallAnalyticAt F (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) ((p : ℝ) ^ (-u))) ∧
    (∀ (z : ℤ_[p]ˣ) (y : padicUnitsNeighborhood p u),
      f ⟨algebraMap ℚ_[p] ℂ_[p] ((z : ℤ_[p]) : ℚ_[p]) * y,
        padicUnitsNeighborhood_mul_mem z y.2⟩ = (w z : ℂ_[p]) * f y)}
  add_mem' {f₁ f₂} h₁ h₂ := by
    rcases h₁ with ⟨⟨F₁, hF₁_eq, hF₁_an⟩, h₁_hom⟩; rcases h₂ with ⟨⟨F₂, hF₂_eq, hF₂_an⟩, h₂_hom⟩
    exact ⟨⟨fun t ↦ F₁ t + F₂ t, fun y ↦ by simp [hF₁_eq y, hF₂_eq y],
      fun a ↦ (hF₁_an a).add (hF₂_an a)⟩,
      fun z y ↦ by simp only [Pi.add_apply, h₁_hom z y, h₂_hom z y, mul_add]⟩
  zero_mem' := ⟨⟨0, fun _ ↦ rfl, fun _ ↦ isBallAnalyticAt_const 0 _ _⟩, fun _ _ ↦ by simp⟩
  smul_mem' c {f} hf := by
    rcases hf with ⟨⟨F, hF_eq, hF_an⟩, hf_hom⟩
    exact ⟨⟨fun t ↦ c * F t, fun y ↦ by simp [hF_eq y], fun a ↦ (hF_an a).const_mul c⟩,
      fun z y ↦ by simp only [Pi.smul_apply, smul_eq_mul, hf_hom z y]; ring⟩

@[grind =]
theorem mem_homogeneousBallAnalyticSubmodule_iff {w : WeightSpace p ℂ_[p]} {u : ℝ}
    {f : padicUnitsNeighborhood p u → ℂ_[p]} :
    f ∈ homogeneousBallAnalyticSubmodule w u ↔
      (∃ F : ℂ_[p] → ℂ_[p], (∀ y : padicUnitsNeighborhood p u, F y = f y) ∧
        ∀ a : ℤ_[p]ˣ,
          IsBallAnalyticAt F (algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])) ((p : ℝ) ^ (-u))) ∧
      (∀ (z : ℤ_[p]ˣ) (y : padicUnitsNeighborhood p u),
        f ⟨algebraMap ℚ_[p] ℂ_[p] ((z : ℤ_[p]) : ℚ_[p]) * y,
          padicUnitsNeighborhood_mul_mem z y.2⟩ = (w z : ℂ_[p]) * f y) := Iff.rfl

/-- Evaluation at `1` is a $\mathbb{C}_p$-linear isomorphism from
`homogeneousBallAnalyticSubmodule w u'` onto $\mathbb{C}_p$ whenever $w$ is $u$-locally analytic
and $u \le u'$. -/
noncomputable def homogeneousBallAnalyticEvalOneEquiv {w : WeightSpace p ℂ_[p]} {u u' : ℝ}
    (hu' : u ≤ u') (hw : IsLocallyAnalyticAtLevel w u) :
    homogeneousBallAnalyticSubmodule w u' ≃ₗ[ℂ_[p]] ℂ_[p] where
  toFun f := f.1 ⟨1, one_mem_padicUnitsNeighborhood u'⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨fun y ↦ c * hw.analyticExtension y.1, by
    have hr0 : (0 : ℝ) ≤ (p : ℝ) ^ (-u') := Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hrle : (p : ℝ) ^ (-u') ≤ (p : ℝ) ^ (-u) := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (Fact.out : p.Prime).one_le) (neg_le_neg hu')
    refine ⟨⟨fun t ↦ c * hw.analyticExtension t, fun _ ↦ rfl,
      fun a ↦ ((hw.isBallAnalyticAt_analyticExtension a).mono hr0 hrle).const_mul c⟩,
      fun z y ↦ ?_⟩
    dsimp only; rw [hw.analyticExtension_mul z (padicUnitsNeighborhood_antitone hu' y.2)]; ring⟩
  left_inv f := by
    apply Subtype.ext; funext y
    rcases f.2 with ⟨⟨F, hF_eq, hF_an⟩, hf_hom⟩
    have hEq := eq_eval_one_mul_of_homogeneous_ballAnalytic hu' hw hF_an (fun z t ht ↦ by
      rw [hF_eq ⟨_, padicUnitsNeighborhood_mul_mem z ht⟩, hF_eq ⟨t, ht⟩]; exact hf_hom z ⟨t, ht⟩)
      y.1 y.2
    simpa only [hF_eq y, hF_eq ⟨1, one_mem_padicUnitsNeighborhood u'⟩] using hEq.symm
  right_inv c := by simp

@[simp, grind =]
theorem homogeneousBallAnalyticEvalOneEquiv_apply {w : WeightSpace p ℂ_[p]} {u u' : ℝ}
    (hu' : u ≤ u') (hw : IsLocallyAnalyticAtLevel w u)
    (f : homogeneousBallAnalyticSubmodule w u') :
    homogeneousBallAnalyticEvalOneEquiv hu' hw f =
      f.1 ⟨1, one_mem_padicUnitsNeighborhood u'⟩ := by rfl

@[simp, grind =]
theorem homogeneousBallAnalyticEvalOneEquiv_symm_apply {w : WeightSpace p ℂ_[p]} {u u' : ℝ}
    (hu' : u ≤ u') (hw : IsLocallyAnalyticAtLevel w u) (c : ℂ_[p])
    (y : padicUnitsNeighborhood p u') :
    ((homogeneousBallAnalyticEvalOneEquiv hu' hw).symm c).1 y =
      c * hw.analyticExtension y.1 := by rfl

/-- **One-dimensionality**: `homogeneousBallAnalyticSubmodule w u'` has dimension $1$ over
$\mathbb{C}_p$ whenever $w$ is $u$-locally analytic and $u \le u'$. -/
theorem finrank_homogeneousBallAnalyticSubmodule {w : WeightSpace p ℂ_[p]} {u u' : ℝ}
    (hu' : u ≤ u') (hw : IsLocallyAnalyticAtLevel w u) :
    Module.finrank ℂ_[p] (homogeneousBallAnalyticSubmodule w u') = 1 := by
  rw [(homogeneousBallAnalyticEvalOneEquiv hu' hw).finrank_eq, Module.finrank_self]

/-- **Unique analytic continuation** from `padicUnitsNeighborhood p u''` to
`padicUnitsNeighborhood p u` ($u \le u''$). -/
theorem existsUnique_analyticContinuation_of_homogeneousBallAnalytic {w : WeightSpace p ℂ_[p]}
    {u u'' : ℝ} (hu'' : u ≤ u'') (hw : IsLocallyAnalyticAtLevel w u)
    (f : homogeneousBallAnalyticSubmodule w u'') :
    ∃! g : homogeneousBallAnalyticSubmodule w u,
      ∀ y : padicUnitsNeighborhood p u'',
        g.1 ⟨y.1, padicUnitsNeighborhood_antitone hu'' y.2⟩ = f.1 y := by
  let g₀ : homogeneousBallAnalyticSubmodule w u :=
    (homogeneousBallAnalyticEvalOneEquiv le_rfl hw).symm
      (homogeneousBallAnalyticEvalOneEquiv hu'' hw f)
  have hg₀ : ∀ y : padicUnitsNeighborhood p u'',
      g₀.1 ⟨y.1, padicUnitsNeighborhood_antitone hu'' y.2⟩ = f.1 y := fun y ↦ by
    simpa [g₀] using congr_fun (congrArg Subtype.val
      ((homogeneousBallAnalyticEvalOneEquiv hu'' hw).symm_apply_apply f)) y
  refine ⟨g₀, hg₀, fun g hg ↦ (homogeneousBallAnalyticEvalOneEquiv le_rfl hw).injective ?_⟩
  simpa [homogeneousBallAnalyticEvalOneEquiv_apply] using
    (hg ⟨1, one_mem_padicUnitsNeighborhood u''⟩).trans
      (hg₀ ⟨1, one_mem_padicUnitsNeighborhood u''⟩).symm

/-! ### 6. Concrete Positive and Negative Witnesses -/

/-- Every algebraic integer weight `(TauCeti.WeightSpace.inclusion ℂ_[p]) ^ k` ($k : \mathbb{N}$)
is $u$-locally analytic for every real $u$. -/
theorem isLocallyAnalyticAtLevel_inclusion_pow (k : ℕ) (u : ℝ) :
    IsLocallyAnalyticAtLevel ((inclusion ℂ_[p] : WeightSpace p ℂ_[p]) ^ k) u :=
  ⟨fun z : ℂ_[p] ↦ z ^ k, fun a ↦ by
      rw [ContinuousMonoidHom.pow_apply, Units.val_pow_eq_pow_val]
      simp [coe_inclusion_apply, padicIntAlgebraMap_apply], fun _ ↦ isBallAnalyticAt_pow k _ _⟩

/-- Every algebraic integer weight `(TauCeti.WeightSpace.inclusion ℂ_[p]) ^ k` is an analytic weight
(level $1$). -/
theorem isAnalyticWeight_inclusion_pow (k : ℕ) :
    IsAnalyticWeight ((inclusion ℂ_[p] : WeightSpace p ℂ_[p]) ^ k) :=
  isLocallyAnalyticAtLevel_inclusion_pow k 1

/-- Exact-depth separation witness: for every prime $p$, with $c = \mathrm{padicUnitsDepth}\ p$,
there exists a finite-order continuous weight $w \in \mathcal{W}(\mathbb{C}_p)$ mapping the
topological generator $\gamma$ of $1 + p^c \mathbb{Z}_p$ to a primitive $p$-th root of unity, which
is $u$-locally analytic for every $u > c$ yet **not** $c$-locally analytic. -/
theorem exists_locallyAnalytic_gt_depth_not_at_depth :
    let c := padicUnitsDepth p
    ∃ w : WeightSpace p ℂ_[p],
      IsPrimitiveRoot (w (padicUnitsGenerator p) : ℂ_[p]) p ∧
      (∀ u : ℝ, (c : ℝ) < u → IsLocallyAnalyticAtLevel w u) ∧
      ¬ IsLocallyAnalyticAtLevel w (c : ℝ) := by
  classical
  intro c; have hp : p.Prime := Fact.out; have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p ℂ_[p]) (by
    rw [Polynomial.degree_cyclotomic, Nat.totient_prime hp]
    exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne')
  have hζ : IsPrimitiveRoot ζ p := (Polynomial.isRoot_cyclotomic_iff (n := p)).mp hζ_root
  let ψ : AddChar ℤ_[p] ℂ_[p] :=
    { toFun := fun s ↦ ζ ^ (PadicInt.toZMod s).val
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b ↦ by
        rw [map_add, ZMod.val_add, ← pow_add]
        have hmod := (Nat.div_add_mod ((PadicInt.toZMod a).val + (PadicInt.toZMod b).val) p).symm
        conv_rhs => rw [hmod, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul] }
  let w : WeightSpace p ℂ_[p] := ofAddChar 1 ψ <|
    (continuous_of_discreteTopology (f := fun z : ZMod p ↦ ζ ^ z.val)).comp
      PadicInt.continuous_toZMod
  have hγ : (w (padicUnitsGenerator p) : ℂ_[p]) = ζ := by
    rw [← principalChar_one, principalChar_ofAddChar]; change ζ ^ (PadicInt.toZMod 1).val = ζ
    rw [map_one, ZMod.val_one_eq_one_mod, Nat.one_mod_eq_one.mpr hp.ne_one, pow_one]
  have hker : unitsPrincipal p (c + 1) ≤ w.toMonoidHom.ker := by
    rw [unitsPrincipal_le_ker_iff, pow_one, Units.ext_iff, Units.val_pow_eq_pow_val, hγ,
      Units.val_one, hζ.pow_eq_one]
  refine ⟨w, hγ ▸ hζ, fun u hu ↦ ?_, fun hw ↦ ?_⟩
  · let ι : ℤ_[p]ˣ → ℂ_[p] := fun a ↦ algebraMap ℚ_[p] ℂ_[p] ((a : ℤ_[p]) : ℚ_[p])
    let W : ℂ_[p] → ℂ_[p] := fun z ↦
      if h : ∃ b : ℤ_[p]ˣ, z ∈ Metric.closedBall (ι b) ((p : ℝ) ^ (-u)) then
        (w (Classical.choose h) : ℂ_[p]) else 0
    have hconst : ∀ (a : ℤ_[p]ˣ) (z : ℂ_[p]),
        ‖z - ι a‖ ≤ (p : ℝ) ^ (-u) → W z = (w a : ℂ_[p]) := fun a z hz ↦ by
      have hex : ∃ b : ℤ_[p]ˣ, z ∈ Metric.closedBall (ι b) ((p : ℝ) ^ (-u)) :=
        ⟨a, by rwa [Metric.mem_closedBall, dist_eq_norm]⟩
      simp only [W, hex, ↓reduceDIte]
      have hzb : ‖z - ι (Classical.choose hex)‖ ≤ (p : ℝ) ^ (-u) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using Classical.choose_spec hex
      set b := Classical.choose hex
      have hba : ‖ι b - ι a‖ < (p : ℝ) ^ (-(c : ℝ)) := by
        rw [show ι b - ι a = (z - ι a) + -(z - ι b) by ring]
        exact ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz (by rwa [norm_neg])))
          |>.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hp1 (neg_lt_neg hu))
      have hmem : a⁻¹ * b ∈ unitsPrincipal p (c + 1) := by
        rw [mem_unitsPrincipal_iff_norm]
        set d : ℤ_[p] := (((a⁻¹ * b : ℤ_[p]ˣ) : ℤ_[p]) - 1 : ℤ_[p])
        have hd_norm : ‖d‖ < (p : ℝ) ^ (-(c : ℝ)) := by
          rwa [← map_sub, norm_algebraMap', ← PadicInt.coe_sub, ← PadicInt.norm_def,
            show (b : ℤ_[p]) - (a : ℤ_[p]) = (a : ℤ_[p]) * d by simp [d, Units.val_mul, mul_sub],
            norm_mul, PadicInt.norm_units, one_mul] at hba
        by_cases hd0 : d = 0
        · rw [hd0, norm_zero]; positivity
        · rw [PadicInt.norm_eq_zpow_neg_valuation hd0] at hd_norm ⊢
          rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast] at hd_norm
          have hv : c < d.valuation := by
            exact_mod_cast (show (c : ℝ) < d.valuation by
              linarith [(Real.rpow_lt_rpow_left_iff hp1).mp hd_norm])
          exact zpow_le_zpow_right₀ hp1.le (by omega)
      have h1 : w (a⁻¹ * b) = 1 := hker hmem
      rw [map_mul, map_inv, inv_mul_eq_one] at h1; rw [h1]
    exact ⟨W, fun a ↦ hconst a _ (by rw [sub_self, norm_zero]; positivity), fun a ↦
      ⟨PowerSeries.C (w a : ℂ_[p]), PowerSeries.isRestricted_C _ _,
        fun z hz ↦ by rw [hconst a z hz, PowerSeries.evalAt_C, Algebra.algebraMap_self]; rfl⟩⟩
  · obtain ⟨W, hW_eq, hW_an⟩ := hw; obtain ⟨g, hg, hWg⟩ := hW_an 1
    have h1res : (1 : PowerSeries ℂ_[p]).IsRestricted ((p : ℝ) ^ (-(c : ℝ))) := by
      rw [← map_one PowerSeries.C]; exact PowerSeries.isRestricted_C _ 1
    have hcle : (c : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ c
    have hg1 : g = 1 := sub_eq_zero.mp <| eq_zero_of_isRestricted_evalAt_unitsPrincipal
        (hg.sub h1res) 1 hcle fun v ↦ by
      have hxn := norm_sub_unitsPrincipal_le (1 : ℤ_[p]ˣ) hcle v
      rw [sub_eq_add_neg, hg.evalAt_add h1res.neg hxn, PowerSeries.evalAt_neg,
        PowerSeries.evalAt_one, ← sub_eq_add_neg, ← hWg _ hxn, one_mul, hW_eq v.1,
        show (w v.1 : ℂ_[p]) = 1 by rw [show w v.1 = 1 from hker v.2, Units.val_one], sub_self]
    have hγ_norm := norm_sub_unitsPrincipal_le (1 : ℤ_[p]ˣ) (le_refl (c : ℝ))
      ⟨padicUnitsGenerator p, padicUnitsGenerator_mem_unitsPrincipal⟩
    have hWγ := hWg _ (by simpa only [one_mul] using hγ_norm)
    rw [hW_eq (padicUnitsGenerator p), hγ, hg1, PowerSeries.evalAt_one] at hWγ
    exact hζ.ne_one hp.one_lt hWγ

/-- Separation witness: for every prime $p$, there exists a continuous weight
$w \in \mathcal{W}(\mathbb{C}_p)$ that is **not** an analytic weight (not $1$-locally analytic). -/
theorem exists_not_isAnalyticWeight : ∃ w : WeightSpace p ℂ_[p], ¬ IsAnalyticWeight w :=
  let ⟨w, _, _, hnot⟩ := exists_locallyAnalytic_gt_depth_not_at_depth (p := p)
  ⟨w, fun hw ↦ hnot (hw.mono (by exact_mod_cast padicUnitsDepth_pos p))⟩

end PaperLib.WeightSpace
