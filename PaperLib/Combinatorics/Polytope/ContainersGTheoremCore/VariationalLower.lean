module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.DiscreteHeightGluing
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.SurfaceTensionConvexity
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.ToroidalEntropyAsymptotics
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalEntropy
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalMaximizer
public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.VariationalPatchBounds
public import PaperLib.Combinatorics.Tiling.Lozenge.SurfaceTension

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Uniform Slope-Net and Macroscopic Box-Cover Entropy Upper Bounds for Lozenge Tilings

This module establishes the two core mesoscopic and macroscopic entropy upper bounds needed for the
unconditional Cohn--Kenyon--Propp Variational Law of Large Numbers strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Uniform slope-net box upper bound (`exists_uniform_boxHeights_near_affine_le`)**: by
   compactness of `closedSlopeTriangle` and continuity of `lozengeSurfaceTension`, upgrades
   `eventually_card_boxHeights_near_affine_le` to a single uniform tolerance `δ > 0` across all
   slopes `q ∈ closedSlopeTriangle`, shifts `(a, b) ∈ ℤ × ℤ`, and offsets `c ∈ ℝ`.
2. **Macroscopic box-cover upper bound via Fubini random grid shift
   (`eventually_card_discreteHeights_near_cont_le`)**: for any bounded open `U ⊆ ℝ × ℝ`, compact
   `K ⊆ U`, admissible height `H_cont` on `U`, and `η > 0`, proves there exists `δ > 0` such that
   eventually for large `n`, the number of discrete heights on `V ⊆ n • K` extending to `U_n`
   within `δ` of `H_cont` is at most `exp (n² (lozengeEntropy U H_cont + η))`.
-/

public section

namespace PaperLib.Combinatorics.LozengeTiling
open PaperLib _root_.Combinatorics.LozengeTiling

open Combinatorics.Grid Filter MeasureTheory Real Set SimpleGraph Topology

/-! ### 1. Trivial Box Count and Uniform Slope-Net Upper Bound -/

private lemma int_sub_floor_bounds {x : ℤ} {c R : ℝ} (hbd : |(x : ℝ) - c| ≤ R) :
    -(Nat.ceil (max R 0) : ℤ) - 1 ≤ x - ⌊c⌋ ∧ x - ⌊c⌋ ≤ (Nat.ceil (max R 0) : ℤ) + 1 := by
  have h1 := abs_le.mp (hbd.trans (le_max_left R 0))
  have := Int.floor_le c; have := Int.sub_one_lt_floor c
  have hK : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
  exact ⟨(show -(Nat.ceil (max R 0) : ℤ) - 1 < x - ⌊c⌋ by exact_mod_cast (by push_cast; linarith :
      -((Nat.ceil (max R 0) : ℤ) : ℝ) - 1 < ((x - ⌊c⌋ : ℤ) : ℝ))).le,
    Int.lt_add_one_iff.mp (by exact_mod_cast (by push_cast; linarith :
      ((x - ⌊c⌋ : ℤ) : ℝ) < ((Nat.ceil (max R 0) : ℤ) : ℝ) + 2))⟩

private lemma finite_boxHeights_near_const (a b : ℤ) (L : ℕ) (c R : ℝ) :
    Finite {g : latticeBox a b L → ℤ //
      ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox a b L, H u.1 = g u) ∧
        IsDiscreteHeightOn (latticeBox a b L : Set (ℤ × ℤ)) H ∧
        |(H (a, b) : ℝ) - c| ≤ R} := by
  set B : ℕ := Nat.ceil (max R 0) + 1 + L
  have hpos : ∀ g : {g : latticeBox a b L → ℤ //
      ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox a b L, H u.1 = g u) ∧
        IsDiscreteHeightOn (latticeBox a b L : Set (ℤ × ℤ)) H ∧
        |(H (a, b) : ℝ) - c| ≤ R},
      ∀ u : latticeBox a b L, -(B : ℤ) ≤ g.1 u - ⌊c⌋ ∧ g.1 u - ⌊c⌋ ≤ (B : ℤ) := by
    rintro ⟨g, H, hHg, hHdisc, hbd⟩ ⟨u, hu⟩
    dsimp only; rw [← hHg ⟨u, hu⟩]; dsimp only
    rw [coe_latticeBox, isDiscreteHeightOn_box_iff_sub_le_discreteAsymGauge] at hHdisc
    have hab : (a, b) ∈ Icc a (a + (L : ℤ)) ×ˢ Icc b (b + (L : ℤ)) := by
      rw [← coe_latticeBox, Finset.mem_coe, mem_latticeBox]; omega
    have hu' : u ∈ Icc a (a + (L : ℤ)) ×ˢ Icc b (b + (L : ℤ)) := by
      rw [← coe_latticeBox]; exact Finset.mem_coe.mpr hu
    have hup := hHdisc u hu' _ hab; have hlo := hHdisc _ hab u hu'
    rw [discreteAsymGauge_def] at hup hlo; rw [mem_latticeBox] at hu
    simp only [Prod.fst_sub, Prod.snd_sub] at hup hlo
    have := int_sub_floor_bounds hbd; omega
  exact Finite.of_injective (fun g ↦ fun u : latticeBox a b L ↦
    (⟨(g.1 u - ⌊c⌋ + (B : ℤ)).toNat, by have := hpos g u; omega⟩ : Fin (2 * B + 1)))
    fun g₁ g₂ hEq ↦ Subtype.ext (funext fun u ↦ by
      have hv : (g₁.1 u - ⌊c⌋ + (B : ℤ)).toNat = (g₂.1 u - ⌊c⌋ + (B : ℤ)).toNat :=
        congrArg Fin.val (congrFun hEq u)
      have := hpos g₁ u; have := hpos g₂ u; omega)

private lemma card_boxHeights_trivial_le (a b : ℤ) (L : ℕ) (c : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (Nat.card {g : latticeBox a b L → ℤ //
      ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox a b L, H u.1 = g u) ∧
        IsDiscreteHeightOn (latticeBox a b L : Set (ℤ × ℤ)) H ∧
        |(H (a, b) : ℝ) - c| ≤ R} : ℝ) ≤
      ((2 * Nat.ceil R + 3 : ℕ) : ℝ) * (2 : ℝ) ^ ((L + 1) ^ 2) := by
  classical
  set S := {g : latticeBox a b L → ℤ //
    ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox a b L, H u.1 = g u) ∧
      IsDiscreteHeightOn (latticeBox a b L : Set (ℤ × ℤ)) H ∧
      |(H (a, b) : ℝ) - c| ≤ R}
  set K : ℕ := Nat.ceil R
  have hbase_bd : ∀ g : S, -(K : ℤ) - 1 ≤ g.1 ⟨(a, b), by rw [mem_latticeBox]; omega⟩ - ⌊c⌋ ∧
      g.1 ⟨(a, b), by rw [mem_latticeBox]; omega⟩ - ⌊c⌋ ≤ (K : ℤ) + 1 :=
        fun ⟨g, H, hHg, _, hbd⟩ ↦ by
    dsimp only; rw [← hHg ⟨(a, b), by rw [mem_latticeBox]; omega⟩]
    simpa [K, max_eq_left hR] using int_sub_floor_bounds hbd
  let stepBit : S → Fin (L + 1) × Fin (L + 1) → Bool := fun g p ↦
    if p.2.1 = 0 then
      if p.1.1 = 0 then false
      else decide (g.1 ⟨(a + (p.1.1 : ℤ), b), by rw [mem_latticeBox]; omega⟩ -
        g.1 ⟨(a + ((p.1.1 - 1 : ℕ) : ℤ), b), by rw [mem_latticeBox]; omega⟩ = 1)
    else
      decide (g.1 ⟨(a + (p.1.1 : ℤ), b + ((p.2.1 - 1 : ℕ) : ℤ)), by rw [mem_latticeBox]; omega⟩ -
        g.1 ⟨(a + (p.1.1 : ℤ), b + (p.2.1 : ℤ)), by rw [mem_latticeBox]; omega⟩ = 1)
  let Φ : S → Fin (2 * K + 3) × (Fin (L + 1) × Fin (L + 1) → Bool) := fun g ↦
    (⟨(g.1 ⟨(a, b), by rw [mem_latticeBox]; omega⟩ - ⌊c⌋ + (K : ℤ) + 1).toNat,
      by have := hbase_bd g; omega⟩, stepBit g)
  have hstep : ∀ (g : S) (u v : ℤ × ℤ) (hu : u ∈ latticeBox a b L) (hv : v ∈ latticeBox a b L),
      (v = u + (1, 0) ∨ v = u + (0, -1)) → g.1 ⟨v, hv⟩ - g.1 ⟨u, hu⟩ = 0 ∨
        g.1 ⟨v, hv⟩ - g.1 ⟨u, hu⟩ = 1 := by
    rintro ⟨g, H, hHg, hHdisc, _⟩ u v hu hv hdir
    rw [isDiscreteHeightOn_iff] at hHdisc
    have hu' : u ∈ (latticeBox a b L : Set (ℤ × ℤ)) := Finset.mem_coe.mpr hu
    have hv' : v ∈ (latticeBox a b L : Set (ℤ × ℤ)) := Finset.mem_coe.mpr hv
    dsimp only; rw [← hHg ⟨v, hv⟩, ← hHg ⟨u, hu⟩]; dsimp only
    rcases hdir with rfl | rfl
    · exact (hHdisc u hu').1 hv'
    · exact (hHdisc u hu').2.1 hv'
  have hΦ_inj : Function.Injective Φ := by
    intro g₁ g₂ hEq
    have h0_eq : g₁.1 ⟨(a, b), by rw [mem_latticeBox]; omega⟩ =
        g₂.1 ⟨(a, b), by rw [mem_latticeBox]; omega⟩ := by
      have hidx : (Φ g₁).1.1 = (Φ g₂).1.1 := congrArg (fun x ↦ x.1.1) hEq
      have := hbase_bd g₁; have := hbase_bd g₂; dsimp only [Φ] at hidx; omega
    have hbit : stepBit g₁ = stepBit g₂ := congrArg Prod.snd hEq
    have hrow : ∀ i : ℕ, (hi : i ≤ L) →
        g₁.1 ⟨(a + (i : ℤ), b), by rw [mem_latticeBox]; omega⟩ =
        g₂.1 ⟨(a + (i : ℤ), b), by rw [mem_latticeBox]; omega⟩ := by
      intro i; induction i with
      | zero => intro _; simpa using h0_eq
      | succ i ih =>
        intro hi; have hprev := ih (Nat.le_of_succ_le hi)
        have h1 := hstep g₁ (a + (i : ℤ), b) (a + ((i + 1 : ℕ) : ℤ), b)
          (by rw [mem_latticeBox]; omega) (by rw [mem_latticeBox]; omega)
          (Or.inl (by ext <;> simp [add_assoc]))
        have h2 := hstep g₂ (a + (i : ℤ), b) (a + ((i + 1 : ℕ) : ℤ), b)
          (by rw [mem_latticeBox]; omega) (by rw [mem_latticeBox]; omega)
          (Or.inl (by ext <;> simp [add_assoc]))
        have hb := congrFun hbit (⟨i + 1, by omega⟩, ⟨0, Nat.succ_pos _⟩)
        dsimp only [stepBit] at hb
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, decide_eq_decide] at hb
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    have hall : ∀ (i j : ℕ) (hi : i ≤ L) (hj : j ≤ L),
        g₁.1 ⟨(a + (i : ℤ), b + (j : ℤ)), by rw [mem_latticeBox]; omega⟩ =
        g₂.1 ⟨(a + (i : ℤ), b + (j : ℤ)), by rw [mem_latticeBox]; omega⟩ := by
      intro i j hi; induction j with
      | zero => intro _; simpa using hrow i hi
      | succ j ih =>
        intro hj; have hprev := ih (Nat.le_of_succ_le hj)
        have h1 := hstep g₁ (a + (i : ℤ), b + ((j + 1 : ℕ) : ℤ)) (a + (i : ℤ), b + (j : ℤ))
          (by rw [mem_latticeBox]; omega) (by rw [mem_latticeBox]; omega)
          (Or.inr (by ext <;> simp; omega))
        have h2 := hstep g₂ (a + (i : ℤ), b + ((j + 1 : ℕ) : ℤ)) (a + (i : ℤ), b + (j : ℤ))
          (by rw [mem_latticeBox]; omega) (by rw [mem_latticeBox]; omega)
          (Or.inr (by ext <;> simp; omega))
        have hb := congrFun hbit (⟨i, by omega⟩, ⟨j + 1, by omega⟩)
        dsimp only [stepBit] at hb
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, decide_eq_decide] at hb
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    apply Subtype.ext; funext ⟨⟨x, y⟩, hxy⟩; rw [mem_latticeBox] at hxy
    have hpt : (⟨(x, y), by rw [mem_latticeBox]; exact hxy⟩ : latticeBox a b L) =
        ⟨(a + ((x - a).toNat : ℤ), b + ((y - b).toNat : ℤ)), by rw [mem_latticeBox]; omega⟩ :=
      Subtype.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    rw [hpt]; exact hall (x - a).toNat (y - b).toNat (by omega) (by omega)
  have hcard := Nat.card_le_card_of_injective Φ hΦ_inj
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fun, show Nat.card Bool = 2 from by simp,
    Nat.card_prod, Nat.card_fin, ← sq] at hcard
  exact_mod_cast hcard

private lemma isCompact_closedSlopeTriangle : IsCompact closedSlopeTriangle := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closedSlopeTriangle ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
  refine ⟨1, fun p hp ↦ ?_⟩
  rw [mem_closedSlopeTriangle] at hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨by linarith, hp.2.1⟩) (abs_le.mpr ⟨hp.2.2.1, by linarith⟩)

/-- **Uniform slope-net box upper bound**: for every `ε > 0`, there exists a single tolerance
`δ > 0` such that eventually for all large `L`, uniformly over all slopes
`q ∈ closedSlopeTriangle`, all shifts `(a, b) ∈ ℤ × ℤ`, and all offsets `c ∈ ℝ`, the number of
discrete height functions on `latticeBox a b L` staying within `δ L` of
`q · (u - (a, b)) + c` is at most `exp (L² (lozengeSurfaceTension q + ε))`. -/
theorem exists_uniform_boxHeights_near_affine_le {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ L : ℕ in atTop, ∀ q ∈ closedSlopeTriangle, ∀ (a b : ℤ) (c : ℝ),
      (Nat.card {g : latticeBox a b L → ℤ //
          ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox a b L, H u.1 = g u) ∧
            IsDiscreteHeightOn (latticeBox a b L : Set (ℤ × ℤ)) H ∧
            ∀ u ∈ latticeBox a b L,
              |(H u : ℝ) - (q.1 * ((u.1 - a : ℤ) : ℝ) + q.2 * ((u.2 - b : ℤ) : ℝ) + c)| ≤
                δ * (L : ℝ)} : ℝ) ≤
        Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension q + ε)) := by
  classical
  have hpt : ∀ p ∈ closedSlopeTriangle,
      ∃ δp > 0, ∃ ρp > 0, ∃ Lp : ℕ, ρp ≤ δp / 4 ∧
        (∀ q, Dist.dist q p < ρp → |lozengeSurfaceTension q - lozengeSurfaceTension p| < ε / 2) ∧
        (∀ L ≥ Lp, ∀ (a b : ℤ) (c : ℝ),
          (Nat.card {g : latticeBox a b L → ℤ //
              ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox a b L, H u.1 = g u) ∧
                IsDiscreteHeightOn (latticeBox a b L : Set (ℤ × ℤ)) H ∧
                ∀ u ∈ latticeBox a b L,
                  |(H u : ℝ) - (p.1 * ((u.1 - a : ℤ) : ℝ) + p.2 * ((u.2 - b : ℤ) : ℝ) + c)| ≤
                    δp * (L : ℝ)} : ℝ) ≤
            Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p + ε / 2))) := by
    intro p hp
    obtain ⟨δp, hδp, hev⟩ := eventually_card_boxHeights_near_affine_le hp (half_pos hε)
    obtain ⟨Lp, hLp⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp
      (continuous_lozengeSurfaceTension.continuousAt (x := p)) (ε / 2) (half_pos hε)
    refine ⟨δp, hδp, min r (δp / 4), lt_min hr_pos (by positivity), Lp, min_le_right _ _,
      fun q hq ↦ by simpa [Real.dist_eq] using hr (lt_of_lt_of_le hq (min_le_left _ _)), hLp⟩
  choose δp hδp ρp hρp Lp hLp_le hcont hbound using hpt
  obtain ⟨F, hF_cov⟩ := isCompact_closedSlopeTriangle.elim_finite_subcover
    (fun p : closedSlopeTriangle ↦ Metric.ball p.1 (ρp p.1 p.2))
    (fun _ ↦ Metric.isOpen_ball)
    fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hρp p hp)⟩
  have hF_ne : F.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have := hF_cov (show ((0 : ℝ), (0 : ℝ)) ∈ closedSlopeTriangle by
      rw [mem_closedSlopeTriangle]; norm_num)
    simp [hempty] at this
  let δ : ℝ := F.inf' hF_ne fun p ↦ δp p.1 p.2 / 2
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun p _ ↦ half_pos (hδp p.1 p.2)
  refine ⟨δ, hδ_pos, Filter.eventually_atTop.mpr
    ⟨F.sup' hF_ne fun p ↦ Lp p.1 p.2, fun L hL q hq a b c ↦ ?_⟩⟩
  have hq_mem := hF_cov hq; simp only [Set.mem_iUnion, exists_prop] at hq_mem
  obtain ⟨p, hpF, hqp⟩ := hq_mem
  have hδ_le : δ ≤ δp p.1 p.2 / 2 := Finset.inf'_le (fun p ↦ δp p.1 p.2 / 2) hpF
  have hL_ge : Lp p.1 p.2 ≤ L := (Finset.le_sup' (fun p ↦ Lp p.1 p.2) hpF).trans hL
  have hdist : dist q p.1 < ρp p.1 p.2 := Metric.mem_ball.mp hqp
  have hσ_le : lozengeSurfaceTension p.1 + ε / 2 ≤ lozengeSurfaceTension q + ε := by
    linarith [(abs_le.mp (hcont p.1 p.2 q hdist).le).1]
  have hsub : ∀ u ∈ latticeBox a b L, ∀ H : (ℤ × ℤ) → ℤ,
      |(H u : ℝ) - (q.1 * ((u.1 - a : ℤ) : ℝ) + q.2 * ((u.2 - b : ℤ) : ℝ) + c)| ≤ δ * (L : ℝ) →
      |(H u : ℝ) - (p.1.1 * ((u.1 - a : ℤ) : ℝ) + p.1.2 * ((u.2 - b : ℤ) : ℝ) + c)| ≤
        δp p.1 p.2 * (L : ℝ) := by
    intro u hu H hclose; rw [mem_latticeBox] at hu
    have h1a : 0 ≤ ((u.1 - a : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ u.1 - a)
    have h1b : ((u.1 - a : ℤ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : u.1 - a ≤ (L : ℤ))
    have h2a : 0 ≤ ((u.2 - b : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ u.2 - b)
    have h2b : ((u.2 - b : ℤ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : u.2 - b ≤ (L : ℤ))
    have hpd := Prod.dist_eq (x := q) (y := p.1); rw [Real.dist_eq, Real.dist_eq] at hpd
    have hd1 : |q.1 - p.1.1| ≤ ρp p.1 p.2 := ((le_max_left _ _).trans_eq hpd.symm).trans hdist.le
    have hd2 : |q.2 - p.1.2| ≤ ρp p.1 p.2 := ((le_max_right _ _).trans_eq hpd.symm).trans hdist.le
    have hlin := abs_add_le ((q.1 - p.1.1) * ((u.1 - a : ℤ) : ℝ))
      ((q.2 - p.1.2) * ((u.2 - b : ℤ) : ℝ))
    rw [abs_mul, abs_mul, abs_of_nonneg h1a, abs_of_nonneg h2a] at hlin
    have htri := abs_add_le
      ((H u : ℝ) - (q.1 * ((u.1 - a : ℤ) : ℝ) + q.2 * ((u.2 - b : ℤ) : ℝ) + c))
      ((q.1 - p.1.1) * ((u.1 - a : ℤ) : ℝ) + (q.2 - p.1.2) * ((u.2 - b : ℤ) : ℝ))
    rw [show (H u : ℝ) - (p.1.1 * ((u.1 - a : ℤ) : ℝ) + p.1.2 * ((u.2 - b : ℤ) : ℝ) + c) =
      ((H u : ℝ) - (q.1 * ((u.1 - a : ℤ) : ℝ) + q.2 * ((u.2 - b : ℤ) : ℝ) + c)) +
      ((q.1 - p.1.1) * ((u.1 - a : ℤ) : ℝ) + (q.2 - p.1.2) * ((u.2 - b : ℤ) : ℝ)) by ring]
    have hρ_le := hLp_le p.1 p.2; have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith [mul_le_mul hd1 h1b h1a (hρp p.1 p.2).le, mul_le_mul hd2 h2b h2a (hρp p.1 p.2).le]
  let Sq := {g : latticeBox a b L → ℤ //
    ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox a b L, H u.1 = g u) ∧
      IsDiscreteHeightOn (latticeBox a b L : Set (ℤ × ℤ)) H ∧
      ∀ u ∈ latticeBox a b L,
        |(H u : ℝ) - (q.1 * ((u.1 - a : ℤ) : ℝ) + q.2 * ((u.2 - b : ℤ) : ℝ) + c)| ≤ δ * (L : ℝ)}
  let Sp := {g : latticeBox a b L → ℤ //
    ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox a b L, H u.1 = g u) ∧
      IsDiscreteHeightOn (latticeBox a b L : Set (ℤ × ℤ)) H ∧
      ∀ u ∈ latticeBox a b L,
        |(H u : ℝ) - (p.1.1 * ((u.1 - a : ℤ) : ℝ) + p.1.2 * ((u.2 - b : ℤ) : ℝ) + c)| ≤
          δp p.1 p.2 * (L : ℝ)}
  have hSbig_fin := finite_boxHeights_near_const a b L c (δp p.1 p.2 * (L : ℝ))
  have hSp_fin : Finite Sp :=
    Finite.of_injective
      (fun g : Sp ↦ (⟨g.1, g.2.imp fun H ⟨h1, h2, h3⟩ ↦
        ⟨h1, h2, by simpa using h3 (a, b) (by rw [mem_latticeBox]; omega)⟩⟩ :
        {g : latticeBox a b L → ℤ //
          ∃ H : (ℤ × ℤ) → ℤ, (∀ u : latticeBox a b L, H u.1 = g u) ∧
            IsDiscreteHeightOn (latticeBox a b L : Set (ℤ × ℤ)) H ∧
            |(H (a, b) : ℝ) - c| ≤ δp p.1 p.2 * (L : ℝ)}))
      (fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
  have hcard_le : Nat.card Sq ≤ Nat.card Sp :=
    Nat.card_le_card_of_injective
      (fun g : Sq ↦ (⟨g.1, g.2.imp fun H ⟨h1, h2, h3⟩ ↦
        ⟨h1, h2, fun u hu ↦ hsub u hu H (h3 u hu)⟩⟩ : Sp))
      (fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
  calc (Nat.card Sq : ℝ)
      ≤ (Nat.card Sp : ℝ) := by exact_mod_cast hcard_le
    _ ≤ Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension p.1 + ε / 2)) :=
        hbound p.1 p.2 L hL_ge a b c
    _ ≤ Real.exp (((L : ℝ) ^ 2) * (lozengeSurfaceTension q + ε)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hσ_le (sq_nonneg _))

/-! ### 2. Macroscopic Box-Cover Upper Bound via Fubini Random Grid Shift -/

private lemma boxAvg_lip_comp {U : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → ℝ}
    (hH_lip : LipschitzOnWith 2 H (closure U)) {s : ℝ} (hs : 0 < s)
    {φ₁ φ₀ : (ℝ × ℝ) → ℝ → ℝ × ℝ}
    (hcont : ∀ z ∈ innerBoxRegion U s, ContinuousOn (fun t ↦ H (φ₁ z t) - H (φ₀ z t)) (Icc 0 s))
    (hmem : ∀ z ∈ innerBoxRegion U s, ∀ t ∈ Icc (0 : ℝ) s,
      φ₁ z t ∈ closure U ∧ φ₀ z t ∈ closure U)
    (hdist : ∀ z w : ℝ × ℝ, ∀ t : ℝ,
      dist (φ₁ z t) (φ₁ w t) = dist z w ∧ dist (φ₀ z t) (φ₀ w t) = dist z w)
    {z w : ℝ × ℝ} (hz : z ∈ innerBoxRegion U s) (hw : w ∈ innerBoxRegion U s) :
    |s⁻¹ ^ 2 * (∫ t in (0 : ℝ)..s, (H (φ₁ z t) - H (φ₀ z t))) -
      s⁻¹ ^ 2 * (∫ t in (0 : ℝ)..s, (H (φ₁ w t) - H (φ₀ w t)))| ≤ 4 * s⁻¹ * dist z w := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (s⁻¹)),
    ← intervalIntegral.integral_sub
      ((hcont z hz).intervalIntegrable_of_Icc hs.le)
      ((hcont w hw).intervalIntegrable_of_Icc hs.le)]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) s,
      ‖(H (φ₁ z t) - H (φ₀ z t)) - (H (φ₁ w t) - H (φ₀ w t))‖ ≤ 4 * dist z w := by
    intro t ht; rw [Set.uIoc_of_le hs.le] at ht
    have hm1 := hmem z hz t ⟨ht.1.le, ht.2⟩; have hm2 := hmem w hw t ⟨ht.1.le, ht.2⟩
    have hd1 : |H (φ₁ z t) - H (φ₁ w t)| ≤ 2 * dist z w := by
      have h := hH_lip.dist_le_mul _ hm1.1 _ hm2.1
      rw [Real.dist_eq, (hdist z w t).1] at h; exact_mod_cast h
    have hd0 : |H (φ₀ z t) - H (φ₀ w t)| ≤ 2 * dist z w := by
      have h := hH_lip.dist_le_mul _ hm1.2 _ hm2.2
      rw [Real.dist_eq, (hdist z w t).2] at h; exact_mod_cast h
    rw [Real.norm_eq_abs, show (H (φ₁ z t) - H (φ₀ z t)) - (H (φ₁ w t) - H (φ₀ w t)) =
      (H (φ₁ z t) - H (φ₁ w t)) - (H (φ₀ z t) - H (φ₀ w t)) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hs] at hint
  calc s⁻¹ ^ 2 * |∫ t in (0 : ℝ)..s, ((H (φ₁ z t) - H (φ₀ z t)) - (H (φ₁ w t) - H (φ₀ w t)))|
      ≤ s⁻¹ ^ 2 * (4 * dist z w * s) := mul_le_mul_of_nonneg_left hint (sq_nonneg _)
    _ = 4 * s⁻¹ * dist z w := by field_simp

private lemma continuousOn_boxAvgGrad {U : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → ℝ}
    (hH_lip : LipschitzOnWith 2 H (closure U)) {s : ℝ} (hs : 0 < s) :
    ContinuousOn (boxAvgGrad s H) (innerBoxRegion U s) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨4 * s⁻¹, by positivity⟩)
    fun z hz w hw ↦ ?_).continuousOn
  change dist (boxAvgGrad s H z) (boxAvgGrad s H w) ≤ 4 * s⁻¹ * dist z w
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, boxAvgGrad_fst, boxAvgGrad_fst,
    boxAvgGrad_snd, boxAvgGrad_snd]
  have hmem0t : ∀ p ∈ innerBoxRegion U s, ∀ t ∈ Icc (0 : ℝ) s, (p.1, p.2 + t) ∈ closure U := by
    intro p hp t ht
    have h1 := subset_closure ((mem_innerBoxRegion.mp hp).2 (0, t) ⟨⟨le_rfl, hs.le⟩, ht⟩)
    have h2 : p + (0, t) = (p.1, p.2 + t) := by ext <;> simp
    rwa [h2] at h1
  have hmemt0 : ∀ p ∈ innerBoxRegion U s, ∀ t ∈ Icc (0 : ℝ) s, (p.1 + t, p.2) ∈ closure U := by
    intro p hp t ht
    have h1 := subset_closure ((mem_innerBoxRegion.mp hp).2 (t, 0) ⟨ht, ⟨le_rfl, hs.le⟩⟩)
    have h2 : p + (t, 0) = (p.1 + t, p.2) := by ext <;> simp
    rwa [h2] at h1
  refine max_le ?_ ?_
  · exact boxAvg_lip_comp hH_lip hs
      (φ₁ := fun p t ↦ (p.1 + s, p.2 + t)) (φ₀ := fun p t ↦ (p.1, p.2 + t))
      (fun p hp ↦ (hH_lip.continuousOn.comp
        (continuous_const.prodMk (continuous_const.add continuous_id)).continuousOn
        fun t ht ↦ subset_closure ((mem_innerBoxRegion.mp hp).2 (s, t) ⟨⟨hs.le, le_rfl⟩, ht⟩)).sub
        (hH_lip.continuousOn.comp
          (continuous_const.prodMk (continuous_const.add continuous_id)).continuousOn
          fun t ht ↦ hmem0t p hp t ht))
      (fun p hp t ht ↦ ⟨subset_closure ((mem_innerBoxRegion.mp hp).2 (s, t) ⟨⟨hs.le, le_rfl⟩, ht⟩),
        hmem0t p hp t ht⟩)
      (fun _ _ _ ↦ ⟨by simp [Prod.dist_eq, Real.dist_eq], by simp [Prod.dist_eq,
        Real.dist_eq]⟩) hz hw
  · exact boxAvg_lip_comp hH_lip hs
      (φ₁ := fun p t ↦ (p.1 + t, p.2 + s)) (φ₀ := fun p t ↦ (p.1 + t, p.2))
      (fun p hp ↦ (hH_lip.continuousOn.comp
        ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
        fun t ht ↦ subset_closure ((mem_innerBoxRegion.mp hp).2 (t, s) ⟨ht, ⟨hs.le, le_rfl⟩⟩)).sub
        (hH_lip.continuousOn.comp
          ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
          fun t ht ↦ hmemt0 p hp t ht))
      (fun p hp t ht ↦ ⟨subset_closure ((mem_innerBoxRegion.mp hp).2 (t, s) ⟨ht, ⟨hs.le, le_rfl⟩⟩),
        hmemt0 p hp t ht⟩)
      (fun _ _ _ ↦ ⟨by simp [Prod.dist_eq, Real.dist_eq], by simp [Prod.dist_eq,
        Real.dist_eq]⟩) hz hw

private def goodBoxSet (U : Set (ℝ × ℝ)) (H : (ℝ × ℝ) → ℝ) (τ s : ℝ) : Set (ℝ × ℝ) :=
  {z ∈ innerBoxRegion U s | ∀ y ∈ Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) s,
    |H (z + y) - (H z + (boxAvgGrad s H z).1 * y.1 + (boxAvgGrad s H z).2 * y.2)| ≤ τ * s}

private lemma measurableSet_goodBoxSet {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {H : (ℝ × ℝ) → ℝ} (hH : IsAdmissibleHeight U H) (τ : ℝ) {s : ℝ} (hs : 0 < s) :
    MeasurableSet (goodBoxSet U H τ s) := by
  let Q : Set (ℝ × ℝ) := Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) s
  have hrel : IsClosed {z : innerBoxRegion U s |
      ∀ y ∈ Q, |H (z.1 + y) - (H z.1 + (boxAvgGrad s H z.1).1 * y.1 +
        (boxAvgGrad s H z.1).2 * y.2)| ≤ τ * s} := by
    rw [show {z : innerBoxRegion U s |
        ∀ y ∈ Q, |H (z.1 + y) - (H z.1 + (boxAvgGrad s H z.1).1 * y.1 +
          (boxAvgGrad s H z.1).2 * y.2)| ≤ τ * s} =
        ⋂ y : Q, {z : innerBoxRegion U s |
          |H (z.1 + y.1) - (H z.1 + (boxAvgGrad s H z.1).1 * y.1.1 +
            (boxAvgGrad s H z.1).2 * y.1.2)| ≤ τ * s} from by ext z; simp]
    refine isClosed_iInter fun y ↦ isClosed_le ?_ continuous_const
    have hz := hH.continuousOn_closure.comp_continuous continuous_subtype_val
      fun z : innerBoxRegion U s ↦ subset_closure (innerBoxRegion_subset U s z.2)
    have hzy := hH.continuousOn_closure.comp_continuous
      (continuous_subtype_val.add continuous_const)
      fun z : innerBoxRegion U s ↦ subset_closure ((mem_innerBoxRegion.mp z.2).2 y.1 y.2)
    have hbg := (continuousOn_boxAvgGrad hH.lipschitzOnWith hs).comp_continuous
      continuous_subtype_val fun z : innerBoxRegion U s ↦ z.2
    exact (hzy.sub ((hz.add ((continuous_fst.comp hbg).mul continuous_const)).add
      ((continuous_snd.comp hbg).mul continuous_const))).abs
  obtain ⟨F, hF_closed, hF_eq⟩ := isClosed_induced_iff.mp hrel
  have heq : goodBoxSet U H τ s = innerBoxRegion U s ∩ F := by
    ext z; constructor
    · intro hz
      refine ⟨hz.1, ?_⟩
      change (⟨z, hz.1⟩ : innerBoxRegion U s) ∈ Subtype.val ⁻¹' F
      rw [hF_eq]; exact hz.2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have h : (⟨z, h1⟩ : innerBoxRegion U s) ∈ Subtype.val ⁻¹' F := h2
      rw [hF_eq] at h; exact h
  rw [heq]; exact (isOpen_innerBoxRegion hU s).measurableSet.inter hF_closed.measurableSet

private lemma tendsto_volume_real_diff_goodBoxSet {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) {H : (ℝ × ℝ) → ℝ} (hH : IsAdmissibleHeight U H)
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun s : ℝ ↦ volume.real (U \ goodBoxSet U H τ s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let ind : ℝ → (ℝ × ℝ) → ℝ := fun s ↦ (U \ goodBoxSet U H τ s).indicator (fun _ ↦ (1 : ℝ))
  have hint_eq : ∀ s > 0, ∫ z in U, ind s z = volume.real (U \ goodBoxSet U H τ s) := fun s hs ↦ by
    rw [MeasureTheory.setIntegral_indicator
        (hU.measurableSet.diff (measurableSet_goodBoxSet hU hH τ hs)),
      inter_eq_right.mpr sdiff_subset, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  have hdom : Tendsto (fun s : ℝ ↦ ∫ z in U, ind s z) (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ in U, (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ × ℝ ↦ (1 : ℝ)) ?_ ?_ (integrableOn_const hbdd.measure_lt_top.ne) ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact aestronglyMeasurable_const.indicator
        (hU.measurableSet.diff (measurableSet_goodBoxSet hU hH τ hs))
    · exact Eventually.of_forall fun s ↦ Eventually.of_forall fun z ↦ by
        dsimp only [ind]; by_cases hz : z ∈ U \ goodBoxSet U H τ s <;> simp [hz]
    · filter_upwards [ae_restrict_mem hU.measurableSet, hH.ae_differentiableAt hU] with z hz hdiff
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU z hz
      have hbg_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (boxAvgGrad s H z) (gradientPair H z) < τ / 4 :=
        (Metric.tendsto_nhds.mp (tendsto_boxAvgGrad_of_differentiableAt hU hH.continuousOn_closure
          hz hdiff)) (τ / 4) (by positivity)
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
        ((Asymptotics.isLittleO_iff.mp hdiff.hasFDerivAt.isLittleO) (show 0 < τ / 2 by positivity))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hr_pos) (half_pos hr₁_pos)), hbg_ev]
        with s hs hbg_s
      have hz_in : z ∈ innerBoxRegion U s := by
        rw [mem_innerBoxRegion]; refine ⟨hz, fun y hy ↦ hr_ball ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Prod.norm_def, Real.norm_eq_abs,
          Real.norm_eq_abs]
        have hs_lt : s < r / 2 := lt_of_lt_of_le hs.2 (min_le_left _ _)
        exact max_lt (by rw [abs_of_nonneg hy.1.1]; linarith [hy.1.2])
          (by rw [abs_of_nonneg hy.2.1]; linarith [hy.2.2])
      have hz_good : z ∈ goodBoxSet U H τ s := by
        refine ⟨hz_in, fun y hy ↦ ?_⟩
        have hy_norm : ‖y‖ ≤ s := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
          exact max_le (by rw [abs_of_nonneg hy.1.1]; exact hy.1.2)
            (by rw [abs_of_nonneg hy.2.1]; exact hy.2.2)
        have hrem := hr₁ (show dist (z + y) z < r₁ by
          rw [dist_eq_norm, add_sub_cancel_left]
          exact hy_norm.trans_lt
            (lt_of_lt_of_le hs.2 (min_le_right _ _) |>.trans (half_lt_self hr₁_pos)))
        rw [add_sub_cancel_left, Real.norm_eq_abs] at hrem
        have hfd : fderiv ℝ H z y = (gradientPair H z).1 * y.1 + (gradientPair H z).2 * y.2 := by
          conv_lhs => rw [show y =
            y.1 • ((1 : ℝ), (0 : ℝ)) + y.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, gradientPair_fst,
            gradientPair_snd]; ring
        rw [hfd] at hrem
        have hpd := Prod.dist_eq (x := gradientPair H z) (y := boxAvgGrad s H z)
        rw [Real.dist_eq, Real.dist_eq] at hpd
        have hbg_sym : dist (gradientPair H z) (boxAvgGrad s H z) ≤ τ / 4 := by
          rw [_root_.dist_comm]; exact hbg_s.le
        have hd1 := ((le_max_left _ _).trans_eq hpd.symm).trans hbg_sym
        have hd2 := ((le_max_right _ _).trans_eq hpd.symm).trans hbg_sym
        have hdg := abs_add_le (((gradientPair H z).1 - (boxAvgGrad s H z).1) * y.1)
          (((gradientPair H z).2 - (boxAvgGrad s H z).2) * y.2)
        rw [abs_mul, abs_mul, abs_of_nonneg hy.1.1, abs_of_nonneg hy.2.1] at hdg
        rw [show H (z + y) - (H z + (boxAvgGrad s H z).1 * y.1 + (boxAvgGrad s H z).2 * y.2) =
          (H (z + y) - H z - ((gradientPair H z).1 * y.1 + (gradientPair H z).2 * y.2)) +
          (((gradientPair H z).1 - (boxAvgGrad s H z).1) * y.1 +
            ((gradientPair H z).2 - (boxAvgGrad s H z).2) * y.2) by ring]
        have hm1 := mul_le_mul hd1 hy.1.2 hy.1.1 (by positivity)
        have hm2 := mul_le_mul hd2 hy.2.2 hy.2.1 (by positivity)
        exact (abs_add_le _ _).trans (by nlinarith)
      simp [ind, hz_good]
  rw [MeasureTheory.integral_zero] at hdom
  exact hdom.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun s hs ↦ hint_eq s hs)

private lemma volume_real_Ioc_prod_Ioc' {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (Ioc a b ×ˢ Ioc c d) = (b - a) * (d - c) := by
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
      funext fun x ↦ Finset.sum_insert ha,
      MeasureTheory.integral_add (hf a (Finset.mem_insert_self a t))
        (integrable_finset_sum' t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma pairwiseDisjoint_gridBoxes {s : ℝ} (hs : 0 < s) (θ : ℝ × ℝ) (S : Set (ℤ × ℤ)) :
    S.PairwiseDisjoint fun p : ℤ × ℤ ↦
      Ioc (θ.1 + (p.1 : ℝ) * s) (θ.1 + (p.1 : ℝ) * s + s) ×ˢ
        Ioc (θ.2 + (p.2 : ℝ) * s) (θ.2 + (p.2 : ℝ) * s + s) := by
  intro p _ q _ hpq; rw [Function.onFun, Set.disjoint_left]; intro z hzp hzq
  have hcoord : ∀ (a b : ℤ) (c x : ℝ),
      c + (a : ℝ) * s < x → x ≤ c + (a : ℝ) * s + s →
      c + (b : ℝ) * s < x → x ≤ c + (b : ℝ) * s + s → a = b := fun a b c x h1 h2 h3 h4 ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h
    · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ b)
      nlinarith
    · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ a)
      nlinarith
  exact hpq (Prod.ext (hcoord p.1 q.1 θ.1 z.1 hzp.1.1 hzp.1.2 hzq.1.1 hzq.1.2)
    (hcoord p.2 q.2 θ.2 z.2 hzp.2.1 hzp.2.2 hzq.2.1 hzq.2.2))

private lemma exists_grid_shift_sum_le {F : (ℝ × ℝ) → ℝ} {s : ℝ} (hs : 0 < s) (M : ℕ)
    (hF_int : Integrable F volume)
    (hF_supp : ∀ z, z ∉ Ioc (-(M : ℝ) * s) (((M : ℝ) + 1) * s) ×ˢ
        Ioc (-(M : ℝ) * s) (((M : ℝ) + 1) * s) → F z = 0) :
    ∃ θ ∈ Ioc (0 : ℝ) s ×ˢ Ioc (0 : ℝ) s,
      ∑ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        s ^ 2 * F (θ.1 + (i : ℝ) * s, θ.2 + (j : ℝ) * s) ≤ ∫ z, F z := by
  have : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  set Q : Set (ℝ × ℝ) := Ioc (0 : ℝ) s ×ˢ Ioc (0 : ℝ) s
  set J : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  set G : (ℝ × ℝ) → ℝ := fun θ ↦ ∑ i ∈ J, ∑ j ∈ J, F (θ.1 + (i : ℝ) * s, θ.2 + (j : ℝ) * s)
  have hshift : ∀ i j : ℤ, ∫ θ in Q, F (θ.1 + (i : ℝ) * s, θ.2 + (j : ℝ) * s) =
      ∫ z in Ioc ((i : ℝ) * s) ((i : ℝ) * s + s) ×ˢ Ioc ((j : ℝ) * s) ((j : ℝ) * s + s), F z := by
    intro i j; let a : ℝ × ℝ := ((i : ℝ) * s, (j : ℝ) * s)
    let Sij : Set (ℝ × ℝ) :=
      Ioc ((i : ℝ) * s) ((i : ℝ) * s + s) ×ˢ Ioc ((j : ℝ) * s) ((j : ℝ) * s + s)
    have hpre : (fun θ : ℝ × ℝ ↦ θ + a) ⁻¹' Sij = Q := by
      ext ⟨x, y⟩; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Prod.fst_add,
        Prod.snd_add, a, Sij, Q]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩⟩
    have h1 := (measurePreserving_add_right volume a).setIntegral_preimage_emb
      (measurableEmbedding_addRight a) F Sij
    rw [hpre, show (fun θ : ℝ × ℝ ↦ F (θ + a)) =
      fun θ : ℝ × ℝ ↦ F (θ.1 + (i : ℝ) * s, θ.2 + (j : ℝ) * s) from
      funext fun θ ↦ by simp [a, Prod.add_def]] at h1
    exact h1
  have hint_t : ∀ i j : ℤ, IntegrableOn (fun θ : ℝ × ℝ ↦ F (θ.1 + (i : ℝ) * s, θ.2 + (j : ℝ) * s))
      Q volume := fun i j ↦ by
    have h := hF_int.comp_add_right ((i : ℝ) * s, (j : ℝ) * s)
    rw [show (fun θ : ℝ × ℝ ↦ F (θ + ((i : ℝ) * s, (j : ℝ) * s))) =
      fun θ : ℝ × ℝ ↦ F (θ.1 + (i : ℝ) * s, θ.2 + (j : ℝ) * s) from
      funext fun θ ↦ by simp [Prod.add_def]] at h
    exact h.integrableOn
  have hG_int : IntegrableOn G Q volume :=
    integrable_finset_sum' J fun i _ ↦ integrable_finset_sum' J fun j _ ↦ hint_t i j
  have hG_integral : ∫ θ in Q, G θ = ∫ z, F z := by
    rw [integral_finset_sum' J fun i _ ↦ integrable_finset_sum' J fun j _ ↦ hint_t i j]
    simp_rw [integral_finset_sum' J fun j _ ↦ hint_t _ j, hshift]
    let B : ℤ × ℤ → Set (ℝ × ℝ) := fun p ↦
      Ioc ((p.1 : ℝ) * s) ((p.1 : ℝ) * s + s) ×ˢ Ioc ((p.2 : ℝ) * s) ((p.2 : ℝ) * s + s)
    have hB_disj : (↑(J ×ˢ J) : Set (ℤ × ℤ)).PairwiseDisjoint B := by
      have h0 := pairwiseDisjoint_gridBoxes hs (0, 0) (↑(J ×ˢ J) : Set (ℤ × ℤ))
      simpa only [zero_add] using h0
    rw [show ∑ i ∈ J, ∑ j ∈ J, ∫ z in B (i, j), F z = ∑ p ∈ J ×ˢ J, ∫ z in B p, F z from
      (Finset.sum_product' J J _).symm,
      ← MeasureTheory.integral_biUnion_finset (J ×ˢ J)
        (fun _ _ ↦ measurableSet_Ioc.prod measurableSet_Ioc) hB_disj
        (fun _ _ ↦ hF_int.integrableOn)]
    have hunion : (⋃ p ∈ J ×ˢ J, B p) =
        Ioc (-(M : ℝ) * s) (((M : ℝ) + 1) * s) ×ˢ Ioc (-(M : ℝ) * s) (((M : ℝ) + 1) * s) := by
      ext ⟨x, y⟩; simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_Icc, Set.mem_prod,
        Set.mem_Ioc, B, J, exists_prop]
      constructor
      · rintro ⟨⟨i, j⟩, ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
        have : -(M : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
        have : (i : ℝ) ≤ (M : ℝ) := by exact_mod_cast hi2
        have : -(M : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        have : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj2
        exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
      · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
        have h1d : ∀ t : ℝ, -(M : ℝ) * s < t → t ≤ ((M : ℝ) + 1) * s →
            ∃ k : ℤ, (-(M : ℤ) ≤ k ∧ k ≤ (M : ℤ)) ∧ (k : ℝ) * s < t ∧ t ≤ (k : ℝ) * s + s := by
          intro t ht1 ht2; set k : ℤ := ⌈t / s⌉ - 1
          have hlo : -(M : ℤ) < ⌈t / s⌉ := by
            exact_mod_cast lt_of_lt_of_le ((lt_div_iff₀ hs).mpr ht1) (Int.le_ceil _)
          have hhi : ⌈t / s⌉ ≤ (M : ℤ) + 1 :=
            Int.ceil_le.mpr (by push_cast; exact (div_le_iff₀ hs).mpr ht2)
          have h1 : (k : ℝ) < t / s := by
            have := Int.ceil_lt_add_one (t / s); push_cast [k]; linarith
          have h2 : t / s ≤ (k : ℝ) + 1 := by have := Int.le_ceil (t / s); push_cast [k]; linarith
          exact ⟨k, ⟨by omega, by omega⟩, (lt_div_iff₀ hs).mp h1,
            by linarith [(div_le_iff₀ hs).mp h2]⟩
        obtain ⟨i, hi, hix1, hix2⟩ := h1d x hx1 hx2; obtain ⟨j, hj, hjy1, hjy2⟩ := h1d y hy1 hy2
        exact ⟨(i, j), ⟨hi, hj⟩, ⟨hix1, hix2⟩, ⟨hjy1, hjy2⟩⟩
    rw [hunion, ← MeasureTheory.integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Ioc (-(M : ℝ) * s) (((M : ℝ) + 1) * s) ×ˢ
        Ioc (-(M : ℝ) * s) (((M : ℝ) + 1) * s)
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, hF_supp z hz]
  by_contra hno; push Not at hno; set I : ℝ := ∫ z, F z
  have hgt : ∀ θ ∈ Q, I / s ^ 2 < G θ := fun θ hθ ↦ by
    have hmul : s ^ 2 * G θ =
        ∑ i ∈ J, ∑ j ∈ J, s ^ 2 * F (θ.1 + (i : ℝ) * s, θ.2 + (j : ℝ) * s) := by
      simp_rw [G, Finset.mul_sum]
    exact (div_lt_iff₀' (sq_pos_of_pos hs)).mpr (hmul ▸ hno θ hθ)
  have hvolQ : 0 < volume Q := pos_iff_ne_zero.mpr fun h0 ↦ by
    have hvr := volume_real_Ioc_prod_Ioc' hs.le hs.le
    rw [Measure.real, h0, ENNReal.toReal_zero] at hvr; nlinarith
  have hvolQ_lt : volume Q < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hpos_int : 0 < ∫ θ in Q, (G θ - I / s ^ 2) := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae]
    · calc (0 : ENNReal) < volume Q := hvolQ
        _ = volume.restrict Q Q := by
            rw [Measure.restrict_apply (measurableSet_Ioc.prod measurableSet_Ioc), Set.inter_self]
        _ ≤ volume.restrict Q (Function.support (fun θ ↦ G θ - I / s ^ 2)) :=
            measure_mono fun θ hθ ↦ sub_ne_zero.mpr (hgt θ hθ).ne'
    · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with θ hθ
      exact sub_nonneg.mpr (hgt θ hθ).le
    · exact hG_int.sub (integrableOn_const hvolQ_lt.ne)
  rw [MeasureTheory.integral_sub hG_int (integrableOn_const hvolQ_lt.ne),
    MeasureTheory.setIntegral_const, volume_real_Ioc_prod_Ioc' hs.le hs.le, sub_zero, ← sq,
    smul_eq_mul, mul_div_cancel₀ _ (sq_pos_of_pos hs).ne', hG_integral] at hpos_int
  linarith

private lemma eventually_bad_box_triv_le {s δ ε₁ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hε₁ : 0 < ε₁) :
    ∀ᶠ n : ℕ in atTop,
      let L : ℕ := Nat.floor (s * (n : ℝ)) + 2
      ((2 * Nat.ceil (δ * (n : ℝ)) + 3 : ℕ) : ℝ) * (2 : ℝ) ^ ((L + 1) ^ 2) ≤
        Real.exp (((L : ℝ) ^ 2) * (2 + ε₁)) := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (20 / s) ((10 * δ + 40) / s ^ 2))
  refine Filter.eventually_atTop.mpr ⟨max N₁ 10, fun n hn ↦ ?_⟩
  set L : ℕ := Nat.floor (s * (n : ℝ)) + 2
  have hngt : max (20 / s) ((10 * δ + 40) / s ^ 2) < (n : ℝ) :=
    lt_of_lt_of_le hN₁ (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
  have hsn : 20 < s * (n : ℝ) := by
    linarith [(div_lt_iff₀ hs).mp (lt_of_le_of_lt (le_max_left _ _) hngt)]
  have hL_ge : s * (n : ℝ) ≤ (L : ℝ) := by
    have := Nat.lt_floor_add_one (s * (n : ℝ)); push_cast [L]; linarith
  have hL20 : 20 < (L : ℝ) := lt_of_lt_of_le hsn hL_ge
  have hpref : ((2 * Nat.ceil (δ * (n : ℝ)) + 3 : ℕ) : ℝ) ≤
      Real.exp (((L : ℝ) ^ 2) * (1 / 2)) := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ δ * (n : ℝ) by positivity)
    have hsq : 10 * δ + 40 < s ^ 2 * (n : ℝ) := by
      linarith [(div_lt_iff₀ (sq_pos_of_pos hs)).mp (lt_of_le_of_lt (le_max_right _ _) hngt)]
    have hL2 : s ^ 2 * (n : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by nlinarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 10 ≤ n := (le_max_right _ _).trans hn; exact_mod_cast (by omega : 1 ≤ n)
    exact (show ((2 * Nat.ceil (δ * (n : ℝ)) + 3 : ℕ) : ℝ) ≤ ((L : ℝ) ^ 2) * (1 / 2) + 1 by
      push_cast; nlinarith).trans (Real.add_one_le_exp _)
  have hpow : (2 : ℝ) ^ ((L + 1) ^ 2) ≤ Real.exp (((L : ℝ) ^ 2) * (3 / 2)) := by
    rw [← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ ((L + 1) ^ 2) by positivity)]
    refine Real.exp_le_exp.mpr ?_; rw [Real.log_pow]
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    have : (((L + 1) ^ 2 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (L : ℝ) ^ 2 := by push_cast; nlinarith
    nlinarith
  calc ((2 * Nat.ceil (δ * (n : ℝ)) + 3 : ℕ) : ℝ) * (2 : ℝ) ^ ((L + 1) ^ 2)
      ≤ Real.exp (((L : ℝ) ^ 2) * (1 / 2)) * Real.exp (((L : ℝ) ^ 2) * (3 / 2)) :=
        mul_le_mul hpref hpow (by positivity) (by positivity)
    _ = Real.exp (((L : ℝ) ^ 2) * 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (((L : ℝ) ^ 2) * (2 + ε₁)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))

private lemma clamp_coord_err {s x : ℝ} {n : ℕ} (hs : 0 < s) (hn : 0 < (n : ℝ))
    (hx1 : -1 / (n : ℝ) ≤ x) (hx2 : x ≤ s + 3 / (n : ℝ)) :
    |x - max 0 (min s x)| ≤ 3 / (n : ℝ) := by
  have h1n : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have h3n : 3 / (n : ℝ) = 3 * (1 / (n : ℝ)) := by ring
  have hm1n : -1 / (n : ℝ) = -(1 / (n : ℝ)) := by ring
  rw [abs_le]; by_cases h0 : x ≤ 0
  · rw [min_eq_right (h0.trans hs.le), max_eq_left h0]; constructor <;> linarith
  · push Not at h0; by_cases hsx : x ≤ s
    · rw [min_eq_right hsx, max_eq_right h0.le, sub_self]; constructor <;> linarith
    · push Not at hsx; rw [min_eq_left hsx.le, max_eq_right hs.le]; constructor <;> linarith

private lemma good_box_affine_close {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    {H_cont : (ℝ × ℝ) → ℝ} (hH : IsAdmissibleHeight U H_cont)
    {s δ₀ : ℝ} (hs : 0 < s) (hδ₀ : 0 < δ₀) {z₀ : ℝ × ℝ}
    (hz₀G : z₀ ∈ goodBoxSet U H_cont (δ₀ / 4) s)
    {n : ℕ} (hn_pos : 0 < (n : ℝ)) (hδ₀_n : 80 < δ₀ * s * (n : ℝ))
    {H : (ℤ × ℤ) → ℤ}
    (hHbd : ∀ u ∈ latticeBox ⌊(n : ℝ) * z₀.1 + 1 / 2⌋ ⌊(n : ℝ) * z₀.2⌋ (Nat.floor (s * (n : ℝ)) +
      2),
      (n : ℝ)⁻¹ • toShiftedReal u ∈ U ∧
      |(n : ℝ)⁻¹ * (H u : ℝ) - H_cont ((n : ℝ)⁻¹ • toShiftedReal u)| ≤ (δ₀ / 8) * s)
    {u : ℤ × ℤ}
    (hu : u ∈ latticeBox ⌊(n : ℝ) * z₀.1 + 1 / 2⌋ ⌊(n : ℝ) * z₀.2⌋ (Nat.floor (s * (n : ℝ)) + 2)) :
    |(H u : ℝ) - ((boxAvgGrad s H_cont z₀).1 * ((u.1 - ⌊(n : ℝ) * z₀.1 + 1 / 2⌋ : ℤ) : ℝ) +
      (boxAvgGrad s H_cont z₀).2 * ((u.2 - ⌊(n : ℝ) * z₀.2⌋ : ℤ) : ℝ) +
      (n : ℝ) * H_cont z₀)| ≤ δ₀ * ((Nat.floor (s * (n : ℝ)) + 2 : ℕ) : ℝ) := by
  set a : ℤ := ⌊(n : ℝ) * z₀.1 + 1 / 2⌋; set b : ℤ := ⌊(n : ℝ) * z₀.2⌋
  set L : ℕ := Nat.floor (s * (n : ℝ)) + 2
  set z_u : ℝ × ℝ := (n : ℝ)⁻¹ • toShiftedReal u; set q : ℝ × ℝ := boxAvgGrad s H_cont z₀
  obtain ⟨huU, huclose⟩ := hHbd u hu
  have hH_u : |(H u : ℝ) - (n : ℝ) * H_cont z_u| ≤ (δ₀ / 8) * s * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left huclose hn_pos.le
    have habs : (n : ℝ) * |(n : ℝ)⁻¹ * (H u : ℝ) - H_cont z_u| =
        |(H u : ℝ) - (n : ℝ) * H_cont z_u| := by
      calc (n : ℝ) * |(n : ℝ)⁻¹ * (H u : ℝ) - H_cont z_u|
          = |(n : ℝ)| * |(n : ℝ)⁻¹ * (H u : ℝ) - H_cont z_u| := by rw [abs_of_pos hn_pos]
        _ = |(n : ℝ) * ((n : ℝ)⁻¹ * (H u : ℝ) - H_cont z_u)| := (abs_mul _ _).symm
        _ = |(H u : ℝ) - (n : ℝ) * H_cont z_u| := by
              rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    linarith
  have hq_mem :=
    mem_closedSlopeTriangle.mp (boxAvgGrad_mem_closedSlopeTriangle hU_open hH hs hz₀G.1)
  have ha_lo := Int.sub_one_lt_floor ((n : ℝ) * z₀.1 + 1 / 2)
  have ha_hi := Int.floor_le ((n : ℝ) * z₀.1 + 1 / 2)
  have hb_lo := Int.sub_one_lt_floor ((n : ℝ) * z₀.2); have hb_hi := Int.floor_le ((n : ℝ) * z₀.2)
  have hL_le : (L : ℝ) ≤ s * (n : ℝ) + 2 := by
    have := Nat.floor_le (show 0 ≤ s * (n : ℝ) by positivity); push_cast [L]; linarith
  have hL_ge : s * (n : ℝ) ≤ (L : ℝ) := by
    have := Nat.lt_floor_add_one (s * (n : ℝ)); push_cast [L]; linarith
  set y : ℝ × ℝ := (max 0 (min s (z_u.1 - z₀.1)), max 0 (min s (z_u.2 - z₀.2)))
  have hy_mem : y ∈ Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) s :=
    ⟨⟨le_max_left _ _, max_le hs.le (min_le_left _ _)⟩,
     ⟨le_max_left _ _, max_le hs.le (min_le_left _ _)⟩⟩
  rw [mem_latticeBox] at hu
  have hu1_lo : (a : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast hu.1
  have hu1_hi : (u.1 : ℝ) ≤ (a : ℝ) + (L : ℝ) := by exact_mod_cast hu.2.1
  have hu2_lo : (b : ℝ) ≤ (u.2 : ℝ) := by exact_mod_cast hu.2.2.1
  have hu2_hi : (u.2 : ℝ) ≤ (b : ℝ) + (L : ℝ) := by exact_mod_cast hu.2.2.2
  have hnz1 : (n : ℝ) * (z_u.1 - z₀.1) = (u.1 : ℝ) - 1 / 2 - (n : ℝ) * z₀.1 := by
    dsimp only [z_u]; rw [Prod.smul_fst, smul_eq_mul, toShiftedReal_fst]; field_simp
  have hnz2 : (n : ℝ) * (z_u.2 - z₀.2) = (u.2 : ℝ) - (n : ℝ) * z₀.2 := by
    dsimp only [z_u]; rw [Prod.smul_snd, smul_eq_mul, toShiftedReal_snd]; field_simp
  have hx_c : |z_u.1 - z₀.1 - y.1| ≤ 3 / (n : ℝ) := clamp_coord_err hs hn_pos
    (by rw [div_le_iff₀ hn_pos]; linarith)
    (by rw [← mul_le_mul_iff_right₀ hn_pos]; field_simp; linarith)
  have hy_c : |z_u.2 - z₀.2 - y.2| ≤ 3 / (n : ℝ) := clamp_coord_err hs hn_pos
    (by rw [div_le_iff₀ hn_pos]; linarith)
    (by rw [← mul_le_mul_iff_right₀ hn_pos]; field_simp; linarith)
  have hm1 : |(n : ℝ) * (H_cont z_u - H_cont (z₀ + y))| ≤ 6 := by
    have hzd : dist z_u (z₀ + y) ≤ 3 / (n : ℝ) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_add, Prod.snd_add,
        show z_u.1 - (z₀.1 + y.1) = z_u.1 - z₀.1 - y.1 by ring,
        show z_u.2 - (z₀.2 + y.2) = z_u.2 - z₀.2 - y.2 by ring]
      exact max_le hx_c hy_c
    have hlip := hH.lipschitzOnWith.dist_le_mul z_u (subset_closure huU) (z₀ + y)
      (subset_closure ((mem_innerBoxRegion.mp hz₀G.1).2 y hy_mem))
    rw [Real.dist_eq] at hlip
    have hlip' : |H_cont z_u - H_cont (z₀ + y)| ≤ 6 / (n : ℝ) := by
      have h2 : |H_cont z_u - H_cont (z₀ + y)| ≤ 2 * dist z_u (z₀ + y) := by exact_mod_cast hlip
      have h6 : 2 * (3 / (n : ℝ)) = 6 / (n : ℝ) := by ring
      linarith
    rw [abs_mul, abs_of_pos hn_pos]
    have := mul_le_mul_of_nonneg_left hlip' hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  have hm2 : |(n : ℝ) * (H_cont (z₀ + y) - (H_cont z₀ + q.1 * y.1 + q.2 * y.2))| ≤
      (δ₀ / 4) * s * (n : ℝ) := by
    rw [abs_mul, abs_of_pos hn_pos]; nlinarith [hz₀G.2 y hy_mem]
  have h1d_err : ∀ (dx yv : ℝ) (du : ℤ), |dx - yv| ≤ 3 / (n : ℝ) →
      |(n : ℝ) * dx - (du : ℝ)| ≤ 2 → |(n : ℝ) * yv - (du : ℝ)| ≤ 5 := fun dx yv du hc h2 ↦ by
    have h1 : |(n : ℝ) * (dx - yv)| ≤ 3 := by
      rw [abs_mul, abs_of_pos hn_pos]
      have := mul_le_mul_of_nonneg_left hc hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
    have := abs_sub ((n : ℝ) * dx - (du : ℝ)) ((n : ℝ) * (dx - yv))
    rw [show ((n : ℝ) * dx - (du : ℝ)) - (n : ℝ) * (dx - yv) = (n : ℝ) * yv - (du : ℝ) by ring]
      at this
    linarith
  have hx_err : |(n : ℝ) * y.1 - ((u.1 - a : ℤ) : ℝ)| ≤ 5 :=
    h1d_err _ _ _ hx_c (by rw [hnz1, abs_le]; push_cast; constructor <;> linarith)
  have hy_err : |(n : ℝ) * y.2 - ((u.2 - b : ℤ) : ℝ)| ≤ 5 :=
    h1d_err _ _ _ hy_c (by rw [hnz2, abs_le]; push_cast; constructor <;> linarith)
  have hlin_err : |(n : ℝ) * (q.1 * y.1 + q.2 * y.2) -
      (q.1 * ((u.1 - a : ℤ) : ℝ) + q.2 * ((u.2 - b : ℤ) : ℝ))| ≤ 10 := by
    have hq1 : |q.1| ≤ 1 := abs_le.mpr ⟨by linarith, hq_mem.2.1⟩
    have hq2 : |q.2| ≤ 1 := abs_le.mpr ⟨hq_mem.2.2.1, by linarith⟩
    rw [show (n : ℝ) * (q.1 * y.1 + q.2 * y.2) -
      (q.1 * ((u.1 - a : ℤ) : ℝ) + q.2 * ((u.2 - b : ℤ) : ℝ)) =
      q.1 * ((n : ℝ) * y.1 - ((u.1 - a : ℤ) : ℝ)) +
      q.2 * ((n : ℝ) * y.2 - ((u.2 - b : ℤ) : ℝ)) by ring]
    have htri := abs_add_le (q.1 * ((n : ℝ) * y.1 - ((u.1 - a : ℤ) : ℝ)))
      (q.2 * ((n : ℝ) * y.2 - ((u.2 - b : ℤ) : ℝ)))
    rw [abs_mul, abs_mul] at htri
    nlinarith [abs_nonneg ((n : ℝ) * y.1 - ((u.1 - a : ℤ) : ℝ)),
      abs_nonneg ((n : ℝ) * y.2 - ((u.2 - b : ℤ) : ℝ))]
  rw [show (H u : ℝ) - (q.1 * ((u.1 - a : ℤ) : ℝ) + q.2 * ((u.2 - b : ℤ) : ℝ) +
    (n : ℝ) * H_cont z₀) =
      (((H u : ℝ) - (n : ℝ) * H_cont z_u) + (n : ℝ) * (H_cont z_u - H_cont (z₀ + y))) +
      ((n : ℝ) * (H_cont (z₀ + y) - (H_cont z₀ + q.1 * y.1 + q.2 * y.2)) +
        ((n : ℝ) * (q.1 * y.1 + q.2 * y.2) -
          (q.1 * ((u.1 - a : ℤ) : ℝ) + q.2 * ((u.2 - b : ℤ) : ℝ)))) by ring]
  have t1 := abs_add_le
    (((H u : ℝ) - (n : ℝ) * H_cont z_u) + (n : ℝ) * (H_cont z_u - H_cont (z₀ + y)))
    ((n : ℝ) * (H_cont (z₀ + y) - (H_cont z₀ + q.1 * y.1 + q.2 * y.2)) +
      ((n : ℝ) * (q.1 * y.1 + q.2 * y.2) -
        (q.1 * ((u.1 - a : ℤ) : ℝ) + q.2 * ((u.2 - b : ℤ) : ℝ))))
  have t2 := abs_add_le ((H u : ℝ) - (n : ℝ) * H_cont z_u)
    ((n : ℝ) * (H_cont z_u - H_cont (z₀ + y)))
  have t3 := abs_add_le ((n : ℝ) * (H_cont (z₀ + y) - (H_cont z₀ + q.1 * y.1 + q.2 * y.2)))
    ((n : ℝ) * (q.1 * y.1 + q.2 * y.2) - (q.1 * ((u.1 - a : ℤ) : ℝ) + q.2 * ((u.2 - b : ℤ) : ℝ)))
  nlinarith

private lemma exists_grid_cover_setup
    {U K : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hK_comp : IsCompact K) (hKU : K ⊆ U)
    {H_cont : (ℝ × ℝ) → ℝ} (hH : IsAdmissibleHeight U H_cont)
    {η δ₀ ε₁ : ℝ} (hη : 0 < η) (hδ₀ : 0 < δ₀) (hε₁ : 0 < ε₁)
    (hε₁_le : volume.real U * ε₁ ≤ η / 4) :
    ∃ (r₀ s : ℝ) (M : ℕ) (θ : ℝ × ℝ) (Idx : Finset (ℤ × ℤ)) (rate : ℤ × ℤ → ℝ),
      0 < r₀ ∧ 0 < s ∧ s < r₀ / 10 ∧
      (∀ z ∈ K, Metric.closedBall z r₀ ⊆ U) ∧
      θ ∈ Ioc (0 : ℝ) s ×ˢ Ioc (0 : ℝ) s ∧
      (∀ z ∈ U, z ∈ Ioc (-(M : ℝ) * s + s) (((M : ℝ) + 1) * s) ×ˢ
        Ioc (-(M : ℝ) * s + s) (((M : ℝ) + 1) * s)) ∧
      (∀ p ∈ Idx, p ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ) ∧
        (∃ z ∈ K, z ∈ Icc (θ.1 + (p.1 : ℝ) * s) (θ.1 + (p.1 : ℝ) * s + s) ×ˢ
          Icc (θ.2 + (p.2 : ℝ) * s) (θ.2 + (p.2 : ℝ) * s + s))) ∧
      (∀ p ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (∃ z ∈ K, z ∈ Icc (θ.1 + (p.1 : ℝ) * s) (θ.1 + (p.1 : ℝ) * s + s) ×ˢ
          Icc (θ.2 + (p.2 : ℝ) * s) (θ.2 + (p.2 : ℝ) * s + s)) → p ∈ Idx) ∧
      (∀ p ∈ Idx, (θ.1 + (p.1 : ℝ) * s, θ.2 + (p.2 : ℝ) * s) ∈ innerBoxRegion U s) ∧
      (∀ p ∈ Idx, (θ.1 + (p.1 : ℝ) * s, θ.2 + (p.2 : ℝ) * s) ∈ goodBoxSet U H_cont (δ₀ / 4) s →
        rate p = lozengeSurfaceTension (boxAvgGrad s H_cont (θ.1 + (p.1 : ℝ) * s, θ.2 +
          (p.2 : ℝ) * s))) ∧
      (∀ p ∈ Idx, (θ.1 + (p.1 : ℝ) * s, θ.2 + (p.2 : ℝ) * s) ∉ goodBoxSet U H_cont (δ₀ / 4) s →
        rate p = 2) ∧
      (∑ p ∈ Idx, s ^ 2 * (rate p + ε₁) ≤ lozengeEntropy U H_cont + η / 2) := by
  classical
  have hK_dist : ∃ r₀ > 0, ∀ z ∈ K, Metric.closedBall z r₀ ⊆ U := by
    by_cases hKne : K.Nonempty
    · by_cases hUc : Uᶜ.Nonempty
      · have hpos : ∀ z ∈ K, 0 < Metric.infDist z Uᶜ := fun z hz ↦
          (hU_open.isClosed_compl.notMem_iff_infDist_pos hUc).mp fun h ↦ h (hKU hz)
        obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_comp.exists_isMinOn hKne
          (Metric.continuous_infDist_pt Uᶜ).continuousOn
        refine ⟨Metric.infDist z₀ Uᶜ / 2, half_pos (hpos z₀ hz₀K), fun z hz w hw ↦ ?_⟩
        by_contra hwU
        have hle := Metric.infDist_le_dist_of_mem (x := z) (s := Uᶜ) hwU
        have hmin : Metric.infDist z₀ Uᶜ ≤ Metric.infDist z Uᶜ := hz₀_min hz
        rw [Metric.mem_closedBall, _root_.dist_comm] at hw; linarith [hpos z₀ hz₀K]
      · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
        exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ by rw [hUc]; trivial⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun _ hz ↦ by simp [hKne] at hz⟩
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hK_dist
  have hioo : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (r₀ / 10) := Ioo_mem_nhdsGT (by positivity)
  have havg_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∫ z in innerBoxRegion U s, lozengeSurfaceTension (boxAvgGrad s H_cont z) <
        lozengeEntropy U H_cont + η / 8 :=
    (tendsto_order.mp
      (tendsto_integral_boxAvgGrad_lozengeEntropy hU_open hU_bdd hH)).2 _ (by linarith)
  have hbad_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), volume.real (U \ goodBoxSet U H_cont (δ₀ / 4) s) < η / 16 :=
    (tendsto_order.mp (tendsto_volume_real_diff_goodBoxSet hU_open hU_bdd hH
      (τ := δ₀ / 4) (by positivity))).2 _ (by linarith)
  obtain ⟨s, hs_ioo, havg_s, hbad_s⟩ := (hioo.and (havg_ev.and hbad_ev)).exists
  have hs_pos : 0 < s := hs_ioo.1; have hs_lt : s < r₀ / 10 := hs_ioo.2
  set Gset := goodBoxSet U H_cont (δ₀ / 4) s; set InR := innerBoxRegion U s
  have hG_meas := measurableSet_goodBoxSet hU_open hH (δ₀ / 4) hs_pos
  have hInR_meas := (isOpen_innerBoxRegion hU_open s).measurableSet
  have hG_sub : Gset ⊆ InR := fun _ hz ↦ hz.1
  set F : (ℝ × ℝ) → ℝ := fun z ↦
    Gset.indicator (fun w ↦ lozengeSurfaceTension (boxAvgGrad s H_cont w)) z +
      (InR \ Gset).indicator (fun _ ↦ (2 : ℝ)) z
  have hF_good : ∀ z ∈ Gset, F z = lozengeSurfaceTension (boxAvgGrad s H_cont z) := fun z hz ↦ by
    simp [F, Set.indicator_of_mem hz,
      Set.indicator_of_notMem (show z ∉ InR \ Gset from fun h ↦ h.2 hz)]
  have hF_bad : ∀ z ∈ InR \ Gset, F z = 2 := fun z hz ↦ by
    simp [F, Set.indicator_of_notMem hz.2, Set.indicator_of_mem hz]
  have hF_out : ∀ z ∉ InR, F z = 0 := fun z hz ↦ by
    simp [F, Set.indicator_of_notMem (show z ∉ Gset from fun h ↦ hz (hG_sub h)),
      Set.indicator_of_notMem (show z ∉ InR \ Gset from fun h ↦ hz h.1)]
  have hF_nn : ∀ z, 0 ≤ F z := fun z ↦ by
    by_cases h1 : z ∈ Gset
    · rw [hF_good z h1]; exact lozengeSurfaceTension_nonneg _
    · by_cases h2 : z ∈ InR
      · rw [hF_bad z ⟨h2, h1⟩]; norm_num
      · rw [hF_out z h2]
  have : IsFiniteMeasure (volume.restrict InR) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (hU_bdd.subset (innerBoxRegion_subset U s)).measure_lt_top⟩
  have hint_InR : IntegrableOn (fun z ↦ lozengeSurfaceTension (boxAvgGrad s H_cont z)) InR volume :=
    Integrable.of_bound
      ((continuous_lozengeSurfaceTension.comp_continuousOn
        (continuousOn_boxAvgGrad hH.lipschitzOnWith hs_pos)).aestronglyMeasurable hInR_meas)
      (lozengeSurfaceTension (2 / 3, -1 / 3)) (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (lozengeSurfaceTension_nonneg _)]
        exact lozengeSurfaceTension_le_barycenter _)
  have hint1 := (hint_InR.mono_set hG_sub).integrable_indicator hG_meas
  have hint2 : Integrable ((InR \ Gset).indicator (fun _ ↦ (2 : ℝ))) volume :=
    (integrableOn_const
      ((hU_bdd.subset (sdiff_subset.trans
        (innerBoxRegion_subset U s))).measure_lt_top.ne)).integrable_indicator
      (hInR_meas.diff hG_meas)
  have hF_int_le : ∫ z, F z ≤ lozengeEntropy U H_cont + η / 4 := by
    rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_indicator hG_meas,
      MeasureTheory.integral_indicator (hInR_meas.diff hG_meas), MeasureTheory.setIntegral_const,
      smul_eq_mul]
    have h1 := MeasureTheory.setIntegral_mono_set hint_InR
      (Filter.Eventually.of_forall fun _ ↦ lozengeSurfaceTension_nonneg _)
      (Filter.Eventually.of_forall hG_sub)
    have h2 : volume.real (InR \ Gset) ≤ volume.real (U \ Gset) :=
      MeasureTheory.measureReal_mono (sdiff_subset_sdiff_left (innerBoxRegion_subset U s))
        (hU_bdd.subset sdiff_subset).measure_lt_top.ne
    linarith
  obtain ⟨R_bdd, hR_bdd⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hU_bdd
  obtain ⟨M, hM⟩ := exists_nat_gt ((max R_bdd 0 + 2 * s) / s)
  have hU_box : ∀ z ∈ U, z ∈ Ioc (-(M : ℝ) * s + s) (((M : ℝ) + 1) * s) ×ˢ
      Ioc (-(M : ℝ) * s + s) (((M : ℝ) + 1) * s) := fun z hz ↦ by
    have hzb := hR_bdd hz
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs] at hzb
    have hMs : max R_bdd 0 + 2 * s < (M : ℝ) * s := (div_lt_iff₀ hs_pos).mp hM
    have := abs_le.mp ((le_max_left _ _).trans hzb); have :=
      abs_le.mp ((le_max_right _ _).trans hzb)
    have : R_bdd ≤ max R_bdd 0 := le_max_left _ _
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨θ, hθ_mem, hθ_sum⟩ := exists_grid_shift_sum_le hs_pos M (hint1.add hint2)
    fun z hz ↦ hF_out z fun hIn ↦ hz <| by
      have hb := hU_box z (innerBoxRegion_subset U s hIn)
      exact ⟨⟨by linarith [hb.1.1], hb.1.2⟩, ⟨by linarith [hb.2.1], hb.2.2⟩⟩
  set J : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let basePt : ℤ × ℤ → ℝ × ℝ := fun p ↦ (θ.1 + (p.1 : ℝ) * s, θ.2 + (p.2 : ℝ) * s)
  let Idx : Finset (ℤ × ℤ) := (J ×ˢ J).filter fun p ↦
    ∃ z ∈ K, z ∈ Icc (basePt p).1 ((basePt p).1 + s) ×ˢ Icc (basePt p).2 ((basePt p).2 + s)
  have hIdx_inR : ∀ p ∈ Idx, basePt p ∈ InR := fun p hp ↦ by
    obtain ⟨_, z, hzK, hzp⟩ := Finset.mem_filter.mp hp; rw [mem_innerBoxRegion]
    have hball : ∀ y ∈ Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) s, basePt p + y ∈ Metric.closedBall z r₀ :=
      fun y hy ↦ by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_add,
        Prod.snd_add]
      exact max_le
        (abs_le.mpr ⟨by linarith [hzp.1.1, hzp.1.2, hy.1.1, hy.1.2],
          by linarith [hzp.1.1, hzp.1.2, hy.1.1, hy.1.2]⟩)
        (abs_le.mpr ⟨by linarith [hzp.2.1, hzp.2.2, hy.2.1, hy.2.2],
          by linarith [hzp.2.1, hzp.2.2, hy.2.1, hy.2.2]⟩)
    have h0 : basePt p ∈ Metric.closedBall z r₀ := by
      have hb0 := hball (0, 0) ⟨⟨le_rfl, hs_pos.le⟩, ⟨le_rfl, hs_pos.le⟩⟩
      simpa only [Prod.mk_zero_zero, add_zero] using hb0
    exact ⟨hr₀ z hzK h0, fun y hy ↦ hr₀ z hzK (hball y hy)⟩
  have hIdx_vol : (Idx.card : ℝ) * s ^ 2 ≤ volume.real U := by
    let sqOf : ℤ × ℤ → Set (ℝ × ℝ) := fun p ↦
      Ioc (basePt p).1 ((basePt p).1 + s) ×ˢ Ioc (basePt p).2 ((basePt p).2 + s)
    have hsubU : (⋃ p ∈ Idx, sqOf p) ⊆ U := fun z hz ↦ by
      simp only [Set.mem_iUnion, exists_prop] at hz; obtain ⟨p, hp, hzp⟩ := hz
      have hy : z - basePt p ∈ Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) s :=
        ⟨⟨by rw [Prod.fst_sub]; linarith [hzp.1.1], by rw [Prod.fst_sub]; linarith [hzp.1.2]⟩,
         ⟨by rw [Prod.snd_sub]; linarith [hzp.2.1], by rw [Prod.snd_sub]; linarith [hzp.2.2]⟩⟩
      simpa using (mem_innerBoxRegion.mp (hIdx_inR p hp)).2 (z - basePt p) hy
    have hvol_eq : ∀ p : ℤ × ℤ, (volume (sqOf p)).toReal = s ^ 2 := fun p ↦ by
      have h := volume_real_Ioc_prod_Ioc' (a := (basePt p).1) (b := (basePt p).1 + s)
        (c := (basePt p).2) (d := (basePt p).2 + s) (by linarith) (by linarith)
      rw [Measure.real] at h; linarith
    have hreal_sum : volume.real (⋃ p ∈ Idx, sqOf p) = (Idx.card : ℝ) * s ^ 2 := by
      rw [Measure.real, MeasureTheory.measure_biUnion_finset
          (pairwiseDisjoint_gridBoxes hs_pos θ (Idx : Set (ℤ × ℤ)))
          (fun _ _ ↦ measurableSet_Ioc.prod measurableSet_Ioc),
        ENNReal.toReal_sum fun p _ ↦
          ((Metric.isBounded_Ioc _ _).prod (Metric.isBounded_Ioc _ _)).measure_lt_top.ne]
      have hsum_eq : ∑ x ∈ Idx, (volume (sqOf x)).toReal = ∑ _x ∈ Idx, s ^ 2 :=
        Finset.sum_congr rfl fun p _ ↦ hvol_eq p
      rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]
    rw [← hreal_sum]; exact MeasureTheory.measureReal_mono hsubU hU_bdd.measure_lt_top.ne
  have hsum_F : ∑ p ∈ Idx, s ^ 2 * F (basePt p) ≤ lozengeEntropy U H_cont + η / 4 := by
    calc ∑ p ∈ Idx, s ^ 2 * F (basePt p)
        ≤ ∑ p ∈ J ×ˢ J, s ^ 2 * F (basePt p) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ ↦
            mul_nonneg (sq_nonneg s) (hF_nn _)
      _ = ∑ i ∈ J, ∑ j ∈ J, s ^ 2 * F (θ.1 + (i : ℝ) * s, θ.2 + (j : ℝ) * s) :=
          Finset.sum_product' J J (fun i j ↦ s ^ 2 * F (θ.1 + (i : ℝ) * s, θ.2 + (j : ℝ) * s))
      _ ≤ ∫ z, F z := hθ_sum
      _ ≤ lozengeEntropy U H_cont + η / 4 := hF_int_le
  refine ⟨r₀, s, M, θ, Idx, fun p ↦ F (basePt p), hr₀_pos, hs_pos, hs_lt, hr₀, hθ_mem, hU_box,
    fun p hp ↦ Finset.mem_filter.mp hp, fun p hp hK ↦ Finset.mem_filter.mpr ⟨hp, hK⟩,
    hIdx_inR, fun p _ hpG ↦ hF_good _ hpG, fun p hp hpG ↦ hF_bad _ ⟨hIdx_inR p hp, hpG⟩, ?_⟩
  have heq : ∑ p ∈ Idx, s ^ 2 * (F (basePt p) + ε₁) =
      (∑ p ∈ Idx, s ^ 2 * F (basePt p)) + (Idx.card : ℝ) * s ^ 2 * ε₁ := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  rw [heq]; linarith [(mul_le_mul_of_nonneg_right hIdx_vol hε₁.le).trans hε₁_le]

private lemma latticeBox_sub_of_grid {U K : Set (ℝ × ℝ)} {r₀ s : ℝ} {z₀ : ℝ × ℝ} {n : ℕ}
    (hs_pos : 0 < s) (hs_lt : s < r₀ / 10) (hn_pos : 0 < (n : ℝ)) (hr₀_n : 40 < r₀ * (n : ℝ))
    (hr₀ : ∀ z ∈ K, Metric.closedBall z r₀ ⊆ U)
    (hinter : ∃ z ∈ K, z ∈ Icc z₀.1 (z₀.1 + s) ×ˢ Icc z₀.2 (z₀.2 + s))
    {u : ℤ × ℤ}
    (hu : u ∈ latticeBox ⌊(n : ℝ) * z₀.1 + 1 / 2⌋ ⌊(n : ℝ) * z₀.2⌋ (Nat.floor (s * (n : ℝ)) + 2)) :
    (n : ℝ)⁻¹ • toShiftedReal u ∈ U := by
  obtain ⟨z, hzK, hzp⟩ := hinter; rw [mem_latticeBox] at hu
  have ha_lo := Int.sub_one_lt_floor ((n : ℝ) * z₀.1 + 1 / 2)
  have ha_hi := Int.floor_le ((n : ℝ) * z₀.1 + 1 / 2)
  have hb_lo := Int.sub_one_lt_floor ((n : ℝ) * z₀.2); have hb_hi := Int.floor_le ((n : ℝ) * z₀.2)
  have hL_le : ((Nat.floor (s * (n : ℝ)) + 2 : ℕ) : ℝ) ≤ s * (n : ℝ) + 2 := by
    have := Nat.floor_le (show 0 ≤ s * (n : ℝ) by positivity); push_cast; linarith
  have hu1_lo : ((⌊(n : ℝ) * z₀.1 + 1 / 2⌋ : ℤ) : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast hu.1
  have hu1_hi : (u.1 : ℝ) ≤ ((⌊(n : ℝ) * z₀.1 + 1 / 2⌋ : ℤ) : ℝ) +
      ((Nat.floor (s * (n : ℝ)) + 2 : ℕ) : ℝ) := by exact_mod_cast hu.2.1
  have hu2_lo : ((⌊(n : ℝ) * z₀.2⌋ : ℤ) : ℝ) ≤ (u.2 : ℝ) := by exact_mod_cast hu.2.2.1
  have hu2_hi : (u.2 : ℝ) ≤ ((⌊(n : ℝ) * z₀.2⌋ : ℤ) : ℝ) +
      ((Nat.floor (s * (n : ℝ)) + 2 : ℕ) : ℝ) := by exact_mod_cast hu.2.2.2
  refine hr₀ z hzK ?_
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, toShiftedReal_fst, toShiftedReal_snd]
  have h1 : |(n : ℝ)⁻¹ * ((u.1 : ℝ) - 1 / 2) - z.1| ≤ r₀ := by
    rw [abs_le]
    have h_lo : -(r₀ * (n : ℝ)) ≤ (u.1 : ℝ) - 1 / 2 - (n : ℝ) * z.1 := by
      nlinarith [hzp.1.1, hzp.1.2]
    have h_hi : (u.1 : ℝ) - 1 / 2 - (n : ℝ) * z.1 ≤ r₀ * (n : ℝ) := by
      nlinarith [hzp.1.1, hzp.1.2]
    constructor
    · rw [← mul_le_mul_iff_right₀ hn_pos]; field_simp; linarith
    · rw [← mul_le_mul_iff_right₀ hn_pos]; field_simp; linarith
  have h2 : |(n : ℝ)⁻¹ * (u.2 : ℝ) - z.2| ≤ r₀ := by
    rw [abs_le]
    have h_lo : -(r₀ * (n : ℝ)) ≤ (u.2 : ℝ) - (n : ℝ) * z.2 := by nlinarith [hzp.2.1, hzp.2.2]
    have h_hi : (u.2 : ℝ) - (n : ℝ) * z.2 ≤ r₀ * (n : ℝ) := by nlinarith [hzp.2.1, hzp.2.2]
    constructor
    · rw [← mul_le_mul_iff_right₀ hn_pos]; field_simp; linarith
    · rw [← mul_le_mul_iff_right₀ hn_pos]; field_simp; linarith
  exact max_le h1 h2

private lemma mem_grid_latticeBox_of_mem {s : ℝ} {M n : ℕ} {θ : ℝ × ℝ} {v : ℤ × ℤ}
    (hs_pos : 0 < s) (hn_pos : 0 < (n : ℝ)) (hθ : θ ∈ Ioc (0 : ℝ) s ×ˢ Ioc (0 : ℝ) s)
    (hbox : (n : ℝ)⁻¹ • toShiftedReal v ∈ Ioc (-(M : ℝ) * s + s) (((M : ℝ) + 1) * s) ×ˢ
      Ioc (-(M : ℝ) * s + s) (((M : ℝ) + 1) * s)) :
    let z := (n : ℝ)⁻¹ • toShiftedReal v
    let p : ℤ × ℤ := (⌊(z.1 - θ.1) / s⌋, ⌊(z.2 - θ.2) / s⌋)
    p ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ) ∧
      z ∈ Icc (θ.1 + (p.1 : ℝ) * s) (θ.1 + (p.1 : ℝ) * s + s) ×ˢ
        Icc (θ.2 + (p.2 : ℝ) * s) (θ.2 + (p.2 : ℝ) * s + s) ∧
      v ∈ latticeBox ⌊(n : ℝ) * (θ.1 + (p.1 : ℝ) * s) + 1 / 2⌋
        ⌊(n : ℝ) * (θ.2 + (p.2 : ℝ) * s)⌋ (Nat.floor (s * (n : ℝ)) + 2) := by
  set z := (n : ℝ)⁻¹ • toShiftedReal v
  set i : ℤ := ⌊(z.1 - θ.1) / s⌋; set j : ℤ := ⌊(z.2 - θ.2) / s⌋
  have hzi1 : θ.1 + (i : ℝ) * s ≤ z.1 := by
    linarith [(le_div_iff₀ hs_pos).mp (Int.floor_le ((z.1 - θ.1) / s))]
  have hzi2 : z.1 ≤ θ.1 + (i : ℝ) * s + s := by
    linarith [(div_lt_iff₀ hs_pos).mp (Int.lt_floor_add_one ((z.1 - θ.1) / s))]
  have hzj1 : θ.2 + (j : ℝ) * s ≤ z.2 := by
    linarith [(le_div_iff₀ hs_pos).mp (Int.floor_le ((z.2 - θ.2) / s))]
  have hzj2 : z.2 ≤ θ.2 + (j : ℝ) * s + s := by
    linarith [(div_lt_iff₀ hs_pos).mp (Int.lt_floor_add_one ((z.2 - θ.2) / s))]
  have hJ : ∀ (k : ℤ) (t c : ℝ), c ∈ Ioc (0 : ℝ) s →
      t ∈ Ioc (-(M : ℝ) * s + s) (((M : ℝ) + 1) * s) →
      c + (k : ℝ) * s ≤ t → t ≤ c + (k : ℝ) * s + s → k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro k t c hc ht h1 h2; rw [Finset.mem_Icc]
    have hlo : -((M : ℤ) : ℝ) < (k : ℝ) + 1 := by
      have : -((M : ℤ) : ℝ) * s < ((k : ℝ) + 1) * s := by push_cast; nlinarith [ht.1, hc.2]
      exact lt_of_mul_lt_mul_right this hs_pos.le
    have hhi : (k : ℝ) < ((M : ℤ) : ℝ) + 1 := by
      have : (k : ℝ) * s < (((M : ℤ) : ℝ) + 1) * s := by push_cast; nlinarith [ht.2, hc.1]
      exact lt_of_mul_lt_mul_right this hs_pos.le
    exact ⟨Int.lt_add_one_iff.mp (by exact_mod_cast hlo),
      Int.lt_add_one_iff.mp (by exact_mod_cast hhi)⟩
  refine ⟨Finset.mem_product.mpr ⟨hJ i z.1 θ.1 hθ.1 hbox.1 hzi1 hzi2,
      hJ j z.2 θ.2 hθ.2 hbox.2 hzj1 hzj2⟩,
    ⟨⟨hzi1, hzi2⟩, ⟨hzj1, hzj2⟩⟩, ?_⟩
  rw [mem_latticeBox]
  have hz1 : (n : ℝ) * z.1 = (v.1 : ℝ) - 1 / 2 := by
    dsimp only [z]; rw [Prod.smul_fst, smul_eq_mul, toShiftedReal_fst]; field_simp
  have hz2 : (n : ℝ) * z.2 = (v.2 : ℝ) := by
    dsimp only [z]; rw [Prod.smul_snd, smul_eq_mul, toShiftedReal_snd]; field_simp
  have ha_lo := Int.sub_one_lt_floor ((n : ℝ) * (θ.1 + (i : ℝ) * s) + 1 / 2)
  have ha_hi := Int.floor_le ((n : ℝ) * (θ.1 + (i : ℝ) * s) + 1 / 2)
  have hb_lo := Int.sub_one_lt_floor ((n : ℝ) * (θ.2 + (j : ℝ) * s))
  have hb_hi := Int.floor_le ((n : ℝ) * (θ.2 + (j : ℝ) * s))
  have hL_ge : s * (n : ℝ) + 1 < ((Nat.floor (s * (n : ℝ)) + 2 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (s * (n : ℝ)); push_cast; linarith
  exact ⟨by exact_mod_cast (show ((⌊(n : ℝ) * (θ.1 + (i : ℝ) * s) + 1 / 2⌋ : ℤ) : ℝ) ≤ (v.1 : ℝ) by
      nlinarith),
    by exact_mod_cast (show (v.1 : ℝ) ≤ ((⌊(n : ℝ) * (θ.1 + (i : ℝ) * s) + 1 / 2⌋ : ℤ) : ℝ) +
      ((Nat.floor (s * (n : ℝ)) + 2 : ℕ) : ℝ) by nlinarith),
    by exact_mod_cast (show ((⌊(n : ℝ) * (θ.2 + (j : ℝ) * s)⌋ : ℤ) : ℝ) ≤ (v.2 : ℝ) by nlinarith),
    by exact_mod_cast (show (v.2 : ℝ) ≤ ((⌊(n : ℝ) * (θ.2 + (j : ℝ) * s)⌋ : ℤ) : ℝ) +
      ((Nat.floor (s * (n : ℝ)) + 2 : ℕ) : ℝ) by nlinarith)⟩

/-- **Macroscopic box-cover upper bound via Fubini random grid shift**: for any bounded open
`U ⊆ ℝ × ℝ`, compact `K ⊆ U`, admissible continuum height `H_cont` on `U`, and `η > 0`, there
exists `δ > 0` such that eventually for all large `n`, for every finite lattice subset `V` whose
`n⁻¹`-rescaling lies in `K`, the number of restrictions to `V` of discrete heights on
`U_n = {u : ℤ × ℤ | n⁻¹ • toShiftedReal u ∈ U}` staying within `δ` of `H_cont` on `U_n` is at most
`exp (n² (lozengeEntropy U H_cont + η))`. -/
theorem eventually_card_discreteHeights_near_cont_le
    {U K : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hK_comp : IsCompact K) (hKU : K ⊆ U)
    {H_cont : (ℝ × ℝ) → ℝ} (hH : IsAdmissibleHeight U H_cont)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ (V : Finset (ℤ × ℤ)),
      (∀ v ∈ V, (n : ℝ)⁻¹ • toShiftedReal v ∈ K) →
      let U_n : Set (ℤ × ℤ) := {u : ℤ × ℤ | (n : ℝ)⁻¹ • toShiftedReal u ∈ U}
      (Nat.card {g : V → ℤ //
          ∃ H : (ℤ × ℤ) → ℤ, (∀ v : V, H v.1 = g v) ∧
            IsDiscreteHeightOn U_n H ∧
            ∀ u ∈ U_n, |(n : ℝ)⁻¹ * (H u : ℝ) - H_cont ((n : ℝ)⁻¹ • toShiftedReal u)| ≤ δ} : ℝ) ≤
        Real.exp (((n : ℝ) ^ 2) * (lozengeEntropy U H_cont + η)) := by
  classical
  set ε₁ : ℝ := η / (8 * (volume.real U + 1))
  have hε₁_pos : 0 < ε₁ := by have : 0 ≤ volume.real U := ENNReal.toReal_nonneg; positivity
  have hε₁_le : volume.real U * ε₁ ≤ η / 4 := by
    have hpos : (0 : ℝ) < volume.real U + 1 := by
      have : 0 ≤ volume.real U := ENNReal.toReal_nonneg; linarith
    calc volume.real U * ε₁ ≤ (volume.real U + 1) * (η / (8 * (volume.real U + 1))) := by
          gcongr; linarith
      _ = η / 8 := by field_simp
      _ ≤ η / 4 := by linarith
  obtain ⟨δ₀, hδ₀_pos, hev_unif⟩ := exists_uniform_boxHeights_near_affine_le hε₁_pos
  obtain ⟨L_unif, hL_unif⟩ := Filter.eventually_atTop.mp hev_unif
  obtain ⟨r₀, s, M, θ, Idx, rate, hr₀_pos, hs_pos, hs_lt, hr₀, hθ_mem, hU_box,
    hIdx_mp, hIdx_mpr, hIdx_inR, hrate_good, hrate_bad, hC_sum_le⟩ :=
    exists_grid_cover_setup hU_open hU_bdd hK_comp hKU hH hη hδ₀_pos hε₁_pos hε₁_le
  set Gset := goodBoxSet U H_cont (δ₀ / 4) s
  let basePt : ℤ × ℤ → ℝ × ℝ := fun p ↦ (θ.1 + (p.1 : ℝ) * s, θ.2 + (p.2 : ℝ) * s)
  set C_sum : ℝ := ∑ p ∈ Idx, s ^ 2 * (rate p + ε₁)
  set δ : ℝ := (δ₀ / 8) * s
  have hδ_pos : 0 < δ := by positivity
  have hL_ratio : Tendsto (fun n : ℕ ↦
      ((Nat.floor (s * (n : ℝ)) + 2 : ℕ) : ℝ) ^ 2 / (s ^ 2 * (n : ℝ) ^ 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((Nat.floor (s * (n : ℝ)) + 2 : ℕ) : ℝ) / (s * (n : ℝ)))
        atTop (𝓝 1) := by
      have hup : Tendsto (fun n : ℕ ↦ 1 + 2 / (s * (n : ℝ))) atTop (𝓝 1) := by
        have ht := (tendsto_const_nhds (x := 2 / s)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [mul_zero] at ht
        have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add ht; rw [add_zero] at hadd
        exact hadd.congr fun n ↦ by dsimp only [Function.comp_apply]; ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hsn : 0 < s * (n : ℝ) := by positivity
        rw [one_le_div hsn]; have := Nat.lt_floor_add_one (s * (n : ℝ)); push_cast; linarith
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hsn : 0 < s * (n : ℝ) := by positivity
        rw [div_le_iff₀ hsn]; have := Nat.floor_le (show 0 ≤ s * (n : ℝ) by positivity)
        have : (1 + 2 / (s * (n : ℝ))) * (s * (n : ℝ)) = s * (n : ℝ) + 2 := by field_simp
        push_cast; linarith
    have h2 := h1.pow 2; rw [one_pow] at h2
    exact h2.congr fun n ↦ by rw [div_pow, mul_pow]
  have hratio_ev : ∀ᶠ n : ℕ in atTop,
      ((Nat.floor (s * (n : ℝ)) + 2 : ℕ) : ℝ) ^ 2 / (s ^ 2 * (n : ℝ) ^ 2) * C_sum ≤
        lozengeEntropy U H_cont + η := by
    have hlim := hL_ratio.mul_const C_sum; rw [one_mul] at hlim
    exact ((tendsto_order.mp hlim).2 _ (by linarith [hC_sum_le])).mono fun _ h ↦ h.le
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max ((L_unif : ℝ) / s + 1) (max (40 / r₀) (80 / (δ₀ * s))))
  refine ⟨δ, hδ_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (max N₂ 2), hratio_ev,
    eventually_bad_box_triv_le hs_pos hδ_pos hε₁_pos] with n hn hrat htriv V hVK
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := (le_max_right _ _).trans hn; positivity
  have hngt : max ((L_unif : ℝ) / s + 1) (max (40 / r₀) (80 / (δ₀ * s))) < (n : ℝ) :=
    lt_of_lt_of_le hN₂ (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
  set L : ℕ := Nat.floor (s * (n : ℝ)) + 2
  have hL_ge_unif : L_unif ≤ L := by
    have h1 := (div_lt_iff₀ hs_pos).mp (by linarith [lt_of_le_of_lt (le_max_left _ _) hngt] :
      (L_unif : ℝ) / s < (n : ℝ))
    have := Nat.lt_floor_add_one (s * (n : ℝ))
    exact_mod_cast (show (L_unif : ℝ) < (L : ℝ) by push_cast [L]; linarith).le
  have hr₀_n : 40 < r₀ * (n : ℝ) := by
    linarith [(div_lt_iff₀ hr₀_pos).mp
      (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hngt)]
  have hδ₀_n : 80 < δ₀ * s * (n : ℝ) := by
    linarith [(div_lt_iff₀ (by positivity : 0 < δ₀ * s)).mp
      (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hngt)]
  let aOf : ℤ × ℤ → ℤ := fun p ↦ ⌊(n : ℝ) * (basePt p).1 + 1 / 2⌋
  let bOf : ℤ × ℤ → ℤ := fun p ↦ ⌊(n : ℝ) * (basePt p).2⌋
  let boxOf : ℤ × ℤ → Finset (ℤ × ℤ) := fun p ↦ latticeBox (aOf p) (bOf p) L
  set U_n : Set (ℤ × ℤ) := {u : ℤ × ℤ | (n : ℝ)⁻¹ • toShiftedReal u ∈ U}
  have hbox_sub : ∀ p ∈ Idx, ∀ u ∈ boxOf p, u ∈ U_n := fun p hp u hu ↦
    latticeBox_sub_of_grid hs_pos hs_lt hn_pos hr₀_n hr₀ (hIdx_mp p hp).2 hu
  have hcover : ∀ v ∈ V, ∃ p ∈ Idx, v ∈ boxOf p := fun v hv ↦ by
    obtain ⟨hpJ, hzp, hvB⟩ :=
      mem_grid_latticeBox_of_mem hs_pos hn_pos hθ_mem (hU_box _ (hKU (hVK v hv)))
    exact ⟨_, hIdx_mpr _ hpJ ⟨_, hVK v hv, hzp⟩, hvB⟩
  set Target := {g : V → ℤ //
    ∃ H : (ℤ × ℤ) → ℤ, (∀ v : V, H v.1 = g v) ∧
      IsDiscreteHeightOn U_n H ∧
      ∀ u ∈ U_n, |(n : ℝ)⁻¹ * (H u : ℝ) - H_cont ((n : ℝ)⁻¹ • toShiftedReal u)| ≤ δ}
  let BoxPred : ∀ p : Idx, (boxOf p.1 → ℤ) → Prop := fun p g ↦
    if basePt p.1 ∈ Gset then
      ∃ H : (ℤ × ℤ) → ℤ, (∀ u : boxOf p.1, H u.1 = g u) ∧
        IsDiscreteHeightOn (boxOf p.1 : Set (ℤ × ℤ)) H ∧
        ∀ u ∈ boxOf p.1,
          |(H u : ℝ) - ((boxAvgGrad s H_cont (basePt p.1)).1 * ((u.1 - aOf p.1 : ℤ) : ℝ) +
            (boxAvgGrad s H_cont (basePt p.1)).2 * ((u.2 - bOf p.1 : ℤ) : ℝ) +
            (n : ℝ) * H_cont (basePt p.1))| ≤ δ₀ * (L : ℝ)
    else
      ∃ H : (ℤ × ℤ) → ℤ, (∀ u : boxOf p.1, H u.1 = g u) ∧
        IsDiscreteHeightOn (boxOf p.1 : Set (ℤ × ℤ)) H ∧
        |(H (aOf p.1, bOf p.1) : ℝ) -
          (n : ℝ) * H_cont ((n : ℝ)⁻¹ • toShiftedReal (aOf p.1, bOf p.1))| ≤ δ * (n : ℝ)
  let BoxType : ∀ p : Idx, Type := fun p ↦ {g : boxOf p.1 → ℤ // BoxPred p g}
  let Φ : Target → (∀ p : Idx, BoxType p) := fun t p ↦ by
    set H := t.2.choose; have hspec := t.2.choose_spec
    have hdisc : IsDiscreteHeightOn (boxOf p.1 : Set (ℤ × ℤ)) H :=
      hspec.2.1.mono fun u hu ↦ hbox_sub p.1 p.2 u (Finset.mem_coe.mp hu)
    refine ⟨fun u ↦ H u.1, ?_⟩
    dsimp only [BoxPred]; split_ifs with hpG
    · exact ⟨H, fun _ ↦ rfl, hdisc, fun u hu ↦
        good_box_affine_close hU_open hH hs_pos hδ₀_pos hpG hn_pos hδ₀_n
          (fun w hw ↦ ⟨hbox_sub p.1 p.2 w hw, hspec.2.2 w (hbox_sub p.1 p.2 w hw)⟩) hu⟩
    · refine ⟨H, fun _ ↦ rfl, hdisc, ?_⟩
      have hab : (aOf p.1, bOf p.1) ∈ U_n :=
        hbox_sub p.1 p.2 (aOf p.1, bOf p.1) (by rw [mem_latticeBox]; omega)
      have hmul := mul_le_mul_of_nonneg_left (hspec.2.2 (aOf p.1, bOf p.1) hab) hn_pos.le
      have habs : (n : ℝ) * |(n : ℝ)⁻¹ * (H (aOf p.1, bOf p.1) : ℝ) -
          H_cont ((n : ℝ)⁻¹ • toShiftedReal (aOf p.1, bOf p.1))| =
          |(H (aOf p.1, bOf p.1) : ℝ) -
            (n : ℝ) * H_cont ((n : ℝ)⁻¹ • toShiftedReal (aOf p.1, bOf p.1))| := by
        calc (n : ℝ) * |(n : ℝ)⁻¹ * (H (aOf p.1, bOf p.1) : ℝ) -
              H_cont ((n : ℝ)⁻¹ • toShiftedReal (aOf p.1, bOf p.1))|
            = |(n : ℝ)| * |(n : ℝ)⁻¹ * (H (aOf p.1, bOf p.1) : ℝ) -
              H_cont ((n : ℝ)⁻¹ • toShiftedReal (aOf p.1, bOf p.1))| := by
                rw [abs_of_pos hn_pos]
          _ = |(n : ℝ) * ((n : ℝ)⁻¹ * (H (aOf p.1, bOf p.1) : ℝ) -
              H_cont ((n : ℝ)⁻¹ • toShiftedReal (aOf p.1, bOf p.1)))| := (abs_mul _ _).symm
          _ = |(H (aOf p.1, bOf p.1) : ℝ) -
              (n : ℝ) * H_cont ((n : ℝ)⁻¹ • toShiftedReal (aOf p.1, bOf p.1))| := by
                rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
      linarith
  have hΦ_inj : Function.Injective Φ := by
    intro t₁ t₂ hEq; apply Subtype.ext; funext ⟨v, hv⟩
    obtain ⟨p, hpIdx, hvBox⟩ := hcover v hv
    have hpEq := congrFun (congrArg Subtype.val (congrFun hEq ⟨p, hpIdx⟩)) ⟨v, hvBox⟩
    have h1 := t₁.2.choose_spec.1 ⟨v, hv⟩; have h2 := t₂.2.choose_spec.1 ⟨v, hv⟩
    dsimp only [Φ] at hpEq; dsimp only at h1 h2
    rw [← h1, ← h2]; exact hpEq
  have hBox_fin : ∀ p : Idx, Finite (BoxType p) := fun p ↦ by
    by_cases hpG : basePt p.1 ∈ Gset
    · have : Finite {g : boxOf p.1 → ℤ //
          ∃ H : (ℤ × ℤ) → ℤ, (∀ u : boxOf p.1, H u.1 = g u) ∧
            IsDiscreteHeightOn (boxOf p.1 : Set (ℤ × ℤ)) H ∧
            |(H (aOf p.1, bOf p.1) : ℝ) - (n : ℝ) * H_cont (basePt p.1)| ≤ δ₀ * (L : ℝ)} :=
        finite_boxHeights_near_const (aOf p.1) (bOf p.1) L
          ((n : ℝ) * H_cont (basePt p.1)) (δ₀ * (L : ℝ))
      exact Finite.of_injective (fun g : BoxType p ↦
        (⟨g.1, by
          have hg := g.2; simp only [BoxPred, hpG, ↓reduceIte] at hg
          have hmem : (aOf p.1, bOf p.1) ∈ boxOf p.1 := by rw [mem_latticeBox]; omega
          exact hg.imp fun H ⟨hHg, hHdisc, hbd⟩ ↦
            ⟨hHg, hHdisc, by simpa using hbd (aOf p.1, bOf p.1) hmem⟩⟩ :
          {g : boxOf p.1 → ℤ //
            ∃ H : (ℤ × ℤ) → ℤ, (∀ u : boxOf p.1, H u.1 = g u) ∧
              IsDiscreteHeightOn (boxOf p.1 : Set (ℤ × ℤ)) H ∧
              |(H (aOf p.1, bOf p.1) : ℝ) - (n : ℝ) * H_cont (basePt p.1)| ≤ δ₀ * (L : ℝ)}))
        (fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
    · have : Finite {g : boxOf p.1 → ℤ //
          ∃ H : (ℤ × ℤ) → ℤ, (∀ u : boxOf p.1, H u.1 = g u) ∧
            IsDiscreteHeightOn (boxOf p.1 : Set (ℤ × ℤ)) H ∧
            |(H (aOf p.1, bOf p.1) : ℝ) -
              (n : ℝ) * H_cont ((n : ℝ)⁻¹ • toShiftedReal (aOf p.1, bOf p.1))| ≤ δ * (n : ℝ)} :=
        finite_boxHeights_near_const (aOf p.1) (bOf p.1) L
          ((n : ℝ) * H_cont ((n : ℝ)⁻¹ • toShiftedReal (aOf p.1, bOf p.1))) (δ * (n : ℝ))
      exact Finite.of_injective (fun g : BoxType p ↦
        (⟨g.1, by have hg := g.2; simp only [BoxPred, hpG, ↓reduceIte] at hg; exact hg⟩ :
          {g : boxOf p.1 → ℤ //
            ∃ H : (ℤ × ℤ) → ℤ, (∀ u : boxOf p.1, H u.1 = g u) ∧
              IsDiscreteHeightOn (boxOf p.1 : Set (ℤ × ℤ)) H ∧
              |(H (aOf p.1, bOf p.1) : ℝ) -
                (n : ℝ) * H_cont ((n : ℝ)⁻¹ • toShiftedReal (aOf p.1, bOf p.1))| ≤ δ * (n : ℝ)}))
        (fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
  have hBox_card : ∀ p : Idx,
      (Nat.card (BoxType p) : ℝ) ≤ Real.exp (((L : ℝ) ^ 2) * (rate p.1 + ε₁)) := fun p ↦ by
    by_cases hpG : basePt p.1 ∈ Gset
    · rw [hrate_good p.1 p.2 hpG]
      have hcard_eq : Nat.card (BoxType p) = Nat.card {g : boxOf p.1 → ℤ //
          ∃ H : (ℤ × ℤ) → ℤ, (∀ u : boxOf p.1, H u.1 = g u) ∧
            IsDiscreteHeightOn (boxOf p.1 : Set (ℤ × ℤ)) H ∧
            ∀ u ∈ boxOf p.1,
              |(H u : ℝ) - ((boxAvgGrad s H_cont (basePt p.1)).1 * ((u.1 - aOf p.1 : ℤ) : ℝ) +
                (boxAvgGrad s H_cont (basePt p.1)).2 * ((u.2 - bOf p.1 : ℤ) : ℝ) +
                (n : ℝ) * H_cont (basePt p.1))| ≤ δ₀ * (L : ℝ)} := by
        congr 1; simp only [BoxType, BoxPred, hpG, ↓reduceIte]
      rw [hcard_eq]
      exact hL_unif L hL_ge_unif _
        (boxAvgGrad_mem_closedSlopeTriangle hU_open hH hs_pos (hIdx_inR p.1 p.2))
        (aOf p.1) (bOf p.1) ((n : ℝ) * H_cont (basePt p.1))
    · rw [hrate_bad p.1 p.2 hpG]
      have hcard_eq : Nat.card (BoxType p) = Nat.card {g : boxOf p.1 → ℤ //
          ∃ H : (ℤ × ℤ) → ℤ, (∀ u : boxOf p.1, H u.1 = g u) ∧
            IsDiscreteHeightOn (boxOf p.1 : Set (ℤ × ℤ)) H ∧
            |(H (aOf p.1, bOf p.1) : ℝ) -
              (n : ℝ) * H_cont ((n : ℝ)⁻¹ • toShiftedReal (aOf p.1, bOf p.1))| ≤ δ * (n : ℝ)} := by
        congr 1; simp only [BoxType, BoxPred, hpG, ↓reduceIte]
      rw [hcard_eq]
      exact (card_boxHeights_trivial_le (aOf p.1) (bOf p.1) L _ (by positivity)).trans htriv
  have hcard_le : Nat.card Target ≤ ∏ p : Idx, Nat.card (BoxType p) := by
    have h1 := Nat.card_le_card_of_injective Φ hΦ_inj
    have : ∀ p : Idx, Fintype (BoxType p) := fun p ↦ Fintype.ofFinite (BoxType p)
    have hpi : Nat.card (∀ p : Idx, BoxType p) = ∏ p : Idx, Nat.card (BoxType p) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      exact Finset.prod_congr rfl fun p _ ↦ (Nat.card_eq_fintype_card).symm
    rwa [hpi] at h1
  calc (Nat.card Target : ℝ)
      ≤ ∏ p : Idx, (Nat.card (BoxType p) : ℝ) := by exact_mod_cast hcard_le
    _ ≤ ∏ p : Idx, Real.exp (((L : ℝ) ^ 2) * (rate p.1 + ε₁)) := by
        gcongr with p _; exact hBox_card p
    _ = Real.exp (∑ p ∈ Idx, ((L : ℝ) ^ 2) * (rate p + ε₁)) := by
        rw [← Real.exp_sum, Finset.sum_coe_sort Idx (fun p ↦ ((L : ℝ) ^ 2) * (rate p + ε₁))]
    _ = Real.exp (((n : ℝ) ^ 2) * (((L : ℝ) ^ 2 / (s ^ 2 * (n : ℝ) ^ 2)) * C_sum)) := by
        congr 1; simp only [C_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_; field_simp
    _ ≤ Real.exp (((n : ℝ) ^ 2) * (lozengeEntropy U H_cont + η)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrat (sq_nonneg _))

end PaperLib.Combinatorics.LozengeTiling
