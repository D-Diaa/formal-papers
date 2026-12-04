/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.InfiniteAutMetric.HalmosComplete
public import PaperLib.Dynamics.Ergodic.InfiniteAutMetric.InfiniteMixing
public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Alpern–Tikhonov Metric on Infinite-Mixing Automorphisms, Mod-0 Transfer, and Witnesses

This module defines the Alpern–Tikhonov metric
`MeasureTheory.MeasureAlgebraAut.alpernTikhonovDist` on `MeasureAlgebraAut μ` and proves that the
infinite-mixing subtype `MeasureTheory.MeasureAlgebraAut.AlpernTikhonovAut A` is a complete,
separable, Polish, and Baire metric space for every $\sigma$-finite measure `μ`. It also proves
transfer of `IsInfiniteMixing` across `TauCeti.Mod0MeasureIso` and constructs concrete `(ℝ, volume)`
witnesses showing `IsInfiniteMixing` is neither empty nor universal.

## Main declarations

- `MeasureTheory.MeasureAlgebraAut.alpernTikhonovDist`,
  `MeasureTheory.MeasureAlgebraAut.alpernTikhonovDist_def`,
  `MeasureTheory.MeasureAlgebraAut.bddAbove_weakDist_pow`,
  `MeasureTheory.MeasureAlgebraAut.weakDist_pow_le_alpernTikhonovDist`,
  `MeasureTheory.MeasureAlgebraAut.admissibleHalmosDist_le_alpernTikhonovDist`,
  `MeasureTheory.MeasureAlgebraAut.alpernTikhonovDist_nonneg`,
  `MeasureTheory.MeasureAlgebraAut.alpernTikhonovDist_self`,
  `MeasureTheory.MeasureAlgebraAut.alpernTikhonovDist_comm`,
  `MeasureTheory.MeasureAlgebraAut.alpernTikhonovDist_triangle`,
  `MeasureTheory.MeasureAlgebraAut.alpernTikhonovDist_eq_zero_iff`.
- `MeasureTheory.MeasureAlgebraAut.AlpernTikhonovAut`,
  `MeasureTheory.MeasureAlgebraAut.AlpernTikhonovAut.instMetricSpace`,
  `MeasureTheory.MeasureAlgebraAut.AlpernTikhonovAut.instCompleteSpace`,
  `MeasureTheory.MeasureAlgebraAut.AlpernTikhonovAut.instSeparableSpace`,
  `MeasureTheory.MeasureAlgebraAut.AlpernTikhonovAut.instPolishSpace`,
  `MeasureTheory.MeasureAlgebraAut.AlpernTikhonovAut.instBaireSpace`.
- `TauCeti.Mod0MeasureIso.measureAlgebraOrderIso`,
  `TauCeti.Mod0MeasureIso.measureAlgebraAutEquiv`,
  `TauCeti.Mod0MeasureIso.isInfiniteMixing_measureAlgebraAutEquiv_iff`.
- `MeasureTheory.realShiftAut`,
  `MeasureTheory.isInfiniteMixing_realShiftAut`,
  `MeasureTheory.not_isInfiniteMixing_one_volume`,
  `MeasureTheory.exists_isInfiniteMixing_and_not_isInfiniteMixing_real`.
-/

@[expose] public section

open Set Filter Function Topology TopologicalSpace
open scoped ENNReal NNReal symmDiff Topology

namespace MeasureTheory

namespace MeasureAlgebraAut

section AlpernTikhonov

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The Alpern–Tikhonov metric
`r(Φ, Ψ) = admissibleHalmosDist A Φ Ψ + ⨆ n : ℕ+, weakDist A (Φ ^ n) (Ψ ^ n)`
relative to an admissible dense sequence `A : MeasureAlgebra.AdmissibleDenseSeq μ`. -/
noncomputable def alpernTikhonovDist (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) : ℝ :=
  admissibleHalmosDist A Φ Ψ + ⨆ n : ℕ+, weakDist A (Φ ^ (n : ℕ)) (Ψ ^ (n : ℕ))

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebraAut.alpernTikhonovDist`. -/
theorem alpernTikhonovDist_def (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    alpernTikhonovDist A Φ Ψ =
      admissibleHalmosDist A Φ Ψ + ⨆ n : ℕ+, weakDist A (Φ ^ (n : ℕ)) (Ψ ^ (n : ℕ)) :=
  rfl

/-- Boundedness of `{weakDist A (Φ ^ n) (Ψ ^ n) | n : ℕ+}`. -/
theorem bddAbove_weakDist_pow (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    BddAbove (Set.range fun n : ℕ+ ↦ weakDist A (Φ ^ (n : ℕ)) (Ψ ^ (n : ℕ))) :=
  ⟨∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * (A.seq j).measure.toReal, by
    rintro _ ⟨n, rfl⟩
    exact weakDist_le A (Φ ^ (n : ℕ)) (Ψ ^ (n : ℕ))⟩

/-- Each positive iterate weak distance is bounded above by `alpernTikhonovDist`. -/
theorem weakDist_pow_le_alpernTikhonovDist (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) (n : ℕ+) :
    weakDist A (Φ ^ (n : ℕ)) (Ψ ^ (n : ℕ)) ≤ alpernTikhonovDist A Φ Ψ :=
  (le_ciSup (bddAbove_weakDist_pow A Φ Ψ) n).trans
    (le_add_of_nonneg_left (admissibleHalmosDist_nonneg A Φ Ψ))

/-- `admissibleHalmosDist A Φ Ψ ≤ alpernTikhonovDist A Φ Ψ`. -/
theorem admissibleHalmosDist_le_alpernTikhonovDist (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    admissibleHalmosDist A Φ Ψ ≤ alpernTikhonovDist A Φ Ψ := by
  have hsup_nonneg : 0 ≤ ⨆ n : ℕ+, weakDist A (Φ ^ (n : ℕ)) (Ψ ^ (n : ℕ)) :=
    (weakDist_nonneg A (Φ ^ 1) (Ψ ^ 1)).trans (le_ciSup (bddAbove_weakDist_pow A Φ Ψ) 1)
  exact le_add_of_nonneg_right hsup_nonneg

/-- Nonnegativity of `alpernTikhonovDist`. -/
theorem alpernTikhonovDist_nonneg (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    0 ≤ alpernTikhonovDist A Φ Ψ :=
  (admissibleHalmosDist_nonneg A Φ Ψ).trans (admissibleHalmosDist_le_alpernTikhonovDist A Φ Ψ)

/-- Distance from an automorphism to itself in `alpernTikhonovDist` is zero. -/
@[simp]
theorem alpernTikhonovDist_self (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ : MeasureAlgebraAut μ) :
    alpernTikhonovDist A Φ Φ = 0 := by
  simp [alpernTikhonovDist_def]

/-- Symmetry of `alpernTikhonovDist`. -/
theorem alpernTikhonovDist_comm (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    alpernTikhonovDist A Φ Ψ = alpernTikhonovDist A Ψ Φ := by
  simp only [alpernTikhonovDist_def, admissibleHalmosDist_comm, weakDist_comm]

/-- Triangle inequality for `alpernTikhonovDist`. -/
theorem alpernTikhonovDist_triangle (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ Θ : MeasureAlgebraAut μ) :
    alpernTikhonovDist A Φ Θ ≤ alpernTikhonovDist A Φ Ψ + alpernTikhonovDist A Ψ Θ := by
  have hrho := admissibleHalmosDist_triangle A Φ Ψ Θ
  have hsup : (⨆ n : ℕ+, weakDist A (Φ ^ (n : ℕ)) (Θ ^ (n : ℕ))) ≤
      (⨆ n : ℕ+, weakDist A (Φ ^ (n : ℕ)) (Ψ ^ (n : ℕ))) +
        (⨆ n : ℕ+, weakDist A (Ψ ^ (n : ℕ)) (Θ ^ (n : ℕ))) := by
    refine ciSup_le fun n ↦ ?_
    have h1 := le_ciSup (bddAbove_weakDist_pow A Φ Ψ) n
    have h2 := le_ciSup (bddAbove_weakDist_pow A Ψ Θ) n
    exact (weakDist_triangle A (Φ ^ (n : ℕ)) (Ψ ^ (n : ℕ)) (Θ ^ (n : ℕ))).trans
      (add_le_add h1 h2)
  rw [alpernTikhonovDist_def, alpernTikhonovDist_def, alpernTikhonovDist_def]
  linarith

/-- Separation of points for `alpernTikhonovDist` on any $\sigma$-finite measure space. -/
@[simp]
theorem alpernTikhonovDist_eq_zero_iff [SigmaFinite μ] (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    {Φ Ψ : MeasureAlgebraAut μ} :
    alpernTikhonovDist A Φ Ψ = 0 ↔ Φ = Ψ := by
  refine ⟨fun h0 ↦ (admissibleHalmosDist_eq_zero_iff A).mp ?_, fun h ↦ by subst h; simp⟩
  exact le_antisymm ((admissibleHalmosDist_le_alpernTikhonovDist A Φ Ψ).trans_eq h0)
    (admissibleHalmosDist_nonneg A Φ Ψ)

end AlpernTikhonov

/-- Type wrapper around infinite-mixing measure-algebra automorphisms equipped with the
Alpern–Tikhonov metric `alpernTikhonovDist A`. -/
@[ext]
structure AlpernTikhonovAut {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A : MeasureAlgebra.AdmissibleDenseSeq μ) where
  /-- Underlying measure-algebra automorphism. -/
  toAut : MeasureAlgebraAut μ
  /-- Proof that the automorphism is infinite mixing. -/
  isInfiniteMixing : IsInfiniteMixing toAut

namespace AlpernTikhonovAut

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : MeasureAlgebra.AdmissibleDenseSeq μ}

/-- Coercion `AlpernTikhonovAut.toAut` is injective. -/
theorem toAut_injective :
    Function.Injective (toAut : AlpernTikhonovAut A → MeasureAlgebraAut μ) :=
  fun _ _ h ↦ AlpernTikhonovAut.ext h

/-- Metric space structure on `AlpernTikhonovAut A` induced by `alpernTikhonovDist A` when `μ` is
$\sigma$-finite. -/
noncomputable instance instMetricSpace [SigmaFinite μ] : MetricSpace (AlpernTikhonovAut A) where
  dist Φ Ψ := alpernTikhonovDist A Φ.toAut Ψ.toAut
  dist_self Φ := alpernTikhonovDist_self A Φ.toAut
  dist_comm Φ Ψ := alpernTikhonovDist_comm A Φ.toAut Ψ.toAut
  dist_triangle Φ Ψ Θ := alpernTikhonovDist_triangle A Φ.toAut Ψ.toAut Θ.toAut
  eq_of_dist_eq_zero h := AlpernTikhonovAut.ext ((alpernTikhonovDist_eq_zero_iff A).mp h)

/-- Distance formula on `AlpernTikhonovAut A` in terms of `alpernTikhonovDist`. -/
theorem dist_eq [SigmaFinite μ] (Φ Ψ : AlpernTikhonovAut A) :
    dist Φ Ψ = alpernTikhonovDist A Φ.toAut Ψ.toAut := rfl

/-- Completeness of `AlpernTikhonovAut A` for any $\sigma$-finite measure `μ`: every $r$-Cauchy
sequence converges in $\rho$ to an infinite-mixing automorphism and converges to it in $r$. -/
instance instCompleteSpace [SigmaFinite μ] : CompleteSpace (AlpernTikhonovAut A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun Tseq hTcauchy ↦ ?_
  have hrho_cauchy : CauchySeq (fun k ↦ (⟨(Tseq k).toAut⟩ : HalmosAut A)) := by
    rw [Metric.cauchySeq_iff] at hTcauchy ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hTcauchy ε hε
    exact ⟨K, fun m hm n hn ↦
      (admissibleHalmosDist_le_alpernTikhonovDist A _ _).trans_lt (hK m hm n hn)⟩
  obtain ⟨Φh, hΦh⟩ := cauchySeq_tendsto_of_complete hrho_cauchy
  let Φ : MeasureAlgebraAut μ := Φh.toAut
  have hpow_tend : ∀ n : ℕ+,
      Tendsto (fun k ↦ weakDist A ((Tseq k).toAut ^ (n : ℕ)) (Φ ^ (n : ℕ))) atTop (𝓝 0) := by
    intro n
    have hpow_halmos : Tendsto (fun k ↦ (⟨(Tseq k).toAut⟩ : HalmosAut A) ^ (n : ℕ))
        atTop (𝓝 (Φh ^ (n : ℕ))) :=
      (continuous_pow (n : ℕ)).continuousAt.tendsto.comp hΦh
    refine squeeze_zero (fun _ ↦ weakDist_nonneg A _ _) (fun k ↦ ?_)
      (tendsto_iff_dist_tendsto_zero.mp hpow_halmos)
    have h := weakDist_le_admissibleHalmosDist A ((Tseq k).toAut ^ (n : ℕ)) (Φ ^ (n : ℕ))
    simpa only [HalmosAut.dist_eq, HalmosAut.toAut_pow] using h
  have hunif_weak : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ n : ℕ+,
      weakDist A ((Tseq k).toAut ^ (n : ℕ)) (Φ ^ (n : ℕ)) ≤ ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hTcauchy ε hε
    refine ⟨K, fun k hk n ↦ ?_⟩
    have h1 : Tendsto
        (fun m ↦ weakDist A ((Tseq k).toAut ^ (n : ℕ)) ((Tseq m).toAut ^ (n : ℕ)))
        atTop (𝓝 (weakDist A ((Tseq k).toAut ^ (n : ℕ)) (Φ ^ (n : ℕ)))) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      filter_upwards [(Metric.tendsto_nhds.mp (hpow_tend n)) δ hδ] with m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (weakDist_nonneg A _ _)] at hm
      rw [Real.dist_eq, abs_sub_lt_iff]
      have t1 := weakDist_triangle A ((Tseq k).toAut ^ (n : ℕ)) ((Tseq m).toAut ^ (n : ℕ))
        (Φ ^ (n : ℕ))
      have t2 := weakDist_triangle A ((Tseq k).toAut ^ (n : ℕ)) (Φ ^ (n : ℕ))
        ((Tseq m).toAut ^ (n : ℕ))
      rw [weakDist_comm A (Φ ^ (n : ℕ)) ((Tseq m).toAut ^ (n : ℕ))] at t2
      constructor <;> linarith
    refine le_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop K] with m hm
    exact (weakDist_pow_le_alpernTikhonovDist A (Tseq k).toAut (Tseq m).toAut n).trans
      (hK k hk m hm).le
  have hΦ_mix : IsInfiniteMixing Φ := by
    rw [isInfiniteMixing_iff_dense A]
    intro i j
    rw [Metric.tendsto_nhds]
    intro ε hε
    let w : ℝ := (2 : ℝ)⁻¹ ^ (i + j + 2)
    have hw_pos : 0 < w := by positivity
    obtain ⟨K, hK⟩ := hunif_weak (w * (ε / 2)) (mul_pos hw_pos (half_pos hε))
    have hTK_mix := (isInfiniteMixing_iff_dense A).mp (Tseq K).isInfiniteMixing i j
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hTK_mix) (ε / 2) (half_pos hε))
    refine eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 0 < n := lt_of_lt_of_le Nat.one_pos ((le_max_right N 1).trans hn)
    let np : ℕ+ := ⟨n, hn1⟩
    have hweak_n := hK K le_rfl np
    have hterm_le : w * |((((Tseq K).toAut⁻¹ ^ n) (A.seq i) ⊓ A.seq j).measure).toReal -
        (((Φ⁻¹ ^ n) (A.seq i) ⊓ A.seq j).measure).toReal| ≤
        weakDist A ((Tseq K).toAut ^ n) (Φ ^ n) := by
      have hle := (weakDist_summable A ((Tseq K).toAut ^ n) (Φ ^ n)).le_tsum (i, j)
        (fun p _ ↦ weakDist_term_nonneg A ((Tseq K).toAut ^ n) (Φ ^ n) p)
      dsimp only [w]
      rw [weakDist_def]
      simpa only [inv_pow] using hle
    have h2 : |((((Tseq K).toAut⁻¹ ^ n) (A.seq i) ⊓ A.seq j).measure).toReal -
        (((Φ⁻¹ ^ n) (A.seq i) ⊓ A.seq j).measure).toReal| ≤ ε / 2 :=
      le_of_mul_le_mul_left (hterm_le.trans hweak_n) hw_pos
    have hTK_n := hN n ((le_max_left N 1).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hTK_n ⊢
    linarith [neg_le_abs ((((Tseq K).toAut⁻¹ ^ n) (A.seq i) ⊓ A.seq j).measure.toReal -
      (((Φ⁻¹ ^ n) (A.seq i) ⊓ A.seq j).measure).toReal)]
  let Tlim : AlpernTikhonovAut A := ⟨Φ, hΦ_mix⟩
  refine ⟨Tlim, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hΦh (ε / 2) (half_pos hε))
  obtain ⟨K₂, hK₂⟩ := hunif_weak (ε / 3) (by positivity)
  refine eventually_atTop.mpr ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  rw [dist_eq, alpernTikhonovDist_def]
  have hrho : admissibleHalmosDist A (Tseq k).toAut Φ < ε / 2 := by
    have hd := hK₁ k ((le_max_left K₁ K₂).trans hk)
    rwa [HalmosAut.dist_eq] at hd
  have hsup : ⨆ n : ℕ+, weakDist A ((Tseq k).toAut ^ (n : ℕ)) (Φ ^ (n : ℕ)) ≤ ε / 3 :=
    ciSup_le fun n ↦ hK₂ k ((le_max_right K₁ K₂).trans hk) n
  linarith

@[ext]
private structure C0DoubleSeq where
  val : ℕ+ → ℕ × ℕ → ℝ
  summable_row : ∀ n : ℕ+, Summable (fun p : ℕ × ℕ ↦ (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |val n p|)
  tendsto_zero : Tendsto
    (fun n : ℕ+ ↦ ∑' p : ℕ × ℕ, (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |val n p|) atTop (𝓝 0)

private noncomputable def c0RowNorm (x : C0DoubleSeq) (n : ℕ+) : ℝ :=
  ∑' p : ℕ × ℕ, (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |x.val n p|

private lemma c0Sub_term_le (a b : ℝ) (p : ℕ × ℕ) :
    (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |a - b| ≤
      (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |a| + (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |b| := by
  calc (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |a - b|
      ≤ (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * (|a| + |b|) :=
        mul_le_mul_of_nonneg_left (abs_sub a b) (by positivity)
    _ = (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |a| + (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |b| := by ring

private noncomputable def c0Sub (x y : C0DoubleSeq) : C0DoubleSeq where
  val n p := x.val n p - y.val n p
  summable_row n :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun p ↦ c0Sub_term_le (x.val n p) (y.val n p) p)
      ((x.summable_row n).add (y.summable_row n))
  tendsto_zero := by
    refine squeeze_zero (fun n ↦ tsum_nonneg fun _ ↦ by positivity) (fun n ↦ ?_)
      (by simpa only [add_zero] using x.tendsto_zero.add y.tendsto_zero)
    rw [← (x.summable_row n).tsum_add (y.summable_row n)]
    refine Summable.tsum_le_tsum (fun p ↦ c0Sub_term_le (x.val n p) (y.val n p) p) ?_
      ((x.summable_row n).add (y.summable_row n))
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun p ↦ c0Sub_term_le (x.val n p) (y.val n p) p)
      ((x.summable_row n).add (y.summable_row n))

private noncomputable instance instMetricSpaceC0DoubleSeq : MetricSpace C0DoubleSeq where
  dist x y := ⨆ n : ℕ+, c0RowNorm (c0Sub x y) n
  dist_self x := by
    have h0 : ∀ n : ℕ+, c0RowNorm (c0Sub x x) n = 0 := fun n ↦ by
      simp [c0RowNorm, c0Sub]
    simp_rw [h0, ciSup_const]
  dist_comm x y := by
    congr 1; ext n; simp only [c0RowNorm, c0Sub, abs_sub_comm]
  dist_triangle x y z := by
    refine ciSup_le fun n ↦ ?_
    have hxy := le_ciSup
      (MeasureAlgebra.bddAbove_range_of_tendsto_zero (c0Sub x y).tendsto_zero) n
    have hyz := le_ciSup
      (MeasureAlgebra.bddAbove_range_of_tendsto_zero (c0Sub y z).tendsto_zero) n
    have hrow : c0RowNorm (c0Sub x z) n ≤ c0RowNorm (c0Sub x y) n + c0RowNorm (c0Sub y z) n := by
      rw [c0RowNorm, c0RowNorm, c0RowNorm,
        ← (c0Sub x y).summable_row n |>.tsum_add ((c0Sub y z).summable_row n)]
      refine ((c0Sub x z).summable_row n).tsum_le_tsum (fun p ↦ ?_)
        (((c0Sub x y).summable_row n).add ((c0Sub y z).summable_row n))
      calc (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |x.val n p - z.val n p|
          ≤ (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * (|x.val n p - y.val n p| + |y.val n p - z.val n p|) :=
            mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)
        _ = (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |x.val n p - y.val n p| +
            (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |y.val n p - z.val n p| := by ring
    exact hrow.trans (add_le_add hxy hyz)
  eq_of_dist_eq_zero {x y} h0 := by
    ext n p
    have hbdd := MeasureAlgebra.bddAbove_range_of_tendsto_zero (c0Sub x y).tendsto_zero
    have hn0 : c0RowNorm (c0Sub x y) n = 0 :=
      le_antisymm ((le_ciSup hbdd n).trans_eq h0) (tsum_nonneg fun _ ↦ by positivity)
    have hp0 : (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |x.val n p - y.val n p| = 0 :=
      le_antisymm (((c0Sub x y).summable_row n).le_tsum p (fun _ _ ↦ by positivity) |>.trans_eq
        hn0) (by positivity)
    have habs0 : |x.val n p - y.val n p| = 0 :=
      (mul_eq_zero.mp hp0).resolve_left (by positivity)
    exact sub_eq_zero.mp (abs_eq_zero.mp habs0)

private noncomputable def c0Approx (N : ℕ) (q : Fin N → (Fin N × Fin N → ℚ)) : C0DoubleSeq where
  val n p :=
    if hn : (n : ℕ) < N then
      if hp : p.1 < N ∧ p.2 < N then (q ⟨n, hn⟩ (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) : ℝ) else 0
    else 0
  summable_row n := by
    refine summable_of_ne_finset_zero (s := Finset.range N ×ˢ Finset.range N) fun p hp ↦ ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at hp
    split_ifs with hn hpn
    · exact (hp.elim (fun h ↦ h hpn.1) (fun h ↦ h hpn.2)).elim
    · simp
    · simp
  tendsto_zero := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine eventually_atTop.mpr ⟨⟨N + 1, Nat.succ_pos N⟩, fun n hn ↦ ?_⟩
    have hle_coe : N + 1 ≤ (n : ℕ) := hn
    have hn_not : ¬ ((n : ℕ) < N) := not_lt.mpr ((Nat.le_succ N).trans hle_coe)
    have hrow0 : (∑' p : ℕ × ℕ, (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) *
        |(if hn' : (n : ℕ) < N then
          if hp : p.1 < N ∧ p.2 < N then (q ⟨n, hn'⟩ (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) : ℝ) else 0
        else 0)|) = 0 := by
      simp [hn_not]
    simpa only [Real.dist_eq, sub_zero, hrow0, abs_zero] using hε

private lemma separableSpace_c0DoubleSeq : SeparableSpace C0DoubleSeq := by
  classical
  let S : Set C0DoubleSeq := ⋃ N : ℕ, Set.range (c0Approx N)
  have hS_count : S.Countable := countable_iUnion fun N ↦ countable_range (c0Approx N)
  refine ⟨S, hS_count, Metric.dense_iff.mpr fun x ε hε ↦ ?_⟩
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp x.tendsto_zero δ hδ)
  have hN₁' : ∀ n : ℕ+, N₁ ≤ n → c0RowNorm x n < δ := fun n hn ↦ by
    have hd := hN₁ n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hd
  have hfin_box : ∀ k : Fin (N₁ : ℕ), ∃ M : ℕ,
      (0 < k.1 → ∀ N : ℕ, M ≤ N → ∀ hk : 0 < k.1,
        c0RowNorm x ⟨k.1, hk⟩ -
          ∑ p ∈ Finset.range N ×ˢ Finset.range N,
            (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |x.val ⟨k.1, hk⟩ p| < δ / 2) := by
    intro k
    by_cases hk : 0 < k.1
    · let nk : ℕ+ := ⟨k.1, hk⟩
      obtain ⟨s, hs⟩ := eventually_atTop.mp
        (Metric.tendsto_nhds.mp (x.summable_row nk).hasSum (δ / 2) (half_pos hδ))
      let fmax : ℕ × ℕ → ℕ := fun q ↦ max q.1 q.2
      let M : ℕ := s.sup fmax + 1
      refine ⟨M, fun _ N hMN hk' ↦ ?_⟩
      have hsub : s ⊆ Finset.range N ×ˢ Finset.range N := fun p hp ↦ by
        have hle1 : fmax p ≤ s.sup fmax := Finset.le_sup (f := fmax) hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨(le_max_left _ _).trans_lt (hle1.trans_lt (Nat.lt_of_succ_le hMN)),
          (le_max_right _ _).trans_lt (hle1.trans_lt (Nat.lt_of_succ_le hMN))⟩
      have hdist := hs (Finset.range N ×ˢ Finset.range N) hsub
      rw [Real.dist_eq, abs_sub_comm] at hdist
      exact (le_abs_self _).trans_lt hdist
    · exact ⟨0, fun h ↦ (hk h).elim⟩
  choose M hM using hfin_box
  let N : ℕ := max (N₁ : ℕ) (Finset.univ.sup M) + 1
  have hq_ex : ∀ (n : Fin N) (ij : Fin N × Fin N), ∃ r : ℚ,
      (0 < n.1 → ∀ hn : 0 < n.1, |x.val ⟨n.1, hn⟩ (ij.1.1, ij.2.1) - (r : ℝ)| < δ) := by
    intro n ij
    by_cases hn : 0 < n.1
    · obtain ⟨q, hq⟩ := exists_rat_btwn
        (show x.val ⟨n.1, hn⟩ (ij.1.1, ij.2.1) - δ < x.val ⟨n.1, hn⟩ (ij.1.1, ij.2.1) + δ by
          linarith)
      refine ⟨q, fun _ hn' ↦ ?_⟩
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    · exact ⟨0, fun h ↦ (hn h).elim⟩
  let q : Fin N → (Fin N × Fin N → ℚ) := fun n ij ↦ Classical.choose (hq_ex n ij)
  let y : C0DoubleSeq := c0Approx N q
  have hy_mem : y ∈ S := mem_iUnion.mpr ⟨N, Set.mem_range.mpr ⟨q, rfl⟩⟩
  have hw_sum : Summable (fun p : ℕ × ℕ ↦ (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2)) := by
    have heq : (fun p : ℕ × ℕ ↦ (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2)) =
        fun p : ℕ × ℕ ↦ (2 : ℝ)⁻¹ ^ (p.1 + 1) * (2 : ℝ)⁻¹ ^ (p.2 + 1) := by
      ext p; rw [show p.1 + p.2 + 2 = (p.1 + 1) + (p.2 + 1) by ring, pow_add]
    rw [heq]
    exact Summable.mul_of_nonneg summable_half_pow_succ summable_half_pow_succ
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hw_tsum : ∑' p : ℕ × ℕ, (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) = 1 := by
    have heq : (fun p : ℕ × ℕ ↦ (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2)) =
        fun p : ℕ × ℕ ↦ (2 : ℝ)⁻¹ ^ (p.1 + 1) * (2 : ℝ)⁻¹ ^ (p.2 + 1) := by
      ext p; rw [show p.1 + p.2 + 2 = (p.1 + 1) + (p.2 + 1) by ring, pow_add]
    rw [heq, ← tsum_mul_tsum_of_summable_norm summable_half_pow_succ.norm
      summable_half_pow_succ.norm, tsum_half_pow_succ, one_mul]
  have hrow_le : ∀ n : ℕ+, c0RowNorm (c0Sub x y) n ≤ 2 * δ := by
    intro n
    by_cases hn : (n : ℕ) < N
    · let R : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N
      have hsplit := ((c0Sub x y).summable_row n).sum_add_tsum_compl (s := R)
      have hfin_part : ∑ p ∈ R, (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |(c0Sub x y).val n p| ≤ δ := by
        calc ∑ p ∈ R, (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |(c0Sub x y).val n p|
            ≤ ∑ p ∈ R, (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * δ := by
              refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
              simp only [c0Sub, y, c0Approx]
              split_ifs
              exact (Classical.choose_spec (hq_ex ⟨n, hn⟩ (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩))
                n.pos n.pos).le
          _ = (∑ p ∈ R, (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2)) * δ := (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * δ := mul_le_mul_of_nonneg_right
              ((hw_sum.sum_le_tsum R (fun _ _ ↦ by positivity)).trans_eq hw_tsum) hδ.le
          _ = δ := one_mul δ
      have hcompl_part : ∑' p : ↥(R : Set (ℕ × ℕ))ᶜ,
          (2 : ℝ)⁻¹ ^ (p.1.1 + p.1.2 + 2) * |(c0Sub x y).val n p.1| ≤ δ := by
        have heq_c : (fun p : ↥(R : Set (ℕ × ℕ))ᶜ ↦
            (2 : ℝ)⁻¹ ^ (p.1.1 + p.1.2 + 2) * |(c0Sub x y).val n p.1|) =
            fun p : ↥(R : Set (ℕ × ℕ))ᶜ ↦
              (2 : ℝ)⁻¹ ^ (p.1.1 + p.1.2 + 2) * |x.val n p.1| := by
          ext ⟨p, hp⟩
          have hp' : ¬ (p.1 < N ∧ p.2 < N) := by
            simpa only [R, Finset.coe_product, Finset.coe_range, Set.mem_compl_iff,
              Set.mem_prod, Set.mem_Iio] using hp
          simp [c0Sub, y, c0Approx, hn, hp']
        rw [heq_c]
        have hsplit_x := (x.summable_row n).sum_add_tsum_compl (s := R)
        have htail_eq : ∑' p : ↥(R : Set (ℕ × ℕ))ᶜ,
            (2 : ℝ)⁻¹ ^ (p.1.1 + p.1.2 + 2) * |x.val n p.1| =
            c0RowNorm x n - ∑ p ∈ R, (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |x.val n p| :=
          eq_sub_of_add_eq' hsplit_x
        rw [htail_eq]
        by_cases hn1 : N₁ ≤ n
        · have hsum_nonneg : 0 ≤ ∑ p ∈ R, (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |x.val n p| :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          linarith [hN₁' n hn1]
        · push Not at hn1
          let k : Fin (N₁ : ℕ) := ⟨n, hn1⟩
          have hk_le : M k ≤ N := (Finset.le_sup (Finset.mem_univ k)).trans
            ((le_max_right _ _).trans (Nat.le_succ _))
          have hM_lt := hM k n.pos N hk_le n.pos
          have hM_lt' : c0RowNorm x n - ∑ p ∈ R, (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |x.val n p| <
              δ / 2 := hM_lt
          linarith
      have htot : c0RowNorm (c0Sub x y) n =
          (∑ p ∈ R, (2 : ℝ)⁻¹ ^ (p.1 + p.2 + 2) * |(c0Sub x y).val n p|) +
          ∑' p : ↥(R : Set (ℕ × ℕ))ᶜ,
            (2 : ℝ)⁻¹ ^ (p.1.1 + p.1.2 + 2) * |(c0Sub x y).val n p.1| :=
        hsplit.symm
      linarith
    · have hn1 : N₁ ≤ n :=
        (le_max_left (N₁ : ℕ) (Finset.univ.sup M)).trans ((Nat.le_succ _).trans (not_lt.mp hn))
      have heq_n : c0RowNorm (c0Sub x y) n = c0RowNorm x n := by
        simp [c0RowNorm, c0Sub, y, c0Approx, hn]
      rw [heq_n]
      linarith [hN₁' n hn1]
  have hdist_le : dist x y ≤ 2 * δ := ciSup_le hrow_le
  refine ⟨y, ?_, hy_mem⟩
  rw [Metric.mem_ball, dist_comm]
  exact hdist_le.trans_lt (by rw [show 2 * δ = ε / 2 by ring]; linarith)

private noncomputable def toC0DoubleSeq (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (T : AlpernTikhonovAut A) : C0DoubleSeq where
  val n p := (((T.toAut⁻¹ ^ (n : ℕ)) (A.seq p.1) ⊓ A.seq p.2).measure).toReal
  summable_row n := by
    have hprod : Summable (fun p : ℕ × ℕ ↦
        (2 : ℝ)⁻¹ ^ (p.1 + 1) * ((2 : ℝ)⁻¹ ^ (p.2 + 1) * (A.seq p.2).measure.toReal)) :=
      Summable.mul_of_nonneg summable_half_pow_succ A.summable_half_weight
        (fun _ ↦ by positivity) (fun _ ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hprod
    have hp2 : (A.seq p.2).measure < ⊤ := A.measure_lt_top p.2
    have hm : ((((T.toAut⁻¹ ^ (n : ℕ)) (A.seq p.1) ⊓ A.seq p.2).measure).toReal) ≤
        (A.seq p.2).measure.toReal :=
      ENNReal.toReal_mono hp2.ne (MeasureAlgebra.measure_mono inf_le_right)
    rw [abs_of_nonneg ENNReal.toReal_nonneg,
      show p.1 + p.2 + 2 = (p.1 + 1) + (p.2 + 1) by ring, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)
  tendsto_zero := by
    have hprod : Summable (fun p : ℕ × ℕ ↦
        (2 : ℝ)⁻¹ ^ (p.1 + 1) * ((2 : ℝ)⁻¹ ^ (p.2 + 1) * (A.seq p.2).measure.toReal)) :=
      Summable.mul_of_nonneg summable_half_pow_succ A.summable_half_weight
        (fun _ ↦ by positivity) (fun _ ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg)
    refine MeasureAlgebra.tendsto_tsum_zero_of_dominated hprod
      (fun n p ↦ by positivity) (fun n p ↦ ?_) (fun p ↦ ?_)
    · have hp2 : (A.seq p.2).measure < ⊤ := A.measure_lt_top p.2
      have hm : ((((T.toAut⁻¹ ^ (n : ℕ)) (A.seq p.1) ⊓ A.seq p.2).measure).toReal) ≤
          (A.seq p.2).measure.toReal :=
        ENNReal.toReal_mono hp2.ne (MeasureAlgebra.measure_mono inf_le_right)
      rw [abs_of_nonneg ENNReal.toReal_nonneg,
        show p.1 + p.2 + 2 = (p.1 + 1) + (p.2 + 1) by ring, pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)
    · have ht := T.isInfiniteMixing (A.seq p.1) (A.seq p.2)
        (A.measure_lt_top p.1) (A.measure_lt_top p.2)
      have hsub : Tendsto (fun n : ℕ+ ↦ (n : ℕ)) atTop atTop :=
        tendsto_atTop_atTop.mpr fun N ↦ ⟨⟨max N 1, lt_of_lt_of_le Nat.one_pos (le_max_right N 1)⟩,
          fun n hn ↦ (le_max_left N 1).trans hn⟩
      have ht' := ht.comp hsub
      simpa only [Function.comp_def, abs_of_nonneg ENNReal.toReal_nonneg, mul_zero] using
        tendsto_const_nhds.mul ht'

/-- Separability of `AlpernTikhonovAut A` for any $\sigma$-finite measure `μ`. -/
instance instSeparableSpace [SigmaFinite μ] : SeparableSpace (AlpernTikhonovAut A) := by
  let _ : SeparableSpace C0DoubleSeq := separableSpace_c0DoubleSeq
  have _ : SecondCountableTopology (HalmosAut A) :=
    UniformSpace.secondCountable_of_separable (HalmosAut A)
  have _ : SecondCountableTopology C0DoubleSeq :=
    UniformSpace.secondCountable_of_separable C0DoubleSeq
  let toC0 : AlpernTikhonovAut A → C0DoubleSeq := toC0DoubleSeq A
  have hdist_c0 : ∀ T S : AlpernTikhonovAut A,
      dist (toC0 T) (toC0 S) = ⨆ n : ℕ+, weakDist A (T.toAut ^ (n : ℕ)) (S.toAut ^ (n : ℕ)) := by
    intro T S
    refine congrArg (fun f : ℕ+ → ℝ ↦ ⨆ n : ℕ+, f n) (funext fun n ↦ ?_)
    simp only [c0RowNorm, c0Sub, toC0, toC0DoubleSeq, weakDist_def, inv_pow]
  let embed : AlpernTikhonovAut A → HalmosAut A × C0DoubleSeq := fun T ↦ (⟨T.toAut⟩, toC0 T)
  have hle1 : ∀ T S : AlpernTikhonovAut A, dist (embed T) (embed S) ≤ dist T S := by
    intro T S
    rw [Prod.dist_eq, HalmosAut.dist_eq, hdist_c0, dist_eq, alpernTikhonovDist_def]
    exact max_le (admissibleHalmosDist_le_alpernTikhonovDist A T.toAut S.toAut)
      (ciSup_le fun n ↦ weakDist_pow_le_alpernTikhonovDist A T.toAut S.toAut n)
  have hle2 : ∀ T S : AlpernTikhonovAut A, dist T S ≤ 2 * dist (embed T) (embed S) := by
    intro T S
    rw [Prod.dist_eq, HalmosAut.dist_eq, hdist_c0, dist_eq, alpernTikhonovDist_def]
    linarith [le_max_left (admissibleHalmosDist A T.toAut S.toAut)
      (⨆ n : ℕ+, weakDist A (T.toAut ^ (n : ℕ)) (S.toAut ^ (n : ℕ))),
      le_max_right (admissibleHalmosDist A T.toAut S.toAut)
      (⨆ n : ℕ+, weakDist A (T.toAut ^ (n : ℕ)) (S.toAut ^ (n : ℕ)))]
  have hind : IsInducing embed := by
    refine isInducing_iff_nhds.mpr fun T₀ ↦ le_antisymm ?_ ?_
    · refine (Metric.continuous_iff.mpr fun T ε hε ↦ ⟨ε, hε, fun S hS ↦
        (hle1 S T).trans_lt hS⟩).continuousAt.le_comap
    · rw [← Filter.tendsto_id', Metric.tendsto_nhds]
      intro ε hε
      have hc : Tendsto (fun p : HalmosAut A × C0DoubleSeq ↦ dist p (embed T₀))
          (𝓝 (embed T₀)) (𝓝 0) := by
        have hcont : ContinuousAt (fun p : HalmosAut A × C0DoubleSeq ↦ dist p (embed T₀))
            (embed T₀) :=
          (continuous_id.dist continuous_const).continuousAt
        simpa only [dist_self] using hcont.tendsto
      have hc' := (Metric.tendsto_nhds.mp
        (hc.comp (tendsto_comap : Tendsto embed (comap embed (𝓝 (embed T₀))) (𝓝 (embed T₀)))))
        (ε / 2) (half_pos hε)
      filter_upwards [hc'] with T hT
      have hT' : dist (embed T) (embed T₀) < ε / 2 := by
        simpa only [Function.comp_def, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hT
      have hT_lt : dist T T₀ < ε := by linarith [hle2 T T₀]
      exact hT_lt
  have _ : SecondCountableTopology (AlpernTikhonovAut A) := hind.secondCountableTopology
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- Polish space structure on `AlpernTikhonovAut A` for any $\sigma$-finite measure `μ`. -/
instance instPolishSpace [SigmaFinite μ] : PolishSpace (AlpernTikhonovAut A) :=
  inferInstance

/-- Baire space structure on `AlpernTikhonovAut A` for any $\sigma$-finite measure `μ`. -/
instance instBaireSpace [SigmaFinite μ] : BaireSpace (AlpernTikhonovAut A) :=
  inferInstance

end AlpernTikhonovAut

end MeasureAlgebraAut

end MeasureTheory

/-! ### Mod-0 Isomorphism Transfer and Concrete `(ℝ, volume)` Witnesses -/

namespace TauCeti.Mod0MeasureIso

open _root_.MeasureTheory

private noncomputable def measureAlgebraOrderIsoAux {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (f : Y → X) (hfm : Measurable f) (hfmap : Measure.map f ν = μ)
    (a : MeasureAlgebra μ) : MeasureAlgebra ν :=
  Quotient.lift
    (fun s : {A : Set X // MeasurableSet A} ↦ MeasureAlgebra.mk ν (f ⁻¹' s.1) (hfm s.2))
    (fun s₁ s₂ h ↦ by
      have h' : MeasureAlgebra.mk μ s₁.1 s₁.2 = MeasureAlgebra.mk μ s₂.1 s₂.2 :=
        Quotient.sound h
      rw [MeasureAlgebra.mk_eq_mk_iff] at h' ⊢
      have hset : (f ⁻¹' s₁.1) ∆ (f ⁻¹' s₂.1) = f ⁻¹' (s₁.1 ∆ s₂.1) := by
        ext y; simp only [Set.mem_symmDiff, Set.mem_preimage]
      rw [hset, ← Measure.map_apply hfm (s₁.2.symmDiff s₂.2), hfmap]
      exact h')
    a

private lemma measureAlgebraOrderIsoAux_mk {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (f : Y → X) (hfm : Measurable f) (hfmap : Measure.map f ν = μ)
    (A : Set X) (hA : MeasurableSet A) :
    measureAlgebraOrderIsoAux f hfm hfmap (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk ν (f ⁻¹' A) (hfm hA) :=
  rfl

/-- Order isomorphism `MeasureAlgebra μ ≃o MeasureAlgebra ν` induced by a mod-0 measure
isomorphism `e : Mod0MeasureIso X Y μ ν`. -/
noncomputable def measureAlgebraOrderIso {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : Mod0MeasureIso X Y μ ν) :
    MeasureAlgebra μ ≃o MeasureAlgebra ν where
  toFun a := Quotient.lift
    (fun s : {A : Set X // MeasurableSet A} ↦ MeasureAlgebra.mk ν (e.invFun ⁻¹' s.1)
      (e.measurable_invFun s.2))
    (fun s₁ s₂ h ↦ by
      have h' : MeasureAlgebra.mk μ s₁.1 s₁.2 = MeasureAlgebra.mk μ s₂.1 s₂.2 :=
        Quotient.sound h
      rw [MeasureAlgebra.mk_eq_mk_iff] at h' ⊢
      have hset : (e.invFun ⁻¹' s₁.1) ∆ (e.invFun ⁻¹' s₂.1) = e.invFun ⁻¹' (s₁.1 ∆ s₂.1) := by
        ext y; simp only [Set.mem_symmDiff, Set.mem_preimage]
      rw [hset, ← Measure.map_apply e.measurable_invFun (s₁.2.symmDiff s₂.2), e.map_invFun]
      exact h') a
  invFun b := Quotient.lift
    (fun t : {B : Set Y // MeasurableSet B} ↦ MeasureAlgebra.mk μ (e.toFun ⁻¹' t.1)
      (e.measurable_toFun t.2))
    (fun t₁ t₂ h ↦ by
      have h' : MeasureAlgebra.mk ν t₁.1 t₁.2 = MeasureAlgebra.mk ν t₂.1 t₂.2 :=
        Quotient.sound h
      rw [MeasureAlgebra.mk_eq_mk_iff] at h' ⊢
      have hset : (e.toFun ⁻¹' t₁.1) ∆ (e.toFun ⁻¹' t₂.1) = e.toFun ⁻¹' (t₁.1 ∆ t₂.1) := by
        ext x; simp only [Set.mem_symmDiff, Set.mem_preimage]
      rw [hset, ← Measure.map_apply e.measurable_toFun (t₁.2.symmDiff t₂.2), e.map_toFun]
      exact h') b
  left_inv a := by
    induction a using MeasureAlgebra.ind with | _ A hA =>
    change MeasureAlgebra.mk μ (e.toFun ⁻¹' (e.invFun ⁻¹' A)) _ = MeasureAlgebra.mk μ A hA
    rw [MeasureAlgebra.mk_eq_mk_iff]
    refine measure_mono_null (fun x hx ↦ ?_) e.left_inv_ae
    simp only [Set.mem_symmDiff, Set.mem_preimage] at hx
    intro hfix
    change e.invFun (e.toFun x) = x at hfix
    rw [hfix] at hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
  right_inv b := by
    induction b using MeasureAlgebra.ind with | _ B hB =>
    change MeasureAlgebra.mk ν (e.invFun ⁻¹' (e.toFun ⁻¹' B)) _ = MeasureAlgebra.mk ν B hB
    rw [MeasureAlgebra.mk_eq_mk_iff]
    refine measure_mono_null (fun y hy ↦ ?_) e.right_inv_ae
    simp only [Set.mem_symmDiff, Set.mem_preimage] at hy
    intro hfix
    change e.toFun (e.invFun y) = y at hfix
    rw [hfix] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
  map_rel_iff' {a₁ a₂} := by
    induction a₁ using MeasureAlgebra.ind with | _ A₁ hA₁ =>
    induction a₂ using MeasureAlgebra.ind with | _ A₂ hA₂ =>
    change MeasureAlgebra.mk ν (e.invFun ⁻¹' A₁) _ ≤ MeasureAlgebra.mk ν (e.invFun ⁻¹' A₂) _ ↔
      MeasureAlgebra.mk μ A₁ hA₁ ≤ MeasureAlgebra.mk μ A₂ hA₂
    rw [MeasureAlgebra.mk_le_mk_iff, MeasureAlgebra.mk_le_mk_iff]
    have hset : (e.invFun ⁻¹' A₁) \ (e.invFun ⁻¹' A₂) = e.invFun ⁻¹' (A₁ \ A₂) := rfl
    rw [hset, ← Measure.map_apply e.measurable_invFun (hA₁.diff hA₂), e.map_invFun]

/-- Definitional unfolding of `TauCeti.Mod0MeasureIso.measureAlgebraOrderIso`. -/
theorem measureAlgebraOrderIso_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : Mod0MeasureIso X Y μ ν)
    (A : Set X) (hA : MeasurableSet A) :
    e.measureAlgebraOrderIso (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk ν (e.invFun ⁻¹' A) (e.measurable_invFun hA) :=
  rfl

/-- Application of `e.measureAlgebraOrderIso` to a measurable set representative. -/
@[simp, grind =]
theorem measureAlgebraOrderIso_apply_mk {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : Mod0MeasureIso X Y μ ν)
    (A : Set X) (hA : MeasurableSet A) :
    e.measureAlgebraOrderIso (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk ν (e.invFun ⁻¹' A) (e.measurable_invFun hA) :=
  rfl

/-- Application of `e.measureAlgebraOrderIso.symm` to a measurable set representative. -/
@[simp, grind =]
theorem measureAlgebraOrderIso_symm_apply_mk {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : Mod0MeasureIso X Y μ ν)
    (B : Set Y) (hB : MeasurableSet B) :
    e.measureAlgebraOrderIso.symm (MeasureAlgebra.mk ν B hB) =
      MeasureAlgebra.mk μ (e.toFun ⁻¹' B) (e.measurable_toFun hB) :=
  rfl

/-- `e.measureAlgebraOrderIso` preserves measure on `MeasureAlgebra`. -/
@[simp]
theorem measure_measureAlgebraOrderIso {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : Mod0MeasureIso X Y μ ν) (a : MeasureAlgebra μ) :
    (e.measureAlgebraOrderIso a).measure = a.measure := by
  induction a using MeasureAlgebra.ind with | _ A hA =>
  rw [measureAlgebraOrderIso_apply_mk, MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk,
    ← Measure.map_apply e.measurable_invFun hA, e.map_invFun]

/-- `e.measureAlgebraOrderIso.symm` preserves measure on `MeasureAlgebra`. -/
@[simp]
theorem measure_measureAlgebraOrderIso_symm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : Mod0MeasureIso X Y μ ν) (b : MeasureAlgebra ν) :
    (e.measureAlgebraOrderIso.symm b).measure = b.measure := by
  induction b using MeasureAlgebra.ind with | _ B hB =>
  rw [measureAlgebraOrderIso_symm_apply_mk, MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk,
    ← Measure.map_apply e.measurable_toFun hB, e.map_toFun]

/-- Group isomorphism `MeasureAlgebraAut μ ≃* MeasureAlgebraAut ν` induced by a mod-0 measure
isomorphism `e : Mod0MeasureIso X Y μ ν`. -/
noncomputable def measureAlgebraAutEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : Mod0MeasureIso X Y μ ν) :
    MeasureAlgebraAut μ ≃* MeasureAlgebraAut ν where
  toFun Φ :=
    { toOrderIso := e.measureAlgebraOrderIso.symm.trans
        (Φ.toOrderIso.trans e.measureAlgebraOrderIso)
      measure_map := fun b ↦ by
        change (e.measureAlgebraOrderIso (Φ (e.measureAlgebraOrderIso.symm b))).measure = b.measure
        rw [measure_measureAlgebraOrderIso, Φ.measure_apply, measure_measureAlgebraOrderIso_symm] }
  invFun Ψ :=
    { toOrderIso := e.measureAlgebraOrderIso.trans
        (Ψ.toOrderIso.trans e.measureAlgebraOrderIso.symm)
      measure_map := fun a ↦ by
        change (e.measureAlgebraOrderIso.symm (Ψ (e.measureAlgebraOrderIso a))).measure = a.measure
        rw [measure_measureAlgebraOrderIso_symm, Ψ.measure_apply, measure_measureAlgebraOrderIso] }
  left_inv Φ := by
    ext a
    change e.measureAlgebraOrderIso.symm (e.measureAlgebraOrderIso
      (Φ (e.measureAlgebraOrderIso.symm (e.measureAlgebraOrderIso a)))) = Φ a
    simp
  right_inv Ψ := by
    ext b
    change e.measureAlgebraOrderIso (e.measureAlgebraOrderIso.symm
      (Ψ (e.measureAlgebraOrderIso (e.measureAlgebraOrderIso.symm b)))) = Ψ b
    simp
  map_mul' Φ₁ Φ₂ := by
    ext b
    change e.measureAlgebraOrderIso ((Φ₁ * Φ₂) (e.measureAlgebraOrderIso.symm b)) =
      e.measureAlgebraOrderIso (Φ₂ (e.measureAlgebraOrderIso.symm
        (e.measureAlgebraOrderIso (Φ₁ (e.measureAlgebraOrderIso.symm b)))))
    simp [MeasureAlgebraAut.mul_apply]

/-- Definitional unfolding of `TauCeti.Mod0MeasureIso.measureAlgebraAutEquiv`. -/
theorem measureAlgebraAutEquiv_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : Mod0MeasureIso X Y μ ν)
    (Φ : MeasureAlgebraAut μ) (b : MeasureAlgebra ν) :
    e.measureAlgebraAutEquiv Φ b =
      e.measureAlgebraOrderIso (Φ (e.measureAlgebraOrderIso.symm b)) :=
  rfl

/-- Application of `e.measureAlgebraAutEquiv` on elements of `MeasureAlgebra ν`. -/
@[simp, grind =]
theorem measureAlgebraAutEquiv_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : Mod0MeasureIso X Y μ ν)
    (Φ : MeasureAlgebraAut μ) (b : MeasureAlgebra ν) :
    e.measureAlgebraAutEquiv Φ b =
      e.measureAlgebraOrderIso (Φ (e.measureAlgebraOrderIso.symm b)) :=
  rfl

/-- Application of `e.measureAlgebraAutEquiv.symm` on elements of `MeasureAlgebra μ`. -/
@[simp, grind =]
theorem measureAlgebraAutEquiv_symm_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : Mod0MeasureIso X Y μ ν)
    (Ψ : MeasureAlgebraAut ν) (a : MeasureAlgebra μ) :
    e.measureAlgebraAutEquiv.symm Ψ a =
      e.measureAlgebraOrderIso.symm (Ψ (e.measureAlgebraOrderIso a)) :=
  rfl

/-- Transfer of `IsInfiniteMixing` across `TauCeti.Mod0MeasureIso.measureAlgebraAutEquiv`. -/
@[simp]
theorem isInfiniteMixing_measureAlgebraAutEquiv_iff {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (e : Mod0MeasureIso X Y μ ν) (Φ : MeasureAlgebraAut μ) :
    MeasureAlgebraAut.IsInfiniteMixing (e.measureAlgebraAutEquiv Φ) ↔
      MeasureAlgebraAut.IsInfiniteMixing Φ := by
  have hpow : ∀ (n : ℕ) (b : MeasureAlgebra ν),
      (((e.measureAlgebraAutEquiv Φ)⁻¹ ^ n) b) =
        e.measureAlgebraOrderIso ((Φ⁻¹ ^ n) (e.measureAlgebraOrderIso.symm b)) := by
    intro n
    induction n with
    | zero => intro b; simp
    | succ n ih =>
      intro b
      rw [pow_succ', MeasureAlgebraAut.mul_apply, ← map_inv, measureAlgebraAutEquiv_apply]
      simpa only [map_inv] using by
        rw [ih (e.measureAlgebraOrderIso (Φ⁻¹ (e.measureAlgebraOrderIso.symm b))),
          OrderIso.symm_apply_apply, pow_succ', MeasureAlgebraAut.mul_apply]
  have heq : ∀ (b₁ b₂ : MeasureAlgebra ν) (n : ℕ),
      ((((e.measureAlgebraAutEquiv Φ)⁻¹ ^ n) b₁ ⊓ b₂).measure).toReal =
        (((Φ⁻¹ ^ n) (e.measureAlgebraOrderIso.symm b₁) ⊓
          e.measureAlgebraOrderIso.symm b₂).measure).toReal := fun b₁ b₂ n ↦ by
    rw [hpow n b₁]
    conv_lhs =>
      rw [← OrderIso.apply_symm_apply e.measureAlgebraOrderIso b₂,
        ← OrderIso.map_inf e.measureAlgebraOrderIso, measure_measureAlgebraOrderIso]
  constructor
  · intro h a₁ a₂ ha₁ ha₂
    have h1 := h (e.measureAlgebraOrderIso a₁) (e.measureAlgebraOrderIso a₂)
      (by simpa using ha₁) (by simpa using ha₂)
    simpa only [heq, OrderIso.symm_apply_apply] using h1
  · intro h b₁ b₂ hb₁ hb₂
    simp_rw [heq b₁ b₂]
    exact h (e.measureAlgebraOrderIso.symm b₁) (e.measureAlgebraOrderIso.symm b₂)
      (by simpa using hb₁) (by simpa using hb₂)

end TauCeti.Mod0MeasureIso

namespace MeasureTheory

open scoped ENNReal

/-- Unit translation `x ↦ x + 1` on `(ℝ, volume)` as a `MeasureAlgebraAut volume`. -/
noncomputable def realShiftAut : MeasureAlgebraAut (volume : Measure ℝ) :=
  MeasureAlgebraAut.ofMeasurePreserving (fun x : ℝ ↦ x + 1) (fun x : ℝ ↦ x - 1)
    (measurePreserving_add_right volume 1) (measurePreserving_sub_right volume 1)
    (EventuallyEq.of_eq (funext fun x ↦ add_sub_cancel_right x 1))
    (EventuallyEq.of_eq (funext fun x ↦ sub_add_cancel x 1))

private lemma realShiftAut_inv_pow_mk (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    (realShiftAut⁻¹ ^ n) (MeasureAlgebra.mk volume A hA) =
      MeasureAlgebra.mk volume ((fun x : ℝ ↦ x - (n : ℝ)) ⁻¹' A)
        ((measurable_id.sub_const (n : ℝ)) hA) := by
  induction n generalizing A hA with
  | zero =>
    simp only [pow_zero, MeasureAlgebraAut.one_apply, Nat.cast_zero, sub_zero]
    rfl
  | succ n ih =>
    have hinv_apply : ∀ (B : Set ℝ) (hB : MeasurableSet B),
        realShiftAut⁻¹ (MeasureAlgebra.mk volume B hB) =
          MeasureAlgebra.mk volume ((fun x : ℝ ↦ x - 1) ⁻¹' B)
            ((measurable_id.sub_const (1 : ℝ)) hB) := fun B hB ↦ by
      rw [realShiftAut, MeasureAlgebraAut.ofMeasurePreserving_symm_apply]
    rw [pow_succ', MeasureAlgebraAut.mul_apply, hinv_apply A hA, ih]
    congr 1
    ext x
    simp only [Set.mem_preimage, Nat.cast_succ]
    ring_nf

/-- Unit translation `x ↦ x + 1` on `(ℝ, volume)` is infinite mixing. -/
theorem isInfiniteMixing_realShiftAut :
    MeasureAlgebraAut.IsInfiniteMixing realShiftAut := by
  intro a b ha hb
  induction a using MeasureAlgebra.ind with | _ A hA =>
  induction b using MeasureAlgebra.ind with | _ B hB =>
  rw [MeasureAlgebra.measure_mk] at ha hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  let I : ℕ → Set ℝ := fun M ↦ Set.Icc (-(M : ℝ)) (M : ℝ)
  have hIm : ∀ M : ℕ, MeasurableSet (I M) := fun _ ↦ measurableSet_Icc
  have hI_union : ⋃ M : ℕ, I M = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true, I]
    obtain ⟨M, hM⟩ := exists_nat_ge |x|
    exact ⟨M, neg_le_of_abs_le hM, le_of_abs_le hM⟩
  have hI_mono : Monotone I := fun M N hMN x ⟨h1, h2⟩ ↦ by
    have hcast : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
    exact ⟨by linarith, by linarith⟩
  have tend_diff : ∀ {E : Set ℝ}, MeasurableSet E → volume E < ⊤ →
      Tendsto (fun M : ℕ ↦ (volume (E \ I M)).toReal) atTop (𝓝 0) := by
    intro E hE hEfin
    have hE_eq : E = ⋃ M : ℕ, E ∩ I M := by
      rw [← Set.inter_iUnion, hI_union, Set.inter_univ]
    have ht : Tendsto (fun M ↦ volume (E ∩ I M)) atTop (𝓝 (volume E)) := by
      have h0 := tendsto_measure_iUnion_atTop (μ := (volume : Measure ℝ))
        (monotone_const.inter hI_mono : Monotone fun M ↦ E ∩ I M)
      simpa only [Function.comp_def, ← hE_eq] using h0
    have ht_real : Tendsto (fun M ↦ (volume (E ∩ I M)).toReal) atTop (𝓝 (volume E).toReal) :=
      (ENNReal.continuousAt_toReal hEfin.ne).tendsto.comp ht
    have heq : (fun M : ℕ ↦ (volume (E \ I M)).toReal) =
        fun M : ℕ ↦ (volume E).toReal - (volume (E ∩ I M)).toReal := by
      ext M
      have hset : E \ I M = E \ (E ∩ I M) := by
        ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
      have hfin_M : volume (E ∩ I M) ≠ ⊤ :=
        ((measure_mono Set.inter_subset_left).trans_lt hEfin).ne
      rw [hset, measure_sdiff Set.inter_subset_left (hE.inter (hIm M)).nullMeasurableSet hfin_M,
        ENNReal.toReal_sub_of_le (measure_mono Set.inter_subset_left) hEfin.ne]
    rw [heq]
    simpa only [sub_self] using (tendsto_const_nhds (x := (volume E).toReal)).sub ht_real
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (tend_diff hA ha) (ε / 2) (half_pos hε))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (tend_diff hB hb) (ε / 2) (half_pos hε))
  let M : ℕ := max M₁ M₂
  have hA_tail : (volume (A \ I M)).toReal < ε / 2 := by
    have hd := hM₁ M (le_max_left M₁ M₂)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hd
  have hB_tail : (volume (B \ I M)).toReal < ε / 2 := by
    have hd := hM₂ M (le_max_right M₁ M₂)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hd
  refine eventually_atTop.mpr ⟨2 * M + 1, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg, realShiftAut_inv_pow_mk,
    ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk]
  let S_n : ℝ → ℝ := fun x ↦ x - (n : ℝ)
  have hSn_mp : MeasurePreserving S_n volume volume := measurePreserving_sub_right volume (n : ℝ)
  have hdisj : (S_n ⁻¹' (A ∩ I M)) ∩ (B ∩ I M) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, S_n, I]
    rintro ⟨⟨_, hx1, _⟩, ⟨_, _, hx2⟩⟩
    have hn_real : (2 * M + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsub : (S_n ⁻¹' A) ∩ B ⊆ (S_n ⁻¹' (A \ I M)) ∪ (B \ I M) := by
    intro x ⟨hxA, hxB⟩
    by_cases hxBM : x ∈ I M
    · by_cases hxAM : S_n x ∈ I M
      · have hmem : x ∈ (S_n ⁻¹' (A ∩ I M)) ∩ (B ∩ I M) := ⟨⟨hxA, hxAM⟩, ⟨hxB, hxBM⟩⟩
        rw [hdisj] at hmem
        exact hmem.elim
      · exact Or.inl ⟨hxA, hxAM⟩
    · exact Or.inr ⟨hxB, hxBM⟩
  have hm_le : volume ((S_n ⁻¹' A) ∩ B) ≤ volume (A \ I M) + volume (B \ I M) := by
    calc volume ((S_n ⁻¹' A) ∩ B)
        ≤ volume ((S_n ⁻¹' (A \ I M)) ∪ (B \ I M)) := measure_mono hsub
      _ ≤ volume (S_n ⁻¹' (A \ I M)) + volume (B \ I M) := measure_union_le _ _
      _ = volume (A \ I M) + volume (B \ I M) := by
          rw [hSn_mp.measure_preimage (hA.diff (hIm M)).nullMeasurableSet]
  have hfinA : volume (A \ I M) ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt ha).ne
  have hfinB : volume (B \ I M) ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt hb).ne
  have hreal_le : (volume ((S_n ⁻¹' A) ∩ B)).toReal ≤
      (volume (A \ I M)).toReal + (volume (B \ I M)).toReal := by
    rw [← ENNReal.toReal_add hfinA hfinB]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinA, hfinB⟩) hm_le
  linarith

/-- The identity automorphism `1 : MeasureAlgebraAut (volume : Measure ℝ)` is not infinite mixing,
as witnessed by the unit interval `[0, 1]`. -/
theorem not_isInfiniteMixing_one_volume :
    ¬ MeasureAlgebraAut.IsInfiniteMixing (1 : MeasureAlgebraAut (volume : Measure ℝ)) := by
  intro h1
  let a : MeasureAlgebra (volume : Measure ℝ) :=
    MeasureAlgebra.mk volume (Set.Icc (0 : ℝ) 1) measurableSet_Icc
  have ha : a.measure < ⊤ := by
    rw [MeasureAlgebra.measure_mk, Real.volume_Icc]
    norm_num
  have htend : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    have h := h1 a a ha ha
    have hmeas : a.measure.toReal = 1 := by
      rw [MeasureAlgebra.measure_mk, Real.volume_Icc]
      norm_num
    simpa only [inv_one, one_pow, MeasureAlgebraAut.one_apply, inf_idem, hmeas] using h
  have h01 : (1 : ℝ) = 0 := tendsto_const_nhds_iff.mp htend
  norm_num at h01

/-- Concrete separation witness on `(ℝ, volume)` showing that `MeasureAlgebraAut.IsInfiniteMixing`
is neither empty nor universal. -/
theorem exists_isInfiniteMixing_and_not_isInfiniteMixing_real :
    ∃ Φ Ψ : MeasureAlgebraAut (volume : Measure ℝ),
      MeasureAlgebraAut.IsInfiniteMixing Φ ∧ ¬ MeasureAlgebraAut.IsInfiniteMixing Ψ :=
  ⟨realShiftAut, 1, isInfiniteMixing_realShiftAut, not_isInfiniteMixing_one_volume⟩

end MeasureTheory
