module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Multigraphon.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Basic
public import TauCeti.Combinatorics.SimpleGraph.Sum

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.OfMatrixGrid
import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Complete
import TauCeti.Combinatorics.DenseGraphLimits.Graphon.CutNormLimit
import TauCeti.Combinatorics.DenseGraphLimits.Graphon.OfMatrix
import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Average
import TauCeti.Data.ENNReal.Weights
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.MeasureTheory.Measure.Coupling.Shift
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.OptimalTransport.Chain
import TauCeti.Probability.UniformSampling

/-!
# Multigraphon Compactness and Edge-Colored Homomorphism Densities

This module establishes completeness, total boundedness, and Prokhorov compactness of
`MultigraphonSpaceI S`, together with the analytic and combinatorial theory of edge-colored
simple-graph homomorphism densities `multiplexHomDensity` on `S`-indexed multigraphons.

Probability-graphon kernels, Boolean Möbius inversion, random multiplex sampling, separation, and
random multiplex convergence in probability are developed in
`PaperLib.Combinatorics.ExtremalGraphTheory.Multigraphon.Convergence`.

## Main declarations

1. **Compactness of `PaperLib.DenseGraphLimits.MultigraphonSpaceI`**:
   - Simultaneous path-space realignment
     (`PaperLib.DenseGraphLimits.exists_isProbabilityMeasure_sum_cutNorm_comap_sub_lt`)
     and completeness of strict unit-interval multigraphons
     (`PaperLib.DenseGraphLimits.Multigraphon.instCompleteSpaceUnitInterval`).
   - Simultaneous finite-net total boundedness
     (`PaperLib.DenseGraphLimits.totallyBounded_multigraphonSpaceI`,
     `PaperLib.DenseGraphLimits.totallyBounded_multigraphonSpace`), compactness
     (`PaperLib.DenseGraphLimits.MultigraphonSpaceI.instCompactSpace`), and Prokhorov subsequence
     extraction (`PaperLib.DenseGraphLimits.exists_subseq_tendsto_probabilityMeasure_multigraphon`).
2. **Edge-colored homomorphism densities & counting lemma**:
   - `PaperLib.DenseGraphLimits.multiplexHomDensity` for a finite simple graph `H : SimpleGraph V`
     and edge-subset assignment `c : Sym2 V → {A : Finset S // A.Nonempty}`, free of decidability
     instances in its signature.
   - Normalization (`PaperLib.DenseGraphLimits.multiplexHomDensity_bot`), constant-multigraphon
     formula (`PaperLib.DenseGraphLimits.multiplexHomDensity_const`), measure-preserving pullback
     invariance (`PaperLib.DenseGraphLimits.multiplexHomDensity_comap`), vertex-relabeling
     invariance (`PaperLib.DenseGraphLimits.multiplexHomDensity_eq_of_equiv`), and
     multiplicativity under disjoint unions (`PaperLib.DenseGraphLimits.multiplexHomDensity_sum`).
   - Same-carrier and cross-carrier counting lemmas
     (`PaperLib.DenseGraphLimits.abs_multiplexHomDensity_sub_le_sum_edge_cutNorm`,
     `PaperLib.DenseGraphLimits.abs_multiplexHomDensity_sub_le_sum_cutNorm`,
     `PaperLib.DenseGraphLimits.abs_multiplexHomDensity_sub_le_multigraphonCutDist`) and
     Lipschitz descent to `MultigraphonSpace S Ω μ`
     (`PaperLib.DenseGraphLimits.multiplexHomDensityOnSpace`,
     `PaperLib.DenseGraphLimits.multiplexHomDensityBCF`).
   - Finite-multiplex homomorphism densities (`PaperLib.DenseGraphLimits.multiplexHomDensityFin`,
     `PaperLib.DenseGraphLimits.multiplexInjHomDensity`), exact compatibility with
     `finiteMultiplexMultigraphon`
     (`PaperLib.DenseGraphLimits.multiplexHomDensity_finiteMultiplexMultigraphon`), and the
     `C(|V|, 2) / |W|` collision bound
     (`PaperLib.DenseGraphLimits.abs_multiplexHomDensityFin_sub_multiplexInjHomDensity_le`).

## References

- R. Abraham, J.-F. Delmas, and J. Weibel, *Probability-graphons: Limits of large dense weighted
  graphs*, Innovations in Graph Theory 2 (2025), 25–117, `doi:10.5802/igt.7`.
- L. Lovász, *Large Networks and Graph Limits*, AMS Colloquium Publications 60 (2012),
  `doi:10.1090/coll/060`.
- C. Borgs, J. T. Chayes, L. Lovász, V. T. Sós, and K. Vesztergombi, *Convergent sequences of
  dense graphs I* (Adv. Math. 219, 2008, `doi:10.1016/j.aim.2008.07.008`) & *II* (Ann. Math.
  176, 2012, `doi:10.4007/annals.2012.176.1.2`).
-/

public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasureTheory ProbabilityTheory Set
open SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

namespace PaperLib.DenseGraphLimits

open TauCeti (IsCoupling le_of_sum_eq_of_forall_ne_le)
open TauCeti.DenseGraphLimits

/-! ### 1. Completeness, total boundedness, and compactness of `MultigraphonSpaceI S` -/

section Compactness

variable {S : Type*} [Fintype S]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Simultaneous realignment of a sequence of multigraphons on a single path space.**
If consecutive terms satisfy `multigraphonCutDist (W n) (W (n + 1)) < ε n` on a standard Borel
carrier `(Ω, μ)`, there is a probability measure `P` on `ℕ → Ω` with all coordinate projections
measure-preserving onto `μ` along which the summed cut norms of consecutive pulled-back layers
satisfy the same bound. -/
theorem exists_isProbabilityMeasure_sum_cutNorm_comap_sub_lt [StandardBorelSpace Ω]
    (W : ℕ → Multigraphon S Ω μ) {ε : ℕ → ℝ}
    (hW : ∀ n, multigraphonCutDist (W n) (W (n + 1)) < ε n) :
    ∃ (P : Measure (ℕ → Ω)) (_ : IsProbabilityMeasure P),
      (∀ n, MeasurePreserving (fun x : ℕ → Ω ↦ x n) P μ) ∧
      ∀ n, ∑ A : {A : Finset S // A.Nonempty},
        cutNorm P ((W n A).toSymmKernel.comap (fun x ↦ x n) (measurable_pi_apply n) P -
          (W (n + 1) A).toSymmKernel.comap (fun x ↦ x (n + 1))
            (measurable_pi_apply (n + 1)) P) < ε n := by
  choose π hπ hlt using fun n ↦ exists_isCoupling_sum_cutNorm_lt (W n) (W (n + 1)) (hW n)
  have : ∀ n, IsProbabilityMeasure (π n) := fun n ↦ (hπ n).isProbabilityMeasure
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  let P : Measure (ℕ → Ω) := TauCeti.Measure.chainMeasure (X := fun _ ↦ Ω) π
  have hmatch : ∀ n, (π n).snd = (π (n + 1)).fst := fun n ↦ by
    rw [(hπ n).snd_eq, (hπ (n + 1)).fst_eq]
  have hpair : ∀ n, MeasurePreserving (fun x : ℕ → Ω ↦ (x n, x (n + 1))) P (π n) := fun n ↦
    ⟨by fun_prop, TauCeti.Measure.map_adjacent_chainMeasure π n (fun k _ ↦ hmatch k)⟩
  refine ⟨P, inferInstance, fun n ↦ ⟨measurable_pi_apply n, ?_⟩, fun n ↦ ?_⟩
  · rw [TauCeti.Measure.map_eval_chainMeasure π n (fun k _ ↦ hmatch k), (hπ n).fst_eq]
  · have heq : ∀ A : {A : Finset S // A.Nonempty},
        cutNorm P ((W n A).toSymmKernel.comap (fun x ↦ x n) (measurable_pi_apply n) P -
          (W (n + 1) A).toSymmKernel.comap (fun x ↦ x (n + 1)) (measurable_pi_apply (n + 1)) P) =
        @cutNorm _ _ (π n) (hπ n).isFiniteMeasure (overlayDiff (W n A) (W (n + 1) A) (π n)) :=
      fun A ↦ (cutNorm_overlayDiff_map_prodMk (W n A) (W (n + 1) A) _ _ (hpair n)).symm
    simp_rw [heq]
    exact hlt n

private theorem cutNorm_sub_le_of_cutNorm_sub_succ_lt' {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] (K : ℕ → SymmKernel α ν)
    (hK : ∀ n, cutNorm ν (K n - K (n + 1)) < (1 / 2) ^ n) (n k : ℕ) :
    cutNorm ν (K n - K (n + k)) ≤ 2 * (1 / 2) ^ n := by
  suffices h : cutNorm ν (K n - K (n + k)) ≤ 2 * (1 / 2) ^ n - 2 * (1 / 2) ^ (n + k) by
    have : (0 : ℝ) ≤ 2 * (1 / 2) ^ (n + k) := by positivity
    linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := cutNorm_sub_le_cutNorm_sub_add_cutNorm_sub ν (K n) (K (n + k)) (K (n + k + 1))
    have hlast := hK (n + k)
    rw [← add_assoc]
    have hpow : (1 / 2 : ℝ) ^ (n + k + 1) = (1 / 2) ^ (n + k) / 2 := by
      rw [pow_succ]; ring
    rw [hpow]
    linarith

/-- **Completeness of unit-interval multigraphons.** Every Cauchy sequence of strict
`S`-indexed multigraphons on `(I, volume)` converges in joint cut distance to a strict
unit-interval multigraphon. -/
instance Multigraphon.instCompleteSpaceUnitInterval :
    CompleteSpace (Multigraphon S I (volume : Measure I)) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n ↦ (1 / 2 : ℝ) ^ n)
    (fun n ↦ by positivity) fun u hu ↦ ?_
  have hstep : ∀ n, multigraphonCutDist (u n) (u (n + 1)) < (1 / 2) ^ n := fun n ↦ by
    simpa [Multigraphon.dist_eq_multigraphonCutDist] using hu n n (n + 1) le_rfl n.le_succ
  obtain ⟨P, _, hP, hPlt⟩ := exists_isProbabilityMeasure_sum_cutNorm_comap_sub_lt u hstep
  let V : ℕ → Multigraphon S (ℕ → I) P :=
    fun n ↦ (u n).comap (fun x ↦ x n) (measurable_pi_apply n) P
  have hVlt : ∀ (A : {A : Finset S // A.Nonempty}) (n : ℕ),
      cutNorm P ((V n A).toSymmKernel - (V (n + 1) A).toSymmKernel) < (1 / 2) ^ n := by
    intro A n
    have hle : cutNorm P ((V n A).toSymmKernel - (V (n + 1) A).toSymmKernel) ≤
        ∑ B : {A : Finset S // A.Nonempty},
          cutNorm P ((u n B).toSymmKernel.comap (fun x ↦ x n) (measurable_pi_apply n) P -
            (u (n + 1) B).toSymmKernel.comap (fun x ↦ x (n + 1))
              (measurable_pi_apply (n + 1)) P) := by
      have hsingle := Finset.single_le_sum
        (f := fun B : {A : Finset S // A.Nonempty} ↦
          cutNorm P ((u n B).toSymmKernel.comap (fun x ↦ x n) (measurable_pi_apply n) P -
            (u (n + 1) B).toSymmKernel.comap (fun x ↦ x (n + 1))
              (measurable_pi_apply (n + 1)) P))
        (fun _ _ ↦ cutNorm_nonneg P _) (Finset.mem_univ A)
      simpa only [V, Multigraphon.comap_apply, Graphon.toSymmKernel_comap] using hsingle
    exact hle.trans_lt (hPlt n)
  have hcauchy : ∀ (A : {A : Finset S // A.Nonempty}), ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      cutNorm P ((V m A).toSymmKernel - (V n A).toSymmKernel) < ε := by
    intro A ε hε
    obtain ⟨N, hN⟩ :=
      exists_pow_lt_of_lt_one (by positivity : 0 < ε / 4) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hbound := cutNorm_sub_le_of_cutNorm_sub_succ_lt' (fun n ↦ (V n A).toSymmKernel) (hVlt A) N
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
    calc
      cutNorm P ((V (N + k) A).toSymmKernel - (V (N + l) A).toSymmKernel)
          ≤ cutNorm P ((V (N + k) A).toSymmKernel - (V N A).toSymmKernel) +
              cutNorm P ((V N A).toSymmKernel - (V (N + l) A).toSymmKernel) :=
            cutNorm_sub_le_cutNorm_sub_add_cutNorm_sub P _ _ _
      _ ≤ 2 * (1 / 2) ^ N + 2 * (1 / 2) ^ N := by
            rw [cutNorm_sub_rev]
            exact add_le_add (hbound k) (hbound l)
      _ < ε := by linarith
  choose U_layer hU_layer using fun A ↦
    exists_graphon_tendsto_cutNorm_of_cauchy_cutNorm (fun n ↦ V n A) (hcauchy A)
  let U : Multigraphon S (ℕ → I) P := ⟨U_layer⟩
  obtain ⟨X, hX⟩ := exists_multigraphon_unitInterval_cutDist_eq_zero U
  have hsum_tendsto : Tendsto (fun n ↦ ∑ A : {A : Finset S // A.Nonempty},
      cutNorm P ((V n A).toSymmKernel - (U A).toSymmKernel)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ∑ A : {A : Finset S // A.Nonempty},
        cutNorm P ((V n A).toSymmKernel - (U_layer A).toSymmKernel)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun A _ ↦ hU_layer A
    simpa only [U, Multigraphon.coe_mk] using h0
  refine ⟨X, tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hsum_tendsto⟩
  have huV : multigraphonCutDist (u n) (V n) = 0 := by
    rw [multigraphonCutDist_comap_right (u n) (u n) (hP n), multigraphonCutDist_self]
  calc
    dist (u n) X = multigraphonCutDist (u n) X := Multigraphon.dist_eq_multigraphonCutDist _ _
    _ ≤ multigraphonCutDist (u n) (V n) + multigraphonCutDist (V n) X :=
          multigraphonCutDist_triangle _ _ _
    _ ≤ multigraphonCutDist (u n) (V n) +
          (multigraphonCutDist (V n) U + multigraphonCutDist U X) :=
          add_le_add le_rfl (multigraphonCutDist_triangle _ _ _)
    _ ≤ ∑ A : {A : Finset S // A.Nonempty},
          cutNorm P ((V n A).toSymmKernel - (U A).toSymmKernel) := by
          rw [huV, hX, zero_add, add_zero]
          exact multigraphonCutDist_le_sum_cutNorm_sub _ _

private theorem exists_ofMatrix_multigraphonCutDist_le (W : Multigraphon S Ω μ) {ε : ℝ}
    (hε : 0 < ε) {n : ℕ}
    (hn : 4 ^ (Fintype.card {A : Finset S // A.Nonempty} *
      Nat.ceil ((Fintype.card {A : Finset S // A.Nonempty} : ℝ) ^ 2 / ε ^ 2)) ≤ n) :
    ∃ (g : Ω → Fin n) (_ : Measurable g)
      (b : {A : Finset S // A.Nonempty} → Fin n → Fin n → Set.Icc (0 : ℝ) 1)
      (hb : ∀ A i j, b A i j = b A j i),
      multigraphonCutDist W (Multigraphon.ofMatrix (μ.map g) b hb) ≤ ε := by
  by_cases hM0 : Fintype.card {A : Finset S // A.Nonempty} = 0
  · have : IsEmpty {A : Finset S // A.Nonempty} := Fintype.card_eq_zero_iff.mp hM0
    have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
    refine ⟨fun _ ↦ ⟨0, hn_pos⟩, measurable_const, fun A ↦ IsEmpty.elim ‹_› A,
      fun A ↦ IsEmpty.elim ‹_› A, ?_⟩
    have h0 : multigraphonCutDist W
        (Multigraphon.ofMatrix (μ.map fun _ ↦ (⟨0, hn_pos⟩ : Fin n))
          (fun A ↦ IsEmpty.elim ‹_› A) (fun A ↦ IsEmpty.elim ‹_› A)) = 0 := by
      refine le_antisymm ?_ (multigraphonCutDist_nonneg _ _)
      have hle := multigraphonCutDist_le W
        (Multigraphon.ofMatrix (μ.map fun _ ↦ (⟨0, hn_pos⟩ : Fin n))
          (fun A ↦ IsEmpty.elim ‹_› A) (fun A ↦ IsEmpty.elim ‹_› A))
        (TauCeti.isCoupling_prod μ _)
      simpa using hle
    rw [h0]
    exact hε.le
  · have hM : (0 : ℝ) < Fintype.card {A : Finset S // A.Nonempty} :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
    have hε' : 0 < ε / Fintype.card {A : Finset S // A.Nonempty} := div_pos hε hM
    obtain ⟨P, hPm, hPcard, hPcut⟩ := exists_simul_weak_regularity μ W hε'
    have hceil : Nat.ceil (1 / (ε / Fintype.card {A : Finset S // A.Nonempty}) ^ 2) =
        Nat.ceil ((Fintype.card {A : Finset S // A.Nonempty} : ℝ) ^ 2 / ε ^ 2) := by
      congr 1; field_simp
    rw [hceil] at hPcard
    have hcard_le : Fintype.card P.parts ≤ n := by
      simpa [Fintype.card_coe] using hPcard.trans hn
    let e : P.parts ↪ Fin n :=
      (Fintype.equivFin P.parts).toEmbedding.trans (Fin.castLEEmb hcard_le)
    let _ : MeasurableSpace P.parts := ⊤
    have : MeasurableSingletonClass P.parts := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
    let g : Ω → Fin n := fun x ↦ e (P.indexedPartition.index x)
    have hg : Measurable g :=
      (measurable_of_countable e).comp (Finpartition.measurable_indexedPartition_index P hPm)
    have hfac : ∀ A x x' z z', g x = g z → g x' = g z' →
        stepGraphonAvg (μ := μ) P hPm (W A) x x' = stepGraphonAvg (μ := μ) P hPm (W A) z z' := by
      intro A x x' z z' hx hx'
      have hx0 : P.indexedPartition.index x = P.indexedPartition.index z := e.injective hx
      have hx'0 : P.indexedPartition.index x' = P.indexedPartition.index z' := e.injective hx'
      rw [stepGraphonAvg_apply P hPm (W A) (P.indexedPartition.mem_index x)
            (P.indexedPartition.mem_index x'),
          stepGraphonAvg_apply P hPm (W A) (P.indexedPartition.mem_index z)
            (P.indexedPartition.mem_index z'), hx0, hx'0]
    choose b hb hU using fun A ↦
      exists_ofMatrix_eq_comap_of_factorsThrough (ν := μ.map g)
        (stepGraphonAvg (μ := μ) P hPm (W A)) hg (hfac A)
    refine ⟨g, hg, b, hb, ?_⟩
    have hmp : MeasurePreserving g μ (μ.map g) := ⟨hg, rfl⟩
    let U : Multigraphon S Ω μ := ⟨fun A ↦ stepGraphonAvg (μ := μ) P hPm (W A)⟩
    have hUeq : U = (Multigraphon.ofMatrix (μ.map g) b hb).comap g hg μ := by
      refine Multigraphon.ext_apply fun A x y ↦ ?_
      simp only [U, Multigraphon.coe_mk, Multigraphon.comap_apply, Multigraphon.ofMatrix_apply]
      rw [hU A]
    calc
      multigraphonCutDist W (Multigraphon.ofMatrix (μ.map g) b hb)
          = multigraphonCutDist W ((Multigraphon.ofMatrix (μ.map g) b hb).comap g hg μ) :=
            (multigraphonCutDist_comap_right W _ hmp).symm
      _ = multigraphonCutDist W U := by rw [← hUeq]
      _ ≤ ∑ A : {A : Finset S // A.Nonempty},
            cutNorm μ ((W A).toSymmKernel - (U A).toSymmKernel) :=
            multigraphonCutDist_le_sum_cutNorm_sub W U
      _ ≤ ∑ _A : {A : Finset S // A.Nonempty},
            (ε / Fintype.card {A : Finset S // A.Nonempty}) :=
            Finset.sum_le_sum fun A _ ↦ hPcut A
      _ = ε := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp

private theorem exists_gridValue_multigraphonCutDist_le {κ : Type*} [MeasurableSpace κ]
    [Countable κ] [MeasurableSingletonClass κ] (ν : Measure κ) [IsProbabilityMeasure ν] (N : ℕ)
    (b : {A : Finset S // A.Nonempty} → κ → κ → Set.Icc (0 : ℝ) 1)
    (hb : ∀ A i j, b A i j = b A j i) :
    ∃ (c : {A : Finset S // A.Nonempty} → κ → κ → Fin (N + 2))
      (hc : ∀ A i j, c A i j = c A j i),
      multigraphonCutDist (Multigraphon.ofMatrix ν b hb)
        (Multigraphon.ofMatrix ν (fun A i j ↦ gridValue N (c A i j))
          (fun A i j ↦ congrArg (gridValue N) (hc A i j))) ≤
        (Fintype.card {A : Finset S // A.Nonempty} : ℝ) / ((N : ℝ) + 1) := by
  refine ⟨fun A i j ↦ gridIndex N (b A i j), fun A i j ↦ congrArg (gridIndex N) (hb A i j), ?_⟩
  refine (multigraphonCutDist_le_sum_cutNorm_sub _ _).trans ?_
  calc
    ∑ A : {A : Finset S // A.Nonempty},
        cutNorm ν ((Multigraphon.ofMatrix ν b hb A).toSymmKernel -
          (Multigraphon.ofMatrix ν (fun A i j ↦ gridValue N (gridIndex N (b A i j)))
            (fun A i j ↦ congrArg (gridValue N) (congrArg (gridIndex N) (hb A i j)))
            A).toSymmKernel)
      ≤ ∑ _A : {A : Finset S // A.Nonempty}, (1 / ((N : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun A _ ↦ cutNorm_le_of_forall_abs_le ν _ fun i j ↦ ?_
          simp only [SymmKernel.coe_sub, Pi.sub_apply, Graphon.coe_toSymmKernel,
            Multigraphon.ofMatrix_apply, Graphon.ofMatrix_apply]
          exact abs_sub_gridValue_gridIndex_le N (b A i j)
    _ = (Fintype.card {A : Finset S // A.Nonempty} : ℝ) / ((N : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

private theorem multigraphonCutDist_ofMatrix_le_two_mul_sum_tsub {κ : Type*} [MeasurableSpace κ]
    [Fintype κ] [MeasurableSingletonClass κ] {ν ν' : Measure κ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] (b : {A : Finset S // A.Nonempty} → κ → κ → Set.Icc (0 : ℝ) 1)
    (hb : ∀ A i j, b A i j = b A j i) (i₀ : κ) (h : ∀ j, j ≠ i₀ → ν' {j} ≤ ν {j}) :
    multigraphonCutDist (Multigraphon.ofMatrix ν b hb) (Multigraphon.ofMatrix ν' b hb) ≤
      (Fintype.card {A : Finset S // A.Nonempty} : ℝ) *
        (2 * (∑ j, (ν {j} - ν' {j})).toReal) := by
  let π := TauCeti.MeasureTheory.shiftCoupling ν ν' i₀
  have hfg : ∑ k, ν {k} = ∑ k, ν' {k} :=
    ν.sum_singleton_eq_one.trans ν'.sum_singleton_eq_one.symm
  have hne : ∑ k, ν {k} ≠ ⊤ := by rw [ν.sum_singleton_eq_one]; exact ENNReal.one_ne_top
  have hπ : IsCoupling π ν ν' := TauCeti.MeasureTheory.isCoupling_shiftCoupling hfg hne h
  have := hπ.isProbabilityMeasure
  have hrne : ∑ k, (ν {k} - ν' {k}) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((Finset.sum_le_sum fun _ _ ↦ tsub_le_self).trans_eq ν.sum_singleton_eq_one)
  have hoff : π (Set.diagonal κ)ᶜ ≤ ∑ k, (ν {k} - ν' {k}) :=
    TauCeti.MeasureTheory.shiftCoupling_compl_diagonal_le_sum_tsub ν ν' i₀
  have hlayer : ∀ A : {A : Finset S // A.Nonempty},
      @cutNorm _ _ π hπ.isFiniteMeasure
        (overlayDiff (Multigraphon.ofMatrix ν b hb A) (Multigraphon.ofMatrix ν' b hb A) π) ≤
        2 * (∑ j, (ν {j} - ν' {j})).toReal := by
    intro A
    let K := overlayDiff (Multigraphon.ofMatrix ν b hb A) (Multigraphon.ofMatrix ν' b hb A) π
    let offDiag : Set ((κ × κ) × (κ × κ)) :=
      ((Set.diagonal κ)ᶜ ×ˢ (Set.univ : Set (κ × κ))) ∪
        ((Set.univ : Set (κ × κ)) ×ˢ (Set.diagonal κ)ᶜ)
    have hoff_meas : MeasurableSet offDiag := MeasurableSet.of_discrete
    have hpoint : ∀ z : (κ × κ) × (κ × κ),
        |K z.1 z.2| ≤ offDiag.indicator (1 : ((κ × κ) × (κ × κ)) → ℝ) z := by
      intro z
      by_cases hz : z ∈ offDiag
      · rw [Set.indicator_of_mem hz, Pi.one_apply]
        exact abs_overlayDiff_apply_le_one _ _ _ _ _
      · rw [Set.indicator_of_notMem hz]
        simp only [offDiag, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and,
          not_or, Set.mem_compl_iff, not_not, Set.mem_diagonal_iff] at hz
        rw [overlayDiff_apply, Multigraphon.ofMatrix_apply, Multigraphon.ofMatrix_apply,
          Graphon.ofMatrix_apply, Graphon.ofMatrix_apply, hz.1, hz.2, sub_self, abs_zero]
    calc
      @cutNorm _ _ π hπ.isFiniteMeasure K
          ≤ ∫ z, |K z.1 z.2| ∂(π.prod π) := cutNorm_le_integral_abs π K
      _ ≤ ∫ z, offDiag.indicator (1 : ((κ × κ) × (κ × κ)) → ℝ) z ∂(π.prod π) :=
            integral_mono (K.integrable_uncurry.abs)
              ((integrable_const (1 : ℝ)).indicator hoff_meas) hpoint
      _ = (π.prod π).real offDiag := integral_indicator_one hoff_meas
      _ ≤ 2 * (∑ j, (ν {j} - ν' {j})).toReal := by
            have htwo : (2 : ℝ) * (∑ j, (ν {j} - ν' {j})).toReal =
                ((2 : ℝ≥0∞) * ∑ j, (ν {j} - ν' {j})).toReal := by
              rw [ENNReal.toReal_mul]; norm_num
            rw [measureReal_def, htwo]
            refine ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hrne) ?_
            exact (Measure.prod_self_union_le_two_mul π _).trans (by gcongr)
  calc
    multigraphonCutDist (Multigraphon.ofMatrix ν b hb) (Multigraphon.ofMatrix ν' b hb)
        ≤ ∑ A : {A : Finset S // A.Nonempty},
            @cutNorm _ _ π hπ.isFiniteMeasure
              (overlayDiff (Multigraphon.ofMatrix ν b hb A)
                (Multigraphon.ofMatrix ν' b hb A) π) :=
          multigraphonCutDist_le _ _ hπ
    _ ≤ ∑ _A : {A : Finset S // A.Nonempty}, (2 * (∑ j, (ν {j} - ν' {j})).toReal) :=
          Finset.sum_le_sum fun A _ ↦ hlayer A
    _ = (Fintype.card {A : Finset S // A.Nonempty} : ℝ) *
          (2 * (∑ j, (ν {j} - ν' {j})).toReal) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Matrix reweighting bound in joint cut distance: changing vertex weights `ν` to `ν'` changes a
finite-block multigraphon by at most `2 * |{A ⊆ S | A ≠ ∅}| * ∑ j |ν({j}) - ν'({j})|`. -/
theorem multigraphonCutDist_ofMatrix_le_two_mul_sum_abs {κ : Type*} [MeasurableSpace κ]
    [Fintype κ] [MeasurableSingletonClass κ] {ν ν' : Measure κ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] (b : {A : Finset S // A.Nonempty} → κ → κ → Set.Icc (0 : ℝ) 1)
    (hb : ∀ A i j, b A i j = b A j i) :
    multigraphonCutDist (Multigraphon.ofMatrix ν b hb) (Multigraphon.ofMatrix ν' b hb) ≤
      (Fintype.card {A : Finset S // A.Nonempty} : ℝ) *
        (2 * ∑ j, |ν.real {j} - ν'.real {j}|) := by
  classical
  obtain ⟨i₀⟩ := nonempty_of_isProbabilityMeasure ν
  let m : κ → ℝ≥0∞ := fun j ↦ min (ν {j}) (ν' {j})
  have hm_le : ∀ j, m j ≤ ν {j} := fun j ↦ min_le_left _ _
  have hm_le' : ∀ j, m j ≤ ν' {j} := fun j ↦ min_le_right _ _
  have hsum_m_le : ∑ j ∈ Finset.univ.erase i₀, m j ≤ 1 := by
    calc
      ∑ j ∈ Finset.univ.erase i₀, m j ≤ ∑ j, ν {j} :=
        (Finset.sum_le_sum fun j _ ↦ hm_le j).trans
          (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
      _ = 1 := ν.sum_singleton_eq_one
  let w0 : ℝ≥0∞ := 1 - ∑ j ∈ Finset.univ.erase i₀, m j
  let w : κ → ℝ≥0∞ := Function.update m i₀ w0
  have hw_sum : ∑ j, w j = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [w, Function.update_self]
    have hrest : ∑ j ∈ Finset.univ.erase i₀, Function.update m i₀ w0 j =
        ∑ j ∈ Finset.univ.erase i₀, m j :=
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) w0 m
    rw [hrest, tsub_add_cancel_of_le hsum_m_le]
  let τ : Measure κ := (PMF.ofFintype w hw_sum).toMeasure
  have hτ_sing : ∀ j, τ {j} = w j := fun j ↦
    PMF.toMeasure_apply_singleton _ j (measurableSet_singleton j)
  have : IsProbabilityMeasure τ := PMF.toMeasure.isProbabilityMeasure _
  have hτ_le : ∀ j, j ≠ i₀ → τ {j} ≤ ν {j} := fun j hj ↦ by
    rw [hτ_sing]; simp only [w, Function.update_of_ne hj]; exact hm_le j
  have hτ_le' : ∀ j, j ≠ i₀ → τ {j} ≤ ν' {j} := fun j hj ↦ by
    rw [hτ_sing]; simp only [w, Function.update_of_ne hj]; exact hm_le' j
  have h1 := multigraphonCutDist_ofMatrix_le_two_mul_sum_tsub b hb i₀ hτ_le
  have h2 := multigraphonCutDist_ofMatrix_le_two_mul_sum_tsub b hb i₀ hτ_le'
  rw [multigraphonCutDist_comm] at h2
  have hsum_eq : (∑ j, (ν {j} - τ {j})).toReal + (∑ j, (ν' {j} - τ {j})).toReal ≤
      ∑ j, |ν.real {j} - ν'.real {j}| := by
    rw [ENNReal.toReal_sum fun j _ ↦ ENNReal.sub_ne_top (measure_ne_top ν _),
      ENNReal.toReal_sum fun j _ ↦ ENNReal.sub_ne_top (measure_ne_top ν' _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hν : ν {j} ≠ ∞ := measure_ne_top ν _
    have hν' : ν' {j} ≠ ∞ := measure_ne_top ν' _
    by_cases hj : j = i₀
    · rw [hj]
      have hge1 : ν {i₀} ≤ τ {i₀} :=
        le_of_sum_eq_of_forall_ne_le (f := fun k ↦ ν {k}) (g := fun k ↦ τ {k})
          (Finset.mem_univ i₀) (ν.sum_singleton_eq_one.trans τ.sum_singleton_eq_one.symm)
          (fun _ _ _ ↦ measure_ne_top ν _) fun k _ hk ↦ hτ_le k hk
      have hge2 : ν' {i₀} ≤ τ {i₀} :=
        le_of_sum_eq_of_forall_ne_le (f := fun k ↦ ν' {k}) (g := fun k ↦ τ {k})
          (Finset.mem_univ i₀) (ν'.sum_singleton_eq_one.trans τ.sum_singleton_eq_one.symm)
          (fun _ _ _ ↦ measure_ne_top ν' _) fun k _ hk ↦ hτ_le' k hk
      rw [tsub_eq_zero_of_le hge1, tsub_eq_zero_of_le hge2, ENNReal.toReal_zero, add_zero]
      exact abs_nonneg _
    · rw [ENNReal.toReal_sub_of_le (hτ_le j hj) hν, ENNReal.toReal_sub_of_le (hτ_le' j hj) hν',
        hτ_sing]
      simp only [w, Function.update_of_ne hj, m, ENNReal.toReal_min hν hν', measureReal_def]
      rcases le_total (ν {j}).toReal (ν' {j}).toReal with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.2 hle)]; linarith
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.2 hle)]; linarith
  calc
    multigraphonCutDist (Multigraphon.ofMatrix ν b hb) (Multigraphon.ofMatrix ν' b hb)
        ≤ multigraphonCutDist (Multigraphon.ofMatrix ν b hb) (Multigraphon.ofMatrix τ b hb) +
          multigraphonCutDist (Multigraphon.ofMatrix τ b hb) (Multigraphon.ofMatrix ν' b hb) :=
          multigraphonCutDist_triangle _ _ _
    _ ≤ (Fintype.card {A : Finset S // A.Nonempty} : ℝ) *
          (2 * (∑ j, (ν {j} - τ {j})).toReal) +
        (Fintype.card {A : Finset S // A.Nonempty} : ℝ) *
          (2 * (∑ j, (ν' {j} - τ {j})).toReal) := add_le_add h1 h2
    _ = (Fintype.card {A : Finset S // A.Nonempty} : ℝ) *
          (2 * ((∑ j, (ν {j} - τ {j})).toReal + (∑ j, (ν' {j} - τ {j})).toReal)) := by ring
    _ ≤ (Fintype.card {A : Finset S // A.Nonempty} : ℝ) *
          (2 * ∑ j, |ν.real {j} - ν'.real {j}|) := by gcongr

private theorem exists_gridWeightMeasure_multigraphonCutDist_le {n N : ℕ} (hN : 0 < N)
    (ν : Measure (Fin n)) [IsProbabilityMeasure ν]
    (b : {A : Finset S // A.Nonempty} → Fin n → Fin n → Set.Icc (0 : ℝ) 1)
    (hb : ∀ A i j, b A i j = b A j i) :
    ∃ (w : Fin n → ℕ) (hw : ∑ i, w i = N),
      multigraphonCutDist (Multigraphon.ofMatrix ν b hb)
        (Multigraphon.ofMatrix (gridWeightMeasure hN w hw) b hb) ≤
        (Fintype.card {A : Finset S // A.Nonempty} : ℝ) * (2 * (n : ℝ) / (N : ℝ)) := by
  obtain ⟨k₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  obtain ⟨w, hwsum, hle, hge⟩ :=
    TauCeti.exists_nat_weights_of_sum_eq_one (Finset.mem_univ k₀) ν.sum_singleton_eq_one N
  refine ⟨w, hwsum, ?_⟩
  let ν' := gridWeightMeasure hN w hwsum
  have hweight : ∀ i, ν' {i} = (w i : ℝ≥0∞) / (N : ℝ≥0∞) := fun i ↦
    gridWeightMeasure_apply_singleton hN w hwsum i
  have hdom : ∀ i, i ≠ k₀ → ν' {i} ≤ ν {i} := fun i hi ↦ by
    rw [hweight i]
    exact ENNReal.div_le_of_le_mul' (hle i (Finset.mem_univ i) hi)
  have hstep : ∀ i, ν {i} - ν' {i} ≤ (1 : ℝ≥0∞) / (N : ℝ≥0∞) := fun i ↦ by
    rcases eq_or_ne i k₀ with rfl | hi
    · rw [tsub_eq_zero_of_le (le_of_sum_eq_of_forall_ne_le (Finset.mem_univ i)
        (ν.sum_singleton_eq_one.trans ν'.sum_singleton_eq_one.symm)
        (fun _ _ _ ↦ measure_ne_top ν _)
        fun k _ hk ↦ hdom k hk)]
      simp
    · rw [tsub_le_iff_left, hweight i, ENNReal.div_add_div_same,
        ENNReal.le_div_iff_mul_le (.inl hN0) (.inl hNtop)]
      simpa only [mul_comm] using hge i (Finset.mem_univ i) hi
  have hsum : ∑ i, (ν {i} - ν' {i}) ≤ (n : ℝ≥0∞) / (N : ℝ≥0∞) := by
    calc
      ∑ i, (ν {i} - ν' {i}) ≤ ∑ _i : Fin n, (1 : ℝ≥0∞) / (N : ℝ≥0∞) :=
        Finset.sum_le_sum fun i _ ↦ hstep i
      _ = (n : ℝ≥0∞) / (N : ℝ≥0∞) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  have htor : (∑ i, (ν {i} - ν' {i})).toReal ≤ (n : ℝ) / (N : ℝ) := by
    refine (ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) hN0) hsum).trans ?_
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hcut := multigraphonCutDist_ofMatrix_le_two_mul_sum_tsub b hb k₀ hdom
  calc
    multigraphonCutDist (Multigraphon.ofMatrix ν b hb) (Multigraphon.ofMatrix ν' b hb)
      ≤ (Fintype.card {A : Finset S // A.Nonempty} : ℝ) *
          (2 * (∑ i, (ν {i} - ν' {i})).toReal) := hcut
    _ ≤ (Fintype.card {A : Finset S // A.Nonempty} : ℝ) * (2 * ((n : ℝ) / (N : ℝ))) := by gcongr
    _ = (Fintype.card {A : Finset S // A.Nonempty} : ℝ) * (2 * (n : ℝ) / (N : ℝ)) := by ring

private def multigraphonNetPoint {n N : ℕ} (hN : 0 < N)
    (p : {w : Fin n → Fin (N + 1) // ∑ i, (w i : ℕ) = N} ×
      {c : {A : Finset S // A.Nonempty} → Fin n → Fin n → Fin (N + 2) //
        ∀ A i j, c A i j = c A j i}) :
    MultigraphonSpaceI S :=
  SeparationQuotient.mk
    (multigraphonUnitIntervalModel (gridWeightMeasure hN (fun i ↦ (p.1.1 i : ℕ)) p.1.2)
      (Multigraphon.ofMatrix (gridWeightMeasure hN (fun i ↦ (p.1.1 i : ℕ)) p.1.2)
        (fun A i j ↦ gridValue N (p.2.1 A i j))
        (fun A i j ↦ congrArg (gridValue N) (p.2.2 A i j))))

/-- **Unit-interval multigraphon space is totally bounded.** -/
theorem totallyBounded_multigraphonSpaceI :
    TotallyBounded (Set.univ : Set (MultigraphonSpaceI S)) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let M : ℕ := Fintype.card {A : Finset S // A.Nonempty}
  let δ : ℝ := ε / (4 * (M + 1))
  have hδ : 0 < δ := by positivity
  let k₀ : ℕ := 4 ^ (M * Nat.ceil ((M : ℝ) ^ 2 / (ε / 4) ^ 2))
  obtain ⟨n, N, _hn0, hnge, hN, hgrid, hweight⟩ :=
    TauCeti.exists_nat_ge_and_div_le (K := ℝ) hδ k₀
  refine ⟨Set.range (multigraphonNetPoint (S := S) (n := n) hN), Set.finite_range _, ?_⟩
  rintro x -
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨g, _hg, b₀, hb₀, h1⟩ :=
    exists_ofMatrix_multigraphonCutDist_le W (by positivity : (0 : ℝ) < ε / 4) hnge
  obtain ⟨c, hc, h2⟩ := exists_gridValue_multigraphonCutDist_le (volume.map g) N b₀ hb₀
  obtain ⟨w, hw, h3⟩ := exists_gridWeightMeasure_multigraphonCutDist_le hN (volume.map g)
    (fun A i j ↦ gridValue N (c A i j)) (fun A i j ↦ congrArg (gridValue N) (hc A i j))
  have hwlt : ∀ i, w i < N + 1 := fun i ↦ by
    have hle : w i ≤ ∑ j, w j :=
      Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [hw] at hle
    exact Nat.lt_succ_of_le hle
  have hMle : (M : ℝ) ≤ (M : ℝ) + 1 := by linarith
  have h2' : (M : ℝ) / ((N : ℝ) + 1) ≤ ε / 4 := by
    calc
      (M : ℝ) / ((N : ℝ) + 1) = (M : ℝ) * (1 / ((N : ℝ) + 1)) := by ring
      _ ≤ ((M : ℝ) + 1) * δ :=
            mul_le_mul hMle hgrid (by positivity) (by positivity)
      _ = ε / 4 := by dsimp only [δ]; field_simp
  have h3' : (M : ℝ) * (2 * (n : ℝ) / (N : ℝ)) ≤ ε / 4 := by
    calc
      (M : ℝ) * (2 * (n : ℝ) / (N : ℝ)) ≤ ((M : ℝ) + 1) * δ :=
            mul_le_mul hMle hweight (by positivity) (by positivity)
      _ = ε / 4 := by dsimp only [δ]; field_simp
  have key : multigraphonCutDist W
      (Multigraphon.ofMatrix (gridWeightMeasure hN w hw)
        (fun A i j ↦ gridValue N (c A i j))
        (fun A i j ↦ congrArg (gridValue N) (hc A i j))) < ε := by
    let A₀ := Multigraphon.ofMatrix (volume.map g) b₀ hb₀
    let A₁ := Multigraphon.ofMatrix (volume.map g) (fun A i j ↦ gridValue N (c A i j))
      (fun A i j ↦ congrArg (gridValue N) (hc A i j))
    let A₂ := Multigraphon.ofMatrix (gridWeightMeasure hN w hw)
      (fun A i j ↦ gridValue N (c A i j)) (fun A i j ↦ congrArg (gridValue N) (hc A i j))
    calc
      multigraphonCutDist W A₂ ≤ multigraphonCutDist W A₀ + multigraphonCutDist A₀ A₂ :=
        multigraphonCutDist_triangle _ _ _
      _ ≤ multigraphonCutDist W A₀ + (multigraphonCutDist A₀ A₁ + multigraphonCutDist A₁ A₂) :=
        add_le_add le_rfl (multigraphonCutDist_triangle _ _ _)
      _ < ε := by linarith [h2.trans h2', h3.trans h3']
  refine Set.mem_iUnion₂.2 ⟨multigraphonNetPoint hN ⟨⟨fun i ↦ ⟨w i, hwlt i⟩, hw⟩, ⟨c, hc⟩⟩,
    Set.mem_range_self _, ?_⟩
  rw [Metric.mem_ball, multigraphonNetPoint, dist_multigraphonSpace_mk_mk,
    multigraphonCutDist_unitIntervalModel]
  exact key

/-- **Multigraphon space over an arbitrary probability carrier is totally bounded.** -/
theorem totallyBounded_multigraphonSpace :
    TotallyBounded (Set.univ : Set (MultigraphonSpace S Ω μ)) :=
  Set.preimage_univ (f := toMultigraphonSpaceI (S := S) (μ := μ)) ▸
    totallyBounded_preimage isometry_toMultigraphonSpaceI.isUniformInducing
      totallyBounded_multigraphonSpaceI

/-- **Compactness of unit-interval multigraphon space.** `MultigraphonSpaceI S` is a compact
metric space for every finite layer index type `S`. -/
instance MultigraphonSpaceI.instCompactSpace : CompactSpace (MultigraphonSpaceI S) :=
  ⟨isCompact_iff_totallyBounded_isComplete.2 ⟨totallyBounded_multigraphonSpaceI, isComplete_univ⟩⟩

/-- **Prokhorov compactness on multigraphon space.** Every sequence of probability measures on
`MultigraphonSpaceI S` admits a weakly convergent subsequence. -/
theorem exists_subseq_tendsto_probabilityMeasure_multigraphon
    (Ps : ℕ → ProbabilityMeasure (MultigraphonSpaceI S)) :
    ∃ (P : ProbabilityMeasure (MultigraphonSpaceI S)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (Ps ∘ φ) atTop (𝓝 P) :=
  CompactSpace.tendsto_subseq Ps

end Compactness

/-! ### 2. Edge-colored homomorphism densities and counting lemma -/

section HomDensity

variable {S : Type*}
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']

/-- The **edge-colored homomorphism density** $t(H, c; W)$ of a finite simple graph `H` on vertex
type `V` with edge colors `c : Sym2 V → {A : Finset S // A.Nonempty}` in a multigraphon `W`:
\[
  t(H, c; W) := \int_{\Omega^V} \prod_{e \in E(H)} W^{c(e)}(x_u, x_v) \, d\mu^V(x).
\]
No decidability instances on `H.Adj` appear in the signature; use `multiplexHomDensity_def` to
unfold under any `[DecidableRel H.Adj]`. -/
def multiplexHomDensity {V : Type*} [Fintype V] (H : SimpleGraph V)
    (c : Sym2 V → {A : Finset S // A.Nonempty}) (W : Multigraphon S Ω μ) : ℝ := by
  classical
  exact ∫ x : V → Ω, ∏ e ∈ H.edgeFinset, edgeFactor (W (c e)) x e ∂(Measure.pi fun _ : V ↦ μ)

/-- Explicit integral formula for `multiplexHomDensity` under an arbitrary `[DecidableRel H.Adj]`
instance. -/
theorem multiplexHomDensity_def {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : Sym2 V → {A : Finset S // A.Nonempty}) (W : Multigraphon S Ω μ) :
    multiplexHomDensity H c W =
      ∫ x : V → Ω, ∏ e ∈ H.edgeFinset, edgeFactor (W (c e)) x e ∂(Measure.pi fun _ : V ↦ μ) := by
  dsimp only [multiplexHomDensity]
  congr 1; funext x; congr 1; ext e; simp

theorem multiplexHomDensity_nonneg {V : Type*} [Fintype V] (H : SimpleGraph V)
    (c : Sym2 V → {A : Finset S // A.Nonempty}) (W : Multigraphon S Ω μ) :
    0 ≤ multiplexHomDensity H c W := by
  classical
  rw [multiplexHomDensity_def]
  exact integral_nonneg fun x ↦ prod_edgeFactor_nonneg H.edgeFinset (fun e ↦ W (c e)) x

theorem multiplexHomDensity_le_one {V : Type*} [Fintype V] (H : SimpleGraph V)
    (c : Sym2 V → {A : Finset S // A.Nonempty}) (W : Multigraphon S Ω μ) :
    multiplexHomDensity H c W ≤ 1 := by
  classical
  rw [multiplexHomDensity_def]
  have h := integral_mono (integrable_prod_edgeFactor H.edgeFinset (fun e ↦ W (c e)))
    (integrable_const (1 : ℝ)) fun x ↦ prod_edgeFactor_le_one H.edgeFinset (fun e ↦ W (c e)) x
  simpa using h

@[simp]
theorem multiplexHomDensity_bot {V : Type*} [Fintype V]
    (c : Sym2 V → {A : Finset S // A.Nonempty}) (W : Multigraphon S Ω μ) :
    multiplexHomDensity (⊥ : SimpleGraph V) c W = 1 := by
  classical
  rw [multiplexHomDensity_def]
  refine (integral_congr_ae (ae_of_all _ fun _ ↦
    Finset.prod_eq_one fun _ he ↦ by simp at he)).trans ?_
  simp

@[simp]
theorem multiplexHomDensity_const {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : Sym2 V → {A : Finset S // A.Nonempty})
    (p : {A : Finset S // A.Nonempty} → Set.Icc (0 : ℝ) 1) :
    multiplexHomDensity H c (Multigraphon.const μ p) =
      ∏ e ∈ H.edgeFinset, (p (c e) : ℝ) := by
  rw [multiplexHomDensity_def]
  have hpt : ∀ x : V → Ω, (∏ e ∈ H.edgeFinset, edgeFactor (Multigraphon.const μ p (c e)) x e) =
      ∏ e ∈ H.edgeFinset, (p (c e) : ℝ) := fun x ↦ by
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ a b => simp [edgeFactor_mk, Multigraphon.const_apply]
  simp_rw [hpt]
  simp

/-- Pullback invariance of `multiplexHomDensity` along any measure-preserving map. -/
@[simp]
theorem multiplexHomDensity_comap {V : Type*} [Fintype V] (H : SimpleGraph V)
    (c : Sym2 V → {A : Finset S // A.Nonempty}) (W : Multigraphon S Ω μ)
    {f : Ω' → Ω} (hf : MeasurePreserving f μ' μ) :
    multiplexHomDensity H c (W.comap f hf.measurable μ') = multiplexHomDensity H c W := by
  classical
  rw [multiplexHomDensity_def, multiplexHomDensity_def]
  have hmp : MeasurePreserving (fun (x : V → Ω') (v : V) ↦ f (x v))
      (Measure.pi fun _ : V ↦ μ') (Measure.pi fun _ : V ↦ μ) :=
    measurePreserving_pi (fun _ : V ↦ μ') (fun _ : V ↦ μ) fun _ ↦ hf
  have hrew : ∀ x : V → Ω',
      (∏ e ∈ H.edgeFinset, edgeFactor ((W.comap f hf.measurable μ') (c e)) x e) =
        ∏ e ∈ H.edgeFinset, edgeFactor (W (c e)) (fun v ↦ f (x v)) e := fun x ↦ by
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ a b => simp [edgeFactor_mk]
  simp_rw [hrew]
  rw [← hmp.map_eq, integral_map hmp.aemeasurable]
  rw [hmp.map_eq]
  exact (measurable_prod_edgeFactor H.edgeFinset (fun e ↦ W (c e))).aestronglyMeasurable

/-- Edge coloring on the disjoint union `V₁ ⊕ V₂` extending edge colorings `c₁` on `V₁` and
`c₂` on `V₂`, choosing an arbitrary fallback color on cross-component pairs (which are never edges
of `H₁ ⊕g H₂`). -/
def sumEdgeColoring {V₁ V₂ : Type*}
    (c₁ : Sym2 V₁ → {A : Finset S // A.Nonempty}) (c₂ : Sym2 V₂ → {A : Finset S // A.Nonempty})
    (fallback : {A : Finset S // A.Nonempty}) (e : Sym2 (V₁ ⊕ V₂)) :
    {A : Finset S // A.Nonempty} :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | Sum.inl a, Sum.inl b => c₁ s(a, b)
    | Sum.inr a, Sum.inr b => c₂ s(a, b)
    | _, _ => fallback,
    fun x y ↦ by cases x <;> cases y <;> simp [Sym2.eq_swap]⟩ e

@[simp]
theorem sumEdgeColoring_map_inl {V₁ V₂ : Type*}
    (c₁ : Sym2 V₁ → {A : Finset S // A.Nonempty}) (c₂ : Sym2 V₂ → {A : Finset S // A.Nonempty})
    (fallback : {A : Finset S // A.Nonempty}) (e : Sym2 V₁) :
    sumEdgeColoring c₁ c₂ fallback (Sym2.map Sum.inl e) = c₁ e := by
  induction e using Sym2.ind with
  | _ a b => simp [sumEdgeColoring]

@[simp]
theorem sumEdgeColoring_map_inr {V₁ V₂ : Type*}
    (c₁ : Sym2 V₁ → {A : Finset S // A.Nonempty}) (c₂ : Sym2 V₂ → {A : Finset S // A.Nonempty})
    (fallback : {A : Finset S // A.Nonempty}) (e : Sym2 V₂) :
    sumEdgeColoring c₁ c₂ fallback (Sym2.map Sum.inr e) = c₂ e := by
  induction e using Sym2.ind with
  | _ a b => simp [sumEdgeColoring]

/-- **Multiplicativity of edge-colored homomorphism density over disjoint unions.** -/
@[simp]
theorem multiplexHomDensity_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    (c₁ : Sym2 V₁ → {A : Finset S // A.Nonempty}) (c₂ : Sym2 V₂ → {A : Finset S // A.Nonempty})
    (fallback : {A : Finset S // A.Nonempty}) (W : Multigraphon S Ω μ) :
    multiplexHomDensity (H₁ ⊕g H₂) (sumEdgeColoring c₁ c₂ fallback) W =
      multiplexHomDensity H₁ c₁ W * multiplexHomDensity H₂ c₂ W := by
  classical
  have hprod : ∀ z : V₁ ⊕ V₂ → Ω,
      (∏ d ∈ (H₁ ⊕g H₂).edgeFinset, edgeFactor (W (sumEdgeColoring c₁ c₂ fallback d)) z d) =
        (∏ e ∈ H₁.edgeFinset, edgeFactor (W (c₁ e)) (z ∘ Sum.inl) e) *
          ∏ e ∈ H₂.edgeFinset, edgeFactor (W (c₂ e)) (z ∘ Sum.inr) e := by
    intro z
    have key : ∀ s : H₁.edgeSet ⊕ H₂.edgeSet,
        Sum.elim (fun e : H₁.edgeSet ↦ edgeFactor (W (c₁ e.1)) (z ∘ Sum.inl) e.1)
          (fun e : H₂.edgeSet ↦ edgeFactor (W (c₂ e.1)) (z ∘ Sum.inr) e.1) s =
        edgeFactor (W (sumEdgeColoring c₁ c₂ fallback (edgeSetSumEquiv.symm s : Sym2 (V₁ ⊕ V₂))))
          z (edgeSetSumEquiv.symm s : Sym2 (V₁ ⊕ V₂)) := by
      rintro (e | e)
      · rw [coe_edgeSetSumEquiv_symm_inl, sumEdgeColoring_map_inl, edgeFactor_map]; rfl
      · rw [coe_edgeSetSumEquiv_symm_inr, sumEdgeColoring_map_inr, edgeFactor_map]; rfl
    calc
      ∏ d ∈ (H₁ ⊕g H₂).edgeFinset, edgeFactor (W (sumEdgeColoring c₁ c₂ fallback d)) z d
          = ∏ d : (H₁ ⊕g H₂).edgeSet,
              edgeFactor (W (sumEdgeColoring c₁ c₂ fallback d.1)) z d.1 :=
            Finset.prod_subtype _ (fun _ ↦ SimpleGraph.mem_edgeFinset) _
      _ = ∏ s : H₁.edgeSet ⊕ H₂.edgeSet,
            Sum.elim (fun e : H₁.edgeSet ↦ edgeFactor (W (c₁ e.1)) (z ∘ Sum.inl) e.1)
              (fun e : H₂.edgeSet ↦ edgeFactor (W (c₂ e.1)) (z ∘ Sum.inr) e.1) s :=
            (Fintype.prod_equiv edgeSetSumEquiv.symm _ _ key).symm
      _ = (∏ e : H₁.edgeSet, edgeFactor (W (c₁ e.1)) (z ∘ Sum.inl) e.1) *
            ∏ e : H₂.edgeSet, edgeFactor (W (c₂ e.1)) (z ∘ Sum.inr) e.1 :=
            Fintype.prod_sum_type ..
      _ = (∏ e ∈ H₁.edgeFinset, edgeFactor (W (c₁ e)) (z ∘ Sum.inl) e) *
            ∏ e ∈ H₂.edgeFinset, edgeFactor (W (c₂ e)) (z ∘ Sum.inr) e := by
            rw [Finset.prod_subtype H₁.edgeFinset (fun _ ↦ SimpleGraph.mem_edgeFinset)
                  (fun e ↦ edgeFactor (W (c₁ e)) (z ∘ Sum.inl) e),
                Finset.prod_subtype H₂.edgeFinset (fun _ ↦ SimpleGraph.mem_edgeFinset)
                  (fun e ↦ edgeFactor (W (c₂ e)) (z ∘ Sum.inr) e)]
  have hmp : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : V₁ ⊕ V₂ ↦ Ω).symm
      ((Measure.pi fun _ : V₁ ↦ μ).prod (Measure.pi fun _ : V₂ ↦ μ))
      (Measure.pi fun _ : V₁ ⊕ V₂ ↦ μ) :=
    measurePreserving_sumPiEquivProdPi_symm fun _ : V₁ ⊕ V₂ ↦ μ
  rw [multiplexHomDensity_def, multiplexHomDensity_def, multiplexHomDensity_def,
    ← hmp.integral_comp' fun z : V₁ ⊕ V₂ → Ω ↦
      ∏ d ∈ (H₁ ⊕g H₂).edgeFinset, edgeFactor (W (sumEdgeColoring c₁ c₂ fallback d)) z d]
  have hsplit : ∀ p : (V₁ → Ω) × (V₂ → Ω),
      (∏ d ∈ (H₁ ⊕g H₂).edgeFinset,
          edgeFactor (W (sumEdgeColoring c₁ c₂ fallback d))
            ((MeasurableEquiv.sumPiEquivProdPi fun _ : V₁ ⊕ V₂ ↦ Ω).symm p) d) =
        (∏ e ∈ H₁.edgeFinset, edgeFactor (W (c₁ e)) p.1 e) *
          ∏ e ∈ H₂.edgeFinset, edgeFactor (W (c₂ e)) p.2 e := fun p ↦ by
    have hl : ((MeasurableEquiv.sumPiEquivProdPi fun _ : V₁ ⊕ V₂ ↦ Ω).symm p) ∘ Sum.inl = p.1 := by
      funext v; simp [MeasurableEquiv.coe_sumPiEquivProdPi_symm]
    have hr : ((MeasurableEquiv.sumPiEquivProdPi fun _ : V₁ ⊕ V₂ ↦ Ω).symm p) ∘ Sum.inr = p.2 := by
      funext v; simp [MeasurableEquiv.coe_sumPiEquivProdPi_symm]
    rw [hprod, hl, hr]
  simp_rw [hsplit]
  exact integral_prod_mul (f := fun x : V₁ → Ω ↦ ∏ e ∈ H₁.edgeFinset, edgeFactor (W (c₁ e)) x e)
    (g := fun y : V₂ → Ω ↦ ∏ e ∈ H₂.edgeFinset, edgeFactor (W (c₂ e)) y e)

/-- Isomorphism invariance of edge-colored homomorphism density under vertex relabeling. -/
theorem multiplexHomDensity_eq_of_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (H : SimpleGraph V₁) (c : Sym2 V₁ → {A : Finset S // A.Nonempty})
    (W : Multigraphon S Ω μ) :
    multiplexHomDensity (H.map e.toEmbedding) (fun d ↦ c (Sym2.map e.symm d)) W =
      multiplexHomDensity H c W := by
  classical
  have hmp : MeasurePreserving (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl Ω))
      (Measure.pi fun _ : V₁ ↦ μ) (Measure.pi fun _ : V₂ ↦ μ) :=
    measurePreserving_arrowCongr' (fun _ ↦ μ) (fun _ ↦ μ) e (MeasurableEquiv.refl Ω)
      fun _ ↦ MeasurePreserving.id μ
  rw [multiplexHomDensity_def, multiplexHomDensity_def,
    ← hmp.integral_comp' fun y : V₂ → Ω ↦
      ∏ d ∈ (H.map e.toEmbedding).edgeFinset,
        edgeFactor (W (c (Sym2.map e.symm d))) y d]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have harrow : (MeasurableEquiv.arrowCongr' e (MeasurableEquiv.refl Ω)) x = x ∘ e.symm := by
    funext v; exact Equiv.arrowCongr'_apply e (Equiv.refl Ω) x v
  rw [harrow, SimpleGraph.edgeFinset_map, Finset.prod_map]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  have hsym : Sym2.map e.symm (Sym2.map e d) = d := by
    induction d using Sym2.ind with
    | _ a b => simp
  have hcomp : (x ∘ e.symm) ∘ e = x := by funext v; simp
  change edgeFactor (W (c (Sym2.map e.symm (Sym2.map e d)))) (x ∘ e.symm) (Sym2.map e d) =
    edgeFactor (W (c d)) x d
  rw [hsym, edgeFactor_map, hcomp]

/-! #### Counting lemma for edge-colored homomorphism densities -/

private theorem abs_integral_single_edge_swap {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (G : Sym2 V → Graphon Ω μ) (U W : Graphon Ω μ) {a b : V} (hab : a ≠ b) :
    |∫ x, (∏ e ∈ E.erase s(a, b), edgeFactor (G e) x e) *
        (U (x a) (x b) - W (x a) (x b)) ∂(Measure.pi fun _ : V ↦ μ)| ≤
      cutNorm μ (U.toSymmKernel - W.toSymmKernel) := by
  have hf_int : Integrable (fun x : V → Ω ↦
      (∏ e ∈ E.erase s(a, b), edgeFactor (G e) x e) * (U (x a) (x b) - W (x a) (x b)))
      (Measure.pi fun _ : V ↦ μ) := by
    have hm : Measurable fun x : V → Ω ↦ U (x a) (x b) - W (x a) (x b) := by
      have h1 := (measurable_edgeFactor U s(a, b)).sub (measurable_edgeFactor W s(a, b))
      convert h1 using 1
      funext x
      rw [Pi.sub_apply, edgeFactor_mk, edgeFactor_mk]
    refine (integrable_prod_edgeFactor (E.erase s(a, b)) G).mul_bdd (c := 1)
      hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [U.nonneg (x a) (x b), W.le_one (x a) (x b)],
      by linarith [U.le_one (x a) (x b), W.nonneg (x a) (x b)]⟩
  rw [TauCeti.integral_pi_eq_integral_integral_update (fun _ : V ↦ μ) hab hf_int]
  have hbound : ∀ z : V → Ω,
      ‖∫ w : Ω × Ω, (∏ e ∈ E.erase s(a, b),
          edgeFactor (G e) (update (update z a w.1) b w.2) e) *
          (U ((update (update z a w.1) b w.2) a) ((update (update z a w.1) b w.2) b) -
            W ((update (update z a w.1) b w.2) a) ((update (update z a w.1) b w.2) b))
        ∂(μ.prod μ)‖ ≤ cutNorm μ (U.toSymmKernel - W.toSymmKernel) := by
    intro z
    let p : Ω → ℝ := fun u ↦ ∏ e ∈ (E.erase s(a, b)).filter (fun e ↦ b ∉ e),
      edgeFactor (G e) (update z a u) e
    let q : Ω → ℝ := fun t ↦ ∏ e ∈ (E.erase s(a, b)).filter (fun e ↦ ¬ b ∉ e),
      edgeFactor (G e) (update z b t) e
    have hsplit : ∀ w : Ω × Ω,
        (∏ e ∈ E.erase s(a, b), edgeFactor (G e) (update (update z a w.1) b w.2) e) *
          (U ((update (update z a w.1) b w.2) a) ((update (update z a w.1) b w.2) b) -
            W ((update (update z a w.1) b w.2) a) ((update (update z a w.1) b w.2) b)) =
        p w.1 * q w.2 * (U.toSymmKernel - W.toSymmKernel) w.1 w.2 := by
      intro w
      have hprod_eq :
          (∏ e ∈ E.erase s(a, b), edgeFactor (G e) (update (update z a w.1) b w.2) e) =
            p w.1 * q w.2 := by
        rw [← Finset.prod_filter_mul_prod_filter_not (E.erase s(a, b)) (fun e ↦ b ∉ e)]
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e he ↦ ?_)
          (Finset.prod_congr rfl fun e he ↦ ?_)
        · refine edgeFactor_congr (G e) fun v hv ↦ ?_
          have hvb : v ≠ b := by rintro rfl; exact (Finset.mem_filter.1 he).2 hv
          exact update_of_ne hvb w.2 (update z a w.1)
        · refine edgeFactor_congr (G e) fun v hv ↦ ?_
          obtain ⟨heE, hb⟩ := Finset.mem_filter.1 he
          rw [not_not] at hb
          have hva : v ≠ a := by
            rintro rfl
            exact Finset.ne_of_mem_erase heE ((Sym2.mem_and_mem_iff hab).1 ⟨hv, hb⟩)
          by_cases hvb : v = b
          · subst hvb; rw [update_self, update_self]
          · rw [update_of_ne hvb w.2 (update z a w.1), update_of_ne hva w.1 z,
              update_of_ne hvb w.2 z]
      rw [hprod_eq, update_of_ne hab w.2 (update z a w.1), update_self, update_self]
      rfl
    have hinner : (∫ w : Ω × Ω, (∏ e ∈ E.erase s(a, b),
        edgeFactor (G e) (update (update z a w.1) b w.2) e) *
        (U ((update (update z a w.1) b w.2) a) ((update (update z a w.1) b w.2) b) -
          W ((update (update z a w.1) b w.2) a) ((update (update z a w.1) b w.2) b))
        ∂(μ.prod μ)) = (U.toSymmKernel - W.toSymmKernel).testIntegral μ p q := by
      rw [SymmKernel.testIntegral_def]
      exact integral_congr_ae (ae_of_all _ hsplit)
    rw [Real.norm_eq_abs, hinner]
    exact abs_testIntegral_le_cutNorm μ _
      ((measurable_prod_edgeFactor _ G).comp (measurable_update z))
      ((measurable_prod_edgeFactor _ G).comp (measurable_update z))
      (fun u ↦ ⟨prod_edgeFactor_nonneg _ G _, prod_edgeFactor_le_one _ G _⟩)
      (fun t ↦ ⟨prod_edgeFactor_nonneg _ G _, prod_edgeFactor_le_one _ G _⟩)
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : V ↦ μ)
    (ae_of_all _ hbound)
  simpa [Real.norm_eq_abs] using h

/-- **Same-carrier counting lemma for edge-colored homomorphism densities.**
For two multigraphons on the same probability carrier `(Ω, μ)`,
`|t(H, c; U) - t(H, c; W)| ≤ ∑ e ∈ H.edgeFinset, cutNorm μ (U (c e) - W (c e))`. -/
theorem abs_multiplexHomDensity_sub_le_sum_edge_cutNorm {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : Sym2 V → {A : Finset S // A.Nonempty})
    (U W : Multigraphon S Ω μ) :
    |multiplexHomDensity H c U - multiplexHomDensity H c W| ≤
      ∑ e ∈ H.edgeFinset, cutNorm μ ((U (c e)).toSymmKernel - (W (c e)).toSymmKernel) := by
  classical
  let E := H.edgeFinset
  suffices h : ∀ D : Finset (Sym2 V), D ⊆ E →
      |(∫ x : V → Ω, ∏ e ∈ E, edgeFactor (if e ∈ D then U (c e) else W (c e)) x e
          ∂(Measure.pi fun _ : V ↦ μ)) -
        (∫ x : V → Ω, ∏ e ∈ E, edgeFactor (W (c e)) x e ∂(Measure.pi fun _ : V ↦ μ))| ≤
        ∑ e ∈ D, cutNorm μ ((U (c e)).toSymmKernel - (W (c e)).toSymmKernel) by
    have hE := h E Finset.Subset.rfl
    have heq_U : (∫ x : V → Ω, ∏ e ∈ E, edgeFactor (if e ∈ E then U (c e) else W (c e)) x e
          ∂(Measure.pi fun _ : V ↦ μ)) =
        ∫ x : V → Ω, ∏ e ∈ E, edgeFactor (U (c e)) x e ∂(Measure.pi fun _ : V ↦ μ) :=
      integral_congr_ae (ae_of_all _ fun x ↦ Finset.prod_congr rfl fun e he ↦ by simp [he])
    rw [multiplexHomDensity_def, multiplexHomDensity_def]
    simpa only [E, heq_U] using hE
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; simp
  | @insert e₀ D he₀ ih =>
    intro hsub
    have he₀E : e₀ ∈ E := hsub (Finset.mem_insert_self e₀ D)
    have hDsub : D ⊆ E := (Finset.subset_insert e₀ D).trans hsub
    let G₁ : Sym2 V → Graphon Ω μ := fun e ↦ if e ∈ insert e₀ D then U (c e) else W (c e)
    let G₂ : Sym2 V → Graphon Ω μ := fun e ↦ if e ∈ D then U (c e) else W (c e)
    have hstep : |(∫ x : V → Ω, ∏ e ∈ E, edgeFactor (G₁ e) x e ∂(Measure.pi fun _ : V ↦ μ)) -
        (∫ x : V → Ω, ∏ e ∈ E, edgeFactor (G₂ e) x e ∂(Measure.pi fun _ : V ↦ μ))| ≤
        cutNorm μ ((U (c e₀)).toSymmKernel - (W (c e₀)).toSymmKernel) := by
      rw [← integral_sub (integrable_prod_edgeFactor E G₁) (integrable_prod_edgeFactor E G₂)]
      have he₀_not_diag : ¬ e₀.IsDiag :=
        H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he₀E)
      induction e₀ using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by
          intro h; subst h; exact he₀_not_diag (Sym2.mk_isDiag_iff.2 rfl)
        have hdiff : ∀ x : V → Ω,
            (∏ e ∈ E, edgeFactor (G₁ e) x e) - (∏ e ∈ E, edgeFactor (G₂ e) x e) =
            (∏ e ∈ E.erase s(a, b), edgeFactor (G₂ e) x e) *
              (U (c s(a, b)) (x a) (x b) - W (c s(a, b)) (x a) (x b)) := fun x ↦ by
          rw [← Finset.mul_prod_erase E _ he₀E, ← Finset.mul_prod_erase E _ he₀E]
          have hG12 : ∀ e ∈ E.erase s(a, b), edgeFactor (G₁ e) x e = edgeFactor (G₂ e) x e :=
            fun e he ↦ by
              have hne : e ≠ s(a, b) := Finset.ne_of_mem_erase he
              simp only [G₁, G₂, Finset.mem_insert, hne, false_or]
          rw [Finset.prod_congr rfl hG12]
          simp only [G₁, G₂, Finset.mem_insert_self, ite_true, he₀, ite_false, edgeFactor_mk]
          ring
        simp_rw [hdiff]
        exact abs_integral_single_edge_swap E G₂ (U (c s(a, b))) (W (c s(a, b))) hab
    calc
      |(∫ x : V → Ω, ∏ e ∈ E, edgeFactor (G₁ e) x e ∂(Measure.pi fun _ : V ↦ μ)) -
          (∫ x : V → Ω, ∏ e ∈ E, edgeFactor (W (c e)) x e ∂(Measure.pi fun _ : V ↦ μ))|
        ≤ |(∫ x : V → Ω, ∏ e ∈ E, edgeFactor (G₁ e) x e ∂(Measure.pi fun _ : V ↦ μ)) -
              (∫ x : V → Ω, ∏ e ∈ E, edgeFactor (G₂ e) x e ∂(Measure.pi fun _ : V ↦ μ))| +
          |(∫ x : V → Ω, ∏ e ∈ E, edgeFactor (G₂ e) x e ∂(Measure.pi fun _ : V ↦ μ)) -
              (∫ x : V → Ω, ∏ e ∈ E, edgeFactor (W (c e)) x e ∂(Measure.pi fun _ : V ↦ μ))| :=
          abs_sub_le _ _ _
      _ ≤ cutNorm μ ((U (c e₀)).toSymmKernel - (W (c e₀)).toSymmKernel) +
            ∑ e ∈ D, cutNorm μ ((U (c e)).toSymmKernel - (W (c e)).toSymmKernel) :=
          add_le_add hstep (ih hDsub)
      _ = ∑ e ∈ insert e₀ D, cutNorm μ ((U (c e)).toSymmKernel - (W (c e)).toSymmKernel) :=
          (Finset.sum_insert (f := fun e ↦
            cutNorm μ ((U (c e)).toSymmKernel - (W (c e)).toSymmKernel)) he₀).symm

section FintypeCounting

variable [Fintype S]

/-- **Same-carrier counting lemma in terms of the total layer cut norm.** -/
theorem abs_multiplexHomDensity_sub_le_sum_cutNorm {V : Type*} [Fintype V]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty})
    (U W : Multigraphon S Ω μ) :
    |multiplexHomDensity H c U - multiplexHomDensity H c W| ≤
      (Nat.card H.edgeSet : ℝ) *
        ∑ A : {A : Finset S // A.Nonempty},
          cutNorm μ ((U A).toSymmKernel - (W A).toSymmKernel) := by
  classical
  have h1 := abs_multiplexHomDensity_sub_le_sum_edge_cutNorm H c U W
  have h2 : ∑ e ∈ H.edgeFinset, cutNorm μ ((U (c e)).toSymmKernel - (W (c e)).toSymmKernel) ≤
      ∑ _e ∈ H.edgeFinset, ∑ A : {A : Finset S // A.Nonempty},
        cutNorm μ ((U A).toSymmKernel - (W A).toSymmKernel) :=
    Finset.sum_le_sum fun e _ ↦
      Finset.single_le_sum (f := fun A : {A : Finset S // A.Nonempty} ↦
        cutNorm μ ((U A).toSymmKernel - (W A).toSymmKernel))
        (fun _ _ ↦ cutNorm_nonneg μ _) (Finset.mem_univ (c e))
  have hcard : H.edgeFinset.card = Nat.card H.edgeSet := by
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at h2
  exact h1.trans h2

/-- **Cross-carrier counting lemma for multigraphons.**
For multigraphons `U` on `(Ω, μ)` and `W` on `(Ω', μ')`,
`|t(H, c; U) - t(H, c; W)| ≤ |E(H)| · δ_{□, S}(U, W)`. -/
theorem abs_multiplexHomDensity_sub_le_multigraphonCutDist {V : Type*} [Fintype V]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty})
    (U : Multigraphon S Ω μ) (W : Multigraphon S Ω' μ') :
    |multiplexHomDensity H c U - multiplexHomDensity H c W| ≤
      (Nat.card H.edgeSet : ℝ) * multigraphonCutDist U W := by
  have hcard_nonneg : (0 : ℝ) ≤ Nat.card H.edgeSet := Nat.cast_nonneg _
  by_cases h0 : (Nat.card H.edgeSet : ℝ) = 0
  · have hnat : Nat.card H.edgeSet = 0 := Nat.cast_eq_zero.1 h0
    have hbot : H = ⊥ := by
      classical
      have hempty : H.edgeFinset = ∅ := by
        rw [← Finset.card_eq_zero, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset,
          ← Nat.card_coe_set_eq]
        exact hnat
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro huv
      have hmem : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.2 huv
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    subst hbot
    simp [multiplexHomDensity_bot]
  · have hpos : (0 : ℝ) < Nat.card H.edgeSet := lt_of_le_of_ne hcard_nonneg (Ne.symm h0)
    rw [← div_le_iff₀' hpos]
    refine le_multigraphonCutDist U W fun π hπ ↦ ?_
    have := hπ.isProbabilityMeasure
    rw [div_le_iff₀' hpos]
    have hU := multiplexHomDensity_comap H c U (f := Prod.fst) hπ.measurePreserving_fst
    have hW := multiplexHomDensity_comap H c W (f := Prod.snd) hπ.measurePreserving_snd
    rw [← hU, ← hW]
    have hsame := abs_multiplexHomDensity_sub_le_sum_cutNorm H c
      (U.comap Prod.fst measurable_fst π) (W.comap Prod.snd measurable_snd π)
    refine hsame.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    congr 1
    ext p q
    simp [overlayDiff_apply]

/-- Edge-colored homomorphism density is Lipschitz for the joint cut-distance pseudometric. -/
theorem lipschitzWith_multiplexHomDensity {V : Type*} [Fintype V]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty}) :
    LipschitzWith (Nat.card H.edgeSet : ℝ≥0)
      (multiplexHomDensity (S := S) (Ω := Ω) (μ := μ) H c) := by
  refine LipschitzWith.of_dist_le_mul fun U W ↦ ?_
  rw [Real.dist_eq, NNReal.coe_natCast, Multigraphon.dist_eq_multigraphonCutDist]
  exact abs_multiplexHomDensity_sub_le_multigraphonCutDist H c U W

/-- Edge-colored homomorphism density descended to the cut-distance quotient
`MultigraphonSpace S Ω μ`. -/
def multiplexHomDensityOnSpace {V : Type*} [Fintype V]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty}) :
    MultigraphonSpace S Ω μ → ℝ :=
  SeparationQuotient.lift (multiplexHomDensity H c) fun _ _ h ↦
    (h.map (lipschitzWith_multiplexHomDensity H c).continuous).eq

theorem multiplexHomDensityOnSpace_def {V : Type*} [Fintype V]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty}) :
    multiplexHomDensityOnSpace (S := S) (Ω := Ω) (μ := μ) H c =
      SeparationQuotient.lift (multiplexHomDensity H c) fun _ _ h ↦
        (h.map (lipschitzWith_multiplexHomDensity H c).continuous).eq := by
  rfl

@[simp]
theorem multiplexHomDensityOnSpace_mk {V : Type*} [Fintype V]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty}) (W : Multigraphon S Ω μ) :
    multiplexHomDensityOnSpace H c (SeparationQuotient.mk W) = multiplexHomDensity H c W := by
  rw [multiplexHomDensityOnSpace_def, SeparationQuotient.lift_mk]

theorem multiplexHomDensityOnSpace_nonneg {V : Type*} [Fintype V]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty})
    (x : MultigraphonSpace S Ω μ) : 0 ≤ multiplexHomDensityOnSpace H c x := by
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x
  rw [multiplexHomDensityOnSpace_mk]
  exact multiplexHomDensity_nonneg H c W

theorem multiplexHomDensityOnSpace_le_one {V : Type*} [Fintype V]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty})
    (x : MultigraphonSpace S Ω μ) : multiplexHomDensityOnSpace H c x ≤ 1 := by
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk x
  rw [multiplexHomDensityOnSpace_mk]
  exact multiplexHomDensity_le_one H c W

theorem lipschitzWith_multiplexHomDensityOnSpace {V : Type*} [Fintype V]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty}) :
    LipschitzWith (Nat.card H.edgeSet : ℝ≥0)
      (multiplexHomDensityOnSpace (S := S) (Ω := Ω) (μ := μ) H c) := by
  refine LipschitzWith.of_dist_le_mul (SeparationQuotient.surjective_mk.forall₂.2 fun U W ↦ ?_)
  rw [multiplexHomDensityOnSpace_mk, multiplexHomDensityOnSpace_mk,
    dist_multigraphonSpace_mk_mk, Real.dist_eq, NNReal.coe_natCast]
  exact abs_multiplexHomDensity_sub_le_multigraphonCutDist H c U W

theorem continuous_multiplexHomDensityOnSpace {V : Type*} [Fintype V]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty}) :
    Continuous (multiplexHomDensityOnSpace (S := S) (Ω := Ω) (μ := μ) H c) :=
  (lipschitzWith_multiplexHomDensityOnSpace H c).continuous

/-- Bounded continuous function wrapper for `multiplexHomDensityOnSpace`. -/
def multiplexHomDensityBCF {V : Type*} [Fintype V]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty}) :
    MultigraphonSpace S Ω μ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨multiplexHomDensityOnSpace H c, continuous_multiplexHomDensityOnSpace H c⟩ 1 fun x y ↦ by
      change dist (multiplexHomDensityOnSpace H c x) (multiplexHomDensityOnSpace H c y) ≤ 1
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [multiplexHomDensityOnSpace_nonneg H c x,
              multiplexHomDensityOnSpace_le_one H c y],
        by linarith [multiplexHomDensityOnSpace_le_one H c x,
              multiplexHomDensityOnSpace_nonneg H c y]⟩

@[simp]
theorem multiplexHomDensityBCF_apply {V : Type*} [Fintype V]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty})
    (x : MultigraphonSpace S Ω μ) :
    multiplexHomDensityBCF H c x = multiplexHomDensityOnSpace H c x := by
  rfl

@[simp]
theorem multiplexHomDensity_unitIntervalRepr {V : Type*} [Fintype V]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty}) (W : Multigraphon S Ω μ) :
    multiplexHomDensity H c W.unitIntervalRepr = multiplexHomDensity H c W := by
  have h := abs_multiplexHomDensity_sub_le_multigraphonCutDist H c W.unitIntervalRepr W
  rw [Multigraphon.multigraphonCutDist_unitIntervalRepr_left, multigraphonCutDist_self,
    mul_zero] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

end FintypeCounting

/-! #### Finite multiplex homomorphism densities and closeness to injective density -/

/-- The **finite edge-colored homomorphism density** of `(H, c)` in a finite multiplex `G` on `W`:
proportion of all maps `φ : V → W` sending every edge `e = {a, b} ∈ E(H)` to an edge of
`multiplexInter G (c e).1`. -/
def multiplexHomDensityFin {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty})
    (G : S → SimpleGraph W) : ℝ :=
  (Nat.card {φ : V → W // ∀ a b, H.Adj a b →
      (multiplexInter G (c s(a, b)).1).Adj (φ a) (φ b)} : ℝ) /
    (Fintype.card W ^ Fintype.card V : ℝ)

/-- The **finite injective edge-colored homomorphism density** of `(H, c)` in a finite multiplex
`G` on `W`, normalized by the falling factorial `(|W|)_{|V|}`. -/
def multiplexInjHomDensity {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty})
    (G : S → SimpleGraph W) : ℝ :=
  (Nat.card {φ : V → W // Function.Injective φ ∧
      ∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj (φ a) (φ b)} : ℝ) /
    ((Fintype.card W).descFactorial (Fintype.card V) : ℝ)

theorem multiplexHomDensityFin_def {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty}) (G : S → SimpleGraph W) :
    multiplexHomDensityFin H c G =
      (Nat.card {φ : V → W // ∀ a b, H.Adj a b →
        (multiplexInter G (c s(a, b)).1).Adj (φ a) (φ b)} : ℝ) /
        (Fintype.card W ^ Fintype.card V : ℝ) := by
  rfl

theorem multiplexInjHomDensity_def {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty}) (G : S → SimpleGraph W) :
    multiplexInjHomDensity H c G =
      (Nat.card {φ : V → W // Function.Injective φ ∧
        ∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj (φ a) (φ b)} : ℝ) /
        ((Fintype.card W).descFactorial (Fintype.card V) : ℝ) := by
  rfl

theorem multiplexHomDensityFin_nonneg {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty}) (G : S → SimpleGraph W) :
    0 ≤ multiplexHomDensityFin H c G :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

theorem multiplexInjHomDensity_nonneg {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty}) (G : S → SimpleGraph W) :
    0 ≤ multiplexInjHomDensity H c G :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Finite-multiplex compatibility.** For any finite multiplex `G` on `Fin m` with `0 < m`,
the multigraphon edge-colored homomorphism density of `finiteMultiplexMultigraphon G` equals the
combinatorial finite density `multiplexHomDensityFin H c G`. -/
@[simp]
theorem multiplexHomDensity_finiteMultiplexMultigraphon {V : Type*} [Fintype V]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty})
    {m : ℕ} (hm : 0 < m) (G : S → SimpleGraph (Fin m)) :
    multiplexHomDensity H c (finiteMultiplexMultigraphon G) = multiplexHomDensityFin H c G := by
  classical
  have hprod : ∀ x : V → I,
      (∏ e ∈ H.edgeFinset, edgeFactor (finiteMultiplexMultigraphon G (c e)) x e) =
        if ∀ a b, H.Adj a b →
          ((multiplexInter G (c s(a, b)).1).map Fin.valEmbedding).Adj
            (TauCeti.unitInterval.cellIdx m (x a)) (TauCeti.unitInterval.cellIdx m (x b))
        then (1 : ℝ) else 0 := by
    intro x
    let p : Sym2 V → Prop := Sym2.lift
      ⟨fun a b ↦ ((multiplexInter G (c s(a, b)).1).map Fin.valEmbedding).Adj
          (TauCeti.unitInterval.cellIdx m (x a)) (TauCeti.unitInterval.cellIdx m (x b)),
        fun a b ↦ by
          dsimp only
          rw [Sym2.eq_swap]
          exact propext (SimpleGraph.adj_comm _ _ _)⟩
    have hfac : ∀ e : Sym2 V,
        edgeFactor (finiteMultiplexMultigraphon G (c e)) x e = if p e then 1 else 0 := fun e ↦ by
      induction e using Sym2.ind with
      | _ a b =>
        rw [edgeFactor_mk, finiteMultiplexMultigraphon_apply, finiteGraphGraphon_apply]
        exact if_congr (by simp only [p, Sym2.lift_mk]) rfl rfl
    have hp_iff : (∀ e ∈ H.edgeFinset, p e) ↔
        ∀ a b, H.Adj a b →
          ((multiplexInter G (c s(a, b)).1).map Fin.valEmbedding).Adj
            (TauCeti.unitInterval.cellIdx m (x a)) (TauCeti.unitInterval.cellIdx m (x b)) := by
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.forall, p, Sym2.lift_mk]
    rw [Finset.prod_congr rfl fun e _ ↦ hfac e, Finset.prod_boole]
    by_cases h : ∀ a b, H.Adj a b →
        ((multiplexInter G (c s(a, b)).1).map Fin.valEmbedding).Adj
          (TauCeti.unitInterval.cellIdx m (x a)) (TauCeti.unitInterval.cellIdx m (x b))
    · rw [ite_eq_left h, ite_eq_left (hp_iff.2 h)]
    · rw [ite_eq_right h, ite_eq_right fun hp ↦ h (hp_iff.1 hp)]
  have hmap_adj : ∀ (A : Finset S) (i j : Fin m),
      ((multiplexInter G A).map Fin.valEmbedding).Adj (i : ℕ) (j : ℕ) ↔
        (multiplexInter G A).Adj i j := fun A i j ↦ by
    simpa only [Fin.valEmbedding_apply] using
      (SimpleGraph.map_adj_apply (G := multiplexInter G A) (f := Fin.valEmbedding)
        (a := i) (b := j))
  have hsum : (∑ ψ : V → Fin m, if ∀ a b, H.Adj a b →
        ((multiplexInter G (c s(a, b)).1).map Fin.valEmbedding).Adj (ψ a : ℕ) (ψ b : ℕ)
      then (1 : ℝ) else 0) =
      (Nat.card {φ : V → Fin m // ∀ a b, H.Adj a b →
        (multiplexInter G (c s(a, b)).1).Adj (φ a) (φ b)} : ℝ) := by
    simp_rw [hmap_adj]
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpi : (∫ x : V → I,
        (if ∀ a b, H.Adj a b →
          ((multiplexInter G (c s(a, b)).1).map Fin.valEmbedding).Adj
            (TauCeti.unitInterval.cellIdx m (x a)) (TauCeti.unitInterval.cellIdx m (x b))
        then (1 : ℝ) else 0) ∂(Measure.pi fun _ : V ↦ (volume : Measure I))) =
      (∑ ψ : V → Fin m, if ∀ a b, H.Adj a b →
          ((multiplexInter G (c s(a, b)).1).map Fin.valEmbedding).Adj (ψ a : ℕ) (ψ b : ℕ)
        then (1 : ℝ) else 0) / (m : ℝ) ^ Fintype.card V := by
    simpa [smul_eq_mul, div_eq_inv_mul] using
      (TauCeti.unitInterval.integral_pi_comp_cellIdx_eq_inv_smul_sum (V := V) hm
        (fun ν : V → ℕ ↦ if ∀ a b, H.Adj a b →
          ((multiplexInter G (c s(a, b)).1).map Fin.valEmbedding).Adj (ν a) (ν b)
        then (1 : ℝ) else 0))
  rw [multiplexHomDensity_def, integral_congr_ae (ae_of_all _ hprod), hpi, hsum,
    multiplexHomDensityFin_def, Fintype.card_fin]

/-- **Closeness of all-map and injective finite edge-colored homomorphism densities.**
For every finite pattern `(H, c)` on `V` and every finite multiplex `G` on `W`,
`|t(H, c; G) - t₀(H, c; G)| ≤ C(|V|, 2) / |W|`. -/
theorem abs_multiplexHomDensityFin_sub_multiplexInjHomDensity_le
    {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph V) (c : Sym2 V → {A : Finset S // A.Nonempty}) (G : S → SimpleGraph W) :
    |multiplexHomDensityFin H c G - multiplexInjHomDensity H c G| ≤
      ((Fintype.card V).choose 2 : ℝ) / (Fintype.card W : ℝ) := by
  classical
  by_cases hW0 : Fintype.card W = 0
  · rw [multiplexHomDensityFin_def, multiplexInjHomDensity_def]
    by_cases hk0 : Fintype.card V = 0
    · have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp hk0
      have heq : {φ : V → W // Function.Injective φ ∧
          ∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj (φ a) (φ b)} ≃
          {φ : V → W // ∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj (φ a) (φ b)} :=
        { toFun := fun φ ↦ ⟨φ.1, φ.2.2⟩
          invFun := fun φ ↦ ⟨φ.1, fun a _ _ ↦ hV.elim a, φ.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heq, hk0, pow_zero, Nat.descFactorial_zero, Nat.cast_one]
      simp [hW0]
    · rw [hW0, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.pos_of_ne_zero hk0), Nat.cast_zero,
        zero_pow hk0]
      simp
  · have _ : 0 < Fintype.card W := Nat.pos_of_ne_zero hW0
    let _ : MeasurableSpace W := ⊤
    let A : Set (V → W) :=
      {φ | ∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj (φ a) (φ b)}
    let E : Set (V → W) := {φ | Function.Injective φ}
    have hE : Nat.card {φ : V → W // φ ∈ E} = (Fintype.card W).descFactorial (Fintype.card V) := by
      rw [← Fintype.card_subtype_injective (α := V) (β := W), ← Nat.card_eq_fintype_card]; rfl
    have hU : Nat.card (V → W) = Fintype.card W ^ Fintype.card V := by
      rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hleft := TauCeti.Probability.uniformOn_injective_le_add_choose_two_div (ι := V) (κ := W) A
    have hright :=
      TauCeti.Probability.uniformOn_univ_le_injective_add_choose_two_div (ι := V) (κ := W) A
    have hleftR :
        (Nat.card {φ : V → W // φ ∈ E ∩ A} : ℝ) / (Nat.card {φ : V → W // φ ∈ E} : ℝ) ≤
          (Nat.card {φ : V → W // φ ∈ Set.univ ∩ A} : ℝ) /
              (Nat.card {φ : V → W // φ ∈ Set.univ} : ℝ) +
            ((Fintype.card V).choose 2 : ℝ) / (Fintype.card W : ℝ) := by
      rw [← TauCeti.Probability.uniformOn_toReal E A,
        ← TauCeti.Probability.uniformOn_toReal Set.univ A]
      have h := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).2 hleft
      rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_div] at h
      simpa [E, ENNReal.toReal_natCast] using h
    have hrightR :
        (Nat.card {φ : V → W // φ ∈ Set.univ ∩ A} : ℝ) /
            (Nat.card {φ : V → W // φ ∈ Set.univ} : ℝ) ≤
          (Nat.card {φ : V → W // φ ∈ E ∩ A} : ℝ) / (Nat.card {φ : V → W // φ ∈ E} : ℝ) +
            ((Fintype.card V).choose 2 : ℝ) / (Fintype.card W : ℝ) := by
      rw [← TauCeti.Probability.uniformOn_toReal Set.univ A,
        ← TauCeti.Probability.uniformOn_toReal E A]
      have h := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).2 hright
      rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_div] at h
      simpa [E, ENNReal.toReal_natCast] using h
    have hU0 : Nat.card {φ : V → W // φ ∈ Set.univ} = Nat.card (V → W) :=
      Nat.card_congr (Equiv.Set.univ (V → W))
    have hUA : Nat.card {φ : V → W // φ ∈ Set.univ ∩ A} = Nat.card {φ : V → W // φ ∈ A} := by
      rw [Set.univ_inter]
    have hEA_eq : Nat.card {φ : V → W // φ ∈ E ∩ A} =
        Nat.card {φ : V → W // Function.Injective φ ∧
          ∀ a b, H.Adj a b → (multiplexInter G (c s(a, b)).1).Adj (φ a) (φ b)} := rfl
    have hA_eq : Nat.card {φ : V → W // φ ∈ A} =
        Nat.card {φ : V → W // ∀ a b, H.Adj a b →
          (multiplexInter G (c s(a, b)).1).Adj (φ a) (φ b)} := rfl
    rw [hUA, hU0, hE, hU, hEA_eq, hA_eq] at hleftR hrightR
    push_cast at hleftR hrightR
    rw [multiplexHomDensityFin_def, multiplexInjHomDensity_def, abs_le]
    exact ⟨by linarith [hleftR], by linarith [hrightR]⟩

end HomDensity

end PaperLib.DenseGraphLimits
