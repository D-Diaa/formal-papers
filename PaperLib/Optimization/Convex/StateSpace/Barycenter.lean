module

public import PaperLib.Optimization.Convex.StateSpace.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# State-Space Barycenters and Cantor Diagonal Subsequence Extraction

Barycenter maps on compact convex state spaces and Cantor diagonal subsequence extraction on
countable products of compact sets in first-countable topological spaces.

## Main definitions

* `PaperLib.Optimization.StateSpace.stateBarycenter`: barycenter of a Borel probability measure on
  a compact convex state space `K` in a finite-dimensional Hausdorff real TVS.
* `PaperLib.Optimization.StateSpace.prodStateBarycenter`: componentwise barycenter on a binary
  product `K_A × K_B` via marginalization.
* `PaperLib.Optimization.StateSpace.piStateBarycenter`: coordinatewise barycenter on a finite
  product `∀ i : Fin m, K i` via the `i`-th marginal.

## Main results

* `PaperLib.Optimization.StateSpace.evalState_stateBarycenter`,
  `PaperLib.Optimization.StateSpace.eval_stateBarycenter`,
  `PaperLib.Optimization.StateSpace.stateBarycenter_dirac`, and
  `PaperLib.Optimization.StateSpace.continuous_stateBarycenter`: affine characterization, Dirac
  evaluation, and weak-topology continuity of the barycenter map.
* `PaperLib.Optimization.StateSpace.prodStateBarycenter_def`,
  `PaperLib.Optimization.StateSpace.prodStateBarycenter_fst`,
  `PaperLib.Optimization.StateSpace.prodStateBarycenter_snd`, and
  `PaperLib.Optimization.StateSpace.continuous_prodStateBarycenter`: coordinate formulas and
  weak-topology continuity for binary product state spaces.
* `PaperLib.Optimization.StateSpace.piStateBarycenter_def`,
  `PaperLib.Optimization.StateSpace.piStateBarycenter_apply`, and
  `PaperLib.Optimization.StateSpace.continuous_piStateBarycenter`: coordinate evaluation and
  weak-topology continuity for finite product state spaces.
* `PaperLib.Optimization.StateSpace.exists_diagonal_subseq_tendsto`: Cantor diagonal subsequence
  extraction in countable products of compact sets in first-countable topological spaces.
* `PaperLib.Optimization.StateSpace.stateBarycenter_stdSimplex`: barycentric coordinate formula on
  `PaperLib.Optimization.StateSpace.stdSimplex`.

## References

* E. M. Alfsen, *Compact Convex Sets and Boundary Integrals*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete, Vol. 57, Springer, 1971. DOI: `10.1007/978-3-642-65009-3`.
* R. R. Phelps, *Lectures on Choquet's Theorem*, 2nd ed., Lecture Notes in Mathematics, Vol. 1757,
  Springer, 2001. DOI: `10.1007/b76887`.
* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley Series in Probability and
  Statistics, Wiley, 1999. DOI: `10.1002/9780470316962`.
* I. Namioka and R. R. Phelps, *Tensor products of compact convex sets*, Pacific J. Math. **31**
  (1969), 469–480. DOI: `10.2140/pjm.1969.31.469`.
* J. Barrett and M. Leifer, *The de Finetti theorem for test spaces*, New J. Phys. **11** (2009),
  033024. DOI: `10.1088/1367-2630/11/3/033024`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PaperLib.Optimization.StateSpace

/-! ### State-space barycenters -/

section Barycenter

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [FiniteDimensional ℝ X] [T2Space X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]

private noncomputable def barycenterFunctional (K : StateSpace X) [MeasurableSpace K]
    [BorelSpace K] (P : ProbabilityMeasure K) : StrongDual ℝ (AffineFun K) :=
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact'
  let L : AffineFun K →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x : K, f x ∂(P : Measure K)
      map_add' := fun f g ↦ integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun r f ↦ by
        simp only [AffineFun.smul_apply, RingHom.id_apply]
        exact integral_const_mul r fun x : K ↦ f x }
  ⟨L, L.continuous_of_finiteDimensional⟩

private lemma barycenterFunctional_apply (K : StateSpace X) [MeasurableSpace K] [BorelSpace K]
    (P : ProbabilityMeasure K) (f : AffineFun K) :
    barycenterFunctional K P f = ∫ x : K, f x ∂(P : Measure K) := rfl

private lemma barycenterFunctional_mem_range_evalState (K : StateSpace X) [MeasurableSpace K]
    [BorelSpace K] (P : ProbabilityMeasure K) :
    barycenterFunctional K P ∈ Set.range (evalState K) := by
  rw [range_evalState_eq_stateDualSlice]
  refine ⟨fun f hf ↦ integral_nonneg fun x ↦ hf x, ?_⟩
  rw [barycenterFunctional_apply]
  simp [AffineFun.unitEffect_apply, probReal_univ]

/-- The barycenter of a Borel probability measure `P` on a compact convex state space `K` in a
finite-dimensional Hausdorff real topological vector space, uniquely characterized by
`f (stateBarycenter K P) = ∫ x : K, f x ∂P` for every `f : AffineFun K`. -/
noncomputable def stateBarycenter (K : StateSpace X) [MeasurableSpace K] [BorelSpace K]
    (P : ProbabilityMeasure K) : K :=
  (barycenterFunctional_mem_range_evalState K P).choose

/-- Characterization of `PaperLib.Optimization.StateSpace.stateBarycenter` via evaluation
states. -/
theorem evalState_stateBarycenter (K : StateSpace X) [MeasurableSpace K] [BorelSpace K]
    (P : ProbabilityMeasure K) (f : AffineFun K) :
    evalState K (stateBarycenter K P) f = ∫ x : K, f x ∂(P : Measure K) :=
  DFunLike.congr_fun (barycenterFunctional_mem_range_evalState K P).choose_spec f

/-- Defining property of `PaperLib.Optimization.StateSpace.stateBarycenter`: every continuous
affine functional `f : AffineFun K` commutes with `stateBarycenter K P` and Bochner
integration. -/
@[simp]
theorem eval_stateBarycenter (K : StateSpace X) [MeasurableSpace K] [BorelSpace K]
    (P : ProbabilityMeasure K) (f : AffineFun K) :
    f (stateBarycenter K P) = ∫ x : K, f x ∂(P : Measure K) :=
  evalState_stateBarycenter K P f

/-- The barycenter of a Dirac probability measure concentrated at `x : K` is `x`. -/
@[simp]
theorem stateBarycenter_dirac (K : StateSpace X) [MeasurableSpace K] [BorelSpace K] (x : K) :
    stateBarycenter K (Measure.dirac x).toProbabilityMeasure = x := by
  apply evalState_injective_of_finiteDimensional K
  ext f
  rw [evalState_stateBarycenter]
  simp [evalState_apply]

/-- Continuity of `PaperLib.Optimization.StateSpace.stateBarycenter K` with respect to the weak
topology on `MeasureTheory.ProbabilityMeasure K`. -/
theorem continuous_stateBarycenter (K : StateSpace X) [MeasurableSpace K] [BorelSpace K] :
    Continuous (stateBarycenter K) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp K.isCompact'
  have hemb : Topology.IsClosedEmbedding (evalState K) :=
    (continuous_evalState K).isClosedEmbedding (evalState_injective_of_finiteDimensional K)
  rw [hemb.isInducing.continuous_iff]
  let b := Module.finBasis ℝ (AffineFun K)
  let coord : StrongDual ℝ (AffineFun K) ≃ₗ[ℝ]
      (Fin (Module.finrank ℝ (AffineFun K)) → ℝ) :=
    { toFun := fun φ i ↦ φ (b i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦
        let L : AffineFun K →ₗ[ℝ] ℝ :=
          { toFun := fun f ↦ ∑ i, c i * b.repr f i
            map_add' := fun f g ↦ by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun r f ↦ by
              simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring }
        ⟨L, L.continuous_of_finiteDimensional⟩
      left_inv := fun φ ↦ by
        ext f
        conv_rhs => rw [← b.sum_repr f]
        simp only [map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.coe_mk',
          LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      right_inv := fun c ↦ by ext i; simp [Finsupp.single_apply] }
  let hcoord : StrongDual ℝ (AffineFun K) ≃L[ℝ]
      (Fin (Module.finrank ℝ (AffineFun K)) → ℝ) :=
    coord.toContinuousLinearEquiv
  refine hcoord.toHomeomorph.isInducing.continuous_iff.mpr (continuous_pi_iff.mpr fun i ↦ ?_)
  refine (ProbabilityMeasure.continuous_integral_continuousMap (b i).toContinuousMap).congr ?_
  intro P
  change ∫ x : K, (b i) x ∂(P : Measure K) = evalState K (stateBarycenter K P) (b i)
  rw [evalState_stateBarycenter]

private lemma continuous_probabilityMeasure_map {α β : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β]
    [CompactSpace β] [MeasurableSpace β] [BorelSpace β] {g : α → β} (hg : Continuous g) :
    Continuous (fun P : ProbabilityMeasure α ↦ P.map g) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  intro f
  have hfun : (fun P : ProbabilityMeasure α ↦
      ∫ y : β, f y ∂((P.map g : ProbabilityMeasure β) : Measure β)) =
      fun P : ProbabilityMeasure α ↦
        ∫ x : α, (f.comp ⟨g, hg⟩) x ∂(P : Measure α) := by
    ext P
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hg.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  rw [hfun]
  exact ProbabilityMeasure.continuous_integral_continuousMap (f.comp ⟨g, hg⟩)

section ProductAndPiBarycenter

variable {X_A X_B : Type*}
  [AddCommGroup X_A] [Module ℝ X_A] [TopologicalSpace X_A]
  [FiniteDimensional ℝ X_A] [T2Space X_A] [IsTopologicalAddGroup X_A] [ContinuousSMul ℝ X_A]
  [AddCommGroup X_B] [Module ℝ X_B] [TopologicalSpace X_B]
  [FiniteDimensional ℝ X_B] [T2Space X_B] [IsTopologicalAddGroup X_B] [ContinuousSMul ℝ X_B]

/-- Barycenter of a Borel probability measure `P` on a binary product of state spaces `K_A × K_B`,
defined componentwise via marginalization onto `K_A` and `K_B`. -/
@[expose] noncomputable def prodStateBarycenter (K_A : StateSpace X_A) [MeasurableSpace K_A]
    [BorelSpace K_A] (K_B : StateSpace X_B) [MeasurableSpace K_B] [BorelSpace K_B]
    (P : ProbabilityMeasure (K_A × K_B)) : K_A × K_B :=
  (stateBarycenter K_A (P.map Prod.fst), stateBarycenter K_B (P.map Prod.snd))

/-- Explicit definition of `PaperLib.Optimization.StateSpace.prodStateBarycenter`. -/
theorem prodStateBarycenter_def (K_A : StateSpace X_A) [MeasurableSpace K_A] [BorelSpace K_A]
    (K_B : StateSpace X_B) [MeasurableSpace K_B] [BorelSpace K_B]
    (P : ProbabilityMeasure (K_A × K_B)) :
    prodStateBarycenter K_A K_B P =
      (stateBarycenter K_A (P.map Prod.fst), stateBarycenter K_B (P.map Prod.snd)) := rfl

/-- First coordinate of `PaperLib.Optimization.StateSpace.prodStateBarycenter`. -/
@[simp, grind =]
theorem prodStateBarycenter_fst (K_A : StateSpace X_A) [MeasurableSpace K_A] [BorelSpace K_A]
    (K_B : StateSpace X_B) [MeasurableSpace K_B] [BorelSpace K_B]
    (P : ProbabilityMeasure (K_A × K_B)) :
    (prodStateBarycenter K_A K_B P).1 = stateBarycenter K_A (P.map Prod.fst) := rfl

/-- Second coordinate of `PaperLib.Optimization.StateSpace.prodStateBarycenter`. -/
@[simp, grind =]
theorem prodStateBarycenter_snd (K_A : StateSpace X_A) [MeasurableSpace K_A] [BorelSpace K_A]
    (K_B : StateSpace X_B) [MeasurableSpace K_B] [BorelSpace K_B]
    (P : ProbabilityMeasure (K_A × K_B)) :
    (prodStateBarycenter K_A K_B P).2 = stateBarycenter K_B (P.map Prod.snd) := rfl

/-- Continuity of `PaperLib.Optimization.StateSpace.prodStateBarycenter K_A K_B` with respect
to the weak topology on `MeasureTheory.ProbabilityMeasure (K_A × K_B)`. -/
theorem continuous_prodStateBarycenter (K_A : StateSpace X_A) [MeasurableSpace K_A] [BorelSpace K_A]
    (K_B : StateSpace X_B) [MeasurableSpace K_B] [BorelSpace K_B]
    [OpensMeasurableSpace (K_A × K_B)] :
    Continuous (prodStateBarycenter K_A K_B) :=
  let _ : CompactSpace K_A := isCompact_iff_compactSpace.mp K_A.isCompact'
  let _ : CompactSpace K_B := isCompact_iff_compactSpace.mp K_B.isCompact'
  ((continuous_stateBarycenter K_A).comp (continuous_probabilityMeasure_map continuous_fst)).prodMk
    ((continuous_stateBarycenter K_B).comp (continuous_probabilityMeasure_map continuous_snd))

variable {m : ℕ} {Y : Fin m → Type*}
  [∀ i, AddCommGroup (Y i)] [∀ i, Module ℝ (Y i)] [∀ i, TopologicalSpace (Y i)]
  [∀ i, FiniteDimensional ℝ (Y i)] [∀ i, T2Space (Y i)]
  [∀ i, IsTopologicalAddGroup (Y i)] [∀ i, ContinuousSMul ℝ (Y i)]

/-- Barycenter of a Borel probability measure `P` on a finite product of state spaces
`∀ i : Fin m, K i`, defined coordinatewise via the `i`-th marginal of `P`. -/
@[expose] noncomputable def piStateBarycenter (K : ∀ i : Fin m, StateSpace (Y i))
    [∀ i, MeasurableSpace (K i)] [∀ i, BorelSpace (K i)]
    (P : ProbabilityMeasure (∀ i : Fin m, K i)) : ∀ i : Fin m, K i :=
  fun i ↦ stateBarycenter (K i) (P.map fun x : ∀ j : Fin m, K j ↦ x i)

/-- Explicit definition of `PaperLib.Optimization.StateSpace.piStateBarycenter`. -/
theorem piStateBarycenter_def (K : ∀ i : Fin m, StateSpace (Y i))
    [∀ i, MeasurableSpace (K i)] [∀ i, BorelSpace (K i)]
    (P : ProbabilityMeasure (∀ i : Fin m, K i)) :
    piStateBarycenter K P =
      fun i ↦ stateBarycenter (K i) (P.map fun x : ∀ j : Fin m, K j ↦ x i) := rfl

/-- Coordinate evaluation of `PaperLib.Optimization.StateSpace.piStateBarycenter`. -/
@[simp, grind =]
theorem piStateBarycenter_apply (K : ∀ i : Fin m, StateSpace (Y i))
    [∀ i, MeasurableSpace (K i)] [∀ i, BorelSpace (K i)]
    (P : ProbabilityMeasure (∀ i : Fin m, K i)) (i : Fin m) :
    piStateBarycenter K P i =
      stateBarycenter (K i) (P.map fun x : ∀ j : Fin m, K j ↦ x i) := rfl

/-- Continuity of `PaperLib.Optimization.StateSpace.piStateBarycenter K` with respect to the weak
topology on `MeasureTheory.ProbabilityMeasure (∀ i : Fin m, K i)`. -/
theorem continuous_piStateBarycenter (K : ∀ i : Fin m, StateSpace (Y i))
    [∀ i, MeasurableSpace (K i)] [∀ i, BorelSpace (K i)]
    [OpensMeasurableSpace (∀ i : Fin m, K i)] :
    Continuous (piStateBarycenter K) :=
  let _ : ∀ i, CompactSpace (K i) := fun i ↦ isCompact_iff_compactSpace.mp (K i).isCompact'
  continuous_pi fun i ↦
    (continuous_stateBarycenter (K i)).comp
      (continuous_probabilityMeasure_map (continuous_apply i))

end ProductAndPiBarycenter

end Barycenter

/-! ### Cantor diagonal subsequence extraction -/

section CantorDiagonal

private noncomputable def diagonalChain {E : ℕ → Type*} [∀ k, TopologicalSpace (E k)]
    [∀ k, FirstCountableTopology (E k)] {S : ∀ k : ℕ, Set (E k)} (hS : ∀ k, IsCompact (S k))
    {u : ℕ → ∀ k : ℕ, E k} (hu : ∀ n k, u n k ∈ S k) :
    ∀ k : ℕ, Σ' (zk : E k) (ψ : ℕ → ℕ),
      zk ∈ S k ∧ StrictMono ψ ∧ Tendsto (fun j ↦ u (ψ j) k) atTop (𝓝 zk)
  | 0 =>
    let h0 := (hS 0).tendsto_subseq (fun n ↦ hu n 0)
    ⟨h0.choose, h0.choose_spec.2.choose, h0.choose_spec.1,
      h0.choose_spec.2.choose_spec.1, h0.choose_spec.2.choose_spec.2⟩
  | k + 1 =>
    let prev := diagonalChain hS hu k
    let hk := (hS (k + 1)).tendsto_subseq (fun j ↦ hu (prev.2.1 j) (k + 1))
    ⟨hk.choose, prev.2.1 ∘ hk.choose_spec.2.choose, hk.choose_spec.1,
      prev.2.2.2.1.comp hk.choose_spec.2.choose_spec.1, hk.choose_spec.2.choose_spec.2⟩

private noncomputable def diagonalTail {E : ℕ → Type*} [∀ k, TopologicalSpace (E k)]
    [∀ k, FirstCountableTopology (E k)] {S : ∀ k : ℕ, Set (E k)} (hS : ∀ k, IsCompact (S k))
    {u : ℕ → ∀ k : ℕ, E k} (hu : ∀ n k, u n k ∈ S k) (k : ℕ) : ℕ → (ℕ → ℕ)
  | 0 => id
  | d + 1 =>
    let prev := diagonalChain hS hu (k + d)
    let hk := (hS (k + d + 1)).tendsto_subseq (fun j ↦ hu (prev.2.1 j) (k + d + 1))
    diagonalTail hS hu k d ∘ hk.choose_spec.2.choose

private lemma diagonalTail_strictMono {E : ℕ → Type*} [∀ k, TopologicalSpace (E k)]
    [∀ k, FirstCountableTopology (E k)] {S : ∀ k : ℕ, Set (E k)} (hS : ∀ k, IsCompact (S k))
    {u : ℕ → ∀ k : ℕ, E k} (hu : ∀ n k, u n k ∈ S k) (k d : ℕ) :
    StrictMono (diagonalTail hS hu k d) := by
  induction d with
  | zero => exact strictMono_id
  | succ d ih =>
    dsimp [diagonalTail]
    let prev := diagonalChain hS hu (k + d)
    let hk := (hS (k + d + 1)).tendsto_subseq (fun j ↦ hu (prev.2.1 j) (k + d + 1))
    exact ih.comp hk.choose_spec.2.choose_spec.1

private lemma diagonalChain_comp_diagonalTail {E : ℕ → Type*} [∀ k, TopologicalSpace (E k)]
    [∀ k, FirstCountableTopology (E k)] {S : ∀ k : ℕ, Set (E k)} (hS : ∀ k, IsCompact (S k))
    {u : ℕ → ∀ k : ℕ, E k} (hu : ∀ n k, u n k ∈ S k) (k d : ℕ) :
    (diagonalChain hS hu (k + d)).2.1 =
      (diagonalChain hS hu k).2.1 ∘ diagonalTail hS hu k d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (diagonalChain hS hu (k + d)).2.1 ∘ _ =
      ((diagonalChain hS hu k).2.1 ∘ diagonalTail hS hu k d) ∘ _
    exact congrArg (fun f : ℕ → ℕ ↦ f ∘ _) ih

/-- **Cantor diagonal subsequence extraction**: given a sequence of compact sets `S k ⊆ E k` in
first-countable topological spaces and a sequence `u n` with `u n k ∈ S k` for all `n, k`, there
exist a strictly monotone extraction `φ : ℕ → ℕ` and a limit point `z` with `z k ∈ S k` such that
`u (φ j) k → z k` as `j → ∞` for every `k : ℕ`. -/
theorem exists_diagonal_subseq_tendsto {E : ℕ → Type*} [∀ k, TopologicalSpace (E k)]
    [∀ k, FirstCountableTopology (E k)] (S : ∀ k : ℕ, Set (E k)) (hS : ∀ k, IsCompact (S k))
    (u : ℕ → ∀ k : ℕ, E k) (hu : ∀ n k, u n k ∈ S k) :
    ∃ (φ : ℕ → ℕ) (z : ∀ k : ℕ, E k),
      StrictMono φ ∧ (∀ k, z k ∈ S k) ∧
        ∀ k, Tendsto (fun j ↦ u (φ j) k) atTop (𝓝 (z k)) := by
  let ψ : ∀ k : ℕ, ℕ → ℕ := fun k ↦ (diagonalChain hS hu k).2.1
  have hψ_mono : ∀ k, StrictMono (ψ k) := fun k ↦ (diagonalChain hS hu k).2.2.2.1
  have hψ_step : ∀ k m, ψ k m ≤ ψ (k + 1) m := fun k m ↦ by
    let hk := (hS (k + 1)).tendsto_subseq (fun j ↦ hu (ψ k j) (k + 1))
    change ψ k m ≤ ψ k (hk.choose_spec.2.choose m)
    exact (hψ_mono k).monotone (hk.choose_spec.2.choose_spec.1.id_le m)
  have hψ_le : ∀ {a b : ℕ} (hab : a ≤ b) (m : ℕ), ψ a m ≤ ψ b m := by
    intro a b hab m
    induction hab with
    | refl => exact le_rfl
    | @step c hac ih => exact ih.trans (hψ_step c m)
  refine ⟨fun j ↦ ψ j j, fun k ↦ (diagonalChain hS hu k).1, ?_,
    fun k ↦ (diagonalChain hS hu k).2.2.1, fun k ↦ ?_⟩
  · refine strictMono_nat_of_lt_succ fun j ↦ ?_
    exact ((hψ_mono j) (Nat.lt_succ_self j)).trans_le (hψ_le (Nat.le_succ j) (j + 1))
  · let η : ℕ → ℕ := fun j ↦ if k ≤ j then diagonalTail hS hu k (j - k) j else j
    have hη_tendsto : Tendsto η atTop atTop :=
      tendsto_atTop_mono (fun j ↦ by
        dsimp [η]; split_ifs with hk
        · exact (diagonalTail_strictMono hS hu k (j - k)).id_le j
        · exact le_rfl) tendsto_id
    have hlim := ((diagonalChain hS hu k).2.2.2.2).comp hη_tendsto
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    dsimp [η, Function.comp_apply, ψ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    have hjd : k + (j - k) = j := Nat.add_sub_of_le hj
    have hchain := congrFun (diagonalChain_comp_diagonalTail hS hu k (j - k)) j
    rw [hjd] at hchain
    exact congrArg (fun n ↦ u n k) hchain.symm

end CantorDiagonal

/-! ### Non-degenerate standard simplex benchmark -/

section SimplexBenchmark

/-- Non-degenerate barycenter formula on `stdSimplex d`: the `i`-th barycentric coordinate of
`stateBarycenter (stdSimplex d) P` is the expected `i`-th coordinate under `P`. -/
theorem stateBarycenter_stdSimplex (d : ℕ) [NeZero d]
    (P : ProbabilityMeasure (stdSimplex d)) (i : Fin d) :
    (stateBarycenter (stdSimplex d) P).1 i =
      ∫ x : stdSimplex d, x.1 i ∂(P : Measure (stdSimplex d)) :=
  eval_stateBarycenter (stdSimplex d) P (stdSimplexCoord d i)

end SimplexBenchmark

end PaperLib.Optimization.StateSpace
