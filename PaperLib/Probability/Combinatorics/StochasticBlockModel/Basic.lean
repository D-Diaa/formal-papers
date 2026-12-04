module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous

import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.ConditionalProbability

/-!
# Symmetric Stochastic Block Model Measures and Conditional Laws

This module constructs the canonical finite-vertex symmetric stochastic block model (SBM) joint
probability measure `PaperLib.SimpleGraph.sbmMeasure` over latent community assignments
`z : V → κ` and simple graphs `G : SimpleGraph V`, together with its conditional laws and
symmetries:

1. **SBM edge probabilities and joint weights**: `PaperLib.SimpleGraph.sbmEdgeProb` assigns
   probability `p` to within-community pairs (`z u = z v`) and `q` to between-community pairs
   (`z u ≠ z v`), and `PaperLib.SimpleGraph.sbmWeight` defines the normalized joint probability
   weight over `(z, G)`.
2. **Joint SBM probability measure and disintegration**: `PaperLib.SimpleGraph.sbmMeasure V κ p q`
   on `(V → κ) × SimpleGraph V`, its event and singleton evaluations, probability measure instance,
   exact disintegration and expectation formulas (`PaperLib.SimpleGraph.integral_sbmMeasure`,
   `PaperLib.SimpleGraph.integral_sbmMeasure_snd`,
   `PaperLib.SimpleGraph.integral_sbmMeasure_cond_fst`), and reduction to
   `SimpleGraph.inhomogeneousRandomMeasure` and `G(V, q)` when `p = q`.
3. **Latent label distribution, mutual independence, and conditional cylinders**: uniform cylinder
   probabilities for latent labels, mutual independence of vertex community labels
   (`PaperLib.SimpleGraph.iIndepFun_label`), exact probabilities and non-nullity of
   same-community (`z u = z v`) and distinct-community (`z u ≠ z v`) pairs, conditional graph law
   given `z`, and two-sided conditional edge cylinders.
4. **Same- and distinct-community conditional laws and color-permutation invariance**: probability
   measure instances and exact conditional expectation formulas for
   `(sbmMeasure V κ p q)[|{x | x.1 u = x.1 v}]` and `(sbmMeasure V κ p q)[|{x | x.1 u ≠ x.1 v}]`,
   the measure-preserving community-permutation equivalence `PaperLib.SimpleGraph.sbmPairPerm`,
   and invariance of graph-only conditional laws under fixed endpoint color assignments.
5. **Non-vacuity witness**: an explicit `(Fin 3, Fin 2, 1, 0)` witness proving that the SBM
   graph marginal differs from every Erdős–Rényi law `G(Fin 3, p₀)`.

All public declarations live in `namespace PaperLib.SimpleGraph`.

## Main definitions

- `PaperLib.SimpleGraph.sbmEdgeProb`, `PaperLib.SimpleGraph.sbmWeight`,
  `PaperLib.SimpleGraph.sbmMeasure`, `PaperLib.SimpleGraph.sbmPairPerm`:
  symmetric block edge-probability assignment, normalized joint weight, joint SBM measure, and
  community-permutation measurable equivalence.

## Main results

- `PaperLib.SimpleGraph.sbmEdgeProb_def`, `PaperLib.SimpleGraph.sbmEdgeProb_mk`,
  `PaperLib.SimpleGraph.sbmEdgeProb_same`, `PaperLib.SimpleGraph.sbmEdgeProb_diff`,
  `PaperLib.SimpleGraph.sbmEdgeProb_eq_const_of_eq`, `PaperLib.SimpleGraph.sbmEdgeProb_comp_inj`,
  `PaperLib.SimpleGraph.sbmWeight_def`, `PaperLib.SimpleGraph.sbmWeight_nonneg`,
  `PaperLib.SimpleGraph.sum_sbmWeight_graph`, `PaperLib.SimpleGraph.sum_sbmWeight_eq_one`,
  `PaperLib.SimpleGraph.sbmWeight_comp_equiv`.
- `PaperLib.SimpleGraph.sbmMeasure_def`, `PaperLib.SimpleGraph.sbmMeasure_apply`,
  `PaperLib.SimpleGraph.sbmMeasure_apply_finset`, `PaperLib.SimpleGraph.sbmMeasure_singleton`,
  `PaperLib.SimpleGraph.sbmMeasure_real_singleton`,
  `PaperLib.SimpleGraph.instIsProbabilityMeasureSbmMeasure`,
  `PaperLib.SimpleGraph.integral_sbmMeasure`, `PaperLib.SimpleGraph.integral_sbmMeasure_snd`,
  `PaperLib.SimpleGraph.integral_sbmMeasure_cond_fst`,
  `PaperLib.SimpleGraph.sbmMeasure_map_snd_const`,
  `PaperLib.SimpleGraph.sbmMeasure_map_snd_const_eq_binomialRandom`.
- `PaperLib.SimpleGraph.sbmMeasure_label_singleton`,
  `PaperLib.SimpleGraph.sbmMeasure_real_label_singleton`,
  `PaperLib.SimpleGraph.sbmMeasure_real_label_restrict`,
  `PaperLib.SimpleGraph.iIndepFun_label`,
  `PaperLib.SimpleGraph.sbmMeasure_label_eq_same`,
  `PaperLib.SimpleGraph.sbmMeasure_real_label_eq_same`,
  `PaperLib.SimpleGraph.sbmMeasure_label_eq_diff`,
  `PaperLib.SimpleGraph.sbmMeasure_real_label_eq_diff`,
  `PaperLib.SimpleGraph.sbmMeasure_label_eq_same_ne_zero`,
  `PaperLib.SimpleGraph.sbmMeasure_label_eq_diff_ne_zero`,
  `PaperLib.SimpleGraph.sbmMeasure_cond_label_map_snd`,
  `PaperLib.SimpleGraph.sbmMeasure_cond_label_cylinder`,
  `PaperLib.SimpleGraph.sbmMeasure_cond_label_real_cylinder`,
  `PaperLib.SimpleGraph.sbmMeasure_cond_label_edge_mem`,
  `PaperLib.SimpleGraph.sbmMeasure_cond_label_real_edge_mem`.
- `PaperLib.SimpleGraph.isProbabilityMeasure_sbmMeasure_cond_same`,
  `PaperLib.SimpleGraph.isProbabilityMeasure_sbmMeasure_cond_ne`,
  `PaperLib.SimpleGraph.integral_sbmMeasure_cond_same`,
  `PaperLib.SimpleGraph.integral_sbmMeasure_cond_ne`,
  `PaperLib.SimpleGraph.sbmPairPerm_apply`, `PaperLib.SimpleGraph.sbmPairPerm_symm_apply`,
  `PaperLib.SimpleGraph.sbmPairPerm_refl`, `PaperLib.SimpleGraph.sbmPairPerm_trans`,
  `PaperLib.SimpleGraph.measurePreserving_sbmPairPerm`,
  `PaperLib.SimpleGraph.sbmMeasure_cond_eq_pair_map_snd`,
  `PaperLib.SimpleGraph.sbmMeasure_cond_ne_pair_map_snd`.
- `PaperLib.SimpleGraph.exists_sbmMeasure_map_snd_ne_binomialRandom`.

## References

- E. Abbe, *Community Detection and Stochastic Block Models*, Foundations and Trends in
  Communications and Information Theory 14 (2018), Now Publishers,
  doi:10.1561/9781680834772.
- B. Bollobás, *Random Graphs*, 2nd ed., Cambridge University Press, 2001,
  doi:10.1017/cbo9780511814068.
- B. Karrer and M. E. J. Newman, *Stochastic blockmodels and community structure in networks*,
  Physical Review E 83 (2011), 016107, doi:10.1103/physreve.83.016107.
- A. Decelle, F. Krzakala, C. Moore, and L. Zdeborová, *Asymptotic analysis of the stochastic
  block model for modular networks and its algorithmic applications*, Physical Review E 84 (2011),
  066106, doi:10.1103/physreve.84.066106.
- J. Lei and A. Rinaldo, *Consistency of spectral clustering in stochastic block models*,
  The Annals of Statistics 43 (2015), 215–237, doi:10.1214/14-aos1274.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. SBM edge probabilities and joint weights -/

section EdgeProbAndWeights

/-- Edge-probability assignment on `Sym2 V` for a symmetric stochastic block model with community
labels `z : V → κ`, within-community probability `p`, and between-community probability `q`. -/
@[expose]
def sbmEdgeProb {V κ : Type*} [DecidableEq κ] (p q : unitInterval) (z : V → κ) :
    Sym2 V → unitInterval :=
  Sym2.lift ⟨fun u v ↦ if z u = z v then p else q, fun u v ↦ by simp [eq_comm]⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.sbmEdgeProb`. -/
theorem sbmEdgeProb_def {V κ : Type*} [DecidableEq κ] (p q : unitInterval) (z : V → κ) :
    sbmEdgeProb p q z =
      Sym2.lift ⟨fun u v ↦ if z u = z v then p else q, fun u v ↦ by simp [eq_comm]⟩ := rfl

/-- Evaluation of `sbmEdgeProb p q z` on an unordered vertex pair `s(u, v)`. -/
@[simp, grind =]
theorem sbmEdgeProb_mk {V κ : Type*} [DecidableEq κ] (p q : unitInterval) (z : V → κ)
    (u v : V) :
    sbmEdgeProb p q z s(u, v) = if z u = z v then p else q := rfl

/-- Within-community edge probability: `sbmEdgeProb p q z s(u, v) = p` when `z u = z v`. -/
theorem sbmEdgeProb_same {V κ : Type*} [DecidableEq κ] (p q : unitInterval) {z : V → κ}
    {u v : V} (h : z u = z v) :
    sbmEdgeProb p q z s(u, v) = p := by simp [h]

/-- Between-community edge probability: `sbmEdgeProb p q z s(u, v) = q` when `z u ≠ z v`. -/
theorem sbmEdgeProb_diff {V κ : Type*} [DecidableEq κ] (p q : unitInterval) {z : V → κ}
    {u v : V} (h : z u ≠ z v) :
    sbmEdgeProb p q z s(u, v) = q := by simp [h]

/-- When `p = q`, `sbmEdgeProb p q z` reduces to the constant assignment `fun _ ↦ q`. -/
theorem sbmEdgeProb_eq_const_of_eq {V κ : Type*} [DecidableEq κ] {p q : unitInterval}
    (hpq : p = q) (z : V → κ) :
    sbmEdgeProb p q z = fun _ ↦ q := by
  subst hpq
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp

/-- Post-composing `z` with an injective community relabelling `σ : κ → κ'` preserves
`sbmEdgeProb p q`. -/
theorem sbmEdgeProb_comp_inj {V κ κ' : Type*} [DecidableEq κ] [DecidableEq κ']
    (p q : unitInterval) (z : V → κ) {σ : κ → κ'} (hσ : Function.Injective σ) :
    sbmEdgeProb p q (σ ∘ z) = sbmEdgeProb p q z := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp [hσ.eq_iff]

/-- Joint probability weight of a community assignment `z : V → κ` and graph `G : SimpleGraph V`
under the symmetric stochastic block model. -/
noncomputable def sbmWeight {V κ : Type*} [Fintype V] [Fintype κ]
    (p q : unitInterval) (z : V → κ) (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decEq κ
  ((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹ * inhomogeneousWeight (sbmEdgeProb p q z) G

/-- Definitional product formula for `PaperLib.SimpleGraph.sbmWeight` under any
`[DecidableEq κ]`. -/
theorem sbmWeight_def {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    (p q : unitInterval) (z : V → κ) (G : SimpleGraph V) :
    sbmWeight p q z G =
      ((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹ * inhomogeneousWeight (sbmEdgeProb p q z) G := by
  have hp : @sbmEdgeProb V κ (Classical.decEq κ) p q z = sbmEdgeProb p q z := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    by_cases h : z u = z v <;> simp [h]
  rw [sbmWeight, hp]

/-- Every joint SBM weight is nonnegative. -/
theorem sbmWeight_nonneg {V κ : Type*} [Fintype V] [Fintype κ]
    (p q : unitInterval) (z : V → κ) (G : SimpleGraph V) :
    0 ≤ sbmWeight p q z G := by
  classical
  rw [sbmWeight_def]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
    (inhomogeneousWeight_nonneg _ G)

/-- Summing `sbmWeight p q z G` over all graphs `G` recovers the uniform label weight
`((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹`. -/
theorem sum_sbmWeight_graph {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    (p q : unitInterval) (z : V → κ) :
    ∑ G : SimpleGraph V, sbmWeight p q z G = ((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹ := by
  classical
  simp_rw [sbmWeight_def, ← Finset.mul_sum, sum_inhomogeneousWeight_eq_one, mul_one]

/-- When `κ` is nonempty, `sbmWeight p q z G` sums to `1` over all `(z, G)`. -/
@[simp]
theorem sum_sbmWeight_eq_one {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [Nonempty κ]
    (p q : unitInterval) :
    ∑ z : V → κ, ∑ G : SimpleGraph V, sbmWeight p q z G = 1 := by
  simp_rw [sum_sbmWeight_graph, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    nsmul_eq_mul, Nat.cast_pow]
  exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- Community-permutation invariance of `sbmWeight`. -/
theorem sbmWeight_comp_equiv {V κ : Type*} [Fintype V] [Fintype κ]
    (p q : unitInterval) (σ : Equiv.Perm κ) (z : V → κ) (G : SimpleGraph V) :
    sbmWeight p q (σ ∘ z) G = sbmWeight p q z G := by
  classical
  rw [sbmWeight_def, sbmWeight_def, sbmEdgeProb_comp_inj p q z σ.injective]

end EdgeProbAndWeights

/-! ### 2. Joint SBM probability measure and disintegration -/

section JointMeasure

/-- Canonical joint probability measure on `(V → κ) × SimpleGraph V` for the symmetric stochastic
block model with finite vertex type `V`, finite community type `κ`, within-community edge
probability `p`, and between-community edge probability `q`. -/
noncomputable def sbmMeasure (V κ : Type*) [Fintype V] [Fintype κ] [MeasurableSpace κ]
    (p q : unitInterval) : Measure ((V → κ) × SimpleGraph V) :=
  let _ := Classical.decEq V
  ∑ x : (V → κ) × SimpleGraph V, ENNReal.ofReal (sbmWeight p q x.1 x.2) • Measure.dirac x

/-- Definitional sum-of-Diracs unfolding of `PaperLib.SimpleGraph.sbmMeasure`. -/
theorem sbmMeasure_def (V κ : Type*) [Fintype V] [DecidableEq V] [Fintype κ] [MeasurableSpace κ]
    (p q : unitInterval) :
    sbmMeasure V κ p q =
      ∑ x : (V → κ) × SimpleGraph V,
        ENNReal.ofReal (sbmWeight p q x.1 x.2) • Measure.dirac x := by
  unfold sbmMeasure
  exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl

private lemma sbmMeasure_apply_of_measurableSet {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] [MeasurableSpace κ] (p q : unitInterval)
    {A : Set ((V → κ) × SimpleGraph V)} (hmA : MeasurableSet A) :
    sbmMeasure V κ p q A =
      ∑ x : (V → κ) × SimpleGraph V,
        A.indicator (fun x ↦ ENNReal.ofReal (sbmWeight p q x.1 x.2)) x := by
  rw [sbmMeasure_def, sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' x hmA]
  by_cases hx : x ∈ A <;> simp [hx]

/-- Exact `ℝ≥0∞` evaluation of `sbmMeasure V κ p q` on any subset `A` when `κ` has measurable
singletons. -/
theorem sbmMeasure_apply (V κ : Type*) [Fintype V] [DecidableEq V] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval)
    (A : Set ((V → κ) × SimpleGraph V)) :
    sbmMeasure V κ p q A =
      ∑ x : (V → κ) × SimpleGraph V,
        A.indicator (fun x ↦ ENNReal.ofReal (sbmWeight p q x.1 x.2)) x :=
  sbmMeasure_apply_of_measurableSet p q (Set.toFinite A).measurableSet

/-- Exact `ℝ≥0∞` evaluation of `sbmMeasure V κ p q` on a finset `s` of `(z, G)` pairs. -/
theorem sbmMeasure_apply_finset (V κ : Type*) [Fintype V] [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (p q : unitInterval)
    (s : Finset ((V → κ) × SimpleGraph V)) :
    sbmMeasure V κ p q (s : Set ((V → κ) × SimpleGraph V)) =
      ∑ x ∈ s, ENNReal.ofReal (sbmWeight p q x.1 x.2) := by
  classical
  rw [sbmMeasure_apply]
  simp [Set.indicator_apply]

/-- Singleton `ℝ≥0∞` point mass of `sbmMeasure V κ p q` at `x : (V → κ) × SimpleGraph V`. -/
@[simp]
theorem sbmMeasure_singleton (V κ : Type*) [Fintype V] [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (p q : unitInterval) (x : (V → κ) × SimpleGraph V) :
    sbmMeasure V κ p q {x} = ENNReal.ofReal (sbmWeight p q x.1 x.2) := by
  classical
  rw [sbmMeasure_apply]
  simp [Set.indicator_apply]

/-- Singleton real point mass of `sbmMeasure V κ p q` at `x : (V → κ) × SimpleGraph V`. -/
@[simp]
theorem sbmMeasure_real_singleton (V κ : Type*) [Fintype V] [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (p q : unitInterval) (x : (V → κ) × SimpleGraph V) :
    (sbmMeasure V κ p q).real {x} = sbmWeight p q x.1 x.2 := by
  rw [measureReal_def, sbmMeasure_singleton, ENNReal.toReal_ofReal (sbmWeight_nonneg p q x.1 x.2)]

/-- `sbmMeasure V κ p q` is always a finite measure. -/
instance instIsFiniteMeasureSbmMeasure (V κ : Type*) [Fintype V] [Fintype κ]
    [MeasurableSpace κ] (p q : unitInterval) :
    IsFiniteMeasure (sbmMeasure V κ p q) := by
  classical
  refine ⟨?_⟩
  rw [sbmMeasure_apply_of_measurableSet p q MeasurableSet.univ]
  simp only [Set.indicator_univ]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-- When `κ` is nonempty, `sbmMeasure V κ p q` is a probability measure. -/
instance instIsProbabilityMeasureSbmMeasure (V κ : Type*) [Fintype V] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] (p q : unitInterval) :
    IsProbabilityMeasure (sbmMeasure V κ p q) := by
  classical
  refine ⟨?_⟩
  rw [sbmMeasure_apply_of_measurableSet p q MeasurableSet.univ]
  simp only [Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ sbmWeight_nonneg p q x.1 x.2),
    Fintype.sum_prod_type, sum_sbmWeight_eq_one, ENNReal.ofReal_one]

private lemma card_fun_pos_of_nonempty_fun {V κ : Type*} [Fintype V] [Fintype κ]
    (h : Nonempty (V → κ)) :
    0 < (Fintype.card κ : ℝ) ^ Fintype.card V := by
  by_cases hV : IsEmpty V
  · simp [Fintype.card_eq_zero]
  · obtain ⟨v⟩ := not_isEmpty_iff.mp hV
    obtain ⟨z⟩ := h
    have _ : Nonempty κ := ⟨z v⟩
    exact pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _

private lemma sbmMeasure_label_mem_finset {V κ : Type*} [Fintype V] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval)
    (S : Finset (V → κ)) :
    sbmMeasure V κ p q {x | x.1 ∈ S} =
      ENNReal.ofReal ((S.card : ℝ) * ((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹) := by
  classical
  rw [sbmMeasure_apply]
  have hsum : ∑ x : (V → κ) × SimpleGraph V,
        ({x : (V → κ) × SimpleGraph V | x.1 ∈ S}).indicator
          (fun x ↦ ENNReal.ofReal (sbmWeight p q x.1 x.2)) x =
      ∑ z ∈ S, ∑ G : SimpleGraph V, ENNReal.ofReal (sbmWeight p q z G) := by
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ z : V → κ,
        ∑ G : SimpleGraph V,
            ({x : (V → κ) × SimpleGraph V | x.1 ∈ S}).indicator
              (fun x ↦ ENNReal.ofReal (sbmWeight p q x.1 x.2)) (z, G) =
          if z ∈ S then ∑ G : SimpleGraph V, ENNReal.ofReal (sbmWeight p q z G) else 0 := by
      intro z
      by_cases hz : z ∈ S
      · simp [hz]
      · simp [hz]
    simp_rw [hsplit, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum]
  have hinner : ∀ z : V → κ,
      ∑ G : SimpleGraph V, ENNReal.ofReal (sbmWeight p q z G) =
        ENNReal.ofReal (((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹) := fun z ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun G _ ↦ sbmWeight_nonneg p q z G),
      sum_sbmWeight_graph]
  simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

private lemma integral_sbmMeasure_sum_pair {V κ E : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p q : unitInterval) (f : (V → κ) × SimpleGraph V → E) :
    ∫ x, f x ∂(sbmMeasure V κ p q) =
      ∑ x : (V → κ) × SimpleGraph V, sbmWeight p q x.1 x.2 • f x := by
  rw [sbmMeasure_def, integral_finsetSum_measure (fun x _ ↦
    (Integrable.of_finite (μ := Measure.dirac x)).smul_measure ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sbmWeight_nonneg p q x.1 x.2)]

/-- Disintegration formula for `sbmMeasure V κ p q`: integrating any function `f` on
`(V → κ) × SimpleGraph V` averages the conditional expectations under
`inhomogeneousRandomMeasure V (sbmEdgeProb p q z)` uniformly over all `z : V → κ`. -/
theorem integral_sbmMeasure {V κ E : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : unitInterval) (f : (V → κ) × SimpleGraph V → E) :
    ∫ x, f x ∂(sbmMeasure V κ p q) =
      ((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹ •
        ∑ z : V → κ, ∫ G, f (z, G) ∂(inhomogeneousRandomMeasure V (sbmEdgeProb p q z)) := by
  by_cases hE : CompleteSpace E
  · rw [integral_sbmMeasure_sum_pair, Fintype.sum_prod_type]
    have hinner : ∀ z : V → κ,
        ∑ G : SimpleGraph V, sbmWeight p q z G • f (z, G) =
          ((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹ •
            ∫ G, f (z, G) ∂(inhomogeneousRandomMeasure V (sbmEdgeProb p q z)) := by
      intro z
      rw [inhomogeneousRandomMeasure_def, integral_finsetSum_measure (fun G _ ↦
        (Integrable.of_finite (μ := Measure.dirac G)).smul_measure ENNReal.ofReal_ne_top),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      rw [integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (inhomogeneousWeight_nonneg _ G), sbmWeight_def, mul_smul]
    simp_rw [hinner, ← Finset.smul_sum]
  · simp [integral_of_not_completeSpace hE]

/-- Disintegration formula for the graph marginal `(sbmMeasure V κ p q).map Prod.snd`. -/
theorem integral_sbmMeasure_snd {V κ E : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    [DecidableEq κ] [MeasurableSpace κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : unitInterval) (f : SimpleGraph V → E) :
    ∫ G, f G ∂((sbmMeasure V κ p q).map Prod.snd) =
      ((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹ •
        ∑ z : V → κ, ∫ G, f G ∂(inhomogeneousRandomMeasure V (sbmEdgeProb p q z)) := by
  have hmap : (sbmMeasure V κ p q).map Prod.snd =
      ∑ z : V → κ,
        ENNReal.ofReal (((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹) •
          inhomogeneousRandomMeasure V (sbmEdgeProb p q z) := by
    refine Measure.ext_of_singleton fun G ↦ ?_
    rw [Measure.map_apply measurable_snd (measurableSet_singleton G),
      sbmMeasure_apply_of_measurableSet p q ((measurableSet_singleton G).preimage measurable_snd),
      sum_apply, Fintype.sum_prod_type]
    have hpre : ∀ z : V → κ,
        ∑ G' : SimpleGraph V,
            (Prod.snd ⁻¹' ({G} : Set (SimpleGraph V))).indicator
              (fun x ↦ ENNReal.ofReal (sbmWeight p q x.1 x.2)) (z, G') =
          ENNReal.ofReal (sbmWeight p q z G) := fun z ↦ by
      rw [Finset.sum_eq_single G]
      · simp
      · intro G' _ hG'; simp [hG']
      · intro h; exact (h (Finset.mem_univ G)).elim
    simp_rw [hpre]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [smul_apply, smul_eq_mul, inhomogeneousRandomMeasure_singleton, sbmWeight_def,
      ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))]
  have hcard_nn : 0 ≤ ((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹ :=
    inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)
  rw [hmap, integral_finsetSum_measure (fun z _ ↦
    (Integrable.of_finite (μ := inhomogeneousRandomMeasure V (sbmEdgeProb p q z))).smul_measure
      ENNReal.ofReal_ne_top),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal hcard_nn]

/-- Disintegration formula for `sbmMeasure V κ p q` conditioned on `{x | x.1 ∈ S}` for any
nonempty finset `S` of community labelings. -/
theorem integral_sbmMeasure_cond_fst {V κ E : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : unitInterval) {S : Finset (V → κ)} (hS : S.Nonempty)
    (f : (V → κ) × SimpleGraph V → E) :
    ∫ x, f x ∂((sbmMeasure V κ p q)[|{x | x.1 ∈ S}]) =
      (S.card : ℝ)⁻¹ •
        ∑ z ∈ S, ∫ G, f (z, G) ∂(inhomogeneousRandomMeasure V (sbmEdgeProb p q z)) := by
  classical
  have hScard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  obtain ⟨z₀, _⟩ := hS
  have hne : Nonempty (V → κ) := ⟨z₀⟩
  have hcard_pos : 0 < (Fintype.card κ : ℝ) ^ Fintype.card V :=
    card_fun_pos_of_nonempty_fun hne
  have hmass : sbmMeasure V κ p q {x | x.1 ∈ S} =
      ENNReal.ofReal ((S.card : ℝ) * ((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹) :=
    sbmMeasure_label_mem_finset p q S
  have hmS : MeasurableSet {x : (V → κ) × SimpleGraph V | x.1 ∈ S} :=
    (Set.toFinite _).measurableSet
  rw [ProbabilityTheory.cond, integral_smul_measure, hmass, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (mul_nonneg hScard_pos.le (inv_nonneg.mpr hcard_pos.le)), mul_inv,
    inv_inv, ← integral_indicator hmS, integral_sbmMeasure, smul_smul, mul_assoc ((S.card : ℝ)⁻¹),
    mul_inv_cancel₀ hcard_pos.ne', mul_one]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hind : ∀ G : SimpleGraph V,
        ({x : (V → κ) × SimpleGraph V | x.1 ∈ S}).indicator f (z, G) = f (z, G) := fun G ↦
      Set.indicator_of_mem (show (z, G) ∈ {x : (V → κ) × SimpleGraph V | x.1 ∈ S} from hz) f
    simp_rw [hind]
  · intro z _ hzS
    have hind : ∀ G : SimpleGraph V,
        ({x : (V → κ) × SimpleGraph V | x.1 ∈ S}).indicator f (z, G) = 0 := fun G ↦
      Set.indicator_of_notMem (show (z, G) ∉ {x : (V → κ) × SimpleGraph V | x.1 ∈ S} from hzS) f
    simp_rw [hind, integral_zero]

/-- Homogeneous reduction: when `p = q`, the graph marginal `(sbmMeasure V κ q q).map Prod.snd`
coincides with `inhomogeneousRandomMeasure V (fun _ ↦ q)`. -/
theorem sbmMeasure_map_snd_const (V κ : Type*) [Fintype V] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] (q : unitInterval) :
    (sbmMeasure V κ q q).map Prod.snd = inhomogeneousRandomMeasure V (fun _ ↦ q) := by
  classical
  refine Measure.ext_of_singleton fun G ↦ ?_
  rw [Measure.map_apply measurable_snd (measurableSet_singleton G),
    sbmMeasure_apply_of_measurableSet q q ((measurableSet_singleton G).preimage measurable_snd),
    Fintype.sum_prod_type]
  have hpre : ∀ z : V → κ,
      ∑ G' : SimpleGraph V,
          (Prod.snd ⁻¹' ({G} : Set (SimpleGraph V))).indicator
            (fun x ↦ ENNReal.ofReal (sbmWeight q q x.1 x.2)) (z, G') =
        ENNReal.ofReal
          (((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹ *
            inhomogeneousWeight (fun _ ↦ q) G) := fun z ↦ by
    rw [Finset.sum_eq_single G]
    · simp [sbmWeight_def, sbmEdgeProb_eq_const_of_eq rfl z]
    · intro G' _ hG'; simp [hG']
    · intro h; exact (h (Finset.mem_univ G)).elim
  have hk : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [hpre, Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hk), one_mul,
    inhomogeneousRandomMeasure_singleton]

/-- Homogeneous reduction to Erdős–Rényi: when `p = q`, `(sbmMeasure V κ q q).map Prod.snd`
coincides with Mathlib's `G(V, q)`. -/
theorem sbmMeasure_map_snd_const_eq_binomialRandom (V κ : Type*) [Fintype V] [Fintype κ]
    [Nonempty κ] [MeasurableSpace κ] (q : unitInterval) :
    (sbmMeasure V κ q q).map Prod.snd = G(V, q) := by
  rw [sbmMeasure_map_snd_const, inhomogeneousRandomMeasure_const_eq_binomialRandom]

end JointMeasure

/-! ### 3. Latent label distribution, independence, and conditional cylinders -/

section LatentLabelsAndConditionals

/-- Exact `ℝ≥0∞` marginal probability of a single community assignment `z : V → κ`. -/
theorem sbmMeasure_label_singleton {V κ : Type*} [Fintype V] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval) (z : V → κ) :
    sbmMeasure V κ p q {x | x.1 = z} =
      ENNReal.ofReal (((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹) := by
  classical
  have heq : {x : (V → κ) × SimpleGraph V | x.1 = z} = {x | x.1 ∈ ({z} : Finset (V → κ))} := by
    ext x; simp
  rw [heq, sbmMeasure_label_mem_finset]
  simp

/-- Exact real marginal probability of a single community assignment `z : V → κ`. -/
theorem sbmMeasure_real_label_singleton {V κ : Type*} [Fintype V] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval) (z : V → κ) :
    (sbmMeasure V κ p q).real {x | x.1 = z} = ((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹ := by
  rw [measureReal_def, sbmMeasure_label_singleton,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))]

/-- Exact real marginal probability that the latent community assignment matches `z₀` on a
finset `S : Finset V`: `(sbmMeasure V κ p q).real {x | ∀ v ∈ S, x.1 v = z₀ v} = |κ|⁻¹ ^ |S|`. -/
theorem sbmMeasure_real_label_restrict {V κ : Type*} [Fintype V] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval)
    (S : Finset V) (z₀ : V → κ) :
    (sbmMeasure V κ p q).real {x | ∀ v ∈ S, x.1 v = z₀ v} =
      ((Fintype.card κ : ℝ)⁻¹) ^ S.card := by
  classical
  let T : Finset (V → κ) := Finset.univ.filter fun z : V → κ ↦ ∀ v ∈ S, z v = z₀ v
  have hTset : {x : (V → κ) × SimpleGraph V | ∀ v ∈ S, x.1 v = z₀ v} = {x | x.1 ∈ T} := by
    ext x; simp [T]
  have e : {z : V → κ // z ∈ T} ≃ ({v : V // v ∉ S} → κ) :=
    { toFun := fun z v ↦ z.1 v.1
      invFun := fun g ↦ ⟨fun v ↦ if hv : v ∈ S then z₀ v else g ⟨v, hv⟩, by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        intro v hv; simp [hv]⟩
      left_inv := fun z ↦ Subtype.ext <| funext fun v ↦ by
        dsimp
        by_cases hv : v ∈ S
        · simp [hv, (Finset.mem_filter.mp z.2).2 v hv]
        · simp [hv]
      right_inv := fun g ↦ funext fun ⟨v, hv⟩ ↦ by simp [hv] }
  have hTcard : T.card = Fintype.card κ ^ (Fintype.card V - S.card) := by
    rw [← Fintype.card_coe T, Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype_compl,
      Fintype.card_coe]
  have hcard_nn : 0 ≤ (T.card : ℝ) * ((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹ :=
    mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
  rw [hTset, measureReal_def, sbmMeasure_label_mem_finset, ENNReal.toReal_ofReal hcard_nn,
    hTcard, Nat.cast_pow]
  by_cases hV : IsEmpty V
  · have hS0 : S = ∅ := Finset.eq_empty_of_isEmpty S
    simp [Fintype.card_eq_zero, hS0]
  · obtain ⟨v₀⟩ := not_isEmpty_iff.mp hV
    have _ : Nonempty κ := ⟨z₀ v₀⟩
    have hk : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
    calc (Fintype.card κ : ℝ) ^ (Fintype.card V - S.card) *
          ((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹
        = (Fintype.card κ : ℝ) ^ (Fintype.card V - S.card) *
            ((Fintype.card κ : ℝ) ^ (Fintype.card V - S.card) *
              (Fintype.card κ : ℝ) ^ S.card)⁻¹ := by
            rw [← pow_add, Nat.sub_add_cancel hle]
      _ = ((Fintype.card κ : ℝ)⁻¹) ^ S.card := by
            rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hk), one_mul, inv_pow]

/-- Mutual independence of the latent vertex community labels `v ↦ (x ↦ x.1 v)` under
`sbmMeasure V κ p q`. -/
theorem iIndepFun_label {V κ : Type*} [Fintype V] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval) :
    iIndepFun (fun v (x : (V → κ) × SimpleGraph V) ↦ x.1 v) (sbmMeasure V κ p q) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  let A : V → Finset κ := fun v ↦
    if v ∈ S then Finset.univ.filter (· ∈ sets v) else Finset.univ
  let T : Finset (V → κ) := Fintype.piFinset A
  have hInter : (⋂ v ∈ S, (fun x : (V → κ) × SimpleGraph V ↦ x.1 v) ⁻¹' sets v) =
      {x | x.1 ∈ T} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, T, Fintype.mem_piFinset, A]
    constructor
    · intro hx v
      split_ifs with hv
      · simp [hx v hv]
      · exact Finset.mem_univ _
    · intro hx v hv
      have hxv := hx v
      simp only [hv, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hxv
      exact hxv
  have hTcard : (T.card : ℝ) =
      (∏ v ∈ S, ((Finset.univ.filter (· ∈ sets v)).card : ℝ)) *
        (Fintype.card κ : ℝ) ^ (Fintype.card V - S.card) := by
    have hc : T.card = ∏ v : V, (A v).card := Fintype.card_piFinset A
    rw [hc, Nat.cast_prod, ← Finset.prod_mul_prod_compl S]
    congr 1
    · exact Finset.prod_congr rfl fun v hv ↦ by simp [A, hv]
    · have hrest : ∏ v ∈ Sᶜ, ((A v).card : ℝ) = ∏ _v ∈ Sᶜ, (Fintype.card κ : ℝ) :=
        Finset.prod_congr rfl fun v hv ↦ by simp [A, Finset.mem_compl.mp hv]
      rw [hrest, Finset.prod_const, Finset.card_compl]
  have hsingle : ∀ v : V,
      sbmMeasure V κ p q ((fun x : (V → κ) × SimpleGraph V ↦ x.1 v) ⁻¹' sets v) =
        ENNReal.ofReal (((Finset.univ.filter (· ∈ sets v)).card : ℝ) / Fintype.card κ) := by
    intro v
    let Av : V → Finset κ := fun w ↦
      if w = v then Finset.univ.filter (· ∈ sets v) else Finset.univ
    let Tv : Finset (V → κ) := Fintype.piFinset Av
    have hpre : (fun x : (V → κ) × SimpleGraph V ↦ x.1 v) ⁻¹' sets v = {x | x.1 ∈ Tv} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Tv, Fintype.mem_piFinset, Av]
      constructor
      · intro hx w
        split_ifs with hw
        · subst hw; simp [hx]
        · exact Finset.mem_univ _
      · intro hx
        have hxv := hx v
        simp only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hxv
        exact hxv
    have hTvcard : (Tv.card : ℝ) =
        ((Finset.univ.filter (· ∈ sets v)).card : ℝ) *
          (Fintype.card κ : ℝ) ^ (Fintype.card V - 1) := by
      have hc : Tv.card = ∏ w : V, (Av w).card := Fintype.card_piFinset Av
      rw [hc, Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
      congr 1
      · simp [Av]
      · have hrest : ∏ w ∈ Finset.univ.erase v, ((Av w).card : ℝ) =
            ∏ _w ∈ Finset.univ.erase v, (Fintype.card κ : ℝ) :=
          Finset.prod_congr rfl fun w hw ↦ by simp [Av, (Finset.mem_erase.mp hw).1]
        rw [hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ]
    rw [hpre, sbmMeasure_label_mem_finset, hTvcard]
    congr 1
    have hk : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    calc ((Finset.univ.filter (· ∈ sets v)).card : ℝ) *
          (Fintype.card κ : ℝ) ^ (Fintype.card V - 1) *
          ((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹
        = ((Finset.univ.filter (· ∈ sets v)).card : ℝ) *
            ((Fintype.card κ : ℝ) ^ (Fintype.card V - 1) *
              ((Fintype.card κ : ℝ) ^ (Fintype.card V - 1) * (Fintype.card κ : ℝ))⁻¹) := by
            rw [mul_assoc]
            congr 2
            rw [← pow_succ, Nat.sub_add_cancel hpos]
      _ = ((Finset.univ.filter (· ∈ sets v)).card : ℝ) / Fintype.card κ := by
            rw [mul_inv, ← mul_assoc ((Fintype.card κ : ℝ) ^ (Fintype.card V - 1)),
              mul_inv_cancel₀ (pow_ne_zero _ hk), one_mul, div_eq_mul_inv]
  rw [hInter, sbmMeasure_label_mem_finset, hTcard]
  simp_rw [hsingle]
  rw [← ENNReal.ofReal_prod_of_nonneg
    (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  congr 1
  have hk : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  calc (∏ v ∈ S, ((Finset.univ.filter (· ∈ sets v)).card : ℝ)) *
        (Fintype.card κ : ℝ) ^ (Fintype.card V - S.card) *
        ((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹
      = (∏ v ∈ S, ((Finset.univ.filter (· ∈ sets v)).card : ℝ)) *
          ((Fintype.card κ : ℝ) ^ (Fintype.card V - S.card) *
            ((Fintype.card κ : ℝ) ^ (Fintype.card V - S.card) *
              (Fintype.card κ : ℝ) ^ S.card)⁻¹) := by
          rw [mul_assoc]
          congr 2
          rw [← pow_add, Nat.sub_add_cancel hle]
    _ = ∏ v ∈ S, ((Finset.univ.filter (· ∈ sets v)).card : ℝ) / Fintype.card κ := by
          rw [mul_inv, ← mul_assoc ((Fintype.card κ : ℝ) ^ (Fintype.card V - S.card)),
            mul_inv_cancel₀ (pow_ne_zero _ hk), one_mul]
          simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, inv_pow]

/-- Exact real probability that two distinct vertices `u ≠ v` share the same community under
`sbmMeasure V κ p q`: `1 / |κ|`. -/
theorem sbmMeasure_real_label_eq_same {V κ : Type*} [Fintype V] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval) {u v : V} (huv : u ≠ v) :
    (sbmMeasure V κ p q).real {x | x.1 u = x.1 v} = 1 / (Fintype.card κ : ℝ) := by
  classical
  let E : κ → Set ((V → κ) × SimpleGraph V) := fun c ↦ {x | ∀ w ∈ ({u, v} : Finset V), x.1 w = c}
  have hunion : {x : (V → κ) × SimpleGraph V | x.1 u = x.1 v} = ⋃ c : κ, E c := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq]
    exact ⟨fun h ↦ ⟨x.1 u, rfl, h.symm⟩, fun ⟨_, hc1, hc2⟩ ↦ hc1.trans hc2.symm⟩
  have hdisj : Pairwise (fun c₁ c₂ ↦ Disjoint (E c₁) (E c₂)) := fun c₁ c₂ hc ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hc ((hx₁ u (by simp)).symm.trans (hx₂ u (by simp)))
  rw [hunion, measureReal_iUnion_fintype hdisj (fun c ↦ (Set.toFinite _).measurableSet)]
  have hterm : ∀ c : κ, (sbmMeasure V κ p q).real (E c) = ((Fintype.card κ : ℝ)⁻¹) ^ 2 := fun c ↦ by
    have heq := sbmMeasure_real_label_restrict (V := V) (κ := κ) p q {u, v} (fun _ ↦ c)
    simpa [E, Finset.card_pair huv] using heq
  have hk : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq, ← mul_assoc,
    mul_inv_cancel₀ hk, one_mul, one_div]

/-- Exact `ℝ≥0∞` probability that two distinct vertices `u ≠ v` share the same community under
`sbmMeasure V κ p q`. -/
theorem sbmMeasure_label_eq_same {V κ : Type*} [Fintype V] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval) {u v : V} (huv : u ≠ v) :
    sbmMeasure V κ p q {x | x.1 u = x.1 v} = ENNReal.ofReal (1 / (Fintype.card κ : ℝ)) := by
  rw [← ofReal_measureReal (h := measure_ne_top _ _), sbmMeasure_real_label_eq_same p q huv]

/-- Exact real probability that two distinct vertices `u ≠ v` lie in different communities under
`sbmMeasure V κ p q`: `1 - 1 / |κ|`. -/
theorem sbmMeasure_real_label_eq_diff {V κ : Type*} [Fintype V] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval) {u v : V} (huv : u ≠ v) :
    (sbmMeasure V κ p q).real {x | x.1 u ≠ x.1 v} = 1 - 1 / (Fintype.card κ : ℝ) := by
  have hm : MeasurableSet {x : (V → κ) × SimpleGraph V | x.1 u = x.1 v} :=
    (Set.toFinite _).measurableSet
  have hcompl : {x : (V → κ) × SimpleGraph V | x.1 u ≠ x.1 v} =
      {x : (V → κ) × SimpleGraph V | x.1 u = x.1 v}ᶜ := by
    ext x; simp
  rw [hcompl, probReal_compl_eq_one_sub hm, sbmMeasure_real_label_eq_same p q huv]

/-- Exact `ℝ≥0∞` probability that two distinct vertices `u ≠ v` lie in different communities under
`sbmMeasure V κ p q`. -/
theorem sbmMeasure_label_eq_diff {V κ : Type*} [Fintype V] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval) {u v : V} (huv : u ≠ v) :
    sbmMeasure V κ p q {x | x.1 u ≠ x.1 v} = ENNReal.ofReal (1 - 1 / (Fintype.card κ : ℝ)) := by
  rw [← ofReal_measureReal (h := measure_ne_top _ _), sbmMeasure_real_label_eq_diff p q huv]

/-- For nonempty `κ` and any `u, v : V`, the event `{x | x.1 u = x.1 v}` has nonzero measure
under `sbmMeasure V κ p q`. -/
theorem sbmMeasure_label_eq_same_ne_zero {V κ : Type*} [Fintype V] [Fintype κ] [Nonempty κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval) (u v : V) :
    sbmMeasure V κ p q {x | x.1 u = x.1 v} ≠ 0 := by
  by_cases huv : u = v
  · subst huv
    simp
  · rw [sbmMeasure_label_eq_same p q huv, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- For `2 ≤ Fintype.card κ` and `u ≠ v`, the event `{x | x.1 u ≠ x.1 v}` has nonzero measure
under `sbmMeasure V κ p q`. -/
theorem sbmMeasure_label_eq_diff_ne_zero {V κ : Type*} [Fintype V] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (hk : 2 ≤ Fintype.card κ) (p q : unitInterval) {u v : V} (huv : u ≠ v) :
    sbmMeasure V κ p q {x | x.1 u ≠ x.1 v} ≠ 0 := by
  have _ : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  rw [sbmMeasure_label_eq_diff p q huv, ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos,
    div_lt_one (Nat.cast_pos.mpr (by omega))]
  exact_mod_cast (by omega : 1 < Fintype.card κ)

/-- Conditional graph law given a fixed label vector `z : V → κ`: projecting
`(sbmMeasure V κ p q)[|{x | x.1 = z}]` to `SimpleGraph V` equals
`inhomogeneousRandomMeasure V (sbmEdgeProb p q z)`. -/
theorem sbmMeasure_cond_label_map_snd {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval) (z : V → κ) :
    ((sbmMeasure V κ p q)[|{x | x.1 = z}]).map Prod.snd =
      inhomogeneousRandomMeasure V (sbmEdgeProb p q z) := by
  classical
  refine Measure.ext_of_singleton fun G ↦ ?_
  have hmS : MeasurableSet {x : (V → κ) × SimpleGraph V | x.1 = z} :=
    (Set.toFinite _).measurableSet
  have hinter : {x : (V → κ) × SimpleGraph V | x.1 = z} ∩ (Prod.snd ⁻¹' {G}) = {(z, G)} := by
    ext ⟨z', G'⟩; simp [Prod.ext_iff]
  have hcard_pos : 0 < (Fintype.card κ : ℝ) ^ Fintype.card V :=
    card_fun_pos_of_nonempty_fun ⟨z⟩
  have hden0 : ENNReal.ofReal (((Fintype.card κ : ℝ) ^ Fintype.card V)⁻¹) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.mpr hcard_pos
  rw [Measure.map_apply measurable_snd (measurableSet_singleton G), cond_apply hmS, hinter,
    sbmMeasure_label_singleton, sbmMeasure_singleton, sbmWeight_def,
    ENNReal.ofReal_mul (inv_nonneg.mpr hcard_pos.le), ← mul_assoc,
    ENNReal.inv_mul_cancel hden0 ENNReal.ofReal_ne_top, one_mul,
    inhomogeneousRandomMeasure_singleton]

/-- Conditional two-sided edge cylinder formula under `(sbmMeasure V κ p q)[|{x | x.1 = z}]`. -/
theorem sbmMeasure_cond_label_cylinder {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval) (z : V → κ)
    {A B : Finset (Sym2 V)} (hA : ∀ e ∈ A, ¬ e.IsDiag) (hB : ∀ e ∈ B, ¬ e.IsDiag)
    (hdisj : Disjoint A B) :
    (sbmMeasure V κ p q)[|{x | x.1 = z}]
        {x | (∀ e ∈ A, e ∈ x.2.edgeSet) ∧ (∀ e ∈ B, e ∉ x.2.edgeSet)} =
      ENNReal.ofReal
        ((∏ e ∈ A, (sbmEdgeProb p q z e : ℝ)) *
          (∏ e ∈ B, (1 - (sbmEdgeProb p q z e : ℝ)))) := by
  let C : Set (SimpleGraph V) :=
    {G | (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet)}
  have hmC : MeasurableSet C := (Set.toFinite C).measurableSet
  have hpre : {x : (V → κ) × SimpleGraph V |
        (∀ e ∈ A, e ∈ x.2.edgeSet) ∧ (∀ e ∈ B, e ∉ x.2.edgeSet)} =
      Prod.snd ⁻¹' C := rfl
  rw [hpre, ← Measure.map_apply measurable_snd hmC, sbmMeasure_cond_label_map_snd,
    inhomogeneousRandomMeasure_cylinder (sbmEdgeProb p q z) hA hB hdisj]

/-- Real-valued conditional two-sided edge cylinder formula under
`(sbmMeasure V κ p q)[|{x | x.1 = z}]`. -/
theorem sbmMeasure_cond_label_real_cylinder {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval) (z : V → κ)
    {A B : Finset (Sym2 V)} (hA : ∀ e ∈ A, ¬ e.IsDiag) (hB : ∀ e ∈ B, ¬ e.IsDiag)
    (hdisj : Disjoint A B) :
    ((sbmMeasure V κ p q)[|{x | x.1 = z}]).real
        {x | (∀ e ∈ A, e ∈ x.2.edgeSet) ∧ (∀ e ∈ B, e ∉ x.2.edgeSet)} =
      (∏ e ∈ A, (sbmEdgeProb p q z e : ℝ)) *
        (∏ e ∈ B, (1 - (sbmEdgeProb p q z e : ℝ))) := by
  rw [measureReal_def, sbmMeasure_cond_label_cylinder p q z hA hB hdisj, ENNReal.toReal_ofReal]
  refine mul_nonneg (Finset.prod_nonneg fun e _ ↦ (sbmEdgeProb p q z e).2.1)
    (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (sbmEdgeProb p q z e).2.2)

/-- Exact `ℝ≥0∞` conditional marginal probability of a single non-diagonal edge `e` under
`(sbmMeasure V κ p q)[|{x | x.1 = z}]`. -/
@[simp]
theorem sbmMeasure_cond_label_edge_mem {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval) (z : V → κ)
    {e : Sym2 V} (he : ¬ e.IsDiag) :
    (sbmMeasure V κ p q)[|{x | x.1 = z}] {x | e ∈ x.2.edgeSet} =
      ENNReal.ofReal (sbmEdgeProb p q z e : ℝ) := by
  classical
  simpa using sbmMeasure_cond_label_cylinder (V := V) (κ := κ) p q z (A := {e}) (B := ∅)
    (fun _ he' ↦ (Finset.mem_singleton.mp he') ▸ he)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) (Finset.disjoint_empty_right {e})

/-- Exact real conditional marginal probability of a single non-diagonal edge `e` under
`(sbmMeasure V κ p q)[|{x | x.1 = z}]`. -/
@[simp]
theorem sbmMeasure_cond_label_real_edge_mem {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval) (z : V → κ)
    {e : Sym2 V} (he : ¬ e.IsDiag) :
    ((sbmMeasure V κ p q)[|{x | x.1 = z}]).real {x | e ∈ x.2.edgeSet} =
      (sbmEdgeProb p q z e : ℝ) := by
  rw [measureReal_def, sbmMeasure_cond_label_edge_mem p q z he,
    ENNReal.toReal_ofReal (sbmEdgeProb p q z e).2.1]

end LatentLabelsAndConditionals

/-! ### 4. Same- and distinct-community conditional measures and color-permutation invariance -/

section ConditionalPairAndSymmetry

/-- Conditioning `sbmMeasure V κ p q` on `{x | x.1 u = x.1 v}` yields a probability measure
whenever `κ` is nonempty. -/
theorem isProbabilityMeasure_sbmMeasure_cond_same {V κ : Type*} [Fintype V] [Fintype κ]
    [Nonempty κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (p q : unitInterval) (u v : V) :
    IsProbabilityMeasure ((sbmMeasure V κ p q)[|{x | x.1 u = x.1 v}]) :=
  cond_isProbabilityMeasure (sbmMeasure_label_eq_same_ne_zero p q u v)

/-- Conditioning `sbmMeasure V κ p q` on `{x | x.1 u ≠ x.1 v}` yields a probability measure
whenever `2 ≤ Fintype.card κ` and `u ≠ v`. -/
theorem isProbabilityMeasure_sbmMeasure_cond_ne {V κ : Type*} [Fintype V] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (hk : 2 ≤ Fintype.card κ) (p q : unitInterval) {u v : V} (huv : u ≠ v) :
    IsProbabilityMeasure ((sbmMeasure V κ p q)[|{x | x.1 u ≠ x.1 v}]) := by
  have _ : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  exact cond_isProbabilityMeasure (sbmMeasure_label_eq_diff_ne_zero hk p q huv)

/-- Exact disintegration formula for expectations under `(sbmMeasure V κ p q)[|{x | x.1 u = x.1 v}]`
as the normalized average over `{z : V → κ | z u = z v}`. -/
theorem integral_sbmMeasure_cond_same {V κ E : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    [Nonempty κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : unitInterval) (u v : V) (f : (V → κ) × SimpleGraph V → E) :
    ∫ x, f x ∂((sbmMeasure V κ p q)[|{x | x.1 u = x.1 v}]) =
      ((Finset.univ.filter fun z : V → κ ↦ z u = z v).card : ℝ)⁻¹ •
        ∑ z ∈ Finset.univ.filter fun z : V → κ ↦ z u = z v,
          ∫ G, f (z, G) ∂(inhomogeneousRandomMeasure V (sbmEdgeProb p q z)) := by
  let S : Finset (V → κ) := Finset.univ.filter fun z : V → κ ↦ z u = z v
  have hS : S.Nonempty := ⟨fun _ ↦ Classical.arbitrary κ, by simp [S]⟩
  have hset : {x : (V → κ) × SimpleGraph V | x.1 u = x.1 v} = {x | x.1 ∈ S} := by
    ext x; simp [S]
  rw [hset]
  exact integral_sbmMeasure_cond_fst p q hS f

/-- Exact disintegration formula for expectations under `(sbmMeasure V κ p q)[|{x | x.1 u ≠ x.1 v}]`
as the normalized average over `{z : V → κ | z u ≠ z v}`. -/
theorem integral_sbmMeasure_cond_ne {V κ E : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hk : 2 ≤ Fintype.card κ) (p q : unitInterval) {u v : V} (huv : u ≠ v)
    (f : (V → κ) × SimpleGraph V → E) :
    ∫ x, f x ∂((sbmMeasure V κ p q)[|{x | x.1 u ≠ x.1 v}]) =
      ((Finset.univ.filter fun z : V → κ ↦ z u ≠ z v).card : ℝ)⁻¹ •
        ∑ z ∈ Finset.univ.filter fun z : V → κ ↦ z u ≠ z v,
          ∫ G, f (z, G) ∂(inhomogeneousRandomMeasure V (sbmEdgeProb p q z)) := by
  classical
  let S : Finset (V → κ) := Finset.univ.filter fun z : V → κ ↦ z u ≠ z v
  have ⟨c₁, c₂, hc⟩ : ∃ c₁ c₂ : κ, c₁ ≠ c₂ := by
    have _ : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact exists_pair_ne κ
  have hS : S.Nonempty := ⟨fun w ↦ if w = u then c₁ else c₂, by
    simp [S, huv.symm, hc]⟩
  have hset : {x : (V → κ) × SimpleGraph V | x.1 u ≠ x.1 v} = {x | x.1 ∈ S} := by
    ext x; simp [S]
  rw [hset]
  exact integral_sbmMeasure_cond_fst p q hS f

/-- Measurable equivalence `(z, G) ↦ (σ ∘ z, G)` on `(V → κ) × SimpleGraph V` induced by a
community permutation `σ : Equiv.Perm κ`. -/
@[expose]
def sbmPairPerm {V κ : Type*} [Countable κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (σ : Equiv.Perm κ) :
    ((V → κ) × SimpleGraph V) ≃ᵐ ((V → κ) × SimpleGraph V) where
  toFun x := (σ ∘ x.1, x.2)
  invFun x := (σ.symm ∘ x.1, x.2)
  left_inv x := by ext v <;> simp
  right_inv x := by ext v <;> simp
  measurable_toFun := by
    refine Measurable.prodMk ?_ measurable_snd
    exact Measurable.of_eval fun v ↦
      (measurable_of_countable σ).comp ((measurable_pi_apply v).comp measurable_fst)
  measurable_invFun := by
    refine Measurable.prodMk ?_ measurable_snd
    exact Measurable.of_eval fun v ↦
      (measurable_of_countable σ.symm).comp ((measurable_pi_apply v).comp measurable_fst)

/-- Forward action of `sbmPairPerm σ`. -/
@[simp]
theorem sbmPairPerm_apply {V κ : Type*} [Countable κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (σ : Equiv.Perm κ) (x : (V → κ) × SimpleGraph V) :
    sbmPairPerm σ x = (σ ∘ x.1, x.2) := rfl

/-- Inverse action of `sbmPairPerm σ`. -/
@[simp]
theorem sbmPairPerm_symm_apply {V κ : Type*} [Countable κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (σ : Equiv.Perm κ) (x : (V → κ) × SimpleGraph V) :
    (sbmPairPerm σ).symm x = (σ.symm ∘ x.1, x.2) := rfl

/-- `sbmPairPerm` sends `Equiv.refl κ` to `MeasurableEquiv.refl`. -/
@[simp]
theorem sbmPairPerm_refl (V κ : Type*) [Countable κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] :
    sbmPairPerm (V := V) (Equiv.refl κ) = MeasurableEquiv.refl ((V → κ) × SimpleGraph V) := by
  ext x <;> rfl

/-- Functoriality of `sbmPairPerm` under composition of community permutations. -/
theorem sbmPairPerm_trans {V κ : Type*} [Countable κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (σ₁ σ₂ : Equiv.Perm κ) :
    sbmPairPerm (V := V) (σ₁.trans σ₂) = (sbmPairPerm σ₁).trans (sbmPairPerm σ₂) := by
  ext x <;> rfl

/-- Community-permutation equivalence `sbmPairPerm σ` preserves `sbmMeasure V κ p q`. -/
theorem measurePreserving_sbmPairPerm {V κ : Type*} [Fintype V] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (p q : unitInterval) (σ : Equiv.Perm κ) :
    MeasurePreserving (sbmPairPerm σ : (V → κ) × SimpleGraph V → (V → κ) × SimpleGraph V)
      (sbmMeasure V κ p q) (sbmMeasure V κ p q) := by
  refine ⟨(sbmPairPerm σ).measurable, ?_⟩
  refine Measure.ext_of_singleton fun x ↦ ?_
  have hpre : (sbmPairPerm σ : (V → κ) × SimpleGraph V → (V → κ) × SimpleGraph V) ⁻¹' {x} =
      {(sbmPairPerm σ).symm x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact (sbmPairPerm σ).toEquiv.eq_symm_apply.symm
  rw [Measure.map_apply (sbmPairPerm σ).measurable (measurableSet_singleton x), hpre,
    sbmMeasure_singleton, sbmMeasure_singleton, sbmPairPerm_symm_apply, sbmWeight_comp_equiv]

private lemma map_snd_cond_sbmPairPerm {V κ : Type*} [Fintype V] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval) (σ : Equiv.Perm κ)
    {t : Set ((V → κ) × SimpleGraph V)} (ht : MeasurableSet t) :
    ((sbmMeasure V κ p q)[|sbmPairPerm σ ⁻¹' t]).map Prod.snd =
      ((sbmMeasure V κ p q)[|t]).map Prod.snd := by
  let φ := (sbmPairPerm σ : (V → κ) × SimpleGraph V → (V → κ) × SimpleGraph V)
  have hmp := measurePreserving_sbmPairPerm (V := V) (κ := κ) p q σ
  have hscale : ∀ A, MeasurableSet A →
      sbmMeasure V κ p q (φ ⁻¹' A) = 1 * sbmMeasure V κ p q A := fun A hA ↦ by
    rw [one_mul]
    exact hmp.measure_preimage hA.nullMeasurableSet
  have hcond :=
    map_cond_preimage (sbmPairPerm σ).measurable one_ne_zero ENNReal.one_ne_top hscale ht
  have hsnd : Prod.snd ∘ φ = Prod.snd := funext fun _ ↦ rfl
  rw [← hcond, Measure.map_map measurable_snd (sbmPairPerm σ).measurable, hsnd]

/-- Color-permutation invariance of graph-only conditional laws when `c₁ = c₂`: conditioning
`sbmMeasure V κ p q` on `{x | x.1 u = c₁ ∧ x.1 v = c₂}` and projecting to the graph yields the
same law as conditioning on `{x | x.1 u = x.1 v}` and projecting to the graph. -/
theorem sbmMeasure_cond_eq_pair_map_snd {V κ : Type*} [Fintype V] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval) (u v : V)
    {c₁ c₂ : κ} (hc : c₁ = c₂) :
    ((sbmMeasure V κ p q)[|{x | x.1 u = c₁ ∧ x.1 v = c₂}]).map Prod.snd =
      ((sbmMeasure V κ p q)[|{x | x.1 u = x.1 v}]).map Prod.snd := by
  classical
  subst hc
  have _ : Nonempty κ := ⟨c₁⟩
  let μ := sbmMeasure V κ p q
  let E : Set ((V → κ) × SimpleGraph V) := {x | x.1 u = x.1 v}
  let S : κ → Set ((V → κ) × SimpleGraph V) := fun d ↦ {x | x.1 u = d ∧ x.1 v = d}
  have hmE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hmS : ∀ d, MeasurableSet (S d) := fun d ↦ (Set.toFinite (S d)).measurableSet
  have hperm : ∀ d : κ,
      μ (S d) = μ (S c₁) ∧ (μ[|S d]).map Prod.snd = (μ[|S c₁]).map Prod.snd := by
    intro d
    let σ := Equiv.swap c₁ d
    have hpre : sbmPairPerm (V := V) (κ := κ) σ ⁻¹' S d = S c₁ := by
      ext x
      simp only [Set.mem_preimage, sbmPairPerm_apply, Set.mem_ofPred_eq, Function.comp_apply, S]
      rw [← σ.apply_eq_iff_eq (x := x.1 u) (y := c₁),
        ← σ.apply_eq_iff_eq (x := x.1 v) (y := c₁)]
      simp [σ]
    have hmp := measurePreserving_sbmPairPerm (V := V) (κ := κ) p q σ
    have hmeas : μ (S c₁) = μ (S d) := by
      rw [← hpre]
      exact hmp.measure_preimage (hmS d).nullMeasurableSet
    have hmap := map_snd_cond_sbmPairPerm (V := V) p q σ (hmS d)
    rw [hpre] at hmap
    exact ⟨hmeas.symm, hmap.symm⟩
  have hE_union : E = ⋃ d : κ, S d := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E, S]
    exact ⟨fun h ↦ ⟨x.1 u, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ ↦ h1.trans h2.symm⟩
  have hS_disj : Pairwise fun d₁ d₂ ↦ Disjoint (S d₁) (S d₂) := fun d₁ d₂ hd ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hd (hx₁.1.symm.trans hx₂.1)
  have hμE : μ E = (Fintype.card κ : ℝ≥0∞) * μ (S c₁) := by
    rw [hE_union, measure_iUnion hS_disj hmS, tsum_fintype]
    simp_rw [(hperm _).1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hE0 : μ E ≠ 0 := sbmMeasure_label_eq_same_ne_zero p q u v
  have hEtop : μ E ≠ ⊤ := measure_ne_top μ E
  refine Measure.ext_of_singleton fun G ↦ ?_
  have hB : MeasurableSet ((Prod.snd : (V → κ) × SimpleGraph V → SimpleGraph V) ⁻¹' {G}) :=
    measurable_snd (measurableSet_singleton G)
  have hEB : E ∩ Prod.snd ⁻¹' {G} = ⋃ d : κ, S d ∩ Prod.snd ⁻¹' {G} := by
    rw [hE_union, Set.iUnion_inter]
  have hSB_disj : Pairwise fun d₁ d₂ ↦
      Disjoint (S d₁ ∩ Prod.snd ⁻¹' {G}) (S d₂ ∩ Prod.snd ⁻¹' {G}) := fun d₁ d₂ hd ↦
    (hS_disj hd).mono Set.inter_subset_left Set.inter_subset_left
  have hsum : μ (E ∩ Prod.snd ⁻¹' {G}) =
      ((Fintype.card κ : ℝ≥0∞) * μ (S c₁)) * ((μ[|S c₁]).map Prod.snd) {G} := by
    rw [hEB, measure_iUnion hSB_disj (fun d ↦ (hmS d).inter hB), tsum_fintype]
    have hterm : ∀ d : κ,
        μ (S d ∩ Prod.snd ⁻¹' {G}) = μ (S c₁) * ((μ[|S c₁]).map Prod.snd) {G} := fun d ↦ by
      rw [← cond_mul_eq_inter (hmS d) _ μ, mul_comm,
        ← Measure.map_apply measurable_snd (measurableSet_singleton G), (hperm d).1, (hperm d).2,
        Measure.map_apply measurable_snd (measurableSet_singleton G)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  change ((μ[|S c₁]).map Prod.snd) {G} = ((μ[|E]).map Prod.snd) {G}
  conv_rhs =>
    rw [Measure.map_apply measurable_snd (measurableSet_singleton G), cond_apply hmE, hsum, ← hμE,
      ← mul_assoc, ENNReal.inv_mul_cancel hE0 hEtop, one_mul]

/-- Color-permutation invariance of graph-only conditional laws when `c₁ ≠ c₂`: conditioning
`sbmMeasure V κ p q` on `{x | x.1 u = c₁ ∧ x.1 v = c₂}` and projecting to the graph yields the
same law as conditioning on `{x | x.1 u ≠ x.1 v}` and projecting to the graph. -/
theorem sbmMeasure_cond_ne_pair_map_snd {V κ : Type*} [Fintype V] [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (p q : unitInterval) (u v : V)
    {c₁ c₂ : κ} (hc : c₁ ≠ c₂) :
    ((sbmMeasure V κ p q)[|{x | x.1 u = c₁ ∧ x.1 v = c₂}]).map Prod.snd =
      ((sbmMeasure V κ p q)[|{x | x.1 u ≠ x.1 v}]).map Prod.snd := by
  classical
  by_cases huv : u = v
  · subst huv
    have h1 : {x : (V → κ) × SimpleGraph V | x.1 u = c₁ ∧ x.1 u = c₂} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact hc (h.1.symm.trans h.2)
    have h2 : {x : (V → κ) × SimpleGraph V | x.1 u ≠ x.1 u} = ∅ := by
      ext x; simp
    rw [h1, h2, cond_empty]
  · let μ := sbmMeasure V κ p q
    let E : Set ((V → κ) × SimpleGraph V) := {x | x.1 u ≠ x.1 v}
    let S : κ × κ → Set ((V → κ) × SimpleGraph V) := fun d ↦ {x | x.1 u = d.1 ∧ x.1 v = d.2}
    let D : Finset (κ × κ) := Finset.univ.filter fun d : κ × κ ↦ d.1 ≠ d.2
    have hmE : MeasurableSet E := (Set.toFinite E).measurableSet
    have hmS : ∀ d, MeasurableSet (S d) := fun d ↦ (Set.toFinite (S d)).measurableSet
    have hperm : ∀ d ∈ D,
        μ (S d) = μ (S (c₁, c₂)) ∧
          (μ[|S d]).map Prod.snd = (μ[|S (c₁, c₂)]).map Prod.snd := by
      intro d hd
      have hdne : d.1 ≠ d.2 := (Finset.mem_filter.mp hd).2
      let τ₁ := Equiv.swap c₁ d.1
      let τ₂ := Equiv.swap (τ₁ c₂) d.2
      let σ := τ₁.trans τ₂
      have hσ1 : σ c₁ = d.1 := by
        simp only [σ, Equiv.trans_apply, τ₁, Equiv.swap_apply_left, τ₂]
        refine Equiv.swap_apply_of_ne_of_ne (fun h ↦ hc ?_) hdne
        exact τ₁.injective (by simpa [τ₁] using h)
      have hσ2 : σ c₂ = d.2 := by
        simp [σ, τ₂]
      have hpre : sbmPairPerm (V := V) (κ := κ) σ ⁻¹' S d = S (c₁, c₂) := by
        ext x
        simp only [Set.mem_preimage, sbmPairPerm_apply, Set.mem_ofPred_eq, Function.comp_apply, S]
        rw [← hσ1, ← hσ2, σ.injective.eq_iff, σ.injective.eq_iff]
      have hmp := measurePreserving_sbmPairPerm (V := V) (κ := κ) p q σ
      have hmeas : μ (S (c₁, c₂)) = μ (S d) := by
        rw [← hpre]
        exact hmp.measure_preimage (hmS d).nullMeasurableSet
      have hmap := map_snd_cond_sbmPairPerm (V := V) p q σ (hmS d)
      rw [hpre] at hmap
      exact ⟨hmeas.symm, hmap.symm⟩
    have hE_union : E = ⋃ d ∈ D, S d := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E, S, D, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun h ↦ ⟨(x.1 u, x.1 v), h, rfl, rfl⟩, fun ⟨_, hd, h1, h2⟩ ↦ h1.symm ▸ h2.symm ▸ hd⟩
    have hS_disj : Set.PairwiseDisjoint (D : Set (κ × κ)) S := fun d₁ _ d₂ _ hd ↦
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hd (Prod.ext (hx₁.1.symm.trans hx₂.1) (hx₁.2.symm.trans hx₂.2))
    have hμE : μ E = (D.card : ℝ≥0∞) * μ (S (c₁, c₂)) := by
      rw [hE_union, measure_biUnion_finset hS_disj (fun d _ ↦ hmS d)]
      rw [Finset.sum_congr rfl fun d hd ↦ (hperm d hd).1, Finset.sum_const, nsmul_eq_mul]
    have h2 : 2 ≤ Fintype.card κ := by
      have _ : Nontrivial κ := ⟨⟨c₁, c₂, hc⟩⟩
      exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
    have hE0 : μ E ≠ 0 := sbmMeasure_label_eq_diff_ne_zero h2 p q huv
    have hEtop : μ E ≠ ⊤ := measure_ne_top μ E
    refine Measure.ext_of_singleton fun G ↦ ?_
    have hB : MeasurableSet ((Prod.snd : (V → κ) × SimpleGraph V → SimpleGraph V) ⁻¹' {G}) :=
      measurable_snd (measurableSet_singleton G)
    have hEB : E ∩ Prod.snd ⁻¹' {G} = ⋃ d ∈ D, S d ∩ Prod.snd ⁻¹' {G} := by
      rw [hE_union, Set.iUnion₂_inter]
    have hSB_disj : Set.PairwiseDisjoint (D : Set (κ × κ)) (fun d ↦ S d ∩ Prod.snd ⁻¹' {G}) :=
      fun d₁ hd₁ d₂ hd₂ hd ↦ (hS_disj hd₁ hd₂ hd).mono Set.inter_subset_left Set.inter_subset_left
    have hsum : μ (E ∩ Prod.snd ⁻¹' {G}) =
        ((D.card : ℝ≥0∞) * μ (S (c₁, c₂))) * ((μ[|S (c₁, c₂)]).map Prod.snd) {G} := by
      rw [hEB, measure_biUnion_finset hSB_disj (fun d _ ↦ (hmS d).inter hB)]
      have hterm : ∀ d ∈ D,
          μ (S d ∩ Prod.snd ⁻¹' {G}) = μ (S (c₁, c₂)) * ((μ[|S (c₁, c₂)]).map Prod.snd) {G} :=
        fun d hd ↦ by
          rw [← cond_mul_eq_inter (hmS d) _ μ, mul_comm,
            ← Measure.map_apply measurable_snd (measurableSet_singleton G),
            (hperm d hd).1, (hperm d hd).2,
            Measure.map_apply measurable_snd (measurableSet_singleton G)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    change ((μ[|S (c₁, c₂)]).map Prod.snd) {G} = ((μ[|E]).map Prod.snd) {G}
    conv_rhs =>
      rw [Measure.map_apply measurable_snd (measurableSet_singleton G), cond_apply hmE, hsum, ← hμE,
        ← mul_assoc, ENNReal.inv_mul_cancel hE0 hEtop, one_mul]

end ConditionalPairAndSymmetry

/-! ### 5. Non-vacuity witness on `Fin 3` vertices and `Fin 2` communities -/

section Witnesses

/-- Non-vacuity witness on `Fin 3` vertices and `Fin 2` communities: with `p = 1` and `q = 0`,
the SBM graph marginal `(sbmMeasure (Fin 3) (Fin 2) 1 0).map Prod.snd` is distinct from every
homogeneous Erdős–Rényi random graph law `G(Fin 3, p₀)`. -/
theorem exists_sbmMeasure_map_snd_ne_binomialRandom :
    ∃ p q : unitInterval, ∀ p₀ : unitInterval,
      (sbmMeasure (Fin 3) (Fin 2) p q).map Prod.snd ≠ G(Fin 3, p₀) := by
  refine ⟨1, 0, fun p₀ hEq ↦ ?_⟩
  have hbot_sbm : ((sbmMeasure (Fin 3) (Fin 2) 1 0).map Prod.snd).real {⊥} = 0 := by
    rw [measureReal_def, Measure.map_apply measurable_snd (measurableSet_singleton ⊥),
      sbmMeasure_apply, Fintype.sum_prod_type]
    have hzero : ∀ z : Fin 3 → Fin 2,
        ∑ G : SimpleGraph (Fin 3),
            (Prod.snd ⁻¹' ({⊥} : Set (SimpleGraph (Fin 3)))).indicator
              (fun x ↦ ENNReal.ofReal (sbmWeight (1 : unitInterval) 0 x.1 x.2)) (z, G) = 0 := by
      intro z
      rw [Finset.sum_eq_single (⊥ : SimpleGraph (Fin 3))]
      · have hlt : Fintype.card (Fin 2) < Fintype.card (Fin 3) := by decide
        obtain ⟨u, v, huv, hz⟩ := Fintype.exists_ne_map_eq_of_card_lt z hlt
        have he : s(u, v) ∈ nonDiagSym2Finset (Fin 3) :=
          mem_nonDiagSym2Finset_iff.mpr (by simpa [Sym2.mk_isDiag_iff] using huv)
        have hw : inhomogeneousWeight (sbmEdgeProb (1 : unitInterval) 0 z)
            (⊥ : SimpleGraph (Fin 3)) = 0 := by
          rw [inhomogeneousWeight_def]
          exact Finset.prod_eq_zero he (by simp [hz])
        simp [sbmWeight_def, hw]
      · intro G _ hG; simp [hG]
      · intro h; exact (h (Finset.mem_univ ⊥)).elim
    simp [hzero]
  have hbot_er := congrArg (fun μ : Measure (SimpleGraph (Fin 3)) ↦ μ.real {⊥}) hEq
  rw [hbot_sbm, ← inhomogeneousRandomMeasure_const_eq_binomialRandom,
    inhomogeneousRandomMeasure_real_singleton, inhomogeneousWeight_const] at hbot_er
  have hbot_card : (⊥ : SimpleGraph (Fin 3)).edgeSet.ncard = 0 := by simp
  have hchoose : (Fintype.card (Fin 3)).choose 2 = 3 := by decide
  rw [hbot_card, pow_zero, one_mul, Nat.sub_zero, hchoose] at hbot_er
  have hp0_one : (p₀ : ℝ) = 1 := by
    have hpow := (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp hbot_er.symm
    linarith
  have htop_er : (G(Fin 3, p₀)).real {⊤} = 1 := by
    rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom,
      inhomogeneousRandomMeasure_real_singleton, inhomogeneousWeight_const, hp0_one,
      show (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 by
        rw [edgeSet_top, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl]
        decide,
      show (Fintype.card (Fin 3)).choose 2 = 3 by decide]
    norm_num
  have htop_sbm : ((sbmMeasure (Fin 3) (Fin 2) 1 0).map Prod.snd).real {⊤} ≤ 7 / 8 := by
    rw [measureReal_def, Measure.map_apply measurable_snd (measurableSet_singleton ⊤),
      sbmMeasure_apply, Fintype.sum_prod_type]
    have hterm : ∀ z : Fin 3 → Fin 2,
        ∑ G : SimpleGraph (Fin 3),
            (Prod.snd ⁻¹' ({⊤} : Set (SimpleGraph (Fin 3)))).indicator
              (fun x ↦ ENNReal.ofReal (sbmWeight (1 : unitInterval) 0 x.1 x.2)) (z, G) =
          ENNReal.ofReal (sbmWeight (1 : unitInterval) 0 z ⊤) := fun z ↦ by
      rw [Finset.sum_eq_single (⊤ : SimpleGraph (Fin 3))]
      · simp
      · intro G _ hG; simp [hG]
      · intro h; exact (h (Finset.mem_univ ⊤)).elim
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ sbmWeight_nonneg 1 0 z ⊤),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun z _ ↦ sbmWeight_nonneg 1 0 z ⊤)]
    let z₀ : Fin 3 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
    have hz₀ : sbmWeight (1 : unitInterval) 0 z₀ (⊤ : SimpleGraph (Fin 3)) = 0 := by
      have he : s((0 : Fin 3), 1) ∈ nonDiagSym2Finset (Fin 3) :=
        mem_nonDiagSym2Finset_iff.mpr (by decide)
      have hw : inhomogeneousWeight (sbmEdgeProb (1 : unitInterval) 0 z₀)
          (⊤ : SimpleGraph (Fin 3)) = 0 := by
        rw [inhomogeneousWeight_def]
        refine Finset.prod_eq_zero he ?_
        have hz01 : z₀ 0 ≠ z₀ 1 := by decide
        simp [hz01]
      rw [sbmWeight_def, hw, mul_zero]
    have hle : ∀ z : Fin 3 → Fin 2,
        sbmWeight (1 : unitInterval) 0 z (⊤ : SimpleGraph (Fin 3)) ≤ 1 / 8 := by
      intro z
      have hsum_one :
          ∑ G : SimpleGraph (Fin 3), inhomogeneousWeight (sbmEdgeProb (1 : unitInterval) 0 z) G =
            1 :=
        sum_inhomogeneousWeight_eq_one _
      have hsingle : inhomogeneousWeight (sbmEdgeProb (1 : unitInterval) 0 z) ⊤ ≤ 1 := by
        rw [← hsum_one]
        exact Finset.single_le_sum (fun G _ ↦ inhomogeneousWeight_nonneg _ G) (Finset.mem_univ ⊤)
      rw [sbmWeight_def,
        show ((Fintype.card (Fin 2) : ℝ) ^ Fintype.card (Fin 3))⁻¹ = 1 / 8 by norm_num]
      nlinarith
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun z : Fin 3 → Fin 2 ↦ sbmWeight (1 : unitInterval) 0 z (⊤ : SimpleGraph (Fin 3)))
      (Finset.mem_univ z₀)
    rw [← hsplit, hz₀, zero_add]
    calc
      ∑ z ∈ Finset.univ.erase z₀, sbmWeight (1 : unitInterval) 0 z ⊤
        ≤ ∑ _z ∈ Finset.univ.erase z₀, (1 / 8 : ℝ) := Finset.sum_le_sum fun z _ ↦ hle z
      _ = 7 / 8 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin]
        norm_num
  have htop_eq := congrArg (fun μ : Measure (SimpleGraph (Fin 3)) ↦ μ.real {⊤}) hEq
  linarith

end Witnesses

end PaperLib.SimpleGraph
