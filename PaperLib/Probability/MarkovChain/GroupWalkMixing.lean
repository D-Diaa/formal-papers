module

public import PaperLib.Probability.MarkovChain.CheegerMixing
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.StochasticOperator
public import PaperLib.Probability.MarkovProcess.SeparationDiscrepancy
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.RepresentationTheory.Character.GroupFourier
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Data.ZMod.Basic
import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# Finite-Group Random Walks, Ergodicity, Mixing Distances, and Path Poincaré Bounds

Right-invariant random walks on a finite group $G$ driven by a probability distribution
$\nu : G \to \mathbb{R}$ (`ProbabilityTheory.IsProbDist`), built directly on the canonical
finite-group uniform distribution `TauCeti.uniformProb`, group convolution `TauCeti.groupConv` /
`TauCeti.groupConvPow`, and finite-state total-variation distance `ProbabilityTheory.tvDistVec`.
Develops transition matrices, Markov kernel invariance and reversibility, Cayley geometry and the
finite-group ergodic theorem, total-variation and separation distance bounds, and the path
Poincaré spectral-gap and eigenvalue bounds.

## Main declarations

- `groupWalkMatrix`, `groupWalkMatrix_map_ofReal`, `isSymm_groupWalkMatrix_iff`,
  `groupWalkMatrix_mem_rowStochastic`, `isStochasticMatrix_groupWalkMatrix`,
  `uniformProb_vecMul_groupWalkMatrix`, `isStationaryMeasure_uniformProb_groupWalkMatrix`,
  `vecMul_groupWalkMatrix_eq_groupConv`, `groupWalkMatrix_mul_eq_groupConv`,
  `groupWalkMatrix_pow_eq`,
  `pi_single_one_vecMul_groupWalkMatrix_pow`, `groupConvPow_two_mul_one`,
  `groupWalkKernel`, `isDoublyStochastic_groupWalkKernel`, `invariant_uniformOn_groupWalkKernel`,
  `isReversible_uniformOn_groupWalkKernel_iff`.
- `walkSupport`, `cayleyPow`, `cayleyPow_add`, `cayleyGrowth`, `cayleyLen`, `cayleyDiameter`,
  `groupConvPow_pos_iff_mem_cayleyPow`, `cayleyPow_cayleyDiameter_eq_univ`,
  `cayleyGrowth_cayleyDiameter`, `IsErgodicWalk`, `isErgodicWalk_iff_gen_and_not_coset`,
  `isErgodicWalk_of_one_mem_walkSupport`.
- `sepDist`, `sepDist_mem_Icc`, `sepDist_eq_zero_iff`, `sepDist_eq_one_iff`,
  `sepDist_eq_separationDiscrepancy`, `tvDistVec_le_sepDist`, `sepDist_groupConv_le`,
  `sepDist_groupConvPow_add`, `sepDist_groupConvPow_mul`, `sepDist_groupConvPow_mul_le_of_lower`,
  `tvDistVec_groupConv_le`, `tvDistVec_groupConvPow_antitone`,
  `tvDistVec_vecMul_groupWalkMatrix_pow_le`.
- `eigenvalue_ge_neg_one_add_two_mul`, `path_poincare_sum_sq_le`, `le_spectralGap_groupWalkKernel`,
  `eigenvalue_le_one_sub_div_sq_diameter`, `witness_zmod2_ergodic_and_nonergodic`,
  `witness_zmod3_ergodic_and_diameter`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators ENNReal NNReal Matrix

namespace ProbabilityTheory

/-! ### 1. Transition matrix, convolution identities, and Markov kernel -/

section UniformHelpers
variable {X : Type*}

private lemma uniformOn_univ_singleton_eq [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (x : X) :
    uniformOn (Set.univ : Set X) {x} = (Fintype.card X : ℝ≥0∞)⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton, one_div]

private lemma uniformOn_univ_real_singleton_eq [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (x : X) :
    (uniformOn (Set.univ : Set X)).real {x} = (Fintype.card X : ℝ)⁻¹ := by
  rw [Measure.real_def, uniformOn_univ_singleton_eq]; simp
end UniformHelpers

section GroupWalkMatrixDefs
variable {G : Type*} [Group G]

/-- Right-invariant transition matrix $P(s, t) = \nu(t s^{-1})$ of a random walk on $G$. -/
def groupWalkMatrix (ν : G → ℝ) : Matrix G G ℝ := fun s t ↦ ν (t * s⁻¹)

lemma groupWalkMatrix_def (ν : G → ℝ) : groupWalkMatrix ν = fun s t ↦ ν (t * s⁻¹) := rfl

@[simp, grind =] lemma groupWalkMatrix_apply (ν : G → ℝ) (s t : G) :
    groupWalkMatrix ν s t = ν (t * s⁻¹) := rfl

/-- Complexifying `groupWalkMatrix ν` recovers `TauCeti.rightWalkMatrix`. -/
theorem groupWalkMatrix_map_ofReal (ν : G → ℝ) :
    (groupWalkMatrix ν).map Complex.ofReal = TauCeti.rightWalkMatrix (fun s ↦ (ν s : ℂ)) := by
  ext s t; simp [groupWalkMatrix_apply, TauCeti.rightWalkMatrix_apply]

/-- `groupWalkMatrix ν` is symmetric if and only if $\nu(s^{-1}) = \nu(s)$ for all $s \in G$. -/
theorem isSymm_groupWalkMatrix_iff (ν : G → ℝ) :
    (groupWalkMatrix ν).IsSymm ↔ ∀ s : G, ν s⁻¹ = ν s := by
  rw [Matrix.IsSymm]
  refine ⟨fun h s ↦ by simpa [groupWalkMatrix_apply] using (congrFun (congrFun h s) 1).symm,
    fun h ↦ by ext s t; simp only [Matrix.transpose_apply, groupWalkMatrix_apply]
               rw [← h (t * s⁻¹), mul_inv_rev, inv_inv]⟩
end GroupWalkMatrixDefs

section GroupWalkAlgebra
variable {G : Type*} [Group G] [Fintype G]

lemma sum_groupWalkMatrix_row {ν : G → ℝ} (hν : IsProbDist ν) (s : G) :
    ∑ t : G, groupWalkMatrix ν s t = 1 :=
  (Equiv.sum_comp (Equiv.mulRight s⁻¹) ν).trans hν.sum_eq_one

lemma sum_groupWalkMatrix_col {ν : G → ℝ} (hν : IsProbDist ν) (t : G) :
    ∑ s : G, groupWalkMatrix ν s t = 1 :=
  (Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft t)) ν).trans hν.sum_eq_one

/-- `groupWalkMatrix ν` belongs to `Matrix.rowStochastic` whenever `IsProbDist ν`. -/
theorem groupWalkMatrix_mem_rowStochastic [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν) :
    groupWalkMatrix ν ∈ Matrix.rowStochastic ℝ G :=
  Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun s t ↦ hν.nonneg (t * s⁻¹), sum_groupWalkMatrix_row hν⟩

/-- `groupWalkMatrix ν` satisfies `IsStochasticMatrix` whenever `IsProbDist ν`. -/
theorem isStochasticMatrix_groupWalkMatrix {ν : G → ℝ} (hν : IsProbDist ν) :
    IsStochasticMatrix (groupWalkMatrix ν) :=
  ⟨fun _ _ ↦ hν.nonneg _, sum_groupWalkMatrix_row hν⟩

/-- The uniform distribution is stationary for `groupWalkMatrix ν`. -/
theorem uniformProb_vecMul_groupWalkMatrix {ν : G → ℝ} (hν : IsProbDist ν) :
    TauCeti.uniformProb G ᵥ* groupWalkMatrix ν = TauCeti.uniformProb G := by
  ext t; simp only [Matrix.vecMul, dotProduct, TauCeti.uniformProb_apply, ← Finset.mul_sum,
    sum_groupWalkMatrix_col hν, mul_one]

/-- `TauCeti.uniformProb G` satisfies `IsStationaryMeasure` for `groupWalkMatrix ν`. -/
theorem isStationaryMeasure_uniformProb_groupWalkMatrix {ν : G → ℝ} (hν : IsProbDist ν) :
    IsStationaryMeasure (groupWalkMatrix ν) (TauCeti.uniformProb G) := by
  rw [isStationaryMeasure_iff, uniformProb_vecMul_groupWalkMatrix hν]

/-- Matrix propagation $\theta \cdot P_\nu$ coincides with convolution $\nu \star \theta$. -/
theorem vecMul_groupWalkMatrix_eq_groupConv (θ ν : G → ℝ) :
    θ ᵥ* groupWalkMatrix ν = TauCeti.groupConv ν θ := by
  ext t; rw [Matrix.vecMul, dotProduct, TauCeti.groupConv_eq_sum_mul_inv]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [groupWalkMatrix_apply, mul_comm]

/-- Matrix multiplication of transition matrices reverses convolution order. -/
theorem groupWalkMatrix_mul_eq_groupConv (μ ν : G → ℝ) :
    groupWalkMatrix ν * groupWalkMatrix μ = groupWalkMatrix (TauCeti.groupConv μ ν) := by
  ext s t; rw [Matrix.mul_apply, groupWalkMatrix_apply, TauCeti.groupConv_apply]
  rw [← Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulRight t))]
  exact Finset.sum_congr rfl fun y _ ↦ by simp [groupWalkMatrix_apply, mul_assoc, mul_comm]

/-- Powers of `groupWalkMatrix ν` equal `groupWalkMatrix (TauCeti.groupConvPow ν k)`. -/
theorem groupWalkMatrix_pow_eq [DecidableEq G] (ν : G → ℝ) (k : ℕ) :
    groupWalkMatrix ν ^ k = groupWalkMatrix (TauCeti.groupConvPow ν k) := by
  induction k with
  | zero =>
    ext s t
    simp only [pow_zero, Matrix.one_apply, groupWalkMatrix_apply, TauCeti.groupConvPow_zero]
    by_cases h : s = t
    · subst h; simp
    · simp [h, Pi.single_eq_of_ne (fun heq ↦ h (eq_of_mul_inv_eq_one heq).symm)]
  | succ k ih => rw [pow_succ, ih, groupWalkMatrix_mul_eq_groupConv, TauCeti.groupConvPow_succ]

/-- Starting at $1$ reproduces `TauCeti.groupConvPow ν k` after $k$ matrix transitions. -/
theorem pi_single_one_vecMul_groupWalkMatrix_pow [DecidableEq G] (ν : G → ℝ) (k : ℕ) :
    Pi.single (1 : G) (1 : ℝ) ᵥ* groupWalkMatrix ν ^ k = TauCeti.groupConvPow ν k := by
  rw [groupWalkMatrix_pow_eq, vecMul_groupWalkMatrix_eq_groupConv, TauCeti.groupConv_pi_single_one]

lemma groupConvPow_symm [DecidableEq G] {ν : G → ℝ} (hsym : ∀ s : G, ν s⁻¹ = ν s) (k : ℕ) (x : G) :
    TauCeti.groupConvPow ν k x⁻¹ = TauCeti.groupConvPow ν k x := by
  induction k generalizing x with
  | zero =>
    simp only [TauCeti.groupConvPow_zero]; by_cases h : x = 1
    · subst h; simp
    · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (inv_ne_one.mpr h)]
  | succ k ih =>
    rw [show TauCeti.groupConvPow ν (k + 1) x = TauCeti.groupConv (TauCeti.groupConvPow ν k) ν x by
      rw [TauCeti.groupConvPow_add ν k 1, TauCeti.groupConvPow_one], TauCeti.groupConvPow_succ,
      TauCeti.groupConv_apply, TauCeti.groupConv_eq_sum_mul_inv, ← Equiv.sum_comp (Equiv.inv G)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Equiv.inv_apply, inv_inv, hsym s]
    rw [← show (x * s⁻¹)⁻¹ = s * x⁻¹ by simp, ih (x * s⁻¹), mul_comm]

/-- For symmetric $\nu$, $\nu^{\star (2m)}(1) = \sum_{x \in G} \nu^{\star m}(x)^2$. -/
theorem groupConvPow_two_mul_one [DecidableEq G] {ν : G → ℝ} (hsym : ∀ s : G, ν s⁻¹ = ν s)
    (m : ℕ) : TauCeti.groupConvPow ν (2 * m) 1 = ∑ x : G, (TauCeti.groupConvPow ν m x) ^ 2 := by
  rw [two_mul, TauCeti.groupConvPow_add, TauCeti.groupConv_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_one, groupConvPow_symm hsym m x, sq]
end GroupWalkAlgebra

section GroupWalkKernel
variable {G : Type*} [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- The Markov transition kernel on $G$ induced by the right-invariant random walk with step
distribution $\nu$. -/
noncomputable def groupWalkKernel (ν : G → ℝ) (hν : IsProbDist ν) : Kernel G G :=
  Kernel.ofPMF fun s ↦ (hν.comp_equiv (Equiv.mulRight s⁻¹)).toPMF

instance isMarkovKernel_groupWalkKernel (ν : G → ℝ) (hν : IsProbDist ν) :
    IsMarkovKernel (groupWalkKernel ν hν) := inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Evaluation of `groupWalkKernel ν hν` on a singleton `{t}` as `ENNReal.ofReal (ν (t * s⁻¹))`. -/
@[simp] theorem groupWalkKernel_apply_singleton (ν : G → ℝ) (hν : IsProbDist ν) (s t : G) :
    groupWalkKernel ν hν s {t} = ENNReal.ofReal (ν (t * s⁻¹)) := by
  rw [groupWalkKernel, Kernel.ofPMF_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact (hν.comp_equiv (Equiv.mulRight s⁻¹)).toPMF_apply t

/-- Real-valued singleton mass `(groupWalkKernel ν hν s).real {t} = ν (t * s⁻¹)`. -/
@[simp] theorem groupWalkKernel_real_singleton (ν : G → ℝ) (hν : IsProbDist ν) (s t : G) :
    (groupWalkKernel ν hν s).real {t} = ν (t * s⁻¹) := by
  rw [Measure.real_def, groupWalkKernel_apply_singleton, ENNReal.toReal_ofReal (hν.nonneg _)]

/-- Every group-walk transition kernel is doubly stochastic. -/
theorem isDoublyStochastic_groupWalkKernel (ν : G → ℝ) (hν : IsProbDist ν) :
    (groupWalkKernel ν hν).IsDoublyStochastic := by
  rw [Kernel.isDoublyStochastic_iff]; intro t; rw [tsum_fintype]
  simp only [groupWalkKernel_apply_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ hν.nonneg _),
    show ∑ s : G, ν (t * s⁻¹) = 1 from sum_groupWalkMatrix_col hν t, ENNReal.ofReal_one]

/-- The uniform measure `uniformOn Set.univ` is invariant under `groupWalkKernel`. -/
theorem invariant_uniformOn_groupWalkKernel (ν : G → ℝ) (hν : IsProbDist ν) :
    (groupWalkKernel ν hν).Invariant (uniformOn (Set.univ : Set G)) := by
  rw [Kernel.invariant_iff_singleton]; intro t
  have hcol := (Kernel.isDoublyStochastic_iff.mp (isDoublyStochastic_groupWalkKernel ν hν)) t
  simp only [uniformOn_univ_singleton_eq, ENNReal.tsum_mul_left, hcol, mul_one]

/-- `groupWalkKernel ν hν` is `uniformOn Set.univ`-reversible iff $\nu(s^{-1}) = \nu(s)$. -/
theorem isReversible_uniformOn_groupWalkKernel_iff (ν : G → ℝ) (hν : IsProbDist ν) :
    (groupWalkKernel ν hν).IsReversible (uniformOn (Set.univ : Set G)) ↔
      ∀ s : G, ν s⁻¹ = ν s := by
  rw [Kernel.isReversible_iff_singleton]
  have hne : (Fintype.card G : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have htop : (Fintype.card G : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (by simp [Fintype.card_ne_zero])
  simp only [uniformOn_univ_singleton_eq, groupWalkKernel_apply_singleton]
  refine ⟨fun h s ↦ ?_, fun h s t ↦ by congr 2; rw [← h (t * s⁻¹), mul_inv_rev, inv_inv]⟩
  have h1 := h s 1
  rw [ENNReal.mul_right_inj hne htop,
    ENNReal.ofReal_eq_ofReal_iff (hν.nonneg _) (hν.nonneg _)] at h1
  simpa using h1
end GroupWalkKernel

/-! ### 2. Cayley powers, growth, diameter, word length, and the ergodic theorem -/

section WalkSupportDefs
variable {X : Type*} [Fintype X]

/-- The support $\{s \in X : \nu(s) > 0\}$ of a real-valued function on a finite type. -/
noncomputable def walkSupport (ν : X → ℝ) : Finset X := by
  classical exact Finset.univ.filter (fun s ↦ 0 < ν s)

lemma walkSupport_def (ν : X → ℝ) [DecidablePred fun s ↦ 0 < ν s] :
    walkSupport ν = Finset.univ.filter (fun s ↦ 0 < ν s) := by ext s; simp [walkSupport]

@[simp, grind =] lemma mem_walkSupport_iff (ν : X → ℝ) (s : X) : s ∈ walkSupport ν ↔ 0 < ν s := by
  classical simp [walkSupport]

lemma walkSupport_nonempty {ν : X → ℝ} (hν : IsProbDist ν) : (walkSupport ν).Nonempty := by
  obtain ⟨s, hs⟩ := hν.exists_pos; exact ⟨s, (mem_walkSupport_iff ν s).mpr hs⟩
end WalkSupportDefs

section CayleyPowers
variable {G : Type*} [Group G] [DecidableEq G]

/-- The $k$-fold Cayley product $S^k \subseteq G$ with $S^0 = \{1\}$ and $S^{k+1} = S \cdot S^k$. -/
def cayleyPow (S : Finset G) : ℕ → Finset G
  | 0 => {1}
  | k + 1 => Finset.image₂ (· * ·) S (cayleyPow S k)

@[simp, grind =] lemma cayleyPow_zero (S : Finset G) : cayleyPow S 0 = {1} := rfl

lemma cayleyPow_succ (S : Finset G) (k : ℕ) :
    cayleyPow S (k + 1) = Finset.image₂ (· * ·) S (cayleyPow S k) := rfl

@[simp] lemma cayleyPow_one (S : Finset G) : cayleyPow S 1 = S := by ext x; simp [cayleyPow]

lemma mem_cayleyPow_succ_iff (S : Finset G) (k : ℕ) (x : G) :
    x ∈ cayleyPow S (k + 1) ↔ ∃ s ∈ S, ∃ y ∈ cayleyPow S k, s * y = x := by
  simp [cayleyPow, Finset.mem_image₂]

/-- Additivity of Cayley powers: $S^{m+n} = S^m \cdot S^n$. -/
theorem cayleyPow_add (S : Finset G) (m n : ℕ) :
    cayleyPow S (m + n) = Finset.image₂ (· * ·) (cayleyPow S m) (cayleyPow S n) := by
  induction m with
  | zero => ext x; simp [cayleyPow]
  | succ m ih =>
    ext x; rw [Nat.succ_add, mem_cayleyPow_succ_iff, ih]
    simp only [Finset.mem_image₂, cayleyPow_succ]
    constructor
    · rintro ⟨s, hs, _, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨s * a, ⟨s, hs, a, ha, rfl⟩, b, hb, mul_assoc s a b⟩
    · rintro ⟨_, ⟨s, hs, a, ha, rfl⟩, b, hb, rfl⟩
      exact ⟨s, hs, a * b, ⟨a, ha, b, hb, rfl⟩, (mul_assoc s a b).symm⟩

lemma mul_mem_cayleyPow_add {S : Finset G} {m n : ℕ} {x y : G}
    (hx : x ∈ cayleyPow S m) (hy : y ∈ cayleyPow S n) : x * y ∈ cayleyPow S (m + n) := by
  rw [cayleyPow_add]; exact Finset.mem_image₂_of_mem hx hy

lemma pow_mem_cayleyPow {S : Finset G} {s : G} (hs : s ∈ S) (k : ℕ) : s ^ k ∈ cayleyPow S k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ']; exact (mem_cayleyPow_succ_iff S k _).mpr ⟨s, hs, s ^ k, ih, rfl⟩

lemma one_mem_cayleyPow {S : Finset G} (h1 : (1 : G) ∈ S) (k : ℕ) : (1 : G) ∈ cayleyPow S k := by
  simpa using pow_mem_cayleyPow h1 k

lemma cayleyPow_mono {S : Finset G} (h1 : (1 : G) ∈ S) {m n : ℕ} (hmn : m ≤ n) :
    cayleyPow S m ⊆ cayleyPow S n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact fun _ hx ↦ by simpa using mul_mem_cayleyPow_add hx (one_mem_cayleyPow h1 r)

lemma inv_mem_cayleyPow_iff {S : Finset G} (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (k : ℕ) (x : G) :
    x⁻¹ ∈ cayleyPow S k ↔ x ∈ cayleyPow S k := by
  suffices h : ∀ y, y ∈ cayleyPow S k → y⁻¹ ∈ cayleyPow S k from
    ⟨fun hx ↦ by simpa using h x⁻¹ hx, h x⟩
  induction k with
  | zero => intro y hy; simp only [cayleyPow_zero, Finset.mem_singleton] at hy ⊢; simp [hy]
  | succ k ih =>
    intro y hy; rcases (mem_cayleyPow_succ_iff S k y).mp hy with ⟨s, hs, z, hz, rfl⟩
    rw [mul_inv_rev]; exact mul_mem_cayleyPow_add (ih z hz) (by simpa using hsym s hs)

lemma cayleyPow_subset_closure (S : Finset G) (k : ℕ) :
    (cayleyPow S k : Set G) ⊆ Subgroup.closure (S : Set G) := by
  induction k with
  | zero =>
    intro x hx
    simp only [cayleyPow_zero, Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx; exact one_mem _
  | succ k ih =>
    intro x hx
    rcases (mem_cayleyPow_succ_iff S k x).mp (Finset.mem_coe.mp hx) with ⟨s, hs, y, hy, rfl⟩
    exact mul_mem (Subgroup.subset_closure hs) (ih hy)

/-- The Cayley volume growth function $V(k) = |S^k|$. -/
def cayleyGrowth (S : Finset G) (k : ℕ) : ℕ := (cayleyPow S k).card

lemma cayleyGrowth_def (S : Finset G) (k : ℕ) : cayleyGrowth S k = (cayleyPow S k).card := rfl

lemma cayleyGrowth_mono {S : Finset G} (h1 : (1 : G) ∈ S) {m n : ℕ} (hmn : m ≤ n) :
    cayleyGrowth S m ≤ cayleyGrowth S n := Finset.card_le_card (cayleyPow_mono h1 hmn)

/-- The word length $|x|_S = \inf\{k \in \mathbb{N} : x \in S^k\}$. -/
noncomputable def cayleyLen (S : Finset G) (x : G) : ℕ := sInf {k : ℕ | x ∈ cayleyPow S k}

lemma cayleyLen_def (S : Finset G) (x : G) :
    cayleyLen S x = sInf {k : ℕ | x ∈ cayleyPow S k} := rfl

lemma cayleyLen_le_of_mem_cayleyPow {S : Finset G} {k : ℕ} {x : G} (hx : x ∈ cayleyPow S k) :
    cayleyLen S x ≤ k := Nat.sInf_le hx

private lemma inv_mem_cayleyPow_mul [Finite G] {S : Finset G} {m : ℕ} {a : G}
    (ha : a ∈ cayleyPow S m) : a⁻¹ ∈ cayleyPow S ((orderOf a - 1) * m) := by
  have hpow : ∀ r : ℕ, a ^ r ∈ cayleyPow S (r * m) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', Nat.succ_mul, Nat.add_comm]; exact mul_mem_cayleyPow_add ha ih
  have hinv : a⁻¹ = a ^ (orderOf a - 1) := inv_eq_of_mul_eq_one_right <| by
    rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
  exact hinv ▸ hpow (orderOf a - 1)

private lemma exists_mem_cayleyPow_of_closure_eq_top [Finite G] {S : Finset G}
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : G) : ∃ k : ℕ, x ∈ cayleyPow S k := by
  let H : Subgroup G :=
    { carrier := {g : G | ∃ k : ℕ, g ∈ cayleyPow S k}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := fun ⟨_, hm⟩ ⟨_, hn⟩ ↦ ⟨_, mul_mem_cayleyPow_add hm hn⟩
      inv_mem' := fun ⟨_, hm⟩ ↦ ⟨_, inv_mem_cayleyPow_mul hm⟩ }
  have htop : H = ⊤ :=
    eq_top_iff.mpr (hgen ▸ (Subgroup.closure_le H).mpr fun s hs ↦ ⟨1, by simpa using hs⟩)
  exact show x ∈ H from htop ▸ Subgroup.mem_top x

lemma mem_cayleyPow_cayleyLen [Finite G] {S : Finset G} (hgen : Subgroup.closure (S : Set G) = ⊤)
    (x : G) : x ∈ cayleyPow S (cayleyLen S x) :=
  Nat.sInf_mem (s := {k : ℕ | x ∈ cayleyPow S k}) (exists_mem_cayleyPow_of_closure_eq_top hgen x)

lemma cayleyLen_le_iff_mem_cayleyPow [Finite G] {S : Finset G} (h1 : (1 : G) ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (r : ℕ) (x : G) :
    cayleyLen S x ≤ r ↔ x ∈ cayleyPow S r :=
  ⟨fun h ↦ cayleyPow_mono h1 h (mem_cayleyPow_cayleyLen hgen x), cayleyLen_le_of_mem_cayleyPow⟩

lemma cayleyLen_mul_le [Finite G] {S : Finset G} (hgen : Subgroup.closure (S : Set G) = ⊤)
    (x y : G) : cayleyLen S (x * y) ≤ cayleyLen S x + cayleyLen S y :=
  cayleyLen_le_of_mem_cayleyPow
    (mul_mem_cayleyPow_add (mem_cayleyPow_cayleyLen hgen x) (mem_cayleyPow_cayleyLen hgen y))
end CayleyPowers

section CayleyAndErgodicity
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The support of $\nu^{\star k}$ coincides with `cayleyPow (walkSupport ν) k`. -/
theorem groupConvPow_pos_iff_mem_cayleyPow {ν : G → ℝ} (hν : IsProbDist ν) (k : ℕ) (x : G) :
    0 < TauCeti.groupConvPow ν k x ↔ x ∈ cayleyPow (walkSupport ν) k := by
  induction k generalizing x with
  | zero =>
    simp only [TauCeti.groupConvPow_zero, cayleyPow_zero, Finset.mem_singleton]
    by_cases hx : x = 1 <;> simp [hx]
  | succ k ih =>
    rw [TauCeti.groupConvPow_succ, TauCeti.groupConv_apply, mem_cayleyPow_succ_iff,
      Finset.sum_pos_iff_of_nonneg fun y _ ↦
        mul_nonneg (hν.nonneg y) ((TauCeti.isProbDist_groupConvPow hν k).nonneg _)]
    constructor
    · rintro ⟨y, -, hpos⟩
      exact ⟨y, (mem_walkSupport_iff ν y).mpr (lt_of_le_of_ne (hν.nonneg y)
          fun h0 ↦ by simp [← h0] at hpos), y⁻¹ * x, (ih _).mp (lt_of_le_of_ne
          ((TauCeti.isProbDist_groupConvPow hν k).nonneg _) fun h0 ↦ by simp [← h0] at hpos),
          mul_inv_cancel_left y x⟩
    · rintro ⟨s, hs, y, hy, rfl⟩
      exact ⟨s, Finset.mem_univ s, by
        rw [inv_mul_cancel_left]; exact mul_pos ((mem_walkSupport_iff ν s).mp hs) ((ih y).mpr hy)⟩

/-- The Cayley diameter $\Delta(S) = \inf\{k \in \mathbb{N} : S^k = G\}$. -/
noncomputable def cayleyDiameter (S : Finset G) : ℕ := sInf {k : ℕ | cayleyPow S k = Finset.univ}

lemma cayleyDiameter_def (S : Finset G) :
    cayleyDiameter S = sInf {k : ℕ | cayleyPow S k = Finset.univ} := rfl

/-- When $1 \in S$ and $\langle S \rangle = G$, $S^{\Delta(S)} = G$. -/
theorem cayleyPow_cayleyDiameter_eq_univ {S : Finset G} (h1 : (1 : G) ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) : cayleyPow S (cayleyDiameter S) = Finset.univ := by
  choose f hf using exists_mem_cayleyPow_of_closure_eq_top hgen
  exact Nat.sInf_mem (s := {k : ℕ | cayleyPow S k = Finset.univ})
    ⟨Finset.univ.sup f, Finset.eq_univ_iff_forall.mpr fun x ↦
      cayleyPow_mono h1 (Finset.le_sup (Finset.mem_univ x)) (hf x)⟩

/-- When $1 \in S$ and $\langle S \rangle = G$, $V(\Delta(S)) = |G|$. -/
theorem cayleyGrowth_cayleyDiameter {S : Finset G} (h1 : (1 : G) ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    cayleyGrowth S (cayleyDiameter S) = Fintype.card G := by
  rw [cayleyGrowth_def, cayleyPow_cayleyDiameter_eq_univ h1 hgen, Finset.card_univ]

lemma cayleyLen_le_cayleyDiameter {S : Finset G} (h1 : (1 : G) ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x : G) : cayleyLen S x ≤ cayleyDiameter S :=
  cayleyLen_le_of_mem_cayleyPow
    (by rw [cayleyPow_cayleyDiameter_eq_univ h1 hgen]; exact Finset.mem_univ x)

/-- Predicate that the right-invariant random walk driven by $\nu$ is ergodic: there exists
$n_0 > 0$ such that $\nu^{\star n_0}(s) > 0$ for all $s \in G$. -/
def IsErgodicWalk (ν : G → ℝ) : Prop :=
  ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ s : G, 0 < TauCeti.groupConvPow ν n₀ s

lemma isErgodicWalk_def (ν : G → ℝ) :
    IsErgodicWalk ν = (∃ n₀ : ℕ, 0 < n₀ ∧ ∀ s : G, 0 < TauCeti.groupConvPow ν n₀ s) := rfl

@[simp, grind =] lemma isErgodicWalk_iff (ν : G → ℝ) :
    IsErgodicWalk ν ↔ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ s : G, 0 < TauCeti.groupConvPow ν n₀ s := Iff.rfl

private lemma exists_cayleyPow_univ_of_gen_and_not_coset {S : Finset G} (hS : S.Nonempty)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hcoset : ∀ H : Subgroup G, H.Normal → H ≠ ⊤ → ¬ ∃ g : G, ∀ s ∈ S, s * g⁻¹ ∈ H) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ cayleyPow S n₀ = Finset.univ := by
  classical
  obtain ⟨s₀, hs₀⟩ := hS
  let P : Set ℕ := {n : ℕ | (1 : G) ∈ cayleyPow S n}
  have hP0 : 0 ∈ P := by simp [P]
  have hPadd : ∀ {m n}, m ∈ P → n ∈ P → m + n ∈ P := fun hm hn ↦ by
    simpa [P] using mul_mem_cayleyPow_add hm hn
  have hPl₀ : 0 < orderOf s₀ ∧ orderOf s₀ ∈ P := ⟨orderOf_pos s₀, by
    change (1 : G) ∈ cayleyPow S (orderOf s₀); rw [← pow_orderOf_eq_one s₀]
    exact pow_mem_cayleyPow hs₀ _⟩
  let I : AddSubgroup ℤ := AddSubgroup.closure ((Nat.cast : ℕ → ℤ) '' P)
  have hex_d : ∃ m : ℕ, 0 < m ∧ (m : ℤ) ∈ I :=
    ⟨orderOf s₀, hPl₀.1, AddSubgroup.subset_closure (Set.mem_image_of_mem Nat.cast hPl₀.2)⟩
  set d : ℕ := Nat.find hex_d
  have hd_pos : 0 < d := (Nat.find_spec hex_d).1
  have hd_mem : (d : ℤ) ∈ I := (Nat.find_spec hex_d).2
  have hd_dvd : ∀ n ∈ P, d ∣ n := fun n hn ↦ Nat.dvd_of_mod_eq_zero <| by
    by_contra hne
    have hdiv : (d : ℤ) * (n / d : ℕ) + (n % d : ℕ) = (n : ℤ) := by
      exact_mod_cast Nat.div_add_mod n d
    have hr_mem : ((n % d : ℕ) : ℤ) ∈ I := by
      have h := sub_mem (AddSubgroup.subset_closure (Set.mem_image_of_mem Nat.cast hn))
        (nsmul_mem hd_mem (n / d))
      rwa [show (n : ℤ) - (n / d) • (d : ℤ) = ((n % d : ℕ) : ℤ) by rw [nsmul_eq_mul]; linarith] at h
    exact Nat.find_min hex_d (Nat.mod_lt n hd_pos) ⟨Nat.pos_of_ne_zero hne, hr_mem⟩
  let N : Subgroup G :=
    { carrier := {x : G | ∃ m : ℕ, x ∈ cayleyPow S (m * d)}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := fun ⟨_, hm₁⟩ ⟨_, hm₂⟩ ↦
        ⟨_, by rw [Nat.add_mul]; exact mul_mem_cayleyPow_add hm₁ hm₂⟩
      inv_mem' := fun ⟨m, hm⟩ ↦ ⟨(orderOf _ - 1) * m, by
        rw [Nat.mul_assoc]; exact inv_mem_cayleyPow_mul hm⟩ }
  have hN_normal : N.Normal := ⟨fun x ⟨m, hm⟩ g ↦ by
    obtain ⟨k, hk⟩ := exists_mem_cayleyPow_of_closure_eq_top hgen g
    obtain ⟨l, hl⟩ := exists_mem_cayleyPow_of_closure_eq_top hgen g⁻¹
    obtain ⟨q, hq⟩ := hd_dvd (k + l) (by
      change (1 : G) ∈ cayleyPow S (k + l)
      rw [← mul_inv_cancel g]; exact mul_mem_cayleyPow_add hk hl)
    exact ⟨q + m, by
      have hmem := mul_mem_cayleyPow_add (mul_mem_cayleyPow_add hk hm) hl
      rwa [show k + m * d + l = (q + m) * d by linarith] at hmem⟩⟩
  obtain ⟨l, hl⟩ := exists_mem_cayleyPow_of_closure_eq_top hgen s₀⁻¹
  have h1l : 1 + l ∈ P := by
    change (1 : G) ∈ cayleyPow S (1 + l); rw [← mul_inv_cancel s₀]
    exact mul_mem_cayleyPow_add (by rw [cayleyPow_one]; exact hs₀) hl
  obtain ⟨q₀, hq₀⟩ := hd_dvd (1 + l) h1l
  have hN_top : N = ⊤ := by
    by_contra hne; refine hcoset N hN_normal hne ⟨s₀, fun s hs ↦ ⟨q₀, ?_⟩⟩
    have hm := mul_mem_cayleyPow_add (by rw [cayleyPow_one]; exact hs) hl
    rwa [hq₀, mul_comm] at hm
  rcases (show s₀ ∈ N from hN_top ▸ Subgroup.mem_top s₀) with ⟨m₀, hm₀⟩
  have hd_l : d ∣ l := (Nat.dvd_add_right (dvd_mul_left d m₀)).mp (hd_dvd (m₀ * d + l) (by
    change (1 : G) ∈ cayleyPow S (m₀ * d + l); rw [← mul_inv_cancel s₀]
    exact mul_mem_cayleyPow_add hm₀ hl))
  have hone_I : (1 : ℤ) ∈ I := by
    simpa [Nat.eq_one_of_dvd_one ((Nat.dvd_add_left hd_l).mp (hd_dvd (1 + l) h1l))] using hd_mem
  let D : AddSubgroup ℤ :=
    { carrier := {z : ℤ | ∃ a ∈ P, ∃ b ∈ P, z = (a : ℤ) - (b : ℤ)}
      zero_mem' := ⟨0, hP0, 0, hP0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ + a₂, hPadd ha₁ ha₂, b₁ + b₂, hPadd hb₁ hb₂, by push_cast; ring⟩
      neg_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, by ring⟩ }
  have hI_le_D : I ≤ D := (AddSubgroup.closure_le D).mpr <| by
    rintro _ ⟨n, hn, rfl⟩; exact ⟨n, hn, 0, hP0, by simp⟩
  rcases hI_le_D hone_I with ⟨a, ha, b, hb, hab⟩
  let b' : ℕ := b + orderOf s₀
  have hb'_P : b' ∈ P := hPadd hb hPl₀.2
  have hb'1_P : b' + 1 ∈ P := by rw [show b' + 1 = a + orderOf s₀ by omega]; exact hPadd ha hPl₀.2
  have hP_mul : ∀ m k : ℕ, m ∈ P → k * m ∈ P := fun m k hm ↦ by
    induction k with | zero => simpa using hP0 | succ k ih => rw [Nat.succ_mul]; exact hPadd ih hm
  have hP_large : ∀ n : ℕ, b' * b' ≤ n → n ∈ P := fun n hn ↦ by
    set q := n / b'; set r := n % b'
    have hdiv : b' * q + r = n := Nat.div_add_mod n b'
    have hr : r < b' := Nat.mod_lt n (Nat.add_pos_right b hPl₀.1)
    have hq : b' ≤ q := by have : b' < q + 1 := Nat.lt_of_mul_lt_mul_left (by nlinarith); omega
    have heq : n = (q - r) * b' + r * (b' + 1) := by
      have hqr : r ≤ q := by omega
      zify [hqr] at hdiv ⊢; linarith
    rw [heq]; exact hPadd (hP_mul b' (q - r) hb'_P) (hP_mul (b' + 1) r hb'1_P)
  choose f hf using exists_mem_cayleyPow_of_closure_eq_top hgen
  refine ⟨Finset.univ.sup f + b' * b' + 1, by omega, Finset.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  have hfx : f x ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ x)
  simpa [Nat.add_sub_of_le (show f x ≤ Finset.univ.sup f + b' * b' + 1 by omega)] using
    mul_mem_cayleyPow_add (hf x) (hP_large (Finset.univ.sup f + b' * b' + 1 - f x) (by omega))

/-- **Ergodic Theorem for Random Walks on Finite Groups**: A right-invariant random walk driven by
$\nu$ on a finite group $G$ is ergodic iff `walkSupport ν` generates $G$ and is not contained in
any coset of any proper normal subgroup of $G$. -/
theorem isErgodicWalk_iff_gen_and_not_coset {ν : G → ℝ} (hν : IsProbDist ν) :
    IsErgodicWalk ν ↔
      Subgroup.closure (walkSupport ν : Set G) = ⊤ ∧
        ∀ H : Subgroup G, H.Normal → H ≠ ⊤ → ¬ ∃ g : G, ∀ s ∈ walkSupport ν, s * g⁻¹ ∈ H := by
  set S := walkSupport ν; have hpos_iff := groupConvPow_pos_iff_mem_cayleyPow hν
  constructor
  · rintro ⟨n₀, -, hn₀⟩
    have huniv : cayleyPow S n₀ = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun x ↦ (hpos_iff n₀ x).mp (hn₀ x)
    refine ⟨eq_top_iff.mpr fun x _ ↦
      cayleyPow_subset_closure S n₀ (by rw [huniv]; exact Finset.mem_univ x),
      fun H hH hHne ⟨g, hg⟩ ↦ ?_⟩
    have hpow : ∀ k x, x ∈ cayleyPow S k →
        (QuotientGroup.mk x : G ⧸ H) = (QuotientGroup.mk g : G ⧸ H) ^ k := fun k ↦ by
      induction k with
      | zero => intro x hx; simp only [cayleyPow_zero, Finset.mem_singleton] at hx; subst hx; simp
      | succ k ih =>
        intro x hx; rcases (mem_cayleyPow_succ_iff S k x).mp hx with ⟨s, hs, y, hy, rfl⟩
        have hs_eq : (QuotientGroup.mk s : G ⧸ H) = (QuotientGroup.mk g : G ⧸ H) := by
          rw [QuotientGroup.eq]
          simpa [mul_assoc] using hH.conj_mem (s * g⁻¹)⁻¹ (inv_mem (hg s hs)) s⁻¹
        rw [QuotientGroup.mk_mul, hs_eq, ih y hy, pow_succ']
    have h1_eq := hpow n₀ 1 (by rw [huniv]; exact Finset.mem_univ 1)
    apply hHne; rw [eq_top_iff]; intro x _
    have hx_eq := hpow n₀ x (by rw [huniv]; exact Finset.mem_univ x)
    rwa [← h1_eq, QuotientGroup.mk_one, QuotientGroup.eq_one_iff] at hx_eq
  · rintro ⟨hgen, hcoset⟩
    obtain ⟨n₀, hn₀, huniv⟩ :=
      exists_cayleyPow_univ_of_gen_and_not_coset (walkSupport_nonempty hν) hgen hcoset
    exact ⟨n₀, hn₀, fun x ↦ (hpos_iff n₀ x).mpr (by rw [huniv]; exact Finset.mem_univ x)⟩

/-- A right-invariant random walk whose support generates $G$ and contains $1$ is ergodic. -/
theorem isErgodicWalk_of_one_mem_walkSupport {ν : G → ℝ} (hν : IsProbDist ν)
    (h1 : (1 : G) ∈ walkSupport ν) (hgen : Subgroup.closure (walkSupport ν : Set G) = ⊤) :
    IsErgodicWalk ν := by
  rw [isErgodicWalk_iff_gen_and_not_coset hν]
  refine ⟨hgen, fun H _ hHne ⟨g, hg⟩ ↦ hHne ?_⟩
  have hg_mem : g ∈ H := inv_inv g ▸ inv_mem (by simpa using hg 1 h1)
  exact eq_top_iff.mpr (hgen ▸ (Subgroup.closure_le H).mpr fun s hs ↦ by
    simpa using mul_mem (hg s hs) hg_mem)
end CayleyAndErgodicity

/-! ### 3. Separation distance, monotonicity, and initial-distribution bound -/

section TVAndSeparation
variable {X : Type*} [Fintype X]

/-- Separation distance $s(\mu) = \max_{x \in X} \bigl(1 - |X|\,\mu(x)\bigr)$ to uniform. -/
noncomputable def sepDist [Nonempty X] (μ : X → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s ↦ 1 - (Fintype.card X : ℝ) * μ s)

lemma sepDist_def [Nonempty X] (μ : X → ℝ) :
    sepDist μ = Finset.univ.sup' Finset.univ_nonempty (fun s ↦ 1 - (Fintype.card X : ℝ) * μ s) :=
  rfl

lemma le_sepDist [Nonempty X] (μ : X → ℝ) (s : X) : 1 - (Fintype.card X : ℝ) * μ s ≤ sepDist μ :=
  Finset.le_sup' (f := fun x ↦ 1 - (Fintype.card X : ℝ) * μ x) (Finset.mem_univ s)

lemma sepDist_le_iff [Nonempty X] {μ : X → ℝ} {c : ℝ} :
    sepDist μ ≤ c ↔ ∀ s : X, 1 - (Fintype.card X : ℝ) * μ s ≤ c := by
  rw [sepDist_def, Finset.sup'_le_iff]; simp

/-- Separation distance of a probability distribution lies in $[0, 1]$. -/
theorem sepDist_mem_Icc [Nonempty X] {μ : X → ℝ} (hμ : IsProbDist μ) :
    0 ≤ sepDist μ ∧ sepDist μ ≤ 1 := by
  refine ⟨?_, sepDist_le_iff.mpr fun s ↦ by
    nlinarith [hμ.nonneg s, Nat.cast_nonneg (α := ℝ) (Fintype.card X)]⟩
  by_contra hlt; push Not at hlt
  have hsum : ∑ _ : X, (1 : ℝ) < ∑ s : X, (Fintype.card X : ℝ) * μ s :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦ by linarith [le_sepDist μ s]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
    hμ.sum_eq_one, mul_one] at hsum
  exact lt_irrefl _ hsum

/-- `sepDist μ = 0` if and only if $\mu$ is the uniform distribution. -/
theorem sepDist_eq_zero_iff [Nonempty X] {μ : X → ℝ} (hμ : IsProbDist μ) :
    sepDist μ = 0 ↔ μ = TauCeti.uniformProb X := by
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun h0 ↦ ?_, fun hu ↦ ?_⟩
  · have hge : ∀ s : X, (Fintype.card X : ℝ)⁻¹ ≤ μ s := fun s ↦
      (inv_le_iff_one_le_mul₀' hcard).mpr (by linarith [le_sepDist μ s])
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sub_nonneg.mpr (hge s)).mp <| by
      rw [Finset.sum_sub_distrib, hμ.sum_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hcard.ne', sub_self]
    ext s; rw [TauCeti.uniformProb_apply]; linarith [hz s (Finset.mem_univ s)]
  · subst hu; exact le_antisymm (sepDist_le_iff.mpr fun s ↦ by
      rw [TauCeti.uniformProb_apply, mul_inv_cancel₀ hcard.ne', sub_self]) (sepDist_mem_Icc hμ).1

/-- `sepDist μ = 1` if and only if $\mu(s) = 0$ for some $s \in X$. -/
theorem sepDist_eq_one_iff [Nonempty X] {μ : X → ℝ} (hμ : IsProbDist μ) :
    sepDist μ = 1 ↔ ∃ s : X, μ s = 0 := by
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun h1 ↦ ?_, fun ⟨s, hs⟩ ↦ le_antisymm (sepDist_mem_Icc hμ).2
    (by simpa [hs] using le_sepDist μ s)⟩
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun x ↦ 1 - (Fintype.card X : ℝ) * μ x)
  exact ⟨s, (mul_eq_zero.mp (by linarith [show sepDist μ = 1 - (Fintype.card X : ℝ) * μ s from hs]))
    |>.resolve_left hcard.ne'⟩

/-- Bridge between `sepDist μ` and `ProbabilityTheory.separationDiscrepancy`. -/
theorem sepDist_eq_separationDiscrepancy [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ : X → ℝ} (hμ : IsProbDist μ) :
    sepDist μ = separationDiscrepancy hμ.toPMF.toMeasure
      (TauCeti.isProbDist_uniformProb (G := X)).toPMF.toMeasure := by
  set νu : Measure X := (TauCeti.isProbDist_uniformProb (G := X)).toPMF.toMeasure
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hνu_s : ∀ s : X, νu {s} = ENNReal.ofReal ((Fintype.card X : ℝ)⁻¹) := fun s ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      (TauCeti.isProbDist_uniformProb (G := X)).toPMF_apply s, TauCeti.uniformProb_apply]
  have hdens : hμ.toPMF.toMeasure =
      νu.withDensity (fun s ↦ ENNReal.ofReal ((Fintype.card X : ℝ) * μ s)) :=
    Measure.ext_iff_singleton.mpr fun s ↦ by
      rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton, hνu_s,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hμ.toPMF_apply s,
        ← ENNReal.ofReal_mul (mul_nonneg hcard.le (hμ.nonneg s)),
        mul_comm (Fintype.card X : ℝ) (μ s), mul_assoc, mul_inv_cancel₀ hcard.ne', mul_one]
  have hcongr : (fun s ↦ 1 - (hμ.toPMF.toMeasure.rnDeriv νu s).toReal) =ᵐ[νu]
      fun s ↦ 1 - (Fintype.card X : ℝ) * μ s := by
    filter_upwards [hdens ▸ νu.rnDeriv_withDensity (measurable_of_finite _)] with s hs
    rw [hs, ENNReal.toReal_ofReal (mul_nonneg hcard.le (hμ.nonneg s))]
  rw [separationDiscrepancy_def, essSup_congr_ae hcongr]
  apply le_antisymm
  · refine sepDist_le_iff.mpr fun s ↦ by
      by_contra hlt
      exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr hcard)).ne' <| hνu_s s ▸
        measure_mono_null (Set.singleton_subset_iff.mpr hlt) (ae_iff.mp <|
          ae_le_essSup (μ := νu) (f := fun x ↦ 1 - (Fintype.card X : ℝ) * μ x)
            (Filter.isBoundedUnder_of ⟨sepDist μ, fun x ↦ le_sepDist μ x⟩))
  · refine essSup_le_of_ae_le
      (hfbdd := Filter.isCoboundedUnder_le_of_le (x := 1 - (Fintype.card X : ℝ)) _ fun s ↦ ?_)
      (sepDist μ) (ae_of_all _ fun s ↦ le_sepDist μ s)
    have hle1 : μ s ≤ 1 :=
      (Finset.single_le_sum (fun x _ ↦ hμ.nonneg x) (Finset.mem_univ s)).trans_eq hμ.sum_eq_one
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X)]

/-- Total variation distance to the uniform distribution is bounded by separation distance. -/
theorem tvDistVec_le_sepDist [Nonempty X] {μ : X → ℝ} (hμ : IsProbDist μ) :
    tvDistVec μ (TauCeti.uniformProb X) ≤ sepDist μ := by
  classical
  have hcard : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : ∀ A : Finset X, ∑ s ∈ A, (TauCeti.uniformProb X s - μ s) ≤ sepDist μ := fun A ↦ by
    calc ∑ s ∈ A, (TauCeti.uniformProb X s - μ s)
        ≤ ∑ _ ∈ A, (Fintype.card X : ℝ)⁻¹ * sepDist μ := Finset.sum_le_sum fun s _ ↦ by
          have h2 := mul_le_mul_of_nonneg_left (le_sepDist μ s) (inv_nonneg.mpr hcard.le)
          rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul] at h2
          simpa [TauCeti.uniformProb_apply] using h2
      _ = ((A.card : ℝ) / (Fintype.card X : ℝ)) * sepDist μ := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; ring
      _ ≤ 1 * sepDist μ := mul_le_mul_of_nonneg_right
          ((div_le_one hcard).mpr (by exact_mod_cast Finset.card_le_univ A)) (sepDist_mem_Icc hμ).1
      _ = sepDist μ := one_mul _
  have heq : ∑ s : X, μ s = ∑ s : X, TauCeti.uniformProb X s := by
    rw [hμ.sum_eq_one, (TauCeti.isProbDist_uniformProb (G := X)).sum_eq_one]
  rw [tvDistVec_eq_sup' heq]
  refine Finset.sup'_le _ _ fun A _ ↦ by
    rw [Finset.sum_sub_distrib]
    refine abs_sub_le_iff.mpr ⟨?_, by rw [← Finset.sum_sub_distrib]; exact hsub A⟩
    have hcomp : ∑ s ∈ A, μ s - ∑ s ∈ A, TauCeti.uniformProb X s =
        ∑ s ∈ Aᶜ, (TauCeti.uniformProb X s - μ s) := by
      have h1 := Finset.sum_add_sum_compl A μ
      have h2 := Finset.sum_add_sum_compl A (TauCeti.uniformProb X)
      rw [hμ.sum_eq_one] at h1
      rw [(TauCeti.isProbDist_uniformProb (G := X)).sum_eq_one] at h2
      rw [Finset.sum_sub_distrib]; linarith
    rw [hcomp]; exact hsub Aᶜ
end TVAndSeparation

section GroupWalkMixingBasics
variable {G : Type*} [Group G] [Fintype G]

/-- Submultiplicativity of separation distance: $s(\mu_1 \star \mu_2) \le s(\mu_1)\,s(\mu_2)$. -/
theorem sepDist_groupConv_le {μ₁ μ₂ : G → ℝ} (h₁ : IsProbDist μ₁) (h₂ : IsProbDist μ₂) :
    sepDist (TauCeti.groupConv μ₁ μ₂) ≤ sepDist μ₁ * sepDist μ₂ := by
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  set s₁ := sepDist μ₁; set s₂ := sepDist μ₂
  let r : (G → ℝ) → G → ℝ := fun μ y ↦ μ y - (1 - sepDist μ) * (Fintype.card G : ℝ)⁻¹
  have hr_nn : ∀ μ y, 0 ≤ r μ y := fun μ y ↦ by
    have h := mul_le_mul_of_nonneg_left (le_sepDist μ y) (inv_nonneg.mpr hcard.le)
    rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul] at h
    dsimp only [r]; linarith [mul_comm (1 - sepDist μ) (Fintype.card G : ℝ)⁻¹]
  have hr_sum : ∀ {μ}, IsProbDist μ → ∑ y : G, r μ y = sepDist μ := fun hμ ↦ by
    simp only [r, Finset.sum_sub_distrib, hμ.sum_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]; field_simp [hcard.ne']; ring
  refine sepDist_le_iff.mpr fun x ↦ ?_
  have hr₂_shift : ∑ y : G, r μ₂ (y⁻¹ * x) = s₂ :=
    (Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulRight x)) (r μ₂)).trans (hr_sum h₂)
  have hexp : TauCeti.groupConv μ₁ μ₂ x =
      (1 - s₁ * s₂) * (Fintype.card G : ℝ)⁻¹ + ∑ y : G, r μ₁ y * r μ₂ (y⁻¹ * x) := by
    rw [TauCeti.groupConv_apply]
    simp_rw [show ∀ y : G, μ₁ y * μ₂ (y⁻¹ * x) =
      ((1 - s₁) * (1 - s₂) * ((Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹) +
        (1 - s₁) * (Fintype.card G : ℝ)⁻¹ * r μ₂ (y⁻¹ * x) +
        r μ₁ y * ((1 - s₂) * (Fintype.card G : ℝ)⁻¹)) + r μ₁ y * r μ₂ (y⁻¹ * x) from
      fun y ↦ by dsimp only [r, s₁, s₂]; ring, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hr_sum h₁, hr₂_shift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard.ne']; ring
  have hconv_ge : (1 - s₁ * s₂) * (Fintype.card G : ℝ)⁻¹ ≤ TauCeti.groupConv μ₁ μ₂ x := by
    rw [hexp]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun y _ ↦
      mul_nonneg (hr_nn μ₁ y) (hr_nn μ₂ (y⁻¹ * x))]
  have hmul := mul_le_mul_of_nonneg_left hconv_ge hcard.le
  rw [mul_comm (1 - s₁ * s₂), ← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul] at hmul; linarith

/-- Submultiplicativity of separation distance for convolution powers:
$s(\nu^{\star (m + n)}) \le s(\nu^{\star m})\,s(\nu^{\star n})$. -/
theorem sepDist_groupConvPow_add [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν) (m n : ℕ) :
    sepDist (TauCeti.groupConvPow ν (m + n)) ≤
      sepDist (TauCeti.groupConvPow ν m) * sepDist (TauCeti.groupConvPow ν n) := by
  rw [TauCeti.groupConvPow_add]
  exact sepDist_groupConv_le
    (TauCeti.isProbDist_groupConvPow hν m) (TauCeti.isProbDist_groupConvPow hν n)

/-- Power submultiplicativity of separation distance:
$s(\nu^{\star (k n_0)}) \le s(\nu^{\star n_0})^k$. -/
theorem sepDist_groupConvPow_mul [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν) (k n₀ : ℕ) :
    sepDist (TauCeti.groupConvPow ν (k * n₀)) ≤ sepDist (TauCeti.groupConvPow ν n₀) ^ k := by
  induction k with
  | zero => simpa using (sepDist_mem_Icc (TauCeti.isProbDist_groupConvPow hν 0)).2
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (sepDist_groupConvPow_add hν (k * n₀) n₀).trans
      (mul_le_mul_of_nonneg_right ih (sepDist_mem_Icc (TauCeti.isProbDist_groupConvPow hν n₀)).1)

/-- **Geometric ergodic bound**: if $\nu^{\star n_0}(s) \ge L$ for all $s \in G$, then
$s(\nu^{\star (k n_0)}) \le (1 - |G|\,L)^k$. -/
theorem sepDist_groupConvPow_mul_le_of_lower [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν)
    {n₀ : ℕ} {L : ℝ} (hL : ∀ s : G, L ≤ TauCeti.groupConvPow ν n₀ s) (k : ℕ) :
    sepDist (TauCeti.groupConvPow ν (k * n₀)) ≤ (1 - (Fintype.card G : ℝ) * L) ^ k :=
  (sepDist_groupConvPow_mul hν k n₀).trans (pow_le_pow_left₀
    (sepDist_mem_Icc (TauCeti.isProbDist_groupConvPow hν n₀)).1
    (sepDist_le_iff.mpr fun s ↦ by nlinarith [hL s, Nat.cast_nonneg (α := ℝ) (Fintype.card G)]) k)

/-- Total variation distance to the uniform distribution is nonincreasing under convolution. -/
theorem tvDistVec_groupConv_le {μ ν : G → ℝ} (hν : IsProbDist ν) :
    tvDistVec (TauCeti.groupConv ν μ) (TauCeti.uniformProb G) ≤
      tvDistVec μ (TauCeti.uniformProb G) := by
  rw [tvDistVec_apply, tvDistVec_apply]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ x : G, |TauCeti.groupConv ν μ x - TauCeti.uniformProb G x|
      ≤ ∑ x : G, ∑ y : G, ν y * |μ (y⁻¹ * x) - TauCeti.uniformProb G (y⁻¹ * x)| :=
        Finset.sum_le_sum fun x _ ↦ by
          rw [show TauCeti.groupConv ν μ x - TauCeti.uniformProb G x =
            ∑ y : G, ν y * (μ (y⁻¹ * x) - TauCeti.uniformProb G (y⁻¹ * x)) by
              rw [TauCeti.groupConv_apply]
              simp_rw [mul_sub, Finset.sum_sub_distrib, TauCeti.uniformProb_apply,
                ← Finset.sum_mul, hν.sum_eq_one, one_mul]]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ by
            rw [abs_mul, abs_of_nonneg (hν.nonneg y)])
    _ = ∑ y : G, ν y * ∑ x : G, |μ x - TauCeti.uniformProb G x| := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.mul_sum]; congr 1
        exact Equiv.sum_comp (Equiv.mulLeft y⁻¹) (fun z ↦ |μ z - TauCeti.uniformProb G z|)
    _ = ∑ x : G, |μ x - TauCeti.uniformProb G x| := by rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]

/-- Total variation distance $k \mapsto \|\nu^{\star k} - \pi\|_{\mathrm{TV}}$ is antitone. -/
theorem tvDistVec_groupConvPow_antitone [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν) :
    Antitone (fun k ↦ tvDistVec (TauCeti.groupConvPow ν k) (TauCeti.uniformProb G)) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [TauCeti.groupConvPow_succ]; exact tvDistVec_groupConv_le hν

/-- **Initial-distribution comparison**: starting from any probability distribution $\theta$ is no
further from uniform after $k$ steps than starting deterministically at the identity $1$. -/
theorem tvDistVec_vecMul_groupWalkMatrix_pow_le [DecidableEq G] (ν : G → ℝ) {θ : G → ℝ}
    (hθ : IsProbDist θ) (k : ℕ) :
    tvDistVec (θ ᵥ* groupWalkMatrix ν ^ k) (TauCeti.uniformProb G) ≤
      tvDistVec (TauCeti.groupConvPow ν k) (TauCeti.uniformProb G) := by
  rw [groupWalkMatrix_pow_eq, vecMul_groupWalkMatrix_eq_groupConv]
  have hinv_tv : ∀ f : G → ℝ, tvDistVec (fun x ↦ f x⁻¹) (TauCeti.uniformProb G) =
      tvDistVec f (TauCeti.uniformProb G) := fun f ↦ by
    rw [tvDistVec_apply, tvDistVec_apply]; congr 1
    simpa only [TauCeti.uniformProb_apply, Equiv.inv_apply] using
      Equiv.sum_comp (Equiv.inv G) (fun z ↦ |f z - (Fintype.card G : ℝ)⁻¹|)
  have hconv_inv : (fun x ↦ TauCeti.groupConv (TauCeti.groupConvPow ν k) θ x⁻¹) =
      TauCeti.groupConv (fun y ↦ θ y⁻¹) (fun y ↦ TauCeti.groupConvPow ν k y⁻¹) := by
    ext x; rw [TauCeti.groupConv_eq_sum_mul_inv, TauCeti.groupConv_apply,
      ← Equiv.sum_comp (Equiv.inv G)]
    exact Finset.sum_congr rfl fun y _ ↦ by simp [mul_comm]
  rw [← hinv_tv (TauCeti.groupConv (TauCeti.groupConvPow ν k) θ), hconv_inv,
    ← hinv_tv (TauCeti.groupConvPow ν k)]
  exact tvDistVec_groupConv_le (hθ.comp_equiv (Equiv.inv G))
end GroupWalkMixingBasics

/-! ### 4. Path Poincaré inequality, spectral gap, and eigenvalue bounds -/

section PathPoincare
variable {G : Type*} [Group G] [Fintype G]

lemma walkStepOp_eq_mulVec (ν f : G → ℝ) :
    (fun x ↦ ∑ s : G, ν s * f (s * x)) = groupWalkMatrix ν *ᵥ f := by
  ext x; rw [Matrix.mulVec, dotProduct]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight x)]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [groupWalkMatrix_apply]

lemma unifDirichlet_eq_inner_sub {ν : G → ℝ} (hν : IsProbDist ν) (f : G → ℝ) :
    (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ∑ s : G, ν s * (f (s * x) - f x) ^ 2 =
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, f x * (f x - ∑ s : G, ν s * f (s * x)) := by
  have h1 : ∑ x : G, ∑ s : G, ν s * (f (s * x)) ^ 2 = ∑ x : G, (f x) ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, show ∀ s : G, ∑ x : G, (f (s * x)) ^ 2 = ∑ z : G, (f z) ^ 2 from
      fun s ↦ Equiv.sum_comp (Equiv.mulLeft s) (fun z ↦ (f z) ^ 2), ← Finset.sum_mul,
      hν.sum_eq_one, one_mul]
  have h2 : ∑ x : G, ∑ s : G, ν s * (f x) ^ 2 = ∑ x : G, (f x) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]
  have h3 : ∑ x : G, ∑ s : G, ν s * (f (s * x) * f x) =
      ∑ x : G, f x * ∑ s : G, ν s * f (s * x) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [show ∀ x s : G, ν s * (f (s * x) - f x) ^ 2 =
    (ν s * (f (s * x)) ^ 2 + ν s * (f x) ^ 2) - 2 * (ν s * (f (s * x) * f x)) from
      fun _ _ ↦ by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    h1, h2, h3]
  have hrhs : ∑ x : G, f x * (f x - ∑ s : G, ν s * f (s * x)) =
      (∑ x : G, (f x) ^ 2) - ∑ x : G, f x * ∑ s : G, ν s * f (s * x) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs]; ring

lemma dirichletEnergy_groupWalkKernel_eq [MeasurableSpace G] [MeasurableSingletonClass G]
    {ν : G → ℝ} (hν : IsProbDist ν) (f : G → ℝ) :
    (groupWalkKernel ν hν).dirichletEnergy (uniformOn (Set.univ : Set G)) f =
      (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ∑ s : G, ν s * (f (s * x) - f x) ^ 2 := by
  rw [(invariant_uniformOn_groupWalkKernel ν hν).dirichletEnergy_eq_half_sum_sq_sub, mul_assoc]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.mulRight x), Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [uniformOn_univ_real_singleton_eq, groupWalkKernel_real_singleton]; simp; ring

lemma half_sum_sq_sub_eq_unifL2Sq {f : G → ℝ} (hf : ∑ x : G, f x = 0) :
    (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ *
      ∑ x : G, ∑ y : G, (f y - f x) ^ 2 = (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2 := by
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hexp : ∑ x : G, ∑ y : G, (f y - f x) ^ 2 =
      2 * (Fintype.card G : ℝ) * ∑ x : G, (f x) ^ 2 := by
    simp_rw [show ∀ x y : G, (f y - f x) ^ 2 = (f y) ^ 2 + (f x) ^ 2 - 2 * (f y * f x) from
      fun _ _ ↦ by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, hf, zero_mul,
      Finset.sum_const_zero, mul_zero, sub_zero]
    linarith [(Finset.mul_sum (Finset.univ : Finset G) (fun x ↦ (f x) ^ 2)
      (Fintype.card G : ℝ)).symm]
  rw [hexp]; field_simp [hcard.ne']

lemma stationaryVar_uniformOn_eq_half_sum [MeasurableSpace G] [MeasurableSingletonClass G]
    (f : G → ℝ) :
    Kernel.stationaryVar (uniformOn (Set.univ : Set G)) f =
      (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ *
        ∑ x : G, ∑ y : G, (f y - f x) ^ 2 := by
  rw [Kernel.stationaryVar_eq_half_sum_sq_sub]
  simp_rw [uniformOn_univ_real_singleton_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sqrt_sum_sq_add_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    Real.sqrt (∑ x : ι, (a x + b x) ^ 2) ≤
      Real.sqrt (∑ x : ι, (a x) ^ 2) + Real.sqrt (∑ x : ι, (b x) ^ 2) := by
  have hnn1 : 0 ≤ ∑ x : ι, (a x) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∑ x : ι, (b x) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs : ∑ x : ι, a x * b x ≤ Real.sqrt (∑ x : ι, (a x) ^ 2) * Real.sqrt (∑ x : ι, (b x) ^ 2) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans <| by
      simpa [Real.sqrt_mul hnn1] using Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq univ a b))
  have hsq : ∑ x : ι, (a x + b x) ^ 2 ≤
      (Real.sqrt (∑ x : ι, (a x) ^ 2) + Real.sqrt (∑ x : ι, (b x) ^ 2)) ^ 2 := by
    simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, Real.sq_sqrt hnn1,
      Real.sq_sqrt hnn2]
    linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Lower eigenvalue bound: when $\nu(1) \ge L$, every real eigenvalue of
`groupWalkMatrix ν` is at least $-1 + 2 L$. -/
theorem eigenvalue_ge_neg_one_add_two_mul {ν : G → ℝ} (hν : IsProbDist ν)
    {L : ℝ} (hL1 : L ≤ ν 1) {f : G → ℝ} {lam : ℝ}
    (heig : groupWalkMatrix ν *ᵥ f = lam • f) (hf : f ≠ 0) : -1 + 2 * L ≤ lam := by
  classical
  let w : G → ℝ := fun s ↦ if s = 1 then ν 1 - L else ν s
  have hpos : 0 ≤ ∑ x : G, ∑ s : G, w s * (f (s * x) + f x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun s _ ↦ by
      dsimp [w]; split_ifs with hs
      · exact mul_nonneg (sub_nonneg.mpr hL1) (sq_nonneg _)
      · exact mul_nonneg (hν.nonneg s) (sq_nonneg _)
  have hw_sum : ∑ s : G, w s = 1 - L := by
    have hsplit : ∀ s : G, w s = ν s - (if s = 1 then L else 0) := fun s ↦ by
      by_cases hs : s = 1
      · subst hs; simp [w]
      · simp [w, hs]
    simp_rw [hsplit, Finset.sum_sub_distrib, hν.sum_eq_one, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _)]
  have hsq1 : ∑ x : G, ∑ s : G, w s * (f (s * x)) ^ 2 = (1 - L) * ∑ x : G, (f x) ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, show ∀ s : G, ∑ x : G, (f (s * x)) ^ 2 = ∑ z : G, (f z) ^ 2 from
      fun s ↦ Equiv.sum_comp (Equiv.mulLeft s) (fun z ↦ (f z) ^ 2), ← Finset.sum_mul, hw_sum]
  have hsq2 : ∑ x : G, ∑ s : G, w s * (f x) ^ 2 = (1 - L) * ∑ x : G, (f x) ^ 2 := by
    simp_rw [← Finset.sum_mul, hw_sum, Finset.mul_sum]
  have hPf : (fun x ↦ ∑ s : G, ν s * f (s * x)) = lam • f := by rwa [walkStepOp_eq_mulVec]
  have hcross : ∑ x : G, ∑ s : G, w s * (f (s * x) * f x) = (lam - L) * ∑ x : G, (f x) ^ 2 := by
    have hsplit : ∀ x s : G, w s * (f (s * x) * f x) =
        ν s * (f (s * x) * f x) - (if s = 1 then L * (f x) ^ 2 else 0) := fun x s ↦ by
      by_cases hs : s = 1
      · subst hs; simp [w]; ring
      · simp [w, hs]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
      ← Finset.mul_sum]
    have h1 : ∑ x : G, ∑ s : G, ν s * (f (s * x) * f x) = lam * ∑ x : G, (f x) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx := congrFun hPf x; rw [Pi.smul_apply, smul_eq_mul] at hx
      calc ∑ s : G, ν s * (f (s * x) * f x) = (∑ s : G, ν s * f (s * x)) * f x := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = lam * (f x) ^ 2 := by rw [hx]; ring
    rw [h1]; ring
  simp_rw [show ∀ x s : G, w s * (f (s * x) + f x) ^ 2 =
    w s * (f (s * x)) ^ 2 + w s * (f x) ^ 2 + 2 * (w s * (f (s * x) * f x)) from fun _ _ ↦ by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, hsq1, hsq2, hcross] at hpos
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  have hsum_pos : 0 < ∑ y : G, (f y) ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hx)
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x))
  nlinarith

lemma sum_sq_sub_mul_le_cayleyPow [DecidableEq G] {S : Finset G} (f : G → ℝ) :
    ∀ k : ℕ, ∀ z ∈ cayleyPow S k,
      ∑ x : G, (f (z * x) - f x) ^ 2 ≤
        (k : ℝ) ^ 2 * ∑ s ∈ S, ∑ w : G, (f (s * w) - f w) ^ 2 := by
  let D : G → ℝ := fun z ↦ Real.sqrt (∑ x : G, (f (z * x) - f x) ^ 2)
  let E : ℝ := ∑ s ∈ S, ∑ w : G, (f (s * w) - f w) ^ 2
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD_le : ∀ k : ℕ, ∀ z ∈ cayleyPow S k, D z ≤ (k : ℝ) * Real.sqrt E := fun k ↦ by
    induction k with
    | zero => intro z hz; simp only [cayleyPow_zero, Finset.mem_singleton] at hz; subst hz; simp [D]
    | succ k ih =>
      intro z hz; rcases (mem_cayleyPow_succ_iff S k z).mp hz with ⟨s, hs, y, hy, rfl⟩
      have htri : D (s * y) ≤ D s + D y := by
        have hshift : ∑ x : G, (f (s * (y * x)) - f (y * x)) ^ 2 =
            ∑ w : G, (f (s * w) - f w) ^ 2 :=
          Equiv.sum_comp (Equiv.mulLeft y) (fun w ↦ (f (s * w) - f w) ^ 2)
        have h := sqrt_sum_sq_add_le (fun x ↦ f (s * (y * x)) - f (y * x))
          (fun x ↦ f (y * x) - f x)
        rw [hshift] at h
        simpa only [D, show ∀ x : G, f ((s * y) * x) - f x =
          (f (s * (y * x)) - f (y * x)) + (f (y * x) - f x) from fun _ ↦ by rw [mul_assoc]; ring]
          using h
      have hDs : D s ≤ Real.sqrt E := Real.sqrt_le_sqrt
        (Finset.single_le_sum (f := fun u ↦ ∑ w : G, (f (u * w) - f w) ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hs)
      calc D (s * y) ≤ Real.sqrt E + (k : ℝ) * Real.sqrt E := htri.trans (add_le_add hDs (ih y hy))
        _ = ((k + 1 : ℕ) : ℝ) * Real.sqrt E := by push_cast; ring
  intro k z hz
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hD_le k z hz) 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow, Real.sq_sqrt hE_nn] at hsq

lemma sum_support_sq_le_dirichlet {ν : G → ℝ} (hν : IsProbDist ν)
    {L : ℝ} (hL : 0 < L) (hνL : ∀ s ∈ walkSupport ν, L ≤ ν s) (f : G → ℝ) :
    (Fintype.card G : ℝ)⁻¹ * ∑ s ∈ walkSupport ν, ∑ w : G, (f (s * w) - f w) ^ 2 ≤
      (2 / L) * ((1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ *
        ∑ x : G, ∑ s : G, ν s * (f (s * x) - f x) ^ 2) := by
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : L * ∑ s ∈ walkSupport ν, ∑ x : G, (f (s * x) - f x) ^ 2 ≤
      ∑ s : G, ∑ x : G, ν s * (f (s * x) - f x) ^ 2 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun s hs ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_right (hνL s hs) (sq_nonneg _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hν.nonneg _) (sq_nonneg _))
  conv_rhs => rw [Finset.sum_comm]
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)
  rw [show (2 / L) * ((1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ *
      ∑ s : G, ∑ x : G, ν s * (f (s * x) - f x) ^ 2) =
      L⁻¹ * ((Fintype.card G : ℝ)⁻¹ * ∑ s : G, ∑ x : G, ν s * (f (s * x) - f x) ^ 2) by
    field_simp [hL.ne'], le_inv_mul_iff₀ hL]; linarith

private lemma path_poincare_var_le [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν)
    (huniv : cayleyPow (walkSupport ν) (cayleyDiameter (walkSupport ν)) = Finset.univ)
    {L : ℝ} (hL : 0 < L) (hνL : ∀ s ∈ walkSupport ν, L ≤ ν s) (f : G → ℝ) :
    (L / (cayleyDiameter (walkSupport ν) : ℝ) ^ 2) *
        ((1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ *
          ∑ x : G, ∑ y : G, (f y - f x) ^ 2) ≤
      (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ∑ s : G, ν s * (f (s * x) - f x) ^ 2 := by
  set S := walkSupport ν; set Δ := cayleyDiameter S
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_ne Δ 0 with hΔ0 | hΔ_ne
  · rw [hΔ0, Nat.cast_zero, sq, mul_zero, div_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hcard.le))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (hν.nonneg _) (sq_nonneg _))
  · have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hΔ_ne)
    rw [show ∑ x : G, ∑ y : G, (f y - f x) ^ 2 = ∑ z : G, ∑ x : G, (f (z * x) - f x) ^ 2 from
      (Finset.sum_congr rfl fun x _ ↦
        (Equiv.sum_comp (Equiv.mulRight x) (fun y ↦ (f y - f x) ^ 2)).symm).trans Finset.sum_comm]
    have hbound : ∑ z : G, ∑ x : G, (f (z * x) - f x) ^ 2 ≤
        (Fintype.card G : ℝ) * ((Δ : ℝ) ^ 2 * ∑ s ∈ S, ∑ w : G, (f (s * w) - f w) ^ 2) :=
      (Finset.sum_le_sum fun z _ ↦ sum_sq_sub_mul_le_cayleyPow f Δ z
        (by rw [huniv]; exact Finset.mem_univ z)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    have hstep := mul_le_mul_of_nonneg_left hbound
      (show 0 ≤ (L / (Δ : ℝ) ^ 2) * ((1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹)
        by positivity)
    have hscale := mul_le_mul_of_nonneg_left (sum_support_sq_le_dirichlet hν hL hνL f)
      (show 0 ≤ L / 2 by positivity)
    rw [← mul_assoc]
    refine hstep.trans (le_trans (le_of_eq ?_) (hscale.trans (le_of_eq ?_)))
    · field_simp [hcard.ne', hΔ_pos.ne']; rfl
    · field_simp [hL.ne']

/-- **Path Poincaré inequality**: for any zero-mean observable $f : G \to \mathbb{R}$,
$\frac{L}{\Delta^2}\cdot\frac{1}{|G|}\sum_x f(x)^2 \le \mathcal{E}_\nu(f)$. -/
theorem path_poincare_sum_sq_le [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν)
    (h1 : (1 : G) ∈ walkSupport ν) (hgen : Subgroup.closure (walkSupport ν : Set G) = ⊤)
    {L : ℝ} (hL : 0 < L) (hνL : ∀ s ∈ walkSupport ν, L ≤ ν s)
    {f : G → ℝ} (hf : ∑ x : G, f x = 0) :
    (L / (cayleyDiameter (walkSupport ν) : ℝ) ^ 2) *
        ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, (f x) ^ 2) ≤
      (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ∑ s : G, ν s * (f (s * x) - f x) ^ 2 := by
  simpa only [half_sum_sq_sub_eq_unifL2Sq hf] using
    path_poincare_var_le hν (cayleyPow_cayleyDiameter_eq_univ h1 hgen) hL hνL f

/-- **Spectral-gap lower bound**: $\gamma(P_\nu, \pi) \ge L / \Delta^2$. -/
theorem le_spectralGap_groupWalkKernel [DecidableEq G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {ν : G → ℝ} (hν : IsProbDist ν) (h1 : (1 : G) ∈ walkSupport ν)
    (hgen : Subgroup.closure (walkSupport ν : Set G) = ⊤)
    {L : ℝ} (hL : 0 < L) (hνL : ∀ s ∈ walkSupport ν, L ≤ ν s) :
    L / (cayleyDiameter (walkSupport ν) : ℝ) ^ 2 ≤
      (groupWalkKernel ν hν).spectralGap (uniformOn (Set.univ : Set G)) := by
  classical
  have hinv := invariant_uniformOn_groupWalkKernel ν hν
  by_cases hex : ∃ f : G → ℝ, 0 < Kernel.stationaryVar (uniformOn (Set.univ : Set G)) f
  · rw [hinv.le_spectralGap_iff_isPoincareConstant hex, Kernel.isPoincareConstant_iff]
    intro f; rw [stationaryVar_uniformOn_eq_half_sum, dirichletEnergy_groupWalkKernel_eq]
    exact path_poincare_var_le hν (cayleyPow_cayleyDiameter_eq_univ h1 hgen) hL hνL f
  · rw [Kernel.spectralGap_def, ite_eq_right hex]
    have hcard1 : Fintype.card G = 1 := by
      by_contra hne
      obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card
        (lt_of_le_of_ne Fintype.card_pos (Ne.symm hne))
      let fx : G → ℝ := Pi.single (M := fun _ : G ↦ ℝ) x (1 : ℝ)
      have hpos : 0 < Kernel.stationaryVar (uniformOn (Set.univ : Set G)) fx := by
        rw [stationaryVar_uniformOn_eq_half_sum]
        have hterm : 0 < (fx y - fx x) ^ 2 := by simp [fx, Pi.single_eq_of_ne hxy.symm]
        have hle := (Finset.single_le_sum (f := fun b ↦ (fx b - fx x) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ y)).trans
          (Finset.single_le_sum (f := fun a ↦ ∑ b : G, (fx b - fx a) ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x))
        exact mul_pos (by have : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
                          positivity) (lt_of_lt_of_le hterm hle)
      exact hex ⟨fx, hpos⟩
    have hΔ0 : cayleyDiameter (walkSupport ν) = 0 := Nat.eq_zero_of_le_zero <|
      Nat.sInf_le (s := {k : ℕ | cayleyPow (walkSupport ν) k = Finset.univ}) <|
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          (by rw [cayleyPow_zero, Finset.card_singleton, Finset.card_univ, hcard1])
    rw [hΔ0]; norm_num

/-- Every non-constant real eigenvector of `groupWalkMatrix ν` has eigenvalue at most
$1 - L / \Delta^2$ whenever $(\mathrm{supp}\,\nu)^\Delta = G$. -/
theorem eigenvalue_le_one_sub_div_sq_diameter_of_cayleyPow_eq_univ [DecidableEq G] {ν : G → ℝ}
    (hν : IsProbDist ν)
    (huniv : cayleyPow (walkSupport ν) (cayleyDiameter (walkSupport ν)) = Finset.univ)
    {L : ℝ} (hL : 0 < L) (hνL : ∀ s ∈ walkSupport ν, L ≤ ν s)
    {f : G → ℝ} {lam : ℝ} (heig : groupWalkMatrix ν *ᵥ f = lam • f)
    (hnc : ∃ x y : G, f x ≠ f y) : lam ≤ 1 - L / (cayleyDiameter (walkSupport ν) : ℝ) ^ 2 := by
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  set m : ℝ := (Fintype.card G : ℝ)⁻¹ * ∑ x : G, f x
  set g : G → ℝ := fun x ↦ f x - m
  have hg_sum : ∑ x : G, g x = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m]
    field_simp [hcard.ne']; ring
  have hPf : (fun x ↦ ∑ s : G, ν s * f (s * x)) = lam • f := by rwa [walkStepOp_eq_mulVec]
  have hPg : ∀ x : G, ∑ s : G, ν s * g (s * x) = lam * g x := fun x ↦ by
    have hlm : lam * m = m := by
      have hsum_eq : ∑ z : G, ∑ s : G, ν s * f (s * z) = ∑ z : G, f z := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, show ∀ s : G, ∑ z : G, f (s * z) = ∑ z : G, f z from
          fun s ↦ Equiv.sum_comp (Equiv.mulLeft s) f, ← Finset.sum_mul, hν.sum_eq_one, one_mul]
      have h2 : ∑ z : G, ∑ s : G, ν s * f (s * z) = lam * ∑ z : G, f z := by
        simp_rw [congrFun hPf, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [hsum_eq] at h2; dsimp [m]; rw [mul_left_comm, ← h2]
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hν.sum_eq_one, one_mul]
    rw [congrFun hPf x, Pi.smul_apply, smul_eq_mul]; linarith
  have hg_pos : 0 < (Fintype.card G : ℝ)⁻¹ * ∑ x : G, (g x) ^ 2 := by
    obtain ⟨x, y, hxy⟩ := hnc
    have hne : g x ≠ 0 ∨ g y ≠ 0 := by
      by_contra h; push Not at h; exact hxy (by dsimp only [g] at h; linarith)
    refine mul_pos (inv_pos.mpr hcard) (hne.elim
      (fun hx ↦ lt_of_lt_of_le (sq_pos_of_ne_zero hx)
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x)))
      (fun hy ↦ lt_of_lt_of_le (sq_pos_of_ne_zero hy)
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ y))))
  have hdir : (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ *
      ∑ x : G, ∑ s : G, ν s * (g (s * x) - g x) ^ 2 =
      (1 - lam) * ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, (g x) ^ 2) := by
    rw [unifDirichlet_eq_inner_sub hν g]
    simp_rw [show ∀ x : G, g x * (g x - ∑ s : G, ν s * g (s * x)) = (1 - lam) * (g x) ^ 2 from
      fun x ↦ by rw [hPg x]; ring, ← Finset.mul_sum]; ring
  have hpoinc : (L / (cayleyDiameter (walkSupport ν) : ℝ) ^ 2) *
      ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, (g x) ^ 2) ≤
      (1 / 2 : ℝ) * (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ∑ s : G, ν s * (g (s * x) - g x) ^ 2 := by
    simpa only [half_sum_sq_sub_eq_unifL2Sq hg_sum] using path_poincare_var_le hν huniv hL hνL g
  rw [hdir] at hpoinc
  linarith [le_of_mul_le_mul_right hpoinc hg_pos]

/-- Every non-constant real eigenvector of `groupWalkMatrix ν` has eigenvalue at most
$1 - L / \Delta^2$. -/
theorem eigenvalue_le_one_sub_div_sq_diameter [DecidableEq G] {ν : G → ℝ} (hν : IsProbDist ν)
    (h1 : (1 : G) ∈ walkSupport ν) (hgen : Subgroup.closure (walkSupport ν : Set G) = ⊤)
    {L : ℝ} (hL : 0 < L) (hνL : ∀ s ∈ walkSupport ν, L ≤ ν s)
    {f : G → ℝ} {lam : ℝ} (heig : groupWalkMatrix ν *ᵥ f = lam • f)
    (hnc : ∃ x y : G, f x ≠ f y) : lam ≤ 1 - L / (cayleyDiameter (walkSupport ν) : ℝ) ^ 2 :=
  eigenvalue_le_one_sub_div_sq_diameter_of_cayleyPow_eq_univ hν
    (cayleyPow_cayleyDiameter_eq_univ h1 hgen) hL hνL heig hnc

end PathPoincare

/-! ### 5. Non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness on `Multiplicative (ZMod 2)`: the uniform walk is ergodic while the
point-mass walk at `1` is not ergodic. -/
theorem witness_zmod2_ergodic_and_nonergodic :
    IsErgodicWalk (TauCeti.uniformProb (Multiplicative (ZMod 2))) ∧
      ¬ IsErgodicWalk (Pi.single (M := fun _ : Multiplicative (ZMod 2) ↦ ℝ) 1 (1 : ℝ)) := by
  refine ⟨⟨1, Nat.one_pos, fun s ↦ by
      rw [TauCeti.groupConvPow_one, TauCeti.uniformProb_apply]; positivity⟩,
    fun h ↦ ?_⟩
  rcases h with ⟨n₀, -, hpos⟩
  have hpow : ∀ k : ℕ, TauCeti.groupConvPow
      (Pi.single (M := fun _ : Multiplicative (ZMod 2) ↦ ℝ) 1 (1 : ℝ)) k =
      Pi.single (M := fun _ : Multiplicative (ZMod 2) ↦ ℝ) 1 (1 : ℝ) := fun k ↦ by
    induction k with
    | zero => exact TauCeti.groupConvPow_zero _
    | succ k ih => rw [TauCeti.groupConvPow_succ, ih, TauCeti.pi_single_one_groupConv]
  have h0 := hpos (Multiplicative.ofAdd (1 : ZMod 2))
  rw [hpow n₀, Pi.single_eq_of_ne (by decide)] at h0; exact lt_irrefl 0 h0

/-- Non-vacuity witness on `Multiplicative (ZMod 3)`: the uniform walk is ergodic with diameter
$1$. -/
theorem witness_zmod3_ergodic_and_diameter :
    IsErgodicWalk (TauCeti.uniformProb (Multiplicative (ZMod 3))) ∧
      cayleyDiameter (walkSupport (TauCeti.uniformProb (Multiplicative (ZMod 3)))) = 1 := by
  have hsupp : walkSupport (TauCeti.uniformProb (Multiplicative (ZMod 3))) = Finset.univ := by
    ext x; rw [mem_walkSupport_iff, TauCeti.uniformProb_apply]
    exact ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ by positivity⟩
  refine ⟨⟨1, Nat.one_pos, fun s ↦ by
      rw [TauCeti.groupConvPow_one, TauCeti.uniformProb_apply]; positivity⟩, ?_⟩
  rw [hsupp]
  refine le_antisymm (Nat.sInf_le (s := {k | cayleyPow Finset.univ k = Finset.univ})
    (by change cayleyPow Finset.univ 1 = Finset.univ; rw [cayleyPow_one])) ?_
  by_contra hlt
  have h0 : cayleyDiameter (Finset.univ : Finset (Multiplicative (ZMod 3))) = 0 := by omega
  have huniv : cayleyPow (Finset.univ : Finset (Multiplicative (ZMod 3))) 0 = Finset.univ :=
    h0 ▸ cayleyPow_cayleyDiameter_eq_univ (Finset.mem_univ 1) (by simp)
  have hcard := congrArg Finset.card huniv; simp at hcard

end Witnesses

end ProbabilityTheory
