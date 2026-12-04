/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Optimization.FirstOrder.ExpConcaveHedge
public import PaperLib.Optimization.FirstOrder.MirrorDescent.BregmanMirrorConvergence
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Entropic Mirror Descent, Multiplicative Weights (Hedge), and Nemirovski Mirror-Prox

Canonical theory for entropic mirror descent on the $\ell^1$ probability simplex, closed-form
multiplicative-weights (Hedge / exponentiated gradient) regret bounds, and Nemirovski's
Bregman Mirror-Prox algorithm for Lipschitz monotone operators and convex–concave saddle-point
problems.

## Main declarations

- **$\ell^1$ simplex, negative entropy, and Pinsker $1$-strong convexity**:
  `Optimization.MirrorDescent.simplexL1`, `Optimization.MirrorDescent.simplexL1_def`,
  `Optimization.MirrorDescent.mem_simplexL1_iff`, `Optimization.MirrorDescent.simplexL1Int`,
  `Optimization.MirrorDescent.simplexL1Int_def`, `Optimization.MirrorDescent.mem_simplexL1Int_iff`,
  `Optimization.MirrorDescent.simplexL1Int_subset_simplexL1`,
  `Optimization.MirrorDescent.coord_le_one_of_mem_simplexL1`,
  `Optimization.MirrorDescent.convex_simplexL1`, `Optimization.MirrorDescent.isClosed_simplexL1`,
  `Optimization.MirrorDescent.isCompact_simplexL1`,
  `Optimization.MirrorDescent.simplexL1Barycenter`,
  `Optimization.MirrorDescent.simplexL1Barycenter_def`,
  `Optimization.MirrorDescent.simplexL1Barycenter_apply`,
  `Optimization.MirrorDescent.simplexL1Barycenter_mem_simplexL1Int`,
  `Optimization.MirrorDescent.simplexL1Barycenter_mem_simplexL1`,
  `Optimization.MirrorDescent.mem_simplexL1_iff_mem_stdSimplex`,
  `Optimization.MirrorDescent.mem_simplexL1_iff_mem_probSimplex`,
  `Optimization.MirrorDescent.simplexNegEntropy`,
  `Optimization.MirrorDescent.simplexNegEntropy_def`,
  `Optimization.MirrorDescent.simplexNegEntropy_eq_negEntropy`,
  `Optimization.MirrorDescent.simplexNegEntropy_le_zero`,
  `Optimization.MirrorDescent.neg_log_card_le_simplexNegEntropy`,
  `Optimization.MirrorDescent.continuous_simplexNegEntropy`,
  `Optimization.MirrorDescent.hasFDerivAt_simplexNegEntropy_of_mem_simplexL1Int`,
  `Optimization.MirrorDescent.fderiv_simplexNegEntropy_apply`,
  `Optimization.MirrorDescent.bregmanDivergence_simplexNegEntropy_eq_discreteKLDiv`,
  `Optimization.MirrorDescent.discreteKLDiv_ge_half_l1_norm_sq`,
  `Optimization.MirrorDescent.simplexNegEntropy_one_strongConvex_l1`.
- **Multiplicative weights / Hedge / exponentiated gradient**: `Optimization.MirrorDescent.dualL1`,
  `Optimization.MirrorDescent.dualL1_def`, `Optimization.MirrorDescent.dualL1_apply`,
  `Optimization.MirrorDescent.norm_dualL1_le`, `Optimization.MirrorDescent.norm_dualL1_eq_ciSup`,
  `Optimization.MirrorDescent.multiplicativeWeightsStep`,
  `Optimization.MirrorDescent.multiplicativeWeightsStep_def`,
  `Optimization.MirrorDescent.multiplicativeWeightsStep_apply`,
  `Optimization.MirrorDescent.multiplicativeWeightsStep_mem_simplexL1`,
  `Optimization.MirrorDescent.multiplicativeWeightsStep_mem_simplexL1Int`,
  `Optimization.MirrorDescent.hedgeWeights_succ_eq_multiplicativeWeightsStep`,
  `Optimization.MirrorDescent.isProxMirrorStep_multiplicativeWeightsStep`,
  `Optimization.MirrorDescent.multiplicativeWeights_simplex_regret_of_step`,
  `Optimization.MirrorDescent.multiplicativeWeights_simplex_regret`,
  `Optimization.MirrorDescent.multiplicativeWeights_bestExpert_regret`,
  `Optimization.MirrorDescent.multiplicativeWeights_convex_avg_rate`.
- **Nemirovski's Bregman Mirror-Prox**: `Optimization.MirrorDescent.IsMirrorProxStep`,
  `Optimization.MirrorDescent.isMirrorProxStep_def`,
  `Optimization.MirrorDescent.isMirrorProxStep_iff`,
  `Optimization.MirrorDescent.mirrorProx_oneStep_bregman_dissip`,
  `Optimization.MirrorDescent.mirrorProx_oneStep_bregman`,
  `Optimization.MirrorDescent.mirrorProx_oneStep_bregman_of_le_div`,
  `Optimization.MirrorDescent.mirrorProx_ergodic_dualGap_invT`,
  `Optimization.MirrorDescent.mirrorProx_ergodic_viGap_invT`,
  `Optimization.MirrorDescent.mirrorProx_ergodic_viGap_optStep_invT`,
  `Optimization.MirrorDescent.saddlePairDual`, `Optimization.MirrorDescent.saddlePairDual_def`,
  `Optimization.MirrorDescent.saddlePairDual_apply`,
  `Optimization.MirrorDescent.mirrorProx_saddle_gap_invT`.
- **Witnesses**: `Optimization.MirrorDescent.exists_simplexNegEntropy_strongConvex_witness`,
  `Optimization.MirrorDescent.exists_multiplicativeWeights_nontrivial_witness`,
  `Optimization.MirrorDescent.exists_mirrorProx_skew_witness`.
-/

public section

open Filter MeasureTheory InformationTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Optimization.MirrorDescent

/-! ### $\ell^1$ Probability Simplex, Negative Entropy, and Pinsker $1$-Strong Convexity -/

section SimplexEntropy

variable (ι : Type*) [Fintype ι]

/-- The standard probability simplex in the $\ell^1$-normed space `PiLp 1 (fun _ : ι ↦ ℝ)`. -/
def simplexL1 : Set (PiLp 1 (fun _ : ι ↦ ℝ)) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- Definitional unfolding of `simplexL1`. -/
theorem simplexL1_def :
    simplexL1 ι = {p : PiLp 1 (fun _ : ι ↦ ℝ) | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} := by
  rw [simplexL1]

/-- Membership characterization for `simplexL1`. -/
@[simp, grind =]
theorem mem_simplexL1_iff {p : PiLp 1 (fun _ : ι ↦ ℝ)} :
    p ∈ simplexL1 ι ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 := by rw [simplexL1_def]; rfl

/-- The relative interior of `simplexL1 ι` (strictly positive probability distributions). -/
def simplexL1Int : Set (PiLp 1 (fun _ : ι ↦ ℝ)) := {p ∈ simplexL1 ι | ∀ i, 0 < p i}

/-- Definitional unfolding of `simplexL1Int`. -/
theorem simplexL1Int_def : simplexL1Int ι = {p ∈ simplexL1 ι | ∀ i, 0 < p i} := by rw [simplexL1Int]

/-- Membership characterization for `simplexL1Int`. -/
@[simp, grind =]
theorem mem_simplexL1Int_iff {p : PiLp 1 (fun _ : ι ↦ ℝ)} :
    p ∈ simplexL1Int ι ↔ p ∈ simplexL1 ι ∧ ∀ i, 0 < p i := by rw [simplexL1Int_def]; rfl

/-- `simplexL1Int ι` is contained in `simplexL1 ι`. -/
theorem simplexL1Int_subset_simplexL1 : simplexL1Int ι ⊆ simplexL1 ι :=
  fun _ hp ↦ (mem_simplexL1Int_iff ι).mp hp |>.1

/-- Every coordinate of `p ∈ simplexL1 ι` is at most `1`. -/
theorem coord_le_one_of_mem_simplexL1 {p : PiLp 1 (fun _ : ι ↦ ℝ)}
    (hp : p ∈ simplexL1 ι) (i : ι) : p i ≤ 1 := by
  have hp' := (mem_simplexL1_iff ι).mp hp
  linarith [Finset.single_le_sum (f := fun j ↦ p j) (fun j _ ↦ hp'.1 j) (Finset.mem_univ i),
    hp'.2]

/-- Convexity of `simplexL1 ι`. -/
theorem convex_simplexL1 : Convex ℝ (simplexL1 ι) := by
  intro p hp q hq a b ha hb hab
  rw [mem_simplexL1_iff] at hp hq ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

/-- Closedness of `simplexL1 ι` in `PiLp 1 (fun _ : ι ↦ ℝ)`. -/
theorem isClosed_simplexL1 : IsClosed (simplexL1 ι) := by
  have heq : simplexL1 ι =
      (⋂ i : ι, {p : PiLp 1 (fun _ : ι ↦ ℝ) | 0 ≤ p i}) ∩
        {p : PiLp 1 (fun _ : ι ↦ ℝ) | ∑ i, p i = 1} := by
    ext p; simp [mem_simplexL1_iff]
  rw [heq]
  exact (isClosed_iInter fun i ↦
    isClosed_le continuous_const
      (PiLp.proj 1 (fun _ : ι ↦ ℝ) i : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] ℝ).continuous).inter
      (isClosed_eq (by fun_prop) continuous_const)

/-- Compactness of `simplexL1 ι` in `PiLp 1 (fun _ : ι ↦ ℝ)`. -/
theorem isCompact_simplexL1 : IsCompact (simplexL1 ι) := by
  refine (isCompact_closedBall (0 : PiLp 1 (fun _ : ι ↦ ℝ)) 1).of_isClosed_subset
    (isClosed_simplexL1 ι) fun p hp ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L1]
  have hp' := (mem_simplexL1_iff ι).mp hp
  have hsum : ∑ i : ι, ‖p i‖ = 1 :=
    (Finset.sum_congr rfl fun i _ ↦ Real.norm_of_nonneg (hp'.1 i)).trans hp'.2
  exact hsum.le

/-- Uniform barycenter `(1 / |ι|, …, 1 / |ι|)` of `simplexL1 ι`. -/
noncomputable def simplexL1Barycenter : PiLp 1 (fun _ : ι ↦ ℝ) :=
  WithLp.toLp 1 (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹)

/-- Definitional unfolding of `simplexL1Barycenter`. -/
theorem simplexL1Barycenter_def :
    simplexL1Barycenter ι = WithLp.toLp 1 (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) := by
  rw [simplexL1Barycenter]

/-- Coordinate evaluation of `simplexL1Barycenter`. -/
@[simp, grind =]
theorem simplexL1Barycenter_apply (i : ι) :
    simplexL1Barycenter ι i = (Fintype.card ι : ℝ)⁻¹ := by simp [simplexL1Barycenter_def]

/-- For nonempty finite `ι`, `simplexL1Barycenter ι` lies in `simplexL1Int ι`. -/
theorem simplexL1Barycenter_mem_simplexL1Int [Nonempty ι] :
    simplexL1Barycenter ι ∈ simplexL1Int ι := by
  rw [mem_simplexL1Int_iff, mem_simplexL1_iff]
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : 0 < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr hcard
  refine ⟨⟨fun _ ↦ hinv.le, ?_⟩, fun _ ↦ hinv⟩
  simp [hcard.ne']

/-- For nonempty finite `ι`, `simplexL1Barycenter ι` lies in `simplexL1 ι`. -/
theorem simplexL1Barycenter_mem_simplexL1 [Nonempty ι] :
    simplexL1Barycenter ι ∈ simplexL1 ι :=
  simplexL1Int_subset_simplexL1 ι (simplexL1Barycenter_mem_simplexL1Int ι)

/-- Bridge between `simplexL1 ι` and Mathlib's `Convexity.StdSimplex ℝ ι`. -/
theorem mem_simplexL1_iff_mem_stdSimplex {p : PiLp 1 (fun _ : ι ↦ ℝ)} :
    p ∈ simplexL1 ι ↔ (WithLp.equiv 1 (ι → ℝ) p) ∈
      Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights, mem_simplexL1_iff]
  simp [Set.mem_inter_iff, Set.mem_iInter]

/-- Bridge between `simplexL1 ι` and `Convex.probSimplex ι` in `EuclideanSpace ℝ ι`. -/
theorem mem_simplexL1_iff_mem_probSimplex {p : PiLp 1 (fun _ : ι ↦ ℝ)} :
    p ∈ simplexL1 ι ↔
      WithLp.toLp 2 (WithLp.equiv 1 (ι → ℝ) p) ∈ Convex.probSimplex ι := by
  rw [mem_simplexL1_iff, Convex.mem_probSimplex_iff]; rfl

variable {ι}

/-- Negative Shannon entropy `p ↦ ∑ i, p i * Real.log (p i)` on `PiLp 1 (fun _ : ι ↦ ℝ)`. -/
noncomputable def simplexNegEntropy (p : PiLp 1 (fun _ : ι ↦ ℝ)) : ℝ := ∑ i, p i * Real.log (p i)

/-- Definitional unfolding of `simplexNegEntropy`. -/
theorem simplexNegEntropy_def (p : PiLp 1 (fun _ : ι ↦ ℝ)) :
    simplexNegEntropy p = ∑ i, p i * Real.log (p i) := by rw [simplexNegEntropy]

/-- Bridge between `simplexNegEntropy` and `Convex.negEntropy`. -/
theorem simplexNegEntropy_eq_negEntropy (p : PiLp 1 (fun _ : ι ↦ ℝ)) :
    simplexNegEntropy p = Convex.negEntropy (WithLp.toLp 2 (WithLp.equiv 1 (ι → ℝ) p)) := by
  rw [simplexNegEntropy_def, Convex.negEntropy_def]; rfl

/-- `simplexNegEntropy` is nonpositive on `simplexL1 ι`. -/
theorem simplexNegEntropy_le_zero {p : PiLp 1 (fun _ : ι ↦ ℝ)} (hp : p ∈ simplexL1 ι) :
    simplexNegEntropy p ≤ 0 := by
  rw [simplexNegEntropy_eq_negEntropy]
  exact Convex.negEntropy_le_zero ((mem_simplexL1_iff_mem_probSimplex ι).mp hp)

/-- For nonempty `ι`, `simplexNegEntropy p ≥ -Real.log (Fintype.card ι : ℝ)` on `simplexL1 ι`. -/
theorem neg_log_card_le_simplexNegEntropy [Nonempty ι] {p : PiLp 1 (fun _ : ι ↦ ℝ)}
    (hp : p ∈ simplexL1 ι) :
    -Real.log (Fintype.card ι : ℝ) ≤ simplexNegEntropy p := by
  rw [simplexNegEntropy_eq_negEntropy]
  exact Convex.neg_log_card_le_negEntropy ((mem_simplexL1_iff_mem_probSimplex ι).mp hp)

/-- Continuity of `simplexNegEntropy` on `PiLp 1 (fun _ : ι ↦ ℝ)`. -/
theorem continuous_simplexNegEntropy : Continuous (simplexNegEntropy (ι := ι)) := by
  rw [show (simplexNegEntropy (ι := ι)) = fun p ↦ ∑ i ∈ Finset.univ, p i * Real.log (p i) from
    funext simplexNegEntropy_def]
  exact continuous_finsetSum _ fun i _ ↦
    Real.continuous_mul_log.comp
      (PiLp.proj 1 (fun _ : ι ↦ ℝ) i : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] ℝ).continuous

/-- Continuous linear functional on `PiLp 1 (fun _ : ι ↦ ℝ)` pairing with `ℓ : ι → ℝ`. -/
noncomputable def dualL1 (ℓ : ι → ℝ) : StrongDual ℝ (PiLp 1 (fun _ : ι ↦ ℝ)) :=
  ∑ i : ι, ℓ i • PiLp.proj 1 (fun _ : ι ↦ ℝ) i

/-- Definitional unfolding of `dualL1`. -/
theorem dualL1_def (ℓ : ι → ℝ) :
    dualL1 ℓ = ∑ i : ι, ℓ i • PiLp.proj 1 (fun _ : ι ↦ ℝ) i := by rw [dualL1]

/-- Pointwise evaluation of `dualL1 ℓ`. -/
@[simp, grind =]
theorem dualL1_apply (ℓ : ι → ℝ) (u : PiLp 1 (fun _ : ι ↦ ℝ)) :
    dualL1 ℓ u = ∑ i : ι, ℓ i * u i := by simp [dualL1_def, sum_apply, smul_eq_mul]

/-- Dual $\ell^\infty$ operator-norm bound: if `0 ≤ G` and `∀ i, |ℓ i| ≤ G`, then
`‖dualL1 ℓ‖ ≤ G`. -/
theorem norm_dualL1_le {ℓ : ι → ℝ} {G : ℝ} (hG : 0 ≤ G) (hℓ : ∀ i, |ℓ i| ≤ G) :
    ‖dualL1 ℓ‖ ≤ G := by
  refine ContinuousLinearMap.opNorm_le_bound (dualL1 ℓ) hG fun u ↦ ?_
  rw [dualL1_apply, Real.norm_eq_abs, PiLp.norm_eq_of_L1]
  calc
    |∑ i : ι, ℓ i * u i| ≤ ∑ i : ι, |ℓ i * u i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |ℓ i| * |u i| := Finset.sum_congr rfl fun i _ ↦ abs_mul (ℓ i) (u i)
    _ ≤ ∑ i : ι, G * |u i| :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hℓ i) (abs_nonneg (u i))
    _ = G * ∑ i : ι, ‖u i‖ := by
      rw [← Finset.mul_sum]; simp only [Real.norm_eq_abs]

/-- Exact $\ell^\infty$ dual norm formula `‖dualL1 ℓ‖ = ⨆ i, |ℓ i|` for nonempty `ι`. -/
theorem norm_dualL1_eq_ciSup [Nonempty ι] (ℓ : ι → ℝ) :
    ‖dualL1 ℓ‖ = ⨆ i : ι, |ℓ i| := by
  classical
  refine le_antisymm ?_ (ciSup_le fun i ↦ ?_)
  · refine norm_dualL1_le ?_ (fun i ↦ le_ciSup (f := fun j : ι ↦ |ℓ j|)
      (Finite.bddAbove_range _) i)
    exact le_ciSup_of_le (f := fun j : ι ↦ |ℓ j|) (Finite.bddAbove_range _)
      (Classical.arbitrary ι) (abs_nonneg _)
  · let e : PiLp 1 (fun _ : ι ↦ ℝ) := WithLp.toLp 1 (Pi.single i (1 : ℝ))
    have he_norm : ‖e‖ = 1 := by
      rw [PiLp.norm_eq_of_L1, Finset.sum_eq_single i
        (fun x _ hx ↦ by simp [e, hx]) (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp [e]
    have he_val : ‖dualL1 ℓ e‖ = |ℓ i| := by
      rw [dualL1_apply, Real.norm_eq_abs]
      simp [e, Pi.single_apply]
    calc
      |ℓ i| = ‖dualL1 ℓ e‖ := he_val.symm
      _ ≤ ‖dualL1 ℓ‖ * ‖e‖ := ContinuousLinearMap.le_opNorm (dualL1 ℓ) e
      _ = ‖dualL1 ℓ‖ := by rw [he_norm, mul_one]

/-- Fréchet derivative of `simplexNegEntropy` at any interior simplex point `p ∈ simplexL1Int ι`. -/
theorem hasFDerivAt_simplexNegEntropy_of_mem_simplexL1Int {p : PiLp 1 (fun _ : ι ↦ ℝ)}
    (hp : p ∈ simplexL1Int ι) :
    HasFDerivAt simplexNegEntropy (dualL1 (fun i ↦ Real.log (p i) + 1)) p := by
  have hp_pos := ((mem_simplexL1Int_iff ι).mp hp).2
  have hterm : ∀ i : ι,
      HasFDerivAt (fun x : PiLp 1 (fun _ : ι ↦ ℝ) ↦ x i * Real.log (x i))
        ((Real.log (p i) + 1) •
          (PiLp.proj 1 (fun _ : ι ↦ ℝ) i : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] ℝ)) p :=
    fun i ↦ ((Real.hasDerivAt_mul_log (hp_pos i).ne').comp_hasFDerivAt p
      (PiLp.proj 1 (fun _ : ι ↦ ℝ) i :
        PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] ℝ).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [← dualL1_def] at hsum
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall simplexNegEntropy_def)

/-- Evaluation of `fderiv ℝ simplexNegEntropy p` at `p ∈ simplexL1Int ι`. -/
theorem fderiv_simplexNegEntropy_apply {p : PiLp 1 (fun _ : ι ↦ ℝ)}
    (hp : p ∈ simplexL1Int ι) (v : PiLp 1 (fun _ : ι ↦ ℝ)) :
    fderiv ℝ simplexNegEntropy p v = ∑ i, (Real.log (p i) + 1) * v i := by
  rw [(hasFDerivAt_simplexNegEntropy_of_mem_simplexL1Int hp).fderiv, dualL1_apply]

/-- For `u ∈ simplexL1 ι` and `p ∈ simplexL1Int ι`, the Bregman divergence of
`simplexNegEntropy` equals the discrete Kullback–Leibler divergence
`InformationTheory.discreteKLDiv u p`. -/
theorem bregmanDivergence_simplexNegEntropy_eq_discreteKLDiv
    {u p : PiLp 1 (fun _ : ι ↦ ℝ)} (hu : u ∈ simplexL1 ι) (hp : p ∈ simplexL1Int ι) :
    bregmanDivergence simplexNegEntropy u p = InformationTheory.discreteKLDiv u p := by
  have hu' := (mem_simplexL1_iff ι).mp hu
  have hp' := (mem_simplexL1Int_iff ι).mp hp
  have hp_sum := ((mem_simplexL1_iff ι).mp hp'.1).2
  rw [bregmanDivergence_def, fderiv_simplexNegEntropy_apply hp, simplexNegEntropy_def,
    simplexNegEntropy_def, InformationTheory.discreteKLDiv_eq_sum]
  have hterm : ∀ i : ι,
      u i * Real.log (u i) - p i * Real.log (p i) - (Real.log (p i) + 1) * (u i - p i) =
        u i * Real.log (u i / p i) - (u i - p i) := by
    intro i
    by_cases hui : u i = 0
    · simp [hui]
      ring
    · rw [Real.log_div hui (hp'.2 i).ne']
      ring
  calc
    (∑ i : ι, u i * Real.log (u i)) - (∑ i : ι, p i * Real.log (p i)) -
        ∑ i : ι, (Real.log (p i) + 1) * (u i - p i)
        = ∑ i : ι, (u i * Real.log (u i) - p i * Real.log (p i) -
            (Real.log (p i) + 1) * (u i - p i)) := by
          simp only [← Finset.sum_sub_distrib]
    _ = ∑ i : ι, (u i * Real.log (u i / p i) - (u i - p i)) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (∑ i : ι, u i * Real.log (u i / p i)) - (∑ i : ι, u i - ∑ i : ι, p i) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    _ = ∑ i : ι, u i * Real.log (u i / p i) := by
          rw [hu'.2, hp_sum, sub_self, sub_zero]

private lemma discreteKLDiv_pos_support_bound {α : Type*} [Fintype α]
    [mα : MeasurableSpace α] [hmsc : MeasurableSingletonClass α]
    {u v : α → ℝ} (hu_nn : ∀ x, 0 ≤ u x) (hv_pos : ∀ x, 0 < v x)
    (hu_sum : ∑ x, u x = 1) (hv_sum : ∑ x, v x = 1) :
    (1 / 2 : ℝ) * (∑ x, |u x - v x|) ^ 2 ≤ ∑ x, u x * Real.log (u x / v x) := by
  classical
  let μ : Measure α := Measure.sum fun x : α ↦ ENNReal.ofReal (u x) • Measure.dirac x
  let ν : Measure α := Measure.sum fun x : α ↦ ENNReal.ofReal (v x) • Measure.dirac x
  have hμ_apply : ∀ s : Set α, MeasurableSet s →
      μ s = ENNReal.ofReal (∑ x : α, if x ∈ s then u x else 0) := by
    intro s hs
    rw [Measure.sum_apply _ hs, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ by split_ifs <;> [exact hu_nn x; exact le_rfl])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    split_ifs with hx <;> simp [hx]
  have hν_apply : ∀ s : Set α, MeasurableSet s →
      ν s = ENNReal.ofReal (∑ x : α, if x ∈ s then v x else 0) := by
    intro s hs
    rw [Measure.sum_apply _ hs, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ by
        split_ifs <;> [exact (hv_pos x).le; exact le_rfl])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    split_ifs with hx <;> simp [hx]
  have hμ_univ : μ Set.univ = 1 := by rw [hμ_apply Set.univ MeasurableSet.univ]; simp [hu_sum]
  have hν_univ : ν Set.univ = 1 := by rw [hν_apply Set.univ MeasurableSet.univ]; simp [hv_sum]
  have hprobμ : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hprobν : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hfinμ : IsFiniteMeasure μ := ⟨by simp [hμ_univ]⟩
  have hfinν : IsFiniteMeasure ν := ⟨by simp [hν_univ]⟩
  have hμ_single : ∀ x : α, μ {x} = ENNReal.ofReal (u x) := fun x ↦ by
    rw [hμ_apply {x} MeasurableSet.of_discrete]; simp
  have hν_single : ∀ x : α, ν {x} = ENNReal.ofReal (v x) := fun x ↦ by
    rw [hν_apply {x} MeasurableSet.of_discrete]; simp
  have hν_ne : ∀ x : α, ν {x} ≠ 0 := fun x ↦ by
    rw [hν_single x]; exact (ENNReal.ofReal_pos.mpr (hv_pos x)).ne'
  have hkl := @TauCeti.klDiv_eq_ofReal_sum_log_singleton α _ mα hmsc μ ν hfinμ hfinν hν_ne
  have hkl_eq : klDiv μ ν = ENNReal.ofReal (∑ x : α, u x * Real.log (u x / v x)) := by
    rw [hkl]
    congr 1
    have hμ_real : ∀ x : α, μ.real {x} = u x := fun x ↦ by
      rw [Measure.real, hμ_single x, ENNReal.toReal_ofReal (hu_nn x)]
    have hν_real : ∀ x : α, ν.real {x} = v x := fun x ↦ by
      rw [Measure.real, hν_single x, ENNReal.toReal_ofReal (hv_pos x).le]
    simp only [hμ_real, hν_real, probReal_univ, add_sub_cancel_right]
  let A : Set α := {x : α | v x ≤ u x}
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hetv_ge : ENNReal.ofReal (∑ x : α, |u x - v x|) ≤ etvDist μ ν := by
    have htwo := @MeasureTheory.etvDist_eq_two_mul_iSup_sub α mα μ ν hfinμ
      (hμ_univ.trans hν_univ.symm)
    have hiSup : μ A - ν A ≤ ⨆ (B : Set α) (_ : MeasurableSet B), μ B - ν B :=
      le_iSup₂_of_le A hA le_rfl
    have hmul : 2 * (μ A - ν A) ≤ etvDist μ ν := by
      rw [htwo]
      exact mul_le_mul_of_nonneg_left hiSup (by norm_num)
    have hdiff : μ A - ν A = ENNReal.ofReal (∑ x : α, if v x ≤ u x then u x - v x else 0) := by
      rw [hμ_apply A hA, hν_apply A hA, ← ENNReal.ofReal_sub _
        (Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact (hv_pos x).le; exact le_rfl])]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [A, Set.mem_ofPred_eq]
      split_ifs <;> ring
    have h2 : (2 : ℝ≥0∞) * (μ A - ν A) = ENNReal.ofReal (∑ x : α, |u x - v x|) := by
      rw [hdiff, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), Finset.mul_sum]
      congr 1
      have hsum_eq :
          (∑ x : α, 2 * (if v x ≤ u x then u x - v x else 0)) =
            (∑ x : α, |u x - v x|) + (∑ x : α, u x - ∑ x : α, v x) := by
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs with hvu
        · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
          ring
        · have huv : u x < v x := lt_of_not_ge hvu
          rw [abs_of_neg (sub_neg.mpr huv)]
          ring
      rw [hsum_eq, hu_sum, hv_sum, sub_self, add_zero]
    rwa [h2] at hmul
  have hpinsk := @TauCeti.etvDist_sq_le_two_mul_klDiv α mα μ ν hprobμ hprobν
  have hsq : ENNReal.ofReal ((∑ x : α, |u x - v x|) ^ 2) ≤
      ENNReal.ofReal (2 * ∑ x : α, u x * Real.log (u x / v x)) := by
    calc
      ENNReal.ofReal ((∑ x : α, |u x - v x|) ^ 2)
          = ENNReal.ofReal (∑ x : α, |u x - v x|) ^ 2 := by
            rw [ENNReal.ofReal_pow (Finset.sum_nonneg fun x _ ↦ abs_nonneg _)]
      _ ≤ etvDist μ ν ^ 2 := pow_le_pow_left' hetv_ge 2
      _ ≤ 2 * klDiv μ ν := hpinsk
      _ = ENNReal.ofReal (2 * ∑ x : α, u x * Real.log (u x / v x)) := by
            rw [hkl_eq, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hkl_nn : 0 ≤ ∑ x : α, u x * Real.log (u x / v x) := by
    have := @InformationTheory.discreteKLDiv_nonneg α _ u v hu_nn
      (fun x ↦ (hv_pos x).le) hu_sum hv_sum (fun x hx ↦ absurd hx (hv_pos x).ne')
    rwa [InformationTheory.discreteKLDiv_eq_sum] at this
  have hreal : (∑ x : α, |u x - v x|) ^ 2 ≤ 2 * ∑ x : α, u x * Real.log (u x / v x) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hkl_nn)).mp hsq
  linarith

private lemma sum_subtype_pos_eq (q : ι → ℝ)
    [DecidablePred (fun i : ι ↦ 0 < q i)]
    (f : ι → ℝ) (hf : ∀ i : ι, ¬ (0 < q i) → f i = 0) :
    (∑ x : {i : ι // 0 < q i}, f x.1) = ∑ i : ι, f i := by
  rw [(Finset.sum_subtype (Finset.univ.filter (fun i : ι ↦ 0 < q i))
    (fun _ ↦ by simp) f).symm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rfl
  · exact (hf i hi).symm

/-- **Pinsker's inequality in $\ell^1$**: for `p, q ∈ simplexL1 ι` with `supp(p) ⊆ supp(q)`,
`(1 / 2) * ‖p - q‖ ^ 2 ≤ InformationTheory.discreteKLDiv p q`. -/
theorem discreteKLDiv_ge_half_l1_norm_sq {p q : PiLp 1 (fun _ : ι ↦ ℝ)}
    (hp : p ∈ simplexL1 ι) (hq : q ∈ simplexL1 ι) (hsupp : ∀ i, q i = 0 → p i = 0) :
    (1 / 2 : ℝ) * ‖p - q‖ ^ 2 ≤ InformationTheory.discreteKLDiv p q := by
  classical
  have hp' := (mem_simplexL1_iff ι).mp hp
  have hq' := (mem_simplexL1_iff ι).mp hq
  have hp_zero : ∀ i : ι, ¬ (0 < q i) → p i = 0 := fun i hi ↦
    hsupp i (le_antisymm (not_lt.mp hi) (hq'.1 i))
  have hq_zero : ∀ i : ι, ¬ (0 < q i) → q i = 0 := fun i hi ↦
    le_antisymm (not_lt.mp hi) (hq'.1 i)
  have hp_sum : ∑ x : {i : ι // 0 < q i}, p x.1 = 1 :=
    (sum_subtype_pos_eq (fun i ↦ q i) (fun i ↦ p i) hp_zero).trans hp'.2
  have hq_sum : ∑ x : {i : ι // 0 < q i}, q x.1 = 1 :=
    (sum_subtype_pos_eq (fun i ↦ q i) (fun i ↦ q i) hq_zero).trans hq'.2
  have hnorm_eq : ‖p - q‖ = ∑ x : {i : ι // 0 < q i}, |p x.1 - q x.1| := by
    rw [PiLp.norm_eq_of_L1]
    have hsub := sum_subtype_pos_eq (fun i ↦ q i) (fun i ↦ |p i - q i|)
      (fun i hi ↦ by simp [hp_zero i hi, hq_zero i hi])
    exact (hsub.trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [PiLp.sub_apply, Real.norm_eq_abs])).symm
  have hkl_eq : InformationTheory.discreteKLDiv p q =
      ∑ x : {i : ι // 0 < q i}, p x.1 * Real.log (p x.1 / q x.1) := by
    rw [InformationTheory.discreteKLDiv_eq_sum]
    exact (sum_subtype_pos_eq (fun i ↦ q i) (fun i ↦ p i * Real.log (p i / q i))
      (fun i hi ↦ by simp [hp_zero i hi])).symm
  have hbound := @discreteKLDiv_pos_support_bound {i : ι // 0 < q i} (Subtype.fintype _)
    (⊤ : MeasurableSpace {i : ι // 0 < q i})
    (@MeasurableSingletonClass.mk {i : ι // 0 < q i} (⊤ : MeasurableSpace _) (fun _ ↦ trivial))
    (fun x ↦ p x.1) (fun x ↦ q x.1) (fun x ↦ hp'.1 x.1) (fun x ↦ x.2) hp_sum hq_sum
  rwa [← hnorm_eq, ← hkl_eq] at hbound

/-- **Pinsker's theorem as $1$-strong convexity**: `simplexNegEntropy` is $1$-strongly convex
on `simplexL1 ι` with respect to the $\ell^1$ norm on `PiLp 1 (fun _ : ι ↦ ℝ)`. -/
theorem simplexNegEntropy_one_strongConvex_l1 :
    StrongConvexOn (simplexL1 ι) 1 (simplexNegEntropy (ι := ι)) := by
  refine ⟨convex_simplexL1 ι, fun p hp q hq a b ha hb hab ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  set m : PiLp 1 (fun _ : ι ↦ ℝ) := a • p + b • q
  have hm : m ∈ simplexL1 ι := convex_simplexL1 ι hp hq ha hb hab
  have hp' := (mem_simplexL1_iff ι).mp hp
  have hq' := (mem_simplexL1_iff ι).mp hq
  have hm_supp_p : ∀ i, m i = 0 → p i = 0 := fun i hmi ↦ by
    have hsum : a * p i + b * q i = 0 := by simpa [m] using hmi
    have hap : a * p i = 0 := by nlinarith [mul_nonneg ha (hp'.1 i), mul_nonneg hb (hq'.1 i)]
    exact (mul_eq_zero.mp hap).resolve_left ha_pos.ne'
  have hm_supp_q : ∀ i, m i = 0 → q i = 0 := fun i hmi ↦ by
    have hsum : a * p i + b * q i = 0 := by simpa [m] using hmi
    have hbq : b * q i = 0 := by nlinarith [mul_nonneg ha (hp'.1 i), mul_nonneg hb (hq'.1 i)]
    exact (mul_eq_zero.mp hbq).resolve_left hb_pos.ne'
  have hKL_p := discreteKLDiv_ge_half_l1_norm_sq hp hm hm_supp_p
  have hKL_q := discreteKLDiv_ge_half_l1_norm_sq hq hm hm_supp_q
  have hkl_id :
      a * InformationTheory.discreteKLDiv p m + b * InformationTheory.discreteKLDiv q m =
        a * simplexNegEntropy p + b * simplexNegEntropy q - simplexNegEntropy m := by
    rw [InformationTheory.discreteKLDiv_eq_sum, InformationTheory.discreteKLDiv_eq_sum,
      simplexNegEntropy_def, simplexNegEntropy_def, simplexNegEntropy_def,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hmi : m i = 0
    · simp [hmi, hm_supp_p i hmi, hm_supp_q i hmi]
    · have hpi_term : p i * Real.log (p i / m i) = p i * Real.log (p i) - p i * Real.log (m i) := by
        by_cases hpi : p i = 0
        · simp [hpi]
        · rw [Real.log_div hpi hmi]
          ring
      have hqi_term : q i * Real.log (q i / m i) = q i * Real.log (q i) - q i * Real.log (m i) := by
        by_cases hqi : q i = 0
        · simp [hqi]
        · rw [Real.log_div hqi hmi]
          ring
      have hmi_eq : a * p i + b * q i = m i := by simp [m]
      rw [hpi_term, hqi_term]
      linear_combination -Real.log (m i) * hmi_eq
  have hpm : p - m = b • (p - q) := by
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, m]
    linear_combination -p i * hab
  have hqm : q - m = (-a) • (p - q) := by
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, m]
    linear_combination -q i * hab
  have hnorm_pm : ‖p - m‖ = b * ‖p - q‖ := by rw [hpm, norm_smul, Real.norm_of_nonneg hb]
  have hnorm_qm : ‖q - m‖ = a * ‖p - q‖ := by
    rw [hqm, norm_smul, norm_neg, Real.norm_of_nonneg ha]
  have hquad :
      a * ((1 / 2 : ℝ) * ‖p - m‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖q - m‖ ^ 2) =
        (1 / 2 : ℝ) * a * b * ‖p - q‖ ^ 2 := by
    rw [hnorm_pm, hnorm_qm]
    linear_combination (1 / 2 : ℝ) * a * b * ‖p - q‖ ^ 2 * hab
  have hcomb :
      (1 / 2 : ℝ) * a * b * ‖p - q‖ ^ 2 ≤
        a * simplexNegEntropy p + b * simplexNegEntropy q - simplexNegEntropy m := by
    linarith [mul_le_mul_of_nonneg_left hKL_p ha, mul_le_mul_of_nonneg_left hKL_q hb]
  simp only [smul_eq_mul]
  linarith

end SimplexEntropy

/-! ### Multiplicative Weights / Hedge / Exponentiated Gradient on the Simplex -/

section MultiplicativeWeights

variable {ι : Type*} [Fintype ι]

/-- Closed-form multiplicative-weights (exponentiated gradient / Hedge) update on
`PiLp 1 (fun _ : ι ↦ ℝ)` from current weights `p`, learning rate `η`, and loss vector `ℓ`. -/
noncomputable def multiplicativeWeightsStep (p : PiLp 1 (fun _ : ι ↦ ℝ)) (η : ℝ)
    (ℓ : ι → ℝ) : PiLp 1 (fun _ : ι ↦ ℝ) :=
  WithLp.toLp 1 fun i ↦
    (p i * Real.exp (-η * ℓ i)) / ∑ j : ι, p j * Real.exp (-η * ℓ j)

/-- Definitional unfolding of `multiplicativeWeightsStep`. -/
theorem multiplicativeWeightsStep_def (p : PiLp 1 (fun _ : ι ↦ ℝ)) (η : ℝ) (ℓ : ι → ℝ) :
    multiplicativeWeightsStep p η ℓ =
      WithLp.toLp 1 fun i ↦
        (p i * Real.exp (-η * ℓ i)) / ∑ j : ι, p j * Real.exp (-η * ℓ j) := by
  rw [multiplicativeWeightsStep]

/-- Coordinate evaluation of `multiplicativeWeightsStep`. -/
@[simp, grind =]
theorem multiplicativeWeightsStep_apply (p : PiLp 1 (fun _ : ι ↦ ℝ)) (η : ℝ) (ℓ : ι → ℝ)
    (i : ι) :
    multiplicativeWeightsStep p η ℓ i =
      (p i * Real.exp (-η * ℓ i)) / ∑ j : ι, p j * Real.exp (-η * ℓ j) := by
  simp [multiplicativeWeightsStep_def]

/-- `multiplicativeWeightsStep` preserves membership in `simplexL1 ι` for every
`p ∈ simplexL1 ι`. -/
theorem multiplicativeWeightsStep_mem_simplexL1 {p : PiLp 1 (fun _ : ι ↦ ℝ)}
    (hp : p ∈ simplexL1 ι) (η : ℝ) (ℓ : ι → ℝ) :
    multiplicativeWeightsStep p η ℓ ∈ simplexL1 ι := by
  have hp' := (mem_simplexL1_iff ι).mp hp
  have hex_pos : ∃ i₀ : ι, 0 < p i₀ := by
    by_contra hno
    push Not at hno
    have hzero : ∑ i : ι, p i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hno i) (hp'.1 i)
    linarith [hp'.2]
  obtain ⟨i₀, hi₀⟩ := hex_pos
  have hden : 0 < ∑ j : ι, p j * Real.exp (-η * ℓ j) :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (hp'.1 j) (Real.exp_pos _).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (Real.exp_pos _)⟩
  rw [mem_simplexL1_iff]
  refine ⟨fun i ↦ div_nonneg (mul_nonneg (hp'.1 i) (Real.exp_pos _).le) hden.le, ?_⟩
  simp only [multiplicativeWeightsStep_apply, ← Finset.sum_div]
  exact div_self hden.ne'

/-- `multiplicativeWeightsStep` maps `simplexL1Int ι` into `simplexL1Int ι`. -/
theorem multiplicativeWeightsStep_mem_simplexL1Int [Nonempty ι] {p : PiLp 1 (fun _ : ι ↦ ℝ)}
    (hp : p ∈ simplexL1Int ι) (η : ℝ) (ℓ : ι → ℝ) :
    multiplicativeWeightsStep p η ℓ ∈ simplexL1Int ι := by
  have hp' := (mem_simplexL1Int_iff ι).mp hp
  have hden : 0 < ∑ j : ι, p j * Real.exp (-η * ℓ j) :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hp'.2 j) (Real.exp_pos _)) Finset.univ_nonempty
  rw [mem_simplexL1Int_iff]
  exact ⟨multiplicativeWeightsStep_mem_simplexL1 hp'.1 η ℓ,
    fun i ↦ div_pos (mul_pos (hp'.2 i) (Real.exp_pos _)) hden⟩

/-- Exact equivalence between `Optimization.hedgeWeights` and `multiplicativeWeightsStep`. -/
theorem hedgeWeights_succ_eq_multiplicativeWeightsStep (loss : ℕ → ι → ℝ) (η : ℝ) (t : ℕ) :
    WithLp.toLp 1 (Optimization.hedgeWeights loss η (t + 1)) =
      multiplicativeWeightsStep (WithLp.toLp 1 (Optimization.hedgeWeights loss η t))
        η (loss t) := by
  ext i
  simp [Optimization.hedgeWeights_succ, multiplicativeWeightsStep_apply]

/-- **Closed-form entropic mirror step characterization**: for `p ∈ simplexL1Int ι`,
`multiplicativeWeightsStep p η ℓ` is a Bregman proximal mirror-descent step on `simplexL1 ι`
with potential `simplexNegEntropy` and dual vector `dualL1 ℓ`. -/
theorem isProxMirrorStep_multiplicativeWeightsStep [Nonempty ι]
    {p : PiLp 1 (fun _ : ι ↦ ℝ)} (hp : p ∈ simplexL1Int ι) (η : ℝ) (ℓ : ι → ℝ) :
    IsProxMirrorStep (simplexL1 ι) simplexNegEntropy η p (dualL1 ℓ)
      (multiplicativeWeightsStep p η ℓ) := by
  have hp' := (mem_simplexL1Int_iff ι).mp hp
  set q : PiLp 1 (fun _ : ι ↦ ℝ) := multiplicativeWeightsStep p η ℓ
  have hq : q ∈ simplexL1Int ι := multiplicativeWeightsStep_mem_simplexL1Int hp η ℓ
  have hq' := (mem_simplexL1Int_iff ι).mp hq
  set Z : ℝ := ∑ j : ι, p j * Real.exp (-η * ℓ j)
  have hZ : 0 < Z :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hp'.2 j) (Real.exp_pos _)) Finset.univ_nonempty
  have hobj_eq : ∀ u ∈ simplexL1 ι,
      η * dualL1 ℓ u + bregmanDivergence simplexNegEntropy u p =
        InformationTheory.discreteKLDiv u q - Real.log Z := by
    intro u hu
    have hu' := (mem_simplexL1_iff ι).mp hu
    rw [bregmanDivergence_simplexNegEntropy_eq_discreteKLDiv hu hp, dualL1_apply,
      InformationTheory.discreteKLDiv_eq_sum, InformationTheory.discreteKLDiv_eq_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    have hcoord : ∀ i : ι,
        η * (ℓ i * u i) + u i * Real.log (u i / p i) =
          u i * Real.log (u i / q i) - u i * Real.log Z := by
      intro i
      by_cases hui : u i = 0
      · simp [hui]
      · have hqi_eq : q i = p i * Real.exp (-η * ℓ i) / Z := rfl
        have hlog_q : Real.log (q i) = Real.log (p i) - η * ℓ i - Real.log Z := by
          rw [hqi_eq, Real.log_div (mul_pos (hp'.2 i) (Real.exp_pos _)).ne' hZ.ne',
            Real.log_mul (hp'.2 i).ne' (Real.exp_pos _).ne', Real.log_exp]
          ring
        rw [Real.log_div hui (hp'.2 i).ne', Real.log_div hui (hq'.2 i).ne', hlog_q]
        ring
    calc
      ∑ i : ι, (η * (ℓ i * u i) + u i * Real.log (u i / p i))
          = ∑ i : ι, (u i * Real.log (u i / q i) - u i * Real.log Z) :=
            Finset.sum_congr rfl fun i _ ↦ hcoord i
      _ = (∑ i : ι, u i * Real.log (u i / q i)) - (∑ i : ι, u i) * Real.log Z := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = (∑ i : ι, u i * Real.log (u i / q i)) - Real.log Z := by
            rw [hu'.2, one_mul]
  rw [isProxMirrorStep_iff]
  refine ⟨hq'.1, fun u hu ↦ ?_⟩
  change η * dualL1 ℓ q + bregmanDivergence simplexNegEntropy q p ≤
    η * dualL1 ℓ u + bregmanDivergence simplexNegEntropy u p
  rw [hobj_eq q hq'.1, hobj_eq u hu, InformationTheory.discreteKLDiv_self]
  have hu' := (mem_simplexL1_iff ι).mp hu
  have hq_mem := (mem_simplexL1_iff ι).mp hq'.1
  have hKL_nn : 0 ≤ InformationTheory.discreteKLDiv u q :=
    InformationTheory.discreteKLDiv_nonneg hu'.1 hq_mem.1 hu'.2 hq_mem.2
      (fun i hqi ↦ absurd hqi (hq'.2 i).ne')
  linarith

private lemma bregmanDivergence_simplexNegEntropy_barycenter_le [Nonempty ι]
    {z : PiLp 1 (fun _ : ι ↦ ℝ)} (hz : z ∈ simplexL1 ι) :
    bregmanDivergence simplexNegEntropy z (simplexL1Barycenter ι) ≤
      Real.log (Fintype.card ι : ℝ) := by
  have hz' := (mem_simplexL1_iff ι).mp hz
  have hbary_int := simplexL1Barycenter_mem_simplexL1Int ι
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [bregmanDivergence_def, fderiv_simplexNegEntropy_apply hbary_int, simplexNegEntropy_def]
  have hbary_ent : simplexNegEntropy (simplexL1Barycenter ι) = -Real.log (Fintype.card ι : ℝ) := by
    rw [simplexNegEntropy_def]
    simp only [simplexL1Barycenter_apply, Real.log_inv, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hcard.ne']
  have hgrad_zero :
      ∑ i : ι, (Real.log (simplexL1Barycenter ι i) + 1) * (z - simplexL1Barycenter ι) i = 0 := by
    have hsum_sub : ∑ i : ι, (z - simplexL1Barycenter ι) i = 0 := by
      simp only [PiLp.sub_apply, simplexL1Barycenter_apply, Finset.sum_sub_distrib, hz'.2,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne', sub_self]
    simp only [simplexL1Barycenter_apply, ← Finset.mul_sum, hsum_sub, mul_zero]
  rw [hbary_ent, hgrad_zero]
  have hle0 := simplexNegEntropy_le_zero hz
  rw [simplexNegEntropy_def] at hle0
  linarith

/-- **Multiplicative weights / Hedge static regret bound for arbitrary learning rate `η > 0`**:
for any comparator `z ∈ simplexL1 ι` and `ℓ^∞` loss bound `∀ t < T, ∀ i, |loss t i| ≤ G`,
`∑ t < T, (∑ i, hedgeWeights loss η t i * loss t i - ∑ i, z i * loss t i) ≤
  Real.log (Fintype.card ι : ℝ) / η + η * T * G ^ 2 / 2`. -/
theorem multiplicativeWeights_simplex_regret_of_step [Nonempty ι]
    (loss : ℕ → ι → ℝ) {η G : ℝ} (hη : 0 < η) (T : ℕ)
    {z : PiLp 1 (fun _ : ι ↦ ℝ)} (hz : z ∈ simplexL1 ι)
    (hloss : ∀ t < T, ∀ i, |loss t i| ≤ G) :
    ∑ t ∈ Finset.range T,
        (∑ i : ι, Optimization.hedgeWeights loss η t i * loss t i - ∑ i : ι, z i * loss t i) ≤
      Real.log (Fintype.card ι : ℝ) / η + η * (T : ℝ) * G ^ 2 / 2 := by
  let x : ℕ → PiLp 1 (fun _ : ι ↦ ℝ) := fun t ↦ WithLp.toLp 1 (Optimization.hedgeWeights loss η t)
  let g : ℕ → StrongDual ℝ (PiLp 1 (fun _ : ι ↦ ℝ)) := fun t ↦ dualL1 (loss t)
  have hx_int : ∀ t : ℕ, x t ∈ simplexL1Int ι := fun t ↦ by
    rw [mem_simplexL1Int_iff, mem_simplexL1_iff]
    exact ⟨⟨fun i ↦ Optimization.hedgeWeights_nonneg loss η t i,
      Optimization.sum_hedgeWeights loss η t⟩,
      fun i ↦ Optimization.hedgeWeights_pos loss η t i⟩
  have hx_mem : ∀ t ≤ T, x t ∈ simplexL1 ι := fun t _ ↦
    simplexL1Int_subset_simplexL1 ι (hx_int t)
  have hdiff : ∀ t ≤ T, DifferentiableAt ℝ simplexNegEntropy (x t) := fun t _ ↦
    (hasFDerivAt_simplexNegEntropy_of_mem_simplexL1Int (hx_int t)).differentiableAt
  have hstep : ∀ t < T, IsProxMirrorStep (simplexL1 ι) simplexNegEntropy η (x t) (g t) (x (t +
    1)) :=
    fun t _ ↦ by
      have heq : x (t + 1) = multiplicativeWeightsStep (x t) η (loss t) :=
        hedgeWeights_succ_eq_multiplicativeWeightsStep loss η t
      rw [heq]
      exact isProxMirrorStep_multiplicativeWeightsStep (hx_int t) η (loss t)
  have hsub : ∀ t < T, g t (x t) - g t z ≤ g t (x t - z) := fun t _ ↦ by
    rw [map_sub]
  have hgnorm : ∀ t < T, ‖g t‖ ≤ G := fun t ht ↦
    norm_dualL1_le (le_trans (abs_nonneg _) (hloss t ht (Classical.arbitrary ι))) (hloss t ht)
  have hreg := onlineMirrorDescent_regret_le T (simplexNegEntropy_one_strongConvex_l1 (ι := ι))
    zero_lt_one hη hz hx_mem hdiff hstep hsub hgnorm
  have hx0 : x 0 = simplexL1Barycenter ι := by
    ext i
    simp [x, Optimization.hedgeWeights_zero, simplexL1Barycenter_apply]
  have hD_le : bregmanDivergence simplexNegEntropy z (x 0) ≤ Real.log (Fintype.card ι : ℝ) := by
    rw [hx0]
    exact bregmanDivergence_simplexNegEntropy_barycenter_le hz
  have hdiv_le : bregmanDivergence simplexNegEntropy z (x 0) / η ≤
      Real.log (Fintype.card ι : ℝ) / η :=
    div_le_div_of_nonneg_right hD_le hη.le
  have hlhs :
      ∑ t ∈ Finset.range T,
          (∑ i : ι, Optimization.hedgeWeights loss η t i * loss t i - ∑ i : ι, z i * loss t i) =
        ∑ t ∈ Finset.range T, (g t (x t) - g t z) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [g, x, dualL1_apply, mul_comm]
  rw [hlhs]
  linarith

/-- **Multiplicative weights / Hedge optimal $O(\sqrt{T \log n} \cdot G_\infty)$ simplex regret**:
with tuned learning rate `η = Real.sqrt (2 * Real.log (Fintype.card ι : ℝ) / (T * G ^ 2))`,
for every `z ∈ simplexL1 ι` and `0 ≤ G` with `∀ t < T, ∀ i, |loss t i| ≤ G`,
`∑ t < T, (∑ i, hedgeWeights loss η t i * loss t i - ∑ i, z i * loss t i) ≤
  Real.sqrt (2 * T * Real.log (Fintype.card ι : ℝ)) * G`. -/
theorem multiplicativeWeights_simplex_regret [Nonempty ι]
    (loss : ℕ → ι → ℝ) {G : ℝ} (hG : 0 ≤ G) (T : ℕ)
    {z : PiLp 1 (fun _ : ι ↦ ℝ)} (hz : z ∈ simplexL1 ι)
    (hloss : ∀ t < T, ∀ i, |loss t i| ≤ G) :
    let η : ℝ := Real.sqrt (2 * Real.log (Fintype.card ι : ℝ) / ((T : ℝ) * G ^ 2))
    ∑ t ∈ Finset.range T,
        (∑ i : ι, Optimization.hedgeWeights loss η t i * loss t i - ∑ i : ι, z i * loss t i) ≤
      Real.sqrt (2 * (T : ℝ) * Real.log (Fintype.card ι : ℝ)) * G := by
  intro η
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rcases hG.eq_or_lt with rfl | hG_pos
  · have hzero : ∀ t < T, ∀ i : ι, loss t i = 0 := fun t ht i ↦
      abs_nonpos_iff.mp (hloss t ht i)
    have hsum0 :
        ∑ t ∈ Finset.range T,
            (∑ i : ι, Optimization.hedgeWeights loss η t i * loss t i - ∑ i : ι, z i * loss t i) =
          0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have htT := Finset.mem_range.mp ht
      simp [hzero t htT]
    simp [hsum0]
  rcases Nat.lt_trichotomy (Fintype.card ι) 1 with hlt1 | hcard1 | hgt1
  · exfalso
    have hpos : 0 < Fintype.card ι := Fintype.card_pos
    omega
  · have hlog0 : Real.log (Fintype.card ι : ℝ) = 0 := by simp [hcard1]
    rw [hlog0, mul_zero, Real.sqrt_zero, zero_mul]
    obtain ⟨d, hd⟩ := Fintype.card_eq_one_iff.mp hcard1
    have hz' := (mem_simplexL1_iff ι).mp hz
    have hsum0 :
        ∑ t ∈ Finset.range T,
            (∑ i : ι, Optimization.hedgeWeights loss η t i * loss t i - ∑ i : ι, z i * loss t i) =
          0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hw : ∑ i : ι, Optimization.hedgeWeights loss η t i = 1 :=
        Optimization.sum_hedgeWeights loss η t
      have hw_d : Optimization.hedgeWeights loss η t d = 1 := by
        simpa [Finset.sum_eq_single d (fun i _ hi ↦ absurd (hd i) hi)
          (fun h ↦ absurd (Finset.mem_univ d) h)] using hw
      have hz_d : z d = 1 := by
        simpa [Finset.sum_eq_single d (fun i _ hi ↦ absurd (hd i) hi)
          (fun h ↦ absurd (Finset.mem_univ d) h)] using hz'.2
      have hs1 : ∑ i : ι, Optimization.hedgeWeights loss η t i * loss t i = loss t d := by
        rw [Finset.sum_eq_single d (fun i _ hi ↦ absurd (hd i) hi)
          (fun h ↦ absurd (Finset.mem_univ d) h), hw_d, one_mul]
      have hs2 : ∑ i : ι, z i * loss t i = loss t d := by
        rw [Finset.sum_eq_single d (fun i _ hi ↦ absurd (hd i) hi)
          (fun h ↦ absurd (Finset.mem_univ d) h), hz_d, one_mul]
      rw [hs1, hs2, sub_self]
    exact hsum0.le
  · have hR : 0 < Real.log (Fintype.card ι : ℝ) := by
      refine Real.log_pos ?_
      exact_mod_cast hgt1
    have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
    have hreg := multiplicativeWeights_simplex_regret_of_step loss hη T hz hloss
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hbal :
        Real.log (Fintype.card ι : ℝ) / η + η * (T : ℝ) * G ^ 2 / 2 =
          Real.sqrt (2 * (T : ℝ) * Real.log (Fintype.card ι : ℝ)) * G := by
      set R : ℝ := Real.log (Fintype.card ι : ℝ)
      have hsq :
          (R / η + η * (T : ℝ) * G ^ 2 / 2) ^ 2 =
            (Real.sqrt (2 * (T : ℝ) * R) * G) ^ 2 := by
        have hη_sq : η ^ 2 = 2 * R / ((T : ℝ) * G ^ 2) := Real.sq_sqrt (by positivity)
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h1 :
            (R / η + η * (T : ℝ) * G ^ 2 / 2) ^ 2 =
              R ^ 2 / η ^ 2 + R * (T : ℝ) * G ^ 2 +
                η ^ 2 * (T : ℝ) ^ 2 * G ^ 4 / 4 := by
          field_simp [hη.ne']
          ring
        rw [h1, hη_sq]
        field_simp [hR.ne', hT_pos.ne', hG_pos.ne']
        ring
      have hlhs_nn : 0 ≤ R / η + η * (T : ℝ) * G ^ 2 / 2 := by positivity
      have hrhs_nn : 0 ≤ Real.sqrt (2 * (T : ℝ) * R) * G := by positivity
      nlinarith
    linarith

/-- Best-expert regret corollary of `multiplicativeWeights_simplex_regret`: for any single expert
`iStar : ι`, Hedge incurs cumulative regret at most
`Real.sqrt (2 * T * Real.log (Fintype.card ι : ℝ)) * G`. -/
theorem multiplicativeWeights_bestExpert_regret (loss : ℕ → ι → ℝ) {G : ℝ} (hG : 0 ≤ G)
    (T : ℕ) (iStar : ι) (hloss : ∀ t < T, ∀ i, |loss t i| ≤ G) :
    let η : ℝ := Real.sqrt (2 * Real.log (Fintype.card ι : ℝ) / ((T : ℝ) * G ^ 2))
    ∑ t ∈ Finset.range T,
        (∑ i : ι, Optimization.hedgeWeights loss η t i * loss t i - loss t iStar) ≤
      Real.sqrt (2 * (T : ℝ) * Real.log (Fintype.card ι : ℝ)) * G := by
  classical
  let z : PiLp 1 (fun _ : ι ↦ ℝ) := WithLp.toLp 1 (Pi.single iStar (1 : ℝ))
  have hz : z ∈ simplexL1 ι := by
    rw [mem_simplexL1_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i = iStar <;> simp [z, hi]
    · simp [z]
  have hreg := @multiplicativeWeights_simplex_regret ι _ ⟨iStar⟩ loss G hG T z hz hloss
  have hz_eval : ∀ t : ℕ, ∑ i : ι, z i * loss t i = loss t iStar := fun t ↦ by
    simp [z, Pi.single_apply]
  simpa only [hz_eval] using hreg

/-- **Deterministic convex optimization on `simplexL1 ι` via exponentiated gradient**:
for convex `f` on `simplexL1 ι`, `1 ≤ T`, `xStar ∈ simplexL1 ι`, `0 < R` with
`D_h(xStar, x 0) ≤ R`, and dual subgradients `g t = dualL1 (ℓ t)` bounded by `|ℓ t i| ≤ G`
(`0 < G`), the ergodic average achieves `f (ergodicAvg x T) - f xStar ≤ G * √(2 R / T)`. -/
theorem multiplicativeWeights_convex_avg_rate [Nonempty ι]
    {f : PiLp 1 (fun _ : ι ↦ ℝ) → ℝ} {R G : ℝ} {x : ℕ → PiLp 1 (fun _ : ι ↦ ℝ)}
    {ℓ : ℕ → ι → ℝ} {xStar : PiLp 1 (fun _ : ι ↦ ℝ)} {T : ℕ}
    (hf : ConvexOn ℝ (simplexL1 ι) f) (hR : 0 < R) (hG : 0 < G) (hT : 1 ≤ T)
    (hxStar : xStar ∈ simplexL1 ι)
    (hD_le : bregmanDivergence simplexNegEntropy xStar (x 0) ≤ R)
    (hx_int : ∀ t ≤ T, x t ∈ simplexL1Int ι)
    (hx_step : ∀ t < T,
      x (t + 1) = multiplicativeWeightsStep (x t)
        (Real.sqrt (2 * R / ((T : ℝ) * G ^ 2))) (ℓ t))
    (hsub : ∀ t < T, f (x t) - f xStar ≤ dualL1 (ℓ t) (x t - xStar))
    (hℓ_bound : ∀ t < T, ∀ i, |ℓ t i| ≤ G) :
    f (Optimization.ergodicAvg x T) - f xStar ≤ G * Real.sqrt (2 * R / (T : ℝ)) := by
  set η : ℝ := Real.sqrt (2 * R / ((T : ℝ) * G ^ 2))
  have hstep : ∀ t < T,
      IsProxMirrorStep (simplexL1 ι) simplexNegEntropy η (x t) (dualL1 (ℓ t)) (x (t + 1)) :=
    fun t ht ↦ by
      rw [hx_step t ht]
      exact isProxMirrorStep_multiplicativeWeightsStep (hx_int t ht.le) η (ℓ t)
  have hη_eq : η = Real.sqrt (2 * 1 * R / ((T : ℝ) * G ^ 2)) := by simp [η]
  rw [hη_eq] at hstep
  have hgnorm : ∀ t < T, ‖dualL1 (ℓ t)‖ ≤ G :=
    fun t ht ↦ norm_dualL1_le hG.le (hℓ_bound t ht)
  have hrate := subgradMirrorDescent_avg_rate_of_bound hf
    (simplexNegEntropy_one_strongConvex_l1 (ι := ι))
    zero_lt_one hR hG hT hxStar hD_le
    (fun t ht ↦ simplexL1Int_subset_simplexL1 ι (hx_int t ht))
    (fun t ht ↦ (hasFDerivAt_simplexNegEntropy_of_mem_simplexL1Int (hx_int t ht)).differentiableAt)
    hstep hsub hgnorm
  simpa only [one_mul] using hrate

end MultiplicativeWeights

/-! ### Nemirovski's Bregman Mirror-Prox Algorithm -/

section MirrorProx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate asserting that `(xMid, xNext)` is one step of **Nemirovski's Bregman Mirror-Prox**
algorithm from `x ∈ C` for operator `F : E → StrongDual ℝ E`, potential `h : E → ℝ`, and
stepsize `η : ℝ`:
1. Predictor step: `xMid ∈ argmin_{u ∈ C} { η * F x u + D_h(u, x) }`
2. Corrector step: `xNext ∈ argmin_{u ∈ C} { η * F xMid u + D_h(u, x) }`. -/
def IsMirrorProxStep (C : Set E) (h : E → ℝ) (η : ℝ) (F : E → StrongDual ℝ E)
    (x xMid xNext : E) : Prop :=
  IsProxMirrorStep C h η x (F x) xMid ∧ IsProxMirrorStep C h η x (F xMid) xNext

/-- Definitional unfolding of `IsMirrorProxStep`. -/
theorem isMirrorProxStep_def (C : Set E) (h : E → ℝ) (η : ℝ) (F : E → StrongDual ℝ E)
    (x xMid xNext : E) :
    IsMirrorProxStep C h η F x xMid xNext =
      (IsProxMirrorStep C h η x (F x) xMid ∧ IsProxMirrorStep C h η x (F xMid) xNext) := by
  rw [IsMirrorProxStep]

/-- `simp`-normal equivalence for `IsMirrorProxStep`. -/
@[simp, grind =]
theorem isMirrorProxStep_iff {C : Set E} {h : E → ℝ} {η : ℝ} {F : E → StrongDual ℝ E}
    {x xMid xNext : E} :
    IsMirrorProxStep C h η F x xMid xNext ↔
      IsProxMirrorStep C h η x (F x) xMid ∧ IsProxMirrorStep C h η x (F xMid) xNext := by
  rw [IsMirrorProxStep]

private lemma convexOn_smul_strongDual {C : Set E} (hC : Convex ℝ C) (η : ℝ)
    (v : StrongDual ℝ E) : ConvexOn ℝ C (fun u ↦ η * v u) := by
  refine ⟨hC, fun u _ w _ a b _ _ _ ↦ ?_⟩
  simp only [smul_eq_mul, map_add, map_smul]; ring_nf; exact le_rfl

/-- **Full dissipative one-step inequality for Nemirovski's Bregman Mirror-Prox**:
for a `μ`-strongly convex potential `h` on `C` (`0 < μ`), stepsize `η > 0`, and local Lipschitz
bound `‖F xMid - F x‖ ≤ L * ‖xMid - x‖`,
`η * F xMid (xMid - z) ≤
  D_h(z, x) - D_h(z, xNext) - ((μ ^ 2 - η ^ 2 * L ^ 2) / (2 * μ)) * ‖xNext - xMid‖ ^ 2`. -/
theorem mirrorProx_oneStep_bregman_dissip {C : Set E} {h : E → ℝ} {μ η L : ℝ}
    {F : E → StrongDual ℝ E} {x xMid xNext z : E}
    (hstrong : StrongConvexOn C μ h) (hμ : 0 < μ) (hη : 0 < η)
    (hx : x ∈ C) (hz : z ∈ C) (hstep : IsMirrorProxStep C h η F x xMid xNext)
    (hdiff_x : DifferentiableAt ℝ h x) (hdiff_mid : DifferentiableAt ℝ h xMid)
    (hdiff_next : DifferentiableAt ℝ h xNext)
    (hlip : ‖F xMid - F x‖ ≤ L * ‖xMid - x‖) :
    η * F xMid (xMid - z) ≤
      bregmanDivergence h z x - bregmanDivergence h z xNext -
        ((μ ^ 2 - η ^ 2 * L ^ 2) / (2 * μ)) * ‖xNext - xMid‖ ^ 2 := by
  rw [isMirrorProxStep_iff, isProxMirrorStep_iff, isProxMirrorStep_iff] at hstep
  obtain ⟨⟨hxMid, hmin_mid⟩, ⟨hxNext, hmin_next⟩⟩ := hstep
  have h3_next := bregman_threePoint_prox_ineq (α := 1)
    (convexOn_smul_strongDual hstrong.1 η (F xMid))
    hxNext hz (by simpa only [one_mul] using hmin_next) hdiff_next
  have h3_mid := bregman_threePoint_prox_ineq (α := 1)
    (convexOn_smul_strongDual hstrong.1 η (F x))
    hxMid hxNext (by simpa only [one_mul] using hmin_mid) hdiff_mid
  simp only [one_mul] at h3_next h3_mid
  have hq1 := Optimization.bregmanDivergence_ge_half_mul_norm_sq hstrong hxNext hxMid hdiff_mid
  have hq2 := Optimization.bregmanDivergence_ge_half_mul_norm_sq hstrong hxMid hx hdiff_x
  have hpair_bound : η * (F xMid - F x) (xMid - xNext) ≤
      (μ / 2) * ‖xMid - x‖ ^ 2 + (η ^ 2 * L ^ 2 / (2 * μ)) * ‖xNext - xMid‖ ^ 2 := by
    have hop : (F xMid - F x) (xMid - xNext) ≤ L * ‖xMid - x‖ * ‖xNext - xMid‖ := by
      calc
        (F xMid - F x) (xMid - xNext) ≤ ‖(F xMid - F x) (xMid - xNext)‖ := Real.le_norm_self _
        _ ≤ ‖F xMid - F x‖ * ‖xMid - xNext‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L * ‖xMid - x‖) * ‖xNext - xMid‖ := by
          rw [norm_sub_rev xMid xNext]; exact mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = L * ‖xMid - x‖ * ‖xNext - xMid‖ := by ring
    have hmul_op := mul_le_mul_of_nonneg_left hop hη.le
    have hyoung : η * (L * ‖xMid - x‖ * ‖xNext - xMid‖) ≤
        (μ / 2) * ‖xMid - x‖ ^ 2 + (η ^ 2 * L ^ 2 / (2 * μ)) * ‖xNext - xMid‖ ^ 2 := by
      have hsq : 0 ≤ μ * (μ * ‖xMid - x‖ - η * L * ‖xNext - xMid‖) ^ 2 := by positivity
      have hid :
          ((μ / 2) * ‖xMid - x‖ ^ 2 + (η ^ 2 * L ^ 2 / (2 * μ)) * ‖xNext - xMid‖ ^ 2 -
            η * (L * ‖xMid - x‖ * ‖xNext - xMid‖)) * (2 * μ ^ 2) =
            μ * (μ * ‖xMid - x‖ - η * L * ‖xNext - xMid‖) ^ 2 := by
        field_simp [hμ.ne']; ring
      linarith [nonneg_of_mul_nonneg_left (hid.symm ▸ hsq) (by positivity : 0 < 2 * μ ^ 2)]
    exact hmul_op.trans hyoung
  have hsplit : η * F xMid (xMid - z) =
      (η * F xMid xNext - η * F xMid z) + (η * F x xMid - η * F x xNext) +
        η * (F xMid - F x) (xMid - xNext) := by simp only [map_sub, sub_apply]; ring
  have hdissip_eq :
      (μ / 2) * ‖xNext - xMid‖ ^ 2 - (η ^ 2 * L ^ 2 / (2 * μ)) * ‖xNext - xMid‖ ^ 2 =
        ((μ ^ 2 - η ^ 2 * L ^ 2) / (2 * μ)) * ‖xNext - xMid‖ ^ 2 := by field_simp [hμ.ne']
  linarith

/-- **One-step Bregman telescoping inequality for Nemirovski's Mirror-Prox** under stepsize
`η * L ≤ μ` (i.e. `η ≤ μ / L`):
`η * F xMid (xMid - z) ≤ D_h(z, x) - D_h(z, xNext)`. -/
theorem mirrorProx_oneStep_bregman {C : Set E} {h : E → ℝ} {μ η L : ℝ}
    {F : E → StrongDual ℝ E} {x xMid xNext z : E}
    (hstrong : StrongConvexOn C μ h) (hμ : 0 < μ) (hη : 0 < η)
    (hL : 0 ≤ L) (hηL : η * L ≤ μ)
    (hx : x ∈ C) (hz : z ∈ C) (hstep : IsMirrorProxStep C h η F x xMid xNext)
    (hdiff_x : DifferentiableAt ℝ h x) (hdiff_mid : DifferentiableAt ℝ h xMid)
    (hdiff_next : DifferentiableAt ℝ h xNext)
    (hlip : ‖F xMid - F x‖ ≤ L * ‖xMid - x‖) :
    η * F xMid (xMid - z) ≤ bregmanDivergence h z x - bregmanDivergence h z xNext := by
  have hdissip := mirrorProx_oneStep_bregman_dissip hstrong hμ hη hx hz hstep
    hdiff_x hdiff_mid hdiff_next hlip
  have hdiff_nn : 0 ≤ μ ^ 2 - η ^ 2 * L ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hηL) (by positivity : 0 ≤ μ + η * L)]
  have hdrop : 0 ≤ ((μ ^ 2 - η ^ 2 * L ^ 2) / (2 * μ)) * ‖xNext - xMid‖ ^ 2 := by positivity
  linarith

/-- Divided-stepsize variant of `mirrorProx_oneStep_bregman` under `0 < L` and `η ≤ μ / L`. -/
theorem mirrorProx_oneStep_bregman_of_le_div {C : Set E} {h : E → ℝ} {μ η L : ℝ}
    {F : E → StrongDual ℝ E} {x xMid xNext z : E}
    (hstrong : StrongConvexOn C μ h) (hμ : 0 < μ) (hη : 0 < η)
    (hL : 0 < L) (hηL : η ≤ μ / L)
    (hx : x ∈ C) (hz : z ∈ C) (hstep : IsMirrorProxStep C h η F x xMid xNext)
    (hdiff_x : DifferentiableAt ℝ h x) (hdiff_mid : DifferentiableAt ℝ h xMid)
    (hdiff_next : DifferentiableAt ℝ h xNext)
    (hlip : ‖F xMid - F x‖ ≤ L * ‖xMid - x‖) :
    η * F xMid (xMid - z) ≤ bregmanDivergence h z x - bregmanDivergence h z xNext :=
  mirrorProx_oneStep_bregman hstrong hμ hη hL.le ((le_div_iff₀ hL).mp hηL) hx hz hstep
    hdiff_x hdiff_mid hdiff_next hlip

/-- **Averaged strong variational-inequality gap bound for Nemirovski's Bregman Mirror-Prox**:
for any $L$-Lipschitz operator `F : E → StrongDual ℝ E` on `C` and stepsize `η > 0` with
`η * L ≤ μ`, the predictor iterates `(xMid t)_{t < T}` satisfy
`(T : ℝ)⁻¹ * ∑ t < T, F (xMid t) (xMid t - z) ≤ D_h(z, x 0) / (η * T)`. -/
theorem mirrorProx_ergodic_dualGap_invT {C : Set E} {h : E → ℝ} {μ η L : ℝ}
    {F : E → StrongDual ℝ E} {x xMid : ℕ → E} {z : E} {T : ℕ}
    (hstrong : StrongConvexOn C μ h) (hμ : 0 < μ) (hη : 0 < η)
    (hL : 0 ≤ L) (hηL : η * L ≤ μ) (hT : 1 ≤ T) (hz : z ∈ C)
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖F u - F v‖ ≤ L * ‖u - v‖)
    (hx_mem : ∀ t ≤ T, x t ∈ C) (hdiff_x : ∀ t ≤ T, DifferentiableAt ℝ h (x t))
    (hdiff_mid : ∀ t < T, DifferentiableAt ℝ h (xMid t))
    (hstep : ∀ t < T, IsMirrorProxStep C h η F (x t) (xMid t) (x (t + 1))) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, F (xMid t) (xMid t - z) ≤
      bregmanDivergence h z (x 0) / (η * (T : ℝ)) := by
  have hstep_sum :
      ∑ t ∈ Finset.range T, η * F (xMid t) (xMid t - z) ≤
        ∑ t ∈ Finset.range T, (bregmanDivergence h z (x t) - bregmanDivergence h z (x (t +
          1))) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have htT : t < T := Finset.mem_range.mp ht
    have hxMid_mem : xMid t ∈ C := (isProxMirrorStep_iff.mp (hstep t htT).1).1
    exact mirrorProx_oneStep_bregman hstrong hμ hη hL hηL (hx_mem t htT.le) hz (hstep t htT)
      (hdiff_x t htT.le) (hdiff_mid t htT) (hdiff_x (t + 1) htT)
      (hlip (xMid t) hxMid_mem (x t) (hx_mem t htT.le))
  rw [← Finset.mul_sum,
    Finset.sum_range_sub' (fun t ↦ bregmanDivergence h z (x t)) T] at hstep_sum
  have hD_nn : 0 ≤ bregmanDivergence h z (x T) := by
    have hq := Optimization.bregmanDivergence_ge_half_mul_norm_sq hstrong hz (hx_mem T le_rfl)
      (hdiff_x T le_rfl)
    exact le_trans (by positivity) hq
  have hmul_le : η * ∑ t ∈ Finset.range T, F (xMid t) (xMid t - z) ≤
      bregmanDivergence h z (x 0) := by
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hηT : 0 < η * (T : ℝ) := mul_pos hη hT_pos
  rw [le_div_iff₀ hηT]
  calc
    (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, F (xMid t) (xMid t - z)) * (η * (T : ℝ))
        = η * ∑ t ∈ Finset.range T, F (xMid t) (xMid t - z) := by
          field_simp [hT_pos.ne', hη.ne']
    _ ≤ bregmanDivergence h z (x 0) := hmul_le

/-- **Nemirovski's Bregman Mirror-Prox $O(1 / (\eta T))$ ergodic Minty variational-inequality
gap bound**: for a monotone $L$-Lipschitz operator `F : E → StrongDual ℝ E` on `C`, `1 ≤ T`,
and stepsize `η > 0` with `η * L ≤ μ`,
`F z (ergodicAvg xMid T - z) ≤ D_h(z, x 0) / (η * T)`. -/
theorem mirrorProx_ergodic_viGap_invT {C : Set E} {h : E → ℝ} {μ η L : ℝ}
    {F : E → StrongDual ℝ E} {x xMid : ℕ → E} {z : E} {T : ℕ}
    (hstrong : StrongConvexOn C μ h) (hμ : 0 < μ) (hη : 0 < η)
    (hL : 0 ≤ L) (hηL : η * L ≤ μ) (hT : 1 ≤ T) (hz : z ∈ C)
    (hmono : ∀ u ∈ C, ∀ v ∈ C, 0 ≤ (F u - F v) (u - v))
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖F u - F v‖ ≤ L * ‖u - v‖)
    (hx_mem : ∀ t ≤ T, x t ∈ C) (hdiff_x : ∀ t ≤ T, DifferentiableAt ℝ h (x t))
    (hdiff_mid : ∀ t < T, DifferentiableAt ℝ h (xMid t))
    (hstep : ∀ t < T, IsMirrorProxStep C h η F (x t) (xMid t) (x (t + 1))) :
    F z (Optimization.ergodicAvg xMid T - z) ≤
      bregmanDivergence h z (x 0) / (η * (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have havg_sub :
      Optimization.ergodicAvg xMid T - z =
        (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, (xMid t - z) := by
    rw [Optimization.ergodicAvg_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      smul_sub]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ T z, smul_smul, inv_mul_cancel₀ hT_pos.ne', one_smul]
  have hlin :
      F z (Optimization.ergodicAvg xMid T - z) =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, F z (xMid t - z) := by
    rw [havg_sub, map_smul, map_sum, smul_eq_mul]
  have hmono_sum :
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, F z (xMid t - z) ≤
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, F (xMid t) (xMid t - z) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ ?_) (inv_nonneg.mpr hT_pos.le)
    have htT : t < T := Finset.mem_range.mp ht
    have hxMid_mem : xMid t ∈ C := (isProxMirrorStep_iff.mp (hstep t htT).1).1
    have hm := hmono (xMid t) hxMid_mem z hz
    rw [sub_apply] at hm
    linarith
  have hdual := mirrorProx_ergodic_dualGap_invT hstrong hμ hη hL hηL hT hz hlip
    hx_mem hdiff_x hdiff_mid hstep
  linarith

/-- Optimal-stepsize (`η = μ / L`) corollary of `mirrorProx_ergodic_viGap_invT`:
`F z (ergodicAvg xMid T - z) ≤ L * D_h(z, x 0) / (μ * T)`. -/
theorem mirrorProx_ergodic_viGap_optStep_invT {C : Set E} {h : E → ℝ} {μ L : ℝ}
    {F : E → StrongDual ℝ E} {x xMid : ℕ → E} {z : E} {T : ℕ}
    (hstrong : StrongConvexOn C μ h) (hμ : 0 < μ) (hL : 0 < L) (hT : 1 ≤ T) (hz : z ∈ C)
    (hmono : ∀ u ∈ C, ∀ v ∈ C, 0 ≤ (F u - F v) (u - v))
    (hlip : ∀ u ∈ C, ∀ v ∈ C, ‖F u - F v‖ ≤ L * ‖u - v‖)
    (hx_mem : ∀ t ≤ T, x t ∈ C) (hdiff_x : ∀ t ≤ T, DifferentiableAt ℝ h (x t))
    (hdiff_mid : ∀ t < T, DifferentiableAt ℝ h (xMid t))
    (hstep : ∀ t < T, IsMirrorProxStep C h (μ / L) F (x t) (xMid t) (x (t + 1))) :
    F z (Optimization.ergodicAvg xMid T - z) ≤
      L * bregmanDivergence h z (x 0) / (μ * (T : ℝ)) := by
  have hη : 0 < μ / L := div_pos hμ hL
  have hηL : (μ / L) * L ≤ μ := by rw [div_mul_cancel₀ μ hL.ne']
  have hrate := mirrorProx_ergodic_viGap_invT hstrong hμ hη hL.le hηL hT hz hmono hlip
    hx_mem hdiff_x hdiff_mid hstep
  have heq : bregmanDivergence h z (x 0) / ((μ / L) * (T : ℝ)) =
      L * bregmanDivergence h z (x 0) / (μ * (T : ℝ)) := by
    field_simp [hμ.ne', hL.ne']
  rwa [heq] at hrate

/-- Continuous linear functional pairing `(v₁, v₂) ∈ StrongDual ℝ E₁ × StrongDual ℝ E₂` on
`WithLp 2 (E₁ × E₂)`. -/
noncomputable def saddlePairDual {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (v₁ : StrongDual ℝ E₁) (v₂ : StrongDual ℝ E₂) :
    StrongDual ℝ (WithLp 2 (E₁ × E₂)) :=
  { toLinearMap :=
      { toFun := fun z : WithLp 2 (E₁ × E₂) ↦ v₁ z.fst + v₂ z.snd
        map_add' := fun x y ↦ by
          change v₁ (x.fst + y.fst) + v₂ (x.snd + y.snd) = _
          rw [map_add, map_add]; ring
        map_smul' := fun c x ↦ by
          change v₁ (c • x.fst) + v₂ (c • x.snd) = _
          rw [map_smul, map_smul]
          simp only [RingHom.id_apply, smul_eq_mul]; ring }
    cont := (v₁.continuous.comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂))).add
      (v₂.continuous.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂))) }

/-- Definitional unfolding of `saddlePairDual`. -/
theorem saddlePairDual_def {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (v₁ : StrongDual ℝ E₁) (v₂ : StrongDual ℝ E₂) :
    saddlePairDual v₁ v₂ =
      { toLinearMap :=
          { toFun := fun z : WithLp 2 (E₁ × E₂) ↦ v₁ z.fst + v₂ z.snd
            map_add' := fun x y ↦ by
              change v₁ (x.fst + y.fst) + v₂ (x.snd + y.snd) = _
              rw [map_add, map_add]; ring
            map_smul' := fun c x ↦ by
              change v₁ (c • x.fst) + v₂ (c • x.snd) = _
              rw [map_smul, map_smul]
              simp only [RingHom.id_apply, smul_eq_mul]; ring }
        cont :=
          (v₁.continuous.comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂))).add
            (v₂.continuous.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E₁ E₂))) } := by
  rw [saddlePairDual]

/-- Pointwise evaluation of `saddlePairDual`. -/
@[simp, grind =]
theorem saddlePairDual_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (v₁ : StrongDual ℝ E₁) (v₂ : StrongDual ℝ E₂) (z : WithLp 2 (E₁ × E₂)) :
    saddlePairDual v₁ v₂ z = v₁ z.fst + v₂ z.snd := by rw [saddlePairDual_def]; rfl

/-- **Saddle-point duality gap $O(1 / (\eta T))$ rate for Nemirovski's Bregman Mirror-Prox**:
for a convex–concave objective `Φ : E₁ → E₂ → ℝ` on `X × Y` with saddle subgradients
`dx : E₁ → E₂ → StrongDual ℝ E₁` and `dy : E₁ → E₂ → StrongDual ℝ E₂`,
`Φ (ergodicAvg (fun t ↦ (zMid t).fst) T) y - Φ x (ergodicAvg (fun t ↦ (zMid t).snd) T) ≤
  D_h((x, y), z 0) / (η * T)`. -/
theorem mirrorProx_saddle_gap_invT {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {X : Set E₁} {Y : Set E₂} {h : WithLp 2 (E₁ × E₂) → ℝ}
    {Φ : E₁ → E₂ → ℝ} {dx : E₁ → E₂ → StrongDual ℝ E₁} {dy : E₁ → E₂ → StrongDual ℝ E₂}
    {μ η L : ℝ} {z zMid : ℕ → WithLp 2 (E₁ × E₂)} {x : E₁} {y : E₂} {T : ℕ}
    (hstrong : StrongConvexOn (Optimization.prodSetLp X Y) μ h)
    (hμ : 0 < μ) (hη : 0 < η) (hL : 0 ≤ L) (hηL : η * L ≤ μ) (hT : 1 ≤ T)
    (hx : x ∈ X) (hy : y ∈ Y)
    (hconv : ConvexOn ℝ X (fun u ↦ Φ u y))
    (hconc : ConcaveOn ℝ Y (fun v ↦ Φ x v))
    (hsub_x : ∀ u ∈ X, ∀ v ∈ Y, Φ u v - Φ x v ≤ dx u v (u - x))
    (hsub_y : ∀ u ∈ X, ∀ v ∈ Y, Φ u y - Φ u v ≤ dy u v (v - y))
    (hlip : ∀ z₁ ∈ Optimization.prodSetLp X Y, ∀ z₂ ∈ Optimization.prodSetLp X Y,
      ‖saddlePairDual (dx z₁.fst z₁.snd) (dy z₁.fst z₁.snd) -
        saddlePairDual (dx z₂.fst z₂.snd) (dy z₂.fst z₂.snd)‖ ≤ L * ‖z₁ - z₂‖)
    (hz_mem : ∀ t ≤ T, z t ∈ Optimization.prodSetLp X Y)
    (hdiff_z : ∀ t ≤ T, DifferentiableAt ℝ h (z t))
    (hdiff_mid : ∀ t < T, DifferentiableAt ℝ h (zMid t))
    (hstep : ∀ t < T,
      IsMirrorProxStep (Optimization.prodSetLp X Y) h η
        (fun w ↦ saddlePairDual (dx w.fst w.snd) (dy w.fst w.snd))
        (z t) (zMid t) (z (t + 1))) :
    Φ (Optimization.ergodicAvg (fun t ↦ (zMid t).fst) T) y -
        Φ x (Optimization.ergodicAvg (fun t ↦ (zMid t).snd) T) ≤
      bregmanDivergence h (WithLp.toLp 2 (x, y)) (z 0) / (η * (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hxMid_mem : ∀ t < T, (zMid t).fst ∈ X := fun t ht ↦
    ((Optimization.mem_prodSetLp_iff).mp (isProxMirrorStep_iff.mp (hstep t ht).1).1).1
  have hyMid_mem : ∀ t < T, (zMid t).snd ∈ Y := fun t ht ↦
    ((Optimization.mem_prodSetLp_iff).mp (isProxMirrorStep_iff.mp (hstep t ht).1).1).2
  have hsum_w : ∑ _t ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by simp [hT_pos.ne']
  have hjensen_x :
      Φ (Optimization.ergodicAvg (fun t ↦ (zMid t).fst) T) y ≤
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Φ (zMid t).fst y := by
    rw [Optimization.ergodicAvg_def, Finset.smul_sum]
    have hj := hconv.map_sum_le (t := Finset.range T) (w := fun _ ↦ (T : ℝ)⁻¹)
      (p := fun t ↦ (zMid t).fst)
      (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) hsum_w (fun t ht ↦ hxMid_mem t (Finset.mem_range.mp ht))
    simpa only [smul_eq_mul, ← Finset.mul_sum] using hj
  have hjensen_y :
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Φ x (zMid t).snd ≤
        Φ x (Optimization.ergodicAvg (fun t ↦ (zMid t).snd) T) := by
    rw [Optimization.ergodicAvg_def, Finset.smul_sum]
    have hj := hconc.le_map_sum (t := Finset.range T) (w := fun _ ↦ (T : ℝ)⁻¹)
      (p := fun t ↦ (zMid t).snd)
      (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) hsum_w (fun t ht ↦ hyMid_mem t (Finset.mem_range.mp ht))
    simpa only [smul_eq_mul, ← Finset.mul_sum] using hj
  have hgap_sum :
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (Φ (zMid t).fst y - Φ x (zMid t).snd) ≤
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          saddlePairDual (dx (zMid t).fst (zMid t).snd) (dy (zMid t).fst (zMid t).snd)
            (zMid t - WithLp.toLp 2 (x, y)) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ ?_) (inv_nonneg.mpr hT_pos.le)
    have htT := Finset.mem_range.mp ht
    have hx_t := hxMid_mem t htT
    have hy_t := hyMid_mem t htT
    have h1 := hsub_x (zMid t).fst hx_t (zMid t).snd hy_t
    have h2 := hsub_y (zMid t).fst hx_t (zMid t).snd hy_t
    have hfst : (zMid t - WithLp.toLp 2 (x, y)).fst = (zMid t).fst - x := rfl
    have hsnd : (zMid t - WithLp.toLp 2 (x, y)).snd = (zMid t).snd - y := rfl
    rw [saddlePairDual_apply, hfst, hsnd]
    linarith
  have hz_xy : WithLp.toLp 2 (x, y) ∈ Optimization.prodSetLp X Y :=
    (Optimization.mem_prodSetLp_iff (z := WithLp.toLp 2 (x, y))).mpr ⟨hx, hy⟩
  have hdual := mirrorProx_ergodic_dualGap_invT hstrong hμ hη hL hηL hT
    hz_xy hlip hz_mem hdiff_z hdiff_mid hstep
  rw [Finset.sum_sub_distrib, mul_sub] at hgap_sum
  linarith

end MirrorProx

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for `simplexNegEntropy_one_strongConvex_l1` on `Fin 2`:
for `p = (1, 0)` and `q = (0, 1)`, `‖p - q‖ = 2`, `(1 / 8) * ‖p - q‖ ^ 2 = 1 / 2`, and
`(1 / 2) * simplexNegEntropy p + (1 / 2) * simplexNegEntropy q -
  simplexNegEntropy ((1 / 2) • p + (1 / 2) • q) = Real.log 2 > 1 / 2`. -/
theorem exists_simplexNegEntropy_strongConvex_witness :
    let p : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![1, 0]
    let q : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![0, 1]
    p ∈ simplexL1 (Fin 2) ∧ q ∈ simplexL1 (Fin 2) ∧ ‖p - q‖ = 2 ∧
      simplexNegEntropy ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) +
        (1 / 2 : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ) * ‖p - q‖ ^ 2 ≤
          (1 / 2 : ℝ) * simplexNegEntropy p + (1 / 2 : ℝ) * simplexNegEntropy q := by
  intro p q
  have hp : p ∈ simplexL1 (Fin 2) := by
    rw [mem_simplexL1_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [p], ?_⟩
    simp [p, Fin.sum_univ_two]
  have hq : q ∈ simplexL1 (Fin 2) := by
    rw [mem_simplexL1_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [q], ?_⟩
    simp [q, Fin.sum_univ_two]
  have hnorm : ‖p - q‖ = 2 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [p, q]
    norm_num
  have hsc := (simplexNegEntropy_one_strongConvex_l1 (ι := Fin 2)).2 hp hq
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsc
  exact ⟨hp, hq, hnorm, by linarith⟩

/-- Non-vacuity witness for `multiplicativeWeightsStep`,
`isProxMirrorStep_multiplicativeWeightsStep`, and `multiplicativeWeights_simplex_regret`
on `Fin 2`. -/
theorem exists_multiplicativeWeights_nontrivial_witness :
    let p₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := simplexL1Barycenter (Fin 2)
    let ℓ : Fin 2 → ℝ := ![1, 0]
    let loss : ℕ → Fin 2 → ℝ := fun _ ↦ ℓ
    p₀ ∈ simplexL1Int (Fin 2) ∧
      IsProxMirrorStep (simplexL1 (Fin 2)) simplexNegEntropy 1 p₀ (dualL1 ℓ)
        (multiplicativeWeightsStep p₀ 1 ℓ) ∧
      multiplicativeWeightsStep p₀ 1 ℓ 0 < multiplicativeWeightsStep p₀ 1 ℓ 1 ∧
      (let η : ℝ := Real.sqrt (2 * Real.log (Fintype.card (Fin 2) : ℝ) / ((2 : ℕ) * (1 : ℝ) ^ 2))
       ∑ t ∈ Finset.range 2,
          (∑ i : Fin 2, Optimization.hedgeWeights loss η t i * loss t i - loss t 1) ≤
        Real.sqrt (2 * (2 : ℕ) * Real.log (Fintype.card (Fin 2) : ℝ)) * 1) := by
  intro p₀ ℓ loss
  have hp₀ : p₀ ∈ simplexL1Int (Fin 2) := simplexL1Barycenter_mem_simplexL1Int (Fin 2)
  have hstep := isProxMirrorStep_multiplicativeWeightsStep hp₀ 1 ℓ
  have hlt : multiplicativeWeightsStep p₀ 1 ℓ 0 < multiplicativeWeightsStep p₀ 1 ℓ 1 := by
    simp only [multiplicativeWeightsStep_apply, p₀, simplexL1Barycenter_apply, Fintype.card_fin]
    have hden : 0 < ∑ j : Fin 2, (((2 : ℕ) : ℝ)⁻¹ * Real.exp (-(1 : ℝ) * ℓ j)) :=
      Finset.sum_pos (fun j _ ↦ mul_pos (by norm_num) (Real.exp_pos _)) Finset.univ_nonempty
    refine div_lt_div_of_pos_right ?_ hden
    have hexp : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    simp only [ℓ, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, Real.exp_zero]
    linarith
  have hreg := multiplicativeWeights_bestExpert_regret loss (by norm_num : (0 : ℝ) ≤ 1) 2 1
    (fun _ _ i ↦ by fin_cases i <;> simp [loss, ℓ])
  exact ⟨hp₀, hstep, hlt, hreg⟩

/-- Non-vacuity witness for `IsMirrorProxStep` and `mirrorProx_ergodic_viGap_invT` using the
monotone non-cocoercive skew operator `GameTheory.planarSkew` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_mirrorProx_skew_witness :
    let H := EuclideanSpace ℝ (Fin 2)
    let h : H → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let F : H → StrongDual ℝ H := fun x ↦ innerSL ℝ (GameTheory.planarSkew x)
    let x₀ : H := WithLp.toLp 2 ![1, 0]
    let xMid₀ : H := x₀ - (1 / 2 : ℝ) • GameTheory.planarSkew x₀
    let x₁ : H := x₀ - (1 / 2 : ℝ) • GameTheory.planarSkew xMid₀
    StrongConvexOn (Set.univ : Set H) 1 h ∧
      (∀ u v : H, 0 ≤ (F u - F v) (u - v)) ∧
      (∀ u v : H, ‖F u - F v‖ ≤ 1 * ‖u - v‖) ∧
      IsMirrorProxStep (Set.univ : Set H) h (1 / 2 : ℝ) F x₀ xMid₀ x₁ ∧
      ‖x₁‖ ^ 2 < ‖x₀‖ ^ 2 := by
  intro H h F x₀ xMid₀ x₁
  have hstrong : StrongConvexOn (Set.univ : Set H) 1 h :=
    Optimization.strongConvexOn_half_norm_sq convex_univ
  have hmono : ∀ u v : H, 0 ≤ (F u - F v) (u - v) := fun u v ↦ by
    have hm := GameTheory.isMonotoneOperatorOn_planarSkew (Set.univ : Set H)
      u (mem_univ u) v (mem_univ v)
    simpa only [F, sub_apply, innerSL_apply_apply, ← inner_sub_left, real_inner_comm] using hm
  have hlip : ∀ u v : H, ‖F u - F v‖ ≤ 1 * ‖u - v‖ := fun u v ↦ by
    have hskew_sub : GameTheory.planarSkew u - GameTheory.planarSkew v =
        GameTheory.planarSkew (u - v) := by
      have h0 : (u - v).ofLp 0 = u.ofLp 0 - v.ofLp 0 := rfl
      have h1 : (u - v).ofLp 1 = u.ofLp 1 - v.ofLp 1 := rfl
      ext i
      fin_cases i
      · simp [GameTheory.planarSkew_apply_zero, h1]
        ring
      · simp [GameTheory.planarSkew_apply_one, h0]
    have hsub : F u - F v = innerSL ℝ (GameTheory.planarSkew (u - v)) := by
      ext w
      dsimp only [F]
      rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply, ← inner_sub_left, hskew_sub,
        innerSL_apply_apply]
    rw [hsub, one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    rw [innerSL_apply_apply]
    exact (norm_inner_le_norm (GameTheory.planarSkew (u - v)) w).trans_eq
      (by rw [GameTheory.norm_planarSkew])
  have hD : ∀ u y : H, bregmanDivergence h u y = (1 / 2 : ℝ) * ‖u - y‖ ^ 2 :=
    bregmanDivergence_half_norm_sq
  have hstep_min : ∀ a v b : H, b = a - (1 / 2 : ℝ) • v →
      IsProxMirrorStep (Set.univ : Set H) h (1 / 2 : ℝ) a (innerSL ℝ v) b := by
    intro a v b hb
    rw [isProxMirrorStep_iff]
    refine ⟨mem_univ b, fun u _ ↦ ?_⟩
    change (1 / 2 : ℝ) * ⟪v, b⟫_ℝ + bregmanDivergence h b a ≤
      (1 / 2 : ℝ) * ⟪v, u⟫_ℝ + bregmanDivergence h u a
    rw [hD, hD, hb]
    have hid :
        (1 / 2 : ℝ) * ⟪v, u⟫_ℝ + (1 / 2 : ℝ) * ‖u - a‖ ^ 2 -
          ((1 / 2 : ℝ) * ⟪v, a - (1 / 2 : ℝ) • v⟫_ℝ +
            (1 / 2 : ℝ) * ‖a - (1 / 2 : ℝ) • v - a‖ ^ 2) =
          (1 / 2 : ℝ) * ‖u - (a - (1 / 2 : ℝ) • v)‖ ^ 2 := by
      have h1 : u - (a - (1 / 2 : ℝ) • v) = (u - a) + (1 / 2 : ℝ) • v := by module
      have h2 : a - (1 / 2 : ℝ) • v - a = -(1 / 2 : ℝ) • v := by module
      have hvu : ⟪v, u⟫_ℝ = ⟪u - a, v⟫_ℝ + ⟪v, a⟫_ℝ := by
        have hadd : u = (u - a) + a := (sub_add_cancel u a).symm
        conv_lhs => rw [hadd]
        rw [inner_add_right, real_inner_comm v (u - a)]
      rw [h1, h2, norm_add_sq_real, norm_smul, norm_smul, norm_neg,
        Real.norm_of_nonneg (by norm_num), inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hvu]
      linarith
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖u - (a - (1 / 2 : ℝ) • v)‖ ^ 2 := by positivity
    linarith
  have hmp : IsMirrorProxStep (Set.univ : Set H) h (1 / 2 : ℝ) F x₀ xMid₀ x₁ := by
    rw [isMirrorProxStep_iff]
    exact ⟨hstep_min x₀ (GameTheory.planarSkew x₀) xMid₀ rfl,
      hstep_min x₀ (GameTheory.planarSkew xMid₀) x₁ rfl⟩
  have hnorm_lt : ‖x₁‖ ^ 2 < ‖x₀‖ ^ 2 := by
    have hx0_sq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀]
    have h0 : x₁ 0 = 3 / 4 := by
      dsimp only [x₁, xMid₀]
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, GameTheory.planarSkew_apply_zero,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, GameTheory.planarSkew_apply_one]
      simp [x₀]; norm_num
    have h1 : x₁ 1 = -(1 / 2 : ℝ) := by
      dsimp only [x₁, xMid₀]
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, GameTheory.planarSkew_apply_one,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, GameTheory.planarSkew_apply_zero]
      simp [x₀]
    have hx1_sq : ‖x₁‖ ^ 2 = 13 / 16 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖x₁ 0‖ ^ 2 + ‖x₁ 1‖ ^ 2 = 13 / 16
      rw [h0, h1]; norm_num
    linarith
  exact ⟨hstrong, hmono, hlip, hmp, hnorm_lt⟩

end Witnesses

end Optimization.MirrorDescent
