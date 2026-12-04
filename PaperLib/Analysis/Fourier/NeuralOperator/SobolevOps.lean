module

public import PaperLib.Analysis.Sobolev.PeriodicVector.Basic
public import PaperLib.Analysis.Sobolev.PeriodicVector.Projection
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Periodic Vector Sobolev Operations: History Stacking, Smooth Embedding, and Sharpness

This module develops structural operations on the canonical fractional periodic vector Sobolev
spaces `UnitAddTorus.PeriodicVectorSobolev d s E` ($H^s(\mathbb{T}^d; E)$) and their Euclidean
specialization `UnitAddTorus.PeriodicEuclideanSobolev d s m` ($H^s(\mathbb{T}^d; \mathbb{R}^m)$)
under standard Lean axioms:

* Multi-step history-window isometric stacking `historyEquiv` and terminal-frame extraction
  `recentStateCLM` on `PeriodicEuclideanSobolev`;
* Universe-polymorphic smooth $\mathbb{Z}^d$-periodic embedding `ofSmooth` into
  `PeriodicVectorSobolev d s E` for any finite-dimensional real inner-product space `E`, together
  with the quantitative $C^k$ Sobolev norm bound `exists_norm_ofSmooth_le`;
* Compact reverse-embedding sharpness `exists_compact_not_lipschitz_of_lt`: for `0 < d`,
  `Nontrivial E`, and `s₁ < s₂`, there exists a nonempty compact sequence
  `K ⊆ PeriodicVectorSobolev d s₁ E` consisting of `H^{s₂}` elements on which no operator realizing
  the $L^2$-identity into `H^{s₂}` is continuous or Lipschitz.

## Main declarations

* `UnitAddTorus.PeriodicVectorSobolev.channelBlockProj`,
  `UnitAddTorus.PeriodicVectorSobolev.channelBlockIncl`,
  `UnitAddTorus.PeriodicVectorSobolev.stackL2`,
  `UnitAddTorus.PeriodicVectorSobolev.unstackL2`,
  `UnitAddTorus.PeriodicVectorSobolev.historyEquiv`,
  `UnitAddTorus.PeriodicVectorSobolev.norm_historyEquiv_sq`,
  `UnitAddTorus.PeriodicVectorSobolev.recentStateCLM`,
  `UnitAddTorus.PeriodicVectorSobolev.norm_recentStateCLM_le_one`,
  `UnitAddTorus.PeriodicVectorSobolev.opNorm_recentStateCLM_le_one`: $T_{\mathrm{in}}$-step
  history-window isometric stacking and recent-state extraction.
* `UnitAddTorus.PeriodicVectorSobolev.smoothOrder`,
  `UnitAddTorus.PeriodicVectorSobolev.continuous_of_contDiff_lift`,
  `UnitAddTorus.PeriodicVectorSobolev.memLp_of_continuous_torus`,
  `UnitAddTorus.PeriodicVectorSobolev.memPeriodicVectorSobolev_of_smooth`,
  `UnitAddTorus.PeriodicVectorSobolev.ofSmooth`,
  `UnitAddTorus.PeriodicVectorSobolev.coeFn_ofSmooth`,
  `UnitAddTorus.PeriodicVectorSobolev.torusCosCoeff_ofSmooth`,
  `UnitAddTorus.PeriodicVectorSobolev.torusSinCoeff_ofSmooth`,
  `UnitAddTorus.PeriodicVectorSobolev.exists_norm_ofSmooth_le`: smooth periodic embedding and
  quantitative $C^k$ Sobolev norm bound.
* `UnitAddTorus.PeriodicVectorSobolev.exists_compact_not_lipschitz_of_lt`: compact reverse-order
  discontinuity and non-Lipschitz sharpness theorem for `s₁ < s₂`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal Real

namespace UnitAddTorus.PeriodicVectorSobolev

/-! ### 1. History-Window Isometric Stacking and Recent-State Extraction -/

section HistoryStacking

private theorem piLp_finset_sum_apply {ι α : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ α) (i : α) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Projection of a stacked `Fin (T_in * d_u)` vector onto its `t`-th `d_u`-channel block. -/
def channelBlockProj (T_in d_u : ℕ) (t : Fin T_in) :
    EuclideanSpace ℝ (Fin (T_in * d_u)) →L[ℝ] EuclideanSpace ℝ (Fin d_u) :=
  LinearMap.mkContinuous
    ({ toFun := fun w ↦ WithLp.toLp 2 fun r : Fin d_u ↦ w (finProdFinEquiv (t, r))
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      EuclideanSpace ℝ (Fin (T_in * d_u)) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_u))
    1 fun w ↦ by
      rw [one_mul]
      let v : EuclideanSpace ℝ (Fin d_u) :=
        WithLp.toLp 2 fun r : Fin d_u ↦ w (finProdFinEquiv (t, r))
      have hsq : ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp,
          Fintype.sum_prod_type]
        exact Finset.single_le_sum (f := fun t' : Fin T_in ↦
            ∑ r : Fin d_u, ‖w (finProdFinEquiv (t', r))‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ t)
      change ‖v‖ ≤ ‖w‖
      nlinarith [norm_nonneg v, norm_nonneg w]

/-- Coordinatewise evaluation of `channelBlockProj`. -/
@[simp, grind =]
theorem channelBlockProj_apply (T_in d_u : ℕ) (t : Fin T_in)
    (w : EuclideanSpace ℝ (Fin (T_in * d_u))) (r : Fin d_u) :
    channelBlockProj T_in d_u t w r = w (finProdFinEquiv (t, r)) := by
  rfl

/-- Isometric inclusion of a `d_u`-channel vector into the `t`-th block of `Fin (T_in * d_u)`. -/
def channelBlockIncl (T_in d_u : ℕ) (t : Fin T_in) :
    EuclideanSpace ℝ (Fin d_u) →L[ℝ] EuclideanSpace ℝ (Fin (T_in * d_u)) :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦ WithLp.toLp 2 fun j : Fin (T_in * d_u) ↦
         if (finProdFinEquiv.symm j).1 = t then v (finProdFinEquiv.symm j).2 else 0
       map_add' := fun a b ↦ by
         ext j
         change (if j.divNat = t then (a + b) j.modNat else 0) =
           (if j.divNat = t then a j.modNat else 0) + (if j.divNat = t then b j.modNat else 0)
         by_cases h : j.divNat = t <;> simp [h]
       map_smul' := fun c a ↦ by
         ext j
         change (if j.divNat = t then (c • a) j.modNat else 0) =
           c * (if j.divNat = t then a j.modNat else 0)
         by_cases h : j.divNat = t <;> simp [h] } :
      EuclideanSpace ℝ (Fin d_u) →ₗ[ℝ] EuclideanSpace ℝ (Fin (T_in * d_u)))
    1 fun v ↦ by
      rw [one_mul]
      let w : EuclideanSpace ℝ (Fin (T_in * d_u)) := WithLp.toLp 2 fun j ↦
        if (finProdFinEquiv.symm j).1 = t then v (finProdFinEquiv.symm j).2 else 0
      have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp,
          Fintype.sum_prod_type]
        have hinner (t' : Fin T_in) :
            (∑ r : Fin d_u, ‖w (finProdFinEquiv (t', r))‖ ^ 2) =
              if t' = t then ∑ r : Fin d_u, ‖v r‖ ^ 2 else 0 := by
          by_cases ht : t' = t
          · subst ht; simp [w]
          · simp [w, ht]
        simp_rw [hinner]
        simp
      change ‖w‖ ≤ ‖v‖
      nlinarith [norm_nonneg w, norm_nonneg v]

/-- Coordinatewise evaluation of `channelBlockIncl`. -/
@[simp, grind =]
theorem channelBlockIncl_apply (T_in d_u : ℕ) (t : Fin T_in)
    (v : EuclideanSpace ℝ (Fin d_u)) (j : Fin (T_in * d_u)) :
    channelBlockIncl T_in d_u t v j =
      if (finProdFinEquiv.symm j).1 = t then v (finProdFinEquiv.symm j).2 else 0 := by
  rfl

private theorem channelBlockProj_incl (T_in d_u : ℕ) (t t' : Fin T_in)
    (v : EuclideanSpace ℝ (Fin d_u)) :
    channelBlockProj T_in d_u t (channelBlockIncl T_in d_u t' v) = if t = t' then v else 0 := by
  ext r
  rw [channelBlockProj_apply, channelBlockIncl_apply, Equiv.symm_apply_apply]
  split_ifs <;> rfl

private theorem sum_channelBlockIncl_proj (T_in d_u : ℕ)
    (w : EuclideanSpace ℝ (Fin (T_in * d_u))) :
    (∑ t : Fin T_in, channelBlockIncl T_in d_u t (channelBlockProj T_in d_u t w)) = w := by
  ext j
  rw [piLp_finset_sum_apply]
  let p := finProdFinEquiv.symm j
  have hp : finProdFinEquiv p = j := finProdFinEquiv.apply_symm_apply j
  have hterm (t : Fin T_in) :
      (channelBlockIncl T_in d_u t (channelBlockProj T_in d_u t w)) j =
        if p.1 = t then w j else 0 := by
    rw [channelBlockIncl_apply]
    change (if p.1 = t then w (finProdFinEquiv (t, p.2)) else 0) = if p.1 = t then w j else 0
    by_cases ht : p.1 = t
    · rw [← ht, Prod.mk.eta, hp]
    · simp [ht]
  simp_rw [hterm]
  simp

private theorem norm_sum_channelBlockIncl_sq (T_in d_u : ℕ)
    (f : Fin T_in → EuclideanSpace ℝ (Fin d_u)) :
    ‖∑ t : Fin T_in, channelBlockIncl T_in d_u t (f t)‖ ^ 2 = ∑ t : Fin T_in, ‖f t‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have heval : (∑ t' : Fin T_in, channelBlockIncl T_in d_u t' (f t')) (finProdFinEquiv (t, r)) =
      f t r := by
    rw [piLp_finset_sum_apply]
    have hterm (t' : Fin T_in) :
        (channelBlockIncl T_in d_u t' (f t')) (finProdFinEquiv (t, r)) =
          if t = t' then f t' r else 0 := by
      rw [channelBlockIncl_apply, Equiv.symm_apply_apply]
    simp_rw [hterm]
    simp
  rw [heval]

/-- Stack `T_in` `L²(\mathbb{T}^d; \mathbb{R}^{d_u})` fields along channels into
`L²(\mathbb{T}^d; \mathbb{R}^{T_{\mathrm{in}} d_u})`. -/
def stackL2 (T_in d d_u : ℕ) (U : Fin T_in → TorusEuclideanL2 d d_u) :
    TorusEuclideanL2 d (T_in * d_u) :=
  ∑ t : Fin T_in, (channelBlockIncl T_in d_u t).compLpL 2 volume (U t)

/-- Definitional unfolding of `stackL2`. -/
theorem stackL2_def (T_in d d_u : ℕ) (U : Fin T_in → TorusEuclideanL2 d d_u) :
    stackL2 T_in d d_u U =
      ∑ t : Fin T_in, (channelBlockIncl T_in d_u t).compLpL 2 volume (U t) := by
  rfl

/-- Extract the `t`-th `d_u`-channel `L²` slice from a stacked `L²` field. -/
def unstackL2 (T_in d d_u : ℕ) (t : Fin T_in) (V : TorusEuclideanL2 d (T_in * d_u)) :
    TorusEuclideanL2 d d_u :=
  (channelBlockProj T_in d_u t).compLpL 2 volume V

/-- Definitional unfolding of `unstackL2`. -/
theorem unstackL2_def (T_in d d_u : ℕ) (t : Fin T_in) (V : TorusEuclideanL2 d (T_in * d_u)) :
    unstackL2 T_in d d_u t V = (channelBlockProj T_in d_u t).compLpL 2 volume V := by
  rfl

private theorem torusCosCoeff_stackL2 (T_in d d_u : ℕ)
    (U : Fin T_in → TorusEuclideanL2 d d_u) (k : Fin d → ℤ) :
    torusCosCoeff (stackL2 T_in d d_u U) k =
      ∑ t : Fin T_in, channelBlockIncl T_in d_u t (torusCosCoeff (U t) k) := by
  rw [stackL2_def, torusCosCoeff_lp_finset_sum Finset.univ
    (fun t ↦ (channelBlockIncl T_in d_u t).compLpL 2 volume (U t)) k]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [torusCosCoeff_congr_ae ((channelBlockIncl T_in d_u t).coeFn_compLpL (U t)),
    torusCosCoeff_comp_clm _ ((Lp.memLp (U t)).integrable one_le_two)]

private theorem torusSinCoeff_stackL2 (T_in d d_u : ℕ)
    (U : Fin T_in → TorusEuclideanL2 d d_u) (k : Fin d → ℤ) :
    torusSinCoeff (stackL2 T_in d d_u U) k =
      ∑ t : Fin T_in, channelBlockIncl T_in d_u t (torusSinCoeff (U t) k) := by
  rw [stackL2_def, torusSinCoeff_lp_finset_sum Finset.univ
    (fun t ↦ (channelBlockIncl T_in d_u t).compLpL 2 volume (U t)) k]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [torusSinCoeff_congr_ae ((channelBlockIncl T_in d_u t).coeFn_compLpL (U t)),
    torusSinCoeff_comp_clm _ ((Lp.memLp (U t)).integrable one_le_two)]

private theorem torusCosCoeff_unstackL2 (T_in d d_u : ℕ) (t : Fin T_in)
    (V : TorusEuclideanL2 d (T_in * d_u)) (k : Fin d → ℤ) :
    torusCosCoeff (unstackL2 T_in d d_u t V) k =
      channelBlockProj T_in d_u t (torusCosCoeff V k) := by
  rw [unstackL2_def, torusCosCoeff_congr_ae ((channelBlockProj T_in d_u t).coeFn_compLpL V),
    torusCosCoeff_comp_clm _ ((Lp.memLp V).integrable one_le_two)]

private theorem torusSinCoeff_unstackL2 (T_in d d_u : ℕ) (t : Fin T_in)
    (V : TorusEuclideanL2 d (T_in * d_u)) (k : Fin d → ℤ) :
    torusSinCoeff (unstackL2 T_in d d_u t V) k =
      channelBlockProj T_in d_u t (torusSinCoeff V k) := by
  rw [unstackL2_def, torusSinCoeff_congr_ae ((channelBlockProj T_in d_u t).coeFn_compLpL V),
    torusSinCoeff_comp_clm _ ((Lp.memLp V).integrable one_le_two)]

/-- **History-window isometric equivalence** identifying an $\ell^2$-stacked tuple of `T_in`
Sobolev fields in $H^s(\mathbb{T}^d; \mathbb{R}^{d_u})$ with a single field in
$H^s(\mathbb{T}^d; \mathbb{R}^{T_{\mathrm{in}} d_u})$ via `finProdFinEquiv`. -/
def historyEquiv (T_in d d_u : ℕ) (s : ℝ) :
    PiLp 2 (fun _ : Fin T_in ↦ PeriodicEuclideanSobolev d s d_u) ≃ₗᵢ[ℝ]
      PeriodicEuclideanSobolev d s (T_in * d_u) where
  toFun U :=
    ⟨stackL2 T_in d d_u (fun t ↦ (U t).val), by
      rw [memPeriodicVectorSobolev_iff]
      have hsum : Summable fun k : Fin d → ℤ ↦
          ∑ t : Fin T_in, (1 + torusFreqSq k) ^ s *
            (‖torusCosCoeff (U t).val k‖ ^ 2 + ‖torusSinCoeff (U t).val k‖ ^ 2) :=
        summable_sum fun t _ ↦ (memPeriodicVectorSobolev_iff s (U t).val).1 (U t).mem
      refine hsum.congr fun k ↦ ?_
      rw [torusCosCoeff_stackL2, torusSinCoeff_stackL2, norm_sum_channelBlockIncl_sq,
        norm_sum_channelBlockIncl_sq, ← Finset.sum_add_distrib, Finset.mul_sum]⟩
  invFun V := WithLp.toLp 2 fun t : Fin T_in ↦
    ⟨unstackL2 T_in d d_u t V.val, by
      rw [memPeriodicVectorSobolev_iff]
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (one_add_torusFreqSq_rpow_pos s k).le (by positivity))
        (fun k ↦ ?_) ((memPeriodicVectorSobolev_iff s V.val).1 V.mem)
      rw [torusCosCoeff_unstackL2, torusSinCoeff_unstackL2]
      have h1 : ‖channelBlockProj T_in d_u t (torusCosCoeff V.val k)‖ ≤
          ‖torusCosCoeff V.val k‖ :=
        ((channelBlockProj T_in d_u t).le_of_opNorm_le
          (LinearMap.mkContinuous_norm_le _ zero_le_one _) (torusCosCoeff V.val k)).trans_eq
          (one_mul _)
      have h2 : ‖channelBlockProj T_in d_u t (torusSinCoeff V.val k)‖ ≤
          ‖torusSinCoeff V.val k‖ :=
        ((channelBlockProj T_in d_u t).le_of_opNorm_le
          (LinearMap.mkContinuous_norm_le _ zero_le_one _) (torusSinCoeff V.val k)).trans_eq
          (one_mul _)
      exact mul_le_mul_of_nonneg_left
        (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
          (pow_le_pow_left₀ (norm_nonneg _) h2 2))
        (one_add_torusFreqSq_rpow_pos s k).le⟩
  left_inv U := by
    ext t : 1
    refine eq_of_torusCoeff_eq (fun k ↦ ?_) (fun k ↦ ?_)
    · change torusCosCoeff (unstackL2 T_in d d_u t (stackL2 T_in d d_u fun t' ↦ (U t').val)) k = _
      rw [torusCosCoeff_unstackL2, torusCosCoeff_stackL2, map_sum]
      simp_rw [channelBlockProj_incl]
      simp
    · change torusSinCoeff (unstackL2 T_in d d_u t (stackL2 T_in d d_u fun t' ↦ (U t').val)) k = _
      rw [torusSinCoeff_unstackL2, torusSinCoeff_stackL2, map_sum]
      simp_rw [channelBlockProj_incl]
      simp
  right_inv V := by
    refine eq_of_torusCoeff_eq (fun k ↦ ?_) (fun k ↦ ?_)
    · change torusCosCoeff (stackL2 T_in d d_u fun t ↦ unstackL2 T_in d d_u t V.val) k = _
      rw [torusCosCoeff_stackL2]
      simp_rw [torusCosCoeff_unstackL2]
      exact sum_channelBlockIncl_proj T_in d_u (torusCosCoeff V.val k)
    · change torusSinCoeff (stackL2 T_in d d_u fun t ↦ unstackL2 T_in d d_u t V.val) k = _
      rw [torusSinCoeff_stackL2]
      simp_rw [torusSinCoeff_unstackL2]
      exact sum_channelBlockIncl_proj T_in d_u (torusSinCoeff V.val k)
  map_add' U₁ U₂ := by
    apply PeriodicVectorSobolev.ext
    change stackL2 T_in d d_u (fun t ↦ (U₁ t + U₂ t).val) =
      stackL2 T_in d d_u (fun t ↦ (U₁ t).val) + stackL2 T_in d d_u (fun t ↦ (U₂ t).val)
    simp only [stackL2_def, val_add, map_add, Finset.sum_add_distrib]
  map_smul' c U := by
    apply PeriodicVectorSobolev.ext
    change stackL2 T_in d d_u (fun t ↦ (c • U t).val) =
      c • stackL2 T_in d d_u (fun t ↦ (U t).val)
    simp only [stackL2_def, val_smul, map_smul, Finset.smul_sum]
  norm_map' U := by
    have hmem : MemPeriodicVectorSobolev s
        (stackL2 T_in d d_u fun t ↦ (U t).val) := by
      rw [memPeriodicVectorSobolev_iff]
      have hsum : Summable fun k : Fin d → ℤ ↦
          ∑ t : Fin T_in, (1 + torusFreqSq k) ^ s *
            (‖torusCosCoeff (U t).val k‖ ^ 2 + ‖torusSinCoeff (U t).val k‖ ^ 2) :=
        summable_sum fun t _ ↦ (memPeriodicVectorSobolev_iff s (U t).val).1 (U t).mem
      refine hsum.congr fun k ↦ ?_
      rw [torusCosCoeff_stackL2, torusSinCoeff_stackL2, norm_sum_channelBlockIncl_sq,
        norm_sum_channelBlockIncl_sq, ← Finset.sum_add_distrib, Finset.mul_sum]
    let V : PeriodicEuclideanSobolev d s (T_in * d_u) :=
      ⟨stackL2 T_in d d_u (fun t ↦ (U t).val), hmem⟩
    have hsq : ‖V‖ ^ 2 = ‖U‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hsum := hasSum_sum fun t (_ : t ∈ Finset.univ) ↦ hasSum_norm_sq (U t)
      refine (hasSum_norm_sq V).unique (hsum.congr_fun fun k ↦ ?_)
      rw [torusCosCoeff_stackL2, torusSinCoeff_stackL2, norm_sum_channelBlockIncl_sq,
        norm_sum_channelBlockIncl_sq, ← Finset.sum_add_distrib, Finset.mul_sum]
    change ‖V‖ = ‖U‖
    nlinarith [norm_nonneg V, norm_nonneg U]

/-- Underlying `L²` value of `historyEquiv`. -/
@[simp, grind =]
theorem val_historyEquiv (T_in d d_u : ℕ) (s : ℝ)
    (U : PiLp 2 (fun _ : Fin T_in ↦ PeriodicEuclideanSobolev d s d_u)) :
    (historyEquiv T_in d d_u s U).val = stackL2 T_in d d_u (fun t ↦ (U t).val) := by
  rfl

/-- Definitional unfolding of `historyEquiv` into a sum of channel-block inclusions. -/
theorem historyEquiv_def (T_in d d_u : ℕ) (s : ℝ)
    (U : PiLp 2 (fun _ : Fin T_in ↦ PeriodicEuclideanSobolev d s d_u)) :
    (historyEquiv T_in d d_u s U).val =
      ∑ t : Fin T_in, (channelBlockIncl T_in d_u t).compLpL 2 volume (U t).val := by
  rfl

/-- Underlying `L²` value of each frame extracted by `(historyEquiv T_in d d_u s).symm`. -/
@[simp, grind =]
theorem val_historyEquiv_symm_apply (T_in d d_u : ℕ) (s : ℝ)
    (V : PeriodicEuclideanSobolev d s (T_in * d_u)) (t : Fin T_in) :
    ((historyEquiv T_in d d_u s).symm V t).val = unstackL2 T_in d d_u t V.val := by
  rfl

/-- Squared-norm decomposition of `historyEquiv`:
`‖historyEquiv T_in d d_u s U‖ ^ 2 = ∑ i, ‖U i‖ ^ 2`. -/
theorem norm_historyEquiv_sq (T_in d d_u : ℕ) (s : ℝ)
    (U : PiLp 2 (fun _ : Fin T_in ↦ PeriodicEuclideanSobolev d s d_u)) :
    ‖historyEquiv T_in d d_u s U‖ ^ 2 = ∑ i : Fin T_in, ‖U i‖ ^ 2 := by
  rw [(historyEquiv T_in d d_u s).norm_map, PiLp.norm_sq_eq_of_L2]

/-- Continuous linear extraction of the terminal history frame `⟨T_in - 1, _⟩` from a stacked
field `U : PeriodicEuclideanSobolev d s (T_in * d_u)` when `1 ≤ T_in`. -/
def recentStateCLM (T_in d d_u : ℕ) (s : ℝ) (hT : 1 ≤ T_in) :
    PeriodicEuclideanSobolev d s (T_in * d_u) →L[ℝ] PeriodicEuclideanSobolev d s d_u :=
  (PiLp.proj 2 (fun _ : Fin T_in ↦ PeriodicEuclideanSobolev d s d_u)
    ⟨T_in - 1, Nat.sub_lt hT zero_lt_one⟩).comp
    (historyEquiv T_in d d_u s).symm.toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `recentStateCLM`. -/
theorem recentStateCLM_def (T_in d d_u : ℕ) (s : ℝ) (hT : 1 ≤ T_in)
    (U : PeriodicEuclideanSobolev d s (T_in * d_u)) :
    recentStateCLM T_in d d_u s hT U =
      (historyEquiv T_in d d_u s).symm U ⟨T_in - 1, Nat.sub_lt hT zero_lt_one⟩ := by
  rfl

/-- Underlying `L²` value of `recentStateCLM`. -/
@[simp, grind =]
theorem val_recentStateCLM (T_in d d_u : ℕ) (s : ℝ) (hT : 1 ≤ T_in)
    (U : PeriodicEuclideanSobolev d s (T_in * d_u)) :
    (recentStateCLM T_in d d_u s hT U).val =
      unstackL2 T_in d d_u ⟨T_in - 1, Nat.sub_lt hT zero_lt_one⟩ U.val := by
  rfl

/-- Evaluation of `recentStateCLM` on a stacked history tuple `historyEquiv ... U`. -/
@[simp, grind =]
theorem recentStateCLM_historyEquiv (T_in d d_u : ℕ) (s : ℝ) (hT : 1 ≤ T_in)
    (U : PiLp 2 (fun _ : Fin T_in ↦ PeriodicEuclideanSobolev d s d_u)) :
    recentStateCLM T_in d d_u s hT (historyEquiv T_in d d_u s U) =
      U ⟨T_in - 1, Nat.sub_lt hT zero_lt_one⟩ := by
  simp [recentStateCLM_def]

/-- `recentStateCLM` is contractive: `‖recentStateCLM T_in d d_u s hT U‖ ≤ ‖U‖`. -/
theorem norm_recentStateCLM_le_one (T_in d d_u : ℕ) (s : ℝ) (hT : 1 ≤ T_in)
    (U : PeriodicEuclideanSobolev d s (T_in * d_u)) :
    ‖recentStateCLM T_in d d_u s hT U‖ ≤ ‖U‖ := by
  rw [recentStateCLM_def]
  exact (PiLp.norm_apply_le ((historyEquiv T_in d d_u s).symm U)
    ⟨T_in - 1, Nat.sub_lt hT zero_lt_one⟩).trans_eq
    ((historyEquiv T_in d d_u s).symm.norm_map U)

/-- Operator-norm bound `‖recentStateCLM T_in d d_u s hT‖ ≤ 1`. -/
theorem opNorm_recentStateCLM_le_one (T_in d d_u : ℕ) (s : ℝ) (hT : 1 ≤ T_in) :
    ‖recentStateCLM T_in d d_u s hT‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun U ↦ by
    rw [one_mul]; exact norm_recentStateCLM_le_one T_in d d_u s hT U

end HistoryStacking

/-! ### 2. Smooth Torus Embedding `ofSmooth` and Quantitative `C^k` Norm Bound -/

section SmoothEmbedding

/-- Differentiation order `d + ⌈max 0 s⌉₊ + 1` guaranteeing `H^s` summability of `C^k` lifts. -/
def smoothOrder (d : ℕ) (s : ℝ) : ℕ :=
  d + Nat.ceil (max 0 s) + 1

/-- Definitional unfolding of `smoothOrder`. -/
theorem smoothOrder_def (d : ℕ) (s : ℝ) :
    smoothOrder d s = d + Nat.ceil (max 0 s) + 1 := by
  rfl

/-- A torus function whose $\mathbb{Z}^d$-periodic lift to $\mathbb{R}^d$ is smooth is
continuous. -/
theorem continuous_of_contDiff_lift {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : UnitAddTorus (Fin d) → E}
    (hf : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ f (fun i ↦ (x i : UnitAddCircle))) :
    Continuous f :=
  (TauCeti.UnitAddTorus.isOpenQuotientMap_coe (d := Fin d)).isQuotientMap.continuous_iff.2
    hf.continuous

/-- Every continuous function on `UnitAddTorus (Fin d)` into a normed group belongs to `L²`. -/
theorem memLp_of_continuous_torus {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin d) → E} (hfc : Continuous f) :
    MemLp f 2 (volume : Measure (UnitAddTorus (Fin d))) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hfc.continuousOn
  exact MemLp.of_bound hfc.aestronglyMeasurable B
    (Eventually.of_forall fun z ↦ hB z (mem_univ z))

private theorem innerComplexCLM_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : ‖u‖ = 1) :
    ‖Complex.ofRealCLM.comp (innerSL ℝ u)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
      innerSL_apply_apply]
    simpa only [Real.norm_eq_abs, hu, one_mul] using abs_real_inner_le_norm u v

private theorem mFourierCoeff_inner_eq_torusCoeff {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : UnitAddTorus (Fin d) → E} (hfc : Continuous f)
    (u : E) (n : Fin d → ℤ) :
    mFourierCoeff (fun z ↦ ((⟪u, f z⟫_ℝ : ℝ) : ℂ)) n =
      ((⟪u, torusCosCoeff f n⟫_ℝ : ℝ) : ℂ) + ((⟪u, torusSinCoeff f n⟫_ℝ : ℝ) : ℂ) * I := by
  have hf_int : Integrable f volume := (memLp_of_continuous_torus hfc).integrable one_le_two
  let pu : E →L[ℝ] ℝ := innerSL ℝ u
  have hp_cos : ⟪u, torusCosCoeff f n⟫_ℝ = torusCosCoeff (fun z ↦ ⟪u, f z⟫_ℝ) n :=
    (torusCosCoeff_comp_clm pu hf_int n).symm
  have hp_sin : ⟪u, torusSinCoeff f n⟫_ℝ = torusSinCoeff (fun z ↦ ⟪u, f z⟫_ℝ) n :=
    (torusSinCoeff_comp_clm pu hf_int n).symm
  rw [hp_cos, hp_sin, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    torusCosCoeff_def, torusSinCoeff_def]
  have hint_u : Integrable (fun z ↦ ⟪u, f z⟫_ℝ) volume := pu.integrable_comp hf_int
  have h1 : Integrable (fun z : UnitAddTorus (Fin d) ↦ (mFourier (-n) z).re * ⟪u, f z⟫_ℝ) volume :=
    hint_u.bdd_mul (Complex.continuous_re.comp (mFourier (-n)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun z ↦
        (Complex.abs_re_le_norm _).trans (norm_mFourier_apply (-n) z).le)
  have h2 : Integrable (fun z : UnitAddTorus (Fin d) ↦ (mFourier (-n) z).im * ⟪u, f z⟫_ℝ) volume :=
    hint_u.bdd_mul (Complex.continuous_im.comp (mFourier (-n)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun z ↦
        (Complex.abs_im_le_norm _).trans (norm_mFourier_apply (-n) z).le)
  have hfun : (fun z : UnitAddTorus (Fin d) ↦ mFourier (-n) z • ((⟪u, f z⟫_ℝ : ℝ) : ℂ)) =
      fun z ↦ Complex.ofRealCLM ((mFourier (-n) z).re * ⟪u, f z⟫_ℝ) +
        Complex.ofRealCLM ((mFourier (-n) z).im * ⟪u, f z⟫_ℝ) * I := by
    funext z; apply Complex.ext <;> simp [smul_eq_mul, Complex.ofRealCLM_apply]
  rw [hfun, integral_add (Complex.ofRealCLM.integrable_comp h1)
    ((Complex.ofRealCLM.integrable_comp h2).mul_const I), integral_mul_const,
    Complex.ofRealCLM.integral_comp_comm h1, Complex.ofRealCLM.integral_comp_comm h2]
  simp only [Complex.ofRealCLM_apply, smul_eq_mul]

private theorem smooth_mode_majorant {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (s : ℝ) :
    let k := smoothOrder d s
    let sPos := max (0 : ℝ) s
    let A : ℝ :=
      (Module.finrank ℝ E : ℝ) * ((2 * Real.pi) ^ (2 * k))⁻¹ * (1 + (d : ℝ)) ^ sPos
    Summable (fun n : Fin d → ℤ ↦ ‖n‖ ^ (2 * sPos - 2 * (k : ℝ))) ∧
      0 ≤ A ∧
      ∀ (f : UnitAddTorus (Fin d) → E),
        (ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ f (fun i ↦ (x i : UnitAddCircle))) →
        ∀ {M₀ Mₖ : ℝ},
        (∀ x : Fin d → ℝ, ‖f (fun i ↦ (x i : UnitAddCircle))‖ ≤ M₀) →
        (∀ x : Fin d → ℝ,
          ‖iteratedFDeriv ℝ k (fun y : Fin d → ℝ ↦ f (fun i ↦ (y i : UnitAddCircle))) x‖ ≤ Mₖ) →
        0 ≤ M₀ ∧ 0 ≤ Mₖ ∧
        (∀ n : Fin d → ℤ,
          (1 + torusFreqSq n) ^ s * (‖torusCosCoeff f n‖ ^ 2 + ‖torusSinCoeff f n‖ ^ 2) ≤
            (if n = 0 then M₀ ^ 2 else 0) +
              A * Mₖ ^ 2 * ‖n‖ ^ (2 * sPos - 2 * (k : ℝ))) := by
  intro k sPos A
  have hsPos_le : sPos ≤ (Nat.ceil sPos : ℝ) := Nat.le_ceil sPos
  have hk_gt : (k : ℝ) ≥ (d : ℝ) + sPos + 1 := by
    have : (k : ℝ) = (d : ℝ) + (Nat.ceil sPos : ℝ) + 1 := by simp [k, smoothOrder_def, sPos]
    linarith
  have hexp_lt : 2 * sPos - 2 * (k : ℝ) < -(Fintype.card (Fin d) : ℝ) := by
    rw [Fintype.card_fin]
    linarith
  have hsum_pow : Summable fun n : Fin d → ℤ ↦ ‖n‖ ^ (2 * sPos - 2 * (k : ℝ)) :=
    TauCeti.summable_pi_int_norm_rpow _ hexp_lt
  have hA_nonneg : 0 ≤ A := by positivity
  refine ⟨hsum_pow, hA_nonneg, fun f hf {M₀ Mₖ} hM₀ hMₖ ↦ ?_⟩
  let F : (Fin d → ℝ) → E := fun y ↦ f (fun i ↦ (y i : UnitAddCircle))
  have hM₀_nonneg : 0 ≤ M₀ := (norm_nonneg (F 0)).trans (hM₀ 0)
  have hMₖ_nonneg : 0 ≤ Mₖ := (norm_nonneg (iteratedFDeriv ℝ k F 0)).trans (hMₖ 0)
  have hfc : Continuous f := continuous_of_contDiff_lift hf
  refine ⟨hM₀_nonneg, hMₖ_nonneg, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    have hf_bound (z : UnitAddTorus (Fin d)) : ‖f z‖ ≤ M₀ := by
      obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
      exact hM₀ x
    have hcos0 : ‖torusCosCoeff f 0‖ ≤ M₀ := by
      rw [torusCosCoeff_zero]
      exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hf_bound)).trans_eq (by simp)
    have hsq0 : ‖torusCosCoeff f 0‖ ^ 2 ≤ M₀ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcos0 2
    have htail_nonneg : 0 ≤ A * Mₖ ^ 2 * (0 : ℝ) ^ (2 * sPos - 2 * (k : ℝ)) :=
      mul_nonneg (mul_nonneg hA_nonneg (sq_nonneg Mₖ)) (Real.rpow_nonneg le_rfl _)
    simp only [↓reduceIte, torusFreqSq_zero, add_zero, Real.one_rpow, torusSinCoeff_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_mul]
    exact hsq0.trans (le_add_of_nonneg_right htail_nonneg)
  · simp only [hn, ↓reduceIte, zero_add]
    have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
    have hn_ge_one : 1 ≤ ‖n‖ := by
      obtain ⟨i, hi⟩ : ∃ i : Fin d, n i ≠ 0 := by
        by_contra h; push Not at h; exact hn (funext h)
      calc
        (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
        _ = ‖n i‖ := (Int.norm_eq_abs (n i)).symm
        _ ≤ ‖n‖ := norm_le_pi_norm n i
    have hfreq_le : 1 + torusFreqSq n ≤ (1 + (d : ℝ)) * ‖n‖ ^ 2 := by
      have hsum_le : torusFreqSq n ≤ (d : ℝ) * ‖n‖ ^ 2 := by
        rw [torusFreqSq_def]
        calc
          ∑ i : Fin d, (n i : ℝ) ^ 2
              ≤ ∑ _i : Fin d, ‖n‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [← sq_abs (n i : ℝ), ← Int.norm_eq_abs]
                exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm n i) 2
          _ = (d : ℝ) * ‖n‖ ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : (1 : ℝ) ≤ ‖n‖ ^ 2 := by nlinarith
      linarith
    have hw_le : (1 + torusFreqSq n) ^ s ≤ (1 + (d : ℝ)) ^ sPos * ‖n‖ ^ (2 * sPos) := by
      calc
        (1 + torusFreqSq n) ^ s
            ≤ (1 + torusFreqSq n) ^ sPos :=
              one_add_torusFreqSq_rpow_mono (le_max_right 0 s) n
        _ ≤ ((1 + (d : ℝ)) * ‖n‖ ^ 2) ^ sPos :=
              Real.rpow_le_rpow (one_add_torusFreqSq_pos n).le hfreq_le (le_max_left 0 s)
        _ = (1 + (d : ℝ)) ^ sPos * ‖n‖ ^ (2 * sPos) := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ‖n‖ 2,
                ← Real.rpow_mul hn_pos.le]
              ring_nf
    let b := stdOrthonormalBasis ℝ E
    have hdecay_j (j : Fin (Module.finrank ℝ E)) :
        (2 * Real.pi * ‖n‖) ^ k * ‖mFourierCoeff (fun z ↦ ((⟪b j, f z⟫_ℝ : ℝ) : ℂ)) n‖ ≤ Mₖ := by
      let φ : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ (b j))
      have hφF :
          ContDiff ℝ k
            (fun x : Fin d → ℝ ↦ ((⟪b j, f (fun i ↦ (x i : UnitAddCircle))⟫_ℝ : ℝ) : ℂ)) :=
        (φ.contDiff.comp hf).of_le (mod_cast le_top)
      refine TauCeti.UnitAddTorus.pow_mul_norm_mFourierCoeff_le hφF (fun x ↦ ?_) n
      have hcomp :
          (fun y : Fin d → ℝ ↦ ((⟪b j, f (fun i ↦ (y i : UnitAddCircle))⟫_ℝ : ℝ) : ℂ)) =
            φ ∘ F := rfl
      rw [hcomp, φ.iteratedFDeriv_comp_left hf.contDiffAt (mod_cast le_top)]
      calc
        ‖φ.compContinuousMultilinearMap (iteratedFDeriv ℝ k F x)‖
            ≤ ‖φ‖ * ‖iteratedFDeriv ℝ k F x‖ := φ.norm_compContinuousMultilinearMap_le _
        _ ≤ 1 * Mₖ := mul_le_mul (innerComplexCLM_norm_le (b.orthonormal.1 j)) (hMₖ x)
              (norm_nonneg _) zero_le_one
        _ = Mₖ := one_mul Mₖ
    have hcoeff_sq : ‖torusCosCoeff f n‖ ^ 2 + ‖torusSinCoeff f n‖ ^ 2 ≤
        (Module.finrank ℝ E : ℝ) * ((2 * Real.pi) ^ (2 * k))⁻¹ * Mₖ ^ 2 * ‖n‖ ^ (-(2 * (k : ℝ))) :=
      by
        have hparseval (v : E) : ‖v‖ ^ 2 = ∑ j : Fin (Module.finrank ℝ E), ‖⟪b j, v⟫_ℝ‖ ^ 2 := by
          have h1 := (b.repr.norm_map v).symm
          rw [← sq_eq_sq₀ (norm_nonneg v) (norm_nonneg (b.repr v))] at h1
          rw [h1, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [b.repr_apply_apply]
        rw [hparseval (torusCosCoeff f n), hparseval (torusSinCoeff f n), ← Finset.sum_add_distrib]
        have hpt (j : Fin (Module.finrank ℝ E)) :
            ‖⟪b j, torusCosCoeff f n⟫_ℝ‖ ^ 2 + ‖⟪b j, torusSinCoeff f n⟫_ℝ‖ ^ 2 ≤
              ((2 * Real.pi) ^ (2 * k))⁻¹ * Mₖ ^ 2 * ‖n‖ ^ (-(2 * (k : ℝ))) := by
          have hcj : ‖⟪b j, torusCosCoeff f n⟫_ℝ‖ ^ 2 + ‖⟪b j, torusSinCoeff f n⟫_ℝ‖ ^ 2 =
              ‖mFourierCoeff (fun z ↦ ((⟪b j, f z⟫_ℝ : ℝ) : ℂ)) n‖ ^ 2 := by
            rw [mFourierCoeff_inner_eq_torusCoeff hfc (b j) n, Complex.sq_norm,
              Complex.normSq_apply]
            simp [Real.norm_eq_abs, sq]
          rw [hcj]
          have hsq := pow_le_pow_left₀ (by positivity) (hdecay_j j) 2
          have hrew :
              ((2 * Real.pi * ‖n‖) ^ k *
                  ‖mFourierCoeff (fun z ↦ ((⟪b j, f z⟫_ℝ : ℝ) : ℂ)) n‖) ^ 2 =
                (2 * Real.pi) ^ (2 * k) * ‖n‖ ^ (2 * k) *
                  ‖mFourierCoeff (fun z ↦ ((⟪b j, f z⟫_ℝ : ℝ) : ℂ)) n‖ ^ 2 := by
            have h1 : ((2 * Real.pi) ^ k) ^ 2 = (2 * Real.pi) ^ (2 * k) := by
              rw [← pow_mul, mul_comm k 2]
            have h2 : (‖n‖ ^ k) ^ 2 = ‖n‖ ^ (2 * k) := by
              rw [← pow_mul, mul_comm k 2]
            rw [mul_pow, mul_pow, mul_pow, h1, h2]
          rw [hrew] at hsq
          have hpow_inv : ‖n‖ ^ (-(2 * (k : ℝ))) = (‖n‖ ^ (2 * k))⁻¹ := by
            rw [Real.rpow_neg hn_pos.le]
            exact congrArg Inv.inv (by exact_mod_cast Real.rpow_natCast ‖n‖ (2 * k))
          rw [hpow_inv]
          have hpos1 : 0 < (2 * Real.pi) ^ (2 * k) := by positivity
          have hpos2 : 0 < ‖n‖ ^ (2 * k) := by positivity
          rw [mul_comm (((2 * Real.pi) ^ (2 * k))⁻¹ * Mₖ ^ 2), ← div_eq_inv_mul,
            le_div_iff₀ hpos2, mul_comm _ (‖n‖ ^ (2 * k)), ← div_eq_inv_mul, le_div_iff₀ hpos1]
          linarith
        calc
          ∑ j : Fin (Module.finrank ℝ E),
              (‖⟪b j, torusCosCoeff f n⟫_ℝ‖ ^ 2 + ‖⟪b j, torusSinCoeff f n⟫_ℝ‖ ^ 2)
              ≤ ∑ _j : Fin (Module.finrank ℝ E),
                  ((2 * Real.pi) ^ (2 * k))⁻¹ * Mₖ ^ 2 * ‖n‖ ^ (-(2 * (k : ℝ))) :=
                Finset.sum_le_sum fun j _ ↦ hpt j
          _ = (Module.finrank ℝ E : ℝ) * ((2 * Real.pi) ^ (2 * k))⁻¹ * Mₖ ^ 2 *
                ‖n‖ ^ (-(2 * (k : ℝ))) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc
      (1 + torusFreqSq n) ^ s * (‖torusCosCoeff f n‖ ^ 2 + ‖torusSinCoeff f n‖ ^ 2)
          ≤ ((1 + (d : ℝ)) ^ sPos * ‖n‖ ^ (2 * sPos)) *
              ((Module.finrank ℝ E : ℝ) * ((2 * Real.pi) ^ (2 * k))⁻¹ * Mₖ ^ 2 *
                ‖n‖ ^ (-(2 * (k : ℝ)))) :=
            mul_le_mul hw_le hcoeff_sq (by positivity) (by positivity)
      _ = A * Mₖ ^ 2 * (‖n‖ ^ (2 * sPos) * ‖n‖ ^ (-(2 * (k : ℝ)))) := by dsimp only [A]; ring
      _ = A * Mₖ ^ 2 * ‖n‖ ^ (2 * sPos - 2 * (k : ℝ)) := by
            rw [← Real.rpow_add hn_pos, sub_eq_add_neg]

/-- Every torus function with a $C^\infty$ $\mathbb{Z}^d$-periodic lift belongs to
`MemPeriodicVectorSobolev s` for every `s : ℝ`. -/
theorem memPeriodicVectorSobolev_of_smooth {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (s : ℝ)
    (f : UnitAddTorus (Fin d) → E)
    (hf : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ f (fun i ↦ (x i : UnitAddCircle))) :
    MemPeriodicVectorSobolev s
      ((memLp_of_continuous_torus (continuous_of_contDiff_lift hf)).toLp f) := by
  have hfc : Continuous f := continuous_of_contDiff_lift hf
  have hmemLp : MemLp f 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    memLp_of_continuous_torus hfc
  rw [memPeriodicVectorSobolev_iff]
  let k := smoothOrder d s
  obtain ⟨hsum_pow, _, hmaj⟩ := smooth_mode_majorant (d := d) (E := E) s
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hfc.continuousOn
  have hper : ∀ m' : Fin d → ℤ,
      Function.Periodic (fun x : Fin d → ℝ ↦ f (fun i ↦ (x i : UnitAddCircle)))
        (fun i ↦ (m' i : ℝ)) :=
    TauCeti.UnitAddTorus.periodic_comp_coe f
  obtain ⟨gₖ, hgₖc, hgₖ⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq
    (hf.continuous_iteratedFDeriv (mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
    (fun m' ↦ Function.Periodic.iteratedFDeriv (hper m') k)
  obtain ⟨Mₖ, hMₖ⟩ := isCompact_univ.exists_bound_of_continuousOn hgₖc.continuousOn
  obtain ⟨_, _, hpt⟩ := hmaj f hf
    (fun x ↦ hM₀ _ (mem_univ _))
    (fun x ↦ by rw [← hgₖ x]; exact hMₖ _ (mem_univ _))
  have hdom : Summable fun n : Fin d → ℤ ↦
      (if n = 0 then M₀ ^ 2 else 0) +
        ((Module.finrank ℝ E : ℝ) * ((2 * Real.pi) ^ (2 * k))⁻¹ * (1 + (d : ℝ)) ^ max (0 : ℝ) s) *
          Mₖ ^ 2 * ‖n‖ ^ (2 * max (0 : ℝ) s - 2 * (k : ℝ)) :=
    (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn]).add
      (hsum_pow.mul_left _)
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (one_add_torusFreqSq_rpow_pos s n).le (by positivity))
    (fun n ↦ ?_) hdom
  rw [torusCosCoeff_congr_ae (MemLp.coeFn_toLp hmemLp) n,
    torusSinCoeff_congr_ae (MemLp.coeFn_toLp hmemLp) n]
  exact hpt n

/-- Construct an element of `PeriodicVectorSobolev d s E` from a function
`f : UnitAddTorus (Fin d) → E` whose $\mathbb{Z}^d$-periodic lift to `Fin d → ℝ` is $C^\infty$. -/
def ofSmooth {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (s : ℝ) (f : UnitAddTorus (Fin d) → E)
    (hf : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ f (fun i ↦ (x i : UnitAddCircle))) :
    PeriodicVectorSobolev d s E :=
  ⟨(memLp_of_continuous_torus (continuous_of_contDiff_lift hf)).toLp f,
    memPeriodicVectorSobolev_of_smooth s f hf⟩

/-- Definitional `L²` value of `ofSmooth s f hf`. -/
theorem val_ofSmooth {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (s : ℝ) (f : UnitAddTorus (Fin d) → E)
    (hf : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ f (fun i ↦ (x i : UnitAddCircle))) :
    (ofSmooth s f hf).val =
      (memLp_of_continuous_torus (continuous_of_contDiff_lift hf)).toLp f := by
  rfl

/-- `(ofSmooth s f hf).val` agrees with `f` almost everywhere on `UnitAddTorus (Fin d)`. -/
theorem coeFn_ofSmooth {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (s : ℝ) (f : UnitAddTorus (Fin d) → E)
    (hf : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ f (fun i ↦ (x i : UnitAddCircle))) :
    ((ofSmooth s f hf).val : UnitAddTorus (Fin d) → E) =ᵐ[volume] f :=
  MemLp.coeFn_toLp (memLp_of_continuous_torus (continuous_of_contDiff_lift hf))

/-- Cosine Fourier coefficients of `ofSmooth s f hf` coincide with those of `f`. -/
@[simp, grind =]
theorem torusCosCoeff_ofSmooth {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (s : ℝ)
    (f : UnitAddTorus (Fin d) → E)
    (hf : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ f (fun i ↦ (x i : UnitAddCircle)))
    (k : Fin d → ℤ) :
    torusCosCoeff (ofSmooth s f hf).val k = torusCosCoeff f k :=
  torusCosCoeff_congr_ae (coeFn_ofSmooth s f hf) k

/-- Sine Fourier coefficients of `ofSmooth s f hf` coincide with those of `f`. -/
@[simp, grind =]
theorem torusSinCoeff_ofSmooth {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (s : ℝ)
    (f : UnitAddTorus (Fin d) → E)
    (hf : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ f (fun i ↦ (x i : UnitAddCircle)))
    (k : Fin d → ℤ) :
    torusSinCoeff (ofSmooth s f hf).val k = torusSinCoeff f k :=
  torusSinCoeff_congr_ae (coeFn_ofSmooth s f hf) k

/-- **Quantitative `C^k` Sobolev norm bound**: for every `d : ℕ`, `s : ℝ`, and finite-dimensional
real inner-product space `E`, there exist a differentiation order `k : ℕ` and a constant `C > 0`
such that every smooth $\mathbb{Z}^d$-periodic field `f : UnitAddTorus (Fin d) → E` bounded by `M₀`
with `k`-th derivative bounded by `Mₖ` satisfies `‖ofSmooth s f hf‖ ≤ C * (M₀ + Mₖ)`. -/
theorem exists_norm_ofSmooth_le (d : ℕ) (s : ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧
      ∀ (f : UnitAddTorus (Fin d) → E)
        (hf : ContDiff ℝ ∞ fun x : Fin d → ℝ ↦ f (fun i ↦ (x i : UnitAddCircle)))
        {M₀ Mₖ : ℝ},
        (∀ x : Fin d → ℝ, ‖f (fun i ↦ (x i : UnitAddCircle))‖ ≤ M₀) →
        (∀ x : Fin d → ℝ,
          ‖iteratedFDeriv ℝ k (fun y : Fin d → ℝ ↦ f (fun i ↦ (y i : UnitAddCircle))) x‖ ≤ Mₖ) →
        ‖ofSmooth s f hf‖ ≤ C * (M₀ + Mₖ) := by
  let k := smoothOrder d s
  let sPos := max (0 : ℝ) s
  let A : ℝ :=
    (Module.finrank ℝ E : ℝ) * ((2 * Real.pi) ^ (2 * k))⁻¹ * (1 + (d : ℝ)) ^ sPos
  obtain ⟨hsum_pow, hA_nonneg, hmaj⟩ := smooth_mode_majorant (d := d) (E := E) s
  let S : ℝ := ∑' n : Fin d → ℤ, ‖n‖ ^ (2 * sPos - 2 * (k : ℝ))
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun n ↦ Real.rpow_nonneg (norm_nonneg n) _
  let C : ℝ := Real.sqrt (1 + A * S)
  have hC_pos : 0 < C := Real.sqrt_pos.2 (by positivity)
  refine ⟨k, C, hC_pos, fun f hf {M₀ Mₖ} hM₀ hMₖ ↦ ?_⟩
  obtain ⟨hM₀_nonneg, hMₖ_nonneg, hpt⟩ := hmaj f hf hM₀ hMₖ
  have h0_sum : HasSum (fun n : Fin d → ℤ ↦ if n = 0 then M₀ ^ 2 else 0) (M₀ ^ 2) :=
    hasSum_ite_eq 0 (M₀ ^ 2)
  have htail_sum : HasSum
      (fun n : Fin d → ℤ ↦ A * Mₖ ^ 2 * ‖n‖ ^ (2 * sPos - 2 * (k : ℝ))) (A * Mₖ ^ 2 * S) :=
    hsum_pow.hasSum.mul_left (A * Mₖ ^ 2)
  have hsq_le : ‖ofSmooth s f hf‖ ^ 2 ≤ M₀ ^ 2 + A * Mₖ ^ 2 * S := by
    refine hasSum_le (fun n ↦ ?_) (hasSum_norm_sq (ofSmooth s f hf)) (h0_sum.add htail_sum)
    rw [torusCosCoeff_ofSmooth, torusSinCoeff_ofSmooth]
    exact hpt n
  have hquad : M₀ ^ 2 + A * Mₖ ^ 2 * S ≤ (C * (M₀ + Mₖ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + A * S)]
    nlinarith [mul_nonneg hM₀_nonneg hMₖ_nonneg, mul_nonneg hA_nonneg hS_nonneg, sq_nonneg M₀]
  have htot : ‖ofSmooth s f hf‖ ^ 2 ≤ (C * (M₀ + Mₖ)) ^ 2 := hsq_le.trans hquad
  nlinarith [norm_nonneg (ofSmooth s f hf), mul_nonneg hC_pos.le (add_nonneg hM₀_nonneg hMₖ_nonneg)]

end SmoothEmbedding

/-! ### 3. Compact Reverse-Embedding Sharpness -/

section ReverseSharpness

/-- **Reverse-inclusion compactness sharpness**: for `0 < d`, any nontrivial finite-dimensional
real inner-product space `E`, and any real orders `s₁ < s₂`, there exist a sequence
`wSeq : ℕ → PeriodicVectorSobolev d s₂ E` with `‖wSeq n‖ = √2` and its lower-order image
`uSeq n = toLower hlt.le (wSeq n) → 0` in `PeriodicVectorSobolev d s₁ E`, forming a nonempty
compact subset `K = insert 0 (Set.range uSeq) ⊆ PeriodicVectorSobolev d s₁ E` on which no map
`T : PeriodicVectorSobolev d s₁ E → PeriodicVectorSobolev d s₂ E` agreeing with the $L^2$-identity
along `K` is continuous on `K` or `LipschitzOnWith L T K` for any `L : ℝ≥0`. -/
theorem exists_compact_not_lipschitz_of_lt {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {s₁ s₂ : ℝ}
    (hd : 0 < d) (hlt : s₁ < s₂) :
    ∃ (uSeq : ℕ → PeriodicVectorSobolev d s₁ E)
      (wSeq : ℕ → PeriodicVectorSobolev d s₂ E),
      let K : Set (PeriodicVectorSobolev d s₁ E) := insert 0 (Set.range uSeq)
      (∀ n, toLower hlt.le (wSeq n) = uSeq n) ∧
      Tendsto uSeq atTop (𝓝 0) ∧
      (∀ n, ‖wSeq n‖ = Real.sqrt 2) ∧
      IsCompact K ∧
      ∀ (T : PeriodicVectorSobolev d s₁ E → PeriodicVectorSobolev d s₂ E),
        (∀ n, (T (uSeq n)).val = (wSeq n).val) → (T 0).val = 0 →
        ¬ ContinuousOn T K ∧ ∀ L : ℝ≥0, ¬ LipschitzOnWith L T K := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let e₀ : E := ‖v₀‖⁻¹ • v₀
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
    have h1 : ‖e₀‖ = 1 := by
      simp [e₀, norm_smul, inv_mul_cancel₀ hv₀_pos.ne']
    rw [h1, one_pow]
  let kSeq : ℕ → (Fin d → ℤ) := fun n ↦ Pi.single i₀ (n + 1 : ℤ)
  have hk_ne_neg (n : ℕ) : kSeq n ≠ -kSeq n := by
    intro h
    have hi := congrFun h i₀
    simp only [kSeq, Pi.neg_apply, Pi.single_eq_same] at hi
    omega
  let lam : ℕ → ℝ := fun n ↦ 1 + torusFreqSq (kSeq n)
  have hlam_pos (n : ℕ) : 0 < lam n := one_add_torusFreqSq_pos (kSeq n)
  let amp : ℕ → ℝ := fun n ↦ (lam n) ^ (-s₂ / 2)
  let cSeq (n : ℕ) : (Fin d → ℤ) → E :=
    fun k ↦ if k = kSeq n ∨ k = -kSeq n then amp n • e₀ else 0
  have hc_even (n : ℕ) (k : Fin d → ℤ) : cSeq n (-k) = cSeq n k := by
    have hiff : (-k = kSeq n ∨ -k = -kSeq n) ↔ (k = kSeq n ∨ k = -kSeq n) := by
      constructor <;> rintro (h | h)
      · exact Or.inr (neg_eq_iff_eq_neg.mp h)
      · exact Or.inl (neg_inj.mp h)
      · exact Or.inr (congrArg Neg.neg h)
      · exact Or.inl (by rw [h, neg_neg])
    simp only [cSeq, hiff]
  let S (n : ℕ) : Finset (Fin d → ℤ) := {kSeq n, -kSeq n}
  have hsum0 (n : ℕ) :
      Summable fun k : Fin d → ℤ ↦ ‖cSeq n k‖ ^ 2 + ‖(0 : E)‖ ^ 2 :=
    summable_of_ne_finset_zero (s := S n) fun k hk ↦ by
      have hk' : ¬ (k = kSeq n ∨ k = -kSeq n) := by simpa [S] using hk
      simp [cSeq, hk']
  have hsum_s2 (n : ℕ) : Summable fun k : Fin d → ℤ ↦
      (1 + torusFreqSq k) ^ s₂ * (‖cSeq n k‖ ^ 2 + ‖(0 : E)‖ ^ 2) :=
    summable_of_ne_finset_zero (s := S n) fun k hk ↦ by
      have hk' : ¬ (k = kSeq n ∨ k = -kSeq n) := by simpa [S] using hk
      simp [cSeq, hk']
  let wSeq : ℕ → PeriodicVectorSobolev d s₂ E := fun n ↦
    ofVectorFourierCoeffsOfL2 (cSeq n) 0 (hc_even n) (fun _ ↦ by simp) (hsum0 n) (hsum_s2 n)
  let uSeq : ℕ → PeriodicVectorSobolev d s₁ E := fun n ↦ toLower hlt.le (wSeq n)
  have hnorm_s (s : ℝ) (n : ℕ) (v : PeriodicVectorSobolev d s E) (hv : v.val = (wSeq n).val) :
      ‖v‖ ^ 2 = 2 * (lam n) ^ (s - s₂) := by
    rw [norm_sq_eq_tsum]
    have hsupp : ∀ k ∉ S n,
        (1 + torusFreqSq k) ^ s *
          (‖torusCosCoeff v.val k‖ ^ 2 + ‖torusSinCoeff v.val k‖ ^ 2) = 0 := by
      intro k hk
      have hk' : ¬ (k = kSeq n ∨ k = -kSeq n) := by simpa [S] using hk
      rw [hv, torusCosCoeff_ofVectorFourierCoeffsOfL2, torusSinCoeff_ofVectorFourierCoeffsOfL2]
      simp [cSeq, hk']
    rw [tsum_eq_sum hsupp, Finset.sum_pair (hk_ne_neg n)]
    rw [hv, torusCosCoeff_ofVectorFourierCoeffsOfL2, torusSinCoeff_ofVectorFourierCoeffsOfL2,
      torusCosCoeff_ofVectorFourierCoeffsOfL2, torusSinCoeff_ofVectorFourierCoeffsOfL2]
    have hamp_sq : ‖amp n • e₀‖ ^ 2 = (lam n) ^ (-s₂) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hlam_pos n).le _), mul_pow, he₀_norm,
        mul_one, ← Real.rpow_natCast, ← Real.rpow_mul (hlam_pos n).le]
      ring_nf
    simp only [cSeq, true_or, or_true, ↓reduceIte, Pi.zero_apply, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, torusFreqSq_neg, hamp_sq]
    change (lam n) ^ s * (lam n) ^ (-s₂) + (lam n) ^ s * (lam n) ^ (-s₂) = 2 * (lam n) ^ (s - s₂)
    rw [← Real.rpow_add (hlam_pos n), sub_eq_add_neg]
    ring
  have hw_norm (n : ℕ) : ‖wSeq n‖ = Real.sqrt 2 := by
    have hsq := hnorm_s s₂ n (wSeq n) rfl
    rw [sub_self, Real.rpow_zero, mul_one] at hsq
    rw [← Real.sqrt_sq (norm_nonneg (wSeq n)), hsq]
  have hu_tendsto : Tendsto uSeq atTop (𝓝 0) := by
    have hlam_eq (n : ℕ) : lam n = 1 + ((n : ℝ) + 1) ^ 2 := by
      dsimp only [lam]
      rw [torusFreqSq_def, Finset.sum_eq_single i₀]
      · simp [kSeq]
      · intro j _ hj
        simp [kSeq, Pi.single_eq_of_ne hj]
      · intro hi₀
        exact absurd (Finset.mem_univ i₀) hi₀
    have hsq_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa only [sq] using h1.atTop_mul_atTop₀ h1
    have hlam_top : Tendsto lam atTop atTop :=
      (Filter.tendsto_atTop_add_const_left _ 1 hsq_top).congr fun n ↦ (hlam_eq n).symm
    have hrpow_zero : Tendsto (fun n ↦ 2 * (lam n) ^ (s₁ - s₂)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp hlam_top).const_mul 2
          |>.congr fun n ↦ by rw [Function.comp_apply, neg_sub]
    have hnorm_zero : Tendsto (fun n ↦ ‖uSeq n‖) atTop (𝓝 0) := by
      have hu_sq : (fun n ↦ ‖uSeq n‖ ^ 2) = fun n ↦ 2 * (lam n) ^ (s₁ - s₂) :=
        funext fun n ↦ hnorm_s s₁ n (uSeq n) (val_toLower hlt.le (wSeq n))
      have hsq_tend : Tendsto (fun n ↦ Real.sqrt (‖uSeq n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp (hu_sq ▸ hrpow_zero)
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq_tend
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
  have hK_compact : IsCompact (insert (0 : PeriodicVectorSobolev d s₁ E) (Set.range uSeq)) :=
    hu_tendsto.isCompact_insert_range
  refine ⟨uSeq, wSeq, fun _ ↦ rfl, hu_tendsto, hw_norm, hK_compact, ?_⟩
  intro T hTu hT0
  have hnot_cont : ¬ ContinuousOn T (insert 0 (Set.range uSeq)) := by
    intro hcont
    have hseq : Tendsto (fun n ↦ T (uSeq n)) atTop (𝓝 (T 0)) :=
      (hcont.continuousWithinAt (mem_insert 0 _)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto
          (Eventually.of_forall fun n ↦ mem_insert_of_mem 0 ⟨n, rfl⟩))
    have hTu_eq (n : ℕ) : T (uSeq n) = wSeq n :=
      val_injective (hTu n)
    have hT0_eq : T 0 = 0 :=
      val_injective (by simpa only [val_zero] using hT0)
    have hnorm_lim : Tendsto (fun n ↦ ‖wSeq n‖) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n ↦ ‖T (uSeq n)‖) atTop (𝓝 ‖T 0‖) := hseq.norm
      simpa only [hTu_eq, hT0_eq, norm_zero] using hlim
    have hconst : Tendsto (fun _ : ℕ ↦ Real.sqrt 2) atTop (𝓝 (Real.sqrt 2)) := tendsto_const_nhds
    have heq : Real.sqrt 2 = 0 :=
      tendsto_nhds_unique (hconst.congr fun n ↦ (hw_norm n).symm) hnorm_lim
    linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
  exact ⟨hnot_cont, fun L hLip ↦ hnot_cont hLip.continuousOn⟩

end ReverseSharpness

end UnitAddTorus.PeriodicVectorSobolev
