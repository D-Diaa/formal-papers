/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.ProximalGradient

/-!
# Multi-Block Cyclic PALM and Spectral Safeguarded sPALM Convergence

Building on `PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic`, this module develops
cyclic multi-block `PALM` and curvilinear-Armijo safeguarded `sPALM` on `PiLp 2 E`, proving the
KL conditions (C1)–(C3), global finite-length convergence, `E₁ × E₂` specializations, and
`[Nontrivial]` quadratic witnesses.

## Main definitions

* `PaperLib.Optimization.blockCompositeObj`, `PaperLib.Optimization.blockUpdate`,
  `PaperLib.Optimization.blockSweepAfter`, `PaperLib.Optimization.IsBlockSPalmSeq`,
  `PaperLib.Optimization.IsBlockPalmSeq`, `PaperLib.Optimization.twoBlockFiber`,
  `PaperLib.Optimization.twoBlockEquiv`.

## Main results

* `PaperLib.Optimization.block_partial_descent_of_lipschitz`,
  `PaperLib.Optimization.IsBlockPalmSeq.isBlockSPalmSeq`,
  `PaperLib.Optimization.blockSPalm_sufficient_decrease`,
  `PaperLib.Optimization.blockSPalm_relative_error`,
  `PaperLib.Optimization.blockSPalm_subseq_tendsto`: partial descent and KL estimates (C1)–(C3).
* `PaperLib.Optimization.tendsto_of_isBlockSPalmSeq`,
  `PaperLib.Optimization.tendsto_of_isBlockPalmSeq`,
  `PaperLib.Optimization.tendsto_of_isBlockSPalmSeq_of_isSemialgebraicEReal`,
  `PaperLib.Optimization.tendsto_of_isBlockPalmSeq_of_isSemialgebraicEReal`,
  `PaperLib.Optimization.tendsto_of_isTwoBlockSPalmSeq`,
  `PaperLib.Optimization.tendsto_of_isTwoBlockPalmSeq`,
  `PaperLib.Optimization.exists_nontrivial_isBlockPalmSeq`,
  `PaperLib.Optimization.exists_nontrivial_not_isBlockSPalmSeq`: global convergence and witnesses.

## References

* J. Bolte, S. Sabach, and M. Teboulle, "Proximal alternating linearized minimization for
  nonconvex and nonsmooth problems," *Mathematical Programming* 146 (2014; published online 2013),
  459–494, DOI `10.1007/s10107-013-0701-9`.
* T. Pock and S. Sabach, "Inertial Proximal Alternating Linearized Minimization (iPALM) for
  Nonconvex and Nonsmooth Problems," *SIAM Journal on Imaging Sciences* 9 (2016), 1756–1787,
  DOI `10.1137/16m1064064`.
* H. Attouch, J. Bolte, P. Redont, and A. Soubeyran, "Proximal Alternating Minimization and
  Projection Methods for Nonconvex Problems: An Approach Based on the Kurdyka–Łojasiewicz
  Inequality," *Mathematics of Operations Research* 35 (2010), 438–457,
  DOI `10.1287/moor.1100.0449`.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  DOI `10.1007/978-3-642-02431-3`.
* A. Beck, *First-Order Methods in Optimization*, SIAM, 2017,
  DOI `10.1137/1.9781611974997`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Optimization

open TauCeti (moreauYosidaResolvent apply_add_le_apply_add_of_mem_moreauYosidaResolvent
  apply_le_add_inner_add_div_norm_sq moreauYosidaResolvent_half_norm_sq)

/-! ### Multi-block composite objectives, Gauss–Seidel sweeps, and PALM/sPALM predicates -/

section BlockBasicDefs

variable {p : ℕ} {E : Fin p → Type*}

/-- Multi-block composite objective `Ψ(z) = H(z) + ∑ i, f_i(z_i)` on `PiLp 2 E`. -/
@[expose] def blockCompositeObj (H : PiLp 2 E → ℝ) (f : ∀ i, E i → EReal)
    (z : PiLp 2 E) : EReal :=
  (H z : EReal) + ∑ i : Fin p, f i (z i)

/-- Defining formula for `PaperLib.Optimization.blockCompositeObj`. -/
theorem blockCompositeObj_def (H : PiLp 2 E → ℝ) (f : ∀ i, E i → EReal) (z : PiLp 2 E) :
    blockCompositeObj H f z = (H z : EReal) + ∑ i : Fin p, f i (z i) := rfl

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) {g : ι → EReal}
    (h : ∀ i ∈ s, g i ≠ ⊥) : ∑ i ∈ s, g i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.2 ⟨h a (Finset.mem_insert_self a s),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)⟩

private lemma ereal_sum_ne_top_iff {ι : Type*} (s : Finset ι) {g : ι → EReal}
    (hbot : ∀ i ∈ s, g i ≠ ⊥) : (∑ i ∈ s, g i) ≠ ⊤ ↔ ∀ i ∈ s, g i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hbot_s : ∑ i ∈ s, g i ≠ ⊥ :=
      ereal_sum_ne_bot s fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)
    have hbot_a : g a ≠ ⊥ := hbot a (Finset.mem_insert_self a s)
    constructor
    · intro htop i hi
      rcases Finset.mem_insert.1 hi with rfl | his
      · intro ha_top; rw [ha_top, EReal.top_add_of_ne_bot hbot_s] at htop; exact htop rfl
      · refine (ih fun j hj ↦ hbot j (Finset.mem_insert_of_mem hj)).1 (fun hs_top ↦ ?_) i his
        rw [hs_top, EReal.add_top_of_ne_bot hbot_a] at htop; exact htop rfl
    · intro hall
      exact EReal.add_ne_top (hall a (Finset.mem_insert_self a s))
        ((ih fun j hj ↦ hbot j (Finset.mem_insert_of_mem hj)).2
          fun j hj ↦ hall j (Finset.mem_insert_of_mem hj))

private lemma ereal_sum_eq_coe_sum {ι : Type*} (s : Finset ι) {g : ι → EReal}
    (hbot : ∀ i ∈ s, g i ≠ ⊥) (htop : ∀ i ∈ s, g i ≠ ⊤) :
    (∑ i ∈ s, g i) = ((∑ i ∈ s, (g i).toReal : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add,
      EReal.coe_toReal (htop a (Finset.mem_insert_self a s)) (hbot a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ htop i (Finset.mem_insert_of_mem hi))]

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {g : ι → ℕ → ℝ} {a : ι → ℝ}
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

/-- When every `f i` never takes `-∞`, `blockCompositeObj H f z ≠ ⊥`. -/
theorem blockCompositeObj_ne_bot {H : PiLp 2 E → ℝ} {f : ∀ i, E i → EReal}
    (hbot : ∀ i u, f i u ≠ ⊥) (z : PiLp 2 E) : blockCompositeObj H f z ≠ ⊥ :=
  EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, ereal_sum_ne_bot Finset.univ fun i _ ↦ hbot i _⟩

/-- Finiteness characterization of `blockCompositeObj H f z` when `∀ i u, f i u ≠ ⊥`. -/
theorem blockCompositeObj_ne_top_iff {H : PiLp 2 E → ℝ} {f : ∀ i, E i → EReal}
    (hbot : ∀ i u, f i u ≠ ⊥) (z : PiLp 2 E) :
    blockCompositeObj H f z ≠ ⊤ ↔ ∀ i : Fin p, f i (z i) ≠ ⊤ := by
  rw [blockCompositeObj_def]
  constructor
  · intro htop
    have hsum : (∑ i : Fin p, f i (z i)) ≠ ⊤ := fun h ↦ by
      rw [h, EReal.coe_add_top] at htop; exact htop rfl
    exact fun i ↦
      (ereal_sum_ne_top_iff Finset.univ fun j _ ↦ hbot j _).1 hsum i (Finset.mem_univ i)
  · intro hall
    exact EReal.add_ne_top (EReal.coe_ne_top _)
      ((ereal_sum_ne_top_iff Finset.univ fun j _ ↦ hbot j _).2 fun i _ ↦ hall i)

/-- Coordinate update replacing block `i` of `z : PiLp 2 E` with `u : E i`. -/
@[expose] def blockUpdate (z : PiLp 2 E) (i : Fin p) (u : E i) : PiLp 2 E :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp z) i u)

/-- Defining formula for `PaperLib.Optimization.blockUpdate`. -/
theorem blockUpdate_def (z : PiLp 2 E) (i : Fin p) (u : E i) :
    blockUpdate z i u = WithLp.toLp 2 (Function.update (WithLp.ofLp z) i u) := rfl

@[simp, grind =] theorem blockUpdate_apply_self (z : PiLp 2 E) (i : Fin p) (u : E i) :
    blockUpdate z i u i = u := by
  classical simp [blockUpdate_def]

theorem blockUpdate_apply_ne (z : PiLp 2 E) {i j : Fin p} (h : j ≠ i) (u : E i) :
    blockUpdate z i u j = z j := by
  classical simp [blockUpdate_def, Function.update_of_ne h]

@[simp] theorem blockUpdate_self (z : PiLp 2 E) (i : Fin p) :
    blockUpdate z i (z i) = z := by
  classical
  ext j
  by_cases h : j = i
  · subst h; simp
  · rw [blockUpdate_apply_ne z h]

/-- Gauss–Seidel intermediate sweep point taking `z_next j` on blocks `j < m` and `z_cur j` on
blocks `j ≥ m`. -/
@[expose] def blockSweepAfter (z_cur z_next : PiLp 2 E) (m : ℕ) : PiLp 2 E :=
  WithLp.toLp 2 (fun j : Fin p ↦ if j.val < m then z_next j else z_cur j)

/-- Defining formula for `PaperLib.Optimization.blockSweepAfter`. -/
theorem blockSweepAfter_def (z_cur z_next : PiLp 2 E) (m : ℕ) :
    blockSweepAfter z_cur z_next m =
      WithLp.toLp 2 (fun j : Fin p ↦ if j.val < m then z_next j else z_cur j) := rfl

@[simp, grind =] theorem blockSweepAfter_apply (z_cur z_next : PiLp 2 E) (m : ℕ) (j : Fin p) :
    blockSweepAfter z_cur z_next m j = if j.val < m then z_next j else z_cur j := rfl

@[simp, grind =] theorem blockSweepAfter_zero (z_cur z_next : PiLp 2 E) :
    blockSweepAfter z_cur z_next 0 = z_cur := by
  ext j; simp

@[simp, grind =] theorem blockSweepAfter_self (z_cur z_next : PiLp 2 E) :
    blockSweepAfter z_cur z_next p = z_next := by
  ext j; simp [j.isLt]

/-- Advancing a Gauss–Seidel sweep past block `i` updates only coordinate `i` to `z_next i`. -/
theorem blockSweepAfter_succ_eq_blockUpdate (z_cur z_next : PiLp 2 E) (i : Fin p) :
    blockSweepAfter z_cur z_next (i.val + 1) =
      blockUpdate (blockSweepAfter z_cur z_next i.val) i (z_next i) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · rw [blockUpdate_apply_ne _ hji, blockSweepAfter_apply, blockSweepAfter_apply]
    have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
    by_cases hlt : j.val < i.val
    · simp [hlt, Nat.lt_succ_of_lt hlt]
    · have hnot : ¬ j.val < i.val + 1 := by omega
      simp [hlt, hnot]

end BlockBasicDefs

section BlockNormAndSeqDefs

variable {p : ℕ} {E : Fin p → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- Distance bound `‖z_next - blockSweepAfter z_cur z_next m‖ ≤ ‖z_next - z_cur‖`. -/
theorem norm_sub_blockSweepAfter_le (z_cur z_next : PiLp 2 E) (m : ℕ) :
    ‖z_next - blockSweepAfter z_cur z_next m‖ ≤ ‖z_next - z_cur‖ := by
  have hsq : ‖z_next - blockSweepAfter z_cur z_next m‖ ^ 2 ≤ ‖z_next - z_cur‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    change ‖z_next j - blockSweepAfter z_cur z_next m j‖ ^ 2 ≤ ‖z_next j - z_cur j‖ ^ 2
    rw [blockSweepAfter_apply]
    split_ifs
    · simp
    · exact le_rfl
  nlinarith [norm_nonneg (z_next - blockSweepAfter z_cur z_next m), norm_nonneg (z_next - z_cur)]

/-- Norm bound `‖blockSweepAfter z_cur z_next m‖ ≤ ‖z_cur‖ + ‖z_next‖`. -/
theorem norm_blockSweepAfter_le (z_cur z_next : PiLp 2 E) (m : ℕ) :
    ‖blockSweepAfter z_cur z_next m‖ ≤ ‖z_cur‖ + ‖z_next‖ := by
  have hsq : ‖blockSweepAfter z_cur z_next m‖ ^ 2 ≤ ‖z_cur‖ ^ 2 + ‖z_next‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [blockSweepAfter_apply]
    split_ifs <;> linarith [sq_nonneg ‖z_cur j‖, sq_nonneg ‖z_next j‖]
  nlinarith [norm_nonneg (blockSweepAfter z_cur z_next m), norm_nonneg z_cur, norm_nonneg z_next]

end BlockNormAndSeqDefs

section BlockPalmDefs

variable {p : ℕ} {E : Fin p → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Partial quadratic smoothness along block `i` from global Fréchet derivative `gH` and partial
`L`-Lipschitz gradient on block `i`. -/
theorem block_partial_descent_of_lipschitz {H : PiLp 2 E → ℝ} {gH : PiLp 2 E → PiLp 2 E}
    (hH_deriv : ∀ u, HasFDerivAt H (innerSL ℝ (gH u)) u) (u : PiLp 2 E) (i : Fin p) {L : ℝ}
    (hlip : ∀ w₁ w₂ : E i,
      ‖gH (blockUpdate u i w₁) i - gH (blockUpdate u i w₂) i‖ ≤ L * ‖w₁ - w₂‖) (w : E i) :
    H (blockUpdate u i w) ≤ H u + ⟪gH u i, w - u i⟫ + L / 2 * ‖w - u i‖ ^ 2 := by
  let h_i : E i → ℝ := fun v ↦ H (blockUpdate u i v)
  let g_i : E i → E i := fun v ↦ gH (blockUpdate u i v) i
  let emb : E i →L[ℝ] PiLp 2 E :=
    (PiLp.continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single (R := ℝ) (φ := E) i)
  have hemb_apply : ∀ (t : E i) (j : Fin p), emb t j = Pi.single i t j := fun _ _ ↦ rfl
  have h_emb : ∀ v : E i, HasFDerivAt (fun t : E i ↦ blockUpdate u i t) emb v := fun v ↦ by
    have hfun : (fun t : E i ↦ blockUpdate u i t) = fun t : E i ↦ blockUpdate u i 0 + emb t := by
      ext t j
      classical
      change blockUpdate u i t j = blockUpdate u i 0 j + emb t j
      rw [hemb_apply]
      by_cases hji : j = i
      · subst hji; simp
      · simp [blockUpdate_apply_ne _ hji, Pi.single_eq_of_ne hji]
    rw [hfun]
    exact (emb.hasFDerivAt (x := v)).const_add (blockUpdate u i 0)
  have hh_deriv : ∀ v : E i, HasFDerivAt h_i (innerSL ℝ (g_i v)) v := fun v ↦ by
    have hcomp : HasFDerivAt h_i ((innerSL ℝ (gH (blockUpdate u i v))).comp emb) v :=
      (hH_deriv (blockUpdate u i v)).comp v (h_emb v)
    have heq : (innerSL ℝ (gH (blockUpdate u i v))).comp emb = innerSL ℝ (g_i v) := by
      ext d
      classical
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.inner_apply,
        hemb_apply]
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]
      · intro j _ hji; rw [Pi.single_eq_of_ne hji, inner_zero_right]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rwa [heq] at hcomp
  have hdesc := apply_le_add_inner_add_div_norm_sq hh_deriv hlip (u i) w
  simpa [h_i, g_i] using hdesc

/-- Safeguarded `p`-block cyclic curvilinear-Armijo spectral PALM (`sPALM`) sequence predicate:
positive Armijo parameters `δ`, safeguarded stepsizes `0 < α_low ≤ α k i ≤ α_max`, cyclic proximal
updates, and per-block curvilinear Armijo decrease along every sweep. -/
@[expose] def IsBlockSPalmSeq (H : PiLp 2 E → ℝ) (gH : PiLp 2 E → PiLp 2 E)
    (f : ∀ i, E i → EReal) (δ : Fin p → ℝ) (α_low α_max : ℝ) (α : ℕ → Fin p → ℝ)
    (z : ℕ → PiLp 2 E) : Prop :=
  (∀ i, 0 < δ i) ∧ 0 < α_low ∧ (∀ k i, α_low ≤ α k i ∧ α k i ≤ α_max) ∧
    (∀ k (i : Fin p),
      z (k + 1) i ∈ moreauYosidaResolvent (f i) (Real.toNNReal (α k i))
        (z k i - α k i • gH (blockSweepAfter (z k) (z (k + 1)) i.val) i)) ∧
    (∀ k (i : Fin p),
      (H (blockSweepAfter (z k) (z (k + 1)) (i.val + 1)) : EReal) + f i (z (k + 1) i) +
        (((δ i / (2 * α k i)) * ‖z (k + 1) i - z k i‖ ^ 2 : ℝ) : EReal) ≤
      (H (blockSweepAfter (z k) (z (k + 1)) i.val) : EReal) + f i (z k i))

/-- Defining formula for `PaperLib.Optimization.IsBlockSPalmSeq`. -/
theorem isBlockSPalmSeq_def (H : PiLp 2 E → ℝ) (gH : PiLp 2 E → PiLp 2 E) (f : ∀ i, E i → EReal)
    (δ : Fin p → ℝ) (α_low α_max : ℝ) (α : ℕ → Fin p → ℝ) (z : ℕ → PiLp 2 E) :
    IsBlockSPalmSeq H gH f δ α_low α_max α z =
      ((∀ i, 0 < δ i) ∧ 0 < α_low ∧ (∀ k i, α_low ≤ α k i ∧ α k i ≤ α_max) ∧
        (∀ k (i : Fin p),
          z (k + 1) i ∈ moreauYosidaResolvent (f i) (Real.toNNReal (α k i))
            (z k i - α k i • gH (blockSweepAfter (z k) (z (k + 1)) i.val) i)) ∧
        (∀ k (i : Fin p),
          (H (blockSweepAfter (z k) (z (k + 1)) (i.val + 1)) : EReal) + f i (z (k + 1) i) +
            (((δ i / (2 * α k i)) * ‖z (k + 1) i - z k i‖ ^ 2 : ℝ) : EReal) ≤
          (H (blockSweepAfter (z k) (z (k + 1)) i.val) : EReal) + f i (z k i))) := rfl

/-- Equivalence characterization for `PaperLib.Optimization.IsBlockSPalmSeq`. -/
@[grind =] theorem isBlockSPalmSeq_iff {H : PiLp 2 E → ℝ} {gH : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {δ : Fin p → ℝ} {α_low α_max : ℝ} {α : ℕ → Fin p → ℝ}
    {z : ℕ → PiLp 2 E} :
    IsBlockSPalmSeq H gH f δ α_low α_max α z ↔
      (∀ i, 0 < δ i) ∧ 0 < α_low ∧ (∀ k i, α_low ≤ α k i ∧ α k i ≤ α_max) ∧
        (∀ k (i : Fin p),
          z (k + 1) i ∈ moreauYosidaResolvent (f i) (Real.toNNReal (α k i))
            (z k i - α k i • gH (blockSweepAfter (z k) (z (k + 1)) i.val) i)) ∧
        (∀ k (i : Fin p),
          (H (blockSweepAfter (z k) (z (k + 1)) (i.val + 1)) : EReal) + f i (z (k + 1) i) +
            (((δ i / (2 * α k i)) * ‖z (k + 1) i - z k i‖ ^ 2 : ℝ) : EReal) ≤
          (H (blockSweepAfter (z k) (z (k + 1)) i.val) : EReal) + f i (z k i)) := Iff.rfl

/-- Constant / partial-Lipschitz stepsize `p`-block cyclic PALM sequence predicate with
over-relaxation parameters `η i > 1`, lower safeguards `μ i > 0`, and nonnegative partial
smoothness parameters `L_est k i`. -/
@[expose] def IsBlockPalmSeq (gH : PiLp 2 E → PiLp 2 E) (f : ∀ i, E i → EReal)
    (L_est : ℕ → Fin p → ℝ) (η μ : Fin p → ℝ) (z : ℕ → PiLp 2 E) : Prop :=
  (∀ i, 1 < η i) ∧ (∀ i, 0 < μ i) ∧ (∀ k i, 0 ≤ L_est k i) ∧
    ∀ k (i : Fin p),
      let α := 1 / max (η i * L_est k i) (μ i)
      z (k + 1) i ∈ moreauYosidaResolvent (f i) (Real.toNNReal α)
        (z k i - α • gH (blockSweepAfter (z k) (z (k + 1)) i.val) i)

/-- Defining formula for `PaperLib.Optimization.IsBlockPalmSeq`. -/
theorem isBlockPalmSeq_def (gH : PiLp 2 E → PiLp 2 E) (f : ∀ i, E i → EReal)
    (L_est : ℕ → Fin p → ℝ) (η μ : Fin p → ℝ) (z : ℕ → PiLp 2 E) :
    IsBlockPalmSeq gH f L_est η μ z =
      ((∀ i, 1 < η i) ∧ (∀ i, 0 < μ i) ∧ (∀ k i, 0 ≤ L_est k i) ∧
        ∀ k (i : Fin p),
          let α := 1 / max (η i * L_est k i) (μ i)
          z (k + 1) i ∈ moreauYosidaResolvent (f i) (Real.toNNReal α)
            (z k i - α • gH (blockSweepAfter (z k) (z (k + 1)) i.val) i)) := rfl

/-- Equivalence characterization for `PaperLib.Optimization.IsBlockPalmSeq`. -/
@[grind =] theorem isBlockPalmSeq_iff {gH : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {L_est : ℕ → Fin p → ℝ} {η μ : Fin p → ℝ} {z : ℕ → PiLp 2 E} :
    IsBlockPalmSeq gH f L_est η μ z ↔
      (∀ i, 1 < η i) ∧ (∀ i, 0 < μ i) ∧ (∀ k i, 0 ≤ L_est k i) ∧
        ∀ k (i : Fin p),
          let α := 1 / max (η i * L_est k i) (μ i)
          z (k + 1) i ∈ moreauYosidaResolvent (f i) (Real.toNNReal α)
            (z k i - α • gH (blockSweepAfter (z k) (z (k + 1)) i.val) i) := Iff.rfl

/-- Every `IsBlockPalmSeq` satisfying partial smoothness along sweeps and uniformly bounded
smoothness parameters `L_est k i ≤ L_sup i` is an `IsBlockSPalmSeq`. -/
theorem IsBlockPalmSeq.isBlockSPalmSeq {H : PiLp 2 E → ℝ} {gH : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {L_est : ℕ → Fin p → ℝ} {η μ : Fin p → ℝ} {z : ℕ → PiLp 2 E}
    (hpalm : IsBlockPalmSeq gH f L_est η μ z)
    (hf_bot : ∀ i u, f i u ≠ ⊥)
    (hpart : ∀ k (i : Fin p),
      H (blockSweepAfter (z k) (z (k + 1)) (i.val + 1)) ≤
        H (blockSweepAfter (z k) (z (k + 1)) i.val) +
          ⟪gH (blockSweepAfter (z k) (z (k + 1)) i.val) i, z (k + 1) i - z k i⟫ +
          L_est k i / 2 * ‖z (k + 1) i - z k i‖ ^ 2)
    (hsup : ∃ L_sup : Fin p → ℝ, ∀ k i, L_est k i ≤ L_sup i) :
    ∃ δ α_low α_max α, IsBlockSPalmSeq H gH f δ α_low α_max α z := by
  rcases hpalm with ⟨hη, hμ, _, hprox⟩
  rcases hsup with ⟨L_sup, hL_sup⟩
  let δ : Fin p → ℝ := fun i ↦ 1 - 1 / η i
  let α : ℕ → Fin p → ℝ := fun k i ↦ 1 / max (η i * L_est k i) (μ i)
  have hδ_pos : ∀ i, 0 < δ i := fun i ↦ by
    dsimp [δ]; rw [sub_pos, div_lt_one (by linarith [hη i])]; exact hη i
  have hα_pos : ∀ k i, 0 < α k i := fun k i ↦
    one_div_pos.2 (lt_of_lt_of_le (hμ i) (le_max_right _ _))
  have harm : ∀ k (i : Fin p),
      (H (blockSweepAfter (z k) (z (k + 1)) (i.val + 1)) : EReal) + f i (z (k + 1) i) +
        (((δ i / (2 * α k i)) * ‖z (k + 1) i - z k i‖ ^ 2 : ℝ) : EReal) ≤
      (H (blockSweepAfter (z k) (z (k + 1)) i.val) : EReal) + f i (z k i) := fun k i ↦ by
    let u := blockSweepAfter (z k) (z (k + 1)) i.val
    let h_i : E i → ℝ := fun w ↦ H (blockUpdate u i w)
    have hu_cur : blockUpdate u i (z k i) = u := by
      have hcur : u i = z k i := by simp [u]
      rw [← hcur, blockUpdate_self]
    have hu_next : blockUpdate u i (z (k + 1) i) =
        blockSweepAfter (z k) (z (k + 1)) (i.val + 1) :=
      (blockSweepAfter_succ_eq_blockUpdate (z k) (z (k + 1)) i).symm
    have hsmooth_i : h_i (z (k + 1) i) ≤ h_i (z k i) +
        ⟪gH u i, z (k + 1) i - z k i⟫ + L_est k i / 2 * ‖z (k + 1) i - z k i‖ ^ 2 := by
      simpa only [h_i, hu_cur, hu_next] using hpart k i
    have hαL : α k i * L_est k i ≤ 1 - δ i := by
      dsimp [α, δ]
      rw [sub_sub_cancel, one_div_mul_eq_div, div_le_div_iff₀
        (lt_of_lt_of_le (hμ i) (le_max_right _ _)) (by linarith [hη i]), one_mul, mul_comm]
      exact le_max_left _ _
    have hcurv := curvilinear_armijo_of_mul_le (h := h_i) (gh := fun _ ↦ gH u i)
      (hα_pos k i) (hf_bot i) hsmooth_i hαL (hprox k i)
    simpa only [h_i, hu_cur, hu_next] using hcurv
  by_cases hne : (Finset.univ : Finset (Fin p)).Nonempty
  · let α_low : ℝ := Finset.univ.inf' hne fun i ↦ 1 / max (η i * L_sup i) (μ i)
    let α_max : ℝ := Finset.univ.sup' hne fun i ↦ 1 / μ i
    have hα_low_pos : 0 < α_low := (Finset.lt_inf'_iff hne).2 fun i _ ↦
      one_div_pos.2 (lt_of_lt_of_le (hμ i) (le_max_right _ _))
    refine ⟨δ, α_low, α_max, α, hδ_pos, hα_low_pos, fun k i ↦ ⟨?_, ?_⟩, hprox, harm⟩
    · refine (Finset.inf'_le (f := fun j ↦ 1 / max (η j * L_sup j) (μ j))
        (Finset.mem_univ i)).trans ?_
      refine one_div_le_one_div_of_le (lt_of_lt_of_le (hμ i) (le_max_right _ _)) ?_
      exact max_le_max_right (μ i) (mul_le_mul_of_nonneg_left (hL_sup k i) (by linarith [hη i]))
    · refine le_trans ?_ (Finset.le_sup' (f := fun j ↦ 1 / μ j) (Finset.mem_univ i))
      exact one_div_le_one_div_of_le (hμ i) (le_max_right _ _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨δ, 1, 1, α, hδ_pos, one_pos, fun _ i ↦
      False.elim (by simpa [hne] using Finset.mem_univ i), hprox, harm⟩

end BlockPalmDefs

/-! ### Sufficient decrease, relative error, continuity, and multi-block PALM / sPALM convergence -/

section BlockConvergence

variable {p : ℕ} {E : Fin p → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

private lemma innerSL_mem_frechetSubdiff_sum_piLp {f : ∀ i, E i → EReal}
    {x u : PiLp 2 E} (h : ∀ i, innerSL ℝ (u i) ∈ VariationalAnalysis.frechetSubdiff (f i) (x i)) :
    innerSL ℝ u ∈ VariationalAnalysis.frechetSubdiff (fun y : PiLp 2 E ↦ ∑ i, f i (y i)) x := by
  let e : PiLp 2 E ≃L[ℝ] ∀ i, E i := PiLp.continuousLinearEquiv 2 ℝ E
  have hpi := VariationalAnalysis.mem_frechetSubdiff_sum_pi (x := e x) h
  have hpull := (VariationalAnalysis.mem_frechetSubdiff_comp_continuousLinearEquiv e).2 hpi
  have heq_clm : (∑ i : Fin p, (innerSL ℝ (u i)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := E) i)).comp (e : PiLp 2 E →L[ℝ] ∀ i, E i) =
      innerSL ℝ u := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      innerSL_apply_apply, ContinuousLinearMap.proj_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ rfl
  rwa [heq_clm] at hpull

/-- **Condition C1 (sufficient decrease)** for `p`-block cyclic sPALM: there exists `γ₁ > 0`
such that `Ψ(z_{k+1}) + γ₁ ‖z_{k+1} - z_k‖² ≤ Ψ(z_k)` for every `k : ℕ`. -/
theorem blockSPalm_sufficient_decrease {H : PiLp 2 E → ℝ} {gH : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {δ : Fin p → ℝ} {α_low α_max : ℝ} {α : ℕ → Fin p → ℝ}
    {z : ℕ → PiLp 2 E}
    (hsp : IsBlockSPalmSeq H gH f δ α_low α_max α z) :
    ∃ γ₁ > (0 : ℝ), ∀ k,
      blockCompositeObj H f (z (k + 1)) + ((γ₁ * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤
        blockCompositeObj H f (z k) := by
  rcases hsp with ⟨hδ, hα_low, hα_bd, _, harm⟩
  by_cases hne : (Finset.univ : Finset (Fin p)).Nonempty
  · let i₀ : Fin p := hne.choose
    have hα_max_pos : 0 < α_max := lt_of_lt_of_le hα_low ((hα_bd 0 i₀).1.trans (hα_bd 0 i₀).2)
    let δ_min : ℝ := Finset.univ.inf' hne δ
    have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff hne).2 fun i _ ↦ hδ i
    let γ₁ : ℝ := δ_min / (2 * α_max)
    refine ⟨γ₁, div_pos hδ_min_pos (by positivity), fun k ↦ ?_⟩
    have hstep : ∀ m ≤ p,
        blockCompositeObj H f (blockSweepAfter (z k) (z (k + 1)) m) +
          ((∑ j : Fin p, if j.val < m then γ₁ * ‖z (k + 1) j - z k j‖ ^ 2 else 0 : ℝ) : EReal) ≤
          blockCompositeObj H f (z k) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        let i : Fin p := ⟨m, hm⟩
        have hstep_i : blockCompositeObj H f (blockSweepAfter (z k) (z (k + 1)) (m + 1)) +
            ((γ₁ * ‖z (k + 1) i - z k i‖ ^ 2 : ℝ) : EReal) ≤
            blockCompositeObj H f (blockSweepAfter (z k) (z (k + 1)) m) := by
          have hcoef : γ₁ ≤ δ i / (2 * α k i) := by
            have hαki_pos : 0 < α k i := lt_of_lt_of_le hα_low (hα_bd k i).1
            exact div_le_div₀ (hδ i).le (Finset.inf'_le δ (Finset.mem_univ i)) (by positivity)
              (mul_le_mul_of_nonneg_left (hα_bd k i).2 two_pos.le)
          have harm' : (H (blockSweepAfter (z k) (z (k + 1)) (m + 1)) : EReal) + f i (z (k + 1) i) +
              ((γ₁ * ‖z (k + 1) i - z k i‖ ^ 2 : ℝ) : EReal) ≤
              (H (blockSweepAfter (z k) (z (k + 1)) m) : EReal) + f i (z k i) :=
            le_trans (add_le_add le_rfl (EReal.coe_le_coe_iff.2
              (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)))) (harm k i)
          have hsplit_sum : ∀ u : PiLp 2 E,
              (∑ j : Fin p, f j (u j)) = f i (u i) + ∑ j ∈ Finset.univ.erase i, f j (u j) :=
            fun u ↦ (Finset.add_sum_erase Finset.univ (fun j ↦ f j (u j)) (Finset.mem_univ i)).symm
          have herase_eq : (∑ j ∈ Finset.univ.erase i,
                f j (blockSweepAfter (z k) (z (k + 1)) (m + 1) j)) =
              ∑ j ∈ Finset.univ.erase i, f j (blockSweepAfter (z k) (z (k + 1)) m j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hval : j.val ≠ m := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
            simp only [blockSweepAfter_apply]
            by_cases hlt : j.val < m
            · simp [hlt, Nat.lt_succ_of_lt hlt]
            · have hnot : ¬ j.val < m + 1 := by omega
              simp [hlt, hnot]
          have hnext_i : blockSweepAfter (z k) (z (k + 1)) (m + 1) i = z (k + 1) i := by simp [i]
          have hcur_i : blockSweepAfter (z k) (z (k + 1)) m i = z k i := by simp [i]
          simp only [blockCompositeObj_def, hsplit_sum, hnext_i, hcur_i, herase_eq]
          let R : EReal := ∑ j ∈ Finset.univ.erase i, f j (blockSweepAfter (z k) (z (k + 1)) m j)
          refine (le_of_eq ?_).trans ((add_le_add harm' (le_refl R)).trans_eq ?_) <;>
            · dsimp [R]; ac_rfl
        have hsum_split :
            (∑ j : Fin p, if j.val < m + 1 then γ₁ * ‖z (k + 1) j - z k j‖ ^ 2 else 0) =
            γ₁ * ‖z (k + 1) i - z k i‖ ^ 2 +
              ∑ j : Fin p, if j.val < m then γ₁ * ‖z (k + 1) j - z k j‖ ^ 2 else 0 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ
              (fun j : Fin p ↦ if j.val < m then γ₁ * ‖z (k + 1) j - z k j‖ ^ 2 else 0)
              (Finset.mem_univ i)]
          have h1 : (if i.val < m + 1 then γ₁ * ‖z (k + 1) i - z k i‖ ^ 2 else 0) =
              γ₁ * ‖z (k + 1) i - z k i‖ ^ 2 := by simp [i]
          have h2 : (if i.val < m then γ₁ * ‖z (k + 1) i - z k i‖ ^ 2 else 0) = 0 := by simp [i]
          have h3 : (∑ j ∈ Finset.univ.erase i,
                if j.val < m + 1 then γ₁ * ‖z (k + 1) j - z k j‖ ^ 2 else 0) =
              ∑ j ∈ Finset.univ.erase i,
                if j.val < m then γ₁ * ‖z (k + 1) j - z k j‖ ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne' : j.val ≠ m := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
            by_cases hlt : j.val < m
            · simp [hlt, Nat.lt_succ_of_lt hlt]
            · have hnot : ¬ j.val < m + 1 := by omega
              simp [hlt, hnot]
          rw [h1, h2, zero_add, h3]
        rw [hsum_split, EReal.coe_add, ← add_assoc]
        exact (add_le_add hstep_i le_rfl).trans (ih (Nat.le_of_succ_le hm))
    have hfull := hstep p le_rfl
    have hnorm : (∑ j : Fin p, if j.val < p then γ₁ * ‖z (k + 1) j - z k j‖ ^ 2 else 0) =
        γ₁ * ‖z (k + 1) - z k‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
    simpa only [blockSweepAfter_self, hnorm] using hfull
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun k ↦ ?_⟩
    have hzeq : z (k + 1) = z k := by
      ext i; exact False.elim (by simpa [hne] using Finset.mem_univ i)
    simp [hzeq]

private lemma ne_top_of_mem_moreauYosidaResolvent {F : Type*} [NormedAddCommGroup F]
    {g : F → EReal} {α : ℝ} {c y : F} (hα : 0 < α) (hdom : ∃ u₀, g u₀ ≠ ⊤)
    (hy : y ∈ moreauYosidaResolvent g (Real.toNNReal α) c) : g y ≠ ⊤ := by
  obtain ⟨u₀, hu₀⟩ := hdom
  have hmin := apply_add_le_apply_add_of_mem_moreauYosidaResolvent (Real.toNNReal_pos.2 hα) hy u₀
  intro htop
  rw [htop, EReal.top_add_coe, top_le_iff] at hmin
  exact EReal.add_ne_top hu₀ (EReal.coe_ne_top _) hmin

/-- **Condition C2 (relative error bound)** for `p`-block cyclic sPALM: if each `f i` is proper,
`H` has Fréchet derivative `innerSL ℝ (gH ·)` with `gH` Lipschitz on bounded sets, and `z` is
bounded, then there exists `γ₂ > 0` such that for every `k : ℕ`, there is
`w ∈ limitingSubdiff (blockCompositeObj H f) (z (k + 1))` with `‖w‖ ≤ γ₂ * ‖z (k + 1) - z k‖`. -/
theorem blockSPalm_relative_error {H : PiLp 2 E → ℝ} {gH : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {δ : Fin p → ℝ} {α_low α_max : ℝ} {α : ℕ → Fin p → ℝ}
    {z : ℕ → PiLp 2 E}
    (hsp : IsBlockSPalmSeq H gH f δ α_low α_max α z)
    (hf_bot : ∀ i u, f i u ≠ ⊥)
    (hf_dom : ∀ i, ∃ u₀, f i u₀ ≠ ⊤)
    (hH_deriv : ∀ u, HasFDerivAt H (innerSL ℝ (gH u)) u)
    (hgH_lip_bdd : ∀ s : Set (PiLp 2 E), Bornology.IsBounded s →
      ∃ M ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ‖gH u - gH v‖ ≤ M * ‖u - v‖)
    (hbdd : Bornology.IsBounded (range z)) :
    ∃ γ₂ > (0 : ℝ), ∀ k,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff (blockCompositeObj H f) (z (k + 1)),
        ‖w‖ ≤ γ₂ * ‖z (k + 1) - z k‖ := by
  rcases hsp with ⟨_, hα_low, hα_bd, hprox, _⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : PiLp 2 E)
  have hR_norm : ∀ k, ‖z k‖ ≤ max R 0 := fun k ↦ by
    have hk : dist (z k) 0 ≤ R := Metric.mem_closedBall.1 (hR (mem_range_self k))
    rw [dist_zero_right] at hk
    exact hk.trans (le_max_left R 0)
  let R' : ℝ := 2 * max R 0
  obtain ⟨M, hM_nn, hM_lip⟩ := hgH_lip_bdd (Metric.closedBall 0 R') Metric.isBounded_closedBall
  have hcont_fderiv : ∀ x : PiLp 2 E, ContinuousAt (fderiv ℝ H) x := fun x ↦ by
    have hfd : fderiv ℝ H = fun u ↦ innerSL ℝ (gH u) := funext fun u ↦ (hH_deriv u).fderiv
    rw [hfd]
    obtain ⟨Mx, hMx_nn, hMx_lip⟩ := hgH_lip_bdd (Metric.closedBall x 1) Metric.isBounded_closedBall
    have hg_cont : ContinuousAt gH x := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min 1 (ε / (Mx + 1)), lt_min one_pos (div_pos hε (by positivity)), fun y hy ↦ ?_⟩
      have hy_ball : y ∈ Metric.closedBall x 1 := by
        rw [Metric.mem_closedBall]; exact (hy.trans_le (min_le_left _ _)).le
      have hx_ball : x ∈ Metric.closedBall x 1 := Metric.mem_closedBall_self zero_le_one
      rw [dist_eq_norm] at hy ⊢
      calc ‖gH y - gH x‖ ≤ Mx * ‖y - x‖ := hMx_lip y hy_ball x hx_ball
        _ ≤ Mx * (ε / (Mx + 1)) :=
            mul_le_mul_of_nonneg_left (hy.trans_le (min_le_right _ _)).le hMx_nn
        _ < (Mx + 1) * (ε / (Mx + 1)) := by
            have : 0 < ε / (Mx + 1) := div_pos hε (by positivity)
            nlinarith
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact ((innerSL ℝ (E := PiLp 2 E)).continuous.continuousAt.comp hg_cont)
  refine ⟨1 / α_low + (p : ℝ) * M, by positivity, fun k ↦ ?_⟩
  let u : Fin p → PiLp 2 E := fun i ↦ blockSweepAfter (z k) (z (k + 1)) i.val
  let v : PiLp 2 E := WithLp.toLp 2 (fun i ↦
    (1 / α k i) • (z k i - z (k + 1) i) - gH (u i) i)
  have hf_ne_top : ∀ i : Fin p, f i (z (k + 1) i) ≠ ⊤ := fun i ↦
    ne_top_of_mem_moreauYosidaResolvent (lt_of_lt_of_le hα_low (hα_bd k i).1)
      (hf_dom i) (hprox k i)
  have hv_mem : innerSL ℝ v ∈
      VariationalAnalysis.limitingSubdiff (fun y : PiLp 2 E ↦ ∑ i, f i (y i)) (z (k + 1)) :=
    VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _
      (innerSL_mem_frechetSubdiff_sum_piLp fun i ↦
        innerSL_prox_mem_frechetSubdiff (lt_of_lt_of_le hα_low (hα_bd k i).1)
          (hf_bot i) (hf_ne_top i) (hprox k i))
  let w : PiLp 2 E →L[ℝ] ℝ := innerSL ℝ v + innerSL ℝ (gH (z (k + 1)))
  have hw_mem : w ∈ VariationalAnalysis.limitingSubdiff (blockCompositeObj H f) (z (k + 1)) := by
    have hcomm : blockCompositeObj H f = fun y ↦ (∑ i, f i (y i)) + (H y : EReal) := by
      ext y; exact add_comm _ _
    rw [hcomm, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt
      (hH_deriv (z (k + 1))) (Eventually.of_forall fun y ↦ (hH_deriv y).differentiableAt)
      (hcont_fderiv (z (k + 1)))]
    simpa [w] using hv_mem
  refine ⟨w, hw_mem, ?_⟩
  let d1 : PiLp 2 E := WithLp.toLp 2 (fun i ↦ (1 / α k i) • (z k i - z (k + 1) i))
  let d2 : PiLp 2 E := WithLp.toLp 2 (fun i ↦ gH (z (k + 1)) i - gH (u i) i)
  have hw_eq : w = innerSL ℝ (d1 + d2) := by
    ext q
    simp only [w, add_apply, innerSL_apply_apply, PiLp.inner_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← inner_add_left]
    congr 1
    change ((1 / α k i) • (z k i - z (k + 1) i) - gH (u i) i) + gH (z (k + 1)) i =
      (1 / α k i) • (z k i - z (k + 1) i) + (gH (z (k + 1)) i - gH (u i) i)
    abel
  have hw_norm : ‖w‖ ≤ ‖d1‖ + ‖d2‖ := by
    rw [hw_eq]
    calc ‖innerSL ℝ (d1 + d2)‖ ≤ ‖d1 + d2‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q ↦ ?_
          rw [innerSL_apply_apply]
          exact abs_real_inner_le_norm (d1 + d2) q
      _ ≤ ‖d1‖ + ‖d2‖ := norm_add_le d1 d2
  have hd1_norm : ‖d1‖ ≤ (1 / α_low) * ‖z (k + 1) - z k‖ := by
    have hsq : ‖d1‖ ^ 2 ≤ ((1 / α_low) * ‖z (k + 1) - z k‖) ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change ‖(1 / α k i) • (z k i - z (k + 1) i)‖ ^ 2 ≤
        (1 / α_low) ^ 2 * ‖z (k + 1) i - z k i‖ ^ 2
      have hαki : 0 < α k i := lt_of_lt_of_le hα_low (hα_bd k i).1
      rw [norm_smul, Real.norm_of_nonneg (one_div_pos.2 hαki).le, mul_pow, norm_sub_rev]
      have hinv : 1 / α k i ≤ 1 / α_low := one_div_le_one_div_of_le hα_low (hα_bd k i).1
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (one_div_pos.2 hαki).le hinv 2) (sq_nonneg _)
    have hnn : 0 ≤ (1 / α_low) * ‖z (k + 1) - z k‖ :=
      mul_nonneg (one_div_pos.2 hα_low).le (norm_nonneg _)
    nlinarith [norm_nonneg d1]
  have hd2_norm : ‖d2‖ ≤ (p : ℝ) * M * ‖z (k + 1) - z k‖ := by
    have hcoord : ∀ i : Fin p, ‖d2 i‖ ≤ M * ‖z (k + 1) - z k‖ := fun i ↦ by
      have hzk1_ball : z (k + 1) ∈ Metric.closedBall (0 : PiLp 2 E) R' := by
        rw [Metric.mem_closedBall, dist_zero_right]
        dsimp [R']; linarith [hR_norm (k + 1), le_max_right R 0]
      have hui_ball : u i ∈ Metric.closedBall (0 : PiLp 2 E) R' := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_blockSweepAfter_le (z k) (z (k + 1)) i.val).trans
          (by dsimp [R']; linarith [hR_norm k, hR_norm (k + 1)])
      calc ‖d2 i‖ = ‖(gH (z (k + 1)) - gH (u i)) i‖ := rfl
        _ ≤ ‖gH (z (k + 1)) - gH (u i)‖ := PiLp.norm_apply_le _ i
        _ ≤ M * ‖z (k + 1) - u i‖ := hM_lip _ hzk1_ball _ hui_ball
        _ ≤ M * ‖z (k + 1) - z k‖ :=
            mul_le_mul_of_nonneg_left (norm_sub_blockSweepAfter_le (z k) (z (k + 1)) i.val) hM_nn
    have hsq : ‖d2‖ ^ 2 ≤ ((p : ℝ) * M * ‖z (k + 1) - z k‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin p, ‖d2 i‖ ^ 2
          ≤ ∑ _i : Fin p, (M * ‖z (k + 1) - z k‖) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
        _ = (p : ℝ) * (M * ‖z (k + 1) - z k‖) ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ (p : ℝ) ^ 2 * (M * ‖z (k + 1) - z k‖) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hp_nat : p ≤ p * p := Nat.le_mul_self p
            exact_mod_cast (by simpa [sq] using hp_nat)
        _ = ((p : ℝ) * M * ‖z (k + 1) - z k‖) ^ 2 := by ring
    nlinarith [norm_nonneg d2, mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hM_nn)
      (norm_nonneg (z (k + 1) - z k))]
  calc ‖w‖ ≤ ‖d1‖ + ‖d2‖ := hw_norm
    _ ≤ (1 / α_low) * ‖z (k + 1) - z k‖ + (p : ℝ) * M * ‖z (k + 1) - z k‖ :=
        add_le_add hd1_norm hd2_norm
    _ = (1 / α_low + (p : ℝ) * M) * ‖z (k + 1) - z k‖ := by ring

/-- **Condition C3 / H3 (subsequence objective continuity)** for `p`-block cyclic sPALM: along any
convergent subsequence `z ∘ σ → x`, `blockCompositeObj H f x ≠ ⊤` and
`(blockCompositeObj H f (z (σ j))).toReal → (blockCompositeObj H f x).toReal`. -/
theorem blockSPalm_subseq_tendsto {H : PiLp 2 E → ℝ} {gH : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {δ : Fin p → ℝ} {α_low α_max : ℝ} {α : ℕ → Fin p → ℝ}
    {z : ℕ → PiLp 2 E}
    (hsp : IsBlockSPalmSeq H gH f δ α_low α_max α z)
    (hf_bot : ∀ i u, f i u ≠ ⊥)
    (hf_dom : ∀ i, ∃ u₀, f i u₀ ≠ ⊤)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hH_deriv : ∀ u, HasFDerivAt H (innerSL ℝ (gH u)) u)
    (hgH_lip_bdd : ∀ s : Set (PiLp 2 E), Bornology.IsBounded s →
      ∃ M ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ‖gH u - gH v‖ ≤ M * ‖u - v‖)
    (hbdd : Bornology.IsBounded (range z))
    {x : PiLp 2 E} {σ : ℕ → ℕ} (hσ : StrictMono σ) (hlim : Tendsto (z ∘ σ) atTop (𝓝 x)) :
    blockCompositeObj H f x ≠ ⊤ ∧
      Tendsto (fun j ↦ (blockCompositeObj H f (z (σ j))).toReal) atTop
        (𝓝 (blockCompositeObj H f x).toReal) := by
  obtain ⟨γ₁, hγ₁_pos, hdesc⟩ := blockSPalm_sufficient_decrease hsp
  rcases hsp with ⟨_, hα_low, hα_bd, hprox, _⟩
  have hf_succ_top : ∀ k (i : Fin p), f i (z (k + 1) i) ≠ ⊤ := fun k i ↦
    ne_top_of_mem_moreauYosidaResolvent (lt_of_lt_of_le hα_low (hα_bd k i).1)
      (hf_dom i) (hprox k i)
  have hΨ_succ_top : ∀ k, blockCompositeObj H f (z (k + 1)) ≠ ⊤ := fun k ↦
    (blockCompositeObj_ne_top_iff hf_bot _).2 (hf_succ_top k)
  have hΨ_anti : Antitone (fun k ↦ blockCompositeObj H f (z (k + 1))) :=
    antitone_nat_of_succ_le fun k ↦ by
      have hk := hdesc (k + 1)
      have hnn : (0 : EReal) ≤ ((γ₁ * ‖z (k + 2) - z (k + 1)‖ ^ 2 : ℝ) : EReal) :=
        EReal.coe_nonneg.2 (mul_nonneg hγ₁_pos.le (sq_nonneg _))
      exact (le_add_of_nonneg_right hnn).trans hk
  have hH_cont : Continuous H := continuous_iff_continuousAt.2 fun u ↦ (hH_deriv u).continuousAt
  have hcoord_lim : ∀ i : Fin p, Tendsto (fun j ↦ z (σ j) i) atTop (𝓝 (x i)) := fun i ↦
    ((PiLp.continuous_apply 2 E i).continuousAt.tendsto).comp hlim
  have hcoord_lb : ∀ i : Fin p, ∃ m : ℝ, ∀ᶠ j in atTop, (m : EReal) < f i (z (σ j) i) := fun i ↦ by
    have hne : f i (x i) ≠ ⊥ := hf_bot i (x i)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, (m : EReal) < f i (x i) := by
      rcases eq_or_ne (f i (x i)) ⊤ with ht | ht
      · exact ⟨0, by rw [ht]; exact EReal.coe_lt_top 0⟩
      · exact ⟨(f i (x i)).toReal - 1, by
          conv_rhs => rw [← EReal.coe_toReal ht hne]
          exact EReal.coe_lt_coe_iff.2 (by linarith)⟩
    exact ⟨m, (hcoord_lim i).eventually (hf_lsc i (x i) (m : EReal) hm)⟩
  choose m hm_ev using hcoord_lb
  have hH_ev : ∀ᶠ j in atTop, H x - 1 < H (z (σ j)) :=
    (hH_cont.tendsto x).comp hlim |>.eventually (Ioi_mem_nhds (by linarith))
  have hx_top : ∀ i : Fin p, f i (x i) ≠ ⊤ := fun i htop ↦ by
    let B : ℝ := (blockCompositeObj H f (z 1)).toReal - (H x - 1) -
      ∑ i' ∈ Finset.univ.erase i, m i' + 1
    have hfi_ev : ∀ᶠ j in atTop, (B : EReal) < f i (z (σ j) i) :=
      (hcoord_lim i).eventually (hf_lsc i (x i) (B : EReal) (by
        change (B : EReal) < f i (x i); rw [htop]; exact EReal.coe_lt_top B))
    have hall_ev : ∀ᶠ j in atTop, ∀ i' ∈ Finset.univ.erase i, (m i' : EReal) < f i' (z (σ j) i') :=
      (Filter.eventually_all_finset (Finset.univ.erase i)).2 fun i' _ ↦ hm_ev i'
    have hge1 : ∀ᶠ j in atTop, 1 ≤ σ j :=
      eventually_atTop.2 ⟨1, fun j hj ↦ hj.trans (hσ.id_le j)⟩
    obtain ⟨j, hB, hall, hHj, hj1⟩ := (hfi_ev.and (hall_ev.and (hH_ev.and hge1))).exists
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hj1
    have hσj_eq : σ j = r + 1 := by omega
    have hle1 : blockCompositeObj H f (z (σ j)) ≤ blockCompositeObj H f (z 1) := by
      have h' := hΨ_anti (Nat.zero_le r)
      simpa [hσj_eq, zero_add] using h'
    have herase_top : (∑ i' ∈ Finset.univ.erase i, f i' (z (σ j) i')) ≠ ⊤ :=
      (ereal_sum_ne_top_iff _ fun i' _ ↦ hf_bot i' _).2 fun i' _ ↦ hσj_eq ▸ hf_succ_top r i'
    have hsum_top : (∑ i' : Fin p, f i' (z (σ j) i')) ≠ ⊤ :=
      (ereal_sum_ne_top_iff _ fun i' _ ↦ hf_bot i' _).2 fun i' _ ↦ hσj_eq ▸ hf_succ_top r i'
    have hsum_gt : ((B + ∑ i' ∈ Finset.univ.erase i, m i' : ℝ) : EReal) <
        ∑ i' : Fin p, f i' (z (σ j) i') := by
      rw [← Finset.add_sum_erase Finset.univ (fun i' ↦ f i' (z (σ j) i')) (Finset.mem_univ i),
        EReal.coe_add]
      have herase_le : ((∑ i' ∈ Finset.univ.erase i, m i' : ℝ) : EReal) ≤
          ∑ i' ∈ Finset.univ.erase i, f i' (z (σ j) i') := by
        have hcoe : ((∑ i' ∈ Finset.univ.erase i, m i' : ℝ) : EReal) =
            ∑ i' ∈ Finset.univ.erase i, (m i' : EReal) := by
          rw [ereal_sum_eq_coe_sum _ (fun _ _ ↦ EReal.coe_ne_bot _) (fun _ _ ↦ EReal.coe_ne_top _)]
          simp
        rw [hcoe]
        exact Finset.sum_le_sum fun i' hi' ↦ (hall i' hi').le
      exact EReal.add_lt_add_of_lt_of_le hB herase_le (EReal.coe_ne_bot _) herase_top
    have hΨ_gt : blockCompositeObj H f (z 1) < blockCompositeObj H f (z (σ j)) := by
      rw [← EReal.coe_toReal (hΨ_succ_top 0) (blockCompositeObj_ne_bot hf_bot (z 1)),
        blockCompositeObj_def]
      calc ((blockCompositeObj H f (z 1)).toReal : EReal)
          < (((H x - 1) + (B + ∑ i' ∈ Finset.univ.erase i, m i') : ℝ) : EReal) :=
            EReal.coe_lt_coe_iff.2 (by dsimp [B]; linarith)
        _ = ((H x - 1 : ℝ) : EReal) + ((B + ∑ i' ∈ Finset.univ.erase i, m i' : ℝ) : EReal) :=
            EReal.coe_add _ _
        _ < (H (z (σ j)) : EReal) + ∑ i' : Fin p, f i' (z (σ j) i') :=
            EReal.add_lt_add_of_lt_of_le (EReal.coe_lt_coe_iff.2 hHj) hsum_gt.le
              (EReal.coe_ne_bot _) hsum_top
    exact hΨ_gt.not_ge hle1
  have hΨx_top : blockCompositeObj H f x ≠ ⊤ := (blockCompositeObj_ne_top_iff hf_bot x).2 hx_top
  refine ⟨hΨx_top, ?_⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : PiLp 2 E)
  have hR_norm : ∀ k, ‖z k‖ ≤ max R 0 := fun k ↦ by
    have hk : dist (z k) 0 ≤ R := Metric.mem_closedBall.1 (hR (mem_range_self k))
    rw [dist_zero_right] at hk
    exact hk.trans (le_max_left R 0)
  let R' : ℝ := 2 * max R 0
  obtain ⟨M, hM_nn, hM_lip⟩ := hgH_lip_bdd (Metric.closedBall 0 R') Metric.isBounded_closedBall
  have hgH_bdd : ∀ k (i : Fin p),
      ‖gH (blockSweepAfter (z k) (z (k + 1)) i.val) i‖ ≤ ‖gH 0‖ + M * R' := fun k i ↦ by
    have hui : blockSweepAfter (z k) (z (k + 1)) i.val ∈ Metric.closedBall (0 : PiLp 2 E) R' := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_blockSweepAfter_le (z k) (z (k + 1)) i.val).trans
        (by dsimp [R']; linarith [hR_norm k, hR_norm (k + 1)])
    have h0_mem : (0 : PiLp 2 E) ∈ Metric.closedBall 0 R' :=
      Metric.mem_closedBall_self (by dsimp [R']; positivity)
    have hlip0 := hM_lip _ hui 0 h0_mem
    rw [sub_zero] at hlip0
    have hnorm_g : ‖gH (blockSweepAfter (z k) (z (k + 1)) i.val)‖ ≤ ‖gH 0‖ + M * R' := by
      have h1 : ‖gH (blockSweepAfter (z k) (z (k + 1)) i.val)‖ - ‖gH 0‖ ≤
          ‖gH (blockSweepAfter (z k) (z (k + 1)) i.val) - gH 0‖ := norm_sub_norm_le _ _
      have h2 : ‖blockSweepAfter (z k) (z (k + 1)) i.val‖ ≤ R' := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hui
      nlinarith [mul_le_mul_of_nonneg_left h2 hM_nn]
    exact (PiLp.norm_apply_le _ i).trans hnorm_g
  have hfi_lim : ∀ i : Fin p, Tendsto (fun j ↦ (f i (z (σ j) i)).toReal) atTop
      (𝓝 (f i (x i)).toReal) := fun i ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlsc_ev : ∀ᶠ j in atTop, (((f i (x i)).toReal - ε : ℝ) : EReal) < f i (z (σ j) i) := by
      have hlt : (((f i (x i)).toReal - ε : ℝ) : EReal) < f i (x i) := by
        conv_rhs => rw [← EReal.coe_toReal (hx_top i) (hf_bot i (x i))]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
      exact (hcoord_lim i).eventually (hf_lsc i (x i) _ hlt)
    have hα_max_nn : 0 ≤ α_max :=
      le_trans hα_low.le ((hα_bd 0 i).1.trans (hα_bd 0 i).2)
    let C : ℝ := 2 * (max R 0 + α_max * (‖gH 0‖ + M * R') + max R 0 + ‖x i‖) + 1
    have hC_pos : 0 < C := by dsimp [C]; positivity
    have hdist_ev : ∀ᶠ j in atTop, ‖z (σ j) i - x i‖ < (2 * α_low * ε) / C := by
      have h0 : Tendsto (fun j ↦ ‖z (σ j) i - x i‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.1
          (sub_self (x i) ▸ (hcoord_lim i).sub tendsto_const_nhds)
      exact h0.eventually (Iio_mem_nhds (div_pos (by positivity) hC_pos))
    have hge1 : ∀ᶠ j in atTop, 1 ≤ σ j :=
      eventually_atTop.2 ⟨1, fun j hj ↦ hj.trans (hσ.id_le j)⟩
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hlsc_ev.and (hdist_ev.and hge1))
    refine ⟨J, fun j hj ↦ ?_⟩
    obtain ⟨hlsc_j, hdist_j, hj1⟩ := hJ j hj
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hj1
    have hk_eq : σ j = k + 1 := by omega
    have htop_j : f i (z (σ j) i) ≠ ⊤ := hk_eq ▸ hf_succ_top k i
    have hlow_j : (f i (x i)).toReal - ε < (f i (z (σ j) i)).toReal := by
      rw [← EReal.coe_toReal htop_j (hf_bot i _), EReal.coe_lt_coe_iff] at hlsc_j
      exact hlsc_j
    have hαki_pos : 0 < α k i := lt_of_lt_of_le hα_low (hα_bd k i).1
    have hmin := apply_add_le_apply_add_of_mem_moreauYosidaResolvent
      (Real.toNNReal_pos.2 hαki_pos) (hprox k i) (x i)
    rw [Real.coe_toNNReal _ hαki_pos.le, ← EReal.coe_toReal (hf_succ_top k i) (hf_bot i _),
      ← EReal.coe_toReal (hx_top i) (hf_bot i _), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hmin
    let c := z k i - α k i • gH (blockSweepAfter (z k) (z (k + 1)) i.val) i
    have hc_norm : ‖c‖ ≤ max R 0 + α_max * (‖gH 0‖ + M * R') := by
      calc ‖c‖ ≤ ‖z k i‖ + ‖α k i • gH (blockSweepAfter (z k) (z (k + 1)) i.val) i‖ :=
            norm_sub_le _ _
        _ ≤ ‖z k‖ + α k i * ‖gH (blockSweepAfter (z k) (z (k + 1)) i.val) i‖ := by
            rw [norm_smul, Real.norm_of_nonneg hαki_pos.le]
            exact add_le_add (PiLp.norm_apply_le _ i) le_rfl
        _ ≤ max R 0 + α_max * (‖gH 0‖ + M * R') :=
            add_le_add (hR_norm k) (mul_le_mul (hα_bd k i).2 (hgH_bdd k i)
              (norm_nonneg _) hα_max_nn)
    have hsq_diff : dist c (x i) ^ 2 - dist c (z (k + 1) i) ^ 2 ≤ C * ‖z (k + 1) i - x i‖ := by
      have hdiff_eq : dist c (x i) ^ 2 - dist c (z (k + 1) i) ^ 2 =
          (dist c (x i) + dist c (z (k + 1) i)) * (dist c (x i) - dist c (z (k + 1) i)) := by ring
      have htri : dist c (x i) - dist c (z (k + 1) i) ≤ ‖z (k + 1) i - x i‖ := by
        rw [dist_eq_norm, dist_eq_norm]
        calc ‖c - x i‖ - ‖c - z (k + 1) i‖ ≤ ‖(c - x i) - (c - z (k + 1) i)‖ :=
              norm_sub_norm_le _ _
          _ = ‖z (k + 1) i - x i‖ := by congr 1; abel
      have hsum_le : dist c (x i) + dist c (z (k + 1) i) ≤ C := by
        rw [dist_eq_norm, dist_eq_norm]; dsimp [C]
        linarith [norm_sub_le c (x i), norm_sub_le c (z (k + 1) i),
          (PiLp.norm_apply_le _ i).trans (hR_norm (k + 1)), le_max_right R 0, norm_nonneg (x i)]
      rw [hdiff_eq]
      exact (mul_le_mul_of_nonneg_left htri (add_nonneg dist_nonneg dist_nonneg)).trans
        (mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _))
    have hup_j : (f i (z (σ j) i)).toReal < (f i (x i)).toReal + ε := by
      have hdiv_le : (dist c (x i) ^ 2 - dist c (z (k + 1) i) ^ 2) / (2 * α k i) ≤
          (C * ‖z (k + 1) i - x i‖) / (2 * α_low) := by
        have h1 : (dist c (x i) ^ 2 - dist c (z (k + 1) i) ^ 2) / (2 * α k i) ≤
            (C * ‖z (k + 1) i - x i‖) / (2 * α k i) :=
          div_le_div_of_nonneg_right hsq_diff (by positivity)
        have h2 : (C * ‖z (k + 1) i - x i‖) / (2 * α k i) ≤
            (C * ‖z (k + 1) i - x i‖) / (2 * α_low) :=
          div_le_div_of_nonneg_left (mul_nonneg hC_pos.le (norm_nonneg _)) (by positivity)
            (mul_le_mul_of_nonneg_left (hα_bd k i).1 two_pos.le)
        exact h1.trans h2
      have hlt_eps : (C * ‖z (k + 1) i - x i‖) / (2 * α_low) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        rw [hk_eq] at hdist_j
        have := (lt_div_iff₀ hC_pos).1 hdist_j
        linarith
      rw [hk_eq]
      have hmin' : (f i (z (k + 1) i)).toReal ≤ (f i (x i)).toReal +
          (dist c (x i) ^ 2 - dist c (z (k + 1) i) ^ 2) / (2 * α k i) := by
        rw [sub_div]; linarith
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hsum_lim : Tendsto (fun j ↦ H (z (σ j)) + ∑ i : Fin p, (f i (z (σ j) i)).toReal)
      atTop (𝓝 (H x + ∑ i : Fin p, (f i (x i)).toReal)) :=
    ((hH_cont.tendsto x).comp hlim).add
      (tendsto_finset_sum_real Finset.univ fun i _ ↦ hfi_lim i)
  have hΨx_toReal : (blockCompositeObj H f x).toReal = H x + ∑ i : Fin p, (f i (x i)).toReal := by
    rw [blockCompositeObj_def,
      ereal_sum_eq_coe_sum Finset.univ (fun i _ ↦ hf_bot i _) (fun i _ ↦ hx_top i),
      ← EReal.coe_add, EReal.toReal_coe]
  rw [hΨx_toReal]
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_atTop.2 ⟨1, fun j hj ↦ hj.trans (hσ.id_le j)⟩] with j hj
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hj
  have hk_eq : σ j = k + 1 := by omega
  rw [hk_eq, blockCompositeObj_def,
    ereal_sum_eq_coe_sum Finset.univ (fun i _ ↦ hf_bot i _) (fun i _ ↦ hf_succ_top k i),
    ← EReal.coe_add, EReal.toReal_coe]

/-- **Global finite-length convergence of `p`-block cyclic sPALM** under the subdifferential KL
property: every bounded `IsBlockSPalmSeq` sequence has finite length and converges to a critical
point of `blockCompositeObj H f`. -/
theorem tendsto_of_isBlockSPalmSeq [∀ i, FiniteDimensional ℝ (E i)]
    {H : PiLp 2 E → ℝ} {gH : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {δ : Fin p → ℝ} {α_low α_max : ℝ} {α : ℕ → Fin p → ℝ}
    {z : ℕ → PiLp 2 E}
    (hsp : IsBlockSPalmSeq H gH f δ α_low α_max α z)
    (hf_bot : ∀ i u, f i u ≠ ⊥)
    (hf_dom : ∀ i, ∃ u₀, f i u₀ ≠ ⊤)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hH_deriv : ∀ u, HasFDerivAt H (innerSL ℝ (gH u)) u)
    (hgH_lip_bdd : ∀ s : Set (PiLp 2 E), Bornology.IsBounded s →
      ∃ M ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ‖gH u - gH v‖ ≤ M * ‖u - v‖)
    (hkl : VariationalAnalysis.IsSubdiffKLFun (blockCompositeObj H f))
    (hbdd : Bornology.IsBounded (range z)) :
    (∀ x ∈ omegaLimitSet z,
      (0 : PiLp 2 E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff (blockCompositeObj H f) x) ∧
      Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      ∃ z_star : PiLp 2 E, Tendsto z atTop (𝓝 z_star) ∧
        (0 : PiLp 2 E →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (blockCompositeObj H f) z_star := by
  have hC1 := blockSPalm_sufficient_decrease hsp
  have hC2 := blockSPalm_relative_error hsp hf_bot hf_dom hH_deriv hgH_lip_bdd hbdd
  let z' : ℕ → PiLp 2 E := fun k ↦ z (k + 1)
  have hbdd' : Bornology.IsBounded (range z') :=
    hbdd.subset (by rintro _ ⟨k, rfl⟩; exact mem_range_self (k + 1))
  have htop' : ∀ k, blockCompositeObj H f (z' k) ≠ ⊤ := fun k ↦
    (blockCompositeObj_ne_top_iff hf_bot _).2 fun i ↦ by
      rcases hsp with ⟨_, hα_low, hα_bd, hprox, _⟩
      exact ne_top_of_mem_moreauYosidaResolvent (lt_of_lt_of_le hα_low (hα_bd k i).1)
        (hf_dom i) (hprox k i)
  have hH1' : ∃ a > (0 : ℝ), ∀ k,
      blockCompositeObj H f (z' (k + 1)) + ((a * ‖z' (k + 1) - z' k‖ ^ 2 : ℝ) : EReal) ≤
        blockCompositeObj H f (z' k) := by
    rcases hC1 with ⟨γ₁, hγ₁, h⟩
    exact ⟨γ₁, hγ₁, fun k ↦ h (k + 1)⟩
  have hH2' : ∃ b > (0 : ℝ), ∀ k,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff (blockCompositeObj H f) (z' (k + 1)),
        ‖w‖ ≤ b * ‖z' (k + 1) - z' k‖ := by
    rcases hC2 with ⟨γ₂, hγ₂, h⟩
    exact ⟨γ₂, hγ₂, fun k ↦ h (k + 1)⟩
  have hH3' : ∀ (x : PiLp 2 E) (σ : ℕ → ℕ), StrictMono σ → Tendsto (z' ∘ σ) atTop (𝓝 x) →
      blockCompositeObj H f x ≠ ⊤ ∧
        Tendsto (fun j ↦ (blockCompositeObj H f (z' (σ j))).toReal) atTop
          (𝓝 (blockCompositeObj H f x).toReal) := fun x σ hσ hlim ↦
    blockSPalm_subseq_tendsto hsp hf_bot hf_dom hf_lsc hH_deriv hgH_lip_bdd hbdd
      (σ := fun j ↦ σ j + 1) (fun _ _ hab ↦ Nat.add_lt_add_right (hσ hab) 1) hlim
  obtain ⟨_, _, hsumm', z_star, hz'_lim, hcrit⟩ :=
    summable_norm_sub_and_tendsto_of_kl_descent (blockCompositeObj_ne_bot hf_bot) hkl hbdd' htop'
      hH1' hH2' hH3'
  have hz_lim : Tendsto z atTop (𝓝 z_star) := (tendsto_add_atTop_iff_nat 1).1 hz'_lim
  have hsumm : Summable (fun k ↦ ‖z (k + 1) - z k‖) := (summable_nat_add_iff 1).1 hsumm'
  refine ⟨fun x hx ↦ ?_, hsumm, z_star, hz_lim, hcrit⟩
  obtain ⟨σ, hσ, hσ_lim⟩ := mem_omegaLimitSet_iff_exists_subseq.1 hx
  have hxeq : x = z_star := tendsto_nhds_unique hσ_lim (hz_lim.comp hσ.tendsto_atTop)
  rwa [hxeq]

/-- **Global finite-length convergence of `p`-block cyclic PALM** under the subdifferential KL
property: every bounded `IsBlockPalmSeq` with partial smoothness along sweeps and uniformly bounded
smoothness parameters converges with finite length to a critical point. -/
theorem tendsto_of_isBlockPalmSeq [∀ i, FiniteDimensional ℝ (E i)]
    {H : PiLp 2 E → ℝ} {gH : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {L_est : ℕ → Fin p → ℝ} {η μ : Fin p → ℝ} {z : ℕ → PiLp 2 E}
    (hpalm : IsBlockPalmSeq gH f L_est η μ z)
    (hf_bot : ∀ i u, f i u ≠ ⊥)
    (hf_dom : ∀ i, ∃ u₀, f i u₀ ≠ ⊤)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hH_deriv : ∀ u, HasFDerivAt H (innerSL ℝ (gH u)) u)
    (hgH_lip_bdd : ∀ s : Set (PiLp 2 E), Bornology.IsBounded s →
      ∃ M ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ‖gH u - gH v‖ ≤ M * ‖u - v‖)
    (hpart : ∀ k (i : Fin p),
      H (blockSweepAfter (z k) (z (k + 1)) (i.val + 1)) ≤
        H (blockSweepAfter (z k) (z (k + 1)) i.val) +
          ⟪gH (blockSweepAfter (z k) (z (k + 1)) i.val) i, z (k + 1) i - z k i⟫ +
          L_est k i / 2 * ‖z (k + 1) i - z k i‖ ^ 2)
    (hsup : ∃ L_sup : Fin p → ℝ, ∀ k i, L_est k i ≤ L_sup i)
    (hkl : VariationalAnalysis.IsSubdiffKLFun (blockCompositeObj H f))
    (hbdd : Bornology.IsBounded (range z)) :
    (∀ x ∈ omegaLimitSet z,
      (0 : PiLp 2 E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff (blockCompositeObj H f) x) ∧
      Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      ∃ z_star : PiLp 2 E, Tendsto z atTop (𝓝 z_star) ∧
        (0 : PiLp 2 E →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (blockCompositeObj H f) z_star := by
  obtain ⟨δ, α_low, α_max, α, hsp⟩ := hpalm.isBlockSPalmSeq hf_bot hpart hsup
  exact tendsto_of_isBlockSPalmSeq hsp hf_bot hf_dom hf_lsc hH_deriv hgH_lip_bdd hkl hbdd

/-- **Semialgebraic `p`-block cyclic sPALM convergence**: if `blockCompositeObj H f` pulls back to
an `IsSemialgebraicEReal` functional along `e : (Fin n → ℝ) ≃L[ℝ] PiLp 2 E`, then every bounded
`IsBlockSPalmSeq` sequence converges with finite length to a critical point. -/
theorem tendsto_of_isBlockSPalmSeq_of_isSemialgebraicEReal [∀ i, FiniteDimensional ℝ (E i)]
    {n : ℕ} (e : (Fin n → ℝ) ≃L[ℝ] PiLp 2 E)
    {H : PiLp 2 E → ℝ} {gH : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {δ : Fin p → ℝ} {α_low α_max : ℝ} {α : ℕ → Fin p → ℝ}
    {z : ℕ → PiLp 2 E}
    (hsp : IsBlockSPalmSeq H gH f δ α_low α_max α z)
    (hf_bot : ∀ i u, f i u ≠ ⊥)
    (hf_dom : ∀ i, ∃ u₀, f i u₀ ≠ ⊤)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hH_deriv : ∀ u, HasFDerivAt H (innerSL ℝ (gH u)) u)
    (hgH_lip_bdd : ∀ s : Set (PiLp 2 E), Bornology.IsBounded s →
      ∃ M ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ‖gH u - gH v‖ ≤ M * ‖u - v‖)
    (hsa : VariationalAnalysis.IsSemialgebraicEReal (blockCompositeObj H f ∘ e))
    (hbdd : Bornology.IsBounded (range z)) :
    (∀ x ∈ omegaLimitSet z,
      (0 : PiLp 2 E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff (blockCompositeObj H f) x) ∧
      Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      ∃ z_star : PiLp 2 E, Tendsto z atTop (𝓝 z_star) ∧
        (0 : PiLp 2 E →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (blockCompositeObj H f) z_star :=
  tendsto_of_isBlockSPalmSeq hsp hf_bot hf_dom hf_lsc hH_deriv hgH_lip_bdd
    (VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp e hsa) hbdd

/-- **Semialgebraic `p`-block cyclic PALM convergence**: semialgebraic specialization of
`tendsto_of_isBlockPalmSeq`. -/
theorem tendsto_of_isBlockPalmSeq_of_isSemialgebraicEReal [∀ i, FiniteDimensional ℝ (E i)]
    {n : ℕ} (e : (Fin n → ℝ) ≃L[ℝ] PiLp 2 E)
    {H : PiLp 2 E → ℝ} {gH : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {L_est : ℕ → Fin p → ℝ} {η μ : Fin p → ℝ} {z : ℕ → PiLp 2 E}
    (hpalm : IsBlockPalmSeq gH f L_est η μ z)
    (hf_bot : ∀ i u, f i u ≠ ⊥)
    (hf_dom : ∀ i, ∃ u₀, f i u₀ ≠ ⊤)
    (hf_lsc : ∀ i, LowerSemicontinuous (f i))
    (hH_deriv : ∀ u, HasFDerivAt H (innerSL ℝ (gH u)) u)
    (hgH_lip_bdd : ∀ s : Set (PiLp 2 E), Bornology.IsBounded s →
      ∃ M ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ‖gH u - gH v‖ ≤ M * ‖u - v‖)
    (hpart : ∀ k (i : Fin p),
      H (blockSweepAfter (z k) (z (k + 1)) (i.val + 1)) ≤
        H (blockSweepAfter (z k) (z (k + 1)) i.val) +
          ⟪gH (blockSweepAfter (z k) (z (k + 1)) i.val) i, z (k + 1) i - z k i⟫ +
          L_est k i / 2 * ‖z (k + 1) i - z k i‖ ^ 2)
    (hsup : ∃ L_sup : Fin p → ℝ, ∀ k i, L_est k i ≤ L_sup i)
    (hsa : VariationalAnalysis.IsSemialgebraicEReal (blockCompositeObj H f ∘ e))
    (hbdd : Bornology.IsBounded (range z)) :
    (∀ x ∈ omegaLimitSet z,
      (0 : PiLp 2 E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff (blockCompositeObj H f) x) ∧
      Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      ∃ z_star : PiLp 2 E, Tendsto z atTop (𝓝 z_star) ∧
        (0 : PiLp 2 E →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (blockCompositeObj H f) z_star :=
  tendsto_of_isBlockPalmSeq hpalm hf_bot hf_dom hf_lsc hH_deriv hgH_lip_bdd hpart hsup
    (VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp e hsa) hbdd

end BlockConvergence

/-! ### Two-block `E₁ × E₂` convenience specializations and `[Nontrivial]` witnesses -/

section TwoBlockSpecializations

universe u

/-- Dependent two-block fiber family indexing `E₁` at `0 : Fin 2` and `E₂` at `1 : Fin 2`. -/
@[expose] def twoBlockFiber (E₁ E₂ : Type u) : Fin 2 → Type u
  | ⟨0, _⟩ => E₁
  | ⟨1, _⟩ => E₂

instance instNormedAddCommGroupTwoBlockFiber {E₁ E₂ : Type u}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (i : Fin 2) :
    NormedAddCommGroup (twoBlockFiber E₁ E₂ i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (NormedAddCommGroup E₁)
  | ⟨1, _⟩ => inferInstanceAs (NormedAddCommGroup E₂)

instance instInnerProductSpaceTwoBlockFiber {E₁ E₂ : Type u}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] (i : Fin 2) :
    InnerProductSpace ℝ (twoBlockFiber E₁ E₂ i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (InnerProductSpace ℝ E₁)
  | ⟨1, _⟩ => inferInstanceAs (InnerProductSpace ℝ E₂)

instance instFiniteDimensionalTwoBlockFiber {E₁ E₂ : Type u}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] (i : Fin 2) :
    FiniteDimensional ℝ (twoBlockFiber E₁ E₂ i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (FiniteDimensional ℝ E₁)
  | ⟨1, _⟩ => inferInstanceAs (FiniteDimensional ℝ E₂)

/-- Canonical continuous linear equivalence between `E₁ × E₂` and `PiLp 2 (twoBlockFiber E₁ E₂)`.
-/
@[expose] def twoBlockEquiv (E₁ E₂ : Type u)
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] :
    (E₁ × E₂) ≃L[ℝ] PiLp 2 (twoBlockFiber E₁ E₂) :=
  { toFun := fun p ↦ WithLp.toLp 2 (fun i ↦ match i with
      | ⟨0, _⟩ => p.1
      | ⟨1, _⟩ => p.2)
    invFun := fun u ↦ (u 0, u 1)
    left_inv := fun _ ↦ rfl
    right_inv := fun u ↦ by ext i; fin_cases i <;> rfl
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
    continuous_toFun := by
      have h : Continuous (fun p : E₁ × E₂ ↦ (fun i : Fin 2 ↦ match i with
          | ⟨0, _⟩ => p.1
          | ⟨1, _⟩ => p.2 : ∀ i, twoBlockFiber E₁ E₂ i)) :=
        continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
      exact (PiLp.continuousLinearEquiv 2 ℝ (twoBlockFiber E₁ E₂)).symm.continuous.comp h
    continuous_invFun :=
      (PiLp.continuous_apply 2 (twoBlockFiber E₁ E₂) 0).prodMk
        (PiLp.continuous_apply 2 (twoBlockFiber E₁ E₂) 1) }

@[simp, grind =] theorem twoBlockEquiv_apply_zero {E₁ E₂ : Type u}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] (p : E₁ × E₂) :
    twoBlockEquiv E₁ E₂ p 0 = p.1 := rfl

@[simp, grind =] theorem twoBlockEquiv_apply_one {E₁ E₂ : Type u}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] (p : E₁ × E₂) :
    twoBlockEquiv E₁ E₂ p 1 = p.2 := rfl

@[simp, grind =] theorem twoBlockEquiv_symm_apply {E₁ E₂ : Type u}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] (u : PiLp 2 (twoBlockFiber E₁ E₂)) :
    (twoBlockEquiv E₁ E₂).symm u = (u 0, u 1) := rfl

/-- **Two-block sPALM global finite-length convergence on `E₁ × E₂`**: for
`Ψ(x, y) = H(x, y) + f₁(x) + f₂(y)`, every bounded two-block curvilinear-Armijo sequence with
safeguarded stepsizes `0 < α_low ≤ α₁ k, α₂ k ≤ α_max` converges with finite length to a critical
point of `Ψ`. -/
theorem tendsto_of_isTwoBlockSPalmSeq {E₁ E₂ : Type u}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H : E₁ × E₂ → ℝ} {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂}
    {f₁ : E₁ → EReal} {f₂ : E₂ → EReal}
    {δ₁ δ₂ α_low α_max : ℝ} {α₁ α₂ : ℕ → ℝ} {x : ℕ → E₁} {y : ℕ → E₂}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hα_low : 0 < α_low)
    (hα₁_bd : ∀ k, α_low ≤ α₁ k ∧ α₁ k ≤ α_max)
    (hα₂_bd : ∀ k, α_low ≤ α₂ k ∧ α₂ k ≤ α_max)
    (hprox₁ : ∀ k, x (k + 1) ∈ moreauYosidaResolvent f₁ (Real.toNNReal (α₁ k))
      (x k - α₁ k • g₁ (x k, y k)))
    (hprox₂ : ∀ k, y (k + 1) ∈ moreauYosidaResolvent f₂ (Real.toNNReal (α₂ k))
      (y k - α₂ k • g₂ (x (k + 1), y k)))
    (harm₁ : ∀ k, (H (x (k + 1), y k) : EReal) + f₁ (x (k + 1)) +
      (((δ₁ / (2 * α₁ k)) * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤
      (H (x k, y k) : EReal) + f₁ (x k))
    (harm₂ : ∀ k, (H (x (k + 1), y (k + 1)) : EReal) + f₂ (y (k + 1)) +
      (((δ₂ / (2 * α₂ k)) * ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) ≤
      (H (x (k + 1), y k) : EReal) + f₂ (y k))
    (hf₁_bot : ∀ u, f₁ u ≠ ⊥) (hf₂_bot : ∀ v, f₂ v ≠ ⊥)
    (hf₁_dom : ∃ u₀, f₁ u₀ ≠ ⊤) (hf₂_dom : ∃ v₀, f₂ v₀ ≠ ⊤)
    (hf₁_lsc : LowerSemicontinuous f₁) (hf₂_lsc : LowerSemicontinuous f₂)
    (hH_deriv : ∀ p : E₁ × E₂, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ E₁ E₂) + (innerSL ℝ (g₂ p)).comp (.snd ℝ E₁ E₂)) p)
    (hg_lip_bdd : ∀ s : Set (E₁ × E₂), Bornology.IsBounded s →
      ∃ M ≥ (0 : ℝ), ∀ p ∈ s, ∀ q ∈ s,
        ‖g₁ p - g₁ q‖ ≤ M * ‖p - q‖ ∧ ‖g₂ p - g₂ q‖ ≤ M * ‖p - q‖)
    (hkl : VariationalAnalysis.IsSubdiffKLFun (fun p : E₁ × E₂ ↦ (H p : EReal) + f₁ p.1 + f₂ p.2))
    (hbdd : Bornology.IsBounded (range fun k ↦ (x k, y k))) :
    (∀ p ∈ omegaLimitSet (fun k ↦ (x k, y k)),
      (0 : E₁ × E₂ →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (fun q : E₁ × E₂ ↦ (H q : EReal) + f₁ q.1 + f₂ q.2) p) ∧
      Summable (fun k ↦ ‖(x (k + 1), y (k + 1)) - (x k, y k)‖) ∧
      ∃ z_star : E₁ × E₂, Tendsto (fun k ↦ (x k, y k)) atTop (𝓝 z_star) ∧
        (0 : E₁ × E₂ →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff
            (fun q : E₁ × E₂ ↦ (H q : EReal) + f₁ q.1 + f₂ q.2) z_star := by
  let e := twoBlockEquiv E₁ E₂
  let H' : PiLp 2 (twoBlockFiber E₁ E₂) → ℝ := fun u ↦ H (e.symm u)
  let gH' : PiLp 2 (twoBlockFiber E₁ E₂) → PiLp 2 (twoBlockFiber E₁ E₂) :=
    fun u ↦ e (g₁ (e.symm u), g₂ (e.symm u))
  let f' : ∀ i : Fin 2, twoBlockFiber E₁ E₂ i → EReal := fun i ↦ match i with
    | ⟨0, _⟩ => f₁
    | ⟨1, _⟩ => f₂
  let δ' : Fin 2 → ℝ := fun i ↦ match i with | ⟨0, _⟩ => δ₁ | ⟨1, _⟩ => δ₂
  let α' : ℕ → Fin 2 → ℝ := fun k i ↦ match i with | ⟨0, _⟩ => α₁ k | ⟨1, _⟩ => α₂ k
  let z' : ℕ → PiLp 2 (twoBlockFiber E₁ E₂) := fun k ↦ e (x k, y k)
  have hΨ_eq : blockCompositeObj H' f' ∘ e =
      fun p : E₁ × E₂ ↦ (H p : EReal) + f₁ p.1 + f₂ p.2 := by
    ext p
    simp only [Function.comp_apply, blockCompositeObj_def, H', f', Fin.sum_univ_two,
      ContinuousLinearEquiv.symm_apply_apply, e, twoBlockEquiv_apply_zero, twoBlockEquiv_apply_one,
      add_assoc]
  have hsweep0 : ∀ k, blockSweepAfter (z' k) (z' (k + 1)) 0 = e (x k, y k) := fun k ↦ by
    ext i; fin_cases i <;> rfl
  have hsweep1 : ∀ k, blockSweepAfter (z' k) (z' (k + 1)) 1 = e (x (k + 1), y k) := fun k ↦ by
    ext i; fin_cases i <;> rfl
  have hsweep2 : ∀ k, blockSweepAfter (z' k) (z' (k + 1)) 2 = e (x (k + 1), y (k + 1)) := fun k ↦ by
    ext i; fin_cases i <;> rfl
  have hsp : IsBlockSPalmSeq H' gH' f' δ' α_low α_max α' z' := by
    refine ⟨fun i ↦ by fin_cases i <;> assumption, hα_low,
      fun k i ↦ by fin_cases i <;> [exact hα₁_bd k; exact hα₂_bd k],
      fun k i ↦ by
        fin_cases i
        · rw [hsweep0]; exact hprox₁ k
        · rw [hsweep1]; exact hprox₂ k,
      fun k i ↦ by
        fin_cases i
        · rw [hsweep0, hsweep1]; exact harm₁ k
        · rw [hsweep1, hsweep2]; exact harm₂ k⟩
  have hH'_deriv : ∀ u, HasFDerivAt H' (innerSL ℝ (gH' u)) u := fun u ↦ by
    have hcomp := (hH_deriv (e.symm u)).comp u e.symm.toContinuousLinearMap.hasFDerivAt
    have heq : (((innerSL ℝ (g₁ (e.symm u))).comp (.fst ℝ E₁ E₂) +
        (innerSL ℝ (g₂ (e.symm u))).comp (.snd ℝ E₁ E₂)).comp e.symm.toContinuousLinearMap) =
        innerSL ℝ (gH' u) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, add_apply, innerSL_apply_apply,
        ContinuousLinearEquiv.coe_coe, PiLp.inner_apply, Fin.sum_univ_two]
      rfl
    rwa [heq] at hcomp
  have hgH'_lip : ∀ s : Set (PiLp 2 (twoBlockFiber E₁ E₂)), Bornology.IsBounded s →
      ∃ M ≥ (0 : ℝ), ∀ u ∈ s, ∀ v ∈ s, ‖gH' u - gH' v‖ ≤ M * ‖u - v‖ := fun s hs ↦ by
    have hs' : Bornology.IsBounded (e.symm '' s) :=
      e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hs
    obtain ⟨M, hM_nn, hM⟩ := hg_lip_bdd (e.symm '' s) hs'
    refine ⟨2 * M * ‖(e.symm : PiLp 2 (twoBlockFiber E₁ E₂) →L[ℝ] E₁ × E₂)‖, by positivity,
      fun u hu v hv ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hM (e.symm u) ⟨u, hu, rfl⟩ (e.symm v) ⟨v, hv, rfl⟩
    set T := M * ‖(e.symm : PiLp 2 (twoBlockFiber E₁ E₂) →L[ℝ] E₁ × E₂)‖ * ‖u - v‖
    have hT : M * ‖e.symm u - e.symm v‖ ≤ T := by
      rw [← map_sub]; dsimp [T]; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (e.symm.toContinuousLinearMap.le_opNorm (u - v)) hM_nn
    have hsq : ‖gH' u - gH' v‖ ^ 2 ≤ (2 * T) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      change ‖g₁ (e.symm u) - g₁ (e.symm v)‖ ^ 2 + ‖g₂ (e.symm u) - g₂ (e.symm v)‖ ^ 2 ≤ _
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (h1.trans hT) 2,
        pow_le_pow_left₀ (norm_nonneg _) (h2.trans hT) 2, sq_nonneg T]
    have h2T : 0 ≤ 2 * T := by positivity
    simpa [T, mul_assoc] using show ‖gH' u - gH' v‖ ≤ 2 * T from
      by nlinarith [norm_nonneg (gH' u - gH' v)]
  have hkl' : VariationalAnalysis.IsSubdiffKLFun (blockCompositeObj H' f') :=
    (VariationalAnalysis.isSubdiffKLFun_comp_continuousLinearEquiv e).1 (hΨ_eq.symm ▸ hkl)
  have hbdd' : Bornology.IsBounded (range z') := by
    have hr : range z' = e '' range (fun k ↦ (x k, y k)) := by ext u; simp [z']
    rw [hr]; exact e.toContinuousLinearMap.lipschitzWith.isBounded_image hbdd
  obtain ⟨_, hsumm', u_star, hu_lim, hcrit'⟩ := tendsto_of_isBlockSPalmSeq hsp
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption) hH'_deriv hgH'_lip hkl' hbdd'
  have hz_lim : Tendsto (fun k ↦ (x k, y k)) atTop (𝓝 (e.symm u_star)) := by
    simpa [z', Function.comp_def] using (e.symm.continuous.tendsto u_star).comp hu_lim
  have hcrit : (0 : E₁ × E₂ →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (fun q : E₁ × E₂ ↦ (H q : EReal) + f₁ q.1 + f₂ q.2)
        (e.symm u_star) := by
    rw [← hΨ_eq]
    have hzero : (0 : E₁ × E₂ →L[ℝ] ℝ) =
        (0 : PiLp 2 (twoBlockFiber E₁ E₂) →L[ℝ] ℝ).comp (e : E₁ × E₂ →L[ℝ] _) :=
      (ContinuousLinearMap.zero_comp _).symm
    rw [hzero, VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv e,
      ContinuousLinearEquiv.apply_symm_apply]
    exact hcrit'
  have hsumm : Summable (fun k ↦ ‖(x (k + 1), y (k + 1)) - (x k, y k)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hsumm'.mul_left ‖(e.symm : PiLp 2 (twoBlockFiber E₁ E₂) →L[ℝ] E₁ × E₂)‖)
    have heq : (x (k + 1), y (k + 1)) - (x k, y k) = e.symm (z' (k + 1) - z' k) := by
      simp [z']
    rw [heq]
    exact e.symm.toContinuousLinearMap.le_opNorm _
  refine ⟨fun p hp ↦ ?_, hsumm, e.symm u_star, hz_lim, hcrit⟩
  obtain ⟨σ, hσ, hσ_lim⟩ := mem_omegaLimitSet_iff_exists_subseq.1 hp
  have hpeq : p = e.symm u_star := tendsto_nhds_unique hσ_lim (hz_lim.comp hσ.tendsto_atTop)
  rwa [hpeq]

/-- **Two-block constant / partial-Lipschitz PALM global finite-length convergence on `E₁ × E₂`**:
for `Ψ(x, y) = H(x, y) + f₁(x) + f₂(y)`, every bounded two-block PALM sequence with `η₁, η₂ > 1`,
`μ₁, μ₂ > 0`, and partial Lipschitz gradients `L₁(y_k), L₂(x_{k+1})` uniformly bounded above
converges with finite length to a critical point of `Ψ`. -/
theorem tendsto_of_isTwoBlockPalmSeq {E₁ E₂ : Type u}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H : E₁ × E₂ → ℝ} {g₁ : E₁ × E₂ → E₁} {g₂ : E₁ × E₂ → E₂}
    {f₁ : E₁ → EReal} {f₂ : E₂ → EReal}
    {L₁ L₂ : ℕ → ℝ} {η₁ η₂ μ₁ μ₂ : ℝ} {x : ℕ → E₁} {y : ℕ → E₂}
    (hη₁ : 1 < η₁) (hη₂ : 1 < η₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hL₁_sup : ∃ L₁_sup : ℝ, ∀ k, L₁ k ≤ L₁_sup) (hL₂_sup : ∃ L₂_sup : ℝ, ∀ k, L₂ k ≤ L₂_sup)
    (hprox₁ : ∀ k, let α := 1 / max (η₁ * L₁ k) μ₁
      x (k + 1) ∈ moreauYosidaResolvent f₁ (Real.toNNReal α) (x k - α • g₁ (x k, y k)))
    (hprox₂ : ∀ k, let α := 1 / max (η₂ * L₂ k) μ₂
      y (k + 1) ∈ moreauYosidaResolvent f₂ (Real.toNNReal α) (y k - α • g₂ (x (k + 1), y k)))
    (hpart₁ : ∀ k, H (x (k + 1), y k) ≤ H (x k, y k) + ⟪g₁ (x k, y k), x (k + 1) - x k⟫ +
      L₁ k / 2 * ‖x (k + 1) - x k‖ ^ 2)
    (hpart₂ : ∀ k, H (x (k + 1), y (k + 1)) ≤ H (x (k + 1), y k) +
      ⟪g₂ (x (k + 1), y k), y (k + 1) - y k⟫ + L₂ k / 2 * ‖y (k + 1) - y k‖ ^ 2)
    (hf₁_bot : ∀ u, f₁ u ≠ ⊥) (hf₂_bot : ∀ v, f₂ v ≠ ⊥)
    (hf₁_dom : ∃ u₀, f₁ u₀ ≠ ⊤) (hf₂_dom : ∃ v₀, f₂ v₀ ≠ ⊤)
    (hf₁_lsc : LowerSemicontinuous f₁) (hf₂_lsc : LowerSemicontinuous f₂)
    (hH_deriv : ∀ p : E₁ × E₂, HasFDerivAt H
      ((innerSL ℝ (g₁ p)).comp (.fst ℝ E₁ E₂) + (innerSL ℝ (g₂ p)).comp (.snd ℝ E₁ E₂)) p)
    (hg_lip_bdd : ∀ s : Set (E₁ × E₂), Bornology.IsBounded s →
      ∃ M ≥ (0 : ℝ), ∀ p ∈ s, ∀ q ∈ s,
        ‖g₁ p - g₁ q‖ ≤ M * ‖p - q‖ ∧ ‖g₂ p - g₂ q‖ ≤ M * ‖p - q‖)
    (hkl : VariationalAnalysis.IsSubdiffKLFun (fun p : E₁ × E₂ ↦ (H p : EReal) + f₁ p.1 + f₂ p.2))
    (hbdd : Bornology.IsBounded (range fun k ↦ (x k, y k))) :
    (∀ p ∈ omegaLimitSet (fun k ↦ (x k, y k)),
      (0 : E₁ × E₂ →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (fun q : E₁ × E₂ ↦ (H q : EReal) + f₁ q.1 + f₂ q.2) p) ∧
      Summable (fun k ↦ ‖(x (k + 1), y (k + 1)) - (x k, y k)‖) ∧
      ∃ z_star : E₁ × E₂, Tendsto (fun k ↦ (x k, y k)) atTop (𝓝 z_star) ∧
        (0 : E₁ × E₂ →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff
            (fun q : E₁ × E₂ ↦ (H q : EReal) + f₁ q.1 + f₂ q.2) z_star := by
  rcases hL₁_sup with ⟨L₁_sup, hL₁⟩
  rcases hL₂_sup with ⟨L₂_sup, hL₂⟩
  let δ₁ : ℝ := 1 - 1 / η₁
  let δ₂ : ℝ := 1 - 1 / η₂
  let α₁ : ℕ → ℝ := fun k ↦ 1 / max (η₁ * L₁ k) μ₁
  let α₂ : ℕ → ℝ := fun k ↦ 1 / max (η₂ * L₂ k) μ₂
  let α_low : ℝ := min (1 / max (η₁ * L₁_sup) μ₁) (1 / max (η₂ * L₂_sup) μ₂)
  let α_max : ℝ := max (1 / μ₁) (1 / μ₂)
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; rw [sub_pos, div_lt_one (by linarith)]; exact hη₁
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; rw [sub_pos, div_lt_one (by linarith)]; exact hη₂
  have hα_low : 0 < α_low := lt_min (one_div_pos.2 (lt_of_lt_of_le hμ₁ (le_max_right _ _)))
    (one_div_pos.2 (lt_of_lt_of_le hμ₂ (le_max_right _ _)))
  have hα₁_bd : ∀ k, α_low ≤ α₁ k ∧ α₁ k ≤ α_max := fun k ↦
    ⟨(min_le_left _ _).trans (one_div_le_one_div_of_le (lt_of_lt_of_le hμ₁ (le_max_right _ _))
      (max_le_max_right μ₁ (mul_le_mul_of_nonneg_left (hL₁ k) (by linarith)))),
     (one_div_le_one_div_of_le hμ₁ (le_max_right _ _)).trans (le_max_left _ _)⟩
  have hα₂_bd : ∀ k, α_low ≤ α₂ k ∧ α₂ k ≤ α_max := fun k ↦
    ⟨(min_le_right _ _).trans (one_div_le_one_div_of_le (lt_of_lt_of_le hμ₂ (le_max_right _ _))
      (max_le_max_right μ₂ (mul_le_mul_of_nonneg_left (hL₂ k) (by linarith)))),
     (one_div_le_one_div_of_le hμ₂ (le_max_right _ _)).trans (le_max_right _ _)⟩
  have harm₁ : ∀ k, (H (x (k + 1), y k) : EReal) + f₁ (x (k + 1)) +
      (((δ₁ / (2 * α₁ k)) * ‖x (k + 1) - x k‖ ^ 2 : ℝ) : EReal) ≤
      (H (x k, y k) : EReal) + f₁ (x k) := fun k ↦ by
    have hαL : α₁ k * L₁ k ≤ 1 - δ₁ := by
      dsimp [α₁, δ₁]
      rw [sub_sub_cancel, one_div_mul_eq_div, div_le_div_iff₀
        (lt_of_lt_of_le hμ₁ (le_max_right _ _)) (by linarith), one_mul, mul_comm]
      exact le_max_left _ _
    exact curvilinear_armijo_of_mul_le (h := fun u ↦ H (u, y k)) (gh := fun _ ↦ g₁ (x k, y k))
      (lt_of_lt_of_le hα_low (hα₁_bd k).1) hf₁_bot (hpart₁ k) hαL (hprox₁ k)
  have harm₂ : ∀ k, (H (x (k + 1), y (k + 1)) : EReal) + f₂ (y (k + 1)) +
      (((δ₂ / (2 * α₂ k)) * ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) ≤
      (H (x (k + 1), y k) : EReal) + f₂ (y k) := fun k ↦ by
    have hαL : α₂ k * L₂ k ≤ 1 - δ₂ := by
      dsimp [α₂, δ₂]
      rw [sub_sub_cancel, one_div_mul_eq_div, div_le_div_iff₀
        (lt_of_lt_of_le hμ₂ (le_max_right _ _)) (by linarith), one_mul, mul_comm]
      exact le_max_left _ _
    exact curvilinear_armijo_of_mul_le (h := fun v ↦ H (x (k + 1), v))
      (gh := fun _ ↦ g₂ (x (k + 1), y k))
      (lt_of_lt_of_le hα_low (hα₂_bd k).1) hf₂_bot (hpart₂ k) hαL (hprox₂ k)
  exact tendsto_of_isTwoBlockSPalmSeq hδ₁ hδ₂ hα_low hα₁_bd hα₂_bd hprox₁ hprox₂ harm₁ harm₂
    hf₁_bot hf₂_bot hf₁_dom hf₂_dom hf₁_lsc hf₂_lsc hH_deriv hg_lip_bdd hkl hbdd

end TwoBlockSpecializations

section Witnesses

/-- `[Nontrivial]` positive witness for `IsBlockPalmSeq` and `IsBlockSPalmSeq`: on the two-block
space `PiLp 2 (fun _ : Fin 2 ↦ ℝ)` with `H = 0` and `f i u = u ^ 2 / 2`, the geometric sequence
`z k = (2⁻¹) ^ k • (1, 1)` is a nontrivial PALM and sPALM sequence converging strictly to `0`. -/
theorem exists_nontrivial_isBlockPalmSeq :
    ∃ (H : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ)
      (gH : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ))
      (f : ∀ _ : Fin 2, ℝ → EReal) (L_est : ℕ → Fin 2 → ℝ) (η μ : Fin 2 → ℝ)
      (z : ℕ → PiLp 2 (fun _ : Fin 2 ↦ ℝ)),
      IsBlockPalmSeq gH f L_est η μ z ∧
        (∃ δ α_low α_max α, IsBlockSPalmSeq H gH f δ α_low α_max α z) ∧
        z 1 ≠ z 0 ∧ Tendsto z atTop (𝓝 0) := by
  let H : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ := fun _ ↦ 0
  let gH : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ) := fun _ ↦ 0
  let f : ∀ _ : Fin 2, ℝ → EReal := fun _ u ↦ ((u ^ 2 / 2 : ℝ) : EReal)
  let L_est : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
  let η : Fin 2 → ℝ := fun _ ↦ 2
  let μ : Fin 2 → ℝ := fun _ ↦ 1
  let z : ℕ → PiLp 2 (fun _ : Fin 2 ↦ ℝ) := fun k ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ (2⁻¹ : ℝ) ^ k)
  have hpalm : IsBlockPalmSeq gH f L_est η μ z := by
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ _ ↦ le_rfl, fun k i ↦ ?_⟩
    dsimp only
    have hα : (1 / max (η i * L_est k i) (μ i) : ℝ) = 1 := by simp [η, L_est, μ]
    have hτ : Real.toNNReal (1 / max (η i * L_est k i) (μ i)) = (1 : ℝ≥0) := by
      rw [hα]; simp
    rw [hτ]
    have hres := moreauYosidaResolvent_half_norm_sq (E := ℝ) (1 : ℝ≥0) (z k i)
    have hcenter : z k i - (1 / max (η i * L_est k i) (μ i)) •
        gH (blockSweepAfter (z k) (z (k + 1)) i.val) i = z k i := by
      simp [gH]
    rw [hcenter]
    have hf_eq : f i = fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal) := by
      ext y; simp [f, Real.norm_eq_abs, sq_abs]
    rw [hf_eq, hres, mem_singleton_iff]
    change (2⁻¹ : ℝ) ^ (k + 1) = (1 + (1 : ℝ))⁻¹ * (2⁻¹ : ℝ) ^ k
    rw [pow_succ']
    norm_num
  have hsp : ∃ δ α_low α_max α, IsBlockSPalmSeq H gH f δ α_low α_max α z :=
    hpalm.isBlockSPalmSeq (fun _ _ ↦ EReal.coe_ne_bot _) (fun _ _ ↦ by simp [H, gH, L_est])
      ⟨fun _ ↦ 0, fun _ _ ↦ le_rfl⟩
  have hne : z 1 ≠ z 0 := by
    intro h
    have h0 := congrArg (fun u : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ u 0) h
    norm_num [z] at h0
  have hlim : Tendsto z atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ k, ‖z k‖ = Real.sqrt 2 * (2⁻¹ : ℝ) ^ k := fun k ↦ by
      have hsq : ‖z k‖ ^ 2 = (Real.sqrt 2 * (2⁻¹ : ℝ) ^ k) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num)]
        change ‖(2⁻¹ : ℝ) ^ k‖ ^ 2 + ‖(2⁻¹ : ℝ) ^ k‖ ^ 2 = _
        rw [Real.norm_of_nonneg (by positivity)]
        ring
      have hpos : 0 ≤ Real.sqrt 2 * (2⁻¹ : ℝ) ^ k := by positivity
      nlinarith [norm_nonneg (z k), hpos]
    simp_rw [hnorm]
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul
        (Real.sqrt 2)
  exact ⟨H, gH, f, L_est, η, μ, z, hpalm, hsp, hne, hlim⟩

/-- `[Nontrivial]` negative witness: on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)` with `H = 0` and
`f i u = u ^ 2 / 2`, the constant nonzero sequence `z k = (1, 1)` fails `IsBlockSPalmSeq` (and
`IsBlockPalmSeq`) for all valid parameters. -/
theorem exists_nontrivial_not_isBlockSPalmSeq :
    ∃ (H : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ)
      (gH : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ))
      (f : ∀ _ : Fin 2, ℝ → EReal) (z : ℕ → PiLp 2 (fun _ : Fin 2 ↦ ℝ)),
      (∀ δ α_low α_max α, ¬ IsBlockSPalmSeq H gH f δ α_low α_max α z) ∧
        (∀ L_est η μ, ¬ IsBlockPalmSeq gH f L_est η μ z) := by
  let H : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ := fun _ ↦ 0
  let gH : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → PiLp 2 (fun _ : Fin 2 ↦ ℝ) := fun _ ↦ 0
  let f : ∀ _ : Fin 2, ℝ → EReal := fun _ u ↦ ((u ^ 2 / 2 : ℝ) : EReal)
  let z : ℕ → PiLp 2 (fun _ : Fin 2 ↦ ℝ) := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hf_eq : f 0 = fun y : ℝ ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal) := by
    ext y; simp [f, Real.norm_eq_abs, sq_abs]
  have hnot_prox : ∀ α > (0 : ℝ),
      ¬ ((1 : ℝ) ∈ moreauYosidaResolvent (f 0) (Real.toNNReal α) (1 : ℝ)) := fun α hα hmem ↦ by
    rw [hf_eq, moreauYosidaResolvent_half_norm_sq, mem_singleton_iff, smul_eq_mul, mul_one,
      Real.coe_toNNReal α hα.le] at hmem
    have hpos : 0 < 1 + α := by linarith
    have h1 : 1 + α = 1 := by
      have := congrArg (fun t : ℝ ↦ (1 + α) * t) hmem
      rwa [mul_one, mul_inv_cancel₀ hpos.ne'] at this
    linarith
  refine ⟨H, gH, f, z, fun δ α_low α_max α hsp ↦ ?_, fun L_est η μ hpalm ↦ ?_⟩
  · rcases hsp with ⟨_, hα_low, hα_bd, hprox, _⟩
    have h0 := hprox 0 0
    change (1 : ℝ) ∈ moreauYosidaResolvent (f 0) (Real.toNNReal (α 0 0)) (1 - α 0 0 • (0 : ℝ))
      at h0
    rw [smul_zero, sub_zero] at h0
    exact hnot_prox (α 0 0) (lt_of_lt_of_le hα_low (hα_bd 0 0).1) h0
  · rcases hpalm with ⟨_, hμ, _, hprox⟩
    have h0 := hprox 0 0
    change (1 : ℝ) ∈ moreauYosidaResolvent (f 0)
      (Real.toNNReal (1 / max (η 0 * L_est 0 0) (μ 0)))
      (1 - (1 / max (η 0 * L_est 0 0) (μ 0)) • (0 : ℝ)) at h0
    rw [smul_zero, sub_zero] at h0
    exact hnot_prox _ (one_div_pos.2 (lt_of_lt_of_le (hμ 0) (le_max_right _ _))) h0

end Witnesses

end PaperLib.Optimization

end
