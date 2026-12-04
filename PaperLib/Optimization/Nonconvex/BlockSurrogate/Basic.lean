/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Convergence
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Block Surrogate Functions and Inertial Nearly Sufficiently Decreasing Properties

This module develops block surrogate functions (majorizers) and the inertial nearly sufficiently
decreasing property (NSDP) on finite product Hilbert spaces `PiLp 2 E`.

## Main definitions

- `PaperLib.Optimization.IsBlockSurrogate`: continuity of a block surrogate on
  `X i ×ˢ {z | ∀ j, z j ∈ X j}`, exact diagonal agreement `u (z i) z = φ z`, majorization
  `φ (blockUpdate z i x_i) ≤ u x_i z`, and continuous Fréchet differentiability of the
  approximation error with vanishing derivative at `z i`.
- `PaperLib.Optimization.quadProxSurrogate`: the quadratic proximal block surrogate
  `u(x_i, z) = φ(blockUpdate z i x_i) + (ρ / 2) ‖x_i - z_i‖²`.
- `PaperLib.Optimization.lipGradBlockSurrogate`: the Lipschitz-gradient block surrogate
  `u(x_i, z) = φ z + ⟪g z, x_i - z_i⟫ + (κ z / 2) ‖x_i - z_i‖²`.

## Main results

- `PaperLib.Optimization.isBlockSurrogate_lipGradBlockSurrogate`,
  `PaperLib.Optimization.lipGradBlockSurrogate_approxError_ge`: verification of
  `IsBlockSurrogate` and quadratic approximation-error lower bounds for Lipschitz-gradient
  block majorizers.
- `PaperLib.Optimization.nsdp_of_inertialSurrogate_strongConvex`,
  `PaperLib.Optimization.nsdp_of_inertialSurrogate_approxError`,
  `PaperLib.Optimization.nsdp_of_surrogate_no_extrapolation`: inertial block
  majorization–minimization NSDP inequalities under strong convexity or approximation-error
  lower bounds, together with the non-extrapolated specialization.
- `PaperLib.Optimization.nesterov_surrogate_eq_inertial`,
  `PaperLib.Optimization.nsdp_of_multiConvex_nesterov`,
  `PaperLib.Optimization.nsdp_of_multiConvex_nesterov_eq`: exact equivalence between
  Nesterov-style inertial proximal gradient and inertial surrogate minimization, and
  multi-convex Lipschitz-gradient inertial NSDP inequalities.

## References

- Meisam Razaviyayn, Mingyi Hong, and Zhi-Quan Luo, *A Unified Convergence Analysis of Block
  Successive Minimization Methods for Nonsmooth Optimization*, SIAM Journal on Optimization
  23(2), 1126–1153 (2013), DOI: `10.1137/120891009`.
- Thomas Pock and Shoham Sabach, *Inertial Proximal Alternating Linearized Minimization (iPALM)
  for Nonconvex and Nonsmooth Problems*, SIAM Journal on Imaging Sciences 9(4), 1756–1787
  (2016), DOI: `10.1137/16m1064064`.
- Jérôme Bolte, Shoham Sabach, and Marc Teboulle, *Proximal alternating linearized minimization
  for nonconvex and nonsmooth problems*, Mathematical Programming 146, 459–494 (2014; online
  2013), DOI: `10.1007/s10107-013-0701-9`.
- Amir Beck, *First-Order Methods in Optimization*, MOS-SIAM Series on Optimization, SIAM
  (2017), DOI: `10.1137/1.9781611974997`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace PaperLib.Optimization

private lemma ereal_add_le_ereal_add_of_toReal {a b : EReal} {r s : ℝ}
    (ha_bot : a ≠ ⊥) (hb_bot : b ≠ ⊥) (hb_top : b ≠ ⊤)
    (hle : a + (r : EReal) ≤ b + (s : EReal)) :
    a ≠ ⊤ ∧ a.toReal + r ≤ b.toReal + s := by
  have ha_top : a ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_coe, top_le_iff] at hle
    exact EReal.add_ne_top hb_top (EReal.coe_ne_top s) hle
  refine ⟨ha_top, ?_⟩
  rw [← EReal.coe_toReal ha_top ha_bot, ← EReal.coe_toReal hb_top hb_bot,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  exact hle

private lemma sum_pi_eq_self_add_erase {p : ℕ} {E : Fin p → Type*}
    {f : ∀ j, E j → EReal} {x : PiLp 2 E} {i : Fin p}
    (hf_bot : ∀ j w, f j w ≠ ⊥) (hf_other_top : ∀ j ≠ i, f j (x j) ≠ ⊤) :
    (∑ j : Fin p, f j (x j)) =
      f i (x i) + ((∑ j ∈ Finset.univ.erase i, (f j (x j)).toReal : ℝ) : EReal) := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ f j (x j)) (Finset.mem_univ i)]
  congr 1
  have hsum : ∀ s : Finset (Fin p), (∀ j ∈ s, j ≠ i) →
      (∑ j ∈ s, f j (x j)) = ((∑ j ∈ s, (f j (x j)).toReal : ℝ) : EReal) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      have ha_ne : a ≠ i := hs a (Finset.mem_insert_self a t)
      have h1 : f a (x a) = ((f a (x a)).toReal : EReal) :=
        (EReal.coe_toReal (hf_other_top a ha_ne) (hf_bot a _)).symm
      rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ← h1,
        ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)]
  exact hsum (Finset.univ.erase i) fun j hj ↦ Finset.ne_of_mem_erase hj

private lemma sum_pi_blockUpdate_eq {p : ℕ} {E : Fin p → Type*}
    {f : ∀ j, E j → EReal} {x : PiLp 2 E} {i : Fin p} {y : E i}
    (hf_bot : ∀ j w, f j w ≠ ⊥) (hf_other_top : ∀ j ≠ i, f j (x j) ≠ ⊤) :
    (∑ j : Fin p, f j (blockUpdate x i y j)) =
      f i y + ((∑ j ∈ Finset.univ.erase i, (f j (x j)).toReal : ℝ) : EReal) := by
  have hf_upd_top : ∀ j ≠ i, f j (blockUpdate x i y j) ≠ ⊤ := fun j hj ↦ by
    rw [blockUpdate_apply_ne _ hj]; exact hf_other_top j hj
  rw [sum_pi_eq_self_add_erase hf_bot hf_upd_top, blockUpdate_apply_self]
  congr 2
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [blockUpdate_apply_ne _ (Finset.ne_of_mem_erase hj)]

private lemma strongConvexOn_half_mul_norm_sub_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {S : Set F} (hS : Convex ℝ S) {L : ℝ} (hL : 0 ≤ L) (c : F) :
    StrongConvexOn S L (fun y : F ↦ (L / 2) * ‖y - c‖ ^ 2) := by
  refine ⟨hS, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have _hL2 : 0 ≤ L / 2 := div_nonneg hL zero_le_two
  have hconv : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    calc (a • x + b • y) - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by module
  have hdiff : x - y = (x - c) - (y - c) := by abel
  have hid : ∀ u v : F,
      ‖a • u + b • v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := fun u v ↦ by
    have ha' : a = 1 - b := by linarith
    have h1 :
        ‖a • u + b • v‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫ + b ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
      ring
    have h2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := norm_sub_sq_real u v
    rw [h1, h2, ha']
    ring
  rw [hconv, hdiff, hid (x - c) (y - c)]
  nlinarith

private lemma strongConvexOn_quad_step_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {S : Set F} {g : F → ℝ} {f_i : F → EReal} {ρ : ℝ}
    {x_cur x_next : F} (hx_cur : x_cur ∈ S) (hx_next : x_next ∈ S)
    (hf_bot : ∀ w, f_i w ≠ ⊥) (hf_top : ∀ w ∈ S, f_i w ≠ ⊤)
    (hsc : StrongConvexOn S ρ (fun y ↦ g y + (f_i y).toReal))
    (hmin : IsMinOn (fun y ↦ (g y : EReal) + f_i y) S x_next) :
    g x_next + (f_i x_next).toReal + (ρ / 2) * ‖x_next - x_cur‖ ^ 2 ≤
      g x_cur + (f_i x_cur).toReal := by
  have hx_next_top : f_i x_next ≠ ⊤ := hf_top x_next hx_next
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (1 - t) * ((ρ / 2) * ‖x_next - x_cur‖ ^ 2) ≤
        (g x_cur + (f_i x_cur).toReal) - (g x_next + (f_i x_next).toReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    let y_t : F := (1 - t) • x_next + t • x_cur
    have hy_mem : y_t ∈ S :=
      hsc.1 hx_next hx_cur (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hm : (g x_next : EReal) + f_i x_next ≤ (g y_t : EReal) + f_i y_t := hmin hy_mem
    have hy_top : f_i y_t ≠ ⊤ := hf_top y_t hy_mem
    have hmin_t : g x_next + (f_i x_next).toReal ≤ g y_t + (f_i y_t).toReal := by
      rw [← EReal.coe_toReal hx_next_top (hf_bot x_next),
        ← EReal.coe_toReal hy_top (hf_bot y_t), ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hm
      exact hm
    have hsc_t := hsc.2 hx_next hx_cur (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    dsimp only at hsc_t
    simp only [smul_eq_mul] at hsc_t
    have hmul : t * ((1 - t) * ((ρ / 2) * ‖x_next - x_cur‖ ^ 2)) ≤
        t * ((g x_cur + (f_i x_cur).toReal) - (g x_next + (f_i x_next).toReal)) := by
      nlinarith [hsc_t, hmin_t]
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * ((ρ / 2) * ‖x_next - x_cur‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * ((ρ / 2) * ‖x_next - x_cur‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hlim_le := le_of_tendsto hlim hev
  simp only [sub_zero, one_mul] at hlim_le
  linarith

/-! ### Block Surrogate Functions and Canonical Surrogates -/

section BlockSurrogateDefs

variable {p : ℕ} {E : Fin p → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- A continuous function `u : E i → PiLp 2 E → ℝ` is a *block `i` surrogate function* of
`φ : PiLp 2 E → ℝ` on the product domain `X i ×ˢ {z | ∀ j, z j ∈ X j}` if:
(a) `u (z i) z = φ z` for every `z` in the product domain,
(b) `φ (blockUpdate z i x_i) ≤ u x_i z` for all `x_i ∈ X i` and `z` in the domain, and
(c) the approximation error `e(x_i, z) := u x_i z - φ (blockUpdate z i x_i)` is
continuously Fréchet differentiable in `x_i` with `fderiv ℝ (fun y ↦ e y z) (z i) = 0`. -/
def IsBlockSurrogate (φ : PiLp 2 E → ℝ) (i : Fin p) (u : E i → PiLp 2 E → ℝ)
    (X : ∀ j, Set (E j)) : Prop :=
  let dom : Set (PiLp 2 E) := {z | ∀ j, z j ∈ X j}
  ContinuousOn (fun q : E i × PiLp 2 E ↦ u q.1 q.2) (X i ×ˢ dom) ∧
    (∀ z ∈ dom, u (z i) z = φ z) ∧
    (∀ z ∈ dom, ∀ x_i ∈ X i, φ (blockUpdate z i x_i) ≤ u x_i z) ∧
    (∀ z ∈ dom,
      ContDiff ℝ 1 (fun x_i ↦ u x_i z - φ (blockUpdate z i x_i)) ∧
      fderiv ℝ (fun x_i ↦ u x_i z - φ (blockUpdate z i x_i)) (z i) = 0)

/-- Characterization of `PaperLib.Optimization.IsBlockSurrogate`. -/
@[grind =]
theorem isBlockSurrogate_iff {φ : PiLp 2 E → ℝ} {i : Fin p} {u : E i → PiLp 2 E → ℝ}
    {X : ∀ j, Set (E j)} :
    IsBlockSurrogate φ i u X ↔
      ContinuousOn (fun q : E i × PiLp 2 E ↦ u q.1 q.2) (X i ×ˢ {z | ∀ j, z j ∈ X j}) ∧
        (∀ z : PiLp 2 E, (∀ j, z j ∈ X j) → u (z i) z = φ z) ∧
        (∀ z : PiLp 2 E, (∀ j, z j ∈ X j) → ∀ x_i ∈ X i,
          φ (blockUpdate z i x_i) ≤ u x_i z) ∧
        (∀ z : PiLp 2 E, (∀ j, z j ∈ X j) →
          ContDiff ℝ 1 (fun x_i ↦ u x_i z - φ (blockUpdate z i x_i)) ∧
          fderiv ℝ (fun x_i ↦ u x_i z - φ (blockUpdate z i x_i)) (z i) = 0) :=
  Iff.rfl

/-- Joint continuity of an `IsBlockSurrogate` on `X i ×ˢ {z | ∀ j, z j ∈ X j}`. -/
theorem IsBlockSurrogate.continuousOn {φ : PiLp 2 E → ℝ} {i : Fin p}
    {u : E i → PiLp 2 E → ℝ} {X : ∀ j, Set (E j)} (hu : IsBlockSurrogate φ i u X) :
    ContinuousOn (fun q : E i × PiLp 2 E ↦ u q.1 q.2) (X i ×ˢ {z | ∀ j, z j ∈ X j}) :=
  hu.1

/-- Exact diagonal identity for an `IsBlockSurrogate`. -/
theorem IsBlockSurrogate.apply_self {φ : PiLp 2 E → ℝ} {i : Fin p} {u : E i → PiLp 2 E → ℝ}
    {X : ∀ j, Set (E j)} (hu : IsBlockSurrogate φ i u X) {z : PiLp 2 E}
    (hz : ∀ j, z j ∈ X j) : u (z i) z = φ z :=
  hu.2.1 z hz

/-- Majorization inequality for an `IsBlockSurrogate`. -/
theorem IsBlockSurrogate.le_surrogate {φ : PiLp 2 E → ℝ} {i : Fin p} {u : E i → PiLp 2 E → ℝ}
    {X : ∀ j, Set (E j)} (hu : IsBlockSurrogate φ i u X) {z : PiLp 2 E}
    (hz : ∀ j, z j ∈ X j) {x_i : E i} (hx : x_i ∈ X i) :
    φ (blockUpdate z i x_i) ≤ u x_i z :=
  hu.2.2.1 z hz x_i hx

/-- Quadratic proximal block surrogate `u(x_i, z) = φ(blockUpdate z i x_i) + (ρ / 2) ‖x_i - z_i‖²`.
-/
def quadProxSurrogate (φ : PiLp 2 E → ℝ) (i : Fin p) (ρ : ℝ) (x_i : E i)
    (z : PiLp 2 E) : ℝ :=
  φ (blockUpdate z i x_i) + (ρ / 2) * ‖x_i - z i‖ ^ 2

omit [∀ i, InnerProductSpace ℝ (E i)] in
/-- Pointwise unfolding of `PaperLib.Optimization.quadProxSurrogate`. -/
theorem quadProxSurrogate_apply (φ : PiLp 2 E → ℝ) (i : Fin p) (ρ : ℝ) (x_i : E i)
    (z : PiLp 2 E) :
    quadProxSurrogate φ i ρ x_i z =
      φ (blockUpdate z i x_i) + (ρ / 2) * ‖x_i - z i‖ ^ 2 := by
  rw [quadProxSurrogate]

omit [∀ i, InnerProductSpace ℝ (E i)] in
/-- Evaluating `quadProxSurrogate` at `z i` recovers `φ z`. -/
@[simp, grind =]
theorem quadProxSurrogate_self (φ : PiLp 2 E → ℝ) (i : Fin p) (ρ : ℝ) (z : PiLp 2 E) :
    quadProxSurrogate φ i ρ (z i) z = φ z := by
  simp [quadProxSurrogate_apply]

/-- Block Lipschitz-gradient surrogate
`u(x_i, z) = φ z + ⟪g z, x_i - z_i⟫ + (κ z / 2) ‖x_i - z_i‖²`. -/
def lipGradBlockSurrogate (φ : PiLp 2 E → ℝ) (i : Fin p) (g : PiLp 2 E → E i)
    (κ : PiLp 2 E → ℝ) (x_i : E i) (z : PiLp 2 E) : ℝ :=
  φ z + ⟪g z, x_i - z i⟫ + (κ z / 2) * ‖x_i - z i‖ ^ 2

/-- Pointwise unfolding of `PaperLib.Optimization.lipGradBlockSurrogate`. -/
theorem lipGradBlockSurrogate_apply (φ : PiLp 2 E → ℝ) (i : Fin p) (g : PiLp 2 E → E i)
    (κ : PiLp 2 E → ℝ) (x_i : E i) (z : PiLp 2 E) :
    lipGradBlockSurrogate φ i g κ x_i z =
      φ z + ⟪g z, x_i - z i⟫ + (κ z / 2) * ‖x_i - z i‖ ^ 2 := by
  rw [lipGradBlockSurrogate]

/-- Evaluating `lipGradBlockSurrogate` at `z i` recovers `φ z`. -/
@[simp, grind =]
theorem lipGradBlockSurrogate_self (φ : PiLp 2 E → ℝ) (i : Fin p) (g : PiLp 2 E → E i)
    (κ : PiLp 2 E → ℝ) (z : PiLp 2 E) :
    lipGradBlockSurrogate φ i g κ (z i) z = φ z := by
  simp [lipGradBlockSurrogate_apply]

private lemma hasFDerivAt_half_norm_sub_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (c y : F) :
    HasFDerivAt (fun x : F ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) (innerSL ℝ (y - c)) y := by
  have hsub : HasFDerivAt (fun x : F ↦ x - c) (ContinuousLinearMap.id ℝ F) y :=
    (hasFDerivAt_id y).sub_const c
  have hsq := (hsub.norm_sq).const_mul (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) • (2 • (innerSL ℝ (y - c)).comp (ContinuousLinearMap.id ℝ F)) =
      innerSL ℝ (y - c) := by
    rw [ContinuousLinearMap.comp_id]
    ext v
    simp only [smul_apply, two_smul, add_apply, smul_eq_mul]
    ring
  rwa [heq] at hsq

private lemma contDiff_half_norm_sub_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (c : F) :
    ContDiff ℝ 1 (fun x : F ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y ↦ (hasFDerivAt_half_norm_sub_sq c y).differentiableAt, ?_⟩
  have hfd : fderiv ℝ (fun x : F ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) = fun y ↦ innerSL ℝ (y - c) :=
    funext fun y ↦ (hasFDerivAt_half_norm_sub_sq c y).fderiv
  rw [hfd]
  exact (innerSL ℝ (E := F)).continuous.comp (continuous_id.sub continuous_const)

private lemma continuous_blockUpdate_right {q : ℕ} {F : Fin q → Type*}
    [∀ j, NormedAddCommGroup (F j)] (z : PiLp 2 F) (i : Fin q) :
    Continuous (fun x_i : F i ↦ blockUpdate z i x_i) := by
  classical
  refine Isometry.continuous fun x y ↦ ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  congr 1
  have hsq : ‖blockUpdate z i x - blockUpdate z i y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
    · simp [blockUpdate_apply_self]
    · intro j _ hji
      change ‖blockUpdate z i x j - blockUpdate z i y j‖ ^ 2 = 0
      rw [blockUpdate_apply_ne _ hji, blockUpdate_apply_ne _ hji, sub_self,
        norm_zero, zero_pow two_ne_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  nlinarith [norm_nonneg (blockUpdate z i x - blockUpdate z i y), norm_nonneg (x - y)]

/-- Every Lipschitz-gradient block surrogate `lipGradBlockSurrogate φ i g κ` with continuous
`φ`, `g`, `κ` and `L z ≤ κ z` satisfies `IsBlockSurrogate` on `Set.univ`. -/
theorem isBlockSurrogate_lipGradBlockSurrogate {φ : PiLp 2 E → ℝ} {i : Fin p}
    {g : PiLp 2 E → E i} {L κ : PiLp 2 E → ℝ}
    (hφ : Continuous φ) (hg : Continuous g) (hκ : Continuous κ)
    (hsmooth : ∀ z : PiLp 2 E,
      TauCeti.HasLipschitzGrad (L z) (fun x_i ↦ φ (blockUpdate z i x_i))
        (fun x_i ↦ g (blockUpdate z i x_i)))
    (hκ_ge : ∀ z : PiLp 2 E, L z ≤ κ z) :
    IsBlockSurrogate φ i (lipGradBlockSurrogate φ i g κ) (fun _ ↦ Set.univ) := by
  rw [isBlockSurrogate_iff]
  refine ⟨?_, fun z _ ↦ by simp, fun z _ x_i _ ↦ ?_, fun z _ ↦ ?_⟩
  · have hcont : Continuous (fun q : E i × PiLp 2 E ↦
        φ q.2 + ⟪g q.2, q.1 - q.2 i⟫ + (κ q.2 / 2) * ‖q.1 - q.2 i‖ ^ 2) := by
      have hg2 : Continuous (fun q : E i × PiLp 2 E ↦ g q.2) := hg.comp continuous_snd
      have hdiff : Continuous (fun q : E i × PiLp 2 E ↦ q.1 - q.2 i) :=
        continuous_fst.sub ((PiLp.continuous_apply 2 E i).comp continuous_snd)
      exact ((hφ.comp continuous_snd).add (hg2.inner hdiff)).add
        (((hκ.comp continuous_snd).div_const 2).mul (hdiff.norm.pow 2))
    exact hcont.continuousOn
  · have hdesc := (hsmooth z).apply_le_add_inner_add_div_norm_sq (z i) x_i
    rw [blockUpdate_self] at hdesc
    have hmul : (L z / 2) * ‖x_i - z i‖ ^ 2 ≤ (κ z / 2) * ‖x_i - z i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hκ_ge z) zero_le_two) (sq_nonneg _)
    simp only [lipGradBlockSurrogate_apply]
    linarith
  · have herr_c1 : ContDiff ℝ 1 (fun x_i ↦
        lipGradBlockSurrogate φ i g κ x_i z - φ (blockUpdate z i x_i)) := by
      have hlin : ContDiff ℝ 1 (fun x_i ↦ φ z + ⟪g z, x_i - z i⟫) :=
        contDiff_const.add ((innerSL ℝ (g z)).contDiff.comp (contDiff_id.sub contDiff_const))
      have hquad : ContDiff ℝ 1 (fun x_i ↦ (κ z / 2) * ‖x_i - z i‖ ^ 2) := by
        have hq := (contDiff_const (c := κ z)).mul (contDiff_half_norm_sub_sq (z i))
        convert hq using 1
        ext x_i; ring
      have hφ_c1 : ContDiff ℝ 1 (fun x_i ↦ φ (blockUpdate z i x_i)) := by
        rw [contDiff_one_iff_fderiv]
        refine ⟨fun x_i ↦ ((hsmooth z).hasFDerivAt x_i).differentiableAt, ?_⟩
        have hfd : fderiv ℝ (fun x_i ↦ φ (blockUpdate z i x_i)) =
            fun x_i ↦ innerSL ℝ (g (blockUpdate z i x_i)) :=
          funext fun x_i ↦ ((hsmooth z).hasFDerivAt x_i).fderiv
        rw [hfd]
        exact (innerSL ℝ (E := E i)).continuous.comp (hg.comp (continuous_blockUpdate_right z i))
      exact (hlin.add hquad).sub hφ_c1
    have hfd_zero : fderiv ℝ (fun x_i ↦
        lipGradBlockSurrogate φ i g κ x_i z - φ (blockUpdate z i x_i)) (z i) = 0 := by
      have hd_lin : HasFDerivAt (fun x_i ↦ φ z + ⟪g z, x_i - z i⟫) (innerSL ℝ (g z)) (z i) := by
        have hsub :
            HasFDerivAt (fun x_i : E i ↦ x_i - z i) (ContinuousLinearMap.id ℝ (E i)) (z i) :=
          (hasFDerivAt_id (z i)).sub_const (z i)
        have h1 : HasFDerivAt (fun x_i : E i ↦ ⟪g z, x_i - z i⟫) (innerSL ℝ (g z)) (z i) := by
          have hc := ((innerSL ℝ (g z)).hasFDerivAt (x := z i - z i)).comp (z i)
            (f := fun x_i ↦ x_i - z i) hsub
          rw [ContinuousLinearMap.comp_id] at hc
          exact hc
        exact h1.const_add (φ z)
      have hd_quad : HasFDerivAt (fun x_i ↦ (κ z / 2) * ‖x_i - z i‖ ^ 2)
          (0 : E i →L[ℝ] ℝ) (z i) := by
        have hq := (hasFDerivAt_half_norm_sub_sq (z i) (z i)).const_mul (κ z)
        have hz0 : κ z • innerSL ℝ (z i - z i) = (0 : E i →L[ℝ] ℝ) := by ext v; simp
        rw [hz0] at hq
        have heq : (fun x_i : E i ↦ (κ z / 2) * ‖x_i - z i‖ ^ 2) =
            fun x_i ↦ κ z * ((1 / 2 : ℝ) * ‖x_i - z i‖ ^ 2) := funext fun x_i ↦ by ring
        rwa [heq]
      have hd_φ : HasFDerivAt (fun x_i ↦ φ (blockUpdate z i x_i))
          (innerSL ℝ (g z)) (z i) := by
        simpa only [blockUpdate_self] using (hsmooth z).hasFDerivAt (z i)
      have hd_all := (hd_lin.add hd_quad).sub hd_φ
      have heq_fn :
          (((fun x_i ↦ φ z + ⟪g z, x_i - z i⟫) + fun x_i ↦ (κ z / 2) * ‖x_i - z i‖ ^ 2) -
            fun x_i ↦ φ (blockUpdate z i x_i)) =
          fun x_i ↦ lipGradBlockSurrogate φ i g κ x_i z - φ (blockUpdate z i x_i) :=
        funext fun x_i ↦ by simp only [Pi.sub_apply, Pi.add_apply, lipGradBlockSurrogate_apply]
      rw [heq_fn] at hd_all
      simpa only [add_zero, sub_self] using hd_all.fderiv
    exact ⟨herr_c1, hfd_zero⟩

/-- Quadratic lower bound on the approximation error of `lipGradBlockSurrogate`:
`((κ z - L z) / 2) ‖x_i - z_i‖² ≤ lipGradBlockSurrogate φ i g κ x_i z - φ (blockUpdate z i x_i)`.
-/
theorem lipGradBlockSurrogate_approxError_ge {φ : PiLp 2 E → ℝ} {i : Fin p}
    {g : PiLp 2 E → E i} {L κ : PiLp 2 E → ℝ}
    (hsmooth : ∀ z : PiLp 2 E,
      TauCeti.HasLipschitzGrad (L z) (fun x_i ↦ φ (blockUpdate z i x_i))
        (fun x_i ↦ g (blockUpdate z i x_i)))
    (z : PiLp 2 E) (x_i : E i) :
    ((κ z - L z) / 2) * ‖x_i - z i‖ ^ 2 ≤
      lipGradBlockSurrogate φ i g κ x_i z - φ (blockUpdate z i x_i) := by
  have hdesc := (hsmooth z).apply_le_add_inner_add_div_norm_sq (z i) x_i
  rw [blockUpdate_self] at hdesc
  simp only [lipGradBlockSurrogate_apply]
  linarith

end BlockSurrogateDefs

/-! ### Inertial Block Majorization–Minimization NSDP -/

section InertialSurrogateNSDP

variable {p : ℕ} {E : Fin p → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

private theorem nsdp_of_basic_descent {E_i : Type*} [NormedAddCommGroup E_i]
    [InnerProductSpace ℝ E_i] {Ψ_cur Ψ_next : EReal} {dx_cur dx_next G : E_i}
    {ρ a ν : ℝ}
    (hρ : 0 < ρ) (hν : 0 < ν)
    (hΨ_cur_bot : Ψ_cur ≠ ⊥) (hΨ_next_bot : Ψ_next ≠ ⊥) (hΨ_cur_top : Ψ_cur ≠ ⊤)
    (hG : ‖G‖ ≤ a * ‖dx_cur‖)
    (hstep : Ψ_next + (((ρ / 2) * ‖dx_next‖ ^ 2 : ℝ) : EReal) ≤
      Ψ_cur + ((⟪G, dx_next⟫ : ℝ) : EReal)) :
    let γ : ℝ := a ^ 2 / (2 * ν * ρ)
    let η : ℝ := (1 - ν) * ρ / 2
    Ψ_next + ((η * ‖dx_next‖ ^ 2 : ℝ) : EReal) ≤
      Ψ_cur + ((γ * ‖dx_cur‖ ^ 2 : ℝ) : EReal) := by
  intro γ η
  obtain ⟨hΨ_next_top, hreal⟩ :=
    ereal_add_le_ereal_add_of_toReal hΨ_next_bot hΨ_cur_bot hΨ_cur_top hstep
  have hcs : ⟪G, dx_next⟫ ≤ a * ‖dx_cur‖ * ‖dx_next‖ :=
    (real_inner_le_norm G dx_next).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
  have hyoung : a * ‖dx_cur‖ * ‖dx_next‖ ≤
      γ * ‖dx_cur‖ ^ 2 + (ν * ρ / 2) * ‖dx_next‖ ^ 2 := by
    have h2νρ : 0 < 2 * ν * ρ := by positivity
    have hsq : 0 ≤ (a * ‖dx_cur‖ - (ν * ρ) * ‖dx_next‖) ^ 2 := sq_nonneg _
    have _hexp : 2 * (ν * ρ) * (a * ‖dx_cur‖ * ‖dx_next‖) ≤
        (a * ‖dx_cur‖) ^ 2 + ((ν * ρ) * ‖dx_next‖) ^ 2 := by linarith
    have hdiv : a * ‖dx_cur‖ * ‖dx_next‖ ≤
        ((a * ‖dx_cur‖) ^ 2 + ((ν * ρ) * ‖dx_next‖) ^ 2) / (2 * ν * ρ) :=
      (le_div_iff₀ h2νρ).2 (by linarith)
    refine hdiv.trans_eq ?_
    dsimp [γ]
    field_simp [hν.ne', hρ.ne']
  have hreal' : Ψ_next.toReal + η * ‖dx_next‖ ^ 2 ≤ Ψ_cur.toReal + γ * ‖dx_cur‖ ^ 2 := by
    dsimp [η]; linarith
  rw [← EReal.coe_toReal hΨ_next_top hΨ_next_bot, ← EReal.coe_toReal hΨ_cur_top hΨ_cur_bot,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hreal'

omit [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] in
private lemma psi_eq_coe_add_erase (Φ : PiLp 2 E → ℝ) {f : ∀ j, E j → EReal}
    {i : Fin p} {x_cur : PiLp 2 E} {x_next : E i}
    (hf_bot : ∀ j w, f j w ≠ ⊥)
    (hx_cur_top : f i (x_cur i) ≠ ⊤) (hf_other_top : ∀ j ≠ i, f j (x_cur j) ≠ ⊤)
    (hx_next_top : f i x_next ≠ ⊤) :
    let R : ℝ := ∑ j ∈ Finset.univ.erase i, (f j (x_cur j)).toReal
    (Φ x_cur : EReal) + ∑ j : Fin p, f j (x_cur j) =
      ((Φ x_cur + (f i (x_cur i)).toReal + R : ℝ) : EReal) ∧
    (Φ (blockUpdate x_cur i x_next) : EReal) +
        ∑ j : Fin p, f j (blockUpdate x_cur i x_next j) =
      ((Φ (blockUpdate x_cur i x_next) + (f i x_next).toReal + R : ℝ) : EReal) := by
  intro R
  have hsum_cur := sum_pi_eq_self_add_erase hf_bot hf_other_top
  have hsum_upd := sum_pi_blockUpdate_eq (y := x_next) hf_bot hf_other_top
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hsum_cur, ← EReal.coe_toReal hx_cur_top (hf_bot i _)]
    simp only [EReal.coe_add, add_assoc]
    dsimp only [R]
  · conv_lhs => rw [hsum_upd, ← EReal.coe_toReal hx_next_top (hf_bot i _)]
    simp only [EReal.coe_add, add_assoc]
    dsimp only [R]

private lemma nsdp_of_step_real {Φ : PiLp 2 E → ℝ} {f : ∀ j, E j → EReal}
    {i : Fin p} {x_cur : PiLp 2 E} {x_next dx_cur G : E i} {ρ a ν : ℝ}
    (hρ : 0 < ρ) (hν : 0 < ν)
    (hf_bot : ∀ j w, f j w ≠ ⊥)
    (hx_cur_top : f i (x_cur i) ≠ ⊤) (hf_other_top : ∀ j ≠ i, f j (x_cur j) ≠ ⊤)
    (hx_next_top : f i x_next ≠ ⊤)
    (hG : ‖G‖ ≤ a * ‖dx_cur‖)
    (hstep_real : Φ (blockUpdate x_cur i x_next) + (f i x_next).toReal +
        (ρ / 2) * ‖x_next - x_cur i‖ ^ 2 ≤
      Φ x_cur + (f i (x_cur i)).toReal + ⟪G, x_next - x_cur i⟫) :
    (Φ (blockUpdate x_cur i x_next) : EReal) +
        ∑ j : Fin p, f j (blockUpdate x_cur i x_next j) +
        (((1 - ν) * ρ / 2 * ‖x_next - x_cur i‖ ^ 2 : ℝ) : EReal) ≤
      (Φ x_cur : EReal) + ∑ j : Fin p, f j (x_cur j) +
        ((a ^ 2 / (2 * ν * ρ) * ‖dx_cur‖ ^ 2 : ℝ) : EReal) := by
  obtain ⟨hΨ_cur_eq, hΨ_upd_eq⟩ :=
    psi_eq_coe_add_erase Φ hf_bot hx_cur_top hf_other_top hx_next_top
  have hstep_ereal : (Φ (blockUpdate x_cur i x_next) : EReal) +
        ∑ j : Fin p, f j (blockUpdate x_cur i x_next j) +
        (((ρ / 2) * ‖x_next - x_cur i‖ ^ 2 : ℝ) : EReal) ≤
      (Φ x_cur : EReal) + ∑ j : Fin p, f j (x_cur j) +
        ((⟪G, x_next - x_cur i⟫ : ℝ) : EReal) := by
    rw [hΨ_upd_eq, hΨ_cur_eq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  exact nsdp_of_basic_descent hρ hν
    (by rw [hΨ_cur_eq]; exact EReal.coe_ne_bot _)
    (by rw [hΨ_upd_eq]; exact EReal.coe_ne_bot _)
    (by rw [hΨ_cur_eq]; exact EReal.coe_ne_top _) hG hstep_ereal

/-- **Inertial block surrogate NSDP under strong convexity**: if `x_next` minimizes
`x_i ↦ u x_i x_cur + f_i x_i - ⟪G, x_i⟫` on `X_i` where `x_i ↦ u x_i x_cur + (f_i x_i).toReal`
is `ρ`-strongly convex on `{y ∈ X_i | f_i y ≠ ⊤}` (`ρ > 0`), `u (x_cur i) x_cur = Φ x_cur`,
`Φ (blockUpdate x_cur i x_next) ≤ u x_next x_cur`, and `‖G‖ ≤ a ‖dx_cur‖`, then the
nearly sufficiently decreasing property holds for `Ψ = Φ + ∑_j f_j` for every `ν > 0`
(with `η > 0` when `ν ∈ (0, 1)`) using `γ = a² / (2 ν ρ)` and `η = (1 - ν) ρ / 2`. -/
theorem nsdp_of_inertialSurrogate_strongConvex {Φ : PiLp 2 E → ℝ} {f : ∀ j, E j → EReal}
    {i : Fin p} {u : E i → PiLp 2 E → ℝ} {X_i : Set (E i)}
    {x_cur : PiLp 2 E} {x_next dx_cur G : E i} {ρ a ν : ℝ}
    (hρ : 0 < ρ) (hν : 0 < ν)
    (hf_bot : ∀ j w, f j w ≠ ⊥)
    (hx_cur_mem : x_cur i ∈ X_i) (hx_next_mem : x_next ∈ X_i)
    (hx_cur_top : f i (x_cur i) ≠ ⊤) (hf_other_top : ∀ j ≠ i, f j (x_cur j) ≠ ⊤)
    (hconv_sc : StrongConvexOn {y ∈ X_i | f i y ≠ ⊤} ρ (fun y ↦ u y x_cur + (f i y).toReal))
    (hu_eq : u (x_cur i) x_cur = Φ x_cur)
    (hu_le : Φ (blockUpdate x_cur i x_next) ≤ u x_next x_cur)
    (hmin : IsMinOn (fun y ↦ ((u y x_cur - ⟪G, y⟫ : ℝ) : EReal) + f i y) X_i x_next)
    (hG : ‖G‖ ≤ a * ‖dx_cur‖) :
    let Ψ : PiLp 2 E → EReal := fun z ↦ (Φ z : EReal) + ∑ j : Fin p, f j (z j)
    let x_upd : PiLp 2 E := blockUpdate x_cur i x_next
    let γ : ℝ := a ^ 2 / (2 * ν * ρ)
    let η : ℝ := (1 - ν) * ρ / 2
    Ψ x_upd + ((η * ‖x_next - x_cur i‖ ^ 2 : ℝ) : EReal) ≤
      Ψ x_cur + ((γ * ‖dx_cur‖ ^ 2 : ℝ) : EReal) := by
  let g : E i → ℝ := fun y ↦ u y x_cur - ⟪G, y⟫
  have hx_next_top : f i x_next ≠ ⊤ := by
    have hm : (g x_next : EReal) + f i x_next ≤ (g (x_cur i) : EReal) + f i (x_cur i) :=
      hmin hx_cur_mem
    intro htop
    rw [htop, EReal.coe_add_top, top_le_iff] at hm
    exact EReal.add_ne_top (EReal.coe_ne_top _) hx_cur_top hm
  have hsc_g : StrongConvexOn {y ∈ X_i | f i y ≠ ⊤} ρ (fun y ↦ g y + (f i y).toReal) := by
    refine ⟨hconv_sc.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hsc := hconv_sc.2 hx hy ha hb hab
    dsimp only at hsc ⊢
    simp only [smul_eq_mul] at hsc ⊢
    have hlin : ⟪G, a • x + b • y⟫ = a * ⟪G, x⟫ + b * ⟪G, y⟫ := by
      simp only [inner_add_right, real_inner_smul_right]
    dsimp only [g]
    linarith
  have hquad := strongConvexOn_quad_step_le (S := {y ∈ X_i | f i y ≠ ⊤})
    ⟨hx_cur_mem, hx_cur_top⟩ ⟨hx_next_mem, hx_next_top⟩ (hf_bot i) (fun _ hw ↦ hw.2) hsc_g
    (fun _ hy ↦ hmin hy.1)
  have hstep_real : Φ (blockUpdate x_cur i x_next) + (f i x_next).toReal +
      (ρ / 2) * ‖x_next - x_cur i‖ ^ 2 ≤
      Φ x_cur + (f i (x_cur i)).toReal + ⟪G, x_next - x_cur i⟫ := by
    rw [inner_sub_right]
    dsimp [g] at hquad
    linarith [hu_le, hu_eq, hquad]
  exact nsdp_of_step_real hρ hν hf_bot hx_cur_top hf_other_top hx_next_top hG hstep_real

/-- **Inertial block surrogate NSDP under an approximation-error lower bound**: if `x_next`
minimizes `x_i ↦ u x_i x_cur + f_i x_i - ⟪G, x_i⟫` on `X_i`, `u (x_cur i) x_cur = Φ x_cur`,
`e(x_next, x_cur) = u x_next x_cur - Φ (blockUpdate x_cur i x_next) ≥ (ρ / 2) ‖x_next - x_cur i‖²`
with `ρ > 0`, and `‖G‖ ≤ a ‖dx_cur‖`, then the nearly sufficiently decreasing property holds for
`Ψ = Φ + ∑_j f_j` for every `ν > 0` (with `η > 0` when `ν ∈ (0, 1)`) using `γ = a² / (2 ν ρ)`
and `η = (1 - ν) ρ / 2`. -/
theorem nsdp_of_inertialSurrogate_approxError {Φ : PiLp 2 E → ℝ} {f : ∀ j, E j → EReal}
    {i : Fin p} {u : E i → PiLp 2 E → ℝ} {X_i : Set (E i)}
    {x_cur : PiLp 2 E} {x_next dx_cur G : E i} {ρ a ν : ℝ}
    (hρ : 0 < ρ) (hν : 0 < ν)
    (hf_bot : ∀ j w, f j w ≠ ⊥)
    (hx_cur_mem : x_cur i ∈ X_i)
    (hx_cur_top : f i (x_cur i) ≠ ⊤) (hf_other_top : ∀ j ≠ i, f j (x_cur j) ≠ ⊤)
    (hu_eq : u (x_cur i) x_cur = Φ x_cur)
    (herr : (ρ / 2) * ‖x_next - x_cur i‖ ^ 2 ≤
      u x_next x_cur - Φ (blockUpdate x_cur i x_next))
    (hmin : IsMinOn (fun y ↦ ((u y x_cur - ⟪G, y⟫ : ℝ) : EReal) + f i y) X_i x_next)
    (hG : ‖G‖ ≤ a * ‖dx_cur‖) :
    let Ψ : PiLp 2 E → EReal := fun z ↦ (Φ z : EReal) + ∑ j : Fin p, f j (z j)
    let x_upd : PiLp 2 E := blockUpdate x_cur i x_next
    let γ : ℝ := a ^ 2 / (2 * ν * ρ)
    let η : ℝ := (1 - ν) * ρ / 2
    Ψ x_upd + ((η * ‖x_next - x_cur i‖ ^ 2 : ℝ) : EReal) ≤
      Ψ x_cur + ((γ * ‖dx_cur‖ ^ 2 : ℝ) : EReal) := by
  have hm : ((u x_next x_cur - ⟪G, x_next⟫ : ℝ) : EReal) + f i x_next ≤
      ((u (x_cur i) x_cur - ⟪G, x_cur i⟫ : ℝ) : EReal) + f i (x_cur i) := hmin hx_cur_mem
  have hx_next_top : f i x_next ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_add_top, top_le_iff] at hm
    exact EReal.add_ne_top (EReal.coe_ne_top _) hx_cur_top hm
  have hm_real : u x_next x_cur + (f i x_next).toReal - ⟪G, x_next⟫ ≤
      u (x_cur i) x_cur + (f i (x_cur i)).toReal - ⟪G, x_cur i⟫ := by
    rw [← EReal.coe_toReal hx_next_top (hf_bot i x_next),
      ← EReal.coe_toReal hx_cur_top (hf_bot i _), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hm
    linarith
  have hstep_real : Φ (blockUpdate x_cur i x_next) + (f i x_next).toReal +
      (ρ / 2) * ‖x_next - x_cur i‖ ^ 2 ≤
      Φ x_cur + (f i (x_cur i)).toReal + ⟪G, x_next - x_cur i⟫ := by
    rw [inner_sub_right]
    linarith [hu_eq, herr, hm_real]
  exact nsdp_of_step_real hρ hν hf_bot hx_cur_top hf_other_top hx_next_top hG hstep_real

omit [∀ i, InnerProductSpace ℝ (E i)] in
/-- **No-extrapolation specialization (`G = 0`) of the block surrogate NSDP**: when no inertial
extrapolation is applied (`G = 0`), a quadratic error lower bound
`(ρ / 2) ‖x_next - x_cur i‖² ≤ u x_next x_cur - Φ (blockUpdate x_cur i x_next)` with `ρ ≥ 0`
yields `Ψ (blockUpdate x_cur i x_next) + (ρ / 2) ‖x_next - x_cur i‖² ≤ Ψ x_cur`. -/
theorem nsdp_of_surrogate_no_extrapolation {Φ : PiLp 2 E → ℝ} {f : ∀ j, E j → EReal}
    {i : Fin p} {u : E i → PiLp 2 E → ℝ} {X_i : Set (E i)}
    {x_cur : PiLp 2 E} {x_next : E i} {ρ : ℝ}
    (hf_bot : ∀ j w, f j w ≠ ⊥)
    (hx_cur_mem : x_cur i ∈ X_i)
    (hx_cur_top : f i (x_cur i) ≠ ⊤) (hf_other_top : ∀ j ≠ i, f j (x_cur j) ≠ ⊤)
    (hu_eq : u (x_cur i) x_cur = Φ x_cur)
    (herr : (ρ / 2) * ‖x_next - x_cur i‖ ^ 2 ≤
      u x_next x_cur - Φ (blockUpdate x_cur i x_next))
    (hmin : IsMinOn (fun y ↦ (u y x_cur : EReal) + f i y) X_i x_next) :
    let Ψ : PiLp 2 E → EReal := fun z ↦ (Φ z : EReal) + ∑ j : Fin p, f j (z j)
    let x_upd : PiLp 2 E := blockUpdate x_cur i x_next
    Ψ x_upd + (((ρ / 2) * ‖x_next - x_cur i‖ ^ 2 : ℝ) : EReal) ≤ Ψ x_cur := by
  intro Ψ x_upd
  have hm : (u x_next x_cur : EReal) + f i x_next ≤
      (u (x_cur i) x_cur : EReal) + f i (x_cur i) := hmin hx_cur_mem
  have hx_next_top : f i x_next ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_add_top, top_le_iff] at hm
    exact EReal.add_ne_top (EReal.coe_ne_top _) hx_cur_top hm
  have hm_real : u x_next x_cur + (f i x_next).toReal ≤
      u (x_cur i) x_cur + (f i (x_cur i)).toReal := by
    rw [← EReal.coe_toReal hx_next_top (hf_bot i x_next),
      ← EReal.coe_toReal hx_cur_top (hf_bot i _), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hm
    exact hm
  obtain ⟨hΨ_cur_eq, hΨ_upd_eq⟩ :=
    psi_eq_coe_add_erase Φ hf_bot hx_cur_top hf_other_top hx_next_top
  change Ψ x_cur = _ at hΨ_cur_eq
  change Ψ x_upd = _ at hΨ_upd_eq
  rw [hΨ_upd_eq, hΨ_cur_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

end InertialSurrogateNSDP

/-! ### Multi-Convex Lipschitz-Gradient Inertial NSDP -/

section MultiConvexNSDP

variable {p : ℕ} {E : Fin p → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- **Exact equivalence between Nesterov-style inertial proximal gradient and general inertial
surrogate minimization**: minimizing `y ↦ ⟪g_bar, y⟫ + f_i y + (L / 2) ‖y - x_hat‖²` is identical
(up to an additive constant independent of `y`) to minimizing
`y ↦ (Φ z + ⟪g_cur, y - z_i⟫ + (L / 2) ‖y - z_i‖²) + f_i y - ⟪G, y⟫` with
`G := g_cur - g_bar + L • (x_hat - z_i)`. -/
theorem nesterov_surrogate_eq_inertial {i : Fin p} {Φ_z : ℝ} {f_i : E i → EReal}
    {g_cur g_bar x_cur x_hat : E i} {L : ℝ} {X_i : Set (E i)} {x_next : E i} :
    IsMinOn (fun y ↦ ((⟪g_bar, y⟫ + (L / 2) * ‖y - x_hat‖ ^ 2 : ℝ) : EReal) + f_i y) X_i x_next ↔
      IsMinOn (fun y ↦
        (((Φ_z + ⟪g_cur, y - x_cur⟫ + (L / 2) * ‖y - x_cur‖ ^ 2 -
          ⟪g_cur - g_bar + L • (x_hat - x_cur), y⟫ : ℝ) : EReal)) + f_i y) X_i x_next := by
  let C : ℝ := Φ_z - ⟪g_cur, x_cur⟫ + (L / 2) * (‖x_cur‖ ^ 2 - ‖x_hat‖ ^ 2)
  have hid : ∀ y : E i,
      (((Φ_z + ⟪g_cur, y - x_cur⟫ + (L / 2) * ‖y - x_cur‖ ^ 2 -
          ⟪g_cur - g_bar + L • (x_hat - x_cur), y⟫ : ℝ) : EReal) + f_i y) =
      (((⟪g_bar, y⟫ + (L / 2) * ‖y - x_hat‖ ^ 2 : ℝ) : EReal) + f_i y) + (C : EReal) := fun y ↦ by
    have hreal : Φ_z + ⟪g_cur, y - x_cur⟫ + (L / 2) * ‖y - x_cur‖ ^ 2 -
        ⟪g_cur - g_bar + L • (x_hat - x_cur), y⟫ =
        (⟪g_bar, y⟫ + (L / 2) * ‖y - x_hat‖ ^ 2) + C := by
      have h1 : ‖y - x_cur‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x_cur⟫ + ‖x_cur‖ ^ 2 := norm_sub_sq_real y x_cur
      have h2 : ‖y - x_hat‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x_hat⟫ + ‖x_hat‖ ^ 2 := norm_sub_sq_real y x_hat
      rw [h1, h2, inner_sub_right, inner_add_left, inner_sub_left, real_inner_smul_left,
        inner_sub_left, real_inner_comm x_cur y, real_inner_comm x_hat y]
      dsimp [C]
      ring
    rw [hreal, EReal.coe_add]
    ac_rfl
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro h y hy
    rw [hid x_next, hid y]
    exact add_le_add (h y hy) le_rfl
  · intro h y hy
    have hxy := h y hy
    rw [hid x_next, hid y] at hxy
    have hsub := add_le_add hxy (le_refl ((-C : ℝ) : EReal))
    have hc_cancel : ∀ a : EReal, (a + (C : EReal)) + ((-C : ℝ) : EReal) = a := fun a ↦ by
      rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
    rwa [hc_cancel, hc_cancel] at hsub

/-- **Multi-convex Lipschitz-gradient inertial NSDP**: suppose `y ↦ Φ (blockUpdate x_cur i y)` is
convex and `L`-smooth (`L ≥ 0`), `y ↦ (f_i y).toReal` is convex on `{y ∈ X_i | f_i y ≠ ⊤}` (and
never takes `⊥`), and `x_next` minimizes `y ↦ ⟪g_bar, y⟫ + f_i y + (L / 2) ‖y - x_hat‖²` on `X_i`
where `x_hat = x_cur i + α • dx_cur`, `x_bar = x_cur i + ζ • dx_cur`, and `g_bar` is the block
gradient of `Φ` at `blockUpdate x_cur i x_bar`. Then for every `ν > 0` (with `η > 0` when
`ν ∈ (0, 1)` and `L > 0`), `Φ (blockUpdate x_cur i x_next) + f_i x_next + η ‖x_next - x_cur i‖² ≤`
`Φ x_cur + f_i (x_cur i) + γ ‖dx_cur‖²` with `γ = (L / 2) * (ζ² + (ζ - α)² / ν)` and
`η = (1 - ν) * L / 2`. -/
theorem nsdp_of_multiConvex_nesterov {i : Fin p} {Φ : PiLp 2 E → ℝ} {g_i : PiLp 2 E → E i}
    {f_i : E i → EReal} {X_i : Set (E i)}
    {x_cur : PiLp 2 E} {x_next dx_cur : E i} {L α ζ ν : ℝ}
    (hL : 0 ≤ L) (hν : 0 < ν)
    (hf_bot : ∀ w, f_i w ≠ ⊥)
    (hx_cur_mem : x_cur i ∈ X_i) (hx_next_mem : x_next ∈ X_i) (hx_cur_top : f_i (x_cur i) ≠ ⊤)
    (hconv_Φ : ConvexOn ℝ Set.univ (fun y ↦ Φ (blockUpdate x_cur i y)))
    (hsmooth_Φ :
      TauCeti.HasLipschitzGrad L (fun y ↦ Φ (blockUpdate x_cur i y))
        (fun y ↦ g_i (blockUpdate x_cur i y)))
    (hconv_f : ConvexOn ℝ {y ∈ X_i | f_i y ≠ ⊤} (fun y ↦ (f_i y).toReal))
    (hmin : let x_hat := x_cur i + α • dx_cur
      let x_bar := x_cur i + ζ • dx_cur
      let g_bar := g_i (blockUpdate x_cur i x_bar)
      IsMinOn (fun y ↦ ((⟪g_bar, y⟫ + (L / 2) * ‖y - x_hat‖ ^ 2 : ℝ) : EReal) + f_i y)
        X_i x_next) :
    let x_upd : PiLp 2 E := blockUpdate x_cur i x_next
    let γ : ℝ := (L / 2) * (ζ ^ 2 + (ζ - α) ^ 2 / ν)
    let η : ℝ := (1 - ν) * L / 2
    (Φ x_upd : EReal) + f_i x_next + ((η * ‖x_next - x_cur i‖ ^ 2 : ℝ) : EReal) ≤
      (Φ x_cur : EReal) + f_i (x_cur i) + ((γ * ‖dx_cur‖ ^ 2 : ℝ) : EReal) := by
  intro x_upd γ η
  let x_hat := x_cur i + α • dx_cur
  let x_bar := x_cur i + ζ • dx_cur
  let g_bar := g_i (blockUpdate x_cur i x_bar)
  have hm_cur : ((⟪g_bar, x_next⟫ + (L / 2) * ‖x_next - x_hat‖ ^ 2 : ℝ) : EReal) + f_i x_next ≤
      ((⟪g_bar, x_cur i⟫ + (L / 2) * ‖x_cur i - x_hat‖ ^ 2 : ℝ) : EReal) + f_i (x_cur i) :=
    hmin hx_cur_mem
  have hx_next_top : f_i x_next ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_add_top, top_le_iff] at hm_cur
    exact EReal.add_ne_top (EReal.coe_ne_top _) hx_cur_top hm_cur
  have hdesc_Φ : Φ x_upd ≤ Φ (blockUpdate x_cur i x_bar) +
      ⟪g_bar, x_next - x_bar⟫ + (L / 2) * ‖x_next - x_bar‖ ^ 2 :=
    hsmooth_Φ.apply_le_add_inner_add_div_norm_sq x_bar x_next
  have hconv_ineq : Φ (blockUpdate x_cur i x_bar) + ⟪g_bar, x_cur i - x_bar⟫ ≤ Φ x_cur := by
    have hf_bar : HasFDerivAt (fun y ↦ Φ (blockUpdate x_cur i y))
        (innerSL ℝ (g_i (blockUpdate x_cur i x_bar))) x_bar :=
      hsmooth_Φ.hasFDerivAt x_bar
    have hc := hconv_Φ.add_inner_le_of_hasFDerivAt
      (g := fun y ↦ g_i (blockUpdate x_cur i y)) hf_bar (x_cur i)
    simpa only [blockUpdate_self] using hc
  have hΦ_diff : Φ x_upd - Φ x_cur ≤
      ⟪g_bar, x_next - x_cur i⟫ + (L / 2) * ‖x_next - x_bar‖ ^ 2 := by
    have hinner :
        ⟪g_bar, x_next - x_bar⟫ - ⟪g_bar, x_cur i - x_bar⟫ = ⟪g_bar, x_next - x_cur i⟫ := by
      rw [← inner_sub_right, sub_sub_sub_cancel_right]
    linarith
  have hobj_sc : StrongConvexOn {y ∈ X_i | f_i y ≠ ⊤} L
      (fun y ↦ (⟪g_bar, y⟫ + (L / 2) * ‖y - x_hat‖ ^ 2) + (f_i y).toReal) := by
    have hquad_sc := strongConvexOn_half_mul_norm_sub_sq hconv_f.1 hL x_hat
    refine ⟨hconv_f.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hf_c := hconv_f.2 hx hy ha hb hab
    have hq_c := hquad_sc.2 hx hy ha hb hab
    dsimp only at hf_c hq_c ⊢
    simp only [smul_eq_mul] at hf_c hq_c ⊢
    have hlin : ⟪g_bar, a • x + b • y⟫ = a * ⟪g_bar, x⟫ + b * ⟪g_bar, y⟫ := by
      simp only [inner_add_right, real_inner_smul_right]
    linarith
  have hopt := strongConvexOn_quad_step_le (S := {y ∈ X_i | f_i y ≠ ⊤})
    ⟨hx_cur_mem, hx_cur_top⟩ ⟨hx_next_mem, hx_next_top⟩ hf_bot (fun _ hw ↦ hw.2) hobj_sc
    (fun _ hy ↦ hmin hy.1)
  have hinner_diff : ⟪g_bar, x_next - x_cur i⟫ = ⟪g_bar, x_next⟫ - ⟪g_bar, x_cur i⟫ :=
    inner_sub_right _ _ _
  let u : E i := x_next - x_cur i
  have hvec_bar : x_next - x_bar = u - ζ • dx_cur := by dsimp [u, x_bar]; abel
  have hvec_hat : x_next - x_hat = u - α • dx_cur := by dsimp [u, x_hat]; abel
  have hcur_hat : x_cur i - x_hat = -(α • dx_cur) := by dsimp [x_hat]; abel
  have hexp_norm : ‖x_next - x_bar‖ ^ 2 - ‖x_next - x_hat‖ ^ 2 -
      ‖x_next - x_cur i‖ ^ 2 + ‖x_cur i - x_hat‖ ^ 2 =
      -‖u‖ ^ 2 + 2 * (α - ζ) * ⟪u, dx_cur⟫ + ζ ^ 2 * ‖dx_cur‖ ^ 2 := by
    rw [hvec_bar, hvec_hat, hcur_hat, norm_neg]
    have h1 := norm_sub_sq_real u (ζ • dx_cur)
    have h2 := norm_sub_sq_real u (α • dx_cur)
    have h3 : ‖ζ • dx_cur‖ ^ 2 = ζ ^ 2 * ‖dx_cur‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h4 : ‖α • dx_cur‖ ^ 2 = α ^ 2 * ‖dx_cur‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [h1, h2, h3, h4, real_inner_smul_right, real_inner_smul_right]
    change ‖u‖ ^ 2 - 2 * (ζ * ⟪u, dx_cur⟫) + ζ ^ 2 * ‖dx_cur‖ ^ 2 -
        (‖u‖ ^ 2 - 2 * (α * ⟪u, dx_cur⟫) + α ^ 2 * ‖dx_cur‖ ^ 2) - ‖u‖ ^ 2 +
        α ^ 2 * ‖dx_cur‖ ^ 2 = _
    ring
  have hcross : 2 * (α - ζ) * ⟪u, dx_cur⟫ ≤ ν * ‖u‖ ^ 2 + ((ζ - α) ^ 2 / ν) * ‖dx_cur‖ ^ 2 := by
    have hcs : |⟪u, dx_cur⟫| ≤ ‖u‖ * ‖dx_cur‖ := abs_real_inner_le_norm u dx_cur
    have hbd : 2 * (α - ζ) * ⟪u, dx_cur⟫ ≤ 2 * |ζ - α| * (‖u‖ * ‖dx_cur‖) := by
      have h1 : 2 * (α - ζ) * ⟪u, dx_cur⟫ ≤ |2 * (α - ζ) * ⟪u, dx_cur⟫| := le_abs_self _
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_sub_comm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
    have hyoung : 2 * |ζ - α| * (‖u‖ * ‖dx_cur‖) ≤
        ν * ‖u‖ ^ 2 + ((ζ - α) ^ 2 / ν) * ‖dx_cur‖ ^ 2 := by
      have hsq : 0 ≤ (ν * ‖u‖ - |ζ - α| * ‖dx_cur‖) ^ 2 := sq_nonneg _
      have hexp : 2 * ν * |ζ - α| * ‖u‖ * ‖dx_cur‖ ≤
          ν ^ 2 * ‖u‖ ^ 2 + |ζ - α| ^ 2 * ‖dx_cur‖ ^ 2 := by linarith
      rw [sq_abs] at hexp
      have hdiv : 2 * |ζ - α| * (‖u‖ * ‖dx_cur‖) ≤
          (ν ^ 2 * ‖u‖ ^ 2 + (ζ - α) ^ 2 * ‖dx_cur‖ ^ 2) / ν := by
        rw [le_div_iff₀ hν]; linarith
      refine hdiv.trans_eq ?_
      field_simp [hν.ne']
    exact hbd.trans hyoung
  have hreal_final : Φ x_upd + (f_i x_next).toReal + η * ‖x_next - x_cur i‖ ^ 2 ≤
      Φ x_cur + (f_i (x_cur i)).toReal + γ * ‖dx_cur‖ ^ 2 := by
    have hcombined : (Φ x_upd + (f_i x_next).toReal) - (Φ x_cur + (f_i (x_cur i)).toReal) ≤
        (L / 2) * (‖x_next - x_bar‖ ^ 2 - ‖x_next - x_hat‖ ^ 2 -
          ‖x_next - x_cur i‖ ^ 2 + ‖x_cur i - x_hat‖ ^ 2) := by
      linarith [hΦ_diff, hopt, hinner_diff]
    rw [hexp_norm] at hcombined
    have hL2 : 0 ≤ L / 2 := div_nonneg hL zero_le_two
    have hbound := mul_le_mul_of_nonneg_left
      (show -‖u‖ ^ 2 + 2 * (α - ζ) * ⟪u, dx_cur⟫ + ζ ^ 2 * ‖dx_cur‖ ^ 2 ≤
        -(1 - ν) * ‖u‖ ^ 2 + (ζ ^ 2 + (ζ - α) ^ 2 / ν) * ‖dx_cur‖ ^ 2 by linarith) hL2
    dsimp [γ, η, u] at hcombined hbound ⊢
    linarith
  rw [← EReal.coe_toReal hx_next_top (hf_bot x_next),
    ← EReal.coe_toReal hx_cur_top (hf_bot (x_cur i)),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hreal_final

/-- **Matched-extrapolation multi-convex NSDP**: when `α = ζ`, the cross term disappears and the
multi-convex Lipschitz-gradient NSDP holds with `γ = (L / 2) * ζ²` and `η = L / 2`. -/
theorem nsdp_of_multiConvex_nesterov_eq {i : Fin p} {Φ : PiLp 2 E → ℝ} {g_i : PiLp 2 E → E i}
    {f_i : E i → EReal} {X_i : Set (E i)}
    {x_cur : PiLp 2 E} {x_next dx_cur : E i} {L ζ : ℝ}
    (hL : 0 ≤ L) (hf_bot : ∀ w, f_i w ≠ ⊥)
    (hx_cur_mem : x_cur i ∈ X_i) (hx_next_mem : x_next ∈ X_i) (hx_cur_top : f_i (x_cur i) ≠ ⊤)
    (hconv_Φ : ConvexOn ℝ Set.univ (fun y ↦ Φ (blockUpdate x_cur i y)))
    (hsmooth_Φ :
      TauCeti.HasLipschitzGrad L (fun y ↦ Φ (blockUpdate x_cur i y))
        (fun y ↦ g_i (blockUpdate x_cur i y)))
    (hconv_f : ConvexOn ℝ {y ∈ X_i | f_i y ≠ ⊤} (fun y ↦ (f_i y).toReal))
    (hmin : let x_bar := x_cur i + ζ • dx_cur
      let g_bar := g_i (blockUpdate x_cur i x_bar)
      IsMinOn (fun y ↦ ((⟪g_bar, y⟫ + (L / 2) * ‖y - x_bar‖ ^ 2 : ℝ) : EReal) + f_i y)
        X_i x_next) :
    let x_upd : PiLp 2 E := blockUpdate x_cur i x_next
    (Φ x_upd : EReal) + f_i x_next + (((L / 2) * ‖x_next - x_cur i‖ ^ 2 : ℝ) : EReal) ≤
      (Φ x_cur : EReal) + f_i (x_cur i) + (((L / 2) * ζ ^ 2 * ‖dx_cur‖ ^ 2 : ℝ) : EReal) := by
  intro x_upd
  have h1 := fun ν (hν0 : 0 < ν) ↦
    nsdp_of_multiConvex_nesterov hL hν0 hf_bot hx_cur_mem hx_next_mem hx_cur_top
      hconv_Φ hsmooth_Φ hconv_f (α := ζ) (ζ := ζ) hmin
  have h_ev : ∀ᶠ ν : ℝ in 𝓝[>] 0,
      (Φ x_upd : EReal) + f_i x_next +
        ((((1 - ν) * L / 2) * ‖x_next - x_cur i‖ ^ 2 : ℝ) : EReal) ≤
        (Φ x_cur : EReal) + f_i (x_cur i) +
          (((L / 2 * (ζ ^ 2 + 0) * ‖dx_cur‖ ^ 2 : ℝ)) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ν hν
    have hν' := h1 ν hν.1
    simpa only [sub_self, zero_pow two_ne_zero, zero_div] using hν'
  have hm_cur :
      ((⟪g_i (blockUpdate x_cur i (x_cur i + ζ • dx_cur)), x_next⟫ +
        (L / 2) * ‖x_next - (x_cur i + ζ • dx_cur)‖ ^ 2 : ℝ) : EReal) + f_i x_next ≤
      ((⟪g_i (blockUpdate x_cur i (x_cur i + ζ • dx_cur)), x_cur i⟫ +
        (L / 2) * ‖x_cur i - (x_cur i + ζ • dx_cur)‖ ^ 2 : ℝ) : EReal) + f_i (x_cur i) :=
    hmin hx_cur_mem
  have hx_next_top : f_i x_next ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_add_top, top_le_iff] at hm_cur
    exact EReal.add_ne_top (EReal.coe_ne_top _) hx_cur_top hm_cur
  have h_real_ev : ∀ᶠ ν : ℝ in 𝓝[>] 0,
      Φ x_upd + (f_i x_next).toReal + ((1 - ν) * L / 2) * ‖x_next - x_cur i‖ ^ 2 ≤
        Φ x_cur + (f_i (x_cur i)).toReal + (L / 2) * ζ ^ 2 * ‖dx_cur‖ ^ 2 := by
    filter_upwards [h_ev] with ν hν
    rw [← EReal.coe_toReal hx_next_top (hf_bot x_next),
      ← EReal.coe_toReal hx_cur_top (hf_bot (x_cur i)),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hν
    linarith
  have hlim : Tendsto (fun ν : ℝ ↦
      Φ x_upd + (f_i x_next).toReal + ((1 - ν) * L / 2) * ‖x_next - x_cur i‖ ^ 2) (𝓝[>] 0)
      (𝓝 (Φ x_upd + (f_i x_next).toReal + ((1 - 0) * L / 2) * ‖x_next - x_cur i‖ ^ 2)) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hlim_le := le_of_tendsto hlim h_real_ev
  rw [← EReal.coe_toReal hx_next_top (hf_bot x_next),
    ← EReal.coe_toReal hx_cur_top (hf_bot (x_cur i)),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

end MultiConvexNSDP

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem exists_nontrivial_isBlockSurrogate :
    ∃ (φ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ)
      (u : ℝ → PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ),
      IsBlockSurrogate φ 0 u (fun _ ↦ Set.univ) := by
  let φ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let g : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ := fun z ↦ z 0
  let L : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ := fun _ ↦ 1
  let κ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ := fun _ ↦ 2
  refine ⟨φ, lipGradBlockSurrogate φ 0 g κ, ?_⟩
  refine isBlockSurrogate_lipGradBlockSurrogate (L := L)
    (continuous_const.mul (continuous_norm.pow 2))
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0) continuous_const (fun z ↦ ?_)
    (fun _ ↦ by norm_num)
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfn : (fun y : ℝ ↦ φ (blockUpdate z 0 y)) =
        fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2 + (1 / 2 : ℝ) * ‖z 1‖ ^ 2 := by
      ext y
      simp only [φ, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, blockUpdate_apply_self,
        blockUpdate_apply_ne z (show (1 : Fin 2) ≠ 0 by decide)]
      rw [Real.norm_eq_abs, sq_abs]
      ring
    rw [hfn]
    have hd : HasFDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2 + (1 / 2 : ℝ) * ‖z 1‖ ^ 2)
        (innerSL ℝ x) x := by
      have hsq : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2 + (1 / 2 : ℝ) * ‖z 1‖ ^ 2) x x := by
        have h := ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).add_const
          ((1 / 2 : ℝ) * ‖z 1‖ ^ 2)
        convert h using 1
        norm_num
        ring
      have heq : ContinuousLinearMap.toSpanSingleton ℝ x = innerSL ℝ x :=
        ContinuousLinearMap.ext fun v ↦ by simp [mul_comm]
      rw [← heq]
      exact hsq.hasFDerivAt
    simpa [g, blockUpdate_apply_self] using hd
  · dsimp [L]; simp [g, blockUpdate_apply_self]

private theorem exists_nontrivial_not_isBlockSurrogate_of_lt :
    ∃ (φ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ),
      ¬ IsBlockSurrogate φ 0 (lipGradBlockSurrogate φ 0 (fun z ↦ z 0) (fun _ ↦ (1 / 2 : ℝ)))
        (fun _ ↦ Set.univ) := by
  let φ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  refine ⟨φ, fun h ↦ ?_⟩
  have hle := h.le_surrogate (z := (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ))) (fun _ ↦ Set.mem_univ _)
    (x_i := (1 : ℝ)) (Set.mem_univ _)
  have hnorm : ‖blockUpdate (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) 0 1‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, blockUpdate_apply_self,
      blockUpdate_apply_ne _ (show (1 : Fin 2) ≠ 0 by decide)]
    simp
  simp only [φ, lipGradBlockSurrogate_apply, PiLp.zero_apply, hnorm, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, inner_zero_left,
    add_zero, norm_one, one_pow, mul_one] at hle
  norm_num at hle

end Witnesses

end PaperLib.Optimization

end
