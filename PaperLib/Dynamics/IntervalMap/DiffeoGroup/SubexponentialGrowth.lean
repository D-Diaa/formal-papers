module

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.GroupTheory.Growth.NilpotentWordBound
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Subexponential Growth Obstructions for $C^{1+\alpha}$ Interval Diffeomorphisms

Formalizes Navas's Theorem A on finitely generated subexponential-growth groups acting faithfully on
$[a, b]$ by orientation-preserving $C^{1+\alpha}$ diffeomorphisms ($\alpha > 0$), together with
real $C^r$ and integer $C^k$ regularity APIs, interval calculus and permutation-extension helpers,
and unconditional standard-Lean-axioms witnesses.

## Main declarations

- Real regularity class on intervals: `PaperLib.Dynamics.IntervalDiffeo.ContDiffRealOn`,
  `PaperLib.Dynamics.IntervalDiffeo.contDiffRealOn_def`,
  `PaperLib.Dynamics.IntervalDiffeo.contDiffRealOn_iff`,
  `PaperLib.Dynamics.IntervalDiffeo.ContDiffRealOn.one_le`,
  `PaperLib.Dynamics.IntervalDiffeo.ContDiffRealOn.contDiffOn_floor`,
  `PaperLib.Dynamics.IntervalDiffeo.ContDiffRealOn.contDiffOn_one`,
  `PaperLib.Dynamics.IntervalDiffeo.ContDiffRealOn.of_contDiffOn_nat`,
  `PaperLib.Dynamics.IntervalDiffeo.ContDiffRealOn.exists_holderOnWith_derivWithin`,
  `PaperLib.Dynamics.IntervalDiffeo.contDiffRealOn_id`,
  `PaperLib.Dynamics.IntervalDiffeo.not_contDiffRealOn_abs`.
- Interval monotonicity and permutation extension:
  `PaperLib.Dynamics.IntervalDiffeo.strictMonoOn_Icc_of_derivWithin_pos`,
  `PaperLib.Dynamics.IntervalDiffeo.permIccToPerm`,
  `PaperLib.Dynamics.IntervalDiffeo.permIccToPerm_def`,
  `PaperLib.Dynamics.IntervalDiffeo.permIccToPerm_apply_of_mem`,
  `PaperLib.Dynamics.IntervalDiffeo.permIccToPerm_apply_of_notMem`,
  `PaperLib.Dynamics.IntervalDiffeo.permIccToPerm_bijOn`,
  `PaperLib.Dynamics.IntervalDiffeo.permIccToPermHom`,
  `PaperLib.Dynamics.IntervalDiffeo.permIccToPermHom_apply`,
  `PaperLib.Dynamics.IntervalDiffeo.permIccToPermHom_apply_of_mem`,
  `PaperLib.Dynamics.IntervalDiffeo.permIccToPermHom_apply_of_notMem`,
  `PaperLib.Dynamics.IntervalDiffeo.permIccToPermHom_bijOn`,
  `PaperLib.Dynamics.IntervalDiffeo.permIccToPermHom_injective`.
- Explicit ping-pong polynomials, subgroup, and unconditional standard-Lean-axioms witnesses:
  `PaperLib.Dynamics.IntervalDiffeo.pingPongPolyA`,
  `PaperLib.Dynamics.IntervalDiffeo.pingPongPolyB`,
  `PaperLib.Dynamics.IntervalDiffeo.pingPongPolyAPerm`,
  `PaperLib.Dynamics.IntervalDiffeo.pingPongPolyBPerm`,
  `PaperLib.Dynamics.IntervalDiffeo.exists_fg_subexponentialGrowth_virtuallyNilpotent_c1Alpha`,
  `PaperLib.Dynamics.IntervalDiffeo.subsingleton_of_one_lt_holder`,
  `PaperLib.Dynamics.IntervalDiffeo.isVirtuallyNilpotent_of_one_lt_holder`,
  `PaperLib.Dynamics.IntervalDiffeo.pingPongSubgroup`,
  `PaperLib.Dynamics.IntervalDiffeo.pingPongGenA`,
  `PaperLib.Dynamics.IntervalDiffeo.pingPongGenB`,
  `PaperLib.Dynamics.IntervalDiffeo.pingPongSubgroup_fg`,
  `PaperLib.Dynamics.IntervalDiffeo.pingPongSubgroup_bijOn`,
  `PaperLib.Dynamics.IntervalDiffeo.pingPongSubgroup_contDiff`,
  `PaperLib.Dynamics.IntervalDiffeo.pingPongSubgroup_derivWithin_pos`,
  `PaperLib.Dynamics.IntervalDiffeo.pingPongSubgroup_holderOnWith`,
  `PaperLib.Dynamics.IntervalDiffeo.pingPong_two_pow_le_ncard_pow`,
  `PaperLib.Dynamics.IntervalDiffeo.pingPong_not_subexponentialGrowth`,
  `PaperLib.Dynamics.IntervalDiffeo.pingPongSubgroup_not_isVirtuallyNilpotent`,
  `PaperLib.Dynamics.IntervalDiffeo.exists_fg_exponentialGrowth_contDiff_Icc`.
- Navas's Theorem A and regularity/intermediate-growth corollaries:
  `PaperLib.Dynamics.IntervalDiffeo.navas_isVirtuallyNilpotent_of_subexponentialGrowth_c1Alpha`,
  `PaperLib.Dynamics.IntervalDiffeo.navas_isVirtuallyNilpotent_of_forall_finset_subexponential`,
  `PaperLib.Dynamics.IntervalDiffeo.navas_isVirtuallyNilpotent_cReal`,
  `PaperLib.Dynamics.IntervalDiffeo.navas_isVirtuallyNilpotent_contDiffOn`,
  `PaperLib.Dynamics.IntervalDiffeo.hasPolynomialPow_of_subexponentialGrowth_c1Alpha`,
  `PaperLib.Dynamics.IntervalDiffeo.not_hasIntermediateGrowth_c1Alpha`,
  `PaperLib.Dynamics.IntervalDiffeo.not_hasIntermediateGrowth_cReal`,
  `PaperLib.Dynamics.IntervalDiffeo.not_hasIntermediateGrowth_contDiffOn`,
  `PaperLib.Dynamics.IntervalDiffeo.not_hasIntermediateGrowth_permIcc_c1Alpha`,
  `PaperLib.Dynamics.IntervalDiffeo.not_hasIntermediateGrowth_permIcc_cReal`.
-/

public section

open Filter Set Topology
open scoped NNReal Pointwise

namespace PaperLib.Dynamics.IntervalDiffeo

/-! ### Real regularity class $C^r$ on intervals -/

/-- Real regularity class $C^r$ ($r \ge 1$) on $S \subseteq \mathbb{R}$. -/
def ContDiffRealOn (r : ℝ) (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  1 ≤ r ∧ ContDiffOn ℝ (Nat.floor r) f S ∧ ∃ C : ℝ≥0,
    HolderOnWith C (r - (Nat.floor r : ℝ)).toNNReal (iteratedDerivWithin (Nat.floor r) f S) S

/-- Definitional equality characterizing `ContDiffRealOn r f S`. -/
lemma contDiffRealOn_def (r : ℝ) (f : ℝ → ℝ) (S : Set ℝ) : ContDiffRealOn r f S = (1 ≤ r ∧
    ContDiffOn ℝ (Nat.floor r) f S ∧ ∃ C : ℝ≥0, HolderOnWith C
      (r - (Nat.floor r : ℝ)).toNNReal (iteratedDerivWithin (Nat.floor r) f S) S) := by rfl

/-- Equivalence characterization of `ContDiffRealOn r f S`. -/
@[grind =] lemma contDiffRealOn_iff {r f S} : ContDiffRealOn r f S ↔ 1 ≤ r ∧
    ContDiffOn ℝ (Nat.floor r) f S ∧ ∃ C : ℝ≥0, HolderOnWith C
      (r - (Nat.floor r : ℝ)).toNNReal (iteratedDerivWithin (Nat.floor r) f S) S := by rfl

/-- A map in `ContDiffRealOn r f S` has regularity order `1 ≤ r`. -/
lemma ContDiffRealOn.one_le {r f S} (h : ContDiffRealOn r f S) : 1 ≤ r := h.1

/-- A map in `ContDiffRealOn r f S` is $C^{\lfloor r \rfloor}$ on `S`. -/
lemma ContDiffRealOn.contDiffOn_floor {r f S} (h : ContDiffRealOn r f S) :
    ContDiffOn ℝ (Nat.floor r) f S := h.2.1

/-- A map in `ContDiffRealOn r f S` is $C^1$ on `S`. -/
theorem ContDiffRealOn.contDiffOn_one {r f S} (h : ContDiffRealOn r f S) : ContDiffOn ℝ 1 f S :=
  h.contDiffOn_floor.of_le (by exact_mod_cast (Nat.one_le_floor_iff r).mpr h.one_le)

/-- Any $C^k$ map ($k \ge 1$) on $[a, b]$ ($a < b$) belongs to $C^{(k)}$ on $[a, b]$. -/
theorem ContDiffRealOn.of_contDiffOn_nat {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f (Icc a b)) : ContDiffRealOn (k : ℝ) f (Icc a b) := by
  refine ⟨Nat.one_le_cast.mpr hk, by simpa [Nat.floor_natCast] using hf, ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab))
  refine ⟨(2 * max M 0).toNNReal, fun x hx y hy ↦ ?_⟩
  have hd : dist (iteratedDerivWithin k f (Icc a b) x)
      (iteratedDerivWithin k f (Icc a b) y) ≤ 2 * max M 0 :=
    (dist_le_norm_add_norm _ _).trans (by linarith [hM x hx, hM y hy, le_max_left M 0])
  simpa [Nat.floor_natCast, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal (2 * max M 0) (mul_nonneg (by norm_num) (le_max_right M 0))] using
    ENNReal.ofReal_le_ofReal hd

private lemma holderOnWith_derivWithin_of_contDiffOn_two {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ∃ C : ℝ≥0, HolderOnWith C 1 (derivWithin f (Icc a b)) (Icc a b) := by
  have hc1 := hf.derivWithin (m := 1) (uniqueDiffOn_Icc hab) (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)
  refine ⟨(max M 0).toNNReal, ((convex_Icc a b).lipschitzOnWith_of_nnNorm_derivWithin_le
    (hc1.differentiableOn (by norm_num)) fun x hx ↦ ?_).holderOnWith⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hM x hx).trans ((le_max_left M 0).trans_eq (Real.coe_toNNReal _ (le_max_right M 0)).symm)

private lemma ContDiffRealOn.holderOnWith_derivWithin_min {r a b : ℝ} (hr : 1 < r)
    (hab : a < b) {f : ℝ → ℝ} (hf : ContDiffRealOn r f (Icc a b)) :
    ∃ C : ℝ≥0, HolderOnWith C (min (r - 1) 1).toNNReal (derivWithin f (Icc a b)) (Icc a b) := by
  by_cases hr2 : 2 ≤ r
  · simpa [min_eq_right (by linarith : 1 ≤ r - 1)] using holderOnWith_derivWithin_of_contDiffOn_two
      hab (hf.contDiffOn_floor.of_le (by exact_mod_cast (Nat.le_floor_iff (by linarith)).mpr hr2))
  · have hfl : Nat.floor r = 1 :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    obtain ⟨C, hC⟩ := hf.2.2; rw [hfl, Nat.cast_one, iteratedDerivWithin_one] at hC
    exact ⟨C, by simpa [min_eq_left (by linarith : r - 1 ≤ 1)] using hC⟩

/-- Every $C^r$ map ($r > 1$) on $[a, b]$ ($a < b$) has $\alpha$-Hölder derivative. -/
theorem ContDiffRealOn.exists_holderOnWith_derivWithin {r a b : ℝ} (hr : 1 < r) (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiffRealOn r f (Icc a b)) : ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ C : ℝ≥0,
      HolderOnWith C α.toNNReal (derivWithin f (Icc a b)) (Icc a b) :=
  ⟨min (r - 1) 1, lt_min (sub_pos.mpr hr) zero_lt_one, min_le_right _ _,
    hf.holderOnWith_derivWithin_min hr hab⟩

private lemma iteratedDerivWithin_id_eq_const {a b : ℝ} (hab : a < b) :
    ∀ n ≥ 1, ∃ c : ℝ, EqOn (iteratedDerivWithin n id (Icc a b)) (fun _ ↦ c) (Icc a b)
  | 0, hn => absurd hn (by decide)
  | 1, _ => ⟨1, fun _ hx ↦ by
      rw [iteratedDerivWithin_one, derivWithin_id _ _ (uniqueDiffOn_Icc hab _ hx)]⟩
  | n + 2, _ => let ⟨c, hc⟩ := iteratedDerivWithin_id_eq_const hab (n + 1) (Nat.succ_pos n)
      ⟨0, fun x hx ↦ by rw [iteratedDerivWithin_succ, derivWithin_congr hc (hc hx)]; simp⟩

/-- Positive witness: `id` belongs to $C^r$ on $[a, b]$ for all $r \ge 1$ and $a < b$. -/
theorem contDiffRealOn_id {r a b : ℝ} (hr : 1 ≤ r) (hab : a < b) :
    ContDiffRealOn r id (Icc a b) := by
  refine ⟨hr, contDiffOn_id, 0, fun x hx y hy ↦ ?_⟩
  obtain ⟨_, hc⟩ := iteratedDerivWithin_id_eq_const hab _ ((Nat.one_le_floor_iff r).mpr hr)
  rw [hc hx, hc hy, edist_self]; exact bot_le

/-- Negative witness: `abs` fails to be $C^1$ on $[-1, 1]$. -/
theorem not_contDiffRealOn_abs : ¬ ContDiffRealOn 1 (abs : ℝ → ℝ) (Icc (-1 : ℝ) 1) := fun h ↦
  not_differentiableAt_abs_zero <| ((h.contDiffOn_one.differentiableOn (by norm_num)) 0
    ⟨by norm_num, by norm_num⟩).differentiableAt
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩) Ioo_subset_Icc_self)

/-! ### Interval calculus and `Equiv.Perm` extension helpers -/

private lemma derivWithin_eq_slope_of_c1 {a b x y : ℝ} {f : ℝ → ℝ}
    (hc1 : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
    ∃ c ∈ Ioo x y, c ∈ Ioo a b ∧ derivWithin f (Icc a b) c = (f y - f x) / (y - x) := by
  have hioo : Ioo x y ⊆ Ioo a b := fun t ht ↦ ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩
  obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope f hxy
    (hc1.continuousOn.mono fun t ht ↦ ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩)
    fun t ht ↦ ((hc1.differentiableOn (by norm_num)).differentiableAt (Filter.mem_of_superset
      (isOpen_Ioo.mem_nhds (hioo ht)) Ioo_subset_Icc_self)).differentiableWithinAt
  exact ⟨c, hc, hioo hc, (derivWithin_of_mem_nhds
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds (hioo hc)) Ioo_subset_Icc_self)).trans hsl⟩

/-- A $C^1$ map on $[a, b]$ ($a, b \in \mathbb{R}$) with positive within-derivative is strictly
increasing. -/
theorem strictMonoOn_Icc_of_derivWithin_pos {a b : ℝ} {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Icc a b))
    (hf_pos : ∀ x ∈ Icc a b, 0 < derivWithin f (Icc a b) x) : StrictMonoOn f (Icc a b) := by
  intro x hx y hy hxy; obtain ⟨c, _, hcab, hslope⟩ := derivWithin_eq_slope_of_c1 hf_c1 hx hy hxy
  linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp
    (hslope ▸ hf_pos c (Ioo_subset_Icc_self hcab))]

/-- Extends a permutation of `[a, b]` to `ℝ` by the identity outside `[a, b]`. -/
noncomputable def permIccToPerm {a b : ℝ} (e : Equiv.Perm (Icc a b)) : Equiv.Perm ℝ :=
  by classical exact Equiv.Perm.ofSubtype e

/-- Definitional unfolding of `permIccToPerm e` as `Equiv.Perm.ofSubtype e`. -/
lemma permIccToPerm_def {a b : ℝ} (e : Equiv.Perm (Icc a b)) :
    permIccToPerm e = by classical exact Equiv.Perm.ofSubtype e := by rfl

/-- Evaluating `permIccToPerm e` at $x \in [a, b]$ returns `(e ⟨x, hx⟩ : ℝ)`. -/
@[simp] lemma permIccToPerm_apply_of_mem {a b : ℝ} (e : Equiv.Perm (Icc a b)) {x : ℝ}
    (hx : x ∈ Icc a b) : permIccToPerm e x = (e ⟨x, hx⟩ : ℝ) := by
  classical exact Equiv.Perm.ofSubtype_apply_of_mem e hx

/-- Evaluating `permIccToPerm e` at $x \notin [a, b]$ fixes $x$. -/
@[simp] lemma permIccToPerm_apply_of_notMem {a b : ℝ} (e : Equiv.Perm (Icc a b)) {x : ℝ}
    (hx : x ∉ Icc a b) : permIccToPerm e x = x := by
  classical exact Equiv.Perm.ofSubtype_apply_of_not_mem e hx

/-- `permIccToPerm e` maps $[a, b]$ bijectively onto $[a, b]$. -/
lemma permIccToPerm_bijOn {a b : ℝ} (e : Equiv.Perm (Icc a b)) :
    Set.BijOn (permIccToPerm e) (Icc a b) (Icc a b) :=
  ⟨fun _ hx ↦ (permIccToPerm_apply_of_mem e hx) ▸ (e ⟨_, hx⟩).2, fun _ hx _ hy h ↦ by
    rw [permIccToPerm_apply_of_mem e hx, permIccToPerm_apply_of_mem e hy] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h)),
   fun y hy ↦ ⟨_, (e.symm ⟨y, hy⟩).2,
     (permIccToPerm_apply_of_mem e (e.symm ⟨y, hy⟩).2).trans (by simp)⟩⟩

/-- Group homomorphism extending `Equiv.Perm (Icc a b)` to `Equiv.Perm ℝ`. -/
noncomputable def permIccToPermHom (a b : ℝ) : Equiv.Perm (Icc a b) →* Equiv.Perm ℝ :=
  by classical exact Equiv.Perm.ofSubtype

/-- Applying `permIccToPermHom a b` to `e` equals `permIccToPerm e`. -/
@[simp] lemma permIccToPermHom_apply {a b : ℝ} (e : Equiv.Perm (Icc a b)) :
    permIccToPermHom a b e = permIccToPerm e := by rfl

/-- Evaluating `permIccToPermHom a b e` at $x \in [a, b]$ returns `(e ⟨x, hx⟩ : ℝ)`. -/
lemma permIccToPermHom_apply_of_mem {a b : ℝ} (e : Equiv.Perm (Icc a b)) {x : ℝ}
    (hx : x ∈ Icc a b) : permIccToPermHom a b e x = (e ⟨x, hx⟩ : ℝ) :=
  permIccToPerm_apply_of_mem e hx

/-- Evaluating `permIccToPermHom a b e` at $x \notin [a, b]$ fixes $x$. -/
lemma permIccToPermHom_apply_of_notMem {a b : ℝ} (e : Equiv.Perm (Icc a b)) {x : ℝ}
    (hx : x ∉ Icc a b) : permIccToPermHom a b e x = x :=
  permIccToPerm_apply_of_notMem e hx

/-- `permIccToPermHom a b e` maps $[a, b]$ bijectively onto $[a, b]$. -/
lemma permIccToPermHom_bijOn (a b : ℝ) (e : Equiv.Perm (Icc a b)) :
    Set.BijOn (permIccToPermHom a b e) (Icc a b) (Icc a b) :=
  permIccToPerm_bijOn e

/-- The extension homomorphism `permIccToPermHom a b` is injective. -/
lemma permIccToPermHom_injective (a b : ℝ) : Function.Injective (permIccToPermHom a b) :=
  by classical exact Equiv.Perm.ofSubtype_injective

/-! ### Smooth ping-pong polynomials and diffeomorphisms of $[0, 1]$ -/

/-- Smooth polynomial mapping $[0, 1]$ onto $[0, 1]$ and $(1/8, 7/8)$ into $(1/8, 3/8)$. -/
noncomputable def pingPongPolyA (t : ℝ) : ℝ :=
  (1 - (1 - t) ^ 15 + 3 * t ^ 15 + t / 100) / (401 / 100)

/-- Conjugate polynomial $t \mapsto 1 - A(1 - t)$ mapping $(1/8, 7/8)$ into $(5/8, 7/8)$. -/
noncomputable def pingPongPolyB (t : ℝ) : ℝ := 1 - pingPongPolyA (1 - t)

/-- Definitional formula for `pingPongPolyA t`. -/
lemma pingPongPolyA_def (t : ℝ) :
    pingPongPolyA t = (1 - (1 - t) ^ 15 + 3 * t ^ 15 + t / 100) / (401 / 100) := by rfl

/-- Definitional formula for `pingPongPolyB t` as `1 - pingPongPolyA (1 - t)`. -/
lemma pingPongPolyB_def (t : ℝ) : pingPongPolyB t = 1 - pingPongPolyA (1 - t) := by rfl

/-- Endpoint value `pingPongPolyA 0 = 0`. -/
@[simp] lemma pingPongPolyA_zero : pingPongPolyA 0 = 0 := by norm_num [pingPongPolyA_def]

/-- Endpoint value `pingPongPolyA 1 = 1`. -/
@[simp] lemma pingPongPolyA_one : pingPongPolyA 1 = 1 := by norm_num [pingPongPolyA_def]

/-- Endpoint value `pingPongPolyB 0 = 0`. -/
@[simp] lemma pingPongPolyB_zero : pingPongPolyB 0 = 0 := by norm_num [pingPongPolyB_def]

/-- Endpoint value `pingPongPolyB 1 = 1`. -/
@[simp] lemma pingPongPolyB_one : pingPongPolyB 1 = 1 := by norm_num [pingPongPolyB_def]

private lemma hasDerivAt_pingPongPolyA (t : ℝ) :
    HasDerivAt pingPongPolyA ((15 * (1 - t) ^ 14 + 45 * t ^ 14 + 1 / 100) / (401 / 100)) t :=
  (((((((hasDerivAt_id' t).const_sub 1).fun_pow 15).const_sub 1).fun_add
    ((hasDerivAt_pow 15 t).const_mul 3)).fun_add
      ((hasDerivAt_id t).div_const 100)).div_const (401 / 100)).congr_deriv (by ring)

/-- Uniform positive lower bound `1 / 401 ≤ deriv pingPongPolyA t` on $\mathbb{R}$. -/
theorem deriv_pingPongPolyA_ge (t : ℝ) : 1 / 401 ≤ deriv pingPongPolyA t := by
  rw [(hasDerivAt_pingPongPolyA t).deriv]
  linarith [Even.pow_nonneg (by decide : Even 14) (1 - t), Even.pow_nonneg (by decide : Even 14) t]

/-- `pingPongPolyA` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_pingPongPolyA : StrictMono pingPongPolyA :=
  strictMono_of_deriv_pos fun t ↦ lt_of_lt_of_le (by norm_num) (deriv_pingPongPolyA_ge t)

/-- `pingPongPolyA` is $C^\infty$ smooth on $\mathbb{R}$. -/
theorem pingPongPolyA_contDiff : ContDiff ℝ ⊤ pingPongPolyA := by unfold pingPongPolyA; fun_prop

/-- `pingPongPolyB` is $C^\infty$ smooth on $\mathbb{R}$. -/
theorem pingPongPolyB_contDiff : ContDiff ℝ ⊤ pingPongPolyB := by
  unfold pingPongPolyB; exact contDiff_const.sub (pingPongPolyA_contDiff.comp (by fun_prop))

/-- `pingPongPolyA` is surjective onto $\mathbb{R}$. -/
theorem surjective_pingPongPolyA : Function.Surjective pingPongPolyA := fun y ↦ by
  let t : ℝ := max 1 (401 * |y|)
  have ht1 : 1 ≤ t := le_max_left _ _; have hy_le : 401 * |y| ≤ t := le_max_right _ _
  refine (intermediate_value_Icc (by linarith : -t ≤ t)
    pingPongPolyA_contDiff.continuous.continuousOn
    ⟨by have := one_le_pow₀ (by linarith : 1 ≤ 1 - (-t)) (n := 15)
        have := Odd.pow_nonpos (by decide : Odd 15) (by linarith : -t ≤ 0)
        rw [pingPongPolyA_def]; linarith [neg_abs_le y],
     by have := Odd.pow_nonpos (by decide : Odd 15) (by linarith : 1 - t ≤ 0)
        have := pow_nonneg (by linarith : 0 ≤ t) 15
        rw [pingPongPolyA_def]; linarith [le_abs_self y]⟩).imp fun _ h ↦ h.2

/-- `pingPongPolyA` packaged as a permutation of $\mathbb{R}$. -/
noncomputable def pingPongPolyAPerm : Equiv.Perm ℝ :=
  (strictMono_pingPongPolyA.orderIsoOfSurjective pingPongPolyA surjective_pingPongPolyA).toEquiv

/-- Pointwise evaluation of `pingPongPolyAPerm` equals `pingPongPolyA`. -/
@[simp] lemma pingPongPolyAPerm_apply (t : ℝ) : pingPongPolyAPerm t = pingPongPolyA t := by rfl

/-- `pingPongPolyB` packaged as a permutation of $\mathbb{R}$. -/
noncomputable def pingPongPolyBPerm : Equiv.Perm ℝ :=
  (Equiv.subLeft (1 : ℝ)).trans (pingPongPolyAPerm.trans (Equiv.subLeft (1 : ℝ)))

/-- Pointwise evaluation of `pingPongPolyBPerm` equals `pingPongPolyB`. -/
@[simp] lemma pingPongPolyBPerm_apply (t : ℝ) : pingPongPolyBPerm t = pingPongPolyB t := by rfl

/-- `pingPongPolyA` maps $(1/8, 7/8)$ into $(1/8, 3/8)$. -/
theorem pingPongPolyA_maps_Ioo :
    ∀ x ∈ Ioo (1 / 8 : ℝ) (7 / 8), pingPongPolyA x ∈ Ioo (1 / 8) (3 / 8) := fun x hx ↦
  ⟨lt_of_le_of_lt (by norm_num [pingPongPolyA_def]) (strictMono_pingPongPolyA hx.1),
    lt_of_lt_of_le (strictMono_pingPongPolyA hx.2) (by norm_num [pingPongPolyA_def])⟩

/-- `pingPongPolyB` maps $(1/8, 7/8)$ into $(5/8, 7/8)$. -/
theorem pingPongPolyB_maps_Ioo :
    ∀ x ∈ Ioo (1 / 8 : ℝ) (7 / 8), pingPongPolyB x ∈ Ioo (5 / 8) (7 / 8) := fun x hx ↦ by
  have hA := pingPongPolyA_maps_Ioo (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact ⟨by rw [pingPongPolyB_def]; linarith [hA.2], by rw [pingPongPolyB_def]; linarith [hA.1]⟩

/-! #### Closure of smooth orientation-preserving diffeomorphisms of $[0, 1]$ -/

private structure SmoothIccDiffeo (f : Equiv.Perm ℝ) : Prop where
  bij : Set.BijOn f (Icc 0 1) (Icc 0 1)
  contDiff : ContDiff ℝ ⊤ (f : ℝ → ℝ)
  deriv_pos : ∀ x : ℝ, 0 < deriv (f : ℝ → ℝ) x

private lemma smoothIccDiffeo_one : SmoothIccDiffeo (1 : Equiv.Perm ℝ) :=
  ⟨Set.bijOn_id _, contDiff_id, fun _ ↦ by simp⟩

private lemma smoothIccDiffeo_mul {f g : Equiv.Perm ℝ}
    (hf : SmoothIccDiffeo f) (hg : SmoothIccDiffeo g) : SmoothIccDiffeo (f * g) :=
  ⟨hf.bij.comp hg.bij, hf.contDiff.comp hg.contDiff, fun x ↦ by
    change 0 < deriv ((f : ℝ → ℝ) ∘ (g : ℝ → ℝ)) x
    rw [deriv_comp x (hf.contDiff.contDiffAt.differentiableAt (by simp))
      (hg.contDiff.contDiffAt.differentiableAt (by simp))]
    exact mul_pos (hf.deriv_pos (g x)) (hg.deriv_pos x)⟩

private lemma smoothIccDiffeo_inv {f : Equiv.Perm ℝ} (hf : SmoothIccDiffeo f) :
    SmoothIccDiffeo f⁻¹ := by
  have hcd : ContDiff ℝ ⊤ ((f.symm : Equiv.Perm ℝ) : ℝ → ℝ) :=
    contDiff_iff_contDiffAt.mpr fun y ↦ by
      let a := f.symm y; have hfa : ContDiffAt ℝ ⊤ (f : ℝ → ℝ) a := hf.contDiff.contDiffAt
      let f' : ℝ ≃L[ℝ] ℝ :=
        Units.mk0 (deriv (f : ℝ → ℝ) a) (hf.deriv_pos a).ne' • ContinuousLinearEquiv.refl ℝ ℝ
      have hfd : HasFDerivAt (f : ℝ → ℝ) (f' : ℝ →L[ℝ] ℝ) a := by
        convert (hfa.differentiableAt (by simp)).hasDerivAt.hasFDerivAt using 1
        ext; simp [f', smul_eq_mul, mul_comm]
      have h := (hfa.hasStrictFDerivAt hfd (by simp)).eventually_right_inverse
      change ∀ᶠ z in 𝓝 ((f : ℝ → ℝ) a), (f : ℝ → ℝ) (hfa.localInverse hfd (by simp) z) = z at h
      rw [Equiv.apply_symm_apply] at h
      exact (by simpa [a, Equiv.apply_symm_apply] using hfa.to_localInverse hfd (by simp) :
        ContDiffAt ℝ ⊤ (hfa.localInverse hfd (by simp)) y).congr_of_eventuallyEq
        (h.mono fun z hz ↦ f.injective (by simpa using hz.symm))
  refine ⟨⟨fun _ hy ↦ let ⟨x, hx, hfx⟩ := hf.bij.surjOn hy; hfx ▸ by simpa using hx,
    fun _ _ _ _ h ↦ f.symm.injective h,
    fun x hx ↦ ⟨f x, hf.bij.mapsTo hx, f.symm_apply_apply x⟩⟩, hcd, fun y ↦ ?_⟩
  have hc : deriv ((f : ℝ → ℝ) ∘ (f.symm : ℝ → ℝ)) y = 1 := by
    rw [show ((f : ℝ → ℝ) ∘ (f.symm : ℝ → ℝ)) = id from funext f.apply_symm_apply, deriv_id]
  rw [deriv_comp y (hf.contDiff.contDiffAt.differentiableAt (by simp))
    (hcd.contDiffAt.differentiableAt (by simp))] at hc
  change 0 < deriv (f.symm : ℝ → ℝ) y; nlinarith [hf.deriv_pos (f.symm y)]

private lemma smoothIccDiffeo_pingPongA : SmoothIccDiffeo pingPongPolyAPerm :=
  ⟨⟨fun _ hx ↦ ⟨by simpa using strictMono_pingPongPolyA.monotone hx.1,
      by simpa using strictMono_pingPongPolyA.monotone hx.2⟩,
    strictMono_pingPongPolyA.injective.injOn, fun y hy ↦
      let hinv : pingPongPolyA (pingPongPolyAPerm.symm y) = y :=
        pingPongPolyAPerm.apply_symm_apply y
      ⟨pingPongPolyAPerm.symm y, ⟨strictMono_pingPongPolyA.le_iff_le.mp
        (by rw [pingPongPolyA_zero, hinv]; exact hy.1), strictMono_pingPongPolyA.le_iff_le.mp
        (by rw [pingPongPolyA_one, hinv]; exact hy.2)⟩, by simp⟩⟩,
   pingPongPolyA_contDiff, fun x ↦ lt_of_lt_of_le (by norm_num) (deriv_pingPongPolyA_ge x)⟩

private lemma smoothIccDiffeo_pingPongB : SmoothIccDiffeo pingPongPolyBPerm :=
  let hτ : Set.BijOn (Equiv.subLeft (1 : ℝ)) (Icc 0 1) (Icc 0 1) :=
    ⟨fun _ hx ↦ by simp only [Equiv.subLeft_apply, mem_Icc] at hx ⊢; constructor <;> linarith,
     (Equiv.subLeft (1 : ℝ)).injective.injOn,
     fun y hy ↦ ⟨1 - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by simp⟩⟩
  ⟨hτ.comp (smoothIccDiffeo_pingPongA.bij.comp hτ), pingPongPolyB_contDiff, fun x ↦ by
    have hB := ((hasDerivAt_pingPongPolyA (1 - x)).comp x
      ((hasDerivAt_id x).const_sub 1)).const_sub 1
    rw [show (pingPongPolyBPerm : ℝ → ℝ) = fun t ↦ 1 - (pingPongPolyA ∘ fun y ↦ 1 - y) t from
      funext fun t ↦ by simp [pingPongPolyB_def], hB.deriv]
    linarith [Even.pow_nonneg (by decide : Even 14) (1 - (1 - x)),
      Even.pow_nonneg (by decide : Even 14) (1 - x)]⟩

private lemma SmoothIccDiffeo.derivWithin_pos {f : Equiv.Perm ℝ} (hf : SmoothIccDiffeo f)
    {x : ℝ} (hx : x ∈ Icc 0 1) : 0 < derivWithin (f : ℝ → ℝ) (Icc 0 1) x := by
  rw [(hf.contDiff.contDiffAt.differentiableAt (by simp)).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)]
  exact hf.deriv_pos x

private lemma smoothIccDiffeo_holder {f : Equiv.Perm ℝ} (hf : SmoothIccDiffeo f)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ≥0, HolderOnWith C α.toNNReal (derivWithin (f : ℝ → ℝ) (Icc 0 1)) (Icc 0 1) :=
  let ⟨C, hC⟩ := holderOnWith_derivWithin_of_contDiffOn_two zero_lt_one
    (hf.contDiff.of_le le_top).contDiffOn
  ⟨C, fun x hx y hy ↦ (hC x hx y hy).trans <| mul_le_mul_right (ENNReal.rpow_le_rpow_of_exponent_ge
    (by rw [edist_dist, ENNReal.ofReal_le_one, Real.dist_eq, abs_sub_le_iff]
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
    (by simpa [Real.coe_toNNReal _ hα₀.le] using hα₁)) ↑C⟩

/-! #### Faithful `ℤ` action by powers of `pingPongPolyAPerm` -/

private lemma finite_set_pow {G : Type*} [Group G] {S : Set G} (hS : S.Finite) :
    ∀ n : ℕ, (S ^ n).Finite
  | 0 => by rw [pow_zero]; exact Set.finite_one
  | n + 1 => by rw [pow_succ]; exact (finite_set_pow hS n).mul hS

private lemma finite_symmUnit_pow {G : Type*} [Group G] (S : Finset G) (n : ℕ) :
    (Group.symmUnit (S : Set G) ^ n).Finite := by
  rw [Group.symmUnit_def]
  exact finite_set_pow ((S.finite_toSet.union S.finite_toSet.inv).union (Set.finite_singleton 1)) n

private lemma symmUnit_pow_int_bound (S : Finset (Multiplicative ℤ)) :
    ∀ n : ℕ, ∀ g ∈ Group.symmUnit (S : Set (Multiplicative ℤ)) ^ n,
      g.toAdd.natAbs ≤ n * S.sup (fun x ↦ x.toAdd.natAbs)
  | 0, g, hg => by rw [pow_zero, Set.mem_one] at hg; subst hg; simp
  | n + 1, _, hg => by
      rw [pow_succ] at hg; obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hg
      have hv_le : v.toAdd.natAbs ≤ S.sup (fun x ↦ x.toAdd.natAbs) := by
        rcases Group.mem_symmUnit_iff.mp hv with h | h | rfl
        · exact Finset.le_sup (f := fun x : Multiplicative ℤ ↦ x.toAdd.natAbs) h
        · simpa using Finset.le_sup (f := fun x : Multiplicative ℤ ↦ x.toAdd.natAbs) h
        · simp
      simpa [Nat.succ_mul] using (Int.natAbs_add_le u.toAdd v.toAdd).trans
        (add_le_add (symmUnit_pow_int_bound S n u hu) hv_le)

private lemma multiplicative_int_subexponential (S : Finset (Multiplicative ℤ)) :
    Tendsto (fun n : ℕ ↦ ((Group.symmUnit (S : Set (Multiplicative ℤ)) ^ n).ncard : ℝ) ^
      (1 / (n : ℝ))) atTop (𝓝 1) := by
  let M : ℕ := S.sup (fun x ↦ x.toAdd.natAbs)
  have h1 : Tendsto (fun n : ℕ ↦ (2 * M + 1 : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (2 * M + 1 : ℝ))).rpow
      ((tendsto_const_nhds (x := 1)).div_atTop tendsto_natCast_atTop_atTop) (Or.inl (by positivity))
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_div_mul_add 1 1 0 (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((mul_one (1 : ℝ) ▸ h1.mul h2).congr' (eventually_atTop.mpr ⟨1, fun n _ ↦
      (Real.mul_rpow (by positivity) (Nat.cast_nonneg n)).symm⟩)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    exact Real.one_le_rpow (Nat.one_le_cast.mpr ((Set.ncard_pos (finite_symmUnit_pow S n)).mpr
      ⟨1, by simpa only [one_pow] using
        Set.pow_mem_pow (a := (1 : Multiplicative ℤ)) (Group.one_mem_symmUnit _) (n := n)⟩))
      (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let F := (Finset.Icc (-(n * M : ℤ)) (n * M : ℤ)).image Multiplicative.ofAdd
    have hcard : (Group.symmUnit (S : Set (Multiplicative ℤ)) ^ n).ncard ≤ F.card :=
      (Set.ncard_le_ncard (fun g hg ↦ Finset.mem_coe.mpr <| Finset.mem_image.mpr
        ⟨g.toAdd, Finset.mem_Icc.mpr <| abs_le.mp (Int.natCast_natAbs g.toAdd ▸
          (by exact_mod_cast symmUnit_pow_int_bound S n g hg : (g.toAdd.natAbs : ℤ) ≤ n * M)),
          ofAdd_toAdd g⟩) F.finite_toSet).trans_eq (Set.ncard_coe_finset F)
    have hF : F.card ≤ (2 * M + 1) * n := Finset.card_image_le.trans <| by
      rw [Int.card_Icc, show (n * M : ℤ) + 1 - -(n * M : ℤ) = ↑(2 * n * M + 1) by push_cast; ring,
        Int.toNat_natCast, add_mul, one_mul]; nlinarith [hn]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hcard.trans hF) (by positivity)

private lemma pingPongPolyAPerm_pow_half_lt :
    ∀ n : ℕ, (pingPongPolyAPerm ^ (n + 1)) (1 / 2) < 1 / 2
  | 0 => by simp only [Nat.zero_add, pow_one, pingPongPolyAPerm_apply, pingPongPolyA_def]; norm_num
  | n + 1 => by
      rw [pow_succ', Equiv.Perm.mul_apply, pingPongPolyAPerm_apply]
      exact (strictMono_pingPongPolyA (pingPongPolyAPerm_pow_half_lt n)).trans
        (by norm_num [pingPongPolyA_def])

/-- Unconditional witness (standard Lean axioms): `Multiplicative ℤ` is finitely generated,
virtually nilpotent, of subexponential growth, and acts faithfully on $[0, 1]$ by $C^{1+1}$
diffeomorphisms via powers of `pingPongPolyAPerm`. -/
theorem exists_fg_subexponentialGrowth_virtuallyNilpotent_c1Alpha :
    ∃ ρ : Multiplicative ℤ →* Equiv.Perm ℝ,
      Group.FG (Multiplicative ℤ) ∧ Group.IsVirtuallyNilpotent (Multiplicative ℤ) ∧
      (∀ S : Finset (Multiplicative ℤ), Subgroup.closure (S : Set (Multiplicative ℤ)) = ⊤ →
        Tendsto (fun n : ℕ ↦ ((Group.symmUnit (S : Set (Multiplicative ℤ)) ^ n).ncard : ℝ) ^
          (1 / (n : ℝ))) atTop (𝓝 1)) ∧
      (∀ g, (∀ x ∈ Icc (0 : ℝ) 1, ρ g x = x) → g = 1) ∧
      (∀ g, Set.BijOn (ρ g) (Icc 0 1) (Icc 0 1)) ∧ (∀ g, ContDiffOn ℝ 1 (ρ g) (Icc 0 1)) ∧
      (∀ g, ∀ x ∈ Icc (0 : ℝ) 1, 0 < derivWithin (ρ g) (Icc 0 1) x) ∧ (∀ g, ∃ C : ℝ≥0,
        HolderOnWith C (1 : ℝ).toNNReal (derivWithin (ρ g) (Icc 0 1)) (Icc 0 1)) := by
  let ρ : Multiplicative ℤ →* Equiv.Perm ℝ :=
    { toFun := fun g ↦ pingPongPolyAPerm ^ g.toAdd, map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [zpow_add] }
  have hs : ∀ g : Multiplicative ℤ, SmoothIccDiffeo (ρ g) := fun g ↦ by
    suffices ∀ z : ℤ, SmoothIccDiffeo (pingPongPolyAPerm ^ z) from this g.toAdd
    intro z; induction z using Int.induction_on with
    | zero => simpa using smoothIccDiffeo_one
    | succ _ ih => rw [zpow_add_one]; exact smoothIccDiffeo_mul ih smoothIccDiffeo_pingPongA
    | pred _ ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
                   exact smoothIccDiffeo_mul ih (smoothIccDiffeo_inv smoothIccDiffeo_pingPongA)
  refine ⟨ρ, Group.fg_iff.mpr ⟨_, Group.isSymmetricGeneratingSet_intSymmetricGenSet.closure_eq_top,
    Group.intSymmetricGenSet_finite⟩, CommGroup.isNilpotent.isVirtuallyNilpotent,
    fun S _ ↦ multiplicative_int_subexponential S, fun g hg ↦ ?_, fun g ↦ (hs g).bij,
    fun g ↦ ((hs g).contDiff.of_le (by norm_num)).contDiffOn,
    fun g _ hx ↦ (hs g).derivWithin_pos hx,
    fun g ↦ by simpa using smoothIccDiffeo_holder (hs g) zero_lt_one le_rfl⟩
  have hhalf : (pingPongPolyAPerm ^ g.toAdd) (1 / 2) = 1 / 2 := hg (1 / 2) (by norm_num)
  cases h : g.toAdd with
  | ofNat m => cases m with
    | zero => exact Multiplicative.toAdd.injective h
    | succ n => rw [h, Int.ofNat_eq_natCast, zpow_natCast] at hhalf
                exact absurd hhalf (pingPongPolyAPerm_pow_half_lt n).ne
  | negSucc n => exact absurd (by simpa [h] using
      (congrArg (pingPongPolyAPerm ^ (n + 1)) hhalf).symm :
      (pingPongPolyAPerm ^ (n + 1)) (1 / 2) = 1 / 2) (pingPongPolyAPerm_pow_half_lt n).ne

/-! #### Regularity threshold $1 < \alpha$ forces triviality -/

private lemma bijOn_strictMonoOn_endpoints {a b : ℝ} {f : ℝ → ℝ}
    (hm : StrictMonoOn f (Icc a b)) (hb : Set.BijOn f (Icc a b) (Icc a b)) (hab : a ≤ b) :
    f a = a ∧ f b = b := by
  refine ⟨le_antisymm ?_ (hb.mapsTo ⟨le_rfl, hab⟩).1, le_antisymm (hb.mapsTo ⟨hab, le_rfl⟩).2 ?_⟩
  · obtain ⟨x, hx, h⟩ := hb.surjOn ⟨le_rfl, hab⟩
    exact (eq_or_lt_of_le hx.1).elim (· ▸ h.le) fun lt ↦ (hm ⟨le_rfl, hab⟩ hx lt).le.trans h.le
  · obtain ⟨x, hx, h⟩ := hb.surjOn ⟨hab, le_rfl⟩
    exact (eq_or_lt_of_le hx.2).elim (· ▸ h.ge) fun lt ↦ h.ge.trans (hm hx ⟨hab, le_rfl⟩ lt).le

/-- Unconditional rigidity (standard Lean axioms): any faithful $C^{1+\alpha}$ action
($\alpha > 1$) on $[a, b]$ ($a < b$) forces the group to be a subsingleton. -/
theorem subsingleton_of_one_lt_holder {G : Type*} [Group G] {a b α : ℝ} (hab : a < b) (hα : 1 < α)
    (ρ : G →* Equiv.Perm ℝ) (hfaith : ∀ g, (∀ x ∈ Icc a b, ρ g x = x) → g = 1)
    (hbij : ∀ g, Set.BijOn (ρ g) (Icc a b) (Icc a b)) (hc1 : ∀ g, ContDiffOn ℝ 1 (ρ g) (Icc a b))
    (hpos : ∀ g, ∀ x ∈ Icc a b, 0 < derivWithin (ρ g) (Icc a b) x) (hhold : ∀ g, ∃ C : ℝ≥0,
      HolderOnWith C α.toNNReal (derivWithin (ρ g) (Icc a b)) (Icc a b)) : Subsingleton G := by
  refine subsingleton_iff_forall_eq 1 |>.mpr fun g ↦ hfaith g fun x hx ↦ ?_
  let f : ℝ → ℝ := ρ g; let φ : ℝ → ℝ := derivWithin f (Icc a b)
  obtain ⟨C, hC⟩ := hhold g; have hα₀ : 0 < α := zero_lt_one.trans hα
  have hφ_zero : ∀ c ∈ Ioo a b, HasDerivAt φ 0 c := fun c hc ↦ by
    rw [hasDerivAt_iff_tendsto_slope]
    have hd : Tendsto (fun y : ℝ ↦ dist y c) (𝓝[≠] c) (𝓝 0) := by simpa [dist_self] using
      (tendsto_id.dist tendsto_const_nhds :
        Tendsto (fun y : ℝ ↦ dist y c) (𝓝 c) (𝓝 (dist c c))).mono_left nhdsWithin_le_nhds
    refine tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa [Real.zero_rpow (sub_pos.mpr hα).ne'] using
        tendsto_const_nhds.mul (hd.rpow_const (Or.inr (sub_pos.mpr hα).le)) :
        Tendsto (fun y : ℝ ↦ (C : ℝ) * dist y c ^ (α - 1)) (𝓝[≠] c) (𝓝 0))
      (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_)
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hc), self_mem_nhdsWithin] with y hy hne
    have hhol := hC.dist_le (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hc)
    rw [Real.coe_toNNReal _ hα₀.le] at hhol
    rw [show dist (slope φ c y) 0 = dist (φ y) (φ c) / dist y c by
      simp [slope_def_field, Real.dist_eq]]
    exact (div_le_div_of_nonneg_right hhol (dist_pos.mpr hne).le).trans_eq
      (by rw [mul_div_assoc, Real.rpow_sub_one (dist_pos.mpr hne).ne'])
  have hφ_const : ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, φ u = φ v := fun _ hu _ hv ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun c hc ↦ (hφ_zero c hc).differentiableAt.differentiableWithinAt)
      (fun c hc ↦ (hφ_zero c hc).deriv) hu hv
  obtain ⟨hfa, hfb⟩ := bijOn_strictMonoOn_endpoints
    (strictMonoOn_Icc_of_derivWithin_pos (hc1 g) (hpos g)) (hbij g) hab.le
  obtain ⟨ξ, _, hξab, hslope⟩ := derivWithin_eq_slope_of_c1 (f := f) (hc1 g)
    ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have h1 : ∀ t ∈ Ioo a b, φ t = 1 := fun t ht ↦ (hφ_const t ht ξ hξab).trans <| by
    rw [show φ ξ = (f b - f a) / (b - a) from hslope, show f a = a from hfa,
      show f b = b from hfb, div_self (sub_pos.mpr hab).ne']
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact hfa
  · obtain ⟨η, _, hηab, hsl⟩ := derivWithin_eq_slope_of_c1 (f := f) (hc1 g) ⟨le_rfl, hab.le⟩ hx hax
    change f x = x; linarith [show f a = a from hfa,
      (div_eq_one_iff_eq (sub_pos.mpr hax).ne').mp (hsl.symm.trans (h1 η hηab))]

/-- Any group admitting a faithful $C^{1+\alpha}$ action ($\alpha > 1$) on $[a, b]$ ($a < b$)
is virtually nilpotent. -/
theorem isVirtuallyNilpotent_of_one_lt_holder {G : Type*} [Group G] {a b α : ℝ} (hab : a < b)
    (hα : 1 < α) (ρ : G →* Equiv.Perm ℝ) (hfaith : ∀ g, (∀ x ∈ Icc a b, ρ g x = x) → g = 1)
    (hbij : ∀ g, Set.BijOn (ρ g) (Icc a b) (Icc a b)) (hc1 : ∀ g, ContDiffOn ℝ 1 (ρ g) (Icc a b))
    (hpos : ∀ g, ∀ x ∈ Icc a b, 0 < derivWithin (ρ g) (Icc a b) x) (hhold : ∀ g, ∃ C : ℝ≥0,
      HolderOnWith C α.toNNReal (derivWithin (ρ g) (Icc a b)) (Icc a b)) :
    Group.IsVirtuallyNilpotent G :=
  let _ := subsingleton_of_one_lt_holder hab hα ρ hfaith hbij hc1 hpos hhold
  have : IsMulCommutative G := ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  CommGroup.isNilpotent.isVirtuallyNilpotent

/-! #### Ping-pong subgroup and free subsemigroup lower bound -/

/-- The 2-generator subgroup generated by `pingPongPolyAPerm` and `pingPongPolyBPerm`. -/
noncomputable def pingPongSubgroup : Subgroup (Equiv.Perm ℝ) :=
  Subgroup.closure ({pingPongPolyAPerm, pingPongPolyBPerm} : Set (Equiv.Perm ℝ))

/-- First generator of `pingPongSubgroup`. -/
noncomputable def pingPongGenA : pingPongSubgroup :=
  ⟨pingPongPolyAPerm, Subgroup.subset_closure (by simp)⟩

/-- Second generator of `pingPongSubgroup`. -/
noncomputable def pingPongGenB : pingPongSubgroup :=
  ⟨pingPongPolyBPerm, Subgroup.subset_closure (by simp)⟩

/-- Coercion of `pingPongGenA` to `Equiv.Perm ℝ` equals `pingPongPolyAPerm`. -/
@[simp] lemma pingPongGenA_coe : (pingPongGenA : Equiv.Perm ℝ) = pingPongPolyAPerm := by rfl

/-- Coercion of `pingPongGenB` to `Equiv.Perm ℝ` equals `pingPongPolyBPerm`. -/
@[simp] lemma pingPongGenB_coe : (pingPongGenB : Equiv.Perm ℝ) = pingPongPolyBPerm := by rfl

private lemma pingPongSubgroup_smooth (g : pingPongSubgroup) :
    SmoothIccDiffeo (g : Equiv.Perm ℝ) := by
  rcases g with ⟨g, hg⟩; induction hg using Subgroup.closure_induction with
  | mem _ hx => rcases hx with rfl | rfl <;>
      first | exact smoothIccDiffeo_pingPongA | exact smoothIccDiffeo_pingPongB
  | one => exact smoothIccDiffeo_one
  | mul _ _ _ _ ihx ihy => exact smoothIccDiffeo_mul ihx ihy
  | inv _ _ ihx => exact smoothIccDiffeo_inv ihx

private lemma pingPongSubgroup_closure_eq_top :
    Subgroup.closure ({pingPongGenA, pingPongGenB} : Set pingPongSubgroup) = ⊤ :=
  (by ext; simp [Subtype.ext_iff] : (Subtype.val ⁻¹' ({pingPongPolyAPerm,
    pingPongPolyBPerm} : Set (Equiv.Perm ℝ)) : Set pingPongSubgroup) =
      {pingPongGenA, pingPongGenB}) ▸ Subgroup.closure_closure_coe_preimage

/-- `pingPongSubgroup` is finitely generated (by `pingPongGenA` and `pingPongGenB`). -/
theorem pingPongSubgroup_fg : Group.FG pingPongSubgroup := Group.fg_iff.mpr
  ⟨{pingPongGenA, pingPongGenB}, pingPongSubgroup_closure_eq_top, (Set.finite_singleton _).insert _⟩

/-- Every element of `pingPongSubgroup` maps $[0, 1]$ bijectively onto $[0, 1]$. -/
theorem pingPongSubgroup_bijOn (g : pingPongSubgroup) :
    Set.BijOn (g : Equiv.Perm ℝ) (Icc 0 1) (Icc 0 1) := (pingPongSubgroup_smooth g).bij

/-- Every element of `pingPongSubgroup` is $C^\infty$ smooth on $\mathbb{R}$. -/
theorem pingPongSubgroup_contDiff (g : pingPongSubgroup) :
    ContDiff ℝ ⊤ (g : Equiv.Perm ℝ) := (pingPongSubgroup_smooth g).contDiff

/-- Every element of `pingPongSubgroup` has strictly positive within-derivative on $[0, 1]$. -/
theorem pingPongSubgroup_derivWithin_pos (g : pingPongSubgroup) {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 < derivWithin (g : Equiv.Perm ℝ) (Icc 0 1) x := (pingPongSubgroup_smooth g).derivWithin_pos hx

/-- Every element of `pingPongSubgroup` has $\alpha$-Hölder within-derivative on $[0, 1]$ for
$0 < \alpha \le 1$. -/
theorem pingPongSubgroup_holderOnWith {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (g : pingPongSubgroup) :
    ∃ C : ℝ≥0, HolderOnWith C α.toNNReal (derivWithin (g : Equiv.Perm ℝ) (Icc 0 1)) (Icc 0 1) :=
  smoothIccDiffeo_holder (pingPongSubgroup_smooth g) hα₀ hα₁

private noncomputable def pingPongWord : ∀ n : ℕ, (Fin n → Bool) → pingPongSubgroup
  | 0, _ => 1
  | n + 1, w => (if w 0 then pingPongGenA else pingPongGenB) * pingPongWord n (fun i ↦ w i.succ)

private lemma pingPongWord_mem_pow : ∀ (n : ℕ) (w : Fin n → Bool),
    pingPongWord n w ∈ ({pingPongGenA, pingPongGenB} : Set pingPongSubgroup) ^ n
  | 0, _ => by simp [pingPongWord, pow_zero]
  | n + 1, w => by
      rw [pingPongWord, pow_succ']
      exact Set.mul_mem_mul (by cases w 0 <;> simp) (pingPongWord_mem_pow n _)

private lemma pingPongWord_eval_half : ∀ (n : ℕ) (w : Fin n → Bool),
    ((pingPongWord n w : pingPongSubgroup) : Equiv.Perm ℝ) (1 / 2) ∈ Ioo (1 / 8 : ℝ) (7 / 8)
  | 0, _ => by simp only [pingPongWord, Subgroup.coe_one, Equiv.Perm.coe_one, id_eq]; norm_num
  | n + 1, w => by
      have ih := pingPongWord_eval_half n (fun i ↦ w i.succ)
      rw [pingPongWord, Subgroup.coe_mul, Equiv.Perm.mul_apply]
      cases h0 : w 0
      · simp only [Bool.false_eq_true, ↓reduceIte, pingPongGenB_coe, pingPongPolyBPerm_apply]
        have hB := pingPongPolyB_maps_Ioo _ ih; exact ⟨by linarith [hB.1], hB.2⟩
      · simp only [↓reduceIte, pingPongGenA_coe, pingPongPolyAPerm_apply]
        have hA := pingPongPolyA_maps_Ioo _ ih; exact ⟨hA.1, by linarith [hA.2]⟩

private lemma pingPongWord_fst_eq_of_eval_half_eq {n : ℕ} {w₁ w₂ : Fin (n + 1) → Bool}
    (heval : ((pingPongWord (n + 1) w₁ : pingPongSubgroup) : Equiv.Perm ℝ) (1 / 2) =
      ((pingPongWord (n + 1) w₂ : pingPongSubgroup) : Equiv.Perm ℝ) (1 / 2)) :
    w₁ 0 = w₂ 0 := by
  have h1 := pingPongWord_eval_half n (fun i ↦ w₁ i.succ)
  have h2 := pingPongWord_eval_half n (fun i ↦ w₂ i.succ)
  cases hw1 : w₁ 0 <;> cases hw2 : w₂ 0 <;> try rfl
  all_goals
    exfalso; simp only [pingPongWord, Subgroup.coe_mul, Equiv.Perm.mul_apply, hw1, hw2,
      Bool.false_eq_true, ↓reduceIte, pingPongGenA_coe, pingPongGenB_coe,
      pingPongPolyAPerm_apply, pingPongPolyBPerm_apply] at heval
    first | linarith [(pingPongPolyB_maps_Ioo _ h1).1, (pingPongPolyA_maps_Ioo _ h2).2]
          | linarith [(pingPongPolyA_maps_Ioo _ h1).2, (pingPongPolyB_maps_Ioo _ h2).1]

private lemma pingPongWord_injective : ∀ n : ℕ, Function.Injective (pingPongWord n)
  | 0, _, _, _ => funext fun i ↦ i.elim0
  | n + 1, w₁, w₂, heq => by
      have h0 := pingPongWord_fst_eq_of_eval_half_eq
        (congrArg (fun g : pingPongSubgroup ↦ (g : Equiv.Perm ℝ) (1 / 2)) heq)
      rw [pingPongWord, h0] at heq
      exact funext (Fin.cases h0 fun j ↦
        congrFun (pingPongWord_injective n (mul_left_cancel heq)) j)

/-- Exponential lower bound $2^n \le |\{a_H, b_H\}^n|$ for positive words in `pingPongSubgroup`. -/
theorem pingPong_two_pow_le_ncard_pow (n : ℕ) :
    2 ^ n ≤ (({pingPongGenA, pingPongGenB} : Set pingPongSubgroup) ^ n).ncard := by
  calc 2 ^ n = (Set.univ : Set (Fin n → Bool)).ncard := by simp
    _ = (Set.range (pingPongWord n)).ncard :=
      (Set.image_univ ▸ Set.ncard_image_of_injective _ (pingPongWord_injective n)).symm
    _ ≤ _ := Set.ncard_le_ncard (Set.range_subset_iff.mpr (pingPongWord_mem_pow n))
      (finite_set_pow ((Set.finite_singleton _).insert _) n)

/-- Sharpness witness (unconditional, standard Lean axioms): `pingPongSubgroup` admits a faithful
orientation-preserving $C^\infty$ action on $[0, 1]$ and fails subexponential growth. -/
theorem pingPong_not_subexponentialGrowth :
    ¬ (∀ S : Finset pingPongSubgroup, Subgroup.closure (S : Set pingPongSubgroup) = ⊤ →
      Tendsto (fun n : ℕ ↦ ((Group.symmUnit (S : Set pingPongSubgroup) ^ n).ncard : ℝ) ^
        (1 / (n : ℝ))) atTop (𝓝 1)) := by
  intro hsub; classical
  let S : Finset pingPongSubgroup := {pingPongGenA, pingPongGenB}
  have hgen : Subgroup.closure (S : Set pingPongSubgroup) = ⊤ := by
    simpa [S] using pingPongSubgroup_closure_eq_top
  refine absurd (le_of_tendsto_of_tendsto (tendsto_const_nhds (x := (2 : ℝ)))
    (hsub S hgen) ?_) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hle : 2 ^ n ≤ (Group.symmUnit (S : Set pingPongSubgroup) ^ n).ncard :=
    ((by ext; simp [S] : ({pingPongGenA, pingPongGenB} : Set pingPongSubgroup) = S) ▸
      pingPong_two_pow_le_ncard_pow n).trans (Set.ncard_le_ncard
        (Set.pow_subset_pow (Group.subset_symmUnit _) (Group.one_mem_symmUnit _) le_rfl)
        (finite_symmUnit_pow S n))
  rw [show (2 : ℝ) = ((2 : ℝ) ^ (n : ℝ)) ^ (1 / (n : ℝ)) by
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel (by positivity), Real.rpow_one]]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) (by positivity)

/-- Sharpness witness (unconditional, standard Lean axioms): `pingPongSubgroup` is not virtually
nilpotent. -/
theorem pingPongSubgroup_not_isVirtuallyNilpotent :
    ¬ Group.IsVirtuallyNilpotent pingPongSubgroup :=
  Group.not_isVirtuallyNilpotent_of_two_pow_le_ncard_pow
    ((Set.finite_singleton _).insert _) pingPong_two_pow_le_ncard_pow

private noncomputable def restrictIccHom : pingPongSubgroup →* Equiv.Perm (Icc (0 : ℝ) 1) where
  toFun g := Set.BijOn.equiv (g : Equiv.Perm ℝ) (pingPongSubgroup_bijOn g)
  map_one' := by ext ⟨x, _⟩; rfl
  map_mul' g h := by ext ⟨x, _⟩; rfl

private noncomputable def pingPongRestrictHom : pingPongSubgroup →* Equiv.Perm ℝ :=
  (permIccToPermHom 0 1).comp restrictIccHom

private lemma pingPongRestrictHom_eqOn (g : pingPongSubgroup) :
    Set.EqOn (pingPongRestrictHom g : ℝ → ℝ) (g : ℝ → ℝ) (Icc 0 1) := fun _ hx ↦ by
  change permIccToPermHom 0 1 (restrictIccHom g) _ = _
  rw [permIccToPermHom_apply_of_mem _ hx]; rfl

/-- Sharpness witness (unconditional, standard Lean axioms): there exists a finitely generated
non-virtually-nilpotent group acting faithfully on $[0, 1]$ by orientation-preserving $C^\infty$
diffeomorphisms (fixing $\mathbb{R} \setminus [0, 1]$ pointwise). -/
theorem exists_fg_exponentialGrowth_contDiff_Icc :
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G) (ρ : G →* Equiv.Perm ℝ),
      (∀ g : G, (∀ x ∈ Icc (0 : ℝ) 1, ρ g x = x) → g = 1) ∧
      (∀ g : G, Set.BijOn (ρ g) (Icc 0 1) (Icc 0 1)) ∧
      (∀ g : G, ContDiffOn ℝ ⊤ (ρ g) (Icc 0 1)) ∧
      (∀ g : G, ∀ x ∈ Icc (0 : ℝ) 1, 0 < derivWithin (ρ g) (Icc 0 1) x) ∧
      ¬ Group.IsVirtuallyNilpotent G := by
  let _ := pingPongSubgroup_fg
  refine ⟨pingPongRestrictHom.range, inferInstance,
    Group.fg_of_surjective pingPongRestrictHom.rangeRestrict_surjective,
    pingPongRestrictHom.range.subtype, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, g, rfl⟩ hu
    refine Subtype.ext (Equiv.Perm.ext fun x ↦ ?_)
    exact if hx : x ∈ Icc (0 : ℝ) 1 then hu x hx else
      permIccToPermHom_apply_of_notMem (restrictIccHom g) hx
  · rintro ⟨_, g, rfl⟩
    exact (pingPongSubgroup_bijOn g).congr (pingPongRestrictHom_eqOn g).symm
  · rintro ⟨_, g, rfl⟩
    exact (pingPongSubgroup_contDiff g).contDiffOn.congr (pingPongRestrictHom_eqOn g)
  · rintro ⟨_, g, rfl⟩ x hx
    have hEq := pingPongRestrictHom_eqOn g
    exact (derivWithin_congr hEq (hEq hx)).symm ▸ pingPongSubgroup_derivWithin_pos g hx
  · let aG := pingPongRestrictHom.rangeRestrict pingPongGenA
    let bG := pingPongRestrictHom.rangeRestrict pingPongGenB
    let wordG : ∀ n : ℕ, (Fin n → Bool) → pingPongRestrictHom.range :=
      fun n w ↦ pingPongRestrictHom.rangeRestrict (pingPongWord n w)
    have hmem : ∀ (n : ℕ) (w : Fin n → Bool), wordG n w ∈ ({aG, bG} : Set _) ^ n := by
      intro n; induction n with
      | zero => intro _; simp [wordG, pingPongWord, pow_zero]
      | succ n ih =>
          intro w; dsimp only [wordG]; rw [pingPongWord, map_mul, pow_succ']
          exact Set.mul_mem_mul (by cases w 0 <;> simp [aG, bG]) (ih _)
    have hinj : ∀ n : ℕ, Function.Injective (wordG n) := by
      intro n; induction n with
      | zero => intro _ _ _; funext i; exact i.elim0
      | succ n ih =>
          intro w₁ w₂ heq
          have h0 := pingPongWord_fst_eq_of_eval_half_eq <| by
            have h1 := pingPongRestrictHom_eqOn (pingPongWord (n + 1) w₁)
              (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
            have h2 := pingPongRestrictHom_eqOn (pingPongWord (n + 1) w₂)
              (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
            have h3 := congrArg (fun u : pingPongRestrictHom.range ↦ (u : Equiv.Perm ℝ) (1 / 2)) heq
            simpa [wordG] using h1.symm.trans (h3.trans h2)
          have htail : wordG n (fun i ↦ w₁ i.succ) = wordG n (fun i ↦ w₂ i.succ) := by
            dsimp only [wordG] at heq; simp only [pingPongWord, h0, map_mul] at heq
            exact mul_left_cancel heq
          exact funext (Fin.cases h0 fun j ↦ congrFun (ih htail) j)
    have hexp : ∀ n : ℕ, 2 ^ n ≤ (({aG, bG} : Set pingPongRestrictHom.range) ^ n).ncard := by
      intro n; calc 2 ^ n = (Set.univ : Set (Fin n → Bool)).ncard := by simp
        _ = (Set.range (wordG n)).ncard :=
          (Set.image_univ ▸ Set.ncard_image_of_injective _ (hinj n)).symm
        _ ≤ _ := Set.ncard_le_ncard (Set.range_subset_iff.mpr (hmem n))
          (finite_set_pow ((Set.finite_singleton _).insert _) n)
    exact Group.not_isVirtuallyNilpotent_of_two_pow_le_ncard_pow
      ((Set.finite_singleton _).insert _) hexp

/-! ### Navas's Theorem A and regularity corollaries -/

/-- **Navas's Theorem A on $C^{1+\alpha}$ interval diffeomorphisms of subexponential growth**
(A. Navas, *Growth of groups and diffeomorphisms of the interval*, Geom. Funct. Anal. **18**
(2008), no. 3, 988–1028, Theorem A): any finitely generated group of subexponential growth acting
faithfully on a nondegenerate compact interval $[a, b]$ ($a < b$) by orientation-preserving
$C^{1+\alpha}$ diffeomorphisms ($\alpha > 0$) is virtually nilpotent. -/
megatheorem navas_isVirtuallyNilpotent_of_subexponentialGrowth_c1Alpha
    {G : Type*} [Group G] [Group.FG G]
    (hsub : ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ →
      Tendsto
        (fun n : ℕ ↦ ((Group.symmUnit (S : Set G) ^ n).ncard : ℝ) ^ (1 / (n : ℝ)))
        atTop (𝓝 1))
    {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (ρ : G →* Equiv.Perm ℝ)
    (hfaith : ∀ g : G, (∀ x ∈ Set.Icc a b, ρ g x = x) → g = 1)
    (hbij : ∀ g : G, Set.BijOn (ρ g) (Set.Icc a b) (Set.Icc a b))
    (hc1 : ∀ g : G, ContDiffOn ℝ 1 (ρ g) (Set.Icc a b))
    (hpos : ∀ g : G, ∀ x ∈ Set.Icc a b, 0 < derivWithin (ρ g) (Set.Icc a b) x)
    (hhold : ∀ g : G, ∃ C : ℝ≥0,
      HolderOnWith C α.toNNReal (derivWithin (ρ g) (Set.Icc a b)) (Set.Icc a b)) :
    Group.IsVirtuallyNilpotent G

/-- **Navas's Theorem A for all nonempty finite subsets**: if every nonempty finite subset
$S \subseteq G$ satisfies $\lim_{n \to \infty} |S^n|^{1/n} = 1$, then $G$ is virtually nilpotent. -/
@[megatheorem_corollary]
theorem navas_isVirtuallyNilpotent_of_forall_finset_subexponential {G : Type*} [Group G]
    [Group.FG G] (hsub : ∀ S : Finset G, S.Nonempty → Tendsto (fun n : ℕ ↦
      (((S : Set G) ^ n).ncard : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1))
    {a b α : ℝ} (hab : a < b) (hα : 0 < α) (ρ : G →* Equiv.Perm ℝ)
    (hfaith : ∀ g, (∀ x ∈ Icc a b, ρ g x = x) → g = 1)
    (hbij : ∀ g, Set.BijOn (ρ g) (Icc a b) (Icc a b)) (hc1 : ∀ g, ContDiffOn ℝ 1 (ρ g) (Icc a b))
    (hpos : ∀ g, ∀ x ∈ Icc a b, 0 < derivWithin (ρ g) (Icc a b) x) (hhold : ∀ g, ∃ C : ℝ≥0,
      HolderOnWith C α.toNNReal (derivWithin (ρ g) (Icc a b)) (Icc a b)) :
    Group.IsVirtuallyNilpotent G := by
  classical
  refine navas_isVirtuallyNilpotent_of_subexponentialGrowth_c1Alpha (fun S _ ↦ ?_)
    hab hα ρ hfaith hbij hc1 hpos hhold
  let S' : Finset G := insert 1 (S ∪ S.image Inv.inv)
  have hS'_eq : (S' : Set G) = Group.symmUnit (S : Set G) := by
    ext g; simp only [S', Finset.coe_insert, Finset.coe_union, Finset.coe_image, Set.mem_insert_iff,
      Set.mem_union, Set.mem_image, Finset.mem_coe, Group.mem_symmUnit_iff]
    constructor
    · rintro (rfl | hg | ⟨y, hy, rfl⟩) <;> first
      | exact Or.inr (Or.inr rfl) | exact Or.inl hg | exact Or.inr (Or.inl (by simpa using hy))
    · rintro (hg | hinv | rfl) <;> first
      | exact Or.inr (Or.inl hg) | exact Or.inr (Or.inr ⟨g⁻¹, hinv, inv_inv g⟩) | exact Or.inl rfl
  simpa [hS'_eq] using hsub S' ⟨1, Finset.mem_insert_self 1 _⟩

/-- **Navas's Theorem A in real $C^r$ regularity ($r > 1$)**: any finitely generated group of
subexponential growth acting faithfully on $[a, b]$ ($a < b$) by $C^r$ diffeomorphisms ($r > 1$) is
virtually nilpotent. -/
@[megatheorem_corollary]
theorem navas_isVirtuallyNilpotent_cReal {G : Type*} [Group G] [Group.FG G]
    (hsub : ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ → Tendsto (fun n : ℕ ↦
      ((Group.symmUnit (S : Set G) ^ n).ncard : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1))
    {a b r : ℝ} (hab : a < b) (hr : 1 < r) (ρ : G →* Equiv.Perm ℝ)
    (hfaith : ∀ g, (∀ x ∈ Icc a b, ρ g x = x) → g = 1)
    (hbij : ∀ g, Set.BijOn (ρ g) (Icc a b) (Icc a b))
    (hcr : ∀ g, ContDiffRealOn r (ρ g) (Icc a b))
    (hpos : ∀ g, ∀ x ∈ Icc a b, 0 < derivWithin (ρ g) (Icc a b) x) :
    Group.IsVirtuallyNilpotent G :=
  navas_isVirtuallyNilpotent_of_subexponentialGrowth_c1Alpha hsub hab
    (lt_min (sub_pos.mpr hr) zero_lt_one) ρ hfaith hbij (fun g ↦ (hcr g).contDiffOn_one) hpos
    (fun g ↦ (hcr g).holderOnWith_derivWithin_min hr hab)

/-- **Navas's Theorem A in integer $C^k$ regularity ($k \ge 2$)**: any finitely generated group of
subexponential growth acting faithfully on $[a, b]$ ($a < b$) by $C^k$ diffeomorphisms ($k \ge 2$)
is virtually nilpotent. -/
@[megatheorem_corollary]
theorem navas_isVirtuallyNilpotent_contDiffOn {G : Type*} [Group G] [Group.FG G]
    (hsub : ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ → Tendsto (fun n : ℕ ↦
      ((Group.symmUnit (S : Set G) ^ n).ncard : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1))
    {a b : ℝ} (hab : a < b) {k : ℕ} (hk : 2 ≤ k) (ρ : G →* Equiv.Perm ℝ)
    (hfaith : ∀ g, (∀ x ∈ Icc a b, ρ g x = x) → g = 1)
    (hbij : ∀ g, Set.BijOn (ρ g) (Icc a b) (Icc a b))
    (hck : ∀ g, ContDiffOn ℝ k (ρ g) (Icc a b))
    (hpos : ∀ g, ∀ x ∈ Icc a b, 0 < derivWithin (ρ g) (Icc a b) x) :
    Group.IsVirtuallyNilpotent G :=
  navas_isVirtuallyNilpotent_cReal hsub hab (by exact_mod_cast (by omega : 1 < k))
    ρ hfaith hbij (fun g ↦ ContDiffRealOn.of_contDiffOn_nat (by omega) hab (hck g)) hpos

/-- **Polynomial word growth for $C^{1+\alpha}$ interval diffeomorphism groups**: any finitely
generated group of subexponential growth acting faithfully on $[a, b]$ ($a < b$) by
orientation-preserving $C^{1+\alpha}$ diffeomorphisms ($\alpha > 0$) has polynomial word-power
growth on every finite subset. -/
@[megatheorem_corollary]
theorem hasPolynomialPow_of_subexponentialGrowth_c1Alpha {G : Type*} [Group G] [Group.FG G]
    (hsub : ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ → Tendsto (fun n : ℕ ↦
      ((Group.symmUnit (S : Set G) ^ n).ncard : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1))
    {a b α : ℝ} (hab : a < b) (hα : 0 < α) (ρ : G →* Equiv.Perm ℝ)
    (hfaith : ∀ g, (∀ x ∈ Icc a b, ρ g x = x) → g = 1)
    (hbij : ∀ g, Set.BijOn (ρ g) (Icc a b) (Icc a b)) (hc1 : ∀ g, ContDiffOn ℝ 1 (ρ g) (Icc a b))
    (hpos : ∀ g, ∀ x ∈ Icc a b, 0 < derivWithin (ρ g) (Icc a b) x) (hhold : ∀ g, ∃ C : ℝ≥0,
      HolderOnWith C α.toNNReal (derivWithin (ρ g) (Icc a b)) (Icc a b)) :
    ∀ S : Set G, S.Finite → ∃ C : ℝ, ∃ d : ℕ, 1 ≤ C ∧
      ∀ n : ℕ, ((S ^ n).ncard : ℝ) ≤ C * (n + 1 : ℝ) ^ d :=
  Group.exists_pow_ncard_le_pow_of_isVirtuallyNilpotent
    (navas_isVirtuallyNilpotent_of_subexponentialGrowth_c1Alpha
      hsub hab hα ρ hfaith hbij hc1 hpos hhold)

/-- **Obstruction to faithful $C^{1+\alpha}$ actions of intermediate-growth groups**: a finitely
generated group of subexponential growth without polynomial growth cannot act faithfully on
$[a, b]$ ($a < b$) by orientation-preserving $C^{1+\alpha}$ diffeomorphisms ($\alpha > 0$). -/
@[megatheorem_corollary]
theorem not_hasIntermediateGrowth_c1Alpha {G : Type*} [Group G] [Group.FG G]
    (hsub : ∀ S : Finset G, S.Nonempty → Tendsto (fun n : ℕ ↦
      (((S : Set G) ^ n).ncard : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1))
    (hnotpoly : ¬ ∀ S : Set G, S.Finite → ∃ C : ℝ, ∃ d : ℕ,
      ∀ n : ℕ, ((S ^ n).ncard : ℝ) ≤ C * (n + 1 : ℝ) ^ d)
    {a b α : ℝ} (hab : a < b) (hα : 0 < α) :
    ¬ ∃ ρ : G →* Equiv.Perm ℝ,
      (∀ g, (∀ x ∈ Icc a b, ρ g x = x) → g = 1) ∧
      (∀ g, Set.BijOn (ρ g) (Icc a b) (Icc a b)) ∧ (∀ g, ContDiffOn ℝ 1 (ρ g) (Icc a b)) ∧
      (∀ g, ∀ x ∈ Icc a b, 0 < derivWithin (ρ g) (Icc a b) x) ∧ (∀ g, ∃ C : ℝ≥0,
        HolderOnWith C α.toNNReal (derivWithin (ρ g) (Icc a b)) (Icc a b)) := by
  rintro ⟨ρ, hfaith, hbij, hc1, hpos, hhold⟩
  have hvn := navas_isVirtuallyNilpotent_of_forall_finset_subexponential
    hsub hab hα ρ hfaith hbij hc1 hpos hhold
  exact hnotpoly fun S hS ↦ let ⟨C, d, _, hbd⟩ :=
    Group.exists_pow_ncard_le_pow_of_isVirtuallyNilpotent hvn S hS; ⟨C, d, hbd⟩

/-- **Obstruction to faithful $C^r$ actions ($r > 1$) of intermediate-growth groups**. -/
@[megatheorem_corollary]
theorem not_hasIntermediateGrowth_cReal {G : Type*} [Group G] [Group.FG G]
    (hsub : ∀ S : Finset G, S.Nonempty → Tendsto (fun n : ℕ ↦
      (((S : Set G) ^ n).ncard : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1))
    (hnotpoly : ¬ ∀ S : Set G, S.Finite → ∃ C : ℝ, ∃ d : ℕ,
      ∀ n : ℕ, ((S ^ n).ncard : ℝ) ≤ C * (n + 1 : ℝ) ^ d)
    {a b r : ℝ} (hab : a < b) (hr : 1 < r) :
    ¬ ∃ ρ : G →* Equiv.Perm ℝ,
      (∀ g, (∀ x ∈ Icc a b, ρ g x = x) → g = 1) ∧
      (∀ g, Set.BijOn (ρ g) (Icc a b) (Icc a b)) ∧
      (∀ g, ContDiffRealOn r (ρ g) (Icc a b)) ∧
      (∀ g, ∀ x ∈ Icc a b, 0 < derivWithin (ρ g) (Icc a b) x) := by
  rintro ⟨ρ, hfaith, hbij, hcr, hpos⟩
  exact not_hasIntermediateGrowth_c1Alpha hsub hnotpoly hab (lt_min (sub_pos.mpr hr) zero_lt_one)
    ⟨ρ, hfaith, hbij, fun g ↦ (hcr g).contDiffOn_one, hpos,
      fun g ↦ (hcr g).holderOnWith_derivWithin_min hr hab⟩

/-- **Obstruction to faithful $C^k$ actions ($k \ge 2$) of intermediate-growth groups**. -/
@[megatheorem_corollary]
theorem not_hasIntermediateGrowth_contDiffOn {G : Type*} [Group G] [Group.FG G]
    (hsub : ∀ S : Finset G, S.Nonempty → Tendsto (fun n : ℕ ↦
      (((S : Set G) ^ n).ncard : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1))
    (hnotpoly : ¬ ∀ S : Set G, S.Finite → ∃ C : ℝ, ∃ d : ℕ,
      ∀ n : ℕ, ((S ^ n).ncard : ℝ) ≤ C * (n + 1 : ℝ) ^ d)
    {a b : ℝ} (hab : a < b) {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ ρ : G →* Equiv.Perm ℝ,
      (∀ g, (∀ x ∈ Icc a b, ρ g x = x) → g = 1) ∧
      (∀ g, Set.BijOn (ρ g) (Icc a b) (Icc a b)) ∧
      (∀ g, ContDiffOn ℝ k (ρ g) (Icc a b)) ∧
      (∀ g, ∀ x ∈ Icc a b, 0 < derivWithin (ρ g) (Icc a b) x) := by
  rintro ⟨ρ, hfaith, hbij, hck, hpos⟩
  exact not_hasIntermediateGrowth_cReal hsub hnotpoly hab (by exact_mod_cast (by omega : 1 < k))
    ⟨ρ, hfaith, hbij, fun g ↦ ContDiffRealOn.of_contDiffOn_nat (by omega) hab (hck g), hpos⟩

/-- **Obstruction to faithful `Equiv.Perm (Icc a b)` $C^{1+\alpha}$ actions of intermediate-growth
groups** lifted via `permIccToPermHom`. -/
@[megatheorem_corollary]
theorem not_hasIntermediateGrowth_permIcc_c1Alpha {G : Type*} [Group G] [Group.FG G]
    (hsub : ∀ S : Finset G, S.Nonempty → Tendsto (fun n : ℕ ↦
      (((S : Set G) ^ n).ncard : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1))
    (hnotpoly : ¬ ∀ S : Set G, S.Finite → ∃ C : ℝ, ∃ d : ℕ,
      ∀ n : ℕ, ((S ^ n).ncard : ℝ) ≤ C * (n + 1 : ℝ) ^ d)
    {a b α : ℝ} (hab : a < b) (hα : 0 < α) :
    ¬ ∃ ρ : G →* Equiv.Perm (Icc a b), Function.Injective ρ ∧
      (∀ g, ContDiffOn ℝ 1 (permIccToPermHom a b (ρ g)) (Icc a b)) ∧
      (∀ g, ∀ x ∈ Icc a b, 0 < derivWithin (permIccToPermHom a b (ρ g)) (Icc a b) x) ∧
      (∀ g, ∃ C : ℝ≥0, HolderOnWith C α.toNNReal
        (derivWithin (permIccToPermHom a b (ρ g)) (Icc a b)) (Icc a b)) := by
  rintro ⟨ρ, hinj, hc1, hpos, hhold⟩
  refine not_hasIntermediateGrowth_c1Alpha hsub hnotpoly hab hα
    ⟨(permIccToPermHom a b).comp ρ, fun g hg ↦ ?_,
      fun g ↦ permIccToPermHom_bijOn a b (ρ g), hc1, hpos, hhold⟩
  refine hinj (permIccToPermHom_injective a b ?_)
  rw [map_one, map_one]; exact Equiv.Perm.ext fun x ↦
    if hx : x ∈ Icc a b then hg x hx else permIccToPermHom_apply_of_notMem (ρ g) hx

/-- **Obstruction to faithful `Equiv.Perm (Icc a b)` $C^r$ actions ($r > 1$) of intermediate-growth
groups** lifted via `permIccToPermHom`. -/
@[megatheorem_corollary]
theorem not_hasIntermediateGrowth_permIcc_cReal {G : Type*} [Group G] [Group.FG G]
    (hsub : ∀ S : Finset G, S.Nonempty → Tendsto (fun n : ℕ ↦
      (((S : Set G) ^ n).ncard : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1))
    (hnotpoly : ¬ ∀ S : Set G, S.Finite → ∃ C : ℝ, ∃ d : ℕ,
      ∀ n : ℕ, ((S ^ n).ncard : ℝ) ≤ C * (n + 1 : ℝ) ^ d)
    {a b r : ℝ} (hab : a < b) (hr : 1 < r) :
    ¬ ∃ ρ : G →* Equiv.Perm (Icc a b), Function.Injective ρ ∧
      (∀ g, ContDiffRealOn r (permIccToPermHom a b (ρ g)) (Icc a b)) ∧
      (∀ g, ∀ x ∈ Icc a b, 0 < derivWithin (permIccToPermHom a b (ρ g)) (Icc a b) x) := by
  rintro ⟨ρ, hinj, hcr, hpos⟩
  refine not_hasIntermediateGrowth_cReal hsub hnotpoly hab hr
    ⟨(permIccToPermHom a b).comp ρ, fun g hg ↦ ?_,
      fun g ↦ permIccToPermHom_bijOn a b (ρ g), hcr, hpos⟩
  refine hinj (permIccToPermHom_injective a b ?_)
  rw [map_one, map_one]; exact Equiv.Perm.ext fun x ↦
    if hx : x ∈ Icc a b then hg x hx else permIccToPermHom_apply_of_notMem (ρ g) hx

end PaperLib.Dynamics.IntervalDiffeo
