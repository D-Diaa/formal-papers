/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.NonsmoothMinMax

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Topology.Homotopy.LusternikSchnirelmann.Sphere

/-!
# Counterexamples and Non-Vacuity Witnesses for Nonsmooth Min-Max Theory

This module provides two complementary witnesses for
`TauCeti.szulkin_minmax_infinite_critical_of_eq`
(`PaperLib.Analysis.Variational.NonsmoothMinMax`):

1. **Counterexample to multiplicity without connectedness
   (sharpness of path-connectedness in plateau multiplicity)**: an explicit one-dimensional
   `SzulkinFunctional ℝ` on the disconnected open domain `discDom = ⋃ k : ℕ, (2k, 2k + 1)`
   satisfying every remaining hypothesis of the multiplicity theorem (`j₁ = 2 < 3 = j₂`,
   `c₂ = c₃ = 1 > 0 = inf I`, weak Palais–Smale at every level `c ∈ ℝ`), yet having only
   two critical points `{5 / 2, 9 / 2}` at level `1`.
2. **Positive `[Nontrivial]` non-smooth witness on `ℝ² × ℝ²`**: a genuinely non-smooth
   `SzulkinFunctional` on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` over the
   path-connected domain `{x | x.1 ≠ 0 ∧ x.2 ≠ 0}` satisfying `c₂ = c₃ = 1 > 0 = inf I` and
   weak Palais–Smale at every level, witnessing infinitely many critical points at level `1`
   via `TauCeti.szulkin_minmax_infinite_critical_of_eq_id`.

## Main results

* `Variational.not_szulkin_minmax_infinite_critical_without_isPathConnected`: sharp counterexample
  showing `IsPathConnected F.domPhi` cannot be dropped from
  `TauCeti.szulkin_minmax_infinite_critical_of_eq`.
* `Variational.exists_szulkin_infinite_critical_witness`: positive `[Nontrivial]` non-smooth witness
  attaining infinitely many critical points at a plateau min-max level.
-/

public section

noncomputable section

namespace Variational

open Filter Metric Set TauCeti TopologicalSpace
open scoped Topology ENNReal

private theorem tendsto_coe_ereal_nhds_top {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l atTop) : Tendsto (fun a ↦ (f a : EReal)) l (𝓝 (⊤ : EReal)) := by
  refine nhds_top_basis.tendsto_right_iff.mpr fun a ha ↦ ?_
  by_cases hbot : a = ⊥
  · subst hbot; exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  · have hcoe : (a.toReal : EReal) = a := EReal.coe_toReal ha.ne hbot
    filter_upwards [hf.eventually (eventually_gt_atTop a.toReal)] with x hx
    change a < (f x : EReal)
    rw [← hcoe, EReal.coe_lt_coe_iff]; exact hx

section DisconnectedCounterexample

/-- Base heights `0, 1, 1, 2, 3, ...` on the components `(2k, 2k + 1)` of `discDom`. -/
private def discBase : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | k + 3 => (k : ℝ) + 2

private theorem discBase_nonneg (k : ℕ) : 0 ≤ discBase k := by
  match k with
  | 0 | 1 | 2 => norm_num [discBase]
  | k + 3 => dsimp [discBase]; positivity

private theorem le_discBase_add_one (k : ℕ) : (k : ℝ) ≤ discBase k + 1 := by
  match k with
  | 0 | 1 | 2 => norm_num [discBase]
  | k + 3 => dsimp [discBase]; push_cast; linarith

private theorem one_le_discBase {k : ℕ} (hk : 1 ≤ k) : 1 ≤ discBase k := by
  match k with
  | 0 => omega
  | 1 | 2 => norm_num [discBase]
  | k + 3 => dsimp [discBase]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private theorem discBase_eq_one_iff {k : ℕ} : discBase k = 1 ↔ k = 1 ∨ k = 2 := by
  match k with
  | 0 | 1 | 2 => simp [discBase]
  | k + 3 =>
    dsimp [discBase]
    refine ⟨fun h ↦ by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)],
      fun h ↦ by rcases h with h | h <;> omega⟩

/-- Disconnected union of open unit intervals `⋃ k : ℕ, (2k, 2k + 1)`. -/
private def discDom : Set ℝ := ⋃ k : ℕ, Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)

private theorem isOpen_discDom : IsOpen discDom := isOpen_iUnion fun _ ↦ isOpen_Ioo

private theorem mem_discDom_iff {x : ℝ} :
    x ∈ discDom ↔ ∃ k : ℕ, 2 * (k : ℝ) < x ∧ x < 2 * (k : ℝ) + 1 := by
  simp [discDom]

/-- Component index `⌊x / 2⌋₊` on `discDom`. -/
private def discIdx (x : ℝ) : ℕ := ⌊x / 2⌋₊

private theorem discIdx_eq_of_mem_Ioo {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) : discIdx x = k := by
  refine Nat.floor_eq_iff (by linarith [hx.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) |>.mpr ?_
  constructor <;> linarith [hx.1, hx.2]

private theorem mem_Ioo_discIdx_of_mem_discDom {x : ℝ} (hx : x ∈ discDom) :
    x ∈ Ioo (2 * (discIdx x : ℝ)) (2 * (discIdx x : ℝ) + 1) := by
  obtain ⟨k, h1, h2⟩ := mem_discDom_iff.mp hx
  have hk : discIdx x = k := discIdx_eq_of_mem_Ioo ⟨h1, h2⟩
  simpa [hk] using And.intro h1 h2

/-- Smooth branch formula on component `k`. -/
private def discBranch (k : ℕ) (x : ℝ) : ℝ :=
  discBase k + (1 - (2 * x - 4 * (k : ℝ) - 1) ^ 2)⁻¹ - 1

/-- Potential on `discDom` attaining minimum `discBase k` at `2k + 1/2` and blowing up at
every endpoint `2k, 2k + 1`. -/
private def discPhi (x : ℝ) : ℝ := discBranch (discIdx x) x

private theorem discPhi_eq_discBranch {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) : discPhi x = discBranch k x := by
  simp [discPhi, discIdx_eq_of_mem_Ioo hx]

private theorem discBranch_pos_denom {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) :
    0 < 1 - (2 * x - 4 * (k : ℝ) - 1) ^ 2 := by
  have h1 : 1 - (2 * x - 4 * (k : ℝ) - 1) ^ 2 =
      4 * (x - 2 * (k : ℝ)) * (2 * (k : ℝ) + 1 - x) := by ring
  rw [h1]
  exact mul_pos (mul_pos four_pos (sub_pos.mpr hx.1)) (sub_pos.mpr hx.2)

private theorem discBranch_ge {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) : discBase k ≤ discBranch k x := by
  have hpos := discBranch_pos_denom hx
  have hle : 1 - (2 * x - 4 * (k : ℝ) - 1) ^ 2 ≤ 1 := by
    linarith [sq_nonneg (2 * x - 4 * (k : ℝ) - 1)]
  have hinv : 1 ≤ (1 - (2 * x - 4 * (k : ℝ) - 1) ^ 2)⁻¹ := (one_le_inv₀ hpos).mpr hle
  dsimp [discBranch]; linarith

private theorem discPhi_ge_discBase {x : ℝ} (hx : x ∈ discDom) :
    discBase (discIdx x) ≤ discPhi x :=
  discBranch_ge (mem_Ioo_discIdx_of_mem_discDom hx)

private theorem discPhi_nonneg {x : ℝ} (hx : x ∈ discDom) : 0 ≤ discPhi x :=
  (discBase_nonneg (discIdx x)).trans (discPhi_ge_discBase hx)

private theorem discPhi_half (k : ℕ) : discPhi (2 * (k : ℝ) + 1 / 2) = discBase k := by
  have hx : (2 * (k : ℝ) + 1 / 2) ∈ Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1) :=
    ⟨by linarith, by linarith⟩
  rw [discPhi_eq_discBranch hx]
  have h0 : 2 * (2 * (k : ℝ) + 1 / 2) - 4 * (k : ℝ) - 1 = 0 := by ring
  dsimp [discBranch]; rw [h0]; norm_num

private theorem discPhi_half_mem_discDom (k : ℕ) : (2 * (k : ℝ) + 1 / 2) ∈ discDom :=
  mem_discDom_iff.mpr ⟨k, by linarith, by linarith⟩

private theorem hasDerivAt_discBranch {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) :
    HasDerivAt (discBranch k)
      (8 * (x - (2 * (k : ℝ) + 1 / 2)) / (1 - (2 * x - 4 * (k : ℝ) - 1) ^ 2) ^ 2) x := by
  have hne : 1 - (2 * x - 4 * (k : ℝ) - 1) ^ 2 ≠ 0 := (discBranch_pos_denom hx).ne'
  have hu : HasDerivAt (fun y : ℝ ↦ 2 * y - 4 * (k : ℝ) - 1) 2 x := by
    simpa using HasDerivAt.sub_const 1
      (HasDerivAt.sub_const (4 * (k : ℝ)) (HasDerivAt.const_mul 2 (hasDerivAt_id x)))
  have hv : HasDerivAt (fun y : ℝ ↦ 1 - (2 * y - 4 * (k : ℝ) - 1) ^ 2)
      (-(2 * (2 * x - 4 * (k : ℝ) - 1) * 2)) x := by
    simpa using HasDerivAt.const_sub 1 (HasDerivAt.pow hu 2)
  have hinv := HasDerivAt.inv hv hne
  have hfull := HasDerivAt.sub_const 1 (HasDerivAt.add (hasDerivAt_const x (discBase k)) hinv)
  change HasDerivAt (discBranch k) _ x at hfull
  refine hfull.congr_deriv ?_
  ring

private theorem contDiffAt_discBranch {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) :
    ContDiffAt ℝ 1 (discBranch k) x := by
  have hne : 1 - (2 * x - 4 * (k : ℝ) - 1) ^ 2 ≠ 0 := (discBranch_pos_denom hx).ne'
  have h1 : ContDiffAt ℝ 1 (fun y : ℝ ↦ 2 * y - 4 * (k : ℝ) - 1) x := by fun_prop
  have h2 : ContDiffAt ℝ 1 (fun y : ℝ ↦ 1 - (2 * y - 4 * (k : ℝ) - 1) ^ 2) x :=
    contDiffAt_const.sub (h1.pow 2)
  exact (contDiffAt_const.add (h2.inv hne)).sub contDiffAt_const

private theorem eventuallyEq_discBranch_discPhi {k : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) :
    discBranch k =ᶠ[𝓝 x] discPhi :=
  Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hy ↦ (discPhi_eq_discBranch hy).symm

private theorem hasDerivAt_discPhi {x : ℝ} (hx : x ∈ discDom) :
    HasDerivAt discPhi
      (8 * (x - (2 * (discIdx x : ℝ) + 1 / 2)) /
        (1 - (2 * x - 4 * (discIdx x : ℝ) - 1) ^ 2) ^ 2) x :=
  (hasDerivAt_discBranch (mem_Ioo_discIdx_of_mem_discDom hx)).congr_of_eventuallyEq
    (eventuallyEq_discBranch_discPhi (mem_Ioo_discIdx_of_mem_discDom hx)).symm

private theorem contDiffAt_discPhi {x : ℝ} (hx : x ∈ discDom) : ContDiffAt ℝ 1 discPhi x :=
  (contDiffAt_discBranch (mem_Ioo_discIdx_of_mem_discDom hx)).congr_of_eventuallyEq
    (eventuallyEq_discBranch_discPhi (mem_Ioo_discIdx_of_mem_discDom hx)).symm

private theorem continuousOn_deriv_discPhi : ContinuousOn (deriv discPhi) discDom := by
  intro x hx
  have hxI := mem_Ioo_discIdx_of_mem_discDom hx
  have hne : 1 - (2 * x - 4 * (discIdx x : ℝ) - 1) ^ 2 ≠ 0 := (discBranch_pos_denom hxI).ne'
  have hderiv_eq : deriv discPhi =ᶠ[𝓝 x]
      fun y : ℝ ↦ 8 * (y - (2 * (discIdx x : ℝ) + 1 / 2)) /
        (1 - (2 * y - 4 * (discIdx x : ℝ) - 1) ^ 2) ^ 2 := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxI) fun y hy ↦ ?_
    have hy_dom : y ∈ discDom := mem_discDom_iff.mpr ⟨discIdx x, hy.1, hy.2⟩
    have hy_eq := (hasDerivAt_discPhi hy_dom).deriv
    rw [hy_eq, discIdx_eq_of_mem_Ioo hy]
  have hcont : ContinuousAt
      (fun y : ℝ ↦ 8 * (y - (2 * (discIdx x : ℝ) + 1 / 2)) /
        (1 - (2 * y - 4 * (discIdx x : ℝ) - 1) ^ 2) ^ 2) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 hne)
  exact (hcont.congr_of_eventuallyEq hderiv_eq).continuousWithinAt

private theorem locallyLipschitzOn_discPhi : LocallyLipschitzOn discDom discPhi := fun x hx ↦ by
  obtain ⟨K, t, ht, hlip⟩ := (contDiffAt_discPhi hx).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩

private theorem zero_mem_frontier_discDom : (0 : ℝ) ∈ frontier discDom := by
  refine ⟨mem_closure_iff_nhds.mpr fun s hs ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨min (r / 2) (1 / 2), hball ?_, mem_discDom_iff.mpr ⟨0, ?_, ?_⟩⟩
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_pos (lt_min (by positivity) (by norm_num))]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    · simp only [Nat.cast_zero, mul_zero]; positivity
    · simp only [Nat.cast_zero, mul_zero, zero_add]
      exact (min_le_right _ _).trans_lt (by norm_num)
  · rw [isOpen_discDom.interior_eq] at h0
    obtain ⟨k, h1, _⟩ := mem_discDom_iff.mp h0; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private theorem denom_le_four_infDist_discDom {x : ℝ} (hx : x ∈ discDom) :
    1 - (2 * x - 4 * (discIdx x : ℝ) - 1) ^ 2 ≤ 4 * Metric.infDist x (frontier discDom) := by
  have hxI := mem_Ioo_discIdx_of_mem_discDom hx
  have hfac : 1 - (2 * x - 4 * (discIdx x : ℝ) - 1) ^ 2 =
      4 * (x - 2 * (discIdx x : ℝ)) * (2 * (discIdx x : ℝ) + 1 - x) := by ring
  have hle_min : min (x - 2 * (discIdx x : ℝ)) (2 * (discIdx x : ℝ) + 1 - x) ≤
      Metric.infDist x (frontier discDom) := by
    refine (Metric.le_infDist ⟨0, zero_mem_frontier_discDom⟩).mpr fun z hz ↦ ?_
    have hz_not_I : z ∉ Ioo (2 * (discIdx x : ℝ)) (2 * (discIdx x : ℝ) + 1) := fun h ↦
      (isOpen_discDom.frontier_eq ▸ hz).2 (mem_discDom_iff.mpr ⟨discIdx x, h.1, h.2⟩)
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz_not_I; rw [Real.dist_eq]
    rcases hz_not_I with hz1 | hz2
    · exact (min_le_left _ _).trans (by linarith [le_abs_self (x - z)])
    · exact (min_le_right _ _).trans (by linarith [neg_le_abs (x - z)])
  have hprod_le : (x - 2 * (discIdx x : ℝ)) * (2 * (discIdx x : ℝ) + 1 - x) ≤
      min (x - 2 * (discIdx x : ℝ)) (2 * (discIdx x : ℝ) + 1 - x) := by
    rcases le_total (x - 2 * (discIdx x : ℝ)) (2 * (discIdx x : ℝ) + 1 - x) with h | h
    · rw [min_eq_left h]; exact mul_le_of_le_one_right (sub_pos.mpr hxI.1).le (by linarith [hxI.1])
    · rw [min_eq_right h]; exact mul_le_of_le_one_left (sub_pos.mpr hxI.2).le (by linarith [hxI.2])
  linarith

/-- Explicit disconnected 1D `SzulkinFunctional ℝ` with `psi = 0` and `phiFun = discPhi`. -/
private def discFunc : SzulkinFunctional ℝ where
  psi := 0
  phiFun := discPhi
  domPhi := discDom
  isOpen_domPhi := isOpen_discDom
  nonempty_dom := ⟨1 / 2, by simp, by simpa using discPhi_half_mem_discDom 0⟩
  psi_ne_bot := fun _ ↦ EReal.zero_ne_bot
  convex_epigraph_psi := fun ⟨_, y₁⟩ hy₁ ⟨_, y₂⟩ hy₂ a b ha hb _ ↦ by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hy₁ hy₂ ⊢
    change 0 ≤ a * y₁ + b * y₂; positivity
  lowerSemicontinuous_psi := lowerSemicontinuous_const
  continuousOn_psi_of_isCompact := fun _ _ _ ↦ continuousOn_const
  locallyLipschitzOn_phiFun := locallyLipschitzOn_discPhi
  tendsto_boundary := fun x hx hinf ↦ by
    have hinf_real :
        Tendsto (fun n ↦ Metric.infDist (x n) (frontier discDom)) atTop (𝓝 0) := by
      simpa [Metric.infDist, Function.comp_def] using
        (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hinf
    have hphi_top : Tendsto (fun n ↦ discPhi (x n)) atTop atTop := by
      refine tendsto_atTop.mpr fun B ↦ ?_
      let M : ℝ := max B 1
      have hδ : 0 < (4 * (M + 1))⁻¹ := by positivity
      filter_upwards [eventually_atTop.mpr
        (Metric.tendsto_atTop.mp hinf_real (4 * (M + 1))⁻¹ hδ)] with n hn
      have hxn : x n ∈ discDom := (hx n).2
      have hpos : 0 < 1 - (2 * x n - 4 * (discIdx (x n) : ℝ) - 1) ^ 2 :=
        discBranch_pos_denom (mem_Ioo_discIdx_of_mem_discDom hxn)
      have hden_le : 1 - (2 * x n - 4 * (discIdx (x n) : ℝ) - 1) ^ 2 < (M + 1)⁻¹ := by
        have h1 := denom_le_four_infDist_discDom hxn
        have h2 : Metric.infDist (x n) (frontier discDom) < (4 * (M + 1))⁻¹ := by
          simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hn
        have h3 : 4 * Metric.infDist (x n) (frontier discDom) < 4 * (4 * (M + 1))⁻¹ := by gcongr
        have h4 : 4 * (4 * (M + 1))⁻¹ = (M + 1)⁻¹ := by field_simp
        linarith
      have hinv_gt : M + 1 < (1 - (2 * x n - 4 * (discIdx (x n) : ℝ) - 1) ^ 2)⁻¹ :=
        (lt_inv_comm₀ (by positivity) hpos).mpr hden_le
      have hbase := discBase_nonneg (discIdx (x n))
      dsimp [discPhi, discBranch]; linarith [le_max_left B 1]
    refine (tendsto_coe_ereal_nhds_top hphi_top).congr fun n ↦ ?_
    rw [Pi.zero_apply, zero_add]

private theorem discFunc_action_eq_coe {x : ℝ} (hx : x ∈ discDom) :
    discFunc.action x = (discPhi x : EReal) := by
  change discFunc.psi x + discFunc.phi x = _
  rw [SzulkinFunctional.phi_of_mem (F := discFunc) hx]
  simp [discFunc]

private theorem discFunc_inf_action : sInf (range discFunc.action) = 0 := by
  refine le_antisymm ?_ (le_sInf ?_)
  · refine sInf_le ⟨1 / 2, ?_⟩
    have h0 : (1 / 2 : ℝ) ∈ discDom := by
      have h := discPhi_half_mem_discDom 0; norm_num at h; exact h
    have hhalf : discPhi (1 / 2) = 0 := by
      have h := discPhi_half 0; norm_num [discBase] at h; exact h
    rw [discFunc_action_eq_coe h0, hhalf, EReal.coe_zero]
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ discDom
    · rw [discFunc_action_eq_coe hx, EReal.coe_nonneg]; exact discPhi_nonneg hx
    · rw [SzulkinFunctional.action_of_notMem (F := discFunc) hx]; exact le_top

private theorem isSzulkinCriticalPoint_discFunc_iff {x : ℝ} :
    IsSzulkinCriticalPoint discFunc x ↔ x ∈ discDom ∧ deriv discPhi x = 0 := by
  refine ⟨fun hcrit ↦ ⟨hcrit.1.2, ?_⟩, fun ⟨hx, hder⟩ ↦ ?_⟩
  · have hreal := (isSzulkinCriticalPoint_iff_real.mp hcrit).2
    have hcd : ContDiffAt ℝ 1 discPhi x := contDiffAt_discPhi hcrit.1.2
    have h1 := hreal (x + 1) (by simp [discFunc, SzulkinFunctional.domPsi_def])
    have h2 := hreal (x - 1) (by simp [discFunc, SzulkinFunctional.domPsi_def])
    dsimp [discFunc] at h1 h2
    rw [clarkeDirDeriv_eq_fderiv_of_contDiffAt hcd, fderiv_eq_smul_deriv] at h1 h2
    simp only [add_sub_cancel_left, smul_eq_mul, add_zero, sub_sub_cancel_left] at h1 h2
    linarith
  · refine isSzulkinCriticalPoint_iff_real.mpr
      ⟨⟨by simp [discFunc, SzulkinFunctional.domPsi_def], hx⟩, fun ξ _ ↦ ?_⟩
    have hcd : ContDiffAt ℝ 1 discPhi x := contDiffAt_discPhi hx
    dsimp [discFunc]
    rw [clarkeDirDeriv_eq_fderiv_of_contDiffAt hcd, fderiv_eq_smul_deriv]
    simp [hder]

private theorem crit_discFunc_level_one :
    {x : ℝ | IsSzulkinCriticalPoint discFunc x ∧ discFunc.action x = (1 : EReal)} =
      {5 / 2, 9 / 2} := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hcrit, hact⟩
    rw [isSzulkinCriticalPoint_discFunc_iff] at hcrit
    have hxI := mem_Ioo_discIdx_of_mem_discDom hcrit.1
    have hder := (hasDerivAt_discPhi hcrit.1).deriv
    rw [hcrit.2] at hder
    have hne : (1 - (2 * x - 4 * (discIdx x : ℝ) - 1) ^ 2) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (discBranch_pos_denom hxI).ne'
    have hx_half : x = 2 * (discIdx x : ℝ) + 1 / 2 := by
      have hmul : 8 * (x - (2 * (discIdx x : ℝ) + 1 / 2)) = 0 :=
        (div_eq_zero_iff.mp hder.symm).resolve_right hne
      linarith
    rw [discFunc_action_eq_coe hcrit.1, hx_half, discPhi_half, EReal.coe_eq_one] at hact
    rcases discBase_eq_one_iff.mp hact with h1 | h2
    · left; rw [hx_half, h1]; norm_num
    · right; rw [hx_half, h2]; norm_num
  · have hpt : ∀ k : ℕ, k = 1 ∨ k = 2 →
        IsSzulkinCriticalPoint discFunc (2 * (k : ℝ) + 1 / 2) ∧
          discFunc.action (2 * (k : ℝ) + 1 / 2) = (1 : EReal) := fun k hk ↦ by
      have hmem := discPhi_half_mem_discDom k
      refine ⟨isSzulkinCriticalPoint_discFunc_iff.mpr ⟨hmem, ?_⟩, ?_⟩
      · have hidx : discIdx (2 * (k : ℝ) + 1 / 2) = k :=
          discIdx_eq_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [(hasDerivAt_discPhi hmem).deriv, hidx]; simp
      · rw [discFunc_action_eq_coe hmem, discPhi_half k, ← EReal.coe_one, EReal.coe_eq_coe_iff]
        exact discBase_eq_one_iff.mpr hk
    rintro (rfl | rfl)
    · convert hpt 1 (Or.inl rfl) using 2 <;> norm_num
    · convert hpt 2 (Or.inr rfl) using 2 <;> norm_num

private theorem weakPS_discFunc (c : ℝ) :
    IsWeakPalaisSmaleAt discFunc (ContinuousLinearMap.id ℝ ℝ) c := by
  intro x hPS
  obtain ⟨hact_tend, ε, _, hε_tend, hps_ineq⟩ := hPS
  let R : ℝ := 2 * (⌈c + 2⌉₊ + 1 : ℕ)
  have hlt_top : Iio ((c + 1 : ℝ) : EReal) ∈ 𝓝 (c : EReal) :=
    Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hact_tend.eventually hlt_top)
  have hx_mem : ∀ n ≥ N, x n ∈ Icc (0 : ℝ) R := fun n hn ↦ by
    have hn_act : discFunc.action (x n) < ((c + 1 : ℝ) : EReal) := hN n hn
    have hdom : x n ∈ discDom := (hps_ineq n).1.2
    rw [discFunc_action_eq_coe hdom, EReal.coe_lt_coe_iff] at hn_act
    have hxI := mem_Ioo_discIdx_of_mem_discDom hdom
    have hk_le : (discIdx (x n) : ℝ) ≤ c + 2 :=
      (le_discBase_add_one (discIdx (x n))).trans (by linarith [discPhi_ge_discBase hdom])
    have hk_ceil : discIdx (x n) ≤ ⌈c + 2⌉₊ :=
      Nat.cast_le.mp (hk_le.trans (Nat.le_ceil _))
    refine ⟨by linarith [(Nat.cast_nonneg (discIdx (x n)) : (0 : ℝ) ≤ discIdx (x n)), hxI.1],
      ?_⟩
    have hR : (discIdx (x n) : ℝ) ≤ (⌈c + 2⌉₊ : ℝ) := by exact_mod_cast hk_ceil
    dsimp [R]; push_cast; linarith [hxI.2]
  obtain ⟨xstar, _, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_Icc.tendsto_subseq fun k ↦ hx_mem (N + k) (Nat.le_add_right N k)
  let ψ : ℕ → ℕ := fun k ↦ N + φ k
  have hψ_mono : StrictMono ψ := fun _ _ h ↦ Nat.add_lt_add_left (hφ_mono h) N
  have hψ_tend : Tendsto (fun k ↦ x (ψ k)) atTop (𝓝 xstar) := hφ_tend
  have hxstar_sub : discFunc.action xstar ≤ ((c + 1 : ℝ) : EReal) :=
    (discFunc.isClosed_sublevel_action ((c + 1 : ℝ) : EReal)).isSeqClosed
      (fun k ↦ (hN (ψ k) (Nat.le_add_right N _)).le) hψ_tend
  have hxstar_dom : xstar ∈ discDom := (discFunc.mem_domAction_of_action_le hxstar_sub).2
  have hact_star : discFunc.action xstar = (c : EReal) := by
    have hcont : ContinuousAt discPhi xstar := (contDiffAt_discPhi hxstar_dom).continuousAt
    have hcoe_tend : Tendsto (fun k ↦ discFunc.action (x (ψ k))) atTop
        (𝓝 (discFunc.action xstar)) := by
      have hcomp : Tendsto (fun k ↦ (discPhi (x (ψ k)) : EReal)) atTop
          (𝓝 (discPhi xstar : EReal)) := by
        simpa [Function.comp_def] using
          (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
            (hcont.tendsto.comp hψ_tend)
      rw [discFunc_action_eq_coe hxstar_dom]
      exact hcomp.congr fun k ↦ (discFunc_action_eq_coe (hps_ineq (ψ k)).1.2).symm
    exact tendsto_nhds_unique hcoe_tend (hact_tend.comp hψ_mono.tendsto_atTop)
  refine ⟨xstar, isSzulkinCriticalPoint_discFunc_iff.mpr ⟨hxstar_dom, ?_⟩, hact_star, ψ,
    hψ_mono, by simpa using hψ_tend⟩
  have hzero : ∀ ξ : ℝ, 0 ≤ deriv discPhi xstar * (ξ - xstar) := fun ξ ↦ by
    have hineq : ∀ k : ℕ, 0 ≤ deriv discPhi (x (ψ k)) * (ξ - x (ψ k)) +
        ε (ψ k) * ‖ξ - x (ψ k)‖ := fun k ↦ by
      have h1 := (hps_ineq (ψ k)).2 ξ
      have hcd := contDiffAt_discPhi (hps_ineq (ψ k)).1.2
      simp only [discFunc, Pi.zero_apply] at h1
      rw [clarkeDirDeriv_eq_fderiv_of_contDiffAt hcd, fderiv_eq_smul_deriv, smul_eq_mul,
        add_zero, ← EReal.coe_add, EReal.coe_nonneg] at h1
      rw [mul_comm] at h1
      exact h1
    have hder_tend :
        Tendsto (fun k ↦ deriv discPhi (x (ψ k))) atTop (𝓝 (deriv discPhi xstar)) :=
      (continuousOn_deriv_discPhi xstar hxstar_dom).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψ_tend
          (Eventually.of_forall fun k ↦ (hps_ineq (ψ k)).1.2))
    have hrhs_tend : Tendsto (fun k ↦ deriv discPhi (x (ψ k)) * (ξ - x (ψ k)) +
        ε (ψ k) * ‖ξ - x (ψ k)‖) atTop
        (𝓝 (deriv discPhi xstar * (ξ - xstar) + 0 * ‖ξ - xstar‖)) :=
      (hder_tend.mul (tendsto_const_nhds.sub hψ_tend)).add
        ((hε_tend.comp hψ_mono.tendsto_atTop).mul (tendsto_const_nhds.sub hψ_tend).norm)
    rw [zero_mul, add_zero] at hrhs_tend
    exact ge_of_tendsto hrhs_tend (Eventually.of_forall hineq)
  linarith [hzero (xstar + 1), hzero (xstar - 1)]

private theorem discFunc_minMaxLevel_two_and_three :
    discFunc.minMaxLevel 2 = (1 : EReal) ∧ discFunc.minMaxLevel 3 = (1 : EReal) := by
  have hle3 : discFunc.minMaxLevel 3 ≤ (1 : EReal) := by
    let P3 : Set ℝ := {1 / 2, 5 / 2, 9 / 2}
    have hP3_sub : P3 ⊆ discDom := fun x hx ↦ by
      rcases hx with rfl | rfl | rfl <;>
        [have h := discPhi_half_mem_discDom 0; have h := discPhi_half_mem_discDom 1;
         have h := discPhi_half_mem_discDom 2] <;> [norm_num at h; norm_num at h; norm_num at h] <;>
        exact h
    let C : Fin 4 → Set discDom := ![
      {d : discDom | (d : ℝ) < 1}, {d : discDom | 2 < (d : ℝ) ∧ (d : ℝ) < 3},
      {d : discDom | 4 < (d : ℝ) ∧ (d : ℝ) < 5}, {d : discDom | 6 < (d : ℝ)}]
    have hC_open : ∀ i : Fin 4, IsOpen (C i) := fun i ↦ by
      fin_cases i <;>
        first | exact isOpen_Iio.preimage continuous_subtype_val |
          exact isOpen_Ioi.preimage continuous_subtype_val |
          exact (isOpen_Ioi.inter isOpen_Iio).preimage continuous_subtype_val
    have hC_cov : univ ⊆ ⋃ i : Fin 4, C i := fun d _ ↦ by
      obtain ⟨k, h1, h2⟩ := mem_discDom_iff.mp d.2
      rcases k with _ | _ | _ | k
      · refine mem_iUnion.mpr ⟨0, ?_⟩; change (d : ℝ) < 1; push_cast at h2; linarith
      · refine mem_iUnion.mpr ⟨1, ?_⟩; change 2 < (d : ℝ) ∧ (d : ℝ) < 3
        push_cast at h1 h2; constructor <;> linarith
      · refine mem_iUnion.mpr ⟨2, ?_⟩; change 4 < (d : ℝ) ∧ (d : ℝ) < 5
        push_cast at h1 h2; constructor <;> linarith
      · refine mem_iUnion.mpr ⟨3, ?_⟩; change 6 < (d : ℝ)
        push_cast at h1; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hC_disj : Pairwise fun i j : Fin 4 ↦ Disjoint (C i) (C j) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij |
          (refine disjoint_left.mpr fun d hdi hdj ↦ ?_;
           dsimp only [C] at hdi hdj; simp at hdi hdj; linarith)
    have hC_clopen : ∀ i : Fin 4, IsClopen (C i) := fun i ↦ by
      refine ⟨?_, hC_open i⟩
      have hcomp : (C i)ᶜ = ⋃ j ∈ Finset.univ.erase i, C j := by
        ext d
        simp only [mem_compl_iff, mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨fun hdi ↦ ?_,
          fun ⟨j, hji, hdj⟩ hdi ↦ (disjoint_left.mp (hC_disj hji)) hdj hdi⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp (hC_cov (mem_univ d))
        exact ⟨j, fun hji ↦ hdi (hji ▸ hj), hj⟩
      rw [← isOpen_compl_iff, hcomp]; exact isOpen_biUnion fun j _ ↦ hC_open j
    have hcat3 : (3 : ℕ∞) ≤ lsCategoryCount discDom (Subtype.val ⁻¹' P3) := by
      rw [lsCategoryCount_eq_sum_inter hC_clopen hC_disj fun _ _ ↦ hC_cov (mem_univ _)]
      have hpos : ∀ (i : Fin 4) (x : ℝ), x ∈ P3 → (hx : x ∈ discDom) →
          (⟨x, hx⟩ : discDom) ∈ C i →
          1 ≤ lsCategoryCount discDom (Subtype.val ⁻¹' P3 ∩ C i) := fun i x hxP hx hC ↦
        Order.one_le_iff_pos.mpr (lsCategoryCount_pos.mpr ⟨⟨x, hx⟩, hxP, hC⟩)
      have hp0 := hpos 0 (1 / 2) (by simp [P3]) (hP3_sub (by simp [P3]))
        (by change (1 / 2 : ℝ) < 1; norm_num)
      have hp1 := hpos 1 (5 / 2) (by simp [P3]) (hP3_sub (by simp [P3]))
        (by change 2 < (5 / 2 : ℝ) ∧ (5 / 2 : ℝ) < 3; norm_num)
      have hp2 := hpos 2 (9 / 2) (by simp [P3]) (hP3_sub (by simp [P3]))
        (by change 4 < (9 / 2 : ℝ) ∧ (9 / 2 : ℝ) < 5; norm_num)
      rw [Fin.sum_univ_four]
      calc (3 : ℕ∞) = 1 + 1 + 1 + 0 := by norm_num
        _ ≤ _ := add_le_add (add_le_add (add_le_add hp0 hp1) hp2) bot_le
    have hP3_comp : IsCompact P3 :=
      (Finset.finite_toSet {1 / 2, 5 / 2, 9 / 2}).isCompact.of_isClosed_subset
        (isClosed_singleton.union (isClosed_singleton.union isClosed_singleton)) (by simp [P3])
    have hP3_mem : P3 ∈ lsCompactFamily discDom 3 :=
      (mem_lsCompactFamily_iff_lsCategoryCount isOpen_discDom).mpr ⟨hP3_comp, hP3_sub, hcat3⟩
    refine (discFunc.minMaxLevel_le_sSup hP3_mem).trans (sSup_le ?_)
    rintro _ ⟨x, rfl | rfl | rfl, rfl⟩
    · rw [discFunc_action_eq_coe (hP3_sub (by simp [P3])),
        (by norm_num : (1 / 2 : ℝ) = 2 * ((0 : ℕ) : ℝ) + 1 / 2), discPhi_half 0]; simp [discBase]
    · rw [discFunc_action_eq_coe (hP3_sub (by simp [P3])),
        (by norm_num : (5 / 2 : ℝ) = 2 * ((1 : ℕ) : ℝ) + 1 / 2), discPhi_half 1]; simp [discBase]
    · rw [discFunc_action_eq_coe (hP3_sub (by simp [P3])),
        (by norm_num : (9 / 2 : ℝ) = 2 * ((2 : ℕ) : ℝ) + 1 / 2), discPhi_half 2]; simp [discBase]
  have hge2 : (1 : EReal) ≤ discFunc.minMaxLevel 2 := by
    refine discFunc.le_minMaxLevel fun A hA ↦ ?_
    have hnot_sub : ¬ A ⊆ Ioo (0 : ℝ) 1 := fun hsub ↦ by
      have hI01 : Ioo (0 : ℝ) 1 ⊆ discDom :=
        fun x hx ↦ mem_discDom_iff.mpr ⟨0, by simpa using hx⟩
      have hcl : IsClosed ((Subtype.val : discDom → ℝ) ⁻¹' Ioo (0 : ℝ) 1) := by
        have heq : (Subtype.val : discDom → ℝ) ⁻¹' Ioo (0 : ℝ) 1 =
            (Subtype.val : discDom → ℝ) ⁻¹' Iic 1 := by
          ext d
          refine ⟨fun hd ↦ hd.2.le, fun hd ↦ ?_⟩
          have hd1 : (d : ℝ) ≤ 1 := hd
          obtain ⟨k, hk1, hk2⟩ := mem_discDom_iff.mp d.2
          rcases k with _ | k
          · exact ⟨by simpa using hk1, by simpa using hk2⟩
          · exfalso; push_cast at hk1; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), hd1]
        rw [heq]; exact isClosed_Iic.preimage continuous_subtype_val
      have hle1 : closedLsCategoryCount discDom (Subtype.val ⁻¹' A) ≤ 1 :=
        closedLsCategoryCount_subtype_le_one_of_convex hI01 hcl (convex_Ioo 0 1)
          (preimage_mono hsub)
      have h2le := hA.2.2.trans hle1; norm_num at h2le
    obtain ⟨x, hxA, hx_not⟩ := not_subset.mp hnot_sub
    have hx_dom : x ∈ discDom := hA.2.1 hxA
    have hk_ge : 1 ≤ discIdx x := by
      by_contra hlt
      have hk0 : discIdx x = 0 := by omega
      have hxI := mem_Ioo_discIdx_of_mem_discDom hx_dom
      rw [hk0] at hxI; exact hx_not (by simpa using hxI)
    have hact_ge : (1 : EReal) ≤ discFunc.action x := by
      rw [discFunc_action_eq_coe hx_dom, ← EReal.coe_one, EReal.coe_le_coe_iff]
      exact (one_le_discBase hk_ge).trans (discPhi_ge_discBase hx_dom)
    exact hact_ge.trans (le_sSup (mem_image_of_mem _ hxA))
  have hle2 : discFunc.minMaxLevel 2 ≤ discFunc.minMaxLevel 3 :=
    discFunc.minMaxLevel_mono (by norm_num)
  exact ⟨le_antisymm (hle2.trans hle3) hge2, le_antisymm hle3 (hge2.trans hle2)⟩

/-- **Sharpness counterexample for plateau multiplicity without path-connectedness**:
without `IsPathConnected F.domPhi`, the nonsmooth multiplicity theorem
`TauCeti.szulkin_minmax_infinite_critical_of_eq` is false. On `X = Y = ℝ` with `ι = id`,
`discFunc` satisfies `minMaxLevel 2 = minMaxLevel 3 = 1 > 0 = inf I` and weak Palais–Smale at
every real level, yet its critical set at level `1` is the finite two-point set `{5 / 2, 9 / 2}`. -/
theorem not_szulkin_minmax_infinite_critical_without_isPathConnected :
    ∃ (F : SzulkinFunctional ℝ) (j₁ j₂ : ℕ),
      j₁ < j₂ ∧
      F.minMaxLevel j₂ < ⊤ ∧
      sInf (range F.action) < F.minMaxLevel j₁ ∧
      F.minMaxLevel j₁ = F.minMaxLevel j₂ ∧
      (∀ c : ℝ, sInf (range F.action) < (c : EReal) →
        IsWeakPalaisSmaleAt F (ContinuousLinearMap.id ℝ ℝ) c) ∧
      ¬ ({x : ℝ | IsSzulkinCriticalPoint F x ∧ F.action x = F.minMaxLevel j₁}).Infinite := by
  refine ⟨discFunc, 2, 3, Nat.lt_succ_self 2, ?_, ?_, ?_, fun c _ ↦ weakPS_discFunc c, ?_⟩
  · rw [discFunc_minMaxLevel_two_and_three.2]; exact EReal.coe_lt_top 1
  · rw [discFunc_inf_action, discFunc_minMaxLevel_two_and_three.1]; exact EReal.coe_pos.mpr one_pos
  · rw [discFunc_minMaxLevel_two_and_three.1, discFunc_minMaxLevel_two_and_three.2]
  · rw [discFunc_minMaxLevel_two_and_three.1, crit_discFunc_level_one, Set.not_infinite]
    exact (Set.finite_singleton (9 / 2)).insert (5 / 2)

end DisconnectedCounterexample

section TorusPositiveWitness

/-- Product `ℝ² × ℝ²` carrying a nontrivial non-smooth `SzulkinFunctional` with
critical torus. -/
private abbrev TorusSpace : Type := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)

/-- Unit circle in `ℝ²` used for the torus witness. -/
private abbrev torusCircle : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Path-connected open domain `{x | x.1 ≠ 0 ∧ x.2 ≠ 0}` in `ℝ² × ℝ²`. -/
private def torusDom : Set TorusSpace := {x : TorusSpace | x.1 ≠ 0 ∧ x.2 ≠ 0}

private theorem isOpen_torusDom : IsOpen torusDom := isOpen_ne.prod isOpen_ne

private theorem isPathConnected_torusDom : IsPathConnected torusDom := by
  have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    rw [← Module.finrank_eq_rank, hfin]; norm_num
  have hcomp :=
    isPathConnected_compl_singleton_of_one_lt_rank hrank (0 : EuclideanSpace ℝ (Fin 2))
  have heq : torusDom = ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ ({0}ᶜ : Set _) := rfl
  rw [heq]; exact hcomp.prod hcomp

/-- Base unit point `((1, 0), (1, 0))` in `torusDom`. -/
private def torusP0 : TorusSpace :=
  (WithLp.toLp 2 (Pi.single 0 (1 : ℝ)), WithLp.toLp 2 (Pi.single 0 (1 : ℝ)))

private theorem norm_torusP0_fst : ‖torusP0.1‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [torusP0]

private theorem norm_torusP0_snd : ‖torusP0.2‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [torusP0]

private theorem torusP0_mem_torusDom : torusP0 ∈ torusDom :=
  ⟨fun h ↦ by simpa [h] using norm_torusP0_fst, fun h ↦ by simpa [h] using norm_torusP0_snd⟩

/-- Genuinely non-smooth potential on `torusDom` vanishing at `torusP0` and attaining plateau `1`
along `S¹ × S¹`. -/
private def torusPhi (x : TorusSpace) : ℝ :=
  (‖x.1‖ - ‖x.1‖⁻¹) ^ 2 + (‖x.2‖ - ‖x.2‖⁻¹) ^ 2 +
    (1 - max 0 (1 - 2 * dist x torusP0))

private theorem torusPhi_nonneg (x : TorusSpace) : 0 ≤ torusPhi x := by
  have hmax : max (0 : ℝ) (1 - 2 * dist x torusP0) ≤ 1 :=
    max_le zero_le_one (by linarith [dist_nonneg (x := x) (y := torusP0)])
  have h1 : 0 ≤ 1 - max 0 (1 - 2 * dist x torusP0) := by linarith
  dsimp [torusPhi]; positivity

private theorem torusPhi_p0 : torusPhi torusP0 = 0 := by
  simp [torusPhi, norm_torusP0_fst, norm_torusP0_snd]

private theorem locallyLipschitzOn_torusPhi : LocallyLipschitzOn torusDom torusPhi := by
  have hsmooth : LocallyLipschitzOn torusDom
      (fun x : TorusSpace ↦
        (‖x.1‖ - ‖x.1‖⁻¹) ^ 2 + (‖x.2‖ - ‖x.2‖⁻¹) ^ 2) :=
    fun x hx ↦ by
      have hcd1 : ContDiffAt ℝ 1
          (fun v : EuclideanSpace ℝ (Fin 2) ↦ (‖v‖ - ‖v‖⁻¹) ^ 2) x.1 :=
        ((contDiffAt_norm ℝ hx.1).sub
          ((contDiffAt_norm ℝ hx.1).inv (norm_ne_zero_iff.mpr hx.1))).pow 2
      have hcd2 : ContDiffAt ℝ 1
          (fun v : EuclideanSpace ℝ (Fin 2) ↦ (‖v‖ - ‖v‖⁻¹) ^ 2) x.2 :=
        ((contDiffAt_norm ℝ hx.2).sub
          ((contDiffAt_norm ℝ hx.2).inv (norm_ne_zero_iff.mpr hx.2))).pow 2
      obtain ⟨K, t, ht, hlip⟩ :=
        ((hcd1.comp x contDiffAt_fst).add (hcd2.comp x contDiffAt_snd)).exists_lipschitzOnWith
      exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩
  have hlip2 : LipschitzWith 2 (fun x : TorusSpace ↦ 1 - max 0 (1 - 2 * dist x torusP0)) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq]
    have hmax : |max (1 - 2 * dist x torusP0) 0 - max (1 - 2 * dist y torusP0) 0| ≤
        |(1 - 2 * dist x torusP0) - (1 - 2 * dist y torusP0)| := abs_max_sub_max_le_abs _ _ 0
    have hdist : |dist x torusP0 - dist y torusP0| ≤ dist x y := abs_dist_sub_le x y torusP0
    have hsub : |(1 - max (0 : ℝ) (1 - 2 * dist x torusP0)) -
        (1 - max 0 (1 - 2 * dist y torusP0))| =
        |max (1 - 2 * dist x torusP0) 0 - max (1 - 2 * dist y torusP0) 0| := by
      simp only [max_comm (0 : ℝ)]; rw [abs_sub_comm]; congr 1; ring
    rw [hsub]
    calc |max (1 - 2 * dist x torusP0) 0 - max (1 - 2 * dist y torusP0) 0|
          ≤ |(1 - 2 * dist x torusP0) - (1 - 2 * dist y torusP0)| := hmax
      _ = 2 * |dist x torusP0 - dist y torusP0| := by
          have : (1 - 2 * dist x torusP0) - (1 - 2 * dist y torusP0) =
              -(2 * (dist x torusP0 - dist y torusP0)) := by ring
          rw [this, abs_neg, abs_mul, abs_of_pos (by norm_num)]
      _ ≤ 2 * dist x y := by gcongr
  refine hsmooth.add fun x _ ↦ ?_
  obtain ⟨K, t, ht, hlip⟩ := hlip2.locallyLipschitz x
  exact ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩

private theorem fst_zero_mem_frontier_torusDom (v : EuclideanSpace ℝ (Fin 2)) :
    ((0 : EuclideanSpace ℝ (Fin 2)), v) ∈ frontier torusDom := by
  refine ⟨mem_closure_iff_nhds.mpr fun s hs ↦ ?_,
    fun h0 ↦ by rw [isOpen_torusDom.interior_eq] at h0; simp [torusDom] at h0⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  let δ : ℝ := min (r / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  refine ⟨(δ • torusP0.1, if v = 0 then δ • torusP0.2 else v), hball ?_,
    ⟨smul_ne_zero hδ.ne' torusP0_mem_torusDom.1, by
      split_ifs with hv <;> [exact smul_ne_zero hδ.ne' torusP0_mem_torusDom.2; exact hv]⟩⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨by
    simpa [dist_zero_right, norm_smul, abs_of_pos hδ, norm_torusP0_fst] using hδr, ?_⟩
  split_ifs with hv
  · subst hv; simpa [dist_zero_right, norm_smul, abs_of_pos hδ, norm_torusP0_snd] using hδr
  · simp [hr]

private theorem snd_zero_mem_frontier_torusDom (u : EuclideanSpace ℝ (Fin 2)) :
    (u, (0 : EuclideanSpace ℝ (Fin 2))) ∈ frontier torusDom := by
  refine ⟨mem_closure_iff_nhds.mpr fun s hs ↦ ?_,
    fun h0 ↦ by rw [isOpen_torusDom.interior_eq] at h0; simp [torusDom] at h0⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  let δ : ℝ := min (r / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  refine ⟨(if u = 0 then δ • torusP0.1 else u, δ • torusP0.2), hball ?_,
    ⟨by split_ifs with hu <;> [exact smul_ne_zero hδ.ne' torusP0_mem_torusDom.1; exact hu],
     smul_ne_zero hδ.ne' torusP0_mem_torusDom.2⟩⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨?_, by
    simpa [dist_zero_right, norm_smul, abs_of_pos hδ, norm_torusP0_snd] using hδr⟩
  split_ifs with hu
  · subst hu; simpa [dist_zero_right, norm_smul, abs_of_pos hδ, norm_torusP0_fst] using hδr
  · simp [hr]

/-- Path-connected, non-smooth `SzulkinFunctional` on `ℝ² × ℝ²` with `psi = 0` and
`phiFun = torusPhi`. -/
private def torusFunc : SzulkinFunctional TorusSpace where
  psi := 0
  phiFun := torusPhi
  domPhi := torusDom
  isOpen_domPhi := isOpen_torusDom
  nonempty_dom := ⟨torusP0, by simp, torusP0_mem_torusDom⟩
  psi_ne_bot := fun _ ↦ EReal.zero_ne_bot
  convex_epigraph_psi := fun ⟨_, y₁⟩ hy₁ ⟨_, y₂⟩ hy₂ a b ha hb _ ↦ by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hy₁ hy₂ ⊢
    change 0 ≤ a * y₁ + b * y₂
    positivity
  lowerSemicontinuous_psi := lowerSemicontinuous_const
  continuousOn_psi_of_isCompact := fun _ _ _ ↦ continuousOn_const
  locallyLipschitzOn_phiFun := locallyLipschitzOn_torusPhi
  tendsto_boundary := fun x hx hinf ↦ by
    have hinf_real : Tendsto (fun n ↦ Metric.infDist (x n) (frontier torusDom))
        atTop (𝓝 0) := by
      simpa [Metric.infDist, Function.comp_def] using
        (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hinf
    have hmin_le : ∀ n : ℕ,
        min ‖(x n).1‖ ‖(x n).2‖ ≤ Metric.infDist (x n) (frontier torusDom) := fun n ↦ by
      refine (Metric.le_infDist ⟨_, fst_zero_mem_frontier_torusDom 0⟩).mpr fun z hz ↦ ?_
      have hz_not : z ∉ torusDom := (isOpen_torusDom.frontier_eq ▸ hz).2
      have hz0 : z.1 = 0 ∨ z.2 = 0 := by
        by_contra hne
        push Not at hne
        exact hz_not hne
      rw [Prod.dist_eq]
      rcases hz0 with hz1 | hz2
      · refine (min_le_left _ _).trans ?_
        calc ‖(x n).1‖ = dist (x n).1 z.1 := by rw [hz1, dist_zero_right]
          _ ≤ max (dist (x n).1 z.1) (dist (x n).2 z.2) := le_max_left _ _
      · refine (min_le_right _ _).trans ?_
        calc ‖(x n).2‖ = dist (x n).2 z.2 := by rw [hz2, dist_zero_right]
          _ ≤ max (dist (x n).1 z.1) (dist (x n).2 z.2) := le_max_right _ _
    have hmin_tend : Tendsto (fun n ↦ min ‖(x n).1‖ ‖(x n).2‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinf_real
        (fun n ↦ le_min (norm_nonneg _) (norm_nonneg _)) hmin_le
    have hphi_top : Tendsto (fun n ↦ torusPhi (x n)) atTop atTop := by
      refine tendsto_atTop.mpr fun B ↦ ?_
      let M : ℝ := max B 0 + 3
      have hδ : 0 < M⁻¹ := by positivity
      filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hmin_tend M⁻¹ hδ)] with n hn
      have hxn := (hx n).2
      have hpos1 : 0 < ‖(x n).1‖ := norm_pos_iff.mpr hxn.1
      have hpos2 : 0 < ‖(x n).2‖ := norm_pos_iff.mpr hxn.2
      have hmin_pos : 0 < min ‖(x n).1‖ ‖(x n).2‖ := lt_min hpos1 hpos2
      have hmin_lt : min ‖(x n).1‖ ‖(x n).2‖ < M⁻¹ := by
        simpa [Real.dist_eq, abs_of_nonneg hmin_pos.le] using hn
      have hsq_ge : ∀ a : ℝ, a ≠ 0 → (a⁻¹) ^ 2 - 2 ≤ (a - a⁻¹) ^ 2 :=
        fun a ha ↦ by
          have hmul : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
          nlinarith [sq_nonneg a]
      have hinv1 : (min ‖(x n).1‖ ‖(x n).2‖)⁻¹ ≤
          ((‖(x n).1‖ - ‖(x n).1‖⁻¹) ^ 2 +
            (‖(x n).2‖ - ‖(x n).2‖⁻¹) ^ 2) + 3 := by
        rcases le_total ‖(x n).1‖ ‖(x n).2‖ with h12 | h21
        · rw [min_eq_left h12]; have h1 := hsq_ge ‖(x n).1‖ hpos1.ne'
          nlinarith [sq_nonneg (‖(x n).2‖ - ‖(x n).2‖⁻¹),
            sq_nonneg (‖(x n).1‖⁻¹ - 1 / 2)]
        · rw [min_eq_right h21]; have h2 := hsq_ge ‖(x n).2‖ hpos2.ne'
          nlinarith [sq_nonneg (‖(x n).1‖ - ‖(x n).1‖⁻¹),
            sq_nonneg (‖(x n).2‖⁻¹ - 1 / 2)]
      have hM_lt : M < (min ‖(x n).1‖ ‖(x n).2‖)⁻¹ :=
        (lt_inv_comm₀ (by positivity) hmin_pos).mpr hmin_lt
      have hmax : max (0 : ℝ) (1 - 2 * dist (x n) torusP0) ≤ 1 :=
        max_le zero_le_one (by linarith [dist_nonneg (x := x n) (y := torusP0)])
      have h1_nonneg : 0 ≤ 1 - max 0 (1 - 2 * dist (x n) torusP0) := by linarith
      have hB_le : B + 3 ≤ M := by linarith [le_max_left B 0]
      dsimp [torusPhi]; linarith
    refine (tendsto_coe_ereal_nhds_top hphi_top).congr fun n ↦ ?_
    rw [Pi.zero_apply, zero_add]

private theorem torusFunc_action_eq_coe {x : TorusSpace} (hx : x ∈ torusDom) :
    torusFunc.action x = (torusPhi x : EReal) := by
  change torusFunc.psi x + torusFunc.phi x = _
  rw [SzulkinFunctional.phi_of_mem (F := torusFunc) hx]
  simp [torusFunc]

private theorem torusFunc_inf_action : sInf (range torusFunc.action) = 0 := by
  refine le_antisymm ?_ (le_sInf ?_)
  · refine sInf_le ⟨torusP0, ?_⟩
    simp [torusFunc_action_eq_coe torusP0_mem_torusDom, torusPhi_p0]
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ torusDom
    · rw [torusFunc_action_eq_coe hx, EReal.coe_nonneg]; exact torusPhi_nonneg x
    · rw [SzulkinFunctional.action_of_notMem (F := torusFunc) hx]; exact le_top

private theorem weakPS_torusFunc (c : ℝ) :
    IsWeakPalaisSmaleAt torusFunc (ContinuousLinearMap.id ℝ TorusSpace) c := by
  intro x hPS
  obtain ⟨hact_tend, ε, _, hε_tend, hps_ineq⟩ := hPS
  have hlt_top : Iio ((c + 1 : ℝ) : EReal) ∈ 𝓝 (c : EReal) :=
    Iio_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hact_tend.eventually hlt_top)
  let R : ℝ := max 1 (Real.sqrt (max (c + 1) 0) + 1)
  have hx_ball : ∀ n ≥ N, x n ∈ Metric.closedBall (0 : TorusSpace) R := fun n hn ↦ by
    have hn_act : torusFunc.action (x n) < ((c + 1 : ℝ) : EReal) := hN n hn
    have hdom : x n ∈ torusDom := (hps_ineq n).1.2
    rw [torusFunc_action_eq_coe hdom, EReal.coe_lt_coe_iff] at hn_act
    have hterm_le : ∀ a : ℝ, 0 < a → (a - a⁻¹) ^ 2 ≤ c + 1 → a ≤ R :=
      fun a ha hsq ↦ by
        by_cases ha1 : a ≤ 1
        · exact ha1.trans (le_max_left _ _)
        · push Not at ha1
          have ha_inv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1.le
          have hdiff : (a - 1) ^ 2 ≤ (a - a⁻¹) ^ 2 := by
            nlinarith [sq_nonneg (a - 1), sq_nonneg (a - a⁻¹)]
          have hsqrt : a - 1 ≤ Real.sqrt (max (c + 1) 0) := by
            rw [← Real.sqrt_sq (by linarith : 0 ≤ a - 1)]
            exact Real.sqrt_le_sqrt (hdiff.trans (hsq.trans (le_max_left _ _)))
          exact (by linarith : a ≤ Real.sqrt (max (c + 1) 0) + 1).trans (le_max_right _ _)
    have hmax : max (0 : ℝ) (1 - 2 * dist (x n) torusP0) ≤ 1 :=
      max_le zero_le_one (by linarith [dist_nonneg (x := x n) (y := torusP0)])
    have h1_nonneg : 0 ≤ 1 - max 0 (1 - 2 * dist (x n) torusP0) := by linarith
    have hsq1 : (‖(x n).1‖ - ‖(x n).1‖⁻¹) ^ 2 ≤ c + 1 := by
      dsimp [torusPhi] at hn_act
      linarith [sq_nonneg (‖(x n).2‖ - ‖(x n).2‖⁻¹), h1_nonneg]
    have hsq2 : (‖(x n).2‖ - ‖(x n).2‖⁻¹) ^ 2 ≤ c + 1 := by
      dsimp [torusPhi] at hn_act
      linarith [sq_nonneg (‖(x n).1‖ - ‖(x n).1‖⁻¹), h1_nonneg]
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (hterm_le _ (norm_pos_iff.mpr hdom.1) hsq1)
      (hterm_le _ (norm_pos_iff.mpr hdom.2) hsq2)
  obtain ⟨xstar, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : TorusSpace) R).tendsto_subseq
      fun k ↦ hx_ball (N + k) (Nat.le_add_right N k)
  let ψ : ℕ → ℕ := fun k ↦ N + φ k
  have hψ_mono : StrictMono ψ := fun _ _ h ↦ Nat.add_lt_add_left (hφ_mono h) N
  have hψ_tend : Tendsto (fun k ↦ x (ψ k)) atTop (𝓝 xstar) := hφ_tend
  have hxstar_sub : torusFunc.action xstar ≤ ((c + 1 : ℝ) : EReal) :=
    (torusFunc.isClosed_sublevel_action ((c + 1 : ℝ) : EReal)).isSeqClosed
      (fun k ↦ (hN (ψ k) (Nat.le_add_right N _)).le) hψ_tend
  have hxstar_dom : xstar ∈ torusDom := (torusFunc.mem_domAction_of_action_le hxstar_sub).2
  have hact_star : torusFunc.action xstar = (c : EReal) := by
    have hcont : ContinuousAt torusPhi xstar :=
      locallyLipschitzOn_torusPhi.continuousOn.continuousAt (isOpen_torusDom.mem_nhds hxstar_dom)
    have hcoe_tend : Tendsto (fun k ↦ torusFunc.action (x (ψ k))) atTop
        (𝓝 (torusFunc.action xstar)) := by
      have hcomp : Tendsto (fun k ↦ (torusPhi (x (ψ k)) : EReal)) atTop
          (𝓝 (torusPhi xstar : EReal)) := by
        simpa [Function.comp_def] using
          (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
            (hcont.tendsto.comp hψ_tend)
      rw [torusFunc_action_eq_coe hxstar_dom]
      exact hcomp.congr fun k ↦ (torusFunc_action_eq_coe (hps_ineq (ψ k)).1.2).symm
    exact tendsto_nhds_unique hcoe_tend (hact_tend.comp hψ_mono.tendsto_atTop)
  refine ⟨xstar, isSzulkinCriticalPoint_iff_real.mpr
    ⟨⟨by simp [torusFunc, SzulkinFunctional.domPsi_def], hxstar_dom⟩, fun ξ _ ↦ ?_⟩,
    hact_star, ψ, hψ_mono, by simpa using hψ_tend⟩
  simp only [torusFunc, Pi.zero_apply, EReal.toReal_zero, add_zero]
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  have husc := upperSemicontinuousOn_clarkeDirDeriv isOpen_torusDom locallyLipschitzOn_torusPhi
    (xstar, ξ - xstar) ⟨hxstar_dom, mem_univ _⟩
    (clarkeDirDeriv torusPhi xstar (ξ - xstar) + η / 2) (by linarith)
  have hpair : Tendsto (fun k ↦ (x (ψ k), ξ - x (ψ k))) atTop (𝓝 (xstar, ξ - xstar)) := by
    rw [nhds_prod_eq]; exact hψ_tend.prodMk (tendsto_const_nhds.sub hψ_tend)
  have hp_tend : Tendsto (fun k ↦ (x (ψ k), ξ - x (ψ k))) atTop
      (𝓝[torusDom ×ˢ univ] (xstar, ξ - xstar)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair
      (Eventually.of_forall fun k ↦ ⟨(hps_ineq (ψ k)).1.2, mem_univ _⟩)
  have hev1 : ∀ᶠ k in atTop,
      clarkeDirDeriv torusPhi (x (ψ k)) (ξ - x (ψ k)) <
        clarkeDirDeriv torusPhi xstar (ξ - xstar) + η / 2 := hp_tend.eventually husc
  have hev2 : ∀ᶠ k in atTop, ε (ψ k) * ‖ξ - x (ψ k)‖ < η / 2 := by
    have ht : Tendsto (fun k ↦ ε (ψ k) * ‖ξ - x (ψ k)‖) atTop
        (𝓝 (0 * ‖ξ - xstar‖)) :=
      (hε_tend.comp hψ_mono.tendsto_atTop).mul (tendsto_const_nhds.sub hψ_tend).norm
    rw [zero_mul] at ht; exact ht.eventually (gt_mem_nhds (by linarith))
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  have hineq := (hps_ineq (ψ k)).2 ξ
  simp only [torusFunc, Pi.zero_apply] at hineq
  rw [add_zero, ← EReal.coe_add, EReal.coe_nonneg] at hineq
  linarith

private theorem torusFunc_minMaxLevel_two_and_three :
    torusFunc.minMaxLevel 2 = (1 : EReal) ∧ torusFunc.minMaxLevel 3 = (1 : EReal) := by
  let T2 : Set TorusSpace := torusCircle ×ˢ torusCircle
  have hT2_comp : IsCompact T2 := (isCompact_sphere _ 1).prod (isCompact_sphere _ 1)
  have hT2_sub : T2 ⊆ torusDom := fun _ hx ↦
    ⟨fun h ↦ by simpa [torusCircle, h] using hx.1,
     fun h ↦ by simpa [torusCircle, h] using hx.2⟩
  have hle3 : torusFunc.minMaxLevel 3 ≤ (1 : EReal) := by
    let g : C((Fin 2 → torusCircle), torusDom) :=
      ⟨fun f ↦ ⟨((f 0 : EuclideanSpace ℝ (Fin 2)), (f 1 : EuclideanSpace ℝ (Fin 2))),
        ⟨fun h ↦ norm_ne_zero_iff.mp
          (by rw [mem_sphere_zero_iff_norm.mp (f 0).2]; exact one_ne_zero) h,
         fun h ↦ norm_ne_zero_iff.mp
          (by rw [mem_sphere_zero_iff_norm.mp (f 1).2]; exact one_ne_zero) h⟩⟩,
        Continuous.subtype_mk (by fun_prop) _⟩
    let r0 : C(torusDom, torusCircle) :=
      ⟨fun x ↦ ⟨‖x.1.1‖⁻¹ • x.1.1, by
        simp [torusCircle, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2.1)]⟩,
        Continuous.subtype_mk
          (((continuous_fst.comp continuous_subtype_val).norm.inv₀
            fun x ↦ norm_ne_zero_iff.mpr x.2.1).smul
            (continuous_fst.comp continuous_subtype_val))
          fun x ↦ by
            simp [torusCircle, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2.1)]⟩
    let r1 : C(torusDom, torusCircle) :=
      ⟨fun x ↦ ⟨‖x.1.2‖⁻¹ • x.1.2, by
        simp [torusCircle, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2.2)]⟩,
        Continuous.subtype_mk
          (((continuous_snd.comp continuous_subtype_val).norm.inv₀
            fun x ↦ norm_ne_zero_iff.mpr x.2.2).smul
            (continuous_snd.comp continuous_subtype_val))
          fun x ↦ by
            simp [torusCircle, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2.2)]⟩
    let r : C(torusDom, (Fin 2 → torusCircle)) :=
      ⟨fun x i ↦ if i = 0 then r0 x else r1 x,
        continuous_pi fun i ↦ by fin_cases i <;> [exact r0.continuous; exact r1.continuous]⟩
    have hrg_eq : r.comp g = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun f ↦ funext fun i ↦ Subtype.ext ?_
      fin_cases i
      · change ‖(f 0).1‖⁻¹ • (f 0).1 = (f 0).1
        rw [mem_sphere_zero_iff_norm.mp (f 0).2, inv_one, one_smul]
      · change ‖(f 1).1‖⁻¹ • (f 1).1 = (f 1).1
        rw [mem_sphere_zero_iff_norm.mp (f 1).2, inv_one, one_smul]
    have hrg : (r.comp g).Homotopic (ContinuousMap.id _) :=
      hrg_eq ▸ ContinuousMap.Homotopic.refl _
    have hmaps : MapsTo g univ (Subtype.val ⁻¹' T2) := fun f _ ↦ ⟨(f 0).2, (f 1).2⟩
    have hcat_pi : (3 : ℕ∞) ≤ lsCategoryCount ((i : Fin 2) → torusCircle) univ := by
      have hfin : ∀ _ : Fin 2, 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) :=
        fun _ ↦ by simp
      have hnorm_cat := natCast_le_normalizedLSCategory_pi_sphere
        (fun _ ↦ EuclideanSpace ℝ (Fin 2)) hfin
      have : Nonempty ((i : Fin 2) → torusCircle) :=
        ⟨fun _ ↦ ⟨WithLp.toLp 2 (Pi.single 0 (1 : ℝ)), by simp [torusCircle]⟩⟩
      rw [lsCategoryCount_univ_eq_normalizedLSCategory_add_one]
      calc (3 : ℕ∞) = (2 : ℕ) + 1 := by norm_num
        _ ≤ normalizedLSCategory ((i : Fin 2) → torusCircle) + 1 :=
            add_le_add hnorm_cat le_rfl
    have hcat3 : (3 : ℕ∞) ≤ lsCategoryCount torusDom (Subtype.val ⁻¹' T2) :=
      hcat_pi.trans (lsCategoryCount_le_of_mapsTo g r hrg hmaps)
    have hT2_mem : T2 ∈ lsCompactFamily torusDom 3 :=
      (mem_lsCompactFamily_iff_lsCategoryCount isOpen_torusDom).mpr ⟨hT2_comp, hT2_sub, hcat3⟩
    refine (torusFunc.minMaxLevel_le_sSup hT2_mem).trans (sSup_le ?_)
    rintro _ ⟨x, hxT, rfl⟩
    rw [torusFunc_action_eq_coe (hT2_sub hxT), ← EReal.coe_one, EReal.coe_le_coe_iff]
    have h1 : ‖x.1‖ = 1 := by simpa [torusCircle] using hxT.1
    have h2 : ‖x.2‖ = 1 := by simpa [torusCircle] using hxT.2
    dsimp [torusPhi]; rw [h1, h2]
    linarith [le_max_left (0 : ℝ) (1 - 2 * dist x torusP0)]
  have hge2 : (1 : EReal) ≤ torusFunc.minMaxLevel 2 := by
    refine torusFunc.le_minMaxLevel fun A hA ↦ ?_
    have hnot_sub : ¬ A ⊆ Metric.closedBall torusP0 (1 / 2) := fun hsub ↦ by
      have hB_sub : Metric.closedBall torusP0 (1 / 2) ⊆ torusDom := fun x hx ↦ by
        rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hx
        have hn1 : 1 / 2 ≤ ‖x.1‖ := by
          have := norm_sub_norm_le torusP0.1 x.1
          rw [norm_torusP0_fst, ← dist_eq_norm, dist_comm] at this; linarith [hx.1]
        have hn2 : 1 / 2 ≤ ‖x.2‖ := by
          have := norm_sub_norm_le torusP0.2 x.2
          rw [norm_torusP0_snd, ← dist_eq_norm, dist_comm] at this; linarith [hx.2]
        exact ⟨norm_ne_zero_iff.mp (by linarith), norm_ne_zero_iff.mp (by linarith)⟩
      have hle1 : closedLsCategoryCount torusDom (Subtype.val ⁻¹' A) ≤ 1 :=
        closedLsCategoryCount_subtype_le_one_of_convex hB_sub
          (isClosed_closedBall.preimage continuous_subtype_val) (convex_closedBall torusP0 (1 / 2))
          (preimage_mono hsub)
      have h2le := hA.2.2.trans hle1; norm_num at h2le
    obtain ⟨x, hxA, hx_not⟩ := not_subset.mp hnot_sub
    rw [Metric.mem_closedBall, not_le] at hx_not
    have hact_ge : (1 : EReal) ≤ torusFunc.action x := by
      rw [torusFunc_action_eq_coe (hA.2.1 hxA), ← EReal.coe_one, EReal.coe_le_coe_iff]
      have hmax0 : max 0 (1 - 2 * dist x torusP0) = 0 := max_eq_left (by linarith)
      dsimp [torusPhi]; rw [hmax0]
      nlinarith [sq_nonneg (‖x.1‖ - ‖x.1‖⁻¹), sq_nonneg (‖x.2‖ - ‖x.2‖⁻¹)]
    exact hact_ge.trans (le_sSup (mem_image_of_mem _ hxA))
  have hle2 : torusFunc.minMaxLevel 2 ≤ torusFunc.minMaxLevel 3 :=
    torusFunc.minMaxLevel_mono (by norm_num)
  exact ⟨le_antisymm (hle2.trans hle3) hge2, le_antisymm hle3 (hge2.trans hle2)⟩

private theorem not_differentiableAt_torusPhi_p0 : ¬ DifferentiableAt ℝ torusPhi torusP0 := by
  intro hdiff
  let s : TorusSpace → ℝ := fun x ↦ (‖x.1‖ - ‖x.1‖⁻¹) ^ 2 + (‖x.2‖ - ‖x.2‖⁻¹) ^ 2
  have hcd1 : ContDiffAt ℝ 1 (fun v : EuclideanSpace ℝ (Fin 2) ↦ (‖v‖ - ‖v‖⁻¹) ^ 2) torusP0.1 :=
    ((contDiffAt_norm ℝ torusP0_mem_torusDom.1).sub
      ((contDiffAt_norm ℝ torusP0_mem_torusDom.1).inv
        (norm_ne_zero_iff.mpr torusP0_mem_torusDom.1))).pow 2
  have hcd2 : ContDiffAt ℝ 1 (fun v : EuclideanSpace ℝ (Fin 2) ↦ (‖v‖ - ‖v‖⁻¹) ^ 2) torusP0.2 :=
    ((contDiffAt_norm ℝ torusP0_mem_torusDom.2).sub
      ((contDiffAt_norm ℝ torusP0_mem_torusDom.2).inv
        (norm_ne_zero_iff.mpr torusP0_mem_torusDom.2))).pow 2
  have hs_diff : DifferentiableAt ℝ s torusP0 :=
    ((hcd1.comp torusP0 contDiffAt_fst).add
      (hcd2.comp torusP0 contDiffAt_snd)).differentiableAt one_ne_zero
  let b : TorusSpace → ℝ := fun x ↦ 1 - max 0 (1 - 2 * dist x torusP0)
  have hb_eq : b = fun x ↦ torusPhi x - s x := funext fun x ↦ by dsimp [b, torusPhi, s]; ring
  have hb_diff : DifferentiableAt ℝ b torusP0 := hb_eq ▸ hdiff.sub hs_diff
  let dir : TorusSpace := (torusP0.1, (0 : EuclideanSpace ℝ (Fin 2)))
  have hdir_norm : ‖dir‖ = 1 := by
    rw [Prod.norm_def, norm_torusP0_fst, norm_zero]
    norm_num
  let γ : ℝ → TorusSpace := fun t ↦ torusP0 + t • dir
  have hγ_diff : DifferentiableAt ℝ γ 0 :=
    (differentiableAt_const torusP0).add (differentiableAt_id.smul_const dir)
  have hγ_zero : γ 0 = torusP0 := by simp [γ]
  have hbγ_diff : DifferentiableAt ℝ (b ∘ γ) 0 :=
    DifferentiableAt.comp 0 (hγ_zero ▸ hb_diff) hγ_diff
  have hev : (b ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ 2 * |t| := by
    refine Filter.eventually_of_mem
      (Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2))
      fun t ht ↦ ?_
    have hdist : dist (γ t) torusP0 = |t| := by
      simp [γ, dist_eq_norm, norm_smul, Real.norm_eq_abs, hdir_norm]
    have habs : |t| < 1 / 2 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
    have hmax : max (0 : ℝ) (1 - 2 * |t|) = 1 - 2 * |t| := max_eq_right (by linarith)
    simp only [Function.comp_def, b, hdist, hmax]
    ring
  have h2abs : DifferentiableAt ℝ (fun t : ℝ ↦ 2 * |t|) 0 :=
    hbγ_diff.congr_of_eventuallyEq hev.symm
  have habs_diff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have hmul : (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (2 * |t|)) = abs := funext fun t ↦ by ring
    exact hmul ▸ h2abs.const_mul (2 : ℝ)⁻¹
  have hpos : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Ioi 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Ioi 0)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ abs_of_pos ht) abs_zero
  have hneg : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Iio 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Iio 0)).neg.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t (ht : t < 0) ↦ abs_of_neg ht) (by simp)
  have h1 : derivWithin (abs : ℝ → ℝ) (Ioi 0) 0 = 1 :=
    hpos.derivWithin (uniqueDiffWithinAt_Ioi 0)
  have h2 : derivWithin (abs : ℝ → ℝ) (Iio 0) 0 = -1 :=
    hneg.derivWithin (uniqueDiffWithinAt_Iio 0)
  rw [habs_diff.derivWithin (uniqueDiffWithinAt_Ioi 0)] at h1
  rw [habs_diff.derivWithin (uniqueDiffWithinAt_Iio 0)] at h2
  linarith

/-- **Positive `[Nontrivial]` non-smooth witness**: on the nontrivial Banach space `ℝ² × ℝ²`,
the genuinely non-smooth `SzulkinFunctional` `torusFunc` has proper path-connected open domain
`domPhi ≠ Set.univ`, satisfies weak Palais–Smale at every level `c ∈ ℝ`, and attains
`minMaxLevel 2 = minMaxLevel 3 = 1 > 0 = inf I`, whence it possesses infinitely many critical
points at level `1`. -/
theorem exists_szulkin_infinite_critical_witness :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Nontrivial X) (F : SzulkinFunctional X) (j₁ j₂ : ℕ),
      j₁ < j₂ ∧ F.domPhi ≠ Set.univ ∧ IsPathConnected F.domPhi ∧
      (∃ x ∈ F.domPhi, ¬ DifferentiableAt ℝ F.phiFun x) ∧
      F.minMaxLevel j₂ < ⊤ ∧ sInf (range F.action) < F.minMaxLevel j₁ ∧
      F.minMaxLevel j₁ = F.minMaxLevel j₂ ∧
      (∀ c : ℝ, IsWeakPalaisSmaleAt F (ContinuousLinearMap.id ℝ X) c) ∧
      ({x : X | IsSzulkinCriticalPoint F x ∧ F.action x = F.minMaxLevel j₁}).Infinite := by
  have hproper : torusFunc.domPhi ≠ Set.univ := fun h ↦ by
    have hmem : ((0 : EuclideanSpace ℝ (Fin 2)), torusP0.2) ∈ torusFunc.domPhi :=
      h.symm ▸ Set.mem_univ _
    exact hmem.1 rfl
  have hlev := torusFunc_minMaxLevel_two_and_three
  have hlt : torusFunc.minMaxLevel 3 < ⊤ := by rw [hlev.2]; exact EReal.coe_lt_top 1
  have hpos : sInf (range torusFunc.action) < torusFunc.minMaxLevel 2 := by
    rw [torusFunc_inf_action, hlev.1]; exact EReal.coe_pos.mpr one_pos
  have heq : torusFunc.minMaxLevel 2 = torusFunc.minMaxLevel 3 := by rw [hlev.1, hlev.2]
  exact ⟨TorusSpace, inferInstance, inferInstance, inferInstance, inferInstance, torusFunc, 2, 3,
    Nat.lt_succ_self 2, hproper, isPathConnected_torusDom,
    ⟨torusP0, torusP0_mem_torusDom, not_differentiableAt_torusPhi_p0⟩,
    hlt, hpos, heq, weakPS_torusFunc,
    szulkin_minmax_infinite_critical_of_eq_id torusFunc isPathConnected_torusDom
      (fun c _ ↦ weakPS_torusFunc c) (Nat.lt_succ_self 2) hlt hpos heq⟩

end TorusPositiveWitness

end Variational
